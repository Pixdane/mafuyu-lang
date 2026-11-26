(** Strictly left-to-right A-Normal Form produced from {!Decision_ir}.

    Every effectful subexpression is bound to an explicit temporary (negative identifiers
    owned by this module) before the enclosing constructor or call is built. The
    application spine is preserved structurally, so [f e1 e2] is lowered as
    [let t1 = f e1 in let t2 = e2 in t1 t2] — the first application may run effects before
    [e2] is even evaluated.

    [Tail_call] is emitted only when the call's result is immediately returned; every
    other call is a [Call] rhs followed by an explicit continuation. Branching in a value
    context uses a parameterized [Join] so the surrounding continuation is not duplicated
    into every branch. *)

module D = Decision_ir

type atom =
  | Var of D.variable
  | Literal of Core_ast.literal
  | Constructor of D.constructor
  | Fun of D.local * term

and rhs =
  | Atom of atom
  | Tuple of atom array
  | Array of atom array
  | Record of (Symbol.t * atom) array
  | Row_extend of (Symbol.t * atom) array * atom
  | Row_update of atom * (Symbol.t * atom) array
  | Row_remove of atom * Symbol.t
  | Poly of Symbol.t * atom
  | Inject of Symbol.t * atom
  | Project of D.projection * atom
  | Neg of atom
  | Call of atom * atom
  | Memo_apply of D.local * int * D.global * atom

and term = { node : node; span : Span.t }

and node =
  | Return of atom
  | Let of D.local * rhs * term
  | Let_rec of (D.local * atom) list * term
  | If of atom * term * term
  | Test of D.test * atom * term * term
  | Tail_call of atom * atom
  | Join of D.local * D.local option * term * term
  | Jump of D.local * atom option
  | Memo_scope of D.local * term
  | Fail of string

type top =
  | Builtin of D.global * string * Span.t
  | Bindings of bool * (D.global * term) list

type modul = { name : string; declarations : top list }

(* A continuation consumes the atom produced by an expression. [tail] records that
   the continuation is literally [Return atom], which is the only case where an
   application can be annotated as a tail call. *)
type kont = { k : atom -> term; tail : bool }

let lower (input : D.modul) : modul =
  let counter = ref 0 in
  let fresh () =
    counter := !counter - 1;
    !counter
  in
  let mk span node = { node; span } in
  let ret span = { k = (fun atom -> mk span (Return atom)); tail = true } in
  let rec lower_expr (expr : D.expr) (kont : kont) : term =
    let span = expr.D.span in
    match expr.D.node with
    | D.Var variable -> kont.k (Var variable)
    | D.Literal literal -> kont.k (Literal literal)
    | D.Constructor constructor -> kont.k (Constructor constructor)
    | D.Tuple items ->
        lower_atoms items (fun atoms ->
            let value = fresh () in
            mk span
              (Let (value, Tuple (Array.of_list atoms), kont.k (Var (D.Local value))))
        )
    | D.Array items ->
        lower_atoms items (fun atoms ->
            let value = fresh () in
            mk span
              (Let (value, Array (Array.of_list atoms), kont.k (Var (D.Local value))))
        )
    | D.Record fields ->
        (* Fields are evaluated in source order; the runtime sorts the record slots
           after their values have been produced. *)
        lower_atoms (List.map snd fields) (fun atoms ->
            let slots =
              Array.of_list (List.map2 (fun (name, _) atom -> (name, atom)) fields atoms)
            in
            let value = fresh () in
            mk span (Let (value, Record slots, kont.k (Var (D.Local value))))
        )
    | D.Row_extend (fields, base) ->
        (* Row extension evaluates every field first, then the base row. *)
        lower_atoms (List.map snd fields) (fun field_atoms ->
            lower_expr base
              {
                k =
                  (fun base_atom ->
                    let slots =
                      Array.of_list
                        (List.map2 (fun (name, _) atom -> (name, atom)) fields field_atoms)
                    in
                    let value = fresh () in
                    mk span
                      (Let
                         ( value,
                           Row_extend (slots, base_atom),
                           kont.k (Var (D.Local value))
                         )
                      )
                  );
                tail = false;
              }
        )
    | D.Row_update (base, fields) ->
        (* Row update evaluates the base row first, then every field. *)
        lower_expr base
          {
            k =
              (fun base_atom ->
                lower_atoms (List.map snd fields) (fun field_atoms ->
                    let slots =
                      Array.of_list
                        (List.map2 (fun (name, _) atom -> (name, atom)) fields field_atoms)
                    in
                    let value = fresh () in
                    mk span
                      (Let
                         ( value,
                           Row_update (base_atom, slots),
                           kont.k (Var (D.Local value))
                         )
                      )
                )
              );
            tail = false;
          }
    | D.Row_remove (base, label) ->
        lower_expr base
          {
            k =
              (fun base_atom ->
                let value = fresh () in
                mk span
                  (Let (value, Row_remove (base_atom, label), kont.k (Var (D.Local value)))
                  )
              );
            tail = false;
          }
    | D.Poly (label, payload) ->
        lower_unary span payload (fun atom -> Poly (label, atom)) kont
    | D.Inject (label, payload) ->
        lower_unary span payload (fun atom -> Inject (label, atom)) kont
    | D.Project (projection, scrutinee) ->
        lower_unary span scrutinee (fun atom -> Project (projection, atom)) kont
    | D.Neg operand -> lower_unary span operand (fun atom -> Neg atom) kont
    | D.Apply (fn, argument) ->
        lower_expr fn
          {
            k =
              (fun fn_atom ->
                lower_expr argument
                  {
                    k =
                      (fun argument_atom ->
                        if kont.tail then mk span (Tail_call (fn_atom, argument_atom))
                        else
                          let value = fresh () in
                          mk span
                            (Let
                               ( value,
                                 Call (fn_atom, argument_atom),
                                 kont.k (Var (D.Local value))
                               )
                            )
                      );
                    tail = false;
                  }
              );
            tail = false;
          }
    | D.Seq (first, second) ->
        (* The first expression only contributes effects; the second keeps the
           ambient continuation (and may therefore end in a tail call). *)
        lower_expr first { k = (fun _ -> lower_expr second kont); tail = false }
    | D.If (condition, then_, else_) ->
        lower_expr condition
          {
            k =
              (fun condition_atom ->
                lower_branch span kont (fun target ->
                    mk span (If (condition_atom, target then_, target else_))
                )
              );
            tail = false;
          }
    | D.Test (test, scrutinee, then_, else_) ->
        lower_expr scrutinee
          {
            k =
              (fun scrutinee_atom ->
                lower_branch span kont (fun target ->
                    mk span (Test (test, scrutinee_atom, target then_, target else_))
                )
              );
            tail = false;
          }
    | D.Fun (parameter, body) ->
        (* A syntactic function is already a value: it reaches the continuation as a
           single atom and needs no temporary of its own. *)
        kont.k (Fun (parameter, lower_expr body (ret body.D.span)))
    | D.Let (local, value, body) ->
        lower_expr value
          {
            k =
              (fun value_atom ->
                mk span (Let (local, Atom value_atom, lower_expr body kont))
              );
            tail = false;
          }
    | D.Let_group (recursive, bindings, body) ->
        if recursive then lower_recursive_group span bindings body kont
        else lower_plain_group bindings body kont
    | D.Join (label, target, body) ->
        (* In value position both exits enter the same parameterized continuation. *)
        lower_branch span kont (fun lower ->
            mk span (Join (label, None, lower target, lower body))
        )
    | D.Jump label -> mk span (Jump (label, None))
    | D.Memo_scope (slot, body) -> mk span (Memo_scope (slot, lower_expr body kont))
    | D.Memo_apply (slot, view_slot, view, argument) ->
        lower_expr argument
          {
            k =
              (fun argument_atom ->
                let value = fresh () in
                mk span
                  (Let
                     ( value,
                       Memo_apply (slot, view_slot, view, argument_atom),
                       kont.k (Var (D.Local value))
                     )
                  )
              );
            tail = false;
          }
    | D.Fail message -> mk span (Fail message)
  and lower_atoms (exprs : D.expr list) (k : atom list -> term) : term =
    match exprs with
    | [] -> k []
    | expr :: rest ->
        lower_expr expr
          {
            k = (fun atom -> lower_atoms rest (fun atoms -> k (atom :: atoms)));
            tail = false;
          }
  and lower_unary span (expr : D.expr) (make : atom -> rhs) (kont : kont) : term =
    lower_expr expr
      {
        k =
          (fun atom ->
            let value = fresh () in
            mk span (Let (value, make atom, kont.k (Var (D.Local value))))
          );
        tail = false;
      }
  and lower_branch span (kont : kont) (build : (D.expr -> term) -> term) : term =
    (* [build target] receives the function lowering one branch. In tail position
       both branches simply inherit [kont]; in a value context a parameterized join
       shares the continuation between them. *)
    if kont.tail then build (fun expr -> lower_expr expr kont)
    else
      let label = fresh () in
      let parameter = fresh () in
      let target = kont.k (Var (D.Local parameter)) in
      let jump expr =
        lower_expr expr
          { k = (fun atom -> mk expr.D.span (Jump (label, Some atom))); tail = false }
      in
      mk span (Join (label, Some parameter, target, build jump))
  and lower_plain_group (bindings : (D.local * D.expr) list) (body : D.expr) (kont : kont)
      : term =
    match bindings with
    | [] -> lower_expr body kont
    | (local, value) :: rest ->
        lower_expr value
          {
            k =
              (fun atom ->
                mk value.D.span (Let (local, Atom atom, lower_plain_group rest body kont))
              );
            tail = false;
          }
  and lower_recursive_group span (bindings : (D.local * D.expr) list) (body : D.expr)
      (kont : kont) : term =
    let bindings =
      List.map
        (fun (local, (value : D.expr)) ->
          match value.D.node with
          | D.Fun (parameter, fun_body) ->
              (local, Fun (parameter, lower_expr fun_body (ret fun_body.D.span)))
          | _ -> invalid_arg "Anf.lower: recursive binding is not a function"
        )
        bindings
    in
    mk span (Let_rec (bindings, lower_expr body kont))
  in
  let lower_top (top : D.top) : top =
    match top with
    | D.Builtin (global, primitive, span) -> Builtin (global, primitive, span)
    | D.Bindings (recursive, bindings) ->
        Bindings
          ( recursive,
            List.map
              (fun (global, expr) -> (global, lower_expr expr (ret expr.D.span)))
              bindings
          )
  in
  { name = input.D.name; declarations = List.map lower_top input.D.declarations }
