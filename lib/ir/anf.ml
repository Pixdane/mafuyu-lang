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
  | Make_dict of atom array * atom array
    (* Superclass closure atoms then method atoms. The runtime wraps supers in a
       [once_cell], so no superclass body runs here. *)
  | Make_rec_dict of D.local * (D.local * atom) list * atom list * atom list
    (* Lexical self slot; lazily cached captures as [Fun] thunks; superclass [Fun]
       thunks; method [Fun] values. Every closure is built against the self slot,
       but no body is evaluated. *)
  | Dict_super of atom * int
  | Dict_method of atom * int
  | Make_once of atom
  | Force_once of atom
  | Row_dict_empty
  | Row_dict_extend of Symbol.t * atom * atom
  | Row_dict_super of atom * int
  | Row_dict_field of Symbol.t * atom
  | Row_dict_rest of Symbol.t * atom
  | Typerep_con of int * string
  | Typerep_app of atom * atom
  | Typerep_row_type of (Symbol.t * atom) array
  | Typerep_row_proto of atom array
  | Typerep_row_type_extend of Symbol.t * atom * atom
  | Typerep_row_proto_extend of atom * atom
  | Typerep_same of atom * atom
  | Proto_dict_empty
  | Proto_dict_extend of atom * atom * atom
  | Proto_dict_find of atom * atom
  | Proto_dict_remove of atom * atom
  | Typerep_row_proto_remove of atom * atom
    (* Protocol witness, then the protocol row it is removed from. *)
  | Poly of Symbol.t * atom
  | Inject of Symbol.t * atom
  | Project of D.projection * atom
  | Neg of atom
  | Call of atom * atom
  | Memo_apply of D.local * int * D.global * atom
  | Dispatch of int * atom list * atom list * atom list
(* dispatch id, reps, original evidence, value arguments *)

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
  | Dictionaries of (D.global * term) list
  | Dispatch_table of int * D.dispatch_entry list
(* dispatch id, entries (node, handler, override) compiled in this module *)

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
    | D.Dispatch (id, reps, evidence, values) ->
        lower_atoms reps (fun reps ->
            lower_atoms evidence (fun evidence ->
                lower_atoms values (fun values ->
                    let value = fresh () in
                    mk span
                      (Let
                         ( value,
                           Dispatch (id, reps, evidence, values),
                           kont.k (Var (D.Local value))
                         )
                      )
                )
            )
        )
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
    | D.Make_dict (supers, methods) ->
        (* Superclass expressions become thunks; the runtime only wraps them in a
           [once_cell] and never forces them during construction. *)
        let super_closures =
          List.map
            (fun (expr : D.expr) ->
              let parameter = fresh () in
              Fun (parameter, lower_expr expr (ret expr.D.span))
            )
            supers
        in
        lower_atoms methods (fun method_atoms ->
            lower_immediate span
              (Make_dict (Array.of_list super_closures, Array.of_list method_atoms))
              kont
        )
    | D.Make_rec_dict (self, captures, supers, methods) ->
        (* The self slot is allocated by the runtime. Every closure is built against
           it, but no body is evaluated by this node. Captures are always wrapped:
           evaluating their expression yields the cached subdictionary. *)
        let capture_closures =
          List.map
            (fun ((slot : D.local), (expr : D.expr)) ->
              let parameter = fresh () in
              (slot, Fun (parameter, lower_expr expr (ret expr.D.span)))
            )
            captures
        in
        let super_closures =
          List.map
            (fun (expr : D.expr) ->
              match expr.D.node with
              | D.Fun (parameter, body) ->
                  Fun (parameter, lower_expr body (ret body.D.span))
              | _ ->
                  let parameter = fresh () in
                  Fun (parameter, lower_expr expr (ret expr.D.span))
            )
            supers
        in
        let method_closures =
          List.map
            (fun (expr : D.expr) ->
              match expr.D.node with
              | D.Fun (parameter, body) ->
                  Fun (parameter, lower_expr body (ret body.D.span))
              | _ -> invalid_arg "Anf.lower: Make_rec_dict member is not a function"
            )
            methods
        in
        lower_immediate span
          (Make_rec_dict (self, capture_closures, super_closures, method_closures))
          kont
    | D.Dict_super (dict, index) ->
        lower_unary span dict (fun atom -> Dict_super (atom, index)) kont
    | D.Dict_method (dict, index) ->
        lower_unary span dict (fun atom -> Dict_method (atom, index)) kont
    | D.Make_once expr ->
        (* Deferred evaluation: the operand only runs when the cell is forced. *)
        let parameter = fresh () in
        lower_immediate span
          (Make_once (Fun (parameter, lower_expr expr (ret expr.D.span))))
          kont
    | D.Force_once cell -> lower_unary span cell (fun atom -> Force_once atom) kont
    | D.Row_dict_empty -> lower_immediate span Row_dict_empty kont
    | D.Row_dict_extend (label, field, tail) ->
        lower_expr field
          {
            k =
              (fun field_atom ->
                lower_expr tail
                  {
                    k =
                      (fun tail_atom ->
                        lower_immediate span
                          (Row_dict_extend (label, field_atom, tail_atom))
                          kont
                      );
                    tail = false;
                  }
              );
            tail = false;
          }
    | D.Row_dict_super (dict, index) ->
        lower_unary span dict (fun atom -> Row_dict_super (atom, index)) kont
    | D.Row_dict_field (label, dict) ->
        lower_unary span dict (fun atom -> Row_dict_field (label, atom)) kont
    | D.Row_dict_rest (label, dict) ->
        lower_unary span dict (fun atom -> Row_dict_rest (label, atom)) kont
    | D.Typerep_con (stamp, name) -> lower_immediate span (Typerep_con (stamp, name)) kont
    | D.Typerep_app (function_, argument) ->
        lower_atoms [ function_; argument ] (fun atoms ->
            match atoms with
            | [ function_; argument ] ->
                lower_immediate span (Typerep_app (function_, argument)) kont
            | _ -> invalid_arg "Anf.lower: type application arity"
        )
    | D.Typerep_row_type fields ->
        lower_atoms (List.map snd fields) (fun atoms ->
            let fields =
              Array.of_list (List.map2 (fun (label, _) atom -> (label, atom)) fields atoms)
            in
            lower_immediate span (Typerep_row_type fields) kont
        )
    | D.Typerep_row_proto elements ->
        lower_atoms elements (fun atoms ->
            lower_immediate span (Typerep_row_proto (Array.of_list atoms)) kont
        )
    | D.Typerep_row_type_extend (label, field, tail) ->
        lower_atoms [ field; tail ] (fun atoms ->
            match atoms with
            | [ field; tail ] ->
                lower_immediate span (Typerep_row_type_extend (label, field, tail)) kont
            | _ -> invalid_arg "Anf.lower: row extension arity"
        )
    | D.Typerep_row_proto_extend (proto, tail) ->
        lower_atoms [ proto; tail ] (fun atoms ->
            match atoms with
            | [ proto; tail ] ->
                lower_immediate span (Typerep_row_proto_extend (proto, tail)) kont
            | _ -> invalid_arg "Anf.lower: protocol row extension arity"
        )
    | D.Typerep_same (left, right) ->
        lower_atoms [ left; right ] (fun atoms ->
            match atoms with
            | [ left; right ] -> lower_immediate span (Typerep_same (left, right)) kont
            | _ -> invalid_arg "Anf.lower: type representation comparison arity"
        )
    | D.Proto_dict_empty -> lower_immediate span Proto_dict_empty kont
    | D.Proto_dict_extend (proto, entry, tail) ->
        lower_atoms [ proto; entry; tail ] (fun atoms ->
            match atoms with
            | [ proto; entry; tail ] ->
                lower_immediate span (Proto_dict_extend (proto, entry, tail)) kont
            | _ -> invalid_arg "Anf.lower: protocol dictionary extension arity"
        )
    | D.Proto_dict_find (proto, dict) ->
        lower_atoms [ proto; dict ] (fun atoms ->
            match atoms with
            | [ proto; dict ] -> lower_immediate span (Proto_dict_find (proto, dict)) kont
            | _ -> invalid_arg "Anf.lower: protocol dictionary lookup arity"
        )
    | D.Proto_dict_remove (proto, dict) ->
        lower_atoms [ proto; dict ] (fun atoms ->
            match atoms with
            | [ proto; dict ] ->
                lower_immediate span (Proto_dict_remove (proto, dict)) kont
            | _ -> invalid_arg "Anf.lower: protocol dictionary removal arity"
        )
    | D.Poly (label, payload) ->
        lower_unary span payload (fun atom -> Poly (label, atom)) kont
    | D.Inject (label, payload) ->
        lower_unary span payload (fun atom -> Inject (label, atom)) kont
    | D.Project (D.Typerep_row_proto_remove protocol, scrutinee) ->
        (* The protocol witness is a subexpression of the projection: evaluate it
           left-to-right before the row, then reduce both to explicit atoms. *)
        lower_expr protocol
          {
            k =
              (fun protocol_atom ->
                lower_expr scrutinee
                  {
                    k =
                      (fun row_atom ->
                        lower_immediate span
                          (Typerep_row_proto_remove (protocol_atom, row_atom))
                          kont
                      );
                    tail = false;
                  }
              );
            tail = false;
          }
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
  and lower_immediate span (rhs : rhs) (kont : kont) : term =
    let value = fresh () in
    mk span (Let (value, rhs, kont.k (Var (D.Local value))))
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
    | D.Dictionaries entries ->
        Dictionaries
          (List.map
             (fun (global, expr) -> (global, lower_expr expr (ret expr.D.span)))
             entries
          )
    | D.Bindings (recursive, bindings) ->
        Bindings
          ( recursive,
            List.map
              (fun (global, expr) -> (global, lower_expr expr (ret expr.D.span)))
              bindings
          )
    | D.Dispatch_table (id, entries) -> Dispatch_table (id, entries)
  in
  { name = input.D.name; declarations = List.map lower_top input.D.declarations }
