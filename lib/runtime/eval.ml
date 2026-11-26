(** Layer-1 interpreter for the strictly left-to-right ANF produced by {!Anf}.

    Interpreted tail calls run in a trampoline-shaped loop: every transition replaces the
    machine state instead of calling back into OCaml. Calls that are not in tail position
    push an explicit [K_let] continuation frame, so arbitrary deep non-tail recursion
    consumes heap rather than the native stack.

    Interpreted closures and partially applied runtime constructors are private exceptions
    stored inside [Value.VNative]; a separate dynamic closure table would be observable
    state that the runtime does not have. *)

module D = Decision_ir
module IntMap = Map.Make (Int)

type join = { join_param : D.local option; join_body : Anf.term; join_env : env }

and env = {
  globals : (string * string, Value.value) Hashtbl.t;
  vars : Value.value IntMap.t;
  rec_vars : (int, Value.value) Hashtbl.t list;
      (* Right-hand sides of a recursive group are evaluated against a shared table so
         every closure in the group sees the complete set of bindings. *)
  memos : (int * (int, Value.value) Hashtbl.t) list;
  joins : (int * join) list;
}

type closure = { closure_env : env; parameter : D.local; body : Anf.term }

type constructor_state = {
  constructor : D.constructor;
  remaining : int;
  arguments : Value.value list;
}

type frame =
  | K_let of D.local * Anf.term * env
  | K_memo of int * (int, Value.value) Hashtbl.t

type state =
  | Eval of Anf.term * env * frame list
  | Eval_rhs of Span.t * Anf.rhs * env * frame list
  | Bounce of Span.t * Value.value * Value.value * frame list
    (* Defunctionalized application thunk. *)
  | Return of Value.value * frame list

exception Closure of closure
exception Constructor of constructor_state
exception Runtime_error of Span.t * string

let empty_env globals =
  { globals; vars = IntMap.empty; rec_vars = []; memos = []; joins = [] }

let bind_local env local value = { env with vars = IntMap.add local value env.vars }

let lookup_local env local =
  let rec find_table = function
    | [] -> IntMap.find_opt local env.vars
    | table :: rest -> (
        match Hashtbl.find_opt table local with
        | Some value -> Some value
        | None -> find_table rest
      )
  in
  find_table env.rec_vars

let find_memo_slot env slot =
  let rec find = function
    | [] -> None
    | (candidate, table) :: rest -> if candidate = slot then Some table else find rest
  in
  find env.memos

let find_join env label = List.assoc_opt label env.joins
let runtime_error span message = raise (Runtime_error (span, message))

let protected span thunk =
  try thunk () with
  | Value.Error message -> runtime_error span message
  | Division_by_zero -> runtime_error span "division by zero"
  | Invalid_argument message -> runtime_error span message

(* -------------------------------------------------------------------------- *)
(* Runtime primitives                                                          *)
(* -------------------------------------------------------------------------- *)

let int_binary name operation =
  Value.VFun2
    (fun left right ->
      match (left, right) with
      | Value.VInt left, Value.VInt right -> operation left right
      | _ -> raise (Value.Error (name ^ " expects Int arguments"))
    )

let int_compare name operation =
  int_binary name (fun left right -> Value.VBool (operation left right))

let primitives ~print =
  let table = Hashtbl.create 16 in
  let add name value = Hashtbl.add table name value in
  let emit value =
    match value with
    | Value.VString text ->
        print text;
        Value.VUnit
    | _ -> raise (Value.Error "print expects a String")
  in
  add "%print" (Value.VFun1 emit);
  add "%int_add" (int_binary "int addition" (fun a b -> Value.VInt (a + b)));
  add "%int_sub" (int_binary "int subtraction" (fun a b -> Value.VInt (a - b)));
  add "%int_mul" (int_binary "int multiplication" (fun a b -> Value.VInt (a * b)));
  add "%int_div" (int_binary "int division" (fun a b -> Value.VInt (a / b)));
  add "%int_eq" (int_compare "int equality" ( = ));
  add "%int_ne" (int_compare "int inequality" ( <> ));
  add "%int_lt" (int_compare "int comparison" ( < ));
  add "%int_le" (int_compare "int comparison" ( <= ));
  add "%int_gt" (int_compare "int comparison" ( > ));
  add "%int_ge" (int_compare "int comparison" ( >= ));
  add "%ref_new" (Value.VFun1 (fun value -> Value.VRef (ref value)));
  add "%ref_get"
    (Value.VFun1
       (fun value ->
         match value with
         | Value.VRef cell -> !cell
         | _ -> raise (Value.Error "ref_get expects a Ref")
       )
    );
  add "%ref_set"
    (Value.VFun2
       (fun reference value ->
         match reference with
         | Value.VRef cell ->
             cell := value;
             Value.VUnit
         | _ -> raise (Value.Error "ref_set expects a Ref")
       )
    );
  add "%coerce" (Value.VFun1 Fun.id);
  table

(* -------------------------------------------------------------------------- *)
(* Atoms, rhs values and projections                                          *)
(* -------------------------------------------------------------------------- *)

let literal_equal literal value =
  match (literal, value) with
  | Core_ast.L_unit, Value.VUnit -> true
  | Core_ast.L_bool expected, Value.VBool actual -> expected = actual
  | Core_ast.L_int expected, Value.VInt actual -> (
      try int_of_string expected = actual with Failure _ -> false
    )
  | Core_ast.L_float expected, Value.VFloat actual -> (
      try float_of_string expected = actual with Failure _ -> false
    )
  | Core_ast.L_string expected, Value.VString actual -> String.equal expected actual
  | _ -> false

let truthy span value =
  match value with
  | Value.VBool flag -> flag
  | _ -> runtime_error span "if condition is not Bool"

let test_passes test value =
  match test with
  | D.Literal_is literal -> literal_equal literal value
  | D.Tag_is tag -> (
      match value with Value.VVariant { tag = actual; _ } -> actual = tag | _ -> false
    )
  | D.Poly_is symbol -> Value.poly_matches symbol value

let variant_payload span value =
  match value with
  | Value.VVariant { payload; _ }
  | Value.VPolyVar { payload; _ }
  | Value.VAny { payload; _ } ->
      payload
  | _ -> runtime_error span "variant projection on a non-variant value"

let constructor_argument span arity index value =
  match value with
  | Value.VVariant { payload; _ } ->
      if arity = 1 then payload
      else if arity > 1 then
        match payload with
        | Value.VTuple { elems; _ } ->
            if index < 0 || index >= Array.length elems then
              runtime_error span "constructor field index out of bounds"
            else elems.(index)
        | _ -> runtime_error span "multi-field constructor payload is not a tuple"
      else runtime_error span "argument projection on a nullary constructor"
  | _ -> runtime_error span "constructor projection on a non-variant value"

let tuple_item span index value =
  match value with
  | Value.VTuple { elems; _ } ->
      if index < 0 || index >= Array.length elems then
        runtime_error span "tuple field index out of bounds"
      else elems.(index)
  | _ -> runtime_error span "tuple projection on a non-tuple value"

let project span projection value =
  match projection with
  | D.Tuple_item index -> tuple_item span index value
  | D.Field (label, depth) -> protected span (fun () -> Value.field_at value label depth)
  | D.Constructor_arg (arity, index) -> constructor_argument span arity index value
  | D.Payload -> variant_payload span value
  | D.Row_rest labels -> protected span (fun () -> Value.remove_fields value labels)
  | D.Peel label -> protected span (fun () -> Value.peel label value)

let negate span value =
  match value with
  | Value.VInt number -> Value.VInt (-number)
  | Value.VFloat number -> Value.VFloat (-.number)
  | _ -> runtime_error span "negation expects Int or Float"

(* -------------------------------------------------------------------------- *)
(* Trampoline machine                                                          *)
(* -------------------------------------------------------------------------- *)

(* Global values are held in the per-run environment so a closure returned by one run
   can never observe another run's bindings. *)
let rec eval_atom span env atom =
  match atom with
  | Anf.Var (D.Local local) -> (
      match lookup_local env local with
      | Some value -> value
      | None -> runtime_error span (Printf.sprintf "unbound local %d at runtime" local)
    )
  | Anf.Var (D.Global (module_name, name)) -> (
      match Hashtbl.find_opt env.globals (module_name, name) with
      | Some value -> value
      | None -> runtime_error span (Printf.sprintf "unbound global %s.%s" module_name name)
    )
  | Anf.Literal literal -> protected span (fun () -> Value.literal literal)
  | Anf.Constructor constructor ->
      if constructor.arity = 0 then Value.variant constructor.tag Value.VUnit
      else
        Value.VNative
          (Constructor { constructor; remaining = constructor.arity; arguments = [] })
  | Anf.Fun (parameter, body) ->
      Value.VNative (Closure { closure_env = env; parameter; body })

and loop = function
  | Return (value, []) -> value
  | Return (value, K_let (local, body, env) :: rest) ->
      loop (Eval (body, bind_local env local value, rest))
  | Return (value, K_memo (view_slot, table) :: rest) ->
      Hashtbl.replace table view_slot value;
      loop (Return (value, rest))
  | Eval (term, env, continuation) -> (
      match term.Anf.node with
      | Anf.Return atom -> loop (Return (eval_atom term.Anf.span env atom, continuation))
      | Anf.Let (local, rhs, body) ->
          loop
            (Eval_rhs (term.Anf.span, rhs, env, K_let (local, body, env) :: continuation))
      | Anf.Let_rec (bindings, body) ->
          let table = Hashtbl.create (List.length bindings) in
          let body_env = { env with rec_vars = table :: env.rec_vars } in
          List.iter
            (fun (local, atom) ->
              match atom with
              | Anf.Fun _ ->
                  Hashtbl.add table local (eval_atom term.Anf.span body_env atom)
              | _ -> runtime_error term.Anf.span "recursive binding is not a function"
            )
            bindings;
          loop (Eval (body, body_env, continuation))
      | Anf.If (condition, then_, else_) ->
          let branch =
            if truthy term.Anf.span (eval_atom term.Anf.span env condition) then then_
            else else_
          in
          loop (Eval (branch, env, continuation))
      | Anf.Test (test, scrutinee, then_, else_) ->
          let value = eval_atom term.Anf.span env scrutinee in
          let branch = if test_passes test value then then_ else else_ in
          loop (Eval (branch, env, continuation))
      | Anf.Tail_call (function_atom, argument_atom) ->
          let fn = eval_atom term.Anf.span env function_atom in
          let argument = eval_atom term.Anf.span env argument_atom in
          loop (Bounce (term.Anf.span, fn, argument, continuation))
      | Anf.Join (label, parameter, body, main) ->
          let join = { join_param = parameter; join_body = body; join_env = env } in
          let join_env = { env with joins = (label, join) :: env.joins } in
          loop (Eval (main, join_env, continuation))
      | Anf.Jump (label, argument) -> (
          match find_join env label with
          | None -> runtime_error term.Anf.span "unknown join label"
          | Some join ->
              let body_env =
                match (join.join_param, argument) with
                | None, None -> join.join_env
                | Some parameter, Some atom ->
                    bind_local join.join_env parameter (eval_atom term.Anf.span env atom)
                | Some _, None ->
                    runtime_error term.Anf.span "parameterized join requires an argument"
                | None, Some _ ->
                    runtime_error term.Anf.span "non-parameterized join got an argument"
              in
              loop (Eval (join.join_body, body_env, continuation))
        )
      | Anf.Memo_scope (slot, body) ->
          let env = { env with memos = (slot, Hashtbl.create 4) :: env.memos } in
          loop (Eval (body, env, continuation))
      | Anf.Fail message -> runtime_error term.Anf.span message
    )
  | Eval_rhs (span, rhs, env, continuation) -> (
      match rhs with
      | Anf.Atom atom -> loop (Return (eval_atom span env atom, continuation))
      | Anf.Tuple atoms ->
          let elems = Array.map (eval_atom span env) atoms in
          loop (Return (Value.tuple elems, continuation))
      | Anf.Array atoms ->
          let elems = Array.map (eval_atom span env) atoms in
          loop (Return (Value.VArray elems, continuation))
      | Anf.Record fields ->
          let entries =
            Array.map (fun (label, atom) -> (label, eval_atom span env atom)) fields
          in
          loop (Return (Value.record entries, continuation))
      | Anf.Row_extend (fields, base) ->
          let entries =
            Array.map (fun (label, atom) -> (label, eval_atom span env atom)) fields
          in
          let base = eval_atom span env base in
          loop
            (Return (protected span (fun () -> Value.extend base entries), continuation))
      | Anf.Row_update (base, fields) ->
          let base = eval_atom span env base in
          let entries =
            Array.map (fun (label, atom) -> (label, eval_atom span env atom)) fields
          in
          loop
            (Return (protected span (fun () -> Value.update base entries), continuation))
      | Anf.Row_remove (base, label) ->
          let base = eval_atom span env base in
          loop (Return (protected span (fun () -> Value.remove base label), continuation))
      | Anf.Poly (label, payload) ->
          loop (Return (Value.poly label (eval_atom span env payload), continuation))
      | Anf.Inject (label, payload) ->
          loop (Return (Value.inject label (eval_atom span env payload), continuation))
      | Anf.Project (projection, scrutinee) ->
          let value = eval_atom span env scrutinee in
          loop (Return (project span projection value, continuation))
      | Anf.Neg operand ->
          let value = eval_atom span env operand in
          loop (Return (negate span value, continuation))
      | Anf.Call (function_atom, argument_atom) ->
          let fn = eval_atom span env function_atom in
          let argument = eval_atom span env argument_atom in
          loop (Bounce (span, fn, argument, continuation))
      | Anf.Memo_apply (slot, view_slot, view_global, argument_atom) -> (
          match find_memo_slot env slot with
          | None -> runtime_error span "full view has no enclosing memo scope"
          | Some table -> (
              match Hashtbl.find_opt table view_slot with
              | Some value -> loop (Return (value, continuation))
              | None ->
                  let fn = eval_atom span env (Anf.Var (D.Global view_global)) in
                  let argument = eval_atom span env argument_atom in
                  loop
                    (Bounce (span, fn, argument, K_memo (view_slot, table) :: continuation)
                    )
            )
        )
    )
  | Bounce (span, fn, argument, continuation) -> (
      match fn with
      | Value.VNative exception_ -> (
          match exception_ with
          | Closure closure ->
              loop
                (Eval
                   ( closure.body,
                     bind_local closure.closure_env closure.parameter argument,
                     continuation
                   )
                )
          | Constructor state ->
              if state.remaining > 1 then
                let next =
                  {
                    constructor = state.constructor;
                    remaining = state.remaining - 1;
                    arguments = argument :: state.arguments;
                  }
                in
                loop (Return (Value.VNative (Constructor next), continuation))
              else
                let payload =
                  match state.arguments with
                  | [] -> argument
                  | reversed ->
                      let values = Array.make state.constructor.arity argument in
                      let rec fill i = function
                        | [] -> ()
                        | value :: rest ->
                            values.(i) <- value;
                            fill (i - 1) rest
                      in
                      fill (state.constructor.arity - 2) reversed;
                      Value.tuple values
                in
                let result =
                  if state.constructor.erased then payload
                  else Value.variant state.constructor.tag payload
                in
                loop (Return (result, continuation))
          | _ -> runtime_error span "value is not callable"
        )
      | Value.VFun1 fn ->
          loop (Return (protected span (fun () -> fn argument), continuation))
      | Value.VFun2 fn ->
          loop
            (Return
               ( Value.VFun1 (fun second -> protected span (fun () -> fn argument second)),
                 continuation
               )
            )
      | Value.VFun3 fn ->
          loop
            (Return
               ( Value.VFun2
                   (fun second third ->
                     protected span (fun () -> fn argument second third)
                   ),
                 continuation
               )
            )
      | Value.VFun4 fn ->
          loop
            (Return
               ( Value.VFun3
                   (fun second third fourth ->
                     protected span (fun () -> fn argument second third fourth)
                   ),
                 continuation
               )
            )
      | Value.VFunN _ ->
          runtime_error span "n-ary native function cannot be partially applied"
      | _ -> runtime_error span "value is not callable"
    )

(* -------------------------------------------------------------------------- *)
(* Modules and entry point                                                     *)
(* -------------------------------------------------------------------------- *)

let is_function_term (term : Anf.term) =
  match term.Anf.node with Anf.Return (Anf.Fun _) -> true | _ -> false

let eval_top globals term = loop (Eval (term, empty_env globals, []))

let callable = function
  | Value.VFun1 _ | Value.VFun2 _ | Value.VFun3 _ | Value.VFun4 _ | Value.VFunN _ -> true
  | Value.VNative exception_ -> (
      match exception_ with Closure _ | Constructor _ -> true | _ -> false
    )
  | _ -> false

let eval_modules ~entry ~print modules =
  let globals : (string * string, Value.value) Hashtbl.t = Hashtbl.create 128 in
  let prims = primitives ~print in
  let bind_global global value = Hashtbl.replace globals global value in
  let eval_and_bind (global, term) = bind_global global (eval_top globals term) in
  List.iter
    (fun (module_ : Anf.modul) ->
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Builtin (global, primitive, span) -> (
              match Hashtbl.find_opt prims primitive with
              | Some value -> bind_global global value
              | None ->
                  runtime_error span
                    (Printf.sprintf "unknown runtime primitive %s" primitive)
            )
          | Anf.Bindings (recursive, bindings) ->
              if recursive then (
                let functions, values =
                  List.partition (fun (_, term) -> is_function_term term) bindings
                in
                List.iter eval_and_bind functions;
                List.iter eval_and_bind values
              )
              else List.iter eval_and_bind bindings
        )
        module_.Anf.declarations
    )
    modules;
  let entry_span = Span.initial entry in
  match Hashtbl.find_opt globals (entry, "main") with
  | None ->
      runtime_error entry_span
        (Printf.sprintf "entry module %s has no 'main' binding" entry)
  | Some main ->
      if callable main then loop (Bounce (entry_span, main, Value.VUnit, [])) else main

let run ?print ~entry modules =
  let print = Option.value print ~default:print_string in
  try Ok (eval_modules ~entry ~print modules) with
  | Runtime_error (span, message) ->
      Error (Diagnostic.make Diagnostic.Runtime span message)
  | Value.Error message ->
      Error (Diagnostic.make Diagnostic.Runtime (Span.initial entry) message)
