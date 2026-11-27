(** Native OCaml code generation from the shared ANF IR.

    The emitted module registers one installer with {!Native_host.register_unit}; the
    installer rebuilds the world in exactly the order {!Eval.build_world} uses and
    evaluates each ANF term as a direct OCaml expression. Closures become real OCaml
    functions, so a [Tail_call] to a binding of an enclosing [Let_rec] compiles to a
    direct application and keeps native tail-call elimination. *)

module D = Decision_ir
module IntMap = Map.Make (Int)

type env = {
  vars : string IntMap.t;
  direct : string IntMap.t;
  self_cells : string IntMap.t;
}

let empty_env = { vars = IntMap.empty; direct = IntMap.empty; self_cells = IntMap.empty }
let local_name n = if n >= 0 then Printf.sprintf "vp%d" n else Printf.sprintf "vm%d" (-n)
let rec_name n = "__rec_" ^ local_name n
let index_suffix n = if n >= 0 then Printf.sprintf "%d" n else Printf.sprintf "m%d" (-n)
let memo_name n = "__memo_" ^ index_suffix n
let join_name n = "__join_" ^ index_suffix n
let capture_name n = "cap_" ^ index_suffix n

let span_expr (span : Span.t) =
  Printf.sprintf
    "(Span.make ~file:%S ~start_line:%d ~start_column:%d ~start_offset:%d ~end_line:%d \
     ~end_column:%d ~end_offset:%d)"
    (Span.file span) (Span.start_line span) (Span.start_column span)
    (Span.start_offset span) (Span.end_line span) (Span.end_column span)
    (Span.end_offset span)

let global_expr (module_name, name) = Printf.sprintf "(%S, %S)" module_name name
let symbol_expr symbol = Printf.sprintf "(Symbol.intern %S)" (Symbol.text symbol)

let literal_expr (literal : Core_ast.literal) =
  match literal with
  | Core_ast.L_unit -> "Core_ast.L_unit"
  | Core_ast.L_bool flag -> Printf.sprintf "Core_ast.L_bool %b" flag
  | Core_ast.L_int text -> Printf.sprintf "Core_ast.L_int %S" text
  | Core_ast.L_float text -> Printf.sprintf "Core_ast.L_float %S" text
  | Core_ast.L_string text -> Printf.sprintf "Core_ast.L_string %S" text

let test_expr (test : D.test) =
  let body =
    match test with
    | D.Literal_is literal ->
        Printf.sprintf "Decision_ir.Literal_is (%s)" (literal_expr literal)
    | D.Tag_is tag -> Printf.sprintf "Decision_ir.Tag_is %d" tag
    | D.Poly_is symbol ->
        Printf.sprintf "Decision_ir.Poly_is (Symbol.intern %S)" (Symbol.text symbol)
    | D.Typerep_is_con stamp -> Printf.sprintf "Decision_ir.Typerep_is_con %d" stamp
    | D.Typerep_is_app -> "Decision_ir.Typerep_is_app"
    | D.Typerep_is_row_type labels ->
        let labels =
          List.map
            (fun symbol -> Printf.sprintf "Symbol.intern %S" (Symbol.text symbol))
            labels
        in
        Printf.sprintf "Decision_ir.Typerep_is_row_type [ %s ]" (String.concat "; " labels)
  in
  "(" ^ body ^ ")"

let rec type_pattern_expr (pattern : D.type_pattern) =
  match pattern with
  | D.TP_var index -> Printf.sprintf "Decision_ir.TP_var %d" index
  | D.TP_con (stamp, name) -> Printf.sprintf "Decision_ir.TP_con (%d, %S)" stamp name
  | D.TP_app (head, argument) ->
      Printf.sprintf "Decision_ir.TP_app (%s, %s)" (type_pattern_expr head)
        (type_pattern_expr argument)
  | D.TP_row_type fields ->
      let fields =
        List.map
          (fun (label, field) -> Printf.sprintf "(%S, %s)" label (type_pattern_expr field))
          fields
      in
      Printf.sprintf "Decision_ir.TP_row_type [ %s ]" (String.concat "; " fields)
  | D.TP_row_proto elements ->
      Printf.sprintf "Decision_ir.TP_row_proto [ %s ]"
        (String.concat "; " (List.map type_pattern_expr elements))

let dispatch_entry_expr (entry : D.dispatch_entry) =
  Printf.sprintf "{ Decision_ir.node = [ %s ]; handler = %s; override = %b }"
    (String.concat "; " (List.map type_pattern_expr entry.node))
    (global_expr entry.handler) entry.override

let projection_expr (projection : D.projection) =
  let body =
    match projection with
    | D.Tuple_item index -> Printf.sprintf "Decision_ir.Tuple_item %d" index
    | D.Field (label, depth) ->
        Printf.sprintf "Decision_ir.Field (%s, %d)" (symbol_expr label) depth
    | D.Constructor_arg (arity, index) ->
        Printf.sprintf "Decision_ir.Constructor_arg (%d, %d)" arity index
    | D.Payload -> "Decision_ir.Payload"
    | D.Row_rest labels ->
        Printf.sprintf "Decision_ir.Row_rest [ %s ]"
          (String.concat "; " (List.map symbol_expr labels))
    | D.Peel label -> Printf.sprintf "Decision_ir.Peel %s" (symbol_expr label)
    | D.Typerep_app_fun -> "Decision_ir.Typerep_app_fun"
    | D.Typerep_app_arg -> "Decision_ir.Typerep_app_arg"
    | D.Typerep_row_item index -> Printf.sprintf "Decision_ir.Typerep_row_item %d" index
    | D.Typerep_row_type_field label ->
        Printf.sprintf "Decision_ir.Typerep_row_type_field %s" (symbol_expr label)
    | D.Typerep_row_type_rest label ->
        Printf.sprintf "Decision_ir.Typerep_row_type_rest %s" (symbol_expr label)
    | D.Any_rep -> "Decision_ir.Any_rep"
    | D.Any_dicts -> "Decision_ir.Any_dicts"
    | D.Any_payload -> "Decision_ir.Any_payload"
    | D.Typerep_row_proto_remove _ ->
        (* An expression-only node; [Eval.project] rejects it at runtime. *)
        "Decision_ir.Payload"
  in
  "(" ^ body ^ ")"

let is_function_term (term : Anf.term) =
  match term.Anf.node with Anf.Return (Anf.Fun _) -> true | _ -> false

let bind_var env local name =
  {
    env with
    vars = IntMap.add local name env.vars;
    self_cells = IntMap.remove local env.self_cells;
  }

let rec gen_atom_raw env span (atom : Anf.atom) =
  match atom with
  | Anf.Var (D.Local local) -> (
      match IntMap.find_opt local env.vars with
      | Some name -> name
      | None ->
          Printf.sprintf "Native_host.fail %s %S" (span_expr span)
            (Printf.sprintf "unbound local %d at runtime" local)
    )
  | Anf.Var (D.Global global) ->
      Printf.sprintf "Native_host.resolve world slots %s %s" (span_expr span)
        (global_expr global)
  | Anf.Literal literal ->
      Printf.sprintf "Eval.protected %s (fun () -> Value.literal (%s))" (span_expr span)
        (literal_expr literal)
  | Anf.Constructor constructor ->
      Printf.sprintf
        "Native_host.constructor { Decision_ir.tag = %d; arity = %d; source_arity = %d; \
         name = %S; erased = %b }"
        constructor.tag constructor.arity constructor.source_arity constructor.name
        constructor.erased
  | Anf.Fun (parameter, body) ->
      let body = gen_term (bind_var env parameter (local_name parameter)) body in
      Printf.sprintf "Value.VFun1 (fun %s -> %s)" (local_name parameter) body
  | Anf.Method_stub (slot, captures) ->
      let values =
        List.map
          (fun local ->
            match IntMap.find_opt local env.self_cells with
            | Some cell -> Printf.sprintf "Value.VSelf %s" cell
            | None -> (
                match IntMap.find_opt local env.vars with
                | Some name -> name
                | None ->
                    Printf.sprintf "Native_host.fail %s %S" (span_expr span)
                      (Printf.sprintf "method capture %d is not bound" local)
              )
          )
          captures
      in
      Printf.sprintf "Native_host.method_stub world %s [| %s |]" (global_expr slot)
        (String.concat "; " values)

and gen_atom env span atom = "(" ^ gen_atom_raw env span atom ^ ")"

and gen_term env (term : Anf.term) =
  let span = term.Anf.span in
  match term.Anf.node with
  | Anf.Return atom -> gen_atom env span atom
  | Anf.Let (local, rhs, body) ->
      let rhs = gen_rhs env span rhs in
      let body = gen_term (bind_var env local (local_name local)) body in
      Printf.sprintf "(let %s = %s in %s)" (local_name local) rhs body
  | Anf.Let_rec (bindings, body) -> gen_let_rec env span bindings body
  | Anf.If (condition, then_, else_) ->
      Printf.sprintf "(if Native_host.truthy %s %s then %s else %s)" (span_expr span)
        (gen_atom env span condition) (gen_term env then_) (gen_term env else_)
  | Anf.Test (test, scrutinee, then_, else_) ->
      Printf.sprintf "(if Native_host.test_value %s %s %s then %s else %s)"
        (span_expr span) (test_expr test) (gen_atom env span scrutinee)
        (gen_term env then_) (gen_term env else_)
  | Anf.Tail_call (function_atom, argument_atom) -> (
      match function_atom with
      | Anf.Var (D.Local local) when IntMap.mem local env.direct ->
          Printf.sprintf "%s %s"
            (IntMap.find local env.direct)
            (gen_atom env span argument_atom)
      | _ ->
          Printf.sprintf "Native_host.call1 world %s %s"
            (gen_atom env span function_atom)
            (gen_atom env span argument_atom)
    )
  | Anf.Join (label, parameter, target, main) -> (
      match parameter with
      | None ->
          Printf.sprintf "(let %s () = %s in %s)" (join_name label) (gen_term env target)
            (gen_term env main)
      | Some parameter ->
          Printf.sprintf "(let %s %s = %s in %s)" (join_name label) (local_name parameter)
            (gen_term (bind_var env parameter (local_name parameter)) target)
            (gen_term env main)
    )
  | Anf.Jump (label, argument) -> (
      match argument with
      | None -> Printf.sprintf "%s ()" (join_name label)
      | Some atom -> Printf.sprintf "%s %s" (join_name label) (gen_atom env span atom)
    )
  | Anf.Memo_scope (slot, body) ->
      Printf.sprintf "(let %s = Hashtbl.create 4 in %s)" (memo_name slot)
        (gen_term env body)
  | Anf.Fail message -> Printf.sprintf "Native_host.fail %s %S" (span_expr span) message

and gen_let_rec env span bindings body =
  if bindings = [] then gen_term env body
  else if
    not
      (List.for_all
         (fun (_, atom) -> match atom with Anf.Fun _ -> true | _ -> false)
         bindings
      )
  then
    Printf.sprintf "Native_host.fail %s %S" (span_expr span)
      "recursive binding is not a function"
  else
    let env_rec =
      List.fold_left
        (fun acc (local, _) ->
          let acc =
            bind_var acc local (Printf.sprintf "Value.VFun1 %s" (rec_name local))
          in
          { acc with direct = IntMap.add local (rec_name local) acc.direct }
        )
        env bindings
    in
    let binding_text =
      List.map
        (fun (local, atom) ->
          match atom with
          | Anf.Fun (parameter, function_body) ->
              let function_env = bind_var env_rec parameter (local_name parameter) in
              Printf.sprintf "%s %s = %s" (rec_name local) (local_name parameter)
                (gen_term function_env function_body)
          | _ -> assert false
        )
        bindings
    in
    Printf.sprintf "(let rec %s in %s)"
      (String.concat " and " binding_text)
      (gen_term env_rec body)

and gen_rhs env span (rhs : Anf.rhs) =
  let atoms_array atoms =
    Printf.sprintf "[|%s|]"
      (String.concat "; " (List.map (gen_atom env span) (Array.to_list atoms)))
  in
  let atoms_list atoms =
    Printf.sprintf "[|%s|]" (String.concat "; " (List.map (gen_atom env span) atoms))
  in
  let field_atoms fields =
    Printf.sprintf "[|%s|]"
      (String.concat "; "
         (Array.to_list
            (Array.map
               (fun (symbol, atom) ->
                 Printf.sprintf "(%s, %s)" (symbol_expr symbol) (gen_atom env span atom)
               )
               fields
            )
         )
      )
  in
  let protected body =
    Printf.sprintf "Eval.protected %s (fun () -> %s)" (span_expr span) body
  in
  match rhs with
  | Anf.Atom atom -> gen_atom env span atom
  | Anf.Method_stub _ ->
      Printf.sprintf "Native_host.fail %s %S" (span_expr span)
        "method stub in rhs position"
  | Anf.Dispatch (id, reps, evidence, values) ->
      Printf.sprintf "Native_host.dispatch world %d %s %s %s" id (atoms_list reps)
        (atoms_list evidence) (atoms_list values)
  | Anf.Tuple atoms -> Printf.sprintf "Value.tuple %s" (atoms_array atoms)
  | Anf.Array atoms -> Printf.sprintf "Value.VArray %s" (atoms_array atoms)
  | Anf.Record fields -> Printf.sprintf "Value.record %s" (field_atoms fields)
  | Anf.Row_extend (fields, base) ->
      protected
        (Printf.sprintf "Value.extend %s %s" (gen_atom env span base) (field_atoms fields))
  | Anf.Row_update (base, fields) ->
      protected
        (Printf.sprintf "Value.update %s %s" (gen_atom env span base) (field_atoms fields))
  | Anf.Row_remove (base, symbol) ->
      protected
        (Printf.sprintf "Value.remove %s %s" (gen_atom env span base) (symbol_expr symbol))
  | Anf.Make_dict (supers, methods) ->
      Printf.sprintf "Native_host.make_dict world %s %s" (atoms_array supers)
        (atoms_array methods)
  | Anf.Make_rec_dict (self, captures, supers, methods) ->
      gen_make_rec_dict env span self captures supers methods
  | Anf.Dict_super (dictionary, index) ->
      protected
        (Printf.sprintf "Value.dict_super %s %d" (gen_atom env span dictionary) index)
  | Anf.Dict_method (dictionary, index) ->
      protected
        (Printf.sprintf "Value.dict_method %s %d" (gen_atom env span dictionary) index)
  | Anf.Make_once atom ->
      Printf.sprintf "Value.once (fun () -> Native_host.call1 world %s Value.VUnit)"
        (gen_atom env span atom)
  | Anf.Force_once atom ->
      protected (Printf.sprintf "Value.force_cell %s" (gen_atom env span atom))
  | Anf.Row_dict_empty -> "Value.row_dict_empty"
  | Anf.Row_dict_extend (symbol, field, tail) ->
      protected
        (Printf.sprintf "Value.row_dict_extend %s %s %s" (symbol_expr symbol)
           (gen_atom env span field) (gen_atom env span tail)
        )
  | Anf.Row_dict_super (dictionary, index) ->
      protected
        (Printf.sprintf "Value.row_dict_super %d %s" index (gen_atom env span dictionary))
  | Anf.Row_dict_field (symbol, dictionary) ->
      protected
        (Printf.sprintf "Value.row_dict_field %s %s" (symbol_expr symbol)
           (gen_atom env span dictionary)
        )
  | Anf.Row_dict_rest (symbol, dictionary) ->
      protected
        (Printf.sprintf "Value.row_dict_rest %s %s" (symbol_expr symbol)
           (gen_atom env span dictionary)
        )
  | Anf.Typerep_con (stamp, name) -> Printf.sprintf "Value.typerep_con %d %S" stamp name
  | Anf.Typerep_app (function_atom, argument_atom) ->
      protected
        (Printf.sprintf "Value.typerep_app %s %s"
           (gen_atom env span function_atom)
           (gen_atom env span argument_atom)
        )
  | Anf.Typerep_row_type fields ->
      protected
        (Printf.sprintf "Value.typerep_row_type [|%s|]"
           (String.concat "; "
              (Array.to_list
                 (Array.map
                    (fun (symbol, atom) ->
                      Printf.sprintf "(%S, %s)" (Symbol.text symbol)
                        (gen_atom env span atom)
                    )
                    fields
                 )
              )
           )
        )
  | Anf.Typerep_row_proto elements ->
      protected (Printf.sprintf "Value.typerep_row_proto %s" (atoms_array elements))
  | Anf.Typerep_row_type_extend (symbol, field, tail) ->
      protected
        (Printf.sprintf "Value.typerep_row_type_extend %s %s %s" (symbol_expr symbol)
           (gen_atom env span field) (gen_atom env span tail)
        )
  | Anf.Typerep_row_proto_extend (proto, tail) ->
      protected
        (Printf.sprintf "Value.typerep_row_proto_extend %s %s" (gen_atom env span proto)
           (gen_atom env span tail)
        )
  | Anf.Typerep_same (left, right) ->
      Printf.sprintf "Value.VBool (%s)"
        (protected
           (Printf.sprintf "Value.typerep_same %s %s" (gen_atom env span left)
              (gen_atom env span right)
           )
        )
  | Anf.Proto_dict_empty -> "Value.proto_dict_empty"
  | Anf.Proto_dict_extend (proto, entry, tail) ->
      protected
        (Printf.sprintf "Value.proto_dict_extend (Value.as_typerep %S %s) %s %s"
           "protocol row extension" (gen_atom env span proto) (gen_atom env span entry)
           (gen_atom env span tail)
        )
  | Anf.Proto_dict_find (proto, dictionary) ->
      protected
        (Printf.sprintf "Value.proto_dict_find (Value.as_typerep %S %s) %s"
           "protocol row lookup" (gen_atom env span proto)
           (gen_atom env span dictionary)
        )
  | Anf.Proto_dict_remove (proto, dictionary) ->
      protected
        (Printf.sprintf "Value.proto_dict_remove (Value.as_typerep %S %s) %s"
           "protocol row removal" (gen_atom env span proto)
           (gen_atom env span dictionary)
        )
  | Anf.Typerep_row_proto_remove (proto, row) ->
      protected
        (Printf.sprintf "Value.typerep_row_proto_remove %s %s" (gen_atom env span proto)
           (gen_atom env span row)
        )
  | Anf.Poly (symbol, payload) ->
      Printf.sprintf "Value.poly %s %s" (symbol_expr symbol) (gen_atom env span payload)
  | Anf.Inject (symbol, payload) ->
      Printf.sprintf "Value.inject %s %s" (symbol_expr symbol) (gen_atom env span payload)
  | Anf.Project (projection, scrutinee) -> (
      match projection with
      | D.Typerep_row_proto_remove _ ->
          Printf.sprintf "(let _ = %s in Native_host.fail %s %S)"
            (gen_atom env span scrutinee) (span_expr span)
            "protocol row removal is an expression, not a projection"
      | _ ->
          Printf.sprintf "Native_host.project_value %s %s %s" (span_expr span)
            (projection_expr projection) (gen_atom env span scrutinee)
    )
  | Anf.Neg atom ->
      Printf.sprintf "Native_host.negate %s %s" (span_expr span) (gen_atom env span atom)
  | Anf.Call (function_atom, argument_atom) ->
      Printf.sprintf "Native_host.call1 world %s %s"
        (gen_atom env span function_atom)
        (gen_atom env span argument_atom)
  | Anf.Memo_apply (slot, view_slot, view_global, argument_atom) ->
      Printf.sprintf "Native_host.memo_get_or_set world %s %d %s %s" (memo_name slot)
        view_slot (global_expr view_global)
        (gen_atom env span argument_atom)

and gen_make_rec_dict env span self captures supers methods =
  let cell_name = "__self_" ^ index_suffix self in
  let inner =
    {
      env with
      vars = IntMap.add self (Printf.sprintf "(!%s)" cell_name) env.vars;
      self_cells = IntMap.add self cell_name env.self_cells;
    }
  in
  let inner =
    List.fold_left
      (fun acc (slot, _) -> bind_var acc slot (capture_name slot))
      inner captures
  in
  let cap_bindings =
    List.map
      (fun (slot, atom) ->
        Printf.sprintf
          "let %s = Value.once (fun () -> Native_host.call1 world %s Value.VUnit) in "
          (capture_name slot) (gen_atom inner span atom)
      )
      captures
  in
  let supers_text =
    Printf.sprintf "[|%s|]" (String.concat "; " (List.map (gen_atom inner span) supers))
  in
  let methods_text =
    Printf.sprintf "[|%s|]" (String.concat "; " (List.map (gen_atom inner span) methods))
  in
  Printf.sprintf
    "(let %s = ref Value.VUnit in %slet dict = Value.make_dict (Array.map (fun fn () -> \
     Native_host.call1 world fn Value.VUnit) %s) %s in %s := dict; dict)"
    cell_name
    (String.concat "" cap_bindings)
    supers_text methods_text cell_name

(* -------------------------------------------------------------------------- *)
(* Module emission                                                            *)
(* -------------------------------------------------------------------------- *)

let emit_modules (modules : Anf.modul list) =
  let buffer = Buffer.create 65536 in
  let first = ref true in
  let stmt text =
    if !first then first := false else Buffer.add_string buffer ";\n";
    Buffer.add_string buffer "  ";
    Buffer.add_string buffer text
  in
  Buffer.add_string buffer "open Mafuyu_lang\n";
  Buffer.add_string buffer
    "let () = Native_host.register_unit (fun world ->\n\
    \  let slots = Native_host.create_slots () in\n";
  (* Dispatch tables from every module are registered before any body runs. *)
  List.iter
    (fun (module_ : Anf.modul) ->
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Dispatch_table (id, entries) ->
              stmt
                (Printf.sprintf "Native_host.register_dispatch world %d [ %s ]" id
                   (String.concat "; " (List.map dispatch_entry_expr entries))
                )
          | Anf.Builtin _ | Anf.Bindings _ | Anf.Dictionaries _ -> ()
        )
        module_.Anf.declarations
    )
    modules;
  List.iter
    (fun (module_ : Anf.modul) ->
      (* Primitive bindings are available before any dictionary is built. *)
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Builtin (global, primitive, _span) ->
              stmt
                (Printf.sprintf "Native_host.install_primitive world slots %s %S"
                   (global_expr global) primitive
                )
          | Anf.Bindings _ | Anf.Dictionaries _ | Anf.Dispatch_table _ -> ()
        )
        module_.Anf.declarations;
      (* Two-step initialization: every slot is allocated before any body runs. *)
      let dictionaries =
        List.filter_map
          (fun (top : Anf.top) ->
            match top with Anf.Dictionaries entries -> Some entries | _ -> None
          )
          module_.Anf.declarations
        |> List.concat
      in
      List.iter
        (fun (global, _) ->
          stmt (Printf.sprintf "Native_host.allocate_slot slots %s" (global_expr global))
        )
        dictionaries;
      List.iter
        (fun (global, term) ->
          stmt
            (Printf.sprintf "Native_host.assign_slot slots %s (%s)" (global_expr global)
               (gen_term empty_env term)
            )
        )
        dictionaries;
      (* Ordinary values run only after the module's dictionary slots are populated. *)
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Bindings (recursive, bindings) ->
              let ordered =
                if recursive then
                  let functions, values =
                    List.partition (fun (_, term) -> is_function_term term) bindings
                  in
                  functions @ values
                else bindings
              in
              List.iter
                (fun (global, term) ->
                  stmt
                    (Printf.sprintf "Native_host.bind_global world %s (%s)"
                       (global_expr global) (gen_term empty_env term)
                    )
                )
                ordered
          | Anf.Builtin _ | Anf.Dictionaries _ | Anf.Dispatch_table _ -> ()
        )
        module_.Anf.declarations
    )
    modules;
  if !first then Buffer.add_string buffer "  ())\n"
  else Buffer.add_string buffer ";\n  ())\n";
  Buffer.contents buffer
