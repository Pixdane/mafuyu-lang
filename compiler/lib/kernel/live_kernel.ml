(* Layer 4: live kernel coordinator.

   Ties together the live bytecode VM ([Vm_eval]), the bilateral dependency
   graph ([Live_graph]), the state store ([State_store]), the contract-hash
   migration engine ([Migrate_engine]), and the suspension/restart manager
   ([Restart_mgr]).  Layer 1-3 compilation is supplied through a clean
   [compiler_hooks] record so this module does not depend on [mafuyu_elab] or
   [mafuyu_syntax]. *)

module Rt = Mafuyu_runtime
module SSet = Symbol.Set
module SMap = Symbol.Map

let diag ?(stage = Diagnostic.Elaborate) ?(span = Span.dummy) message :
    Diagnostic.t =
  { Diagnostic.stage; span; message }

(* ------------------------------------------------------------------ *)
(* Compiler hooks                                                      *)
(* ------------------------------------------------------------------ *)

type lowered_def = {
  ld_sym : Symbol.t;
  ld_decl : Anf_ir.anf_fun_decl option;
  ld_core : Core_ir.definition option;
  ld_nominal : Core_ir.nominal option;
  ld_is_total : bool;
  ld_declared_total : bool;
  ld_abi_hash : Digest.t option;
  ld_sig_hash : Digest.t option;
  ld_definitional_hash : Digest.t option;
  ld_runtime_deps : SSet.t;
  ld_compile_time_deps : SSet.t;
  ld_epoch_unfolded_deps : SSet.t;
  ld_layouts : (Symbol.t * Anf_ir.type_layout) list;
}

type lowered_state = {
  ls_sym : Symbol.t;
  ls_type : Core_ir.tm option;
  ls_type_repr : string option;
  ls_abi_hash : Digest.t;
  ls_init : Anf_ir.anf_expr;
}

type lowered_module = {
  lm_anf : Anf_ir.modul;
  lm_defs : lowered_def list;
  lm_states : lowered_state list;
  lm_nominals : Core_ir.nominal list;
  lm_env : Core_env.t option;
}

type lowered_expr = {
  le_expr : Anf_ir.anf_expr;
  le_sym : Symbol.t option;
  le_type : Core_ir.tm option;
  le_type_repr : string;
  le_abi_hash : Digest.t option;
}

type compiler_hooks = {
  compile_def :
    file:string -> def_name:string -> source:string ->
    (lowered_def, Diagnostic.t list) result;
  compile_module :
    file:string -> source:string -> (lowered_module, Diagnostic.t list) result;
  compile_expr :
    module_path:string list -> expr_source:string ->
    (lowered_expr, Diagnostic.t list) result;
  recheck_defs :
    Symbol.t list -> (lowered_def list * Diagnostic.t list) option;
  check_invariants : Symbol.t -> Obj.t -> (unit, string) result;
  eval_default : Core_ir.tm -> Obj.t option;
  render_value : Obj.t -> Core_ir.tm option -> string option;
}

let default_hooks () : compiler_hooks =
  {
    compile_def =
      (fun ~file:_ ~def_name:_ ~source:_ ->
        Error [ diag "no compiler_hooks.compile_def configured" ]);
    compile_module =
      (fun ~file:_ ~source:_ ->
        Error [ diag "no compiler_hooks.compile_module configured" ]);
    compile_expr =
      (fun ~module_path:_ ~expr_source:_ ->
        Error [ diag "no compiler_hooks.compile_expr configured" ]);
    recheck_defs = (fun _ -> None);
    check_invariants = (fun _ _ -> Ok ());
    eval_default = (fun _ -> None);
    render_value = (fun _ _ -> None);
  }

let lowered_def_of_decl ?(core : Core_ir.definition option)
    ?(nominal : Core_ir.nominal option) ?(is_total = true) ?declared_total
    ?(abi_hash : Digest.t option) ?(sig_hash : Digest.t option)
    ?(definitional_hash : Digest.t option) ?(runtime_deps = SSet.empty)
    ?(compile_time_deps = SSet.empty) ?(epoch_unfolded_deps = SSet.empty)
    ?(layouts = []) (decl : Anf_ir.anf_fun_decl) : lowered_def =
  let declared_total = Option.value declared_total ~default:is_total in
  let sig_h =
    match (sig_hash, core) with
    | Some d, _ -> d
    | None, Some c -> Live_graph.sig_hash_of_def c
    | None, None -> decl.Anf_ir.abi_hash
  in
  let def_h =
    match (definitional_hash, core) with
    | Some d, _ -> d
    | None, Some c -> Live_graph.definitional_hash_of_def c
    | None, None -> Live_graph.definitional_hash_of_anf_decl decl
  in
  let abi = Option.value abi_hash ~default:decl.Anf_ir.abi_hash in
  {
    ld_sym = decl.Anf_ir.sym;
    ld_decl = Some decl;
    ld_core = core;
    ld_nominal = nominal;
    ld_is_total = is_total;
    ld_declared_total = declared_total;
    ld_abi_hash = Some abi;
    ld_sig_hash = Some sig_h;
    ld_definitional_hash = Some def_h;
    ld_runtime_deps = runtime_deps;
    ld_compile_time_deps = compile_time_deps;
    ld_epoch_unfolded_deps = epoch_unfolded_deps;
    ld_layouts = layouts;
  }

let lowered_def_of_nominal ?(core : Core_ir.definition option) ?(is_total = true)
    ?declared_total ?(abi_hash : Digest.t option) ?(sig_hash : Digest.t option)
    ?(definitional_hash : Digest.t option) ?(runtime_deps = SSet.empty)
    ?(compile_time_deps = SSet.empty) ?(epoch_unfolded_deps = SSet.empty)
    ?(layouts = []) (nominal : Core_ir.nominal) : lowered_def =
  let sig_h =
    match (sig_hash, core) with
    | Some d, _ -> d
    | None, Some c -> Live_graph.sig_hash_of_def c
    | None, None -> Digest.string ("nominal|" ^ Symbol.qualified nominal.Core_ir.nominal_sym)
  in
  let def_h =
    match (definitional_hash, core) with
    | Some d, _ -> d
    | None, Some c -> Live_graph.definitional_hash_of_def c
    | None, None -> Digest.string ("nominal-def|" ^ Symbol.qualified nominal.Core_ir.nominal_sym)
  in
  let abi =
    Option.value abi_hash
      ~default:(Digest.string ("nominal|" ^ Symbol.qualified nominal.Core_ir.nominal_sym))
  in
  {
    ld_sym = nominal.Core_ir.nominal_sym;
    ld_decl = None;
    ld_core = core;
    ld_nominal = Some nominal;
    ld_is_total = is_total;
    ld_declared_total = Option.value declared_total ~default:is_total;
    ld_abi_hash = Some abi;
    ld_sig_hash = Some sig_h;
    ld_definitional_hash = Some def_h;
    ld_runtime_deps = runtime_deps;
    ld_compile_time_deps = compile_time_deps;
    ld_epoch_unfolded_deps = epoch_unfolded_deps;
    ld_layouts = layouts;
  }

let lowered_state_of_decl ~sym ~abi_hash init : lowered_state =
  { ls_sym = sym; ls_type = None; ls_type_repr = None; ls_abi_hash = abi_hash; ls_init = init }

let lowered_module_of_anf ?(defs : lowered_def list option)
    ?(states : lowered_state list option) ?(nominals : Core_ir.nominal list = [])
    ?(env : Core_env.t option) (anf : Anf_ir.modul) : lowered_module =
  let defs =
    match defs with
    | Some ds -> ds
    | None -> List.map (fun d -> lowered_def_of_decl d) anf.Anf_ir.funs
  in
  let states =
    match states with
    | Some ss -> ss
    | None ->
        List.map
          (fun (sym, abi, init) -> lowered_state_of_decl ~sym ~abi_hash:abi init)
          anf.Anf_ir.states
  in
  { lm_anf = anf; lm_defs = defs; lm_states = states; lm_nominals = nominals; lm_env = env }

let lowered_expr_of_anf ?(sym : Symbol.t option) ?(type_ : Core_ir.tm option)
    ?(type_repr = "") ?(abi_hash : Digest.t option) (expr : Anf_ir.anf_expr) :
    lowered_expr =
  { le_expr = expr; le_sym = sym; le_type = type_; le_type_repr = type_repr; le_abi_hash = abi_hash }

(* ------------------------------------------------------------------ *)
(* Kernel state                                                        *)
(* ------------------------------------------------------------------ *)

type def_info = {
  di_sym : Symbol.t;
  mutable di_decl : Anf_ir.anf_fun_decl option;
  mutable di_core : Core_ir.definition option;
  mutable di_module_path : string list;
  mutable di_file : string option;
  mutable di_declared_total : bool;
  mutable di_is_total : bool;
  mutable di_abi_hash : Digest.t;
  mutable di_sig_hash : Digest.t;
  mutable di_definitional_hash : Digest.t;
  mutable di_status : Sym_cell.def_status;
}

type module_info = {
  mi_path : string list;
  mi_file : string;
  mutable mi_defs : Symbol.t list;
  mutable mi_nominals : Symbol.t list;
  mutable mi_states : Symbol.t list;
}

type t = {
  hooks : compiler_hooks;
  vm : Vm_eval.t;
  graph : Live_graph.t;
  store : State_store.t;
  restarts : Restart_mgr.t;
  mutable env : Core_env.t;
  mutable nominals : Core_ir.nominal SMap.t;
  defs : (int, def_info) Hashtbl.t;
  modules_by_path : (string, module_info) Hashtbl.t;
  modules_by_file : (string, module_info) Hashtbl.t;
  entry_suspensions : (string, int) Hashtbl.t;
  mutable trace_listener : (Symbol.t -> Sym_cell.trace_event -> unit) option;
  suspended_listener_ref : (Restart_mgr.view -> unit) option ref;
}

let create ?(env = Core_env.empty []) ?(hooks = default_hooks ())
    ?(on_trace : (Symbol.t -> Sym_cell.trace_event -> unit) option)
    ?(on_suspended : (Restart_mgr.view -> unit) option) () : t =
  let vm = Vm_eval.create_vm () in
  let graph = Live_graph.create () in
  let store = State_store.create () in
  let suspended_ref = ref on_suspended in
  let restarts =
    Restart_mgr.create
      ~on_suspended:(fun v ->
        match !suspended_ref with Some f -> f v | None -> ())
      ~lookup:(fun sym ->
        match Sym_cell.Registry.find vm.vm_registry sym with
        | None -> None
        | Some cell -> Some (Atomic.get cell.Sym_cell.version))
      ()
  in
  let k =
    {
      hooks;
      vm;
      graph;
      store;
      restarts;
      env;
      nominals = SMap.empty;
      defs = Hashtbl.create 64;
      modules_by_path = Hashtbl.create 16;
      modules_by_file = Hashtbl.create 16;
      entry_suspensions = Hashtbl.create 8;
      trace_listener = on_trace;
      suspended_listener_ref = suspended_ref;
    }
  in
  State_store.set_renderer store (fun v ty ->
      match hooks.render_value v ty with
      | Some s -> s
      | None -> State_store.value_repr_with_env k.env v ty);
  k

let set_suspended_handler (k : t) (f : (Restart_mgr.view -> unit) option) =
  k.suspended_listener_ref := f

let set_trace_listener (k : t) (f : (Symbol.t -> Sym_cell.trace_event -> unit) option) =
  k.trace_listener <- f

let current_epoch () = Rt.Kernel_state.current_epoch ()

let fresh_fiber_ctx () =
  Rt.Fiber_ctx.make ~birth_epoch:(current_epoch ()) ~fork_depth:0 ()

let with_fresh_fiber f =
  let ctx = fresh_fiber_ctx () in
  Rt.Fiber_ctx.with_current ctx f

let def_span (ld : lowered_def) =
  match ld.ld_core with
  | Some c -> c.Core_ir.def_span
  | None -> Span.dummy

let def_module_path (ld : lowered_def) =
  match ld.ld_decl with
  | Some d -> d.Anf_ir.sym.Symbol.module_path
  | None -> ld.ld_sym.Symbol.module_path

let effective_sig_hash (ld : lowered_def) =
  match (ld.ld_sig_hash, ld.ld_core) with
  | Some d, _ -> d
  | None, Some c -> Live_graph.sig_hash_of_def c
  | None, None -> (
      match ld.ld_decl with
      | Some d -> d.Anf_ir.abi_hash
      | None -> Digest.string (Symbol.qualified ld.ld_sym))

let effective_def_hash (ld : lowered_def) =
  match (ld.ld_definitional_hash, ld.ld_core) with
  | Some d, _ -> d
  | None, Some c -> Live_graph.definitional_hash_of_def c
  | None, None -> (
      match ld.ld_decl with
      | Some d -> Live_graph.definitional_hash_of_anf_decl d
      | None -> Digest.string (Symbol.qualified ld.ld_sym))

let effective_abi_hash (ld : lowered_def) =
  match ld.ld_decl with
  | Some d -> Some d.Anf_ir.abi_hash
  | None -> ld.ld_abi_hash

let runtime_deps_of_ld (ld : lowered_def) =
  let base =
    match ld.ld_decl with
    | Some d -> Live_graph.runtime_deps_of_decl d
    | None -> SSet.empty
  in
  SSet.union base ld.ld_runtime_deps

let compile_time_deps_of_ld (ld : lowered_def) =
  let base =
    match ld.ld_core with
    | Some c -> Live_graph.compile_time_deps_of_core c
    | None -> SSet.empty
  in
  SSet.remove ld.ld_sym (SSet.union base ld.ld_compile_time_deps)

let find_def_info (k : t) (sym : Symbol.t) = Hashtbl.find_opt k.defs sym.Symbol.id

let known_symbols (k : t) : Symbol.t list =
  let seen = Hashtbl.create 64 in
  let add s =
    if not (Hashtbl.mem seen s.Symbol.id) then Hashtbl.add seen s.Symbol.id s
  in
  Sym_cell.Registry.fold k.vm.vm_registry ~init:() ~f:(fun cell () ->
      add cell.Sym_cell.sym);
  Hashtbl.iter (fun _ di -> add di.di_sym) k.defs;
  SMap.iter (fun sym _ -> add sym) k.nominals;
  List.iter (fun (s : State_store.slot) -> add s.State_store.slot_sym)
    (State_store.all_slots k.store);
  Hashtbl.fold (fun _ s acc -> s :: acc) seen []

let symbol_matches (sym : Symbol.t) (name : string) =
  String.equal (Symbol.qualified sym) name
  || String.equal sym.Symbol.orig_name name
  || (let q = Symbol.qualified sym in
      String.length q > String.length name
      && String.equal
           (String.sub q (String.length q - String.length name) (String.length name))
           name
      && q.[String.length q - String.length name - 1] = '.')

let resolve_symbol (k : t) (name : string) : (Symbol.t, string) result =
  let syms = known_symbols k in
  let exact = List.filter (fun s -> String.equal (Symbol.qualified s) name) syms in
  match exact with
  | [ s ] -> Ok s
  | _ :: _ :: _ -> Error ("ambiguous symbol " ^ name)
  | [] -> (
      let matches = List.filter (fun s -> symbol_matches s name) syms in
      match matches with
      | [ s ] -> Ok s
      | [] -> Error ("unknown symbol " ^ name)
      | _ -> Error ("ambiguous symbol " ^ name))

let render_value (k : t) (v : Obj.t) (ty : Core_ir.tm option) : string =
  match k.hooks.render_value v ty with
  | Some s -> s
  | None -> State_store.value_repr_with_env k.env v ty

let is_closed_concrete (k : t) (ty : Core_ir.tm) : bool =
  let ty = State_store.normalize_type k.env ty in
  match ty with
  | Core_ir.CPi _ -> false
  | _ -> SSet.is_empty (Core_term.free_vars ty)

(* ------------------------------------------------------------------ *)
(* State contract hashing and migration                                *)
(* ------------------------------------------------------------------ *)

let state_contract_hash ~(env : Core_env.t) ~(contracts : Live_graph.type_contract SMap.t)
    ?(abi = Digest.string "") (ty_opt : Core_ir.tm option) (type_repr : string) :
    Digest.t =
  match ty_opt with
  | None -> Digest.string ("state-abi|" ^ type_repr ^ "|" ^ Digest.to_hex abi)
  | Some ty ->
      let ty_n = State_store.normalize_type env ty in
      let base = Lower_anf.abi_hash_of_ty ty_n in
      let nominal_part =
        match ty_n with
        | Core_ir.CTyCon (sym, _, _) -> (
            match SMap.find_opt sym contracts with
            | Some c -> Digest.to_hex c.Live_graph.type_contract_hash
            | None -> "")
        | _ -> ""
      in
      Digest.string
        ("state|" ^ State_store.repr_of_type env ty_n ^ "|" ^ Digest.to_hex base
       ^ "|" ^ nominal_part)

let has_changed_nominal ~(env : Core_env.t)
    ~(old_contracts : Live_graph.type_contract SMap.t)
    ~(new_contracts : Live_graph.type_contract SMap.t) (ty : Core_ir.tm) : bool =
  let noms = State_store.nominals_in_type env ty in
  SSet.exists
    (fun sym ->
      match
        (SMap.find_opt sym old_contracts, SMap.find_opt sym new_contracts)
      with
      | Some o, Some n -> not (Live_graph.contract_equal o n)
      | _ -> false)
    noms

let prompt_outcome ~type_name reason : Migrate_engine.outcome =
  Migrate_engine.Prompt
    {
      prompt_type_name = type_name;
      prompt_branch = Migrate_engine.Layout_changed;
      prompt_reason = reason;
    }

type migration_env = {
  me_k : t;
  me_env : Core_env.t;
  me_old_nominals : Core_ir.nominal SMap.t;
  me_new_nominals : Core_ir.nominal SMap.t;
  me_old_contracts : Live_graph.type_contract SMap.t;
  me_new_contracts : Live_graph.type_contract SMap.t;
  me_old_layouts : (Symbol.t * Anf_ir.type_layout) list;
  me_new_layouts : (Symbol.t * Anf_ir.type_layout) list;
}

let rec migrate_value_for_type (me : migration_env) ~(type_name : string)
    (ty : Core_ir.tm) (value : Obj.t) : Migrate_engine.outcome =
  let env = me.me_env in
  let changed_in tm =
    has_changed_nominal ~env ~old_contracts:me.me_old_contracts
      ~new_contracts:me.me_new_contracts tm
  in
  let ty_n = State_store.normalize_type env ty in
  match ty_n with
  | Core_ir.CTyCon (sym, _, args) -> (
      match SMap.find_opt sym me.me_new_nominals with
      | Some new_nom -> (
          let old_c = SMap.find_opt sym me.me_old_contracts in
          let new_c = SMap.find_opt sym me.me_new_contracts in
          let direct_changed =
            match (old_c, new_c) with
            | Some o, Some n -> not (Live_graph.contract_equal o n)
            | _ -> false
          in
          if direct_changed then
            match (old_c, new_c) with
            | Some oldc, Some newc ->
                let old_nom = SMap.find_opt sym me.me_old_nominals in
                let migrator = State_store.find_migrator me.me_k.store sym in
                let check_invariants v =
                  me.me_k.hooks.check_invariants sym v
                in
                let eval_default = me.me_k.hooks.eval_default in
                let old_layout = List.assoc_opt sym me.me_old_layouts in
                let new_layout = List.assoc_opt sym me.me_new_layouts in
                Migrate_engine.migrate ~type_name:(Symbol.qualified sym)
                  ~old_contract:oldc ~new_contract:newc ?old_nominal:old_nom
                  ?new_nominal:(Some new_nom) ?migrator ~check_invariants
                  ~eval_default ?old_layout ?new_layout value
            | _ -> prompt_outcome ~type_name "missing nominal contract snapshot"
          else if not (changed_in ty_n) then Migrate_engine.Retained value
          else migrate_nested_nominal me ~type_name new_nom args value)
      | None -> (
          match State_store.intrinsic_of_symbol env sym with
          | Some Intrinsic_id.Ty_array -> (
              match args with
              | [ elem ] -> (
                  match Migrate_engine.block_fields value with
                  | Some arr -> (
                      let outcomes =
                        Array.to_list arr
                        |> List.map (fun x ->
                               migrate_value_for_type me ~type_name elem x)
                      in
                      match migrate_outcomes outcomes with
                      | Error p -> Migrate_engine.Prompt p
                      | Ok (true, vals) ->
                          Migrate_engine.Migrated
                            (Obj.repr (Array.of_list vals))
                      | Ok (false, _) -> Migrate_engine.Retained value)
                  | None ->
                      prompt_outcome ~type_name
                        "expected an immutable array value")
              | _ -> prompt_outcome ~type_name "malformed Array type")
          | _ ->
              if changed_in ty_n then
                prompt_outcome ~type_name
                  "nested nominal change inside an abstract type requires explicit migration"
              else Migrate_engine.Retained value))
  | Core_ir.CTupleTy ts -> (
      match Migrate_engine.block_fields value with
      | Some arr when Array.length arr = List.length ts -> (
          let outcomes =
            List.combine ts (Array.to_list arr)
            |> List.map (fun (t, x) -> migrate_value_for_type me ~type_name t x)
          in
          match migrate_outcomes outcomes with
          | Error p -> Migrate_engine.Prompt p
          | Ok (true, vals) -> Migrate_engine.Migrated (Obj.repr (Array.of_list vals))
          | Ok (false, _) -> Migrate_engine.Retained value)
      | _ ->
          if changed_in ty_n then
            prompt_outcome ~type_name "tuple shape does not match its type"
          else Migrate_engine.Retained value)
  | _ ->
      if changed_in ty_n then
        prompt_outcome ~type_name
          "cannot automatically migrate a value of this type"
      else Migrate_engine.Retained value

and migrate_outcomes (outcomes : Migrate_engine.outcome list) :
    (bool * Obj.t list, Migrate_engine.prompt) result =
  let changed = ref false in
  let rec go acc = function
    | [] -> Ok (!changed, List.rev acc)
    | outcome :: rest -> (
        match outcome with
        | Migrate_engine.Prompt p -> Error p
        | Migrate_engine.Migrated v ->
            changed := true;
            go (v :: acc) rest
        | Migrate_engine.Retained v | Migrate_engine.Reverified v ->
            go (v :: acc) rest)
  in
  go [] outcomes

and migrate_nested_nominal (me : migration_env) ~type_name
    (new_nom : Core_ir.nominal) args (value : Obj.t) : Migrate_engine.outcome =
  let env = me.me_env in
  let sym = new_nom.Core_ir.nominal_sym in
  let old_layout = List.assoc_opt sym me.me_old_layouts in
  let new_layout = List.assoc_opt sym me.me_new_layouts in
  let field_type f =
    State_store.subst_nominal_args env new_nom args
      f.Core_ir.field_binder.Core_ir.ty
  in
  match new_nom.Core_ir.nominal_kind with
  | Core_ir.Struct fields -> (
      let omega = State_store.omega_fields fields in
      let nfields = List.length omega in
      match Migrate_engine.extract_fields ~layout:old_layout value nfields with
      | None ->
          prompt_outcome ~type_name
            "runtime value does not match previous nested struct layout"
      | Some old_values -> (
          let arr = Array.of_list old_values in
          let pairs =
            List.mapi
              (fun i f ->
                let oldv = if i < Array.length arr then arr.(i) else Obj.repr () in
                (field_type f, oldv))
              omega
          in
          let outcomes =
            List.map
              (fun (t, x) -> migrate_value_for_type me ~type_name t x)
              pairs
          in
          match migrate_outcomes outcomes with
          | Error p -> Migrate_engine.Prompt p
          | Ok (false, _) -> Migrate_engine.Retained value
          | Ok (true, vals) -> (
              match Migrate_engine.make_record ~layout:new_layout vals with
              | Some v -> Migrate_engine.Migrated v
              | None ->
                  prompt_outcome ~type_name
                    "cannot construct updated nested struct layout")))
  | Core_ir.Enum ctors -> (
      let payload_and_types () =
        let unboxed = match old_layout with Some Anf_ir.Unboxed_single -> true | _ -> false in
        if unboxed then
          match ctors with
          | c :: _ -> Some (0, [ value ], c)
          | [] -> None
        else
          match Migrate_engine.block_fields value with
          | Some arr when Array.length arr >= 1 -> (
              match Migrate_engine.int_field arr.(0) with
              | Some tag -> (
                  match List.nth_opt ctors tag with
                  | Some c ->
                      Some
                        ( tag,
                          Array.to_list (Array.sub arr 1 (Array.length arr - 1)),
                          c )
                  | None -> None)
              | None -> None)
          | _ -> None
      in
      match payload_and_types () with
      | None ->
          prompt_outcome ~type_name
            "runtime value does not match previous nested enum layout"
      | Some (tag, payload, ctor) -> (
          let field_types =
            match ctor.Core_ir.ctor_record with
            | Some fields ->
                List.map field_type (State_store.omega_fields fields)
            | None ->
                List.map
                  (fun (b : Core_ir.binder) ->
                    State_store.subst_nominal_args env new_nom args b.Core_ir.ty)
                  (State_store.omega_binders ctor.Core_ir.ctor_args)
          in
          if List.length field_types <> List.length payload then
            prompt_outcome ~type_name
              "nested enum payload arity does not match its constructor type"
          else
            let outcomes =
              List.combine field_types payload
              |> List.map (fun (t, x) ->
                     migrate_value_for_type me ~type_name t x)
            in
            match migrate_outcomes outcomes with
            | Error p -> Migrate_engine.Prompt p
            | Ok (false, _) -> Migrate_engine.Retained value
            | Ok (true, vals) -> (
                match new_layout with
                | Some Anf_ir.Unboxed_single -> (
                    match vals with
                    | [ v ] -> Migrate_engine.Migrated v
                    | _ ->
                        prompt_outcome ~type_name
                          "unboxed enum constructor needs one payload value")
                | _ ->
                    Migrate_engine.Migrated
                      (Obj.repr
                         (Array.of_list (Obj.repr tag :: vals))))))
  | Core_ir.Abstract | Core_ir.Trait _ | Core_ir.Effect _ ->
      prompt_outcome ~type_name
        "nested nominal change in an abstract/trait/effect type requires explicit migration"

(* ------------------------------------------------------------------ *)
(* State migration planning                                            *)
(* ------------------------------------------------------------------ *)

type slot_migration = {
  sm_slot : State_store.slot;
  sm_value : Obj.t option;
  sm_type : Core_ir.tm option;
  sm_set_type : bool;
  sm_type_repr : string;
  sm_contract_hash : Digest.t;
}

let plan_state_migrations (k : t) ~(cand_env : Core_env.t)
    ~(old_nominals : Core_ir.nominal SMap.t)
    ~(new_nominals : Core_ir.nominal SMap.t)
    ~(old_contracts : Live_graph.type_contract SMap.t)
    ~(new_contracts : Live_graph.type_contract SMap.t) ~(old_layouts)
    ~(new_layouts) ~(new_states : lowered_state list) :
    (slot_migration list, Diagnostic.t list) result =
  let me =
    {
      me_k = k;
      me_env = cand_env;
      me_old_nominals = old_nominals;
      me_new_nominals = new_nominals;
      me_old_contracts = old_contracts;
      me_new_contracts = new_contracts;
      me_old_layouts = old_layouts;
      me_new_layouts = new_layouts;
    }
  in
  let new_state_map = Hashtbl.create 8 in
  List.iter
    (fun (ls : lowered_state) -> Hashtbl.replace new_state_map ls.ls_sym.Symbol.id ls)
    new_states;
  let prompts = ref [] in
  let plans =
    List.filter_map
      (fun (slot : State_store.slot) ->
        let ls_opt = Hashtbl.find_opt new_state_map slot.slot_sym.Symbol.id in
        let old_ty = slot.slot_type in
        let desired_ty =
          match ls_opt with
          | Some ls -> (match ls.ls_type with Some t -> Some t | None -> old_ty)
          | None -> old_ty
        in
        let type_changed_syntax =
          match (old_ty, desired_ty) with
          | Some o, Some n ->
              not (Digest.equal (Lower_anf.abi_hash_of_ty o) (Lower_anf.abi_hash_of_ty n))
          | _ -> false
        in
        let type_name = Symbol.qualified slot.slot_sym in
        let outcome =
          match desired_ty with
          | None -> Migrate_engine.Retained !(slot.slot_cell)
          | Some ty ->
              if
                has_changed_nominal ~env:cand_env ~old_contracts ~new_contracts ty
              then migrate_value_for_type me ~type_name ty !(slot.slot_cell)
              else if type_changed_syntax then
                prompt_outcome ~type_name
                  "state type changed without a nominal contract migration"
              else Migrate_engine.Retained !(slot.slot_cell)
        in
        let type_repr =
          match ls_opt with
          | Some ls -> (
              match ls.ls_type_repr with
              | Some s -> s
              | None -> (
                  match ls.ls_type with
                  | Some t -> State_store.repr_of_type cand_env t
                  | None -> slot.slot_type_repr))
          | None -> slot.slot_type_repr
        in
        let contract_hash =
          state_contract_hash ~env:cand_env ~contracts:new_contracts desired_ty
            type_repr
        in
        let set_type =
          match ls_opt with
          | Some ls -> Option.is_some ls.ls_type
          | None -> false
        in
        match outcome with
        | Migrate_engine.Prompt p ->
            prompts :=
              diag ~stage:Diagnostic.Core_lint
                (Migrate_engine.prompt_message p)
              :: !prompts;
            None
        | Migrate_engine.Migrated v ->
            Some
              {
                sm_slot = slot;
                sm_value = Some v;
                sm_type = desired_ty;
                sm_set_type = set_type;
                sm_type_repr = type_repr;
                sm_contract_hash = contract_hash;
              }
        | Migrate_engine.Retained _ | Migrate_engine.Reverified _ ->
            Some
              {
                sm_slot = slot;
                sm_value = None;
                sm_type = desired_ty;
                sm_set_type = set_type;
                sm_type_repr = type_repr;
                sm_contract_hash = contract_hash;
              })
      (State_store.all_slots k.store)
  in
  if !prompts <> [] then Error (List.rev !prompts) else Ok plans

(* ------------------------------------------------------------------ *)
(* Downstream recheck plan                                             *)
(* ------------------------------------------------------------------ *)

type stale_plan = {
  st_sym : Symbol.t;
  st_diag : Diagnostic.t;
  st_new_ld : lowered_def option;
}

type downstream_plan = {
  dp_publish : lowered_def list;
  dp_stale : stale_plan list;
  dp_diags : Diagnostic.t list;
}

let chunk_refs_to (k : t) (b_sym : Symbol.t) (dep : Symbol.t) : Digest.t list =
  let refs = ref [] in
  let scan code =
    Array.iter
      (function
        | Bytecode.LOAD_GLOBAL (_, s, d) when Symbol.equal s dep ->
            refs := d :: !refs
        | _ -> ())
      code
  in
  let find_chunk () =
    match Sym_cell.Registry.find k.vm.vm_registry b_sym with
    | Some cell -> (
        let ver = Atomic.get cell.Sym_cell.version in
        match ver.Sym_cell.code with
        | Bytecode.Vm_chunk ch -> Some ch
        | _ -> Hashtbl.find_opt k.vm.Vm_eval.vm_chunks b_sym.Symbol.id)
    | None -> Hashtbl.find_opt k.vm.Vm_eval.vm_chunks b_sym.Symbol.id
  in
  match find_chunk () with
  | None -> []
  | Some ch ->
      scan ch.Bytecode.ch_code;
      Array.iter (fun blk -> scan blk.Bytecode.bl_code) ch.Bytecode.ch_blocks;
      !refs

let plan_downstream (k : t) ~(affected : SSet.t)
    ~(changed_abi : Digest.t SMap.t)
    ~(changed_hash : Digest.t SMap.t) ~(changed_sig : Digest.t SMap.t) :
    downstream_plan =
  if SSet.is_empty affected then { dp_publish = []; dp_stale = []; dp_diags = [] }
  else
    match k.hooks.recheck_defs (SSet.elements affected) with
    | Some (new_defs, recheck_diags) ->
        let by_sym = Hashtbl.create 8 in
        List.iter
          (fun (ld : lowered_def) -> Hashtbl.replace by_sym ld.ld_sym.Symbol.id ld)
          new_defs;
        let publish = ref [] in
        let stale = ref [] in
        let diags = ref [] in
        SSet.iter
          (fun sym ->
            match Hashtbl.find_opt by_sym sym.Symbol.id with
            | Some ld ->
                let old_info = find_def_info k sym in
                let old_declared =
                  match old_info with Some i -> i.di_declared_total | None -> false
                in
                if
                  (not ld.ld_is_total)
                  && (old_declared || ld.ld_declared_total
                     || Live_graph.is_epoch_unfolded k.graph sym)
                then begin
                  let d =
                    diag ~stage:Diagnostic.Totality ~span:(def_span ld)
                      ("downstream definition " ^ Symbol.qualified sym
                     ^ " violates its totality contract")
                  in
                  diags := d :: !diags;
                  stale := { st_sym = sym; st_diag = d; st_new_ld = Some ld } :: !stale
                end
                else publish := ld :: !publish
            | None ->
                if recheck_diags <> [] then begin
                  let d = List.hd recheck_diags in
                  diags := d :: !diags;
                  stale := { st_sym = sym; st_diag = d; st_new_ld = None } :: !stale
                end)
          affected;
        {
          dp_publish = List.rev !publish;
          dp_stale = List.rev !stale;
          dp_diags = List.rev !diags;
        }
    | None ->
        let publish = ref [] in
        let stale = ref [] in
        let diags = ref [] in
        SSet.iter
          (fun b_sym ->
            match find_def_info k b_sym with
            | None -> ()
            | Some info ->
                let runtime_broken = ref None in
                SMap.iter
                  (fun changed_sym new_abi ->
                    let refs = chunk_refs_to k b_sym changed_sym in
                    List.iter
                      (fun expected ->
                        if not (Digest.equal expected new_abi) then
                          runtime_broken := Some changed_sym)
                      refs)
                  changed_abi;
                let compile_deps = Live_graph.compile_time_deps_of_graph k.graph b_sym in
                let compile_broken = ref None in
                let changed_symbols =
                  SSet.union
                    (SMap.fold (fun s _ acc -> SSet.add s acc) changed_abi
                       SSet.empty)
                    (SSet.union
                       (SMap.fold (fun s _ acc -> SSet.add s acc) changed_sig
                          SSet.empty)
                       (SMap.fold (fun s _ acc -> SSet.add s acc) changed_hash
                          SSet.empty))
                in
                SSet.iter
                  (fun s ->
                    if SSet.mem s compile_deps then
                      let info = find_def_info k s in
                      let sig_changed =
                        match SMap.find_opt s changed_sig with
                        | Some ns -> (
                            match info with
                            | Some si -> not (Digest.equal si.di_sig_hash ns)
                            | None -> true)
                        | None -> false
                      in
                      let hash_changed =
                        match SMap.find_opt s changed_hash with
                        | Some nd -> (
                            match info with
                            | Some si ->
                                not
                                  (Digest.equal si.di_definitional_hash nd)
                            | None -> true)
                        | None -> false
                      in
                      let abi_changed =
                        match SMap.find_opt s changed_abi with
                        | Some na -> (
                            match info with
                            | Some si -> not (Digest.equal si.di_abi_hash na)
                            | None -> true)
                        | None -> false
                      in
                      if sig_changed || hash_changed || abi_changed then
                        compile_broken := Some s)
                  changed_symbols;
                let broken =
                  match (!runtime_broken, !compile_broken) with
                  | Some s, _ -> Some s
                  | None, Some s -> Some s
                  | None, None -> None
                in
                match broken with
                | None -> ()
                | Some cause ->
                    let d =
                      diag ~stage:Diagnostic.Core_lint
                        ("downstream definition " ^ Symbol.qualified b_sym
                       ^ " depends on updated definition "
                       ^ Symbol.qualified cause ^ "; recompile required")
                    in
                    ignore info;
                    diags := d :: !diags;
                    stale := { st_sym = b_sym; st_diag = d; st_new_ld = None } :: !stale)
          affected;
        {
          dp_publish = List.rev !publish;
          dp_stale = List.rev !stale;
          dp_diags = List.rev !diags;
        }

(* ------------------------------------------------------------------ *)
(* Publishing helpers                                                  *)
(* ------------------------------------------------------------------ *)

let make_def_info (ld : lowered_def) ~(status : Sym_cell.def_status)
    ~(module_path : string list) ~(abi : Digest.t) : def_info =
  {
    di_sym = ld.ld_sym;
    di_decl = ld.ld_decl;
    di_core = ld.ld_core;
    di_module_path = module_path;
    di_file = None;
    di_declared_total = ld.ld_declared_total;
    di_is_total = ld.ld_is_total;
    di_abi_hash = abi;
    di_sig_hash = effective_sig_hash ld;
    di_definitional_hash = effective_def_hash ld;
    di_status = status;
  }

let register_or_update_def_info (k : t) (ld : lowered_def) ~(status : Sym_cell.def_status)
    ~(module_path : string list) ~(abi : Digest.t) =
  match find_def_info k ld.ld_sym with
  | Some info ->
      info.di_decl <- ld.ld_decl;
      info.di_core <- ld.ld_core;
      info.di_module_path <- module_path;
      info.di_declared_total <- ld.ld_declared_total;
      info.di_is_total <- ld.ld_is_total;
      info.di_abi_hash <- abi;
      info.di_sig_hash <- effective_sig_hash ld;
      info.di_definitional_hash <- effective_def_hash ld;
      info.di_status <- status
  | None ->
      Hashtbl.replace k.defs ld.ld_sym.Symbol.id
        (make_def_info ld ~status ~module_path ~abi)

let meta_of_ld (ld : lowered_def) : Sym_cell.def_meta =
  {
    Sym_cell.meta_sig_hash = effective_sig_hash ld;
    meta_definitional_hash = effective_def_hash ld;
    meta_is_total = ld.ld_is_total;
  }

let set_layouts (k : t) (layouts : (Symbol.t * Anf_ir.type_layout) list) =
  if layouts <> [] then
    let merged =
      List.filter
        (fun (sym, _) -> not (List.exists (fun (s, _) -> Symbol.equal s sym) layouts))
        k.vm.Vm_eval.vm_layouts
      @ layouts
    in
    k.vm.Vm_eval.vm_layouts <- merged

let apply_def_spans (k : t) (ld : lowered_def) =
  match ld.ld_core with
  | None -> ()
  | Some core ->
      let sp = core.Core_ir.def_span in
      (match Hashtbl.find_opt k.vm.Vm_eval.vm_chunks ld.ld_sym.Symbol.id with
      | None -> ()
      | Some ch ->
          Array.fill ch.Bytecode.ch_pc_spans 0
            (Array.length ch.Bytecode.ch_pc_spans) sp;
          Array.iter
            (fun (blk : Bytecode.block) ->
              Array.fill blk.Bytecode.bl_spans 0
                (Array.length blk.Bytecode.bl_spans) sp)
            ch.Bytecode.ch_blocks)

let publish_valid (k : t) (ld : lowered_def) =
  set_layouts k ld.ld_layouts;
  match ld.ld_decl with
  | None ->
      let abi = Option.value (effective_abi_hash ld) ~default:(Digest.string (Symbol.qualified ld.ld_sym)) in
      register_or_update_def_info k ld ~status:Sym_cell.Def_valid
        ~module_path:(def_module_path ld) ~abi
  | Some decl ->
      let abi = decl.Anf_ir.abi_hash in
      Vm_eval.update_def k.vm decl Sym_cell.Def_valid (meta_of_ld ld);
      apply_def_spans k ld;
      register_or_update_def_info k ld ~status:Sym_cell.Def_valid
        ~module_path:(def_module_path ld) ~abi

let publish_stale (k : t) (sym : Symbol.t) (d : Diagnostic.t) (new_ld : lowered_def option) =
  let info = find_def_info k sym in
  let decl =
    match new_ld with
    | Some ld -> ld.ld_decl
    | None -> (match info with Some i -> i.di_decl | None -> None)
  in
  let meta =
    match info with
    | Some i ->
        {
          Sym_cell.meta_sig_hash = i.di_sig_hash;
          meta_definitional_hash = i.di_definitional_hash;
          meta_is_total = i.di_is_total;
        }
    | None -> (
        match new_ld with
        | Some ld -> meta_of_ld ld
        | None -> Sym_cell.meta_of_abi (Digest.string (Symbol.qualified sym)))
  in
  match decl with
  | None -> ()
  | Some decl ->
      Vm_eval.update_def k.vm decl (Sym_cell.Def_stale d) meta;
      (match info with
      | Some i -> i.di_status <- Sym_cell.Def_stale d
      | None ->
          let abi = decl.Anf_ir.abi_hash in
          let base =
            match new_ld with
            | Some ld -> ld
            | None -> lowered_def_of_decl decl
          in
          Hashtbl.replace k.defs sym.Symbol.id
            (make_def_info base ~status:(Sym_cell.Def_stale d)
               ~module_path:sym.Symbol.module_path ~abi))

let commit_def_metadata (k : t) (ld : lowered_def) =
  let rt = runtime_deps_of_ld ld in
  let ct = compile_time_deps_of_ld ld in
  Live_graph.set_runtime_deps k.graph ~dependent:ld.ld_sym ~deps:rt;
  Live_graph.set_compile_time_deps k.graph ~dependent:ld.ld_sym ~deps:ct;
  Live_graph.mark_epoch_unfolded k.graph ld.ld_epoch_unfolded_deps

let commit_graph_and_env (k : t) ~(new_nominals_list : Core_ir.nominal list)
    ~(defs_for_env : lowered_def list) ~(hashes : (Symbol.t * Digest.t) list)
    ~(cand_env : Core_env.t) ~(cand_nominals : Core_ir.nominal SMap.t)
    ~(committed_lds : lowered_def list) =
  List.iter (commit_def_metadata k) committed_lds;
  Live_graph.commit_nominals k.graph new_nominals_list;
  Live_graph.commit_def_hashes k.graph hashes;
  k.env <- cand_env;
  k.nominals <- cand_nominals;
  ignore defs_for_env

let publish_state_cell (k : t) (ls : lowered_state) =
  let cell = Sym_cell.Registry.ensure k.vm.vm_registry ls.ls_sym in
  let meta = Sym_cell.meta_of_abi ls.ls_abi_hash in
  Vm_eval.publish_version k.vm cell ls.ls_abi_hash meta Sym_cell.Def_valid
    (Bytecode.Vm_state_slot ls.ls_sym);
  let init_chunk =
    Bytecode.compile_expr_chunk
      ~is_unboxed_single:(Vm_eval.unboxed_lookup k.vm)
      ~sym:ls.ls_sym ~abi_hash:ls.ls_abi_hash ls.ls_init
  in
  Hashtbl.replace k.vm.Vm_eval.vm_state_inits ls.ls_sym.Symbol.id init_chunk

let state_init_runner (k : t) (sym : Symbol.t) : unit -> Obj.t =
  fun () ->
    match Hashtbl.find_opt k.vm.Vm_eval.vm_state_inits sym.Symbol.id with
    | None -> invalid_arg ("reset_state: no init expression for " ^ Symbol.qualified sym)
    | Some init_chunk ->
        Vm_eval.reset_state k.vm sym;
        ignore init_chunk;
        Vm_eval.get_state k.vm sym

(* ------------------------------------------------------------------ *)
(* Public result types                                                 *)
(* ------------------------------------------------------------------ *)

type update_result = {
  committed : bool;
  updated : string list;
  stale : Diagnostic.t list;
  errors : Diagnostic.t list;
  schema_epoch : int;
}

type eval_expr_result =
  | Expr_value of { value_repr : string; type_repr : string }
  | Expr_suspended of Restart_mgr.record
  | Expr_error of Diagnostic.t

type entry_result =
  | Entry_completed of Obj.t
  | Entry_suspended of Restart_mgr.record
  | Entry_error of Diagnostic.t list

type restart_outcome =
  | Restart_done of Obj.t
  | Restart_aborted
  | Restart_suspended of Restart_mgr.record
  | Restart_failed of Diagnostic.t
  | Restart_rejected of string

let fail_update errors =
  {
    committed = false;
    updated = [];
    stale = [];
    errors;
    schema_epoch = current_epoch ();
  }

let candidate_env_for (k : t) ~(defs_for_env : lowered_def list)
    ~(nominals_list : Core_ir.nominal list) : Core_env.t =
  let env =
    List.fold_left
      (fun env (ld : lowered_def) ->
        match ld.ld_core with
        | Some core -> Core_env.register_def env core
        | None -> env)
      k.env defs_for_env
  in
  List.fold_left (fun env n -> Core_env.register_nominal env n) env nominals_list

let candidate_nominals (k : t) (new_list : Core_ir.nominal list) :
    Core_ir.nominal SMap.t * Live_graph.type_contract SMap.t =
  let old_contracts = Live_graph.nominal_contracts k.graph in
  let nom_map, con_map =
    List.fold_left
      (fun (nmap, cmap) (n : Core_ir.nominal) ->
        ( SMap.add n.Core_ir.nominal_sym n nmap,
          SMap.add n.Core_ir.nominal_sym (Live_graph.type_contract_of_nominal n) cmap ))
      (k.nominals, old_contracts) new_list
  in
  (nom_map, con_map)

(* ------------------------------------------------------------------ *)
(* evalDef transaction                                                 *)
(* ------------------------------------------------------------------ *)

let eval_def (k : t) ~(file : string) ~(def_name : string) ~(source : string) :
    update_result =
  match k.hooks.compile_def ~file ~def_name ~source with
  | Error errors -> fail_update errors
  | Ok ld ->
      let old_info = find_def_info k ld.ld_sym in
      let old_declared =
        match old_info with Some i -> i.di_declared_total | None -> false
      in
      let sticky_dep = Live_graph.is_epoch_unfolded k.graph ld.ld_sym in
      if
        (not ld.ld_is_total)
        && (old_declared || ld.ld_declared_total || sticky_dep)
      then
        fail_update
          [
            diag ~stage:Diagnostic.Totality ~span:(def_span ld)
              ("cannot commit " ^ Symbol.qualified ld.ld_sym
             ^ ": explicit totality promise violated or compile-time type index depends on it");
          ]
      else begin
        let new_nominals_list =
          match ld.ld_nominal with Some n -> [ n ] | None -> []
        in
        let cand_env =
          match ld.ld_nominal with
          | Some _ -> candidate_env_for k ~defs_for_env:[ ld ] ~nominals_list:new_nominals_list
          | None -> candidate_env_for k ~defs_for_env:[ ld ] ~nominals_list:[]
        in
        let cand_nominals, new_contracts = candidate_nominals k new_nominals_list in
        let old_contracts = Live_graph.nominal_contracts k.graph in
        let old_layouts = k.vm.Vm_eval.vm_layouts in
        let new_layouts = ld.ld_layouts @ old_layouts in
        match
          plan_state_migrations k ~cand_env ~old_nominals:k.nominals
            ~new_nominals:cand_nominals ~old_contracts ~new_contracts
            ~old_layouts ~new_layouts ~new_states:[]
        with
        | Error errors -> fail_update errors
        | Ok slot_migrations ->
            let new_abi = effective_abi_hash ld in
            let sig_h = effective_sig_hash ld in
            let def_h = effective_def_hash ld in
            let old_sig = match old_info with Some i -> Some i.di_sig_hash | None -> None in
            let old_def = match old_info with Some i -> Some i.di_definitional_hash | None -> None in
            let changed_sig_set =
              match old_sig with
              | Some s when Digest.equal s sig_h -> SSet.empty
              | _ -> SSet.singleton ld.ld_sym
            in
            let changed_def_set =
              match old_def with
              | Some d when Digest.equal d def_h -> SSet.empty
              | _ -> SSet.singleton ld.ld_sym
            in
            let changed_abi_map =
              match new_abi with
              | Some a -> SMap.singleton ld.ld_sym a
              | None -> SMap.empty
            in
            let changed_sig_map =
              SSet.fold (fun s m -> SMap.add s sig_h m) changed_sig_set SMap.empty
            in
            let changed_hash_map =
              SSet.fold (fun s m -> SMap.add s def_h m) changed_def_set SMap.empty
            in
            let roots = SSet.singleton ld.ld_sym in
            let affected =
              SSet.remove ld.ld_sym
                (SSet.union (Live_graph.runtime_affected k.graph roots)
                   (Live_graph.compile_time_affected k.graph roots))
            in
            let dplan =
              plan_downstream k ~affected ~changed_abi:changed_abi_map
                ~changed_hash:changed_hash_map ~changed_sig:changed_sig_map
            in
            let hashes =
              (ld.ld_sym, def_h)
              :: List.map
                   (fun (d : lowered_def) -> (d.ld_sym, effective_def_hash d))
                   dplan.dp_publish
            in
            let extra_unfolded =
              List.fold_left
                (fun s (d : lowered_def) -> SSet.union s d.ld_epoch_unfolded_deps)
                ld.ld_epoch_unfolded_deps dplan.dp_publish
            in
            let triggers =
              Live_graph.epoch_triggers k.graph ~nominals:new_nominals_list
                ~def_hashes:hashes ~extra_unfolded
            in
            (* Commit: epoch bump precedes any new cell version publication. *)
            ignore (Live_graph.advance_epoch_for_triggers triggers);
            with_fresh_fiber (fun () ->
                List.iter
                  (fun (sm : slot_migration) ->
                    Option.iter (fun v -> sm.sm_slot.slot_cell := v) sm.sm_value;
                    if sm.sm_set_type then sm.sm_slot.slot_type <- sm.sm_type;
                    sm.sm_slot.slot_type_repr <- sm.sm_type_repr;
                    sm.sm_slot.slot_contract_hash <- sm.sm_contract_hash)
                  slot_migrations;
                publish_valid k ld;
                List.iter (fun d -> publish_valid k d) dplan.dp_publish;
                List.iter
                  (fun (st : stale_plan) ->
                    publish_stale k st.st_sym st.st_diag st.st_new_ld)
                  dplan.dp_stale);
            commit_graph_and_env k ~new_nominals_list
              ~defs_for_env:(ld :: dplan.dp_publish)
              ~hashes ~cand_env ~cand_nominals
              ~committed_lds:(ld :: dplan.dp_publish);
            let updated =
              (Symbol.qualified ld.ld_sym)
              :: List.map (fun (d : lowered_def) -> Symbol.qualified d.ld_sym)
                   dplan.dp_publish
            in
            ignore file;
            {
              committed = true;
              updated;
              stale = dplan.dp_diags;
              errors = [];
              schema_epoch = current_epoch ();
            }
      end

(* ------------------------------------------------------------------ *)
(* reloadModule transaction                                            *)
(* ------------------------------------------------------------------ *)

let module_key (path : string list) = String.concat "." path

let reload_module (k : t) ~(file : string) ~(source : string) : update_result =
  match k.hooks.compile_module ~file ~source with
  | Error errors -> fail_update errors
  | Ok lm ->
      let defs_by_sym = Hashtbl.create 32 in
      List.iter
        (fun (ld : lowered_def) -> Hashtbl.replace defs_by_sym ld.ld_sym.Symbol.id ld)
        lm.lm_defs;
      let all_anf_funs = lm.lm_anf.Anf_ir.funs in
      let extra_defs =
        List.filter_map
          (fun (d : Anf_ir.anf_fun_decl) ->
            if Hashtbl.mem defs_by_sym d.Anf_ir.sym.Symbol.id then None
            else
              let ld = lowered_def_of_decl d in
              Hashtbl.replace defs_by_sym d.Anf_ir.sym.Symbol.id ld;
              Some ld)
          all_anf_funs
      in
      let all_defs =
        let listed =
          List.filter
            (fun (ld : lowered_def) ->
              match ld.ld_decl with
              | Some d ->
                  List.exists
                    (fun (f : Anf_ir.anf_fun_decl) -> Symbol.equal f.Anf_ir.sym d.Anf_ir.sym)
                    all_anf_funs
              | None -> true)
            lm.lm_defs
        in
        listed @ extra_defs
      in
      let listed_states =
        List.filter
          (fun (ls : lowered_state) ->
            List.exists
              (fun (sym, _, _) -> Symbol.equal sym ls.ls_sym)
              lm.lm_anf.Anf_ir.states
            || List.exists
                 (fun (ls2 : lowered_state) -> Symbol.equal ls2.ls_sym ls.ls_sym)
                 lm.lm_states)
          lm.lm_states
      in
      let extra_states =
        List.filter_map
          (fun (sym, abi, init) ->
            if
              List.exists
                (fun (ls : lowered_state) -> Symbol.equal ls.ls_sym sym)
                listed_states
            then None
            else Some (lowered_state_of_decl ~sym ~abi_hash:abi init))
          lm.lm_anf.Anf_ir.states
      in
      let all_states = listed_states @ extra_states in
      let cand_env =
        match lm.lm_env with
        | Some env -> env
        | None ->
            candidate_env_for k ~defs_for_env:all_defs
              ~nominals_list:lm.lm_nominals
      in
      (* Validate every state type against the StateValue boundary. *)
      let state_validation_errors =
        List.filter_map
          (fun (ls : lowered_state) ->
            match ls.ls_type with
            | None -> None
            | Some ty -> (
                match State_store.validate_state_type cand_env ty with
                | Ok () -> None
                | Error msg ->
                    Some
                      (diag ~stage:Diagnostic.Core_lint
                         ("state " ^ Symbol.qualified ls.ls_sym
                        ^ " is not a valid StateValue: " ^ msg))))
          all_states
      in
      if state_validation_errors <> [] then fail_update state_validation_errors
      else begin
        let cand_nominals, new_contracts = candidate_nominals k lm.lm_nominals in
        let old_contracts = Live_graph.nominal_contracts k.graph in
        let old_layouts = k.vm.Vm_eval.vm_layouts in
        let new_layouts = lm.lm_anf.Anf_ir.layouts @ old_layouts in
        match
          plan_state_migrations k ~cand_env ~old_nominals:k.nominals
            ~new_nominals:cand_nominals ~old_contracts ~new_contracts
            ~old_layouts ~new_layouts ~new_states:all_states
        with
        | Error errors -> fail_update errors
        | Ok slot_migrations ->
            (* Totality check on every changed/added definition. *)
            let total_errors = ref [] in
            List.iter
              (fun (ld : lowered_def) ->
                let old_info = find_def_info k ld.ld_sym in
                let old_declared =
                  match old_info with Some i -> i.di_declared_total | None -> false
                in
                if
                  (not ld.ld_is_total)
                  && (old_declared || ld.ld_declared_total
                     || Live_graph.is_epoch_unfolded k.graph ld.ld_sym)
                then
                  total_errors :=
                    diag ~stage:Diagnostic.Totality ~span:(def_span ld)
                      ("cannot commit " ^ Symbol.qualified ld.ld_sym
                     ^ ": explicit totality promise violated or compile-time type index depends on it")
                    :: !total_errors)
              all_defs;
            if !total_errors <> [] then fail_update (List.rev !total_errors)
            else begin
              let changed_defs =
                List.filter
                  (fun (ld : lowered_def) ->
                    match find_def_info k ld.ld_sym with
                    | None -> true
                    | Some info ->
                        let abi =
                          match effective_abi_hash ld with
                          | Some a -> a
                          | None -> Digest.string (Symbol.qualified ld.ld_sym)
                        in
                        (not (Digest.equal info.di_abi_hash abi))
                        || not
                             (Digest.equal info.di_sig_hash (effective_sig_hash ld))
                        || not
                             (Digest.equal info.di_definitional_hash
                                (effective_def_hash ld))
                        || info.di_is_total <> ld.ld_is_total
                        || info.di_declared_total <> ld.ld_declared_total
                        || (match info.di_status with
                           | Sym_cell.Def_valid -> false
                           | Sym_cell.Def_stale _ -> true))
                  all_defs
              in
              let changed_syms =
                List.fold_left
                  (fun s (ld : lowered_def) -> SSet.add ld.ld_sym s)
                  SSet.empty changed_defs
              in
              let changed_abi_map = SMap.empty in
              let sig_map = SMap.empty in
              let hash_map = SMap.empty in
              let roots = changed_syms in
              let affected =
                SSet.diff
                  (SSet.union (Live_graph.runtime_affected k.graph roots)
                     (Live_graph.compile_time_affected k.graph roots))
                  roots
              in
              let sig_map =
                List.fold_left
                  (fun m (ld : lowered_def) ->
                    SMap.add ld.ld_sym (effective_sig_hash ld) m)
                  sig_map changed_defs
              in
              let hash_map =
                List.fold_left
                  (fun m (ld : lowered_def) ->
                    SMap.add ld.ld_sym (effective_def_hash ld) m)
                  hash_map changed_defs
              in
              let abi_map =
                List.fold_left
                  (fun m (ld : lowered_def) ->
                    match effective_abi_hash ld with
                    | Some a -> SMap.add ld.ld_sym a m
                    | None -> m)
                  changed_abi_map changed_defs
              in
              let dplan =
                plan_downstream k ~affected ~changed_abi:abi_map
                  ~changed_hash:hash_map ~changed_sig:sig_map
              in
              let hashes =
                List.map
                  (fun (ld : lowered_def) -> (ld.ld_sym, effective_def_hash ld))
                  all_defs
                @ List.map
                    (fun (d : lowered_def) -> (d.ld_sym, effective_def_hash d))
                    dplan.dp_publish
              in
              let extra_unfolded =
                List.fold_left
                  (fun s (ld : lowered_def) -> SSet.union s ld.ld_epoch_unfolded_deps)
                  SSet.empty all_defs
              in
              let triggers =
                Live_graph.epoch_triggers k.graph ~nominals:lm.lm_nominals
                  ~def_hashes:hashes ~extra_unfolded
              in
              ignore (Live_graph.advance_epoch_for_triggers triggers);
              let new_states_to_create =
                List.filter
                  (fun (ls : lowered_state) ->
                    Option.is_none (State_store.find_slot k.store ls.ls_sym))
                  all_states
              in
              with_fresh_fiber (fun () ->
                  List.iter
                    (fun (sm : slot_migration) ->
                      Option.iter (fun v -> sm.sm_slot.slot_cell := v) sm.sm_value;
                      if sm.sm_set_type then sm.sm_slot.slot_type <- sm.sm_type;
                      sm.sm_slot.slot_type_repr <- sm.sm_type_repr;
                      sm.sm_slot.slot_contract_hash <- sm.sm_contract_hash)
                    slot_migrations;
                  set_layouts k lm.lm_anf.Anf_ir.layouts;
                  List.iter (publish_valid k) changed_defs;
                  List.iter (fun d -> publish_valid k d) dplan.dp_publish;
                  List.iter
                    (fun (st : stale_plan) ->
                      publish_stale k st.st_sym st.st_diag st.st_new_ld)
                    dplan.dp_stale;
                  List.iter
                    (fun (ls : lowered_state) ->
                      publish_state_cell k ls;
                      let cell = Vm_eval.state_slot k.vm ls.ls_sym in
                      let existing = State_store.find_slot k.store ls.ls_sym in
                      let effective_ty =
                        match existing with
                        | Some slot -> (
                            match ls.ls_type with
                            | Some t -> Some t
                            | None -> slot.State_store.slot_type)
                        | None -> ls.ls_type
                      in
                      let type_repr =
                        match ls.ls_type_repr with
                        | Some s -> s
                        | None -> (
                            match effective_ty with
                            | Some t -> State_store.repr_of_type cand_env t
                            | None -> "<state>")
                      in
                      let contract_hash =
                        state_contract_hash ~env:cand_env ~contracts:new_contracts
                          ~abi:ls.ls_abi_hash effective_ty type_repr
                      in
                      let init = state_init_runner k ls.ls_sym in
                      match existing with
                      | Some slot ->
                          (match ls.ls_type with
                          | Some t ->
                              slot.slot_type <- Some t;
                              slot.slot_type_repr <- type_repr
                          | None -> ());
                          if not (Hashtbl.mem k.vm.Vm_eval.vm_states ls.ls_sym.Symbol.id) then
                            Hashtbl.replace k.vm.Vm_eval.vm_states ls.ls_sym.Symbol.id cell;
                          slot.slot_init <- init;
                          slot.slot_contract_hash <- contract_hash
                      | None ->
                          Hashtbl.replace k.vm.Vm_eval.vm_states ls.ls_sym.Symbol.id cell;
                          let init_chunk =
                            Hashtbl.find k.vm.Vm_eval.vm_state_inits ls.ls_sym.Symbol.id
                          in
                          let v =
                            Sym_cell.run_default (fun () ->
                                Vm_eval.exec_chunk k.vm init_chunk [||] [||])
                          in
                          cell := v;
                          ignore
                            (State_store.register_state k.store ~sym:ls.ls_sym
                               ~module_path:(lm.lm_anf.Anf_ir.module_path)
                               ?ty:ls.ls_type ~type_repr ~contract_hash ~cell
                               ~init ()))
                    new_states_to_create);
              commit_graph_and_env k ~new_nominals_list:lm.lm_nominals
                ~defs_for_env:all_defs ~hashes ~cand_env ~cand_nominals
                ~committed_lds:(changed_defs @ dplan.dp_publish);
              let mi =
                {
                  mi_path = lm.lm_anf.Anf_ir.module_path;
                  mi_file = file;
                  mi_defs =
                    List.map (fun (ld : lowered_def) -> ld.ld_sym) all_defs;
                  mi_nominals =
                    List.map (fun (n : Core_ir.nominal) -> n.Core_ir.nominal_sym)
                      lm.lm_nominals;
                  mi_states =
                    List.map (fun (ls : lowered_state) -> ls.ls_sym) all_states;
                }
              in
              Hashtbl.replace k.modules_by_path
                (module_key lm.lm_anf.Anf_ir.module_path) mi;
              Hashtbl.replace k.modules_by_file file mi;
              let updated =
                List.map (fun (ld : lowered_def) -> Symbol.qualified ld.ld_sym)
                  changed_defs
                @ List.map (fun (d : lowered_def) -> Symbol.qualified d.ld_sym)
                    dplan.dp_publish
              in
              {
                committed = true;
                updated;
                stale = dplan.dp_diags;
                errors = [];
                schema_epoch = current_epoch ();
              }
            end
      end

(* ------------------------------------------------------------------ *)
(* evalExpr                                                            *)
(* ------------------------------------------------------------------ *)

let eval_expr (k : t) ~(module_path : string list) ~(expr_source : string) :
    eval_expr_result =
  match k.hooks.compile_expr ~module_path ~expr_source with
  | Error diags -> (
      match diags with
      | d :: _ -> Expr_error d
      | [] -> Expr_error (diag "expression compilation failed"))
  | Ok le ->
      let type_repr =
        if String.length le.le_type_repr > 0 then le.le_type_repr
        else
          match le.le_type with
          | Some t -> State_store.repr_of_type k.env t
          | None -> ""
      in
      let run_once () =
        let ctx = fresh_fiber_ctx () in
        Rt.Fiber_ctx.with_current ctx (fun () ->
            let step =
              Sym_cell.run_step (fun () ->
                  Obj.repr
                    (Vm_eval.eval_expr ?sym:le.le_sym k.vm le.le_expr))
            in
            (ctx, step))
      in
      let retry_thunk () =
        let ctx = fresh_fiber_ctx () in
        Rt.Fiber_ctx.with_current ctx (fun () ->
            Sym_cell.run_step (fun () ->
                Obj.repr (Vm_eval.eval_expr ?sym:le.le_sym k.vm le.le_expr)))
      in
      let ctx, step = run_once () in
      match step with
      | Sym_cell.Step_return v ->
          Expr_value
            {
              value_repr = render_value k v le.le_type;
              type_repr;
            }
      | Sym_cell.Step_exn (exn, _bt) ->
          Expr_error (diag ("evaluation raised " ^ Printexc.to_string exn))
      | Sym_cell.Step_suspend _ -> (
          let expected_type = if String.length type_repr > 0 then Some type_repr else None in
          let supply_enabled =
            match le.le_type with
            | Some ty -> is_closed_concrete k ty
            | None -> Option.is_some expected_type
          in
          let rec_with_retry =
            Restart_mgr.capture_step k.restarts
              ~birth_epoch:ctx.Rt.Fiber_ctx.birth_epoch ~fiber_ctx:ctx
              ?expected_type ~supply_enabled ~retry:retry_thunk step
          in
          match rec_with_retry with
          | Some record -> Expr_suspended record
          | None -> Expr_error (diag "unexpected suspension state"))

(* ------------------------------------------------------------------ *)
(* restartEntry                                                        *)
(* ------------------------------------------------------------------ *)

let find_entry_symbol (k : t) (file : string) : (Symbol.t, string) result =
  match Hashtbl.find_opt k.modules_by_file file with
  | None -> Error ("module not loaded for file " ^ file)
  | Some mi -> (
      let matches =
        List.filter
          (fun sym -> String.equal sym.Symbol.orig_name "run")
          mi.mi_defs
      in
      match matches with
      | [ s ] -> Ok s
      | _ :: _ :: _ -> Error ("multiple run entry definitions in " ^ file)
      | [] -> (
          match
            List.filter
              (fun sym -> String.equal sym.Symbol.orig_name "run")
              (known_symbols k)
          with
          | [ s ] -> Ok s
          | [] -> Error ("no run entry definition in " ^ file)
          | _ -> Error ("ambiguous run entry definition in " ^ file)))

let entry_args_for (k : t) (sym : Symbol.t) (args : string list option) :
    (Obj.t array, string) result =
  let num_params =
    match Hashtbl.find_opt k.vm.Vm_eval.vm_chunks sym.Symbol.id with
    | Some ch -> ch.Bytecode.ch_num_params
    | None -> 0
  in
  match (num_params, args) with
  | 0, _ -> Ok [||]
  | 1, None -> Ok [| Obj.repr () |]
  | 1, Some [] -> Ok [| Obj.repr () |]
  | 1, Some [ s ] -> Ok [| Obj.repr s |]
  | 1, Some l ->
      Ok [| Obj.repr (Array.of_list (List.map (fun s -> Obj.repr s) l)) |]
  | n, Some l when List.length l = n ->
      Ok (Array.of_list (List.map (fun s -> Obj.repr s) l))
  | n, None -> Error (Printf.sprintf "entry expects %d arguments" n)
  | n, Some l ->
      Error
        (Printf.sprintf "entry expects %d arguments, got %d" n (List.length l))

let run_entry_step (k : t) (sym : Symbol.t) (argv : Obj.t array) :
    Rt.Fiber_ctx.fiber_ctx * Obj.t Sym_cell.suspension_step =
  let ctx = fresh_fiber_ctx () in
  let step =
    Rt.Fiber_ctx.with_current ctx (fun () ->
        Sym_cell.run_step (fun () -> Obj.repr (Vm_eval.eval_fun k.vm sym argv)))
  in
  (ctx, step)

let restart_entry (k : t) ~(file : string) ?(args : string list option) () :
    entry_result =
  (* Cancel any previous suspended entry fiber first. *)
  (match Hashtbl.find_opt k.entry_suspensions file with
  | Some sid -> (
      match Restart_mgr.find k.restarts sid with
      | Some _ ->
          ignore
            (Restart_mgr.invoke k.restarts ~suspension_id:sid
               ~restart_id:"AbortTask" ())
      | None -> ())
  | None -> ());
  Hashtbl.remove k.entry_suspensions file;
  match find_entry_symbol k file with
  | Error msg -> Entry_error [ diag msg ]
  | Ok sym -> (
      match entry_args_for k sym args with
      | Error msg -> Entry_error [ diag msg ]
      | Ok argv ->
          let ctx, step = run_entry_step k sym argv in
          let retry () =
            let _, st = run_entry_step k sym argv in
            st
          in
          match step with
          | Sym_cell.Step_return v -> Entry_completed v
          | Sym_cell.Step_exn (exn, _bt) ->
              Entry_error [ diag ("entry raised " ^ Printexc.to_string exn) ]
          | Sym_cell.Step_suspend _ -> (
              let expected_type =
                match Sym_cell.Registry.find k.vm.vm_registry sym with
                | Some cell ->
                    let ver = Atomic.get cell.Sym_cell.version in
                    Some (Digest.to_hex ver.Sym_cell.sig_hash)
                | None -> None
              in
              match
                Restart_mgr.capture_step k.restarts
                  ~birth_epoch:ctx.Rt.Fiber_ctx.birth_epoch ~fiber_ctx:ctx
                  ~supply_enabled:true ?expected_type
                  ~retry:retry step
              with
              | Some record ->
                  Hashtbl.replace k.entry_suspensions file record.Restart_mgr.r_id;
                  Entry_suspended record
              | None -> Entry_error [ diag "unexpected entry suspension state" ]))

(* ------------------------------------------------------------------ *)
(* State / tracing / restart RPC helpers                               *)
(* ------------------------------------------------------------------ *)

let inspect_state (k : t) ?(module_path : string list option)
    ?(state_name : string option) () : State_store.slot_view list =
  State_store.inspect_state k.store ?module_path ?state_name ()

let reset_state (k : t) (sym : Symbol.t) : (Obj.t, Diagnostic.t) result =
  match State_store.find_slot k.store sym with
  | None ->
      Error (diag ("unknown #[state] " ^ Symbol.qualified sym))
  | Some _ -> (
      try Ok (State_store.reset_state k.store sym) with exn ->
        Error (diag ("reset_state failed: " ^ Printexc.to_string exn)))

let reset_state_by_name (k : t) (name : string) : (Symbol.t * Obj.t, Diagnostic.t) result =
  match resolve_symbol k name with
  | Error msg -> Error (diag msg)
  | Ok sym -> (
      match reset_state k sym with
      | Ok v -> Ok (sym, v)
      | Error d -> Error d)

let set_trace (k : t) (sym : Symbol.t) (enabled : bool) :
    (unit, Diagnostic.t) result =
  let cell = Sym_cell.Registry.ensure k.vm.vm_registry sym in
  if enabled then
    Atomic.set cell.Sym_cell.trace_hook
      (Some
         {
           Sym_cell.on_event =
             (fun s ev ->
               match k.trace_listener with Some f -> f s ev | None -> ());
         })
  else Atomic.set cell.Sym_cell.trace_hook None;
  Ok ()

let set_trace_by_name (k : t) (name : string) (enabled : bool) :
    (Symbol.t, Diagnostic.t) result =
  match resolve_symbol k name with
  | Error msg -> Error (diag msg)
  | Ok sym -> (
      match set_trace k sym enabled with
      | Ok () -> Ok sym
      | Error d -> Error d)

let parse_literal_arg (arg_expr : string) : Obj.t option =
  let s = String.trim arg_expr in
  let len = String.length s in
  if String.equal s "()" then Some (Obj.repr ())
  else if String.equal s "true" then Some (Bytecode.make_bool true)
  else if String.equal s "false" then Some (Bytecode.make_bool false)
  else if len >= 2 && s.[0] = '"' && s.[len - 1] = '"' then
    Some (Obj.repr (String.sub s 1 (len - 2)))
  else
    match int_of_string_opt s with
    | Some n when n >= 0 -> Some (Obj.repr (Z.of_int n))
    | Some n -> Some (Obj.repr n)
    | None -> None

let eval_arg_value (k : t) (arg_expr : string) : (Obj.t, string) result =
  match k.hooks.compile_expr ~module_path:[] ~expr_source:arg_expr with
  | Error diags -> (
      match parse_literal_arg arg_expr with
      | Some v -> Ok v
      | None -> (
          match diags with
          | d :: _ -> Error d.Diagnostic.message
          | [] -> Error "cannot compile argument expression"))
  | Ok le -> (
      let run () =
        with_fresh_fiber (fun () ->
            Sym_cell.run_default (fun () ->
                Vm_eval.eval_expr ?sym:le.le_sym k.vm le.le_expr))
      in
      try Ok (run ()) with exn -> Error (Printexc.to_string exn))

let invoke_restart (k : t) ~(suspension_id : int) ~(restart_id : string)
    ?(arg_expr : string option) () : restart_outcome =
  let value_result =
    match restart_id with
    | "AbortTask" | "abort_task" | "abort" -> Ok None
    | "SupplyValue" | "supply_value" | "supply" | "RetryDef" | "retry_def"
    | "retry" -> (
        match arg_expr with
        | None -> Ok (Some (Obj.repr ()))
        | Some src -> (
            match eval_arg_value k src with
            | Ok v -> Ok (Some v)
            | Error msg -> Error msg))
    | _ -> Ok None
  in
  match value_result with
  | Error msg -> Restart_rejected msg
  | Ok value -> (
      match
        Restart_mgr.invoke k.restarts ~suspension_id ~restart_id ?value ()
      with
      | Restart_mgr.Invoked_done v -> Restart_done v
      | Restart_mgr.Invoked_aborted -> Restart_aborted
      | Restart_mgr.Invoked_failed (exn, _bt) ->
          Restart_failed
            (diag ("restart failed: " ^ Printexc.to_string exn))
      | Restart_mgr.Invoked_rejected msg -> Restart_rejected msg
      | Restart_mgr.Invoked_suspended step ->
          let ctx = fresh_fiber_ctx () in
          let birth_epoch = ctx.Rt.Fiber_ctx.birth_epoch in
          let capture () =
            Restart_mgr.capture_step k.restarts ~birth_epoch ~fiber_ctx:ctx step
          in
          let captured = Rt.Fiber_ctx.with_current ctx capture in
          (match captured with
          | Some record -> Restart_suspended record
          | None ->
              Restart_failed
                (diag "restart continuation suspended without a record")))

let register_migrator (k : t) (type_sym : Symbol.t) (f : Obj.t -> Obj.t) : unit =
  State_store.register_migrator k.store type_sym f

(* ------------------------------------------------------------------ *)
(* Suspension view helper for RPC                                      *)
(* ------------------------------------------------------------------ *)

let suspension_view (k : t) (record : Restart_mgr.record) : Restart_mgr.view =
  Restart_mgr.view k.restarts record
