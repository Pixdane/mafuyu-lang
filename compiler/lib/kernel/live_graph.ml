(* Layer 4 §1.2 / §1.4: bilateral incremental dependency graph,
   full-contract nominal type snapshots, and schema-epoch advancement.

   Edges are oriented from the dependency to the dependent:

   - [RuntimeCall]: [dep -> dependent] when [dependent]'s runtime code calls
     or references [dep] through a global symbol slot;
   - [CompileTime]: [dep => dependent] when [dependent]'s types, traits,
     effects, constructors, NbE unfolds, or comptime evaluation depend on
     [dep].

   The graph also owns the monotonic sticky set [epoch_unfolded_defs]: every
   definition ever used in a compile-time type/index refinement position.
   Whenever a nominal's [type_contract_hash] changes, or a definition in that
   sticky set changes its [definitional_hash], [schema_epoch] is advanced
   *before* any new cell version is published and stale suspended Async
   fibers are swept immediately. *)

module SSet = Symbol.Set
module SMap = Symbol.Map

let hex d = Digest.to_hex d
let add = Buffer.add_string
let add_sep buf = Buffer.add_char buf '|'

(* ------------------------------------------------------------------ *)
(* Type contracts                                                      *)
(* ------------------------------------------------------------------ *)

type type_contract = {
  layout_hash : Digest.t;
  reverifiable_hash : Digest.t;
  non_reverifiable_hash : Digest.t;
  type_contract_hash : Digest.t;
}

let contract_of_hashes ~layout_hash ~reverifiable_hash ~non_reverifiable_hash =
  let type_contract_hash =
    Digest.string
      ("contract|layout:" ^ hex layout_hash ^ "|rev:" ^ hex reverifiable_hash
     ^ "|nonrev:" ^ hex non_reverifiable_hash)
  in
  {
    layout_hash;
    reverifiable_hash;
    non_reverifiable_hash;
    type_contract_hash;
  }

let contract_equal (a : type_contract) (b : type_contract) =
  Digest.equal a.type_contract_hash b.type_contract_hash

let layout_equal (a : type_contract) (b : type_contract) =
  Digest.equal a.layout_hash b.layout_hash

let reverifiable_equal (a : type_contract) (b : type_contract) =
  Digest.equal a.reverifiable_hash b.reverifiable_hash

let non_reverifiable_equal (a : type_contract) (b : type_contract) =
  Digest.equal a.non_reverifiable_hash b.non_reverifiable_hash

let is_level_binder (b : Core_ir.binder) =
  match b.Core_ir.ty with Core_ir.CSort Core_ir.SLevel -> true | _ -> false

let serialize_binder_raw env buf (b : Core_ir.binder) =
  add buf
    (match b.Core_ir.qty with Core_ir.QZero -> "q0" | Core_ir.QOmega -> "qw");
  add_sep buf;
  add buf
    (match b.Core_ir.info with
    | Core_ir.BExplicit -> "ex"
    | Core_ir.BImplicit -> "im"
    | Core_ir.BDict -> "di");
  add_sep buf;
  Lower_anf.serialize_tm env buf b.Core_ir.ty

let serialize_kind_shape env buf (n : Core_ir.nominal) =
  match n.Core_ir.nominal_kind with
  | Core_ir.Abstract -> add buf "abstract"
  | Core_ir.Struct fields ->
      add buf "struct";
      add_sep buf;
      List.iter
        (fun (f : Core_ir.field) ->
          if f.Core_ir.field_binder.Core_ir.qty = Core_ir.QOmega then (
            add buf f.Core_ir.field_name;
            add_sep buf;
            Lower_anf.serialize_tm env buf f.Core_ir.field_binder.Core_ir.ty;
            add_sep buf))
        fields
  | Core_ir.Enum ctors ->
      add buf "enum";
      add_sep buf;
      List.iteri
        (fun i (c : Core_ir.constructor) ->
          add buf (string_of_int i);
          add_sep buf;
          add buf (Symbol.qualified c.Core_ir.ctor_sym);
          add_sep buf;
          let env_impl =
            List.map (fun (b : Core_ir.binder) -> b.Core_ir.var) c.Core_ir.ctor_implicits
            @ env
          in
          let runtime_args =
            List.filter
              (fun (b : Core_ir.binder) -> b.Core_ir.qty = Core_ir.QOmega)
              c.Core_ir.ctor_args
          in
          add buf (string_of_int (List.length runtime_args));
          add_sep buf;
          List.iter
            (fun (b : Core_ir.binder) ->
              Lower_anf.serialize_tm env_impl buf b.Core_ir.ty;
              add_sep buf)
            runtime_args;
          (match c.Core_ir.ctor_record with
          | None -> add buf "norec"
          | Some fields ->
              add buf "rec";
              List.iter
                (fun (f : Core_ir.field) ->
                  if f.Core_ir.field_binder.Core_ir.qty = Core_ir.QOmega then (
                    add buf f.Core_ir.field_name;
                    add_sep buf;
                    Lower_anf.serialize_tm env_impl buf f.Core_ir.field_binder.Core_ir.ty;
                    add_sep buf))
                fields);
          add_sep buf)
        ctors
  | Core_ir.Trait fields ->
      add buf "trait";
      add_sep buf;
      List.iter
        (fun (f : Core_ir.field) ->
          add buf f.Core_ir.field_name;
          add_sep buf;
          serialize_binder_raw env buf f.Core_ir.field_binder;
          add_sep buf)
        fields
  | Core_ir.Effect ops ->
      add buf "effect";
      add_sep buf;
      List.iter
        (fun (op : Core_ir.operation) ->
          add buf (Symbol.qualified op.Core_ir.op_sym);
          add_sep buf;
          Lower_anf.serialize_tm env buf op.Core_ir.op_ty;
          add_sep buf)
        ops

let serialize_kind_types env buf (n : Core_ir.nominal) =
  let ser_field (f : Core_ir.field) =
    add buf f.Core_ir.field_name;
    add_sep buf;
    serialize_binder_raw env buf f.Core_ir.field_binder;
    add_sep buf;
    (match f.Core_ir.field_default with
    | None -> add buf "nodefault"
    | Some tm ->
        add buf "default";
        Lower_anf.serialize_tm env buf tm);
    add_sep buf
  in
  match n.Core_ir.nominal_kind with
  | Core_ir.Abstract -> add buf "abstract"
  | Core_ir.Struct fields -> List.iter ser_field fields
  | Core_ir.Trait fields -> List.iter ser_field fields
  | Core_ir.Enum ctors ->
      List.iter
        (fun (c : Core_ir.constructor) ->
          add buf "ctor";
          add_sep buf;
          add buf (Symbol.qualified c.Core_ir.ctor_sym);
          add_sep buf;
          let env_impl =
            List.map (fun (b : Core_ir.binder) -> b.Core_ir.var) c.Core_ir.ctor_implicits
            @ env
          in
          List.iter
            (fun (b : Core_ir.binder) -> serialize_binder_raw env buf b)
            c.Core_ir.ctor_implicits;
          add_sep buf;
          let env_args =
            List.map (fun (b : Core_ir.binder) -> b.Core_ir.var) c.Core_ir.ctor_args
            @ env_impl
          in
          List.iter
            (fun (b : Core_ir.binder) -> serialize_binder_raw env_impl buf b)
            c.Core_ir.ctor_args;
          add_sep buf;
          (match c.Core_ir.ctor_record with
          | None -> add buf "norec"
          | Some fields ->
              add buf "rec";
              List.iter ser_field fields);
          add_sep buf;
          Lower_anf.serialize_tm env_args buf c.Core_ir.ctor_ret;
          add_sep buf)
        ctors
  | Core_ir.Effect ops ->
      List.iter
        (fun (op : Core_ir.operation) ->
          add buf (Symbol.qualified op.Core_ir.op_sym);
          add_sep buf;
          Lower_anf.serialize_tm env buf op.Core_ir.op_ty;
          add_sep buf)
        ops

let type_contract_of_nominal (n : Core_ir.nominal) : type_contract =
  let env = List.map (fun (b : Core_ir.binder) -> b.Core_ir.var) n.Core_ir.nominal_params in
  (* Physical layout: binder arity/shape, field and constructor names and
     arities, constructor tags/order, and record field names. *)
  let layout_buf = Buffer.create 128 in
  add layout_buf "nominal-layout";
  add_sep layout_buf;
  List.iter
    (fun (b : Core_ir.binder) ->
      add layout_buf (if is_level_binder b then "level" else "type");
      add_sep layout_buf;
      add layout_buf
        (match b.Core_ir.qty with Core_ir.QZero -> "q0" | Core_ir.QOmega -> "qw");
      add_sep layout_buf;
      add layout_buf
        (match b.Core_ir.info with
        | Core_ir.BExplicit -> "ex"
        | Core_ir.BImplicit -> "im"
        | Core_ir.BDict -> "di");
      add_sep layout_buf)
    n.Core_ir.nominal_params;
  serialize_kind_shape env layout_buf n;
  (* Re-verifiable contract: all field/constructor/operation types and field
     defaults.  A runtime value whose shape is unchanged can be re-verified
     against [check_invariants] when only this hash changes. *)
  let rev_buf = Buffer.create 256 in
  add rev_buf "nominal-rev";
  add_sep rev_buf;
  List.iter
    (fun (b : Core_ir.binder) ->
      Lower_anf.serialize_tm env rev_buf b.Core_ir.ty;
      add_sep rev_buf)
    n.Core_ir.nominal_params;
  serialize_kind_types env rev_buf n;
  (* Non-re-verifiable contract: semantic kind, universe sort and opacity. *)
  let nonrev_buf = Buffer.create 64 in
  add nonrev_buf "nominal-nonrev";
  add_sep nonrev_buf;
  add nonrev_buf
    (match n.Core_ir.nominal_kind with
    | Core_ir.Abstract -> "abstract"
    | Core_ir.Struct _ -> "struct"
    | Core_ir.Enum _ -> "enum"
    | Core_ir.Trait _ -> "trait"
    | Core_ir.Effect _ -> "effect");
  add_sep nonrev_buf;
  add nonrev_buf (if n.Core_ir.nominal_opaque then "opaque" else "transparent");
  add_sep nonrev_buf;
  Lower_anf.serialize_sort env nonrev_buf n.Core_ir.nominal_sort;
  contract_of_hashes
    ~layout_hash:(Digest.string (Buffer.contents layout_buf))
    ~reverifiable_hash:(Digest.string (Buffer.contents rev_buf))
    ~non_reverifiable_hash:(Digest.string (Buffer.contents nonrev_buf))

let type_contract_hash (n : Core_ir.nominal) : Digest.t =
  (type_contract_of_nominal n).type_contract_hash

(* ------------------------------------------------------------------ *)
(* Definition hashes                                                   *)
(* ------------------------------------------------------------------ *)

let sig_hash_of_tm (tm : Core_ir.tm) : Digest.t = Lower_anf.abi_hash_of_ty tm

let sig_hash_of_def (d : Core_ir.definition) : Digest.t = sig_hash_of_tm d.def_ty

let definitional_hash_of_tm (tm : Core_ir.tm) : Digest.t =
  Digest.string ("def|" ^ hex (Lower_anf.abi_hash_of_ty tm))

let definitional_hash_of_def (d : Core_ir.definition) : Digest.t =
  match d.def_body with
  | Some body -> definitional_hash_of_tm body
  | None -> definitional_hash_of_tm d.def_ty

let find_index env s =
  let rec go i = function
    | [] -> None
    | x :: xs -> if Symbol.equal x s then Some i else go (i + 1) xs
  in
  go 0 env

let rec serialize_anf_expr env buf (e : Anf_ir.anf_expr) : unit =
  let sym_ref s =
    match find_index env s with
    | Some i -> add buf ("b" ^ string_of_int i)
    | None -> add buf ("g:" ^ Symbol.qualified s)
  in
  let ser_atom = function
    | Anf_ir.AVar v -> add buf "v"; sym_ref v
    | Anf_ir.ALit l ->
        add buf "l";
        add buf (Marshal.to_string l [])
    | Anf_ir.AGlobal (s, d) ->
        add buf "g";
        add buf (Symbol.qualified s);
        add buf (hex d)
  in
  let ser_atoms xs =
    List.iter (fun a -> ser_atom a; add_sep buf) xs
  in
  match e with
  | Anf_ir.AReturn a -> add buf "ret"; ser_atom a
  | Anf_ir.ALet (v, c, body) ->
      add buf "let";
      ser_comp env buf v c;
      let env' = v :: env in
      serialize_anf_expr env' buf body
  | Anf_ir.AJoin { label; params; join_body; rest } ->
      add buf "join";
      (match find_index env label with
      | Some _ -> add buf "local_join"
      | None -> add buf ("join:" ^ Symbol.qualified label));
      let env' = params @ env in
      serialize_anf_expr env' buf join_body;
      add_sep buf;
      serialize_anf_expr env buf rest
  | Anf_ir.AJump (label, args) ->
      add buf "jump";
      (match find_index env label with
      | Some _ -> add buf "local_join"
      | None -> add buf ("join:" ^ Symbol.qualified label));
      ser_atoms args
  | Anf_ir.ASwitch { scrut; cases; default } ->
      add buf "switch";
      ser_atom scrut;
      List.iter
        (fun (tag, branch) ->
          add buf (string_of_int tag);
          serialize_anf_expr env buf branch)
        cases;
      Option.iter (serialize_anf_expr env buf) default
  | Anf_ir.ASwitchNat { scrut; zero_case; succ_var; succ_case } ->
      add buf "switchnat";
      ser_atom scrut;
      serialize_anf_expr env buf zero_case;
      serialize_anf_expr (succ_var :: env) buf succ_case
  | Anf_ir.ASwitchLit { scrut; cases; default } ->
      add buf "switchlit";
      ser_atom scrut;
      List.iter
        (fun (lit, branch) ->
          add buf (Marshal.to_string lit []);
          serialize_anf_expr env buf branch)
        cases;
      Option.iter (serialize_anf_expr env buf) default

and ser_comp env buf v (c : Anf_ir.anf_comp) =
  let ser_atom = function
    | Anf_ir.AVar x ->
        add buf "v";
        (match find_index env x with
        | Some i -> add buf ("b" ^ string_of_int i)
        | None -> add buf ("g:" ^ Symbol.qualified x))
    | Anf_ir.ALit l ->
        add buf "l";
        add buf (Marshal.to_string l [])
    | Anf_ir.AGlobal (s, d) ->
        add buf "g";
        add buf (Symbol.qualified s);
        add buf (hex d)
  in
  let ser_atoms xs = List.iter (fun a -> ser_atom a; add_sep buf) xs in
  ignore v;
  match c with
  | Anf_ir.CAtom a -> add buf "atom"; ser_atom a
  | Anf_ir.CCall { fn; args; is_tail } ->
      add buf "call";
      add buf (if is_tail then "tail" else "nontail");
      ser_atom fn;
      ser_atoms args
  | Anf_ir.CMakeClosure { fn; captures } ->
      add buf "closure";
      add buf ("g:" ^ Symbol.qualified fn);
      ser_atoms captures
  | Anf_ir.CMakeTuple atoms ->
      add buf "tuple";
      ser_atoms atoms
  | Anf_ir.CTupleProj { target; idx } ->
      add buf "tproj";
      add buf (string_of_int idx);
      ser_atom target
  | Anf_ir.CMakeStruct (sym, atoms) ->
      add buf "struct";
      add buf (Symbol.qualified sym);
      ser_atoms atoms
  | Anf_ir.CMakeCtor { ctor; tag; unboxed; args } ->
      add buf "ctor";
      add buf (Symbol.qualified ctor);
      add buf (string_of_int tag);
      add buf (if unboxed then "u" else "b");
      ser_atoms args
  | Anf_ir.CField { target; idx; unboxed } ->
      add buf "field";
      add buf (string_of_int idx);
      add buf (if unboxed then "u" else "b");
      ser_atom target
  | Anf_ir.CCtorField { target; ctor_tag; idx; unboxed } ->
      add buf "ctorfield";
      add buf (string_of_int ctor_tag);
      add buf (string_of_int idx);
      add buf (if unboxed then "u" else "b");
      ser_atom target
  | Anf_ir.CPerform { eff_sym; op_idx; args } ->
      add buf "perform";
      add buf (Symbol.qualified eff_sym);
      add buf (string_of_int op_idx);
      ser_atoms args
  | Anf_ir.CHandle hb ->
      add buf "handle";
      serialize_anf_expr env buf hb.Anf_ir.body_expr;
      add_sep buf;
      let ret_env = hb.Anf_ir.ret_var :: env in
      serialize_anf_expr ret_env buf hb.Anf_ir.ret_expr;
      List.iter
        (fun (h : Anf_ir.anf_eff_handler) ->
          add buf "handler";
          add buf (Symbol.qualified h.Anf_ir.eff_sym);
          List.iter
            (fun (op : Anf_ir.anf_handler_op) ->
              add buf "op";
              add buf (string_of_int op.Anf_ir.op_idx);
              let env_op = op.Anf_ir.params @ env in
              let env_k =
                match op.Anf_ir.k_kind with
                | Anf_ir.Anf_k_unused -> env_op
                | Anf_ir.Anf_k_tail k
                | Anf_ir.Anf_k_scoped k
                | Anf_ir.Anf_k_detached k ->
                    k :: env_op
              in
              serialize_anf_expr env_k buf op.Anf_ir.op_body)
            h.Anf_ir.ops)
        hb.Anf_ir.handlers
  | Anf_ir.CMask { skip; eff_sym; body_fn; captures } ->
      add buf "mask";
      add buf (string_of_int skip);
      add buf (Symbol.qualified eff_sym);
      add buf ("g:" ^ Symbol.qualified body_fn);
      ser_atoms captures
  | Anf_ir.CIntrinsic (id, atoms) ->
      add buf "intr";
      add buf (Intrinsic_id.to_string id);
      ser_atoms atoms
  | Anf_ir.CExtOcaml { raw_code; args } ->
      add buf "ext";
      add buf raw_code;
      ser_atoms args
  | Anf_ir.CNatSucc a -> add buf "natsucc"; ser_atom a

let definitional_hash_of_anf_decl (d : Anf_ir.anf_fun_decl) : Digest.t =
  let buf = Buffer.create 256 in
  add buf "anf-def";
  add_sep buf;
  add buf (Symbol.qualified d.Anf_ir.sym);
  add_sep buf;
  let env = d.Anf_ir.params in
  add buf (string_of_int (List.length env));
  add_sep buf;
  serialize_anf_expr env buf d.Anf_ir.body;
  Digest.string (Buffer.contents buf)

(* ------------------------------------------------------------------ *)
(* Dependency extraction                                               *)
(* ------------------------------------------------------------------ *)

let rec runtime_deps_of_anf_expr env (e : Anf_ir.anf_expr) (acc : SSet.t) : SSet.t =
  let add_atom acc = function
    | Anf_ir.AVar _ | Anf_ir.ALit _ -> acc
    | Anf_ir.AGlobal (s, _) -> SSet.add s acc
  in
  let add_atoms acc xs = List.fold_left add_atom acc xs in
  match e with
  | Anf_ir.AReturn a -> add_atom acc a
  | Anf_ir.ALet (v, c, body) ->
      let acc = runtime_deps_of_anf_comp env c acc in
      runtime_deps_of_anf_expr (v :: env) body acc
  | Anf_ir.AJoin { params; join_body; rest; label = _ } ->
      let acc = runtime_deps_of_anf_expr (params @ env) join_body acc in
      runtime_deps_of_anf_expr env rest acc
  | Anf_ir.AJump (_, args) -> add_atoms acc args
  | Anf_ir.ASwitch { scrut; cases; default } ->
      let acc = add_atom acc scrut in
      let acc =
        List.fold_left (fun acc (_, e) -> runtime_deps_of_anf_expr env e acc) acc cases
      in
      Option.fold ~none:acc ~some:(fun e -> runtime_deps_of_anf_expr env e acc) default
  | Anf_ir.ASwitchNat { scrut; zero_case; succ_var; succ_case } ->
      let acc = add_atom acc scrut in
      let acc = runtime_deps_of_anf_expr env zero_case acc in
      runtime_deps_of_anf_expr (succ_var :: env) succ_case acc
  | Anf_ir.ASwitchLit { scrut; cases; default } ->
      let acc = add_atom acc scrut in
      let acc =
        List.fold_left (fun acc (_, e) -> runtime_deps_of_anf_expr env e acc) acc cases
      in
      Option.fold ~none:acc ~some:(fun e -> runtime_deps_of_anf_expr env e acc) default

and runtime_deps_of_anf_comp env (c : Anf_ir.anf_comp) (acc : SSet.t) : SSet.t =
  let add_atom acc = function
    | Anf_ir.AVar _ | Anf_ir.ALit _ -> acc
    | Anf_ir.AGlobal (s, _) -> SSet.add s acc
  in
  let add_atoms acc xs = List.fold_left add_atom acc xs in
  match c with
  | Anf_ir.CAtom a -> add_atom acc a
  | Anf_ir.CCall { fn; args; is_tail = _ } ->
      let acc = add_atom acc fn in
      add_atoms acc args
  | Anf_ir.CMakeClosure { fn; captures } ->
      let acc = SSet.add fn acc in
      add_atoms acc captures
  | Anf_ir.CMakeTuple atoms -> add_atoms acc atoms
  | Anf_ir.CTupleProj { target; idx = _ } -> add_atom acc target
  | Anf_ir.CMakeStruct (_, atoms) -> add_atoms acc atoms
  | Anf_ir.CMakeCtor { ctor = _; tag = _; unboxed = _; args } ->
      add_atoms acc args
  | Anf_ir.CField { target; idx = _; unboxed = _ } -> add_atom acc target
  | Anf_ir.CCtorField { target; ctor_tag = _; idx = _; unboxed = _ } ->
      add_atom acc target
  | Anf_ir.CPerform { eff_sym; op_idx = _; args } ->
      add_atoms (SSet.add eff_sym acc) args
  | Anf_ir.CHandle hb ->
      let acc = runtime_deps_of_anf_expr env hb.Anf_ir.body_expr acc in
      let acc = runtime_deps_of_anf_expr (hb.Anf_ir.ret_var :: env) hb.Anf_ir.ret_expr acc in
      List.fold_left
        (fun acc (h : Anf_ir.anf_eff_handler) ->
          let acc = SSet.add h.Anf_ir.eff_sym acc in
          List.fold_left
            (fun acc (op : Anf_ir.anf_handler_op) ->
              let env_op = op.Anf_ir.params @ env in
              let env_k =
                match op.Anf_ir.k_kind with
                | Anf_ir.Anf_k_unused -> env_op
                | Anf_ir.Anf_k_tail k
                | Anf_ir.Anf_k_scoped k
                | Anf_ir.Anf_k_detached k ->
                    k :: env_op
              in
              runtime_deps_of_anf_expr env_k op.Anf_ir.op_body acc)
            acc h.Anf_ir.ops)
        acc hb.Anf_ir.handlers
  | Anf_ir.CMask { skip = _; eff_sym; body_fn; captures } ->
      let acc = SSet.add eff_sym acc in
      let acc = SSet.add body_fn acc in
      add_atoms acc captures
  | Anf_ir.CIntrinsic (_, atoms) -> add_atoms acc atoms
  | Anf_ir.CExtOcaml { raw_code = _; args } -> add_atoms acc args
  | Anf_ir.CNatSucc a -> add_atom acc a

let runtime_deps_of_decl (d : Anf_ir.anf_fun_decl) : SSet.t =
  runtime_deps_of_anf_expr d.Anf_ir.params d.Anf_ir.body SSet.empty
  |> SSet.remove d.Anf_ir.sym

let compile_time_deps_of_core_tm (tm : Core_ir.tm) (acc : SSet.t) : SSet.t =
  Core_term.fold
    (fun acc tm ->
      match tm with
      | Core_ir.CGlobal (s, _)
      | Core_ir.CTyCon (s, _, _)
      | Core_ir.CDataCon (s, _, _)
      | Core_ir.CStruct (s, _, _)
      | Core_ir.CPerform { eff_sym = s; _ }
      | Core_ir.CMask { eff_sym = s; _ } ->
          SSet.add s acc
      | Core_ir.CProj { struct_sym = s; _ } -> SSet.add s acc
      | Core_ir.CMatch { branches; _ } ->
          List.fold_left (fun acc (b : Core_ir.c_branch) -> SSet.add b.ctor_sym acc) acc branches
      | Core_ir.CHandle { handlers; _ } ->
          List.fold_left
            (fun acc (h : Core_ir.c_eff_handler) -> SSet.add h.eff_sym acc)
            acc handlers
      | _ -> acc)
    acc tm

let compile_time_deps_of_core (d : Core_ir.definition) : SSet.t =
  let acc = compile_time_deps_of_core_tm d.def_ty SSet.empty in
  let acc =
    match d.def_body with
    | Some body -> compile_time_deps_of_core_tm body acc
    | None -> acc
  in
  SSet.remove d.def_sym acc

(* ------------------------------------------------------------------ *)
(* Graph state                                                         *)
(* ------------------------------------------------------------------ *)

type edge_kind = RuntimeCall | CompileTime

type t = {
  mutable runtime_out : SSet.t SMap.t; (* dep -> dependents *)
  mutable runtime_in : SSet.t SMap.t; (* dependent -> deps *)
  mutable compile_out : SSet.t SMap.t;
  mutable compile_in : SSet.t SMap.t;
  mutable nominal_contracts : type_contract SMap.t;
  mutable def_hashes : Digest.t SMap.t;
  mutable epoch_unfolded_defs : SSet.t;
}

let create () : t =
  {
    runtime_out = SMap.empty;
    runtime_in = SMap.empty;
    compile_out = SMap.empty;
    compile_in = SMap.empty;
    nominal_contracts = SMap.empty;
    def_hashes = SMap.empty;
    epoch_unfolded_defs = SSet.empty;
  }

let map_add_sym sym s map =
  let cur = match SMap.find_opt sym map with Some x -> x | None -> SSet.empty in
  SMap.add sym (SSet.add s cur) map

let map_remove_sym sym s map =
  match SMap.find_opt sym map with
  | None -> map
  | Some cur ->
      let cur' = SSet.remove s cur in
      if SSet.is_empty cur' then SMap.remove sym map else SMap.add sym cur' map

let runtime_deps_of (g : t) (dependent : Symbol.t) : SSet.t =
  match SMap.find_opt dependent g.runtime_in with Some s -> s | None -> SSet.empty

let compile_time_deps_of_graph (g : t) (dependent : Symbol.t) : SSet.t =
  match SMap.find_opt dependent g.compile_in with Some s -> s | None -> SSet.empty

let set_runtime_deps (g : t) ~dependent ~deps =
  let old =
    match SMap.find_opt dependent g.runtime_in with
    | Some s -> s
    | None -> SSet.empty
  in
  SSet.iter
    (fun dep -> g.runtime_out <- map_remove_sym dep dependent g.runtime_out)
    old;
  SSet.iter
    (fun dep -> g.runtime_out <- map_add_sym dep dependent g.runtime_out)
    deps;
  g.runtime_in <-
    (if SSet.is_empty deps then SMap.remove dependent g.runtime_in
     else SMap.add dependent deps g.runtime_in)

let set_compile_time_deps (g : t) ~dependent ~deps =
  let old =
    match SMap.find_opt dependent g.compile_in with
    | Some s -> s
    | None -> SSet.empty
  in
  SSet.iter
    (fun dep -> g.compile_out <- map_remove_sym dep dependent g.compile_out)
    old;
  SSet.iter
    (fun dep -> g.compile_out <- map_add_sym dep dependent g.compile_out)
    deps;
  g.compile_in <-
    (if SSet.is_empty deps then SMap.remove dependent g.compile_in
     else SMap.add dependent deps g.compile_in)

let add_edge (g : t) (kind : edge_kind) ~(dep : Symbol.t) ~(dependent : Symbol.t) =
  match kind with
  | RuntimeCall ->
      set_runtime_deps g ~dependent
        ~deps:(SSet.add dep (runtime_deps_of g dependent))
  | CompileTime ->
      set_compile_time_deps g ~dependent
        ~deps:(SSet.add dep (compile_time_deps_of_graph g dependent))

let remove_edge (g : t) (kind : edge_kind) ~(dep : Symbol.t) ~(dependent : Symbol.t) =
  match kind with
  | RuntimeCall ->
      set_runtime_deps g ~dependent ~deps:(SSet.remove dep (runtime_deps_of g dependent))
  | CompileTime ->
      set_compile_time_deps g ~dependent
        ~deps:(SSet.remove dep (compile_time_deps_of_graph g dependent))

let direct_dependents (g : t) (kind : edge_kind) (sym : Symbol.t) : SSet.t =
  let out = match kind with RuntimeCall -> g.runtime_out | CompileTime -> g.compile_out in
  match SMap.find_opt sym out with Some s -> s | None -> SSet.empty

let transitive_downstream (g : t) (kind : edge_kind) (roots : SSet.t) : SSet.t =
  let rec loop frontier seen acc =
    if SSet.is_empty frontier then acc
    else
      let next =
        SSet.fold
          (fun s acc -> SSet.union acc (direct_dependents g kind s))
          frontier SSet.empty
      in
      let fresh = SSet.diff next seen in
      if SSet.is_empty fresh then acc
      else loop fresh (SSet.union seen fresh) (SSet.union acc fresh)
  in
  loop roots roots SSet.empty

let runtime_affected (g : t) (roots : SSet.t) = transitive_downstream g RuntimeCall roots

let compile_time_affected (g : t) (roots : SSet.t) =
  transitive_downstream g CompileTime roots

let affected (g : t) (roots : SSet.t) =
  SSet.union (runtime_affected g roots) (compile_time_affected g roots)

let set_edges (g : t) ~(dependent : Symbol.t)
    ~(runtime : SSet.t option) ~(compile_time : SSet.t option) =
  Option.iter (fun deps -> set_runtime_deps g ~dependent ~deps) runtime;
  Option.iter (fun deps -> set_compile_time_deps g ~dependent ~deps) compile_time

(* ------------------------------------------------------------------ *)
(* Sticky epoch-unfolded set                                           *)
(* ------------------------------------------------------------------ *)

let mark_epoch_unfolded (g : t) (syms : SSet.t) =
  g.epoch_unfolded_defs <- SSet.union g.epoch_unfolded_defs syms

let is_epoch_unfolded (g : t) (sym : Symbol.t) =
  SSet.mem sym g.epoch_unfolded_defs

let epoch_unfolded_defs (g : t) = g.epoch_unfolded_defs

(* ------------------------------------------------------------------ *)
(* Nominal contract bookkeeping                                        *)
(* ------------------------------------------------------------------ *)

let stored_nominal_contract (g : t) (sym : Symbol.t) : type_contract option =
  SMap.find_opt sym g.nominal_contracts

let nominal_contracts (g : t) = g.nominal_contracts

let commit_nominals (g : t) (nominals : Core_ir.nominal list) =
  List.iter
    (fun (n : Core_ir.nominal) ->
      g.nominal_contracts <-
        SMap.add n.nominal_sym (type_contract_of_nominal n) g.nominal_contracts)
    nominals

let def_hash (g : t) (sym : Symbol.t) : Digest.t option =
  SMap.find_opt sym g.def_hashes

let commit_def_hashes (g : t) (hashes : (Symbol.t * Digest.t) list) =
  List.iter
    (fun (sym, h) -> g.def_hashes <- SMap.add sym h g.def_hashes)
    hashes

(* ------------------------------------------------------------------ *)
(* Exact schema_epoch advancement                                      *)
(* ------------------------------------------------------------------ *)

type epoch_trigger =
  | Nominal_contract_changed of Symbol.t * type_contract * type_contract
  | Definitional_hash_changed of Symbol.t * Digest.t * Digest.t

let nominal_contract_changes (g : t) (nominals : Core_ir.nominal list) :
    (Symbol.t * type_contract * type_contract) list =
  let seen = Hashtbl.create 8 in
  List.filter_map
    (fun (n : Core_ir.nominal) ->
      if Hashtbl.mem seen n.nominal_sym.Symbol.id then None
      else begin
        Hashtbl.add seen n.nominal_sym.Symbol.id ();
        match SMap.find_opt n.nominal_sym g.nominal_contracts with
        | None -> None
        | Some old ->
            let next = type_contract_of_nominal n in
            if contract_equal old next then None else Some (n.nominal_sym, old, next)
      end)
    nominals

let epoch_triggers (g : t) ~(nominals : Core_ir.nominal list)
    ~(def_hashes : (Symbol.t * Digest.t) list)
    ~(extra_unfolded : SSet.t) : epoch_trigger list =
  let nominal_ts =
    List.map
      (fun (sym, old, next) -> Nominal_contract_changed (sym, old, next))
      (nominal_contract_changes g nominals)
  in
  let effective = SSet.union g.epoch_unfolded_defs extra_unfolded in
  let seen = Hashtbl.create 8 in
  let def_ts =
    List.filter_map
      (fun (sym, h) ->
        if Hashtbl.mem seen sym.Symbol.id then None
        else begin
          Hashtbl.add seen sym.Symbol.id ();
          match SMap.find_opt sym g.def_hashes with
          | Some old when SSet.mem sym effective && not (Digest.equal old h) ->
              Some (Definitional_hash_changed (sym, old, h))
          | _ -> None
        end)
      def_hashes
  in
  nominal_ts @ def_ts

let bump_epoch_and_sweep () : int =
  let new_epoch = Mafuyu_runtime.Kernel_state.bump_epoch () in
  Mafuyu_runtime.Async_rt.sweep_stale_epoch new_epoch;
  new_epoch

let advance_epoch_for_triggers (triggers : epoch_trigger list) : int option =
  if triggers = [] then None else Some (bump_epoch_and_sweep ())

let advance_schema_epoch () : int = bump_epoch_and_sweep ()
