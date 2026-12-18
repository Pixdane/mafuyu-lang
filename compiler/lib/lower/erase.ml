(* Layer 3 §1: timing-preserving erasure from `Core_ir` to a runtime-only
   erased IR.

   Every `QZero` lambda/application/let/projection/field/constructor argument
   disappears without evaluating its right-hand side.  Remaining `QOmega`
   lambdas stay as thunks (`fun () -> ...`), preserving call cardinality and
   effect timing.  Nominal data layouts are computed here and published in
   [e_modul.emod_layouts] for the backends. *)

type e_tm =
  | EVar of Symbol.t
  | EGlobal of Symbol.t
  | ELit of Literal.t
  | ELam of Symbol.t * e_tm
  | EApp of e_tm * e_tm
  | ELet of Symbol.t * e_tm * e_tm
  | ELetRec of (Symbol.t * e_tm) list * e_tm
  | EJoin of {
      label : Symbol.t;
      params : Symbol.t list;
      join_body : e_tm;
      rest : e_tm;
    }
  | EJump of Symbol.t * e_tm list
  | ETuple of e_tm list
  | ETupleProj of e_tm * int
  | EStruct of Symbol.t * e_tm list
  | EProj of { target : e_tm; idx : int; unboxed : bool }
  | ECtor of {
      ctor : Symbol.t;
      nominal : Symbol.t;
      tag : int;
      unboxed : bool;
      args : e_tm list;
    }
  | EMatch of e_match
  | EMatchLit of e_match_lit
  | EMatchNat of e_match_nat
  | EPerform of { eff_sym : Symbol.t; op_idx : int; args : e_tm list }
  | EHandle of e_handle
  | EMask of { skip : int; eff_sym : Symbol.t; body : e_tm }
  | EIntrinsicRef of Intrinsic_id.t
  | EIntrinsic of Intrinsic_id.t * e_tm list
  | ENatZero
  | ENatSucc of e_tm
  | ETypeTerm

and e_match_case = {
  mc_tag : int;
  mc_ctor : Symbol.t;
  mc_vars : Symbol.t list;
  mc_rhs : e_tm;
}

and e_match = {
  em_scrut : e_tm;
  em_nominal : Symbol.t;
  em_cases : e_match_case list;
  em_default : e_tm option;
}

and e_match_lit = {
  ml_scrut : e_tm;
  ml_cases : (Literal.t * e_tm) list;
  ml_default : e_tm;
}

and e_match_nat = {
  mn_scrut : e_tm;
  mn_zero_case : e_tm;
  mn_succ_var : Symbol.t;
  mn_succ_case : e_tm;
}

and e_handle = {
  ehandlers : e_eff_handler list;
  ebody : e_tm;
  eret_var : Symbol.t;
  eret_expr : e_tm;
}

and e_eff_handler = {
  htier : Anf_ir.anf_handler_tier;
  heff_sym : Symbol.t;
  hops : e_handler_op list;
}

and e_handler_op = {
  op_idx : int;
  k_kind : Anf_ir.anf_k_kind;
  op_params : Symbol.t list;
  op_body : e_tm;
}

type e_def_kind =
  | EDef_runtime
  | EDef_state_init of Symbol.t

type e_def = {
  ed_sym : Symbol.t;
  ed_ty : Core_ir.tm;
  ed_body : e_tm;
  ed_kind : e_def_kind;
}

type e_modul = {
  emod_path : string list;
  emod_defs : e_def list;
  emod_layouts : (Symbol.t * Anf_ir.type_layout) list;
}

let free_vars_e (tm : e_tm) : Symbol.Set.t =
  let bound = ref Symbol.Set.empty in
  let acc = ref Symbol.Set.empty in
  let add v = if not (Symbol.Set.mem v !bound) then acc := Symbol.Set.add v !acc in
  let with_bound vars f =
    let saved = !bound in
    List.iter (fun v -> bound := Symbol.Set.add v !bound) vars;
    Fun.protect ~finally:(fun () -> bound := saved) f
  in
  let rec go tm =
    match tm with
    | EVar v -> add v
    | EGlobal _ | ELit _ | EIntrinsicRef _ | ENatZero | ETypeTerm -> ()
    | ELam (p, body) -> with_bound [ p ] (fun () -> go body)
    | EApp (f, a) ->
        go f;
        go a
    | ELet (v, rhs, body) ->
        go rhs;
        with_bound [ v ] (fun () -> go body)
    | ELetRec (binds, body) ->
        let vars = List.map fst binds in
        List.iter
          (fun (_, rhs) -> with_bound vars (fun () -> go rhs))
          binds;
        with_bound vars (fun () -> go body)
    | EJoin { label = _; params; join_body; rest } ->
        with_bound params (fun () -> go join_body);
        go rest
    | EJump (_, args) -> List.iter go args
    | ETuple xs -> List.iter go xs
    | ETupleProj (t, _) -> go t
    | EStruct (_, args) -> List.iter go args
    | EProj { target; _ } -> go target
    | ECtor { args; _ } -> List.iter go args
    | EMatch m ->
        go m.em_scrut;
        List.iter
          (fun c -> with_bound c.mc_vars (fun () -> go c.mc_rhs))
          m.em_cases;
        Option.iter go m.em_default
    | EMatchLit m ->
        go m.ml_scrut;
        List.iter (fun (_, rhs) -> go rhs) m.ml_cases;
        go m.ml_default
    | EMatchNat m ->
        go m.mn_scrut;
        go m.mn_zero_case;
        with_bound [ m.mn_succ_var ] (fun () -> go m.mn_succ_case)
    | EPerform p -> List.iter go p.args
    | EHandle h ->
        go h.ebody;
        with_bound [ h.eret_var ] (fun () -> go h.eret_expr);
        List.iter
          (fun eh ->
            List.iter
              (fun op ->
                let kvar =
                  match op.k_kind with
                  | Anf_ir.Anf_k_unused -> []
                  | Anf_ir.Anf_k_tail v
                  | Anf_ir.Anf_k_scoped v
                  | Anf_ir.Anf_k_detached v -> [ v ]
                in
                with_bound (op.op_params @ kvar) (fun () -> go op.op_body))
              eh.hops)
          h.ehandlers
    | EMask m -> go m.body
    | EIntrinsic (_, args) -> List.iter go args
    | ENatSucc e -> go e
  in
  go tm;
  !acc

type ctor_info = {
  ci_ctor : Core_ir.constructor;
  ci_tag : int;
  ci_runtime_arity : int;
}

type nom_info = {
  ni_nominal : Core_ir.nominal;
  ni_layout : Anf_ir.type_layout;
  ni_param_qtys : Core_ir.qty list;
  ni_kept_params : int list;
  ni_fields : Core_ir.field list;
  ni_kept_fields : int list;
  ni_ctors : ctor_info list;
}

type erase_ctx = {
  cenv : Core_env.t;
  infos : nom_info Symbol.Map.t;
  ctor_tags : (Symbol.t * int) Symbol.Map.t;
  joins : Core_ir.qty list Symbol.Map.t;
  nat_type : Symbol.t option;
  nat_zero : Symbol.t option;
  nat_succ : Symbol.t option;
}

let is_level_binder env (b : Core_ir.binder) =
  match Nbe.whnf env b.ty with
  | Core_ir.CSort Core_ir.SLevel -> true
  | _ -> false

let kept_positions qtys =
  List.filter_map
    (fun (i, q) -> if q = Core_ir.QOmega then Some i else None)
    (List.mapi (fun i q -> (i, q)) qtys)

let kept_terms qtys terms =
  let rec go qs ts acc =
    match (qs, ts) with
    | _, [] -> List.rev acc
    | [], _ -> List.rev_append acc ts
    | q :: qs', t :: ts' ->
        if q = Core_ir.QOmega then go qs' ts' (t :: acc) else go qs' ts' acc
  in
  go qtys terms []

let nominal_term_params env (n : Core_ir.nominal) =
  List.filter (fun b -> not (is_level_binder env b)) n.nominal_params

let enum_ctors (n : Core_ir.nominal) =
  match n.nominal_kind with
  | Core_ir.Enum cs -> cs
  | _ -> []

let struct_fields (n : Core_ir.nominal) =
  match n.nominal_kind with
  | Core_ir.Struct fs | Core_ir.Trait fs -> fs
  | _ -> []

let direct_deps (n : Core_ir.nominal) =
  let add tm acc =
    Core_term.fold
      (fun acc t ->
        match t with
        | Core_ir.CTyCon (s, _, _) -> Symbol.Set.add s acc
        | _ -> acc)
      acc tm
  in
  let add_fields fs acc =
    List.fold_left
      (fun acc (f : Core_ir.field) ->
        if f.field_binder.qty = Core_ir.QOmega then add f.field_binder.ty acc
        else acc)
      acc fs
  in
  match n.nominal_kind with
  | Core_ir.Struct fs | Core_ir.Trait fs -> add_fields fs Symbol.Set.empty
  | Core_ir.Enum cs ->
      List.fold_left
        (fun acc (c : Core_ir.constructor) ->
          let acc =
            List.fold_left
              (fun acc (b : Core_ir.binder) ->
                if b.qty = Core_ir.QOmega then add b.ty acc else acc)
              acc c.ctor_implicits
          in
          List.fold_left
            (fun acc (b : Core_ir.binder) ->
              if b.qty = Core_ir.QOmega then add b.ty acc else acc)
            acc c.ctor_args)
        Symbol.Set.empty cs
  | Core_ir.Abstract | Core_ir.Effect _ -> Symbol.Set.empty

let gadt_narrowed env (n : Core_ir.nominal) cs =
  match n.nominal_kind with
  | Core_ir.Enum _ ->
      let lparams, tparams =
        List.partition (fun b -> is_level_binder env b) n.nominal_params
      in
      let lvls = List.map (fun (b : Core_ir.binder) -> Core_ir.LVar b.var) lparams in
      let args = List.map (fun (b : Core_ir.binder) -> Core_ir.CVar b.var) tparams in
      let expected = Core_ir.CTyCon (n.nominal_sym, lvls, args) in
      not
        (List.for_all
           (fun (c : Core_ir.constructor) -> Nbe.conv env c.ctor_ret expected)
           cs)
  | _ -> false

let compute_infos env all_nominals =
  let direct = Symbol.Map.map direct_deps all_nominals in
  let reaches target start =
    let rec go visited sym =
      if Symbol.equal sym target then true
      else if Symbol.Set.mem sym visited then false
      else
        let visited = Symbol.Set.add sym visited in
        match Symbol.Map.find_opt sym direct with
        | None -> false
        | Some deps -> Symbol.Set.exists (fun d -> go visited d) deps
    in
    go Symbol.Set.empty start
  in
  let recursive sym =
    match Symbol.Map.find_opt sym direct with
    | None -> false
    | Some deps -> Symbol.Set.exists (fun d -> reaches sym d) deps
  in
  Symbol.Map.map
    (fun (n : Core_ir.nominal) ->
      let tparams = nominal_term_params env n in
      let param_qtys = List.map (fun (b : Core_ir.binder) -> b.qty) tparams in
      let kept_params = kept_positions param_qtys in
      let fields = struct_fields n in
      let field_qtys =
        List.map (fun (f : Core_ir.field) -> f.field_binder.qty) fields
      in
      let kept_fields = kept_positions field_qtys in
      let cs = enum_ctors n in
      let is_gadt = gadt_narrowed env n cs in
      let is_rec = recursive n.nominal_sym in
      let ctors =
        List.mapi
          (fun tag (c : Core_ir.constructor) ->
            let impl_qtys =
              List.map (fun (b : Core_ir.binder) -> b.qty) c.ctor_implicits
            in
            let arg_qtys =
              List.map (fun (b : Core_ir.binder) -> b.qty) c.ctor_args
            in
            let impl = kept_positions impl_qtys in
            let args = kept_positions arg_qtys in
            {
              ci_ctor = c;
              ci_tag = tag;
              ci_runtime_arity = List.length impl + List.length args;
            })
          cs
      in
      let layout =
        match n.nominal_kind with
        | Core_ir.Struct _
          when (not is_rec) && kept_params = [] && List.length kept_fields = 1 ->
            Anf_ir.Unboxed_single
        | Core_ir.Enum [ _ ]
          when (not is_rec) && (not is_gadt)
               && List.length ctors = 1
               && List.exists (fun ci -> ci.ci_runtime_arity = 1) ctors ->
            Anf_ir.Unboxed_single
        | Core_ir.Struct _ | Core_ir.Trait _ ->
            Anf_ir.Boxed_struct
              {
                runtime_indices = List.length kept_params;
                runtime_fields = List.length kept_fields;
              }
        | Core_ir.Enum _ ->
            Anf_ir.Boxed_enum
              {
                ctors =
                  List.map
                    (fun ci ->
                      {
                        Anf_ir.ctor_sym = ci.ci_ctor.ctor_sym;
                        ctor_tag = ci.ci_tag;
                        ctor_arity = ci.ci_runtime_arity;
                      })
                    ctors;
                gadt_narrowed = is_gadt;
              }
        | Core_ir.Abstract | Core_ir.Effect _ -> Anf_ir.Abstract_layout
      in
      {
        ni_nominal = n;
        ni_layout = layout;
        ni_param_qtys = param_qtys;
        ni_kept_params = kept_params;
        ni_fields = fields;
        ni_kept_fields = kept_fields;
        ni_ctors = ctors;
      })
    all_nominals

let is_runtime_intrinsic = function
  | Intrinsic_id.Ty_unit | Intrinsic_id.Ty_void | Intrinsic_id.Ty_bool
  | Intrinsic_id.Ty_nat | Intrinsic_id.Ty_int | Intrinsic_id.Ty_float
  | Intrinsic_id.Ty_char | Intrinsic_id.Ty_string | Intrinsic_id.Ty_imm_bytes
  | Intrinsic_id.Ty_bytes | Intrinsic_id.Ty_any_box
  | Intrinsic_id.Ty_send_any_box | Intrinsic_id.Ty_region
  | Intrinsic_id.Ty_scope | Intrinsic_id.Ty_cell | Intrinsic_id.Ty_ref
  | Intrinsic_id.Ty_mut_buf | Intrinsic_id.Ty_boundary | Intrinsic_id.Ty_array
  | Intrinsic_id.Ty_mut_array | Intrinsic_id.Ty_raw_cont
  | Intrinsic_id.Ty_continuation | Intrinsic_id.Ty_domain
  | Intrinsic_id.Ty_channel | Intrinsic_id.Ty_state_slot
  | Intrinsic_id.Ty_send_fn | Intrinsic_id.Ty_code | Intrinsic_id.Ty_type_id
  | Intrinsic_id.Ty_task | Intrinsic_id.Ty_async_mutex
  | Intrinsic_id.Ty_async_queue | Intrinsic_id.Ty_async_promise
  | Intrinsic_id.Proof_decide | Intrinsic_id.Eff_div | Intrinsic_id.Eff_local
  | Intrinsic_id.Eff_thread | Intrinsic_id.Eff_live_state
  | Intrinsic_id.Eff_unsafe | Intrinsic_id.Eff_ffi | Intrinsic_id.Eff_meta
  | Intrinsic_id.Eff_mask | Intrinsic_id.Eff_mask_behind -> false
  | _ -> true

let intrinsic_qties ctx id =
  match Core_env.intrinsic ctx.cenv id with
  | None -> []
  | Some sym -> (
      match Core_env.find_def ctx.cenv sym with
      | None -> []
      | Some d ->
          let rec go ty =
            match Nbe.whnf ctx.cenv ty with
            | Core_ir.CPi (b, _, ret) ->
                if is_level_binder ctx.cenv b then go ret
                else b.qty :: go ret
            | _ -> []
          in
          go d.def_ty)

let lookup_ctor ctx sym =
  match Symbol.Map.find_opt sym ctx.ctor_tags with
  | None -> None
  | Some (nom_sym, tag) -> (
      match Symbol.Map.find_opt nom_sym ctx.infos with
      | None -> None
      | Some info ->
          let rec find = function
            | [] -> None
            | ci :: rest ->
                if Symbol.equal ci.ci_ctor.ctor_sym sym then
                  Some (info, ci, tag)
                else find rest
          in
          find info.ni_ctors)

let find_nom ctx sym =
  match Symbol.Map.find_opt sym ctx.infos with
  | Some info -> info
  | None -> failwith ("lower erase: unknown nominal " ^ Symbol.qualified sym)

let field_abs_index info orig_idx =
  match List.nth_opt info.ni_fields orig_idx with
  | None -> failwith "lower erase: field index out of bounds"
  | Some (f : Core_ir.field) ->
      if f.field_binder.qty = Core_ir.QZero then
        failwith "lower erase: runtime projection of an erased field";
      let rank =
        List.length (List.filter (fun i -> i < orig_idx) info.ni_kept_fields)
      in
      List.length info.ni_kept_params + rank

let is_nat_zero ctx sym =
  match ctx.nat_zero with
  | Some z -> Symbol.equal z sym
  | None -> false

let is_nat_succ ctx sym =
  match ctx.nat_succ with
  | Some s -> Symbol.equal s sym
  | None -> false

let apply_more base rest =
  List.fold_left (fun acc e -> EApp (acc, e)) base rest

let rec erase_tm ctx (tm : Core_ir.tm) : e_tm =
  match tm with
  | CVar v -> EVar v
  | CGlobal (sym, _) -> (
      match Core_env.find_def ctx.cenv sym with
      | Some d -> (
          match d.def_intrinsic with
          | Some id when is_runtime_intrinsic id -> EIntrinsicRef id
          | Some _ -> ETypeTerm
          | None -> EGlobal sym)
      | None ->
          if is_nat_zero ctx sym then ENatZero
          else if is_nat_succ ctx sym then (
            match lookup_ctor ctx sym with
            | Some (_, ci, _) -> (
                let binders =
                  List.filter
                    (fun (b : Core_ir.binder) -> b.qty = Core_ir.QOmega)
                    (ci.ci_ctor.ctor_implicits @ ci.ci_ctor.ctor_args)
                in
                match binders with
                | b :: _ -> ELam (b.var, ENatSucc (EVar b.var))
                | [] ->
                    failwith
                      "lower erase: Nat.succ constructor has no runtime argument")
            | None ->
                failwith "lower erase: unknown Nat.succ constructor")
          else (
            match lookup_ctor ctx sym with
            | Some (info, ci, tag) ->
                let binders =
                  List.filter
                    (fun (b : Core_ir.binder) -> b.qty = Core_ir.QOmega)
                    (ci.ci_ctor.ctor_implicits @ ci.ci_ctor.ctor_args)
                in
                let body =
                  ECtor
                    {
                      ctor = sym;
                      nominal = info.ni_nominal.nominal_sym;
                      tag;
                      unboxed = info.ni_layout = Anf_ir.Unboxed_single;
                      args = List.map (fun (b : Core_ir.binder) -> EVar b.var) binders;
                    }
                in
                List.fold_right
                  (fun (b : Core_ir.binder) acc -> ELam (b.var, acc))
                  binders body
            | None -> EGlobal sym))
  | CSort _ | CEffRow _ | CPi _ | CTupleTy _ | CTyCon _ -> ETypeTerm
  | CLit l -> ELit l
  | CLam (b, body) ->
      if b.qty = Core_ir.QZero then erase_tm ctx body
      else ELam (b.var, erase_tm ctx body)
  | CApp _ -> erase_app ctx tm
  | CLet { var; qty; rhs; body; ty = _ } ->
      if qty = Core_ir.QZero then erase_tm ctx body
      else ELet (var, erase_tm ctx rhs, erase_tm ctx body)
  | CLetRec (binds, body) ->
      ELetRec
        ( List.map (fun (v, _, rhs) -> (v, erase_tm ctx rhs)) binds,
          erase_tm ctx body )
  | CJoin j ->
      let params = j.params in
      let qtys = List.map (fun (_, q, _) -> q) params in
      let kept_syms =
        List.filter_map
          (fun (v, q, _) -> if q = Core_ir.QOmega then Some v else None)
          params
      in
      let ctx' = { ctx with joins = Symbol.Map.add j.label qtys ctx.joins } in
      EJoin
        {
          label = j.label;
          params = kept_syms;
          join_body = erase_tm ctx' j.join_body;
          rest = erase_tm ctx' j.rest;
        }
  | CJump (label, args) ->
      let qtys =
        match Symbol.Map.find_opt label ctx.joins with
        | Some qs -> qs
        | None -> List.map (fun _ -> Core_ir.QOmega) args
      in
      EJump (label, List.map (erase_tm ctx) (kept_terms qtys args))
  | CTuple xs -> ETuple (List.map (erase_tm ctx) xs)
  | CTupleProj (t, idx) -> ETupleProj (erase_tm ctx t, idx)
  | CDataCon (sym, indices, payload) -> erase_datacon ctx sym indices payload
  | CStruct (sym, indices, fields) -> erase_struct ctx sym indices fields
  | CProj { target; struct_sym; field_idx } ->
      let info = find_nom ctx struct_sym in
      let abs = field_abs_index info field_idx in
      let unboxed = info.ni_layout = Anf_ir.Unboxed_single in
      EProj { target = erase_tm ctx target; idx = abs; unboxed }
  | CMatch m -> erase_match ctx m.scrut m.scrut_ty m.branches
  | CMatchLit m ->
      EMatchLit
        {
          ml_scrut = erase_tm ctx m.scrut;
          ml_cases = List.map (fun (l, rhs) -> (l, erase_tm ctx rhs)) m.cases;
          ml_default = erase_tm ctx m.default;
        }
  | CPerform p ->
      EPerform
        {
          eff_sym = p.eff_sym;
          op_idx = p.op_idx;
          args = List.map (erase_tm ctx) p.args;
        }
  | CHandle h ->
      EHandle
        {
          ehandlers =
            List.map
              (fun (eh : Core_ir.c_eff_handler) ->
                {
                  htier =
                    (match eh.tier with
                    | Core_ir.HTier_tail_ops -> Anf_ir.Anf_tier_tail_ops
                    | Core_ir.HTier_abort -> Anf_ir.Anf_tier_abort
                    | Core_ir.HTier_ctl_scoped -> Anf_ir.Anf_tier_ctl_scoped
                    | Core_ir.HTier_ctl_detached -> Anf_ir.Anf_tier_ctl_detached);
                  heff_sym = eh.eff_sym;
                  hops =
                    List.map
                      (fun (op : Core_ir.c_handler_op) ->
                        let k_kind =
                          match op.k_mode with
                          | Core_ir.KUnused -> Anf_ir.Anf_k_unused
                          | Core_ir.KTail (v, _) -> Anf_ir.Anf_k_tail v
                          | Core_ir.KScoped (v, _) -> Anf_ir.Anf_k_scoped v
                          | Core_ir.KDetached (v, _) -> Anf_ir.Anf_k_detached v
                        in
                        {
                          op_idx = op.op_idx;
                          k_kind;
                          op_params = List.map fst op.params;
                          op_body = erase_tm ctx op.body;
                        })
                      eh.ops;
                })
              h.handlers;
          ebody = erase_tm ctx h.body;
          eret_var = h.ret_var;
          eret_expr = erase_tm ctx h.ret_body;
        }
  | CMask m ->
      EMask { skip = m.skip; eff_sym = m.eff_sym; body = erase_tm ctx m.body }
  | CIntrinsic (id, _, args) ->
      let qs = intrinsic_qties ctx id in
      let qargs = List.map (fun a -> (None, a)) args in
      erase_intrinsic ctx id ~bare_if_empty:false qs qargs

and erase_app ctx tm =
  let head, spine = Core_term.spine tm in
  match head with
  | CIntrinsic (id, _, hargs) ->
      let qs = intrinsic_qties ctx id in
      let args =
        List.map (fun a -> (None, a)) hargs
        @ List.map (fun (q, a) -> (Some q, a)) spine
      in
      erase_intrinsic ctx id ~bare_if_empty:false qs args
  | CGlobal (sym, _) -> (
      match Core_env.find_def ctx.cenv sym with
      | Some d -> (
          match d.def_intrinsic with
          | Some id when is_runtime_intrinsic id ->
              let args = List.map (fun (q, a) -> (Some q, a)) spine in
              erase_intrinsic ctx id ~bare_if_empty:true [] args
          | Some _ -> ETypeTerm
          | None -> erase_generic_app ctx head spine)
      | None -> erase_generic_app ctx head spine)
  | _ -> erase_generic_app ctx head spine

and erase_generic_app ctx head spine =
  let head_e = erase_tm ctx head in
  List.fold_left
    (fun acc (q, a) ->
      match q with
      | Core_ir.QZero -> acc
      | Core_ir.QOmega -> EApp (acc, erase_tm ctx a))
    head_e spine

and erase_intrinsic ctx id ~bare_if_empty qs qargs =
  let kept_terms_list =
    let rec assign qs acc = function
      | [] -> List.rev acc
      | (Some q, a) :: rest ->
          let qs' = match qs with _ :: t -> t | [] -> [] in
          if q = Core_ir.QOmega then assign qs' (a :: acc) rest
          else assign qs' acc rest
      | (None, a) :: rest ->
          let q, qs' =
            match qs with
            | q :: t -> (q, t)
            | [] -> (Core_ir.QOmega, [])
          in
          if q = Core_ir.QOmega then assign qs' (a :: acc) rest
          else assign qs' acc rest
    in
    assign qs [] qargs
  in
  let args = List.map (erase_tm ctx) kept_terms_list in
  let inline_local_run body_fn =
    match body_fn with
    | ELam (p, body) ->
        if Symbol.Set.mem p (free_vars_e body) then
          ELet (p, ELit Literal.LUnit, body)
        else body
    | _ -> EApp (body_fn, ELit Literal.LUnit)
  in
  match (id, args) with
  | Intrinsic_id.Unsafe_pure, thunk :: rest ->
      apply_more (EApp (thunk, ELit Literal.LUnit)) rest
  | Intrinsic_id.Unsafe_io, thunk :: rest ->
      apply_more (EApp (thunk, ELit Literal.LUnit)) rest
  | Intrinsic_id.Local_run, body_fn :: rest ->
      apply_more (inline_local_run body_fn) rest
  | _ ->
      if args = [] && bare_if_empty then EIntrinsicRef id
      else EIntrinsic (id, args)

and erase_datacon ctx sym indices payload =
  if is_nat_zero ctx sym then ENatZero
  else if is_nat_succ ctx sym then (
    match lookup_ctor ctx sym with
    | Some (_, ci, _) ->
        let arg_qtys =
          List.map (fun (b : Core_ir.binder) -> b.qty) ci.ci_ctor.ctor_args
        in
        let kept = kept_terms arg_qtys payload in
        (match kept with
        | [ e ] -> ENatSucc (erase_tm ctx e)
        | _ -> failwith "lower erase: malformed Nat.succ constructor")
    | None -> (
        match payload with
        | [ e ] -> ENatSucc (erase_tm ctx e)
        | _ -> failwith "lower erase: unknown Nat.succ constructor"))
  else
    match lookup_ctor ctx sym with
    | None ->
        failwith ("lower erase: unknown constructor " ^ Symbol.qualified sym)
    | Some (info, ci, tag) ->
        let impl_qtys =
          List.map (fun (b : Core_ir.binder) -> b.qty) ci.ci_ctor.ctor_implicits
        in
        let arg_qtys =
          List.map (fun (b : Core_ir.binder) -> b.qty) ci.ci_ctor.ctor_args
        in
        let index_args = kept_terms impl_qtys indices in
        let payload_args = kept_terms arg_qtys payload in
        let args = List.map (erase_tm ctx) (index_args @ payload_args) in
        let unboxed = info.ni_layout = Anf_ir.Unboxed_single in
        ECtor
          {
            ctor = sym;
            nominal = info.ni_nominal.nominal_sym;
            tag;
            unboxed;
            args;
          }

and type_fingerprint cenv ty =
  let buf = Buffer.create 64 in
  let rec go tm =
    match Nbe.whnf cenv tm with
    | Core_ir.CTyCon (s, lvls, args) ->
        Buffer.add_string buf "TC(";
        Buffer.add_string buf (Symbol.qualified s);
        Buffer.add_char buf ',';
        List.iter
          (fun l ->
            Buffer.add_string buf (string_of_int (Hashtbl.hash l));
            Buffer.add_char buf ';')
          lvls;
        Buffer.add_char buf '[';
        List.iter (fun a -> go a; Buffer.add_char buf ',') args;
        Buffer.add_string buf "])"
    | Core_ir.CTupleTy xs ->
        Buffer.add_string buf "TUP(";
        List.iter (fun x -> go x; Buffer.add_char buf ',') xs;
        Buffer.add_char buf ')'
    | Core_ir.CSort s ->
        Buffer.add_string buf "S(";
        Buffer.add_string buf (string_of_int (Hashtbl.hash s));
        Buffer.add_char buf ')'
    | Core_ir.CLit l ->
        Buffer.add_string buf "L(";
        Buffer.add_string buf (string_of_int (Hashtbl.hash l));
        Buffer.add_char buf ')'
    | Core_ir.CDataCon (s, idxs, ps) ->
        Buffer.add_string buf "DC(";
        Buffer.add_string buf (Symbol.qualified s);
        List.iter (fun a -> Buffer.add_char buf ','; go a) (idxs @ ps);
        Buffer.add_char buf ')'
    | Core_ir.CVar v ->
        Buffer.add_string buf "V(";
        Buffer.add_string buf (string_of_int v.Symbol.id);
        Buffer.add_char buf ')'
    | other ->
        Buffer.add_string buf "O(";
        Buffer.add_string buf (string_of_int (Hashtbl.hash other));
        Buffer.add_char buf ')'
  in
  go ty;
  Digest.to_hex (Digest.string (Buffer.contents buf))

and erase_struct ctx sym indices fields =
  match Core_env.intrinsic ctx.cenv Intrinsic_id.Trait_typerep with
  | Some tr when Symbol.equal tr sym ->
      let fp =
        match indices with
        | [ ty ] -> type_fingerprint ctx.cenv ty
        | _ -> "typerep:unknown"
      in
      ELit (Literal.LString fp)
  | _ -> (
      let info = find_nom ctx sym in
      match info.ni_nominal.nominal_kind with
      | Core_ir.Struct _ | Core_ir.Trait _ ->
          let kept_indices = kept_terms info.ni_param_qtys indices in
          let field_qtys =
            List.map (fun (f : Core_ir.field) -> f.field_binder.qty) info.ni_fields
          in
          let kept_fields = kept_terms field_qtys fields in
          EStruct (sym, List.map (erase_tm ctx) (kept_indices @ kept_fields))
      | _ -> failwith "lower erase: struct construction of a non-structural nominal")

and erase_match ctx scrut scrut_ty branches =
  let sym_opt =
    match Nbe.whnf ctx.cenv scrut_ty with
    | Core_ir.CTyCon (s, _, _) -> Some s
    | _ -> None
  in
  let branch_is_nat (b : Core_ir.c_branch) =
    is_nat_zero ctx b.ctor_sym || is_nat_succ ctx b.ctor_sym
  in
  let is_nat =
    (match (ctx.nat_type, sym_opt) with
    | Some nt, Some s -> Symbol.equal nt s
    | _ -> false)
    || List.exists branch_is_nat branches
  in
  if is_nat && Option.is_some ctx.nat_zero && Option.is_some ctx.nat_succ then (
    let zero_sym = Option.get ctx.nat_zero in
    let succ_sym = Option.get ctx.nat_succ in
    let zero_b =
      List.find_opt (fun (b : Core_ir.c_branch) -> Symbol.equal b.ctor_sym zero_sym) branches
    in
    let succ_b =
      List.find_opt (fun (b : Core_ir.c_branch) -> Symbol.equal b.ctor_sym succ_sym) branches
    in
    let zero_b =
      match zero_b with
      | Some b -> b
      | None -> failwith "lower erase: Nat match missing Zero branch"
    in
    let succ_b =
      match succ_b with
      | Some b -> b
      | None -> failwith "lower erase: Nat match missing Succ branch"
    in
    let succ_vars =
      List.filter_map
        (fun (v, q, _) -> if q = Core_ir.QOmega then Some v else None)
        succ_b.bound_vars
    in
    let succ_var =
      match succ_vars with
      | [ v ] -> v
      | [] -> Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local "nat_pred"
      | _ ->
          failwith
            "lower erase: Nat.succ branch binds more than one runtime argument"
    in
    EMatchNat
      {
        mn_scrut = erase_tm ctx scrut;
        mn_zero_case = erase_tm ctx zero_b.rhs;
        mn_succ_var = succ_var;
        mn_succ_case = erase_tm ctx succ_b.rhs;
      })
  else
    let nom_sym =
      match sym_opt with
      | Some s -> s
      | None -> (
          match branches with
          | b :: _ -> (
              match lookup_ctor ctx b.ctor_sym with
              | Some (info, _, _) -> info.ni_nominal.nominal_sym
              | None ->
                  failwith "lower erase: match on unknown constructor")
          | [] ->
              failwith "lower erase: empty match without nominal scrutinee type")
    in
    let cases =
      List.map
        (fun (br : Core_ir.c_branch) ->
          let tag =
            match lookup_ctor ctx br.ctor_sym with
            | Some (_, _, tag) -> tag
            | None ->
                failwith
                  ("lower erase: unknown constructor "
                  ^ Symbol.qualified br.ctor_sym)
          in
          let vars =
            List.filter_map
              (fun (v, q, _) -> if q = Core_ir.QOmega then Some v else None)
              br.bound_vars
          in
          {
            mc_tag = tag;
            mc_ctor = br.ctor_sym;
            mc_vars = vars;
            mc_rhs = erase_tm ctx br.rhs;
          })
        branches
    in
    EMatch
      {
        em_scrut = erase_tm ctx scrut;
        em_nominal = nom_sym;
        em_cases = cases;
        em_default = None;
      }

and erase_module env (m : Core_ir.modul) =
  let all_nominals =
    List.fold_left
      (fun acc (n : Core_ir.nominal) ->
        Symbol.Map.add n.nominal_sym n acc)
      (Symbol.Map.fold
         (fun sym n acc -> Symbol.Map.add sym n acc)
         env.Core_env.nominals Symbol.Map.empty)
      m.nominals
  in
  let infos = compute_infos env all_nominals in
  let ctor_tags =
    Symbol.Map.fold
      (fun _ info acc ->
        List.fold_left
          (fun acc ci ->
            Symbol.Map.add ci.ci_ctor.ctor_sym
              (info.ni_nominal.nominal_sym, ci.ci_tag)
              acc)
          acc info.ni_ctors)
      infos Symbol.Map.empty
  in
  let ctx0 =
    {
      cenv = env;
      infos;
      ctor_tags;
      joins = Symbol.Map.empty;
      nat_type = Core_env.lang env Lang_item.Nat_type;
      nat_zero = Core_env.lang env Lang_item.Nat_zero;
      nat_succ = Core_env.lang env Lang_item.Nat_succ;
    }
  in
  let layouts =
    Symbol.Map.fold
      (fun sym info acc -> (sym, info.ni_layout) :: acc)
      infos []
    |> List.sort (fun (a, _) (b, _) -> Symbol.compare a b)
  in
  let is_state_slot_ty ty =
    match Nbe.whnf env ty with
    | Core_ir.CTyCon (s, _, [ _ ]) -> (
        match Core_env.find_def env s with
        | Some d -> d.def_intrinsic = Some Intrinsic_id.Ty_state_slot
        | None -> false)
    | _ -> false
  in
  let state_headers =
    List.filter
      (fun (d : Core_ir.definition) ->
        d.def_body = None && is_state_slot_ty d.def_ty)
      m.defs
  in
  let find_state_header (d : Core_ir.definition) =
    let name = d.def_sym.Symbol.orig_name in
    let suffix = "#init" in
    let slen = String.length suffix in
    let nlen = String.length name in
    if nlen <= slen || String.sub name (nlen - slen) slen <> suffix then None
    else
      let base = String.sub name 0 (nlen - slen) in
      List.find_opt
        (fun (h : Core_ir.definition) ->
          h.def_sym.Symbol.module_path = d.def_sym.Symbol.module_path
          && h.def_sym.Symbol.orig_name = base)
        state_headers
  in
  let result_sort env ty =
    let rec go ty =
      match Nbe.whnf env ty with
      | Core_ir.CPi (_, _, ret) -> go ret
      | Core_ir.CSort _ -> true
      | _ -> false
    in
    go ty
  in
  let defs =
    List.filter_map
      (fun (d : Core_ir.definition) ->
        match find_state_header d with
        | Some header -> (
            match d.def_body with
            | Some body ->
                Some
                  {
                    ed_sym = d.def_sym;
                    ed_ty = header.def_ty;
                    ed_body = erase_tm ctx0 body;
                    ed_kind = EDef_state_init header.def_sym;
                  }
            | None -> None)
        | None -> (
            match d.def_body with
            | Some body
              when d.def_intrinsic = None && not (result_sort env d.def_ty) ->
                Some
                  {
                    ed_sym = d.def_sym;
                    ed_ty = d.def_ty;
                    ed_body = erase_tm ctx0 body;
                    ed_kind = EDef_runtime;
                  }
            | Some _ | None -> None))
      m.defs
  in
  {
    emod_path = m.module_path;
    emod_defs = defs;
    emod_layouts = layouts;
  }
