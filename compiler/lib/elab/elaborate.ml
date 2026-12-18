open Core_ir
open Elab_context

let rec infer ctx (expr : Resolved_ast.r_expr) =
  match Elab_terms.infer ops ctx expr with
  | Some result -> result
  | None -> (
      match Elab_control.infer ops ctx expr with
      | Some result -> result
      | None -> error expr.span "this expression requires an expected type")

and check ctx (expr : Resolved_ast.r_expr) want =
  match Elab_instances.check_record ops ctx expr want with
  | Some result -> result
  | None -> (
      match Elab_terms.check ops ctx expr want with
      | Some result -> result
      | None -> (
          match Elab_control.check ops ctx expr want with
          | Some result -> result
          | None ->
              let expr_core, actual, eff = infer ctx expr in
              sub_ty ctx expr.span actual want;
              expr_core, eff))

and typ ctx (expr : Resolved_ast.r_expr) =
  let term, kind, eff = infer ctx expr in
  Eff_infer.sub_eff ctx.u expr.span eff empty_row;
  (match whnf ctx kind with
  | CSort _ -> ()
  | CVar v when Unify.is_meta ctx.u v ->
      let level = Unify.fresh_level ctx.u expr.span in
      Unify.unify ctx.u expr.span kind (CSort (SType level))
  | _ -> error expr.span "expected a type or kind");
  term

and lambda ctx params rhs want = Elab_control.lambda ops ctx params rhs want

and ops = { infer; check; typ; lambda }

let new_kind ctx span =
  Unify.fresh ctx.u span ~kind:(CSort (SType (Unify.fresh_level ctx.u span)))

let check_kinds ctx binders =
  List.fold_left (fun (ctx, rev) (rb : Resolved_ast.r_binder) ->
    let ty = match rb.ty_opt with Some expr -> typ ctx expr | None -> new_kind ctx rb.span in
    let b = {
      var = rb.sym;
      qty = (match rb.qty with `Zero -> QZero | `Omega -> QOmega);
      info = (match rb.licit with
        | Licit_explicit -> BExplicit | Licit_implicit_zero -> BImplicit | Licit_dict -> BDict);
      ty;
    } in
    bind ctx b, b :: rev) (ctx, []) binders

let attr_intrinsic (d : Resolved_ast.resolved_def) =
  let parse name r_attr_span =
    match Intrinsic_id.of_string name with
    | Some id -> Some id
    | None -> error r_attr_span ("unknown intrinsic '" ^ name ^ "'")
  in
  let annotation = List.find_opt (fun (a : Resolved_ast.r_attr) -> a.r_attr_name = "intrinsic") d.attrs in
  match annotation with
  | None -> (
      match d.kind with
      | RDef_intrinsic name -> parse name d.span
      | _ -> None)
  | Some { r_attr_args = [ { desc = RLit (LString name); _ } ]; r_attr_span; _ } ->
      parse name r_attr_span
  | Some a -> error a.r_attr_span "intrinsic expects one string ID"

let is_value d =
  match d.Resolved_ast.kind with
  | RDef_let ([], RRhs_expr _) | RDef_state _ -> true
  | RDef_let _ | RDef_extern _ | RDef_intrinsic _ | RDef_migrate _ -> false

let def_header (d : Resolved_ast.resolved_def) ty =
  { def_sym = d.sym; def_ty = ty; def_body = None; def_eff = empty_row;
    def_transparent = false; def_is_value = is_value d;
    def_intrinsic = attr_intrinsic d; def_span = d.span }

let add_def ctx def = Unify.set_env ctx.u (Core_env.register_def (env ctx) def)
let add_nominal ctx n = Unify.set_env ctx.u (Core_env.register_nominal (env ctx) n)

let binders_of_signature ctx d ty =
  let rec unwind rev candidate =
    match whnf ctx candidate with
    | CPi (b, _, rest) -> unwind (b :: rev) rest
    | CSort sort -> List.rev rev, sort
    | _ -> error d.Resolved_ast.span "nominal signature must end in a sort"
  in
  unwind [] ty

let default_nominal_type = function
  | Resolved_ast.RDef_let (params, _) ->
      List.fold_right (fun (pat : Resolved_ast.r_pat) ret ->
        match pat.pdesc with
        | RPat_var var ->
            CPi ({ var; qty = QZero; info = BExplicit; ty = CSort (SType (LConst 0)) }, empty_row, ret)
        | _ -> error pat.pspan "nominal parameters must be names") params (CSort (SType (LConst 0)))
  | _ -> CSort (SType (LConst 0))

let state_slot ctx span ty = CTyCon (intrinsic ctx span Intrinsic_id.Ty_state_slot, [], [ty])

let header ctx (d : Resolved_ast.resolved_def) =
  let nominal = Elab_nominal.is_nominal d in
  let auto_implicits =
    if not nominal then d.auto_implicits
    else
      let signature_symbols = Option.fold ~none:Symbol.Set.empty
        ~some:(Renamer.collect_expr_symbols Symbol.Set.empty) d.sig_opt in
      List.filter (fun (b : Resolved_ast.r_binder) -> Symbol.Set.mem b.sym signature_symbols)
        d.auto_implicits
  in
  let sig_ctx, rev = check_kinds ctx auto_implicits in
  let open_ty = match d.sig_opt with
    | Some source -> typ sig_ctx source
    | None when nominal -> default_nominal_type d.kind
    | None -> new_kind ctx d.span
  in
  let forall_prefix =
    match d.sig_opt with
    | None -> 0
    | Some source ->
        let rec count (e : Resolved_ast.r_expr) =
          match e.desc with
          | RPi (b, _, rest)
            when b.qty = `Zero && b.licit <> Licit_explicit ->
              1 + count rest
          | _ -> 0
        in
        count source
  in
  let rec peel n ty acc =
    if n <= 0 then (List.rev acc, ty)
    else
      match Unify.zonk ctx.u ty with
      | CPi (b, eff, rest) -> peel (n - 1) rest ((b, eff) :: acc)
      | _ -> (List.rev acc, ty)
  in
  let anchored, rest_ty = peel forall_prefix open_ty [] in
  let inner = List.fold_left (fun ret b -> CPi (b, empty_row, ret)) rest_ty rev in
  let ty =
    List.fold_right (fun (b, eff) ret -> CPi (b, eff, ret)) anchored inner
  in
  let public_ty = match d.kind with RDef_state _ -> state_slot ctx d.span ty | _ -> ty in
  let def = def_header d public_ty in
  add_def ctx def;
  if nominal then (
    let params, sort = binders_of_signature ctx d ty in
    add_nominal ctx { nominal_sym = d.sym; nominal_params = params; nominal_sort = sort;
      nominal_kind = Abstract; nominal_opaque = (d.vis = Vis_pub_opaque); nominal_span = d.span });
  d, def, ty

let groups (m : Resolved_ast.modul) =
  let by_symbol = List.fold_left (fun map (d : Resolved_ast.resolved_def) ->
    Symbol.Map.add d.sym d map) Symbol.Map.empty m.defs in
  List.map (List.map (fun symbol -> Symbol.Map.find symbol by_symbol)) (Dep_dag.sccs m.dep_dag)

let assemble path defs nominals : Core_ir.modul = { module_path = path; defs; nominals }

let zonk_nominal ctx n =
  let z = Unify.zonk ctx.u in
  let b binder = { binder with ty = z binder.ty } in
  let fields xs = List.map (fun f -> { f with field_binder = b f.field_binder;
    field_default = Option.map z f.field_default }) xs in
  let nominal_sort = match z (CSort n.nominal_sort) with CSort s -> s | _ -> n.nominal_sort in
  let nominal_kind = match n.nominal_kind with
    | Abstract -> Abstract
    | Struct fs -> Struct (fields fs)
    | Trait fs -> Trait (fields fs)
    | Effect ops -> Effect (List.map (fun op -> { op with op_ty = z op.op_ty }) ops)
    | Enum cs -> Enum (List.map (fun c -> { c with
        ctor_implicits = List.map b c.ctor_implicits; ctor_args = List.map b c.ctor_args;
        ctor_record = Option.map fields c.ctor_record;
        ctor_ret = z c.ctor_ret }) cs)
  in
  { n with nominal_params = List.map b n.nominal_params; nominal_sort; nominal_kind }

let zonk_definition ctx d =
  { d with def_ty = Unify.zonk ctx.u d.def_ty;
    def_body = Option.map (Unify.zonk ctx.u) d.def_body;
    def_eff = Unify.zonk_row ctx.u d.def_eff }

let checked_zonk ctx d =
  let d = zonk_definition ctx d in
  let checked = Unify.check_no_metas ctx.u d.def_span in
  checked d.def_ty;
  checked (CEffRow d.def_eff);
  Option.iter checked d.def_body;
  d



let finish_source ctx (d, def, ty) =
  let checked body eff =
    [ { def with def_body = Some body; def_eff = eff;
        def_transparent = (d.Resolved_ast.vis <> Vis_pub_opaque) } ]
  in
  match d.Resolved_ast.kind with
  | RDef_extern _ | RDef_intrinsic _ -> [ def ]
  | RDef_migrate _ -> error d.span "state migration declarations require the Live Kernel"
  | RDef_state init ->
      let body, eff = check (allow ctx (Some empty_row)) init ty in
      Eff_infer.sub_eff ctx.u init.span eff empty_row;
      let name = Symbol.fresh ~module_path:d.sym.module_path ~ns:Symbol.Ns_def (d.sym.orig_name ^ "#init") in
      let init = { def with def_sym = name; def_ty = ty; def_body = Some body } in
      [ def; init ]
  | RDef_let (params, rhs) -> (
      match rhs with
      | RRhs_enum _ -> error d.span "enum has no checked nominal declaration"
      | RRhs_expr body when d.sig_opt = None && params = [] ->
          let tm, inferred, eff = infer ctx body in
          sub_ty ctx d.span inferred ty;
          checked tm eff
      | RRhs_expr body when d.sig_opt = None ->
          let src : Resolved_ast.r_expr = { desc = RLam (params, body); span = d.span } in
          let tm, inferred, eff = infer ctx src in
          sub_ty ctx d.span inferred ty;
          checked tm eff
      | RRhs_clauses _ when d.sig_opt = None ->
          error d.span "a recursive clause definition needs a signature"
      | RRhs_expr _ | RRhs_clauses _ ->
          let tm, eff = lambda ctx params rhs ty in
          checked tm eff)

let check_one_module metadata traits imported (src : Resolved_ast.modul) =
  let path = src.module_path in
  let imported = Core_env.with_path imported path in
  let u = Unify.create imported in
  let ctx = { u; traits; meta = metadata; locals = Symbol.Map.empty; givens = []; subst = []; allowed = None } in
  let header_groups = ref [] in
  let nominals = ref [] in
  let members = ref [] in
  List.iter
    (fun group ->
      let entries = List.map (fun d -> header ctx d) group in
      header_groups := !header_groups @ [ entries ];
      let classified =
        List.filter_map
          (fun ((d : Resolved_ast.resolved_def), _, ty) ->
            Option.map (fun n -> (d, n)) (Elab_nominal.classify ops ctx d (Some ty)))
          entries
      in
      List.iter (fun (_, n) -> add_nominal ctx n) classified;
      List.iter
        (fun (d, n) ->
          Elab_instances.register ctx d n;
          let generated = Elab_nominal.register_members ctx n in
          List.iter (add_def ctx) generated;
          nominals := n :: !nominals;
          members := List.rev_append generated !members)
        classified)
    (groups src);
  let nominals = List.rev !nominals in
  let members = List.rev !members in
  let instances =
    List.map
      (fun i ->
        let instance = Elab_instances.impl ops ctx i in
        add_def ctx instance;
        instance)
      src.impls
  in
  let definitions =
    List.concat_map
      (fun group ->
        let checked =
          List.concat_map
            (fun (((d : Resolved_ast.resolved_def), header, _) as entry) ->
              if Elab_nominal.is_nominal d then [ header ]
              else finish_source ctx entry)
            group
        in
        let checked = List.map (zonk_definition ctx) checked in
        Totality.check_module (env ctx) (assemble path checked []);
        List.iter (add_def ctx) checked;
        checked)
      !header_groups
  in
  Eff_infer.default u;
  Unify.finish u;
  let defs = List.map (checked_zonk ctx) (definitions @ List.rev members @ instances) in
  let nominals = List.map (zonk_nominal ctx) nominals in
  let verified = assemble path defs nominals in
  Positivity.check_module imported verified;
  Totality.check_module imported verified;
  if Sys.getenv_opt "MAFUYU_SKIP_LINT" = None then
    Core_lint.check_module imported verified;
  Core_env.add_module imported verified, verified

let check_modules metadata modules =
  let lang tag = metadata.Renamer.lookup_lang (Lang_item.to_string tag) in
  let traits = Trait_db.create () in
  let visit (env, acc) (src : Resolved_ast.modul) =
    let env', verified = check_one_module metadata traits env src in
    (env', verified :: acc)
  in
  let _, reverse = List.fold_left visit (Core_env.empty ~lang [], []) modules in
  List.rev reverse
