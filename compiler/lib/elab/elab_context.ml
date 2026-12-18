open Core_ir

type t = {
  u : Unify.t;
  traits : Trait_db.t;
  meta : Renamer.lookup_meta;
  locals : binder Symbol.Map.t;
  givens : (tm * tm) list;
  subst : Pattern_elab.subst;
  allowed : eff_row option;
}

type answer = tm * tm * eff_row

type ops = {
  infer : t -> Resolved_ast.r_expr -> answer;
  check : t -> Resolved_ast.r_expr -> tm -> tm * eff_row;
  typ : t -> Resolved_ast.r_expr -> tm;
  lambda : t -> Resolved_ast.r_pat list -> Resolved_ast.r_rhs -> tm -> tm * eff_row;
}

let env ctx = Unify.env ctx.u
let error span message = Diagnostic.raise_error Diagnostic.Elaborate span message
let allow ctx allowed = { ctx with allowed }

let bind ctx b =
  let givens = match b.info with
    | BDict -> (b.ty, CVar b.var) :: ctx.givens
    | BImplicit | BExplicit -> ctx.givens
  in
  { ctx with locals = Symbol.Map.add b.var b ctx.locals; givens }

let refine ctx subst =
  { ctx with subst = ctx.subst @ subst }

let resolve ctx term = Unify.zonk ctx.u (Pattern_elab.apply_all ctx.subst term)

let local ctx var =
  Option.map (fun b -> { b with ty = resolve ctx b.ty }) (Symbol.Map.find_opt var ctx.locals)

let decide_context ctx =
  let e = env ctx in
  Symbol.Map.fold
    (fun v b (locals, assumptions) ->
      let ty = resolve ctx b.ty in
      let locals = (v, ty) :: locals in
      let assumptions =
        if b.qty = QZero && Decide.equality_sides e ty <> None then
          ty :: assumptions
        else assumptions
      in
      (locals, assumptions))
    ctx.locals ([], [])

let whnf ctx term = Nbe.whnf (env ctx) (resolve ctx term)

let fresh ctx ?(qty = QOmega) ?(info = BExplicit) name ty =
  let var = Symbol.fresh ~module_path:(Core_env.path (env ctx)) ~ns:Symbol.Ns_local name in
  { var; qty; info; ty }

let intrinsic ctx span id =
  match Core_env.intrinsic (env ctx) id with
  | Some sym -> sym
  | None -> error span ("Undefined intrinsic " ^ Intrinsic_id.to_string id)

let lang ctx span item =
  match Core_env.lang (env ctx) item with
  | Some sym -> sym
  | None -> error span ("Undefined Lang_item " ^ Lang_item.to_string item)

let primitive ctx span id = CTyCon (intrinsic ctx span id, [], [])

let goal_has_rigid ctx tm =
  let u = ctx.u in
  Symbol.Set.exists
    (fun v ->
      Unify.meta_of u v = None && local ctx v <> None)
    (Unify.fv_tm (resolve ctx tm))

let solve ctx span goal =
  let locals = match ctx.subst with
    | [] -> ctx.givens
    | _ -> List.map (fun (head, term) -> resolve ctx head, resolve ctx term) ctx.givens
  in
  let goal = resolve ctx goal in
  let snap = Unify.snapshot ctx.u in
  let rigid = goal_has_rigid ctx goal in
  let rec custom budget goal =
    if budget <= 0 then None
    else
      let goal = resolve ctx goal in
      match Trait_db.local_evidence ctx.u span locals goal with
      | Some evidence -> Some evidence
      | None -> (
          match goal with
          | CTyCon (tr, _, _) -> (
              match Trait_db.sealed_of ctx.traits tr with
              | Some _ -> None
              | None ->
                  let candidates =
                    Option.value
                      (Hashtbl.find_opt ctx.traits.Trait_db.instances tr)
                      ~default:[]
                  in
                  let scope = List.map snd (Symbol.Map.bindings ctx.locals) in
                  let try_instance (inst : Trait_db.instance) =
                    let var_terms =
                      List.map
                        (fun (b : binder) ->
                          let m = Unify.fresh ctx.u ~scope span ~kind:b.ty in
                          (b.var, m))
                        inst.Trait_db.vars
                    in
                    let subst tm =
                      List.fold_left
                        (fun acc (v, m) -> Core_term.subst v m acc)
                        tm var_terms
                    in
                    let head = subst inst.Trait_db.head in
                    let inst_snap = Unify.snapshot ctx.u in
                    let prev = Unify.pending_count ctx.u in
                    (try
                       Unify.unify ctx.u span head goal;
                       if Unify.pending_count ctx.u <> prev then begin
                         Unify.restore ctx.u inst_snap;
                         None
                       end
                       else
                         let terms =
                           List.map (fun (_, m) -> Unify.zonk ctx.u m) var_terms
                         in
                         if not (Trait_db.var_terms_determined ctx.u var_terms) then begin
                           Unify.restore ctx.u inst_snap;
                           None
                         end
                         else
                           let dicts =
                             List.map
                               (fun q -> custom (budget - 1) (subst q))
                               inst.Trait_db.prerequisites
                           in
                           if List.exists Option.is_none dicts then begin
                             Unify.restore ctx.u inst_snap;
                             None
                           end
                           else
                             Some
                               (Trait_db.instance_evidence inst terms
                                  (List.map Option.get dicts))
                     with Diagnostic.Error _ ->
                       Unify.restore ctx.u inst_snap;
                       None)
                  in
                  let matches = List.filter_map try_instance candidates in
                  match matches with
                  | [] -> None
                  | [ evidence ] -> Some evidence
                  | _ ->
                      error span
                        ("ambiguous trait goal for " ^ Symbol.qualified tr))
          | _ -> None)
  in
  let scope = List.map snd (Symbol.Map.bindings ctx.locals) in
  try Trait_db.solve ctx.traits ctx.u span ~scope ~locals ~goal
  with Diagnostic.Error _ as exn ->
    if not rigid then raise exn
    else begin
      Unify.restore ctx.u snap;
      match custom 32 goal with
      | Some evidence -> evidence
      | None ->
          Unify.restore ctx.u snap;
          raise exn
    end


let join ctx span a b =
  let a = Unify.zonk_row ctx.u a and b = Unify.zonk_row ctx.u b in
  (match (a.eff_tail, b.eff_tail) with
  | Some x, Some y when not (Symbol.equal x y) ->
      let fx = Unify.tail_is_flex ctx.u (Some x)
      and fy = Unify.tail_is_flex ctx.u (Some y) in
      if fx || fy then
        (try
           Unify.unify_eff_row ctx.u span
             { eff_items = []; eff_tail = Some x }
             { eff_items = []; eff_tail = Some y }
         with Diagnostic.Error _ -> ())
  | _ -> ());
  Eff_infer.join ctx.u span a b


let pi_eval b arg eff ret =
  let subst = Core_term.subst b.var arg in
  let row = match subst (CEffRow eff) with
    | CEffRow row -> row
    | _ -> invalid_arg "Elab_context.pi_eval: expected effect row"
  in
  row, subst ret
(* Structural subtyping mirroring [Eff_infer], with flexible universe-level
   metas solved eagerly and effect-row terms (which may be metavariables of
   sort [Effects]) compared through the row algebra so that a row meta is
   always solved to a proper [CEffRow] rather than a bare term. *)
let rec sub_ty ctx span actual expected =
  let u = ctx.u in
  let actual = whnf ctx actual and expected = whnf ctx expected in
  let row_meta v =
    match Unify.meta_of u v with
    | Some m when m.m_sol = None -> (
        match whnf ctx m.m_kind with CSort SEffects -> true | _ -> false)
    | _ -> false
  in
  let row_of_term t =
    match t with
    | CEffRow r -> Some r
    | CVar v when row_meta v -> Some { eff_items = []; eff_tail = Some v }
    | CVar v -> (
        match local ctx v with
        | Some b when (match whnf ctx b.ty with CSort SEffects -> true | _ -> false) ->
            Some { eff_items = []; eff_tail = Some v }
        | _ -> None)
    | _ -> None
  in
  let solve_flexible l1 l2 =
    let l1 = Unify.zonk_level u l1 and l2 = Unify.zonk_level u l2 in
    let solve v target =
      match Hashtbl.find_opt u.Unify.levels v with
      | Some lm when lm.Unify.lv_sol = None
                    && not (Unify.level_occurs v target) ->
          lm.Unify.lv_sol <- Some target
      | _ -> ()
    in
    (match l1 with LVar v -> solve v l2 | _ -> ());
    (match l2 with LVar v -> solve v l1 | _ -> ())
  in
  let sort_head = function
    | CSort (SType l) -> Some (`Type l)
    | CSort (STrait l) -> Some (`Trait l)
    | _ -> None
  in
  let is_marker_item item =
    match whnf ctx item with
    | CTyCon (s, _, _) -> Core_env.is_marker_sym (Unify.env u) s
    | _ -> false
  in
  let is_effect_meta_item item =
    match whnf ctx item with
    | CVar v -> (
        match Unify.meta_of u v with
        | Some m when m.m_sol = None -> (
            match whnf ctx m.m_kind with CSort SEffect -> true | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let align_effect_metas r_act r_exp =
    let solve_items meta_side concrete_side =
      let metas = List.filter is_effect_meta_item meta_side.eff_items in
      let concretes =
        List.filter
          (fun it -> (not (is_effect_meta_item it)) && not (is_marker_item it))
          concrete_side.eff_items
      in
      if List.length metas = List.length concretes then
        List.iter2
          (fun m_item c_item -> Unify.unify u span m_item c_item)
          metas concretes
    in
    solve_items r_exp r_act;
    solve_items r_act r_exp
  in
  let sub_eff_rows r1 r2 =
    let r1 = Unify.zonk_row u r1 and r2 = Unify.zonk_row u r2 in
    align_effect_metas r1 r2;
    let r1 = Unify.zonk_row u r1 and r2 = Unify.zonk_row u r2 in
    let snap = Unify.snapshot u in
    try Unify.sub_eff_row u span r1 r2
    with Diagnostic.Error _ as ex -> (
      Unify.restore u snap;
      try Unify.unify_eff_row u span r1 r2
      with Diagnostic.Error _ ->
        Unify.restore u snap;
        raise ex)
  in
  match actual, expected with
  | CPi (b1, e1, r1), CPi (b2, e2, r2) ->
      if b1.qty <> b2.qty then
        error span "function quantity mismatch in subtyping";
      sub_ty ctx span b2.ty b1.ty;
      let e2 = Unify.subst_row b2.var (CVar b1.var) e2 in
      let r2 = Core_term.subst b2.var (CVar b1.var) r2 in
      sub_eff_rows e1 e2;
      sub_ty ctx span r1 r2
  | CTyCon (s1, l1, a1), CTyCon (s2, l2, a2) when Symbol.equal s1 s2 ->
      if List.length l1 <> List.length l2 || List.length a1 <> List.length a2 then
        error span "type constructor arity mismatch in subtyping";
      List.iter2 (fun x y -> Unify.unify_level u span x y) l1 l2;
      List.iteri
        (fun i (x, y) ->
          match Eff_infer.variance_at u s1 i with
          | Positivity.Covariant -> sub_ty ctx span x y
          | Positivity.Contravariant -> sub_ty ctx span y x
          | Positivity.Invariant | Positivity.Irrelevant ->
              sub_ty ctx span x y;
              sub_ty ctx span y x)
        (List.combine a1 a2)
  | CTupleTy a1, CTupleTy a2 ->
      if List.length a1 <> List.length a2 then error span "tuple arity mismatch";
      List.iter2 (fun x y -> sub_ty ctx span x y) a1 a2
  | CEffRow r1, CEffRow r2 -> sub_eff_rows r1 r2
  | CSort s1, CSort s2 -> (
      match sort_head (CSort s1), sort_head (CSort s2) with
      | Some (`Type l1), Some (`Type l2)
      | Some (`Trait l1), Some (`Trait l2) ->
          solve_flexible l1 l2;
          Unify.level_le u span (Unify.zonk_level u l1) (Unify.zonk_level u l2)
      | Some (`Trait l1), Some (`Type l2) ->
          solve_flexible l1 l2;
          Unify.level_le u span (Unify.zonk_level u l1) (Unify.zonk_level u l2)
      | _ ->
          if s1 = s2 then () else Unify.unify u span actual expected)
  | _ -> (
      let head, args = Core_term.spine actual in
      let head2, args2 = Core_term.spine expected in
      let same_var_head =
        match (head, head2) with
        | CVar v1, CVar v2 -> Symbol.equal v1 v2
        | _ -> false
      in
      if args <> [] && List.length args = List.length args2 && same_var_head then
        List.iter2
          (fun (_, x) (_, y) ->
            sub_ty ctx span x y;
            sub_ty ctx span y x)
          args args2
      else
        match row_of_term actual, row_of_term expected with
        | Some r1, Some r2 -> sub_eff_rows r1 r2
        | _ -> Unify.unify u span actual expected)
