(* Layer 2 base term elaboration.

   This module owns the *neutral* expression forms: variables and globals,
   sorts and universe levels, literals (including the [FromNat] numeric hook),
   tuples and tuple projection, dependent function types with effect-row
   splicing, ascription, ordinary/named/explicit applications with implicit and
   dictionary instantiation, constructor heads (including [RUnqualified_ctor]),
   dependent nominal-field projection, companion/trait method fallback,
   [RLet] and [RSeq], the special [maskEff] form and [decide] proofs.

   Everything that lowers to matches, handlers, records, lists, meta-programming and
   operators is left to the sibling slices: [infer]/[check] return [None] for
   exactly those forms.  Constructor and type-constructor applications are
   emitted directly as [CDataCon]/[CTyCon] (never as [CApp] on a partial
   constructor), as [Core_lint] requires. *)

open Core_ir
open Resolved_ast
module E = Elab_context

let fail _ctx span message = Diagnostic.raise_error Diagnostic.Elaborate span message
let empty_row = Core_ir.empty_row
let is_empty_row (r : eff_row) = Core_ir.is_empty_row r
let zonk ctx tm = E.resolve ctx tm
let whnf ctx tm = E.whnf ctx tm
let scope_of (ctx : E.t) = List.map snd (Symbol.Map.bindings ctx.E.locals)

let fresh_meta ctx ?(extra = []) span ty =
  Unify.fresh ctx.E.u ~scope:(scope_of ctx @ extra) span ~kind:ty

let fresh_level ctx span = Unify.fresh_level ctx.E.u span

let clone_binder ctx (b : binder) =
  let var =
    Symbol.fresh
      ~module_path:(Core_env.path (E.env ctx))
      ~ns:Symbol.Ns_local b.var.Symbol.orig_name
  in
  { b with var; ty = zonk ctx b.ty }

let apply_subst subst tm = Core_lint.apply_subst subst tm

let level_subst_all lparams lvls tm =
  Core_lint.map_levels_tm
    (fun l ->
      List.fold_left2 (fun l b v -> Core_term.level_subst b.var v l) l lparams lvls
    )
    tm

let sort_of_sort = function
  | SType l | STrait l -> l
  | SEffect | SEffects | SLevel -> LConst 0

let sort_sort = function
  | SType l | STrait l -> SType (LSucc l)
  | SEffect | SEffects | SLevel -> SType (LConst 0)

let level_max = Core_term.level_max

(* ------------------------------------------------------------------ *)
(* Builtin sort names and universe levels                             *)
(* ------------------------------------------------------------------ *)

let builtin_sort (s : Symbol.t) =
  if s.Symbol.module_path = [] then
    match s.Symbol.orig_name with
    | "Type" -> Some (SType (LConst 0))
    | "Trait" -> Some (STrait (LConst 0))
    | "Effect" -> Some SEffect
    | "Effects" -> Some SEffects
    | "Level" -> Some SLevel
    | _ -> None
  else None

let rec level_of_expr ctx (e : r_expr) =
  match e.desc with
  | RLit (Literal.LNat n) -> (
      try LConst (Z.to_int n) with _ -> fail ctx e.span "universe level is too large"
    )
  | RVar v -> (
      match E.local ctx v with
      | Some b when match whnf ctx b.ty with CSort SLevel -> true | _ -> false -> LVar v
      | _ -> fail ctx e.span "expected a universe level expression"
    )
  | RAscribe (inner, _) -> level_of_expr ctx inner
  | _ -> fail ctx e.span "expected a universe level expression"

(* ------------------------------------------------------------------ *)
(* Nominal / constructor telescopes                                   *)
(* ------------------------------------------------------------------ *)

let split_levels ctx (params : binder list) =
  Core_lint.split_level_params (E.env ctx) params

let nominal_levels ctx span (n : nominal) =
  let lparams, tparams = split_levels ctx n.nominal_params in
  let lvls = List.map (fun _ -> fresh_level ctx span) lparams in
  (lparams, lvls, tparams)

let nominal_sort _ctx n lparams lvls =
  let s =
    List.fold_left2
      (fun s b l -> Core_lint.sort_map_levels (Core_term.level_subst b.var l) s)
      n.nominal_sort lparams lvls
  in
  s

(* [eta_nominal] builds the first-class value of a type constructor: a
   telescope of lambdas producing the fully applied [CTyCon]. *)
let eta_nominal ctx span (n : nominal) =
  let lparams, lvls, tparams = nominal_levels ctx span n in
  let tparams =
    List.map (fun b -> { b with ty = level_subst_all lparams lvls b.ty }) tparams
  in
  let sort = CSort (nominal_sort ctx n lparams lvls) in
  let rec build params subst binders vars =
    match params with
    | [] ->
        let body = CTyCon (n.nominal_sym, lvls, List.rev vars) in
        let term = List.fold_right (fun b acc -> CLam (b, acc)) (List.rev binders) body in
        let ty =
          List.fold_right (fun b acc -> CPi (b, empty_row, acc)) (List.rev binders) sort
        in
        (term, ty)
    | b :: rest ->
        let ty = apply_subst subst b.ty in
        let b' =
          {
            b with
            var =
              Symbol.fresh
                ~module_path:(Core_env.path (E.env ctx))
                ~ns:Symbol.Ns_local b.var.Symbol.orig_name;
            ty;
          }
        in
        build rest ((b.var, CVar b'.var) :: subst) (b' :: binders) (CVar b'.var :: vars)
  in
  build tparams [] [] []

type ctor_view = {
  cv_nom : nominal;
  cv_ctor : constructor;
  cv_lvls : level list;
  cv_impl : binder list;
  cv_args : binder list;
  cv_ret : tm;
}

let ctor_view ctx span (n : nominal) (c : constructor) =
  let lparams, lvls, _ = nominal_levels ctx span n in
  let sub tm = level_subst_all lparams lvls tm in
  {
    cv_nom = n;
    cv_ctor = c;
    cv_lvls = lvls;
    cv_impl = List.map (fun b -> { b with ty = sub b.ty }) c.ctor_implicits;
    cv_args = List.map (fun b -> { b with ty = sub b.ty }) c.ctor_args;
    cv_ret = sub c.ctor_ret;
  }

(* ------------------------------------------------------------------ *)
(* Global instantiation                                               *)
(* ------------------------------------------------------------------ *)

let rec level_binder_count ctx ty =
  match whnf ctx ty with
  | CPi (b, _, ret) when match whnf ctx b.ty with CSort SLevel -> true | _ -> false ->
      1 + level_binder_count ctx ret
  | _ -> 0

let instantiate_global ctx span (d : definition) =
  let count = level_binder_count ctx d.def_ty in
  let lvls = List.init count (fun _ -> fresh_level ctx span) in
  let ty = Core_lint.instantiate_levels (E.env ctx) span d.def_ty lvls in
  (lvls, ty)

let def_intrinsic ctx sym =
  match Core_env.find_def (E.env ctx) sym with
  | Some d -> d.def_intrinsic
  | None -> None

let lang_symbol ctx key = ctx.E.meta.Renamer.lookup_lang key

let is_mask_symbol ctx sym =
  def_intrinsic ctx sym = Some Intrinsic_id.Eff_mask
  || (match lang_symbol ctx "eff.mask" with
     | Some s -> Symbol.equal s sym
     | None -> false)

let is_mask_behind_symbol ctx sym =
  def_intrinsic ctx sym = Some Intrinsic_id.Eff_mask_behind
  || (match lang_symbol ctx "eff.mask_behind" with
     | Some s -> Symbol.equal s sym
     | None -> false)

let is_decide_symbol ctx sym =
  def_intrinsic ctx sym = Some Intrinsic_id.Proof_decide

(* ------------------------------------------------------------------ *)
(* Trait methods and companion lookup                                 *)
(* ------------------------------------------------------------------ *)

let iter_nominals ctx f = Symbol.Map.iter (fun _ n -> f n) (E.env ctx).Core_env.nominals

let trait_field (n : nominal) name =
  match n.nominal_kind with
  | Trait fields ->
      let rec go i = function
        | [] -> None
        | (fld : field) :: rest ->
            if fld.field_name = name then Some (i, fld) else go (i + 1) rest
      in
      go 0 fields
  | _ -> None

let field_index (fields : field list) name =
  let rec go i = function
    | [] -> None
    | (fld : field) :: rest ->
        if fld.field_name = name then Some (i, fld) else go (i + 1) rest
  in
  go 0 fields

let find_field_symbol ctx sym =
  let found = ref None in
  iter_nominals ctx (fun n ->
      match n.nominal_kind with
      | Trait fields ->
          List.iteri
            (fun i (f : field) ->
              match f.field_sym with
              | Some s when Symbol.equal s sym && !found = None -> found := Some (n, i)
              | _ -> ()
            )
            fields
      | _ -> ()
  );
  !found

type method_view = {
  mv_ty : tm;
  mv_goal : tm option;
  mv_params : tm list;
  mv_trait : nominal option;
  mv_index : int option;
}

let trait_method_view ctx span (n : nominal) index =
  let lparams, lvls, tparams = nominal_levels ctx span n in
  let params =
    List.map
      (fun b ->
        let ty = level_subst_all lparams lvls b.ty in
        fresh_meta ctx span ty
      )
      tparams
  in
  let subst = List.map2 (fun b p -> (b.var, p)) tparams params in
  let fields = match n.nominal_kind with Trait fs -> fs | _ -> [] in
  let fld = List.nth fields index in
  let ty = apply_subst subst (level_subst_all lparams lvls fld.field_binder.ty) in
  let goal = CTyCon (n.nominal_sym, lvls, params) in
  {
    mv_ty = ty;
    mv_goal = Some goal;
    mv_params = params;
    mv_trait = Some n;
    mv_index = Some index;
  }

let companion_defs ctx nominal_sym name =
  let caller = Core_env.path (E.env ctx) in
  let cands = Renamer.companion_candidates ctx.E.meta ~caller nominal_sym in
  List.filter (fun (c : Renamer.companion) -> c.companion_name = name) cands

let unique_def ctx span name syms =
  let syms = List.sort_uniq Symbol.compare syms in
  let defs =
    List.filter_map
      (fun (sym : Symbol.t) ->
        match Core_env.find_def (E.env ctx) sym with
        | Some d -> Some (sym, d)
        | None -> None
      )
      syms
  in
  match defs with
  | [ x ] -> x
  | [] -> (
      let ctors =
        List.filter_map
          (fun (sym : Symbol.t) ->
            match Core_env.find_ctor (E.env ctx) sym with
            | Some (n, c) -> Some (n, c)
            | None -> None
          )
          syms
      in
      match ctors with
      | [ (_, c) ] ->
          fail ctx span
            ("constructor " ^ Symbol.qualified c.ctor_sym ^ " cannot be used as " ^ name)
      | _ -> fail ctx span ("unknown member '" ^ name ^ "'")
    )
  | _ -> fail ctx span ("ambiguous member '" ^ name ^ "'")

(* ------------------------------------------------------------------ *)
(* Terms helpers                                                      *)
(* ------------------------------------------------------------------ *)

let is_atomic = function CVar _ | CLit _ | CGlobal _ | CSort _ -> true | _ -> false

let named_remove name fs =
  let rec go acc = function
    | [] -> None
    | ((n, _) as x) :: rest ->
        if n = name then Some (x, List.rev_append acc rest) else go (x :: acc) rest
  in
  go [] fs

(* Solve deferred dictionary placeholders and replace them in the term/type. *)
let solve_pending ctx span pending term ty =
  List.fold_left
    (fun (term, ty) (goal, placeholder) ->
      let goal = zonk ctx goal in
      let dict = E.solve ctx span goal in
      (Core_term.subst placeholder dict term, Core_term.subst placeholder dict ty)
    )
    (term, ty) (List.rev !pending)

let meta_symbol = function
  | CVar v -> v
  | _ -> invalid_arg "elab_terms: dictionary placeholder is not a metavariable"

let make_dict_placeholder ctx span goal =
  let term = fresh_meta ctx span goal in
  (term, meta_symbol term)

(* ------------------------------------------------------------------ *)
(* Generic application with implicit/dictionary instantiation         *)
(* ------------------------------------------------------------------ *)

let pi_eval ctx b arg eff ret =
  let arg = match whnf ctx b.ty with
    | CSort SEffects -> whnf ctx arg
    | _ -> arg
  in
  E.pi_eval b arg eff ret

let auto_implicit ctx span pending term ty =
  match whnf ctx ty with
  | CPi (b, beff, ret) when b.info <> BExplicit ->
      let argt =
        match b.info with
        | BDict ->
            let m, sym = make_dict_placeholder ctx span b.ty in
            pending := (b.ty, sym) :: !pending;
            m
        | BImplicit | BExplicit -> fresh_meta ctx span b.ty
      in
      let row, ret = pi_eval ctx b argt beff ret in
      Some (CApp (term, b.qty, argt), ret, row)
  | _ -> None

(* [SendFn.mk] accepts an explicit closure or a top-level function only when
   every free variable it captures is sendable.  Checked from the elaborated
   closure term so type inference has already resolved the captured locals. *)
let check_send_fn_closure ctx span args =
  match List.rev args with
  | closure :: _ -> (
      (match closure with
       | CLam _ | CGlobal _ -> ()
       | _ ->
           fail ctx span
             "SendFn.mk requires an explicit closure or a top-level function");
      let env = E.env ctx in
      let free = Core_term.free_vars closure in
      Symbol.Set.iter
        (fun v ->
          match Symbol.Map.find_opt v ctx.E.locals with
          | Some b ->
              if not (Trait_db.send_ok env ctx.E.u b.ty) then
                fail ctx span
                  (Printf.sprintf
                     "SendFn.mk closure captures non-Sendable variable %s"
                     (Symbol.qualified v))
          | None -> ())
        free)
  | [] -> ()

let apply_core ?(pending = ref []) ops ctx span ~head ~head_ty ~head_eff ~insert
    ~args ~expected =
  let record parts r = if not (is_empty_row r) then parts := r :: !parts in
  let join_parts parts =
    List.fold_left
      (fun acc r ->
        if is_empty_row acc then r
        else if is_empty_row r then acc
        else E.join ctx span acc r)
      empty_row (List.rev !parts)
  in
  let rec go parts term ty idx args =
    match E.whnf ctx ty with
    | CPi (b, beff, ret) when b.info <> BExplicit -> (
        match args with
        | `TypeApp e :: rest when b.info = BImplicit || b.qty = QZero ->
            let a_term, a_eff = ops.E.check ctx e b.ty in
            if not (is_empty_row a_eff) then
              fail ctx span "an explicit type argument performs effects";
            let row, ret = pi_eval ctx b a_term beff ret in
            record parts row;
            record parts a_eff;
            go parts (CApp (term, b.qty, a_term)) ret idx rest
        | `Named fs :: rest -> (
            match named_remove b.var.Symbol.orig_name fs with
            | Some ((_, e), fs') ->
                let a_term, a_eff = ops.E.check ctx e b.ty in
                let row, ret = pi_eval ctx b a_term beff ret in
                record parts row;
                record parts a_eff;
                let args = if fs' = [] then rest else `Named fs' :: rest in
                go parts (CApp (term, b.qty, a_term)) ret idx args
            | None -> (
                match auto_implicit ctx span pending term ty with
                | Some (term', ret', row) ->
                    record parts row;
                    go parts term' ret' idx args
                | None -> fail ctx span "too many arguments"
              )
          )
        | _ -> (
            match auto_implicit ctx span pending term ty with
            | Some (term', ret', row) ->
                record parts row;
                go parts term' ret' idx args
            | None -> fail ctx span "too many arguments"
          )
      )
    | CPi (b, beff, ret) -> (
        match insert with
        | Some (pos, recv_term, recv_ty, recv_eff) when pos = idx ->
            if b.qty = QZero then
              fail ctx span "a runtime receiver cannot be placed in an erased position";
            E.sub_ty ctx span recv_ty b.ty;
            let row, ret = pi_eval ctx b recv_term beff ret in
            record parts row;
            record parts recv_eff;
            go parts (CApp (term, b.qty, recv_term)) ret (idx + 1) args
        | _ -> (
            match args with
            | `Positional e :: rest ->
                let a_term, a_eff = ops.E.check ctx e b.ty in
                let row, ret = pi_eval ctx b a_term beff ret in
                record parts row;
                record parts a_eff;
                go parts (CApp (term, b.qty, a_term)) ret (idx + 1) rest
            | (`TypeApp _ | `Named _) :: _ ->
                fail ctx span
                  "a type or named argument does not fit this runtime parameter"
            | [] -> (
                match insert with
                | Some (pos, _, _, _) when pos >= idx ->
                    let b' = clone_binder ctx b in
                    let ret = Core_term.subst b.var (CVar b'.var) ret in
                    let body_parts = ref [] in
                    let body, body_ty =
                      go body_parts (CVar b'.var) ret (idx + 1) []
                    in
                    let body_eff = join_parts body_parts in
                    (CLam (b', body), CPi (b', body_eff, body_ty))
                | _ -> (term, ty)
              )
          )
      )
    | _ -> (
        match args with
        | [] -> (term, ty)
        | _ -> fail ctx span "too many arguments for this function"
      )
  in
  let parts = ref [] in
  record parts head_eff;
  let term, ty = go parts head head_ty 0 args in
  let term, ty = solve_pending ctx span pending term ty in
  let eff = join_parts parts in
  let term =
    match head with
    | CGlobal (sym, lvls) -> (
        match Core_env.find_def (E.env ctx) sym with
        | Some d -> (
            match d.def_intrinsic with
            | Some id
              when id <> Intrinsic_id.Proof_decide
                   && id <> Intrinsic_id.Eff_mask
                   && id <> Intrinsic_id.Eff_mask_behind
                   && id <> Intrinsic_id.Imm_array_lit ->
                let rec arity ty =
                  match whnf ctx ty with
                  | CPi (_, _, ret) -> 1 + arity ret
                  | _ -> 0
                in
                let n = arity head_ty in
                let h, sp = Core_term.spine term in
                (match h with
                | CGlobal (s, _)
                  when Symbol.equal s sym && List.length sp = n ->
                    CIntrinsic (id, lvls, List.map snd sp)
                | _ -> term)
            | _ -> term)
        | None -> term)
    | _ -> term
  in
  ( match term with
  | CIntrinsic (Intrinsic_id.Send_fn_mk, _, targs) ->
      check_send_fn_closure ctx span targs
  | _ -> () );
  ( match expected with
  | Some expected -> E.sub_ty ctx span ty expected
  | None -> ()
  );
  (term, ty, eff)

(* Probe the result type of an application before elaborating its arguments,
   so that an expected type can drive literal and index inference. *)
let probe_application ops ctx span fty args =
  let rec go ty args =
    match (E.whnf ctx ty, args) with
    | CPi (b, _, ret), _ when b.info <> BExplicit -> (
        match args with
        | `TypeApp e :: rest ->
            let a = ops.E.typ ctx e in
            go (Core_term.subst b.var a ret) rest
        | `Named fs :: rest -> (
            match named_remove b.var.Symbol.orig_name fs with
            | Some ((_, e), fs') ->
                let a = ops.E.typ ctx e in
                let rest = if fs' = [] then rest else `Named fs' :: rest in
                go (Core_term.subst b.var a ret) rest
            | None ->
                let m = fresh_meta ctx span b.ty in
                go (Core_term.subst b.var m ret) args
          )
        | _ ->
            let m = fresh_meta ctx span b.ty in
            go (Core_term.subst b.var m ret) args
      )
    | CPi (b, _, ret), `Positional _ :: rest ->
        let m = fresh_meta ctx span b.ty in
        go (Core_term.subst b.var m ret) rest
    | CPi (b, _, _), [] when b.info = BExplicit -> ty
    | CPi (b, _, ret), [] ->
        let m = fresh_meta ctx span b.ty in
        go (Core_term.subst b.var m ret) []
    | _, [] -> ty
    | _, _ -> ty
  in
  go fty args

let probe_expected ops ctx span fty args expected =
  let snap = Unify.snapshot ctx.E.u in
  try
    let result = probe_application ops ctx span fty args in
    E.sub_ty ctx span result expected
  with Diagnostic.Error _ -> Unify.restore ctx.E.u snap

(* ------------------------------------------------------------------ *)
(* Constructor and type-constructor application                       *)
(* ------------------------------------------------------------------ *)

let elab_ctor ops ctx span view args ~expected =
  let impl = Array.of_list view.cv_impl in
  let payload = Array.of_list view.cv_args in
  let n_impl = Array.length impl in
  let n_payload = Array.length payload in
  let indices : tm option array = Array.make n_impl None in
  let payloads : tm option array = Array.make n_payload None in
  let subst = ref [] in
  let eff = ref empty_row in
  let field_lets = ref [] in
  let ensure_index k =
    for i = 0 to k do
      if indices.(i) = None then begin
        let ty = apply_subst !subst impl.(i).ty in
        let m = fresh_meta ctx span ty in
        indices.(i) <- Some m;
        subst := (impl.(i).var, m) :: !subst
      end
    done
  in
  let set_index i term =
    if i >= n_impl then fail ctx span "too many index arguments for this constructor";
    ensure_index (i - 1);
    match indices.(i) with
    | Some old -> Unify.unify ctx.E.u span old term
    | None ->
        indices.(i) <- Some term;
        subst := (impl.(i).var, term) :: !subst
  in
  let set_payload j e =
    if j >= n_payload then fail ctx span "too many arguments for this constructor";
    if j > 0 && payloads.(j - 1) = None then
      fail ctx span "constructor arguments must be supplied from left to right";
    ensure_index (n_impl - 1);
    let ty = apply_subst !subst payload.(j).ty in
    let term, e_eff = ops.E.check ctx e ty in
    payloads.(j) <- Some term;
    subst := (payload.(j).var, term) :: !subst;
    eff := E.join ctx span !eff e_eff
  in
  let set_record fields written =
    let names = List.map (fun (f : field) -> f.field_name) fields in
    let seen = Hashtbl.create (List.length written) in
    List.iter (fun (name, (expr : r_expr)) ->
      if not (List.mem name names) then fail ctx expr.span ("unknown constructor field '" ^ name ^ "'");
      if Hashtbl.mem seen name then fail ctx expr.span ("duplicate constructor field '" ^ name ^ "'");
      Hashtbl.add seen name expr) written;
    ensure_index (n_impl - 1);
    let lparams, _ = split_levels ctx view.cv_nom.nominal_params in
    let supplied = Hashtbl.create (List.length written) in
    let defaults = ref [] in
    List.iteri (fun i (field : field) ->
      let ty = apply_subst !subst payload.(i).ty in
      let explicit = Hashtbl.find_opt seen field.field_name in
      let term, row = match explicit, field.field_default with
        | Some expr, _ -> ops.E.check ctx expr ty
        | None, Some term ->
            let term = level_subst_all lparams view.cv_lvls term in
            apply_subst !subst term, empty_row
        | None, None -> fail ctx span ("missing constructor field '" ^ field.field_name ^ "'")
      in
      let b = E.fresh ctx field.field_name ty in
      let binding = b, term, row in
      (match explicit with
      | Some _ -> Hashtbl.add supplied field.field_name binding
      | None -> defaults := binding :: !defaults);
      let var = CVar b.var in
      payloads.(i) <- Some var;
      subst := (payload.(i).var, var) :: !subst) fields;
    let lets = List.map (fun (name, _) -> Hashtbl.find supplied name) written @ List.rev !defaults in
    let earlier = ref Symbol.Set.empty in
    let temporaries = List.fold_left (fun set (b, _, _) -> Symbol.Set.add b.var set) Symbol.Set.empty lets in
    List.iter (fun (b, _, e) ->
      let deps = Symbol.Set.inter temporaries (Core_term.free_vars b.ty) in
      if not (Symbol.Set.subset deps !earlier) then
        fail ctx span "a constructor field type refers to a later evaluation";
      earlier := Symbol.Set.add b.var !earlier;
      eff := E.join ctx span !eff e) lets;
    field_lets := lets
  in
  let rec process i j = function
    | [] -> (i, j)
    | `TypeApp e :: rest ->
        if i >= n_impl then fail ctx span "too many index arguments for this constructor";
        let ty = apply_subst !subst impl.(i).ty in
        let term, e_eff = ops.E.check ctx e ty in
        if not (is_empty_row e_eff) then
          fail ctx span "a constructor index performs effects";
        set_index i term;
        process (i + 1) j rest
    | `Positional { desc = RBrace brace; _ } :: rest
      when j = 0 && Option.is_some view.cv_ctor.ctor_record ->
        let fields = Option.get view.cv_ctor.ctor_record in
        let written = match brace with
          | RBrace_empty -> []
          | RBrace_record_lit { spreads = []; fields } -> fields
          | _ -> fail ctx span "an inline-record constructor requires an explicit record literal"
        in
        set_record fields written;
        process i n_payload rest
    | `Positional e :: rest ->
        if j >= n_payload then fail ctx span "too many arguments for this constructor";
        ensure_index (n_impl - 1);
        set_payload j e;
        process i (j + 1) rest
    | `Named _ :: _ -> fail ctx span "constructors do not take named arguments"
  in
  ignore (process 0 0 args);
  ensure_index (n_impl - 1);
  let index_terms = Array.to_list (Array.map Option.get indices) in
  (* Eta-expand over any remaining runtime arguments. *)
  let rec fill j subst binders terms =
    if j >= n_payload then (List.rev binders, List.rev terms, subst)
    else
      match payloads.(j) with
      | Some t -> fill (j + 1) subst binders (t :: terms)
      | None ->
          let ty = apply_subst subst payload.(j).ty in
          let b' = clone_binder ctx { payload.(j) with ty } in
          fill (j + 1)
            ((payload.(j).var, CVar b'.var) :: subst)
            (b' :: binders) (CVar b'.var :: terms)
  in
  let binders, payload_terms, _subst = fill 0 !subst [] [] in
  let body = CDataCon (view.cv_ctor.ctor_sym, index_terms, payload_terms) in
  let term = List.fold_right (fun ((b : binder), rhs, _) body ->
    CLet { var = b.var; qty = b.qty; ty = b.ty; rhs; body }) !field_lets body in
  let term = List.fold_right (fun b acc -> CLam (b, acc)) binders term in
  let result_ty = List.fold_right (fun (b, rhs, row) ty ->
    if Symbol.Set.mem b.var (Core_term.free_vars (Unify.zonk ctx.E.u ty)) then (
      if not (is_empty_row row) then
        fail ctx span "the type of a constructor escapes an effectful field evaluation";
      Core_term.subst b.var rhs ty)
    else ty) !field_lets (apply_subst _subst view.cv_ret) in
  let ty = List.fold_right (fun b acc -> CPi (b, empty_row, acc)) binders result_ty in
  ( match expected with
  | Some expected -> E.sub_ty ctx span ty expected
  | None -> ()
  );
  (term, ty, !eff)

let elab_nominal ops ctx span (n : nominal) args ~expected =
  let head, head_ty = eta_nominal ctx span n in
  let tm, ty, eff = apply_core ops ctx span ~head ~head_ty ~head_eff:empty_row
    ~insert:None ~args ~expected in
  if not (is_empty_row eff) then fail ctx span "a type argument performs effects";
  whnf ctx tm, ty, eff

(* ------------------------------------------------------------------ *)
(* Sorts, literals and decisions                                      *)
(* ------------------------------------------------------------------ *)

let check_literal ops ctx (e : r_expr) (lit : Literal.t) expected =
  let span = e.span in
  let natural = Core_lint.literal_ty (E.env ctx) lit in
  let unify_natural () =
    Unify.unify ctx.E.u span natural expected;
    (CLit lit, empty_row)
  in
  match (lit, whnf ctx expected) with
  | _, CVar v when Unify.is_meta ctx.E.u v -> Some (unify_natural ())
  | Literal.LNat _, t when Nbe.conv (E.env ctx) t natural ->
      ignore t;
      Some ((CLit lit : tm), empty_row)
  | Literal.LNat n, t -> (
      let int_ty = Core_lint.literal_ty (E.env ctx) (Literal.LInt 0L) in
      match int_ty with
      | _ when Nbe.conv (E.env ctx) t int_ty ->
          let value =
            try Z.to_int64 n
            with _ -> fail ctx span "integer literal is outside the Int range"
          in
          if not (Z.fits_int64 n) then
            fail ctx span "integer literal is outside the Int range";
          let term = CLit (Literal.LInt value) in
          E.sub_ty ctx span int_ty expected;
          Some (term, empty_row)
      | _ -> (
          match Core_env.lang (E.env ctx) Lang_item.From_nat with
          | None ->
              fail ctx span
                "this numeric literal has no FromNat instance for its expected type"
          | Some field_sym -> (
              match find_field_symbol ctx field_sym with
              | None -> fail ctx span "the from_nat Lang_item is not a trait field"
              | Some (trait, idx) ->
                  let view = trait_method_view ctx span trait idx in
                  ( match view.mv_params with
                  | [ p ] -> Unify.unify ctx.E.u span p expected
                  | _ -> fail ctx span "FromNat must have exactly one parameter"
                  );
                  let goal = Option.get view.mv_goal in
                  let dict = E.solve ctx span (zonk ctx goal) in
                  let method_term =
                    CProj
                      { target = dict; struct_sym = trait.nominal_sym; field_idx = idx }
                  in
                  let lit_expr = { e with desc = RLit (Literal.LNat n) } in
                  let term, _, eff =
                    apply_core ops ctx span ~head:method_term ~head_ty:view.mv_ty
                      ~head_eff:empty_row ~insert:None
                      ~args:[ `Positional lit_expr ]
                      ~expected:(Some expected)
                  in
                  Some (term, eff)
            )
        )
    )
  | _ ->
      E.sub_ty ctx span natural expected;
      Some (CLit lit, empty_row)

let decide_witness ctx span goal =
  let locals, assumptions = E.decide_context ctx in
  match Decide.prove (E.env ctx) ~locals ~assumptions ~goal:(E.resolve ctx goal) with
  | Some witness -> witness
  | None ->
      Diagnostic.raise_error Diagnostic.Decide span
        "the goal is not provable by the decide procedure"

(* ------------------------------------------------------------------ *)
(* Effects rows / dependent function types                            *)
(* ------------------------------------------------------------------ *)

let row_var ctx span v =
  match E.local ctx v with
  | Some b -> (
      match whnf ctx b.ty with
      | CSort SEffects -> v
      | CVar m when Unify.is_meta ctx.E.u m ->
          Unify.unify ctx.E.u span b.ty (CSort SEffects);
          v
      | _ -> fail ctx span "an open effect row tail must be a variable of sort Effects")
  | None -> fail ctx span "an open effect row tail is not bound in scope"

let elab_row ops ctx row_opt span =
  match row_opt with
  | None -> empty_row
  | Some (r : r_eff_row) ->
      let items = ref [] in
      let tail = ref None in
      let set_tail v =
        match !tail with
        | Some w when not (Symbol.equal v w) ->
            fail ctx span "an effect row has more than one open tail"
        | _ -> tail := Some v
      in
      let add_items xs =
        if xs <> [] && !tail <> None then
          fail ctx span "an open effect row tail must be the last item";
        items := List.rev_append xs !items
      in
      let add_row rr =
        let rr = Unify.zonk_row ctx.E.u rr in
        add_items rr.eff_items;
        Option.iter (fun v -> set_tail (row_var ctx span v)) rr.eff_tail
      in
      let single_tail_item =
        match r with
        | [ REff_single { desc = RVar _; _ } ] -> true
        | _ -> false
      in
      List.iter
        (function
          | REff_spread item ->
              let term, ty, eff = ops.E.infer ctx item in
              if not (is_empty_row eff) then
                fail ctx span "an effect row item performs effects";
              (match (whnf ctx ty, whnf ctx term) with
              | CSort SEffects, (CVar _ as t) -> (
                  match t with
                  | CVar v ->
                      (* ensure the binder's kind is Effects *)
                      row_var ctx span v |> fun v -> set_tail v
                  | _ -> ())
              | CSort SEffects, CEffRow rr -> add_row rr
              | CSort SEffects, _ ->
                  fail ctx span "an effect-row spread is not a row value"
              | CVar m, CVar v when Unify.is_meta ctx.E.u m ->
                  Unify.unify ctx.E.u span ty (CSort SEffects);
                  set_tail (row_var ctx span v)
              | _ ->
                  fail ctx span
                    "an effect-row spread is not an effect row or row variable")
          | REff_single item ->
              let term, ty, eff = ops.E.infer ctx item in
              if not (is_empty_row eff) then
                fail ctx span "an effect row item performs effects";
              (match whnf ctx ty with
              | CSort SEffect -> add_items [ term ]
              | CSort SEffects -> (
                  match whnf ctx term with
                  | CVar v -> set_tail (row_var ctx span v)
                  | CEffRow rr -> add_row rr
                  | _ -> fail ctx span "an effect-row item is not a row value")
              | CVar m when Unify.is_meta ctx.E.u m -> (
                  match item.desc with
                  | RVar v when single_tail_item ->
                      Unify.unify ctx.E.u span ty (CSort SEffects);
                      set_tail (row_var ctx span v)
                  | _ ->
                      Unify.unify ctx.E.u span ty (CSort SEffect);
                      add_items [ term ])
              | _ ->
                  fail ctx span
                    "an effect row item is not an effect or effect-row variable"))
        r;
      { eff_items = List.rev !items; eff_tail = !tail }

let inferred_sort ctx span ty =
  match whnf ctx ty with
  | CSort s -> s
  | CVar v when Unify.is_meta ctx.E.u v ->
      let level = fresh_level ctx span in
      Unify.unify ctx.E.u span (CVar v) (CSort (SType level));
      SType level
  | _ -> fail ctx span "expected a type or kind"

let elab_pi ops ctx (_e : r_expr) (b : r_binder) row_opt body =
  let qty = match b.qty with `Zero -> QZero | `Omega -> QOmega in
  let info =
    match b.licit with
    | Licit_explicit -> BExplicit
    | Licit_implicit_zero -> BImplicit
    | Licit_dict -> BDict
  in
  let binder_ty, binder_sort =
    match b.ty_opt with
    | None ->
        let level = fresh_level ctx b.span in
        (fresh_meta ctx b.span (CSort (SType level)), SType level)
    | Some ty_expr ->
        let is_level =
          match ty_expr.desc with RVar s -> builtin_sort s = Some SLevel | _ -> false
        in
        if is_level then (CSort SLevel, SLevel)
        else
          let term, ty, eff = ops.E.infer ctx ty_expr in
          if not (is_empty_row eff) then
            fail ctx ty_expr.span "a binder type performs effects";
          let sort = inferred_sort ctx ty_expr.span ty in
          (term, sort)
  in
  let binder = { var = b.sym; qty; info; ty = binder_ty } in
  let ctx' = E.bind ctx binder in
  let row = elab_row ops ctx' row_opt b.span in
  let body_term, body_ty, body_eff = ops.E.infer ctx' body in
  if not (is_empty_row body_eff) then
    fail ctx body.span "a function result type performs effects";
  let result_sort = inferred_sort ctx' body.span body_ty in
  let level = level_max (sort_of_sort binder_sort) (sort_of_sort result_sort) in
  (CPi (binder, row, body_term), SType level)

(* ------------------------------------------------------------------ *)
(* Members: field projection, companion and trait fallback            *)
(* ------------------------------------------------------------------ *)

let field_type ctx ~target ~target_ty ~nominal_sym ~index =
  match whnf ctx target_ty with
  | CTyCon (s, lvls, args) when Symbol.equal s nominal_sym -> (
      match Core_env.find_nominal (E.env ctx) s with
      | None -> fail ctx Span.dummy "unknown nominal in projection"
      | Some n ->
          let lparams, tparams = split_levels ctx n.nominal_params in
          if
            List.length lparams <> List.length lvls
            || List.length tparams <> List.length args
          then fail ctx Span.dummy "projection lost nominal parameters";
          let fields =
            match n.nominal_kind with
            | Struct fs | Trait fs -> fs
            | _ -> fail ctx Span.dummy "projection from a non-structural nominal"
          in
          let fld = List.nth fields index in
          let prior =
            List.mapi
              (fun i (f : field) ->
                (f.field_binder.var, CProj { target; struct_sym = s; field_idx = i })
              )
              (List.filteri (fun i _ -> i < index) fields)
          in
          let param_subst = List.map2 (fun b a -> (b.var, a)) tparams args in
          let ty = apply_subst (prior @ param_subst) fld.field_binder.ty in
          level_subst_all lparams lvls ty
    )
  | _ -> fail ctx Span.dummy "projection expects a value of the named struct type"

let find_receiver_pos ctx span view_ty recv_ty =
  let rec go ty pos =
    match whnf ctx ty with
    | CPi (b, beff, ret) when b.info <> BExplicit ->
        let m = fresh_meta ctx span b.ty in
        let _, ret = pi_eval ctx b m beff ret in
        go ret pos
    | CPi (b, beff, ret) ->
        let snap = Unify.snapshot ctx.E.u in
        let ok =
          try
            Unify.unify ctx.E.u span b.ty recv_ty;
            true
          with Diagnostic.Error _ -> false
        in
        if ok then Some pos
        else begin
          Unify.restore ctx.E.u snap;
          let m = fresh_meta ctx span b.ty in
          let _, ret = pi_eval ctx b m beff ret in
          go ret (pos + 1)
        end
    | _ -> None
  in
  go view_ty 0

let make_method_head ctx span n index goal =
  let placeholder, sym = make_dict_placeholder ctx span goal in
  ( CProj { target = placeholder; struct_sym = n.nominal_sym; field_idx = index },
    [ (goal, sym) ]
  )

(* Step 2 companion and step 3 trait method with a runtime receiver. *)
let elab_receiver_method ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args ~expected
    (kind : [ `Companion of tm * tm | `Trait of nominal * int ]) =
  let view_ty, head, pending, goal =
    match kind with
    | `Companion (head, ty) -> (ty, head, ref [], None)
    | `Trait (n, index) ->
        let view = trait_method_view ctx span n index in
        let goal = Option.get view.mv_goal in
        let head, pending = make_method_head ctx span n index goal in
        (view.mv_ty, head, ref pending, Some goal)
  in
  let pos =
    match find_receiver_pos ctx span view_ty recv_ty with
    | Some p -> p
    | None -> fail ctx span ("the receiver type does not occur in method '" ^ name ^ "'")
  in
  let atomic = is_atomic recv in
  let tmp, rt, reff, _wrap =
    if atomic then (None, recv, recv_eff, false)
    else
      let b = E.fresh ctx "recv" recv_ty in
      (Some b, CVar b.var, empty_row, true)
  in
  let term, ty, eff =
    apply_core ~pending ops ctx span ~head ~head_ty:view_ty ~head_eff:empty_row
      ~insert:(Some (pos, rt, recv_ty, reff))
      ~args ~expected:None
  in
  ignore goal;
  (match expected with Some e -> E.sub_ty ctx span ty e | None -> ());
  let term, eff =
    match tmp with
    | None -> (term, eff)
    | Some b ->
        if Symbol.Set.mem b.var (Core_term.free_vars ty) then
          fail ctx span "a dependent result type would escape the receiver temporary";
        ( CLet { var = b.var; qty = QOmega; ty = recv_ty; rhs = recv; body = term },
          E.join ctx span recv_eff eff
        )
  in
  (term, ty, eff)

let elab_lang_method ops ctx span item ~recv_expr ~args ~expected =
  let field_sym = E.lang ctx span item in
  match find_field_symbol ctx field_sym with
  | Some (trait, idx) ->
      let name = Lang_item.to_string item in
      (match recv_expr with
      | Some recv ->
          let recv, recv_ty, recv_eff = ops.E.infer ctx recv in
          elab_receiver_method ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args
            ~expected (`Trait (trait, idx))
      | None -> fail ctx span ("the Lang_item " ^ name ^ " is not a trait method"))
  | None ->
      fail ctx span
        ("the Lang_item " ^ Lang_item.to_string item ^ " is not a trait method field")

let elab_unknown_member ctx span name =
  fail ctx span ("no visible field, companion or trait method named '" ^ name ^ "'")

let rec elab_member ops ctx span recv name args expected =
  match recv.desc with
  | RVar sym when E.local ctx sym = None -> (
      match Core_env.find_nominal (E.env ctx) sym with
      | Some n -> (
          match n.nominal_kind with
          | Trait _ -> (
              match trait_field n name with
              | Some (idx, _) ->
                  let view = trait_method_view ctx span n idx in
                  let goal = Option.get view.mv_goal in
                  let head, pending_list = make_method_head ctx span n idx goal in
                  let pending = ref pending_list in
                  ( match expected with
                  | Some ex -> probe_expected ops ctx span view.mv_ty args ex
                  | None -> ()
                  );
                  let term, ty, eff =
                    apply_core ~pending ops ctx span ~head ~head_ty:view.mv_ty
                      ~head_eff:empty_row ~insert:None ~args ~expected:None
                  in
                  ( match expected with
                  | Some e -> E.sub_ty ctx span ty e
                  | None -> ()
                  );
                  (term, ty, eff)
              | None -> elab_unknown_member ctx span name
            )
          | _ ->
              let cands = companion_defs ctx sym name in
              let syms =
                List.map (fun (c : Renamer.companion) -> c.companion_sym) cands
              in
              let def_sym, def = unique_def ctx span name syms in
              let lvls, ty = instantiate_global ctx span def in
              let head = CGlobal (def_sym, lvls) in
              ( match expected with
              | Some ex -> probe_expected ops ctx span ty args ex
              | None -> ()
              );
              let term, ty, eff =
                apply_core ops ctx span ~head ~head_ty:ty ~head_eff:empty_row ~insert:None
                  ~args ~expected:None
              in
              ( match expected with
              | Some e -> E.sub_ty ctx span ty e
              | None -> ()
              );
              (term, ty, eff)
        )
      | _ ->
          let term, recv_ty, recv_eff = ops.E.infer ctx recv in
          elab_value_member ops ctx span ~recv:term ~recv_ty ~recv_eff ~name ~args
            ~expected
    )
  | _ ->
      let term, recv_ty, recv_eff = ops.E.infer ctx recv in
      elab_value_member ops ctx span ~recv:term ~recv_ty ~recv_eff ~name ~args ~expected

and elab_value_member ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args ~expected =
  match whnf ctx recv_ty with
  | CTyCon (s, _, _) -> (
      match Core_env.find_nominal (E.env ctx) s with
      | Some n -> (
          match n.nominal_kind with
          | Struct fields | Trait fields -> (
              match field_index fields name with
              | Some (idx, _) ->
                  let ty =
                    field_type ctx ~target:recv ~target_ty:recv_ty ~nominal_sym:s
                      ~index:idx
                  in
                  let head = CProj { target = recv; struct_sym = s; field_idx = idx } in
                  ( match expected with
                  | Some ex when args <> [] -> probe_expected ops ctx span ty args ex
                  | _ -> ()
                  );
                  let term, ty, eff =
                    apply_core ops ctx span ~head ~head_ty:ty ~head_eff:recv_eff
                      ~insert:None ~args ~expected:None
                  in
                  ( match expected with
                  | Some e -> E.sub_ty ctx span ty e
                  | None -> ()
                  );
                  (term, ty, eff)
              | None ->
                  elab_companion_or_trait ops ctx span ~recv ~recv_ty ~recv_eff ~name
                    ~args ~expected n
            )
          | _ ->
              elab_companion_or_trait ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args
                ~expected n
        )
      | None -> elab_unknown_member ctx span name
    )
  | _ -> elab_unknown_member ctx span name

and elab_companion_or_trait ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args ~expected n
    =
  let cands = companion_defs ctx n.nominal_sym name in
  let defs =
    List.filter_map
      (fun (c : Renamer.companion) ->
        match Core_env.find_def (E.env ctx) c.companion_sym with
        | Some d -> Some (c.companion_sym, d)
        | None -> None
      )
      cands
    |> List.sort_uniq (fun (a, _) (b, _) -> Symbol.compare a b)
  in
  match defs with
  | [ (sym, def) ] ->
      let lvls, ty = instantiate_global ctx span def in
      elab_receiver_method ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args ~expected
        (`Companion (CGlobal (sym, lvls), ty))
  | _ :: _ :: _ -> fail ctx span ("ambiguous companion member '" ^ name ^ "'")
  | [] -> (
      (* Step 3: exactly one visible trait whose dictionary resolves. *)
      let candidates = ref [] in
      iter_nominals ctx (fun t ->
          match t.nominal_kind with
          | Trait _ -> (
              match trait_field t name with
              | None -> ()
              | Some (idx, _) -> (
                  let snap = Unify.snapshot ctx.E.u in
                  let view = trait_method_view ctx span t idx in
                  match find_receiver_pos ctx span view.mv_ty recv_ty with
                  | None -> Unify.restore ctx.E.u snap
                  | Some _ -> (
                      match view.mv_goal with
                      | None -> Unify.restore ctx.E.u snap
                      | Some goal -> (
                          try
                            ignore (E.solve ctx span (zonk ctx goal));
                            candidates := (t, idx) :: !candidates;
                            Unify.restore ctx.E.u snap
                          with Diagnostic.Error _ -> Unify.restore ctx.E.u snap
                        )
                    )
                )
            )
          | _ -> ()
      );
      match !candidates with
      | [] -> elab_unknown_member ctx span name
      | [ (t, idx) ] ->
          elab_receiver_method ops ctx span ~recv ~recv_ty ~recv_eff ~name ~args ~expected
            (`Trait (t, idx))
      | _ -> fail ctx span ("ambiguous trait method '" ^ name ^ "'")
    )

(* ------------------------------------------------------------------ *)
(* maskEff                                                            *)
(* ------------------------------------------------------------------ *)

let elab_mask ops ctx span (sym : Symbol.t) args ~expected =
  let d =
    match Core_env.find_def (E.env ctx) sym with
    | Some d -> d
    | None -> fail ctx span "maskEff is not a definition"
  in
  let skip =
    match d.def_intrinsic with
    | Some Intrinsic_id.Eff_mask -> 0
    | Some Intrinsic_id.Eff_mask_behind -> 1
    | _ -> (
        match (lang_symbol ctx "eff.mask", lang_symbol ctx "eff.mask_behind") with
        | Some s, _ when Symbol.equal s sym -> 0
        | _, Some s when Symbol.equal s sym -> 1
        | _ -> fail ctx span "maskEff is not an effect mask primitive")
  in
  let _lvls, ty = instantiate_global ctx span d in
  let effect_expr, body_expr =
    match args with
    | [ `TypeApp e; `Positional body ] -> (e, body)
    | [ `Positional e; `Positional body ] -> (e, body)
    | _ ->
        fail ctx span
          "maskEff expects an explicit effect argument and a body thunk"
  in
  let eff_term, ty =
    match whnf ctx ty with
    | CPi (b_e, beff, ret) ->
        let e_term, e_eff = ops.E.check ctx effect_expr b_e.ty in
        if not (is_empty_row e_eff) then
          fail ctx span "the masked effect expression performs effects";
        let _row, ret = pi_eval ctx b_e e_term beff ret in
        (e_term, ret)
    | _ -> fail ctx span "maskEff has an unexpected signature"
  in
  let rec peel_implicit ty =
    match whnf ctx ty with
    | CPi (b, beff, ret) when b.info <> BExplicit ->
        let m = fresh_meta ctx span b.ty in
        let row, ret = pi_eval ctx b m beff ret in
        if not (is_empty_row row) then
          fail ctx span "an implicit mask parameter may not carry effects";
        peel_implicit ret
    | t -> t
  in
  let ty = peel_implicit ty in
  let tb, arrow_eff, result_ty =
    match whnf ctx ty with
    | CPi (tb, arrow_eff, result_ty) when tb.info = BExplicit ->
        (tb, arrow_eff, result_ty)
    | _ -> fail ctx span "maskEff does not expect a body thunk"
  in
  let body_term, body_eval_eff = ops.E.check ctx body_expr tb.ty in
  let eff_sym, eff_args =
    match whnf ctx eff_term with
    | CTyCon (s, _, a) -> (s, a)
    | _ ->
        fail ctx span
          "maskEff must be instantiated with a concrete, non-variable effect constructor"
  in
  if Core_lint.is_marker (E.env ctx) eff_sym then
    fail ctx span "maskEff may not mask a marker effect";
  let arrow_eff = Unify.zonk_row ctx.E.u arrow_eff in
  let eff = E.join ctx span arrow_eff body_eval_eff in
  (match expected with
  | Some e -> E.sub_ty ctx span result_ty e
  | None -> ());
  (CMask { skip; eff_sym; eff_args; body = body_term }, result_ty, eff)

(* ------------------------------------------------------------------ *)
(* Application dispatch                                               *)
(* ------------------------------------------------------------------ *)

let rec flatten_app (e : r_expr) =
  match e.desc with
  | RApp (f, a) ->
      let head, args = flatten_app f in
      (head, args @ [ a ])
  | _ -> (e, [])

let pick_ctor ctx span name (candidates : Symbol.t list) expected =
  let ctors =
    List.filter_map
      (fun (s : Symbol.t) ->
        match Core_env.find_ctor (E.env ctx) s with
        | Some (n, c) -> Some (n, c)
        | None -> None
      )
      candidates
  in
  match ctors with
  | [] -> fail ctx span ("unbound constructor '" ^ name ^ "'")
  | [ x ] -> x
  | _ -> (
      match expected with
      | Some expected -> (
          let rec result ty =
            match whnf ctx ty with CPi (_, _, ret) -> result ret | t -> t
          in
          match result expected with
          | CTyCon (s, _, _) -> (
              match List.find_opt (fun (n, _) -> Symbol.equal n.nominal_sym s) ctors with
              | Some x -> x
              | None ->
                  fail ctx span
                    ("constructor '" ^ name ^ "' does not match the expected type")
            )
          | _ -> fail ctx span ("ambiguous constructor '" ^ name ^ "'")
        )
      | None ->
          fail ctx span ("ambiguous constructor '" ^ name ^ "'; add a type ascription")
    )

let elab_apply ops ctx (e : r_expr) expected =
  let head, args = flatten_app e in
  let span = e.span in
  match head.desc with
  | RVar sym when is_mask_symbol ctx sym || is_mask_behind_symbol ctx sym ->
      elab_mask ops ctx head.span sym args ~expected
  | RVar sym when is_decide_symbol ctx sym ->
      let goal =
        match (args, expected) with
        | [ `TypeApp g ], _ -> ops.E.typ ctx g
        | [], Some expected -> expected
        | [], None ->
            Diagnostic.raise_error Diagnostic.Decide head.span
              "decide requires an expected goal type"
        | _ -> fail ctx head.span "decide takes only an explicit goal type argument"
      in
      ( match expected with
      | Some ex -> E.sub_ty ctx head.span goal ex
      | None -> ()
      );
      (decide_witness ctx head.span goal, goal, empty_row)
  | RVar sym when E.local ctx sym <> None ->
      let head_term, head_ty, head_eff = ops.E.infer ctx head in
      ( match expected with
      | Some ex -> probe_expected ops ctx e.span head_ty args ex
      | None -> ()
      );
      apply_core ops ctx e.span ~head:head_term ~head_ty ~head_eff ~insert:None ~args
        ~expected
  | RVar sym -> (
      match builtin_sort sym with
      | Some (SType _) | Some (STrait _) -> (
          match args with
          | [ (`Positional l | `TypeApp l) ] ->
              let level = level_of_expr ctx l in
              let sort =
                match builtin_sort sym with
                | Some (SType _) -> SType level
                | Some (STrait _) -> STrait level
                | _ -> assert false
              in
              ( match expected with
              | Some e -> E.sub_ty ctx span (CSort (sort_sort sort)) e
              | None -> ()
              );
              (CSort sort, CSort (sort_sort sort), empty_row)
          | _ -> fail ctx head.span "this sort takes exactly one universe level"
        )
      | Some (SEffect | SEffects | SLevel) ->
          fail ctx head.span "this sort is not parameterized"
      | None -> (
          match Core_env.find_nominal (E.env ctx) sym with
          | Some n ->
              elab_nominal ops ctx head.span n args ~expected
          | None -> (
              match Core_env.find_ctor (E.env ctx) sym with
              | Some (n, c) ->
                  let view = ctor_view ctx head.span n c in
                  elab_ctor ops ctx head.span view args ~expected
              | None -> (
                  match Core_env.find_def (E.env ctx) sym with
                  | Some d ->
                      if d.def_intrinsic = Some Intrinsic_id.Eff_mask
                         || d.def_intrinsic = Some Intrinsic_id.Eff_mask_behind
                      then
                        fail ctx head.span
                          "maskEff must be applied to an effect and a body"
                      else
                        let term, ty, eff =
                          let lvls, ty = instantiate_global ctx head.span d in
                          (CGlobal (sym, lvls), ty, empty_row)
                        in
                        ( match expected with
                        | Some ex -> probe_expected ops ctx span ty args ex
                        | None -> ()
                        );
                        apply_core ops ctx e.span ~head:term ~head_ty:ty ~head_eff:eff
                          ~insert:None ~args ~expected
                  | None -> (
                      match find_field_symbol ctx sym with
                      | Some (n, idx) ->
                          let view = trait_method_view ctx head.span n idx in
                          let goal = Option.get view.mv_goal in
                          let base, pending_list =
                            make_method_head ctx head.span n idx goal
                          in
                          let pending = ref pending_list in
                          ( match expected with
                          | Some ex -> probe_expected ops ctx span view.mv_ty args ex
                          | None -> ()
                          );
                          let term, ty, eff =
                            apply_core ~pending ops ctx e.span ~head:base
                              ~head_ty:view.mv_ty ~head_eff:empty_row
                              ~insert:None ~args ~expected:None
                          in
                          ( match expected with
                          | Some ex -> E.sub_ty ctx span ty ex
                          | None -> ()
                          );
                          (term, ty, eff)
                      | None -> fail ctx head.span "unknown global symbol"
                    )
                )
            )
        )
    )
  | RUnqualified_ctor (name, candidates) ->
      let n, c = pick_ctor ctx head.span name candidates expected in
      let view = ctor_view ctx head.span n c in
      elab_ctor ops ctx head.span view args ~expected
  | RDot (recv, `Field name) -> elab_member ops ctx head.span recv name args expected
  | _ ->
      let head_term, head_ty, head_eff = ops.E.infer ctx head in
      ( match expected with
      | Some ex -> probe_expected ops ctx e.span head_ty args ex
      | None -> ()
      );
      apply_core ops ctx e.span ~head:head_term ~head_ty ~head_eff ~insert:None ~args
        ~expected

(* ------------------------------------------------------------------ *)
(* Tuple patterns used by let                                        *)
(* ------------------------------------------------------------------ *)

let rec destructure ops ctx (pat : r_pat) ~term ~ty =
  match pat.pdesc with
  | RPat_var v ->
      let b = { var = v; qty = QOmega; info = BExplicit; ty } in
      (E.bind ctx b, fun body -> CLet { var = v; qty = QOmega; ty; rhs = term; body })
  | RPat_wild ->
      let b = E.fresh ctx "_" ty in
      (E.bind ctx b, fun body -> CLet { var = b.var; qty = QOmega; ty; rhs = term; body })
  | RPat_ascribe (p, ty_expr) ->
      let ann = ops.E.typ ctx ty_expr in
      E.sub_ty ctx pat.pspan ty ann;
      destructure ops ctx p ~term ~ty:ann
  | RPat_as (v, inner) ->
      let b = { var = v; qty = QOmega; info = BExplicit; ty } in
      let ctx1 = E.bind ctx b in
      let ctx2, wrap_inner =
        destructure ops ctx1 inner ~term:(CVar v) ~ty
      in
      ( ctx2,
        fun body ->
          CLet { var = v; qty = QOmega; ty; rhs = term; body = wrap_inner body } )
  | RPat_tuple ps -> (
      match whnf ctx ty with
      | CTupleTy ts when List.length ts = List.length ps ->
          let rec go i ctx wrappers ps ts =
            match (ps, ts) with
            | [], [] ->
                (ctx, fun body -> List.fold_right (fun w acc -> w acc) wrappers body)
            | p :: ps, t :: ts ->
                let projection = CTupleProj (term, i) in
                let ctx', wrap = destructure ops ctx p ~term:projection ~ty:t in
                go (i + 1) ctx' (wrappers @ [ wrap ]) ps ts
            | _ -> assert false
          in
          go 0 ctx [] ps ts
      | _ -> fail ctx pat.pspan "a tuple pattern requires a tuple-typed value"
    )
  | RPat_record { fields; has_rest = _ } -> (
      match whnf ctx ty with
      | CTyCon (s, _, _) -> (
          match Core_env.find_nominal (E.env ctx) s with
          | Some n -> (
              match n.nominal_kind with
              | Struct fs | Trait fs ->
                  let rec go ctx wrappers = function
                    | [] ->
                        ( ctx,
                          fun body -> List.fold_right (fun w acc -> w acc) wrappers body
                        )
                    | (name, p) :: rest -> (
                        match field_index fs name with
                        | None ->
                            fail ctx pat.pspan
                              ("record pattern names an unknown field " ^ name)
                        | Some (idx, _) ->
                            let fty =
                              field_type ctx ~target:term ~target_ty:ty ~nominal_sym:s
                                ~index:idx
                            in
                            let projection =
                              CProj { target = term; struct_sym = s; field_idx = idx }
                            in
                            let ctx', wrap =
                              destructure ops ctx p ~term:projection ~ty:fty
                            in
                            go ctx' (wrappers @ [ wrap ]) rest
                      )
                  in
                  go ctx [] fields
              | _ -> fail ctx pat.pspan "a record pattern requires a struct or trait"
            )
          | None -> fail ctx pat.pspan "a record pattern names an unknown type"
        )
      | _ -> fail ctx pat.pspan "a record pattern requires a nominal struct value"
    )
  | _ -> fail ctx pat.pspan "this pattern is refutable and cannot be used in a let"

(* ------------------------------------------------------------------ *)
(* let / sequence                                                     *)
(* ------------------------------------------------------------------ *)

let elab_let ops ctx (e : r_expr) expected_opt ~is_rec ~pat ~ty_opt ~rhs ~body =
  let span = e.span in
  match is_rec with
  | true -> (
      match pat.pdesc with
      | RPat_var _ | RPat_wild ->
          let v =
            match pat.pdesc with
            | RPat_var v -> v
            | _ -> (E.fresh ctx "_" (CSort (SType (LConst 0)))).var
          in
          let ty, given =
            match ty_opt with
            | Some t -> (ops.E.typ ctx t, true)
            | None -> (fresh_meta ctx span (CSort (SType (LConst 0))), false)
          in
          let self = { var = v; qty = QOmega; info = BExplicit; ty } in
          let ctx_rec = E.bind ctx self in
          let rhs_term, rhs_eff =
            if given then ops.E.check ctx_rec rhs ty
            else
              let term, inferred, eff = ops.E.infer ctx_rec rhs in
              Unify.unify ctx.E.u span ty inferred;
              (term, eff)
          in
          let ty = Unify.zonk ctx.E.u ty in
          let self = { self with ty } in
          let ctx_body = E.bind ctx self in
          let body_term, body_ty, body_eff =
            match expected_opt with
            | Some expected ->
                let t, eff = ops.E.check ctx_body body expected in
                (t, expected, eff)
            | None -> ops.E.infer ctx_body body
          in
          ( CLetRec ([ (v, ty, rhs_term) ], body_term),
            body_ty,
            E.join ctx span rhs_eff body_eff
          )
      | _ -> fail ctx pat.pspan "a recursive let must bind a single variable"
    )
  | false ->
      let ty, rhs_term, rhs_eff =
        match ty_opt with
        | Some t ->
            let ty = ops.E.typ ctx t in
            let term, eff = ops.E.check ctx rhs ty in
            (ty, term, eff)
        | None ->
            let term, ty, eff = ops.E.infer ctx rhs in
            (ty, term, eff)
      in
      (* Composite patterns project several fields; bind the right-hand side to a
         temporary first so it is evaluated exactly once. *)
      let term, prebind =
        match pat.pdesc with
        | RPat_var _ | RPat_wild -> (rhs_term, fun body -> body)
        | _ ->
            let b = E.fresh ctx "_scrut" ty in
            ( CVar b.var,
              fun body -> CLet { var = b.var; qty = QOmega; ty; rhs = rhs_term; body }
            )
      in
      let ctx', wrap = destructure ops ctx pat ~term ~ty in
      let body_term, body_ty, body_eff =
        match expected_opt with
        | Some expected ->
            let t, eff = ops.E.check ctx' body expected in
            (t, expected, eff)
        | None -> ops.E.infer ctx' body
      in
      (prebind (wrap body_term), body_ty, E.join ctx span rhs_eff body_eff)

let elab_seq ops ctx (e : r_expr) expected_opt first second =
  let span = e.span in
  let first_term, first_ty, first_eff = ops.E.infer ctx first in
  let b = E.fresh ctx "_" first_ty in
  let body_term, body_ty, body_eff =
    match expected_opt with
    | Some expected ->
        let t, eff = ops.E.check ctx second expected in
        (t, expected, eff)
    | None -> ops.E.infer ctx second
  in
  ( CLet { var = b.var; qty = QOmega; ty = first_ty; rhs = first_term; body = body_term },
    body_ty,
    E.join ctx span first_eff body_eff
  )

(* ------------------------------------------------------------------ *)
(* Entry points                                                       *)
(* ------------------------------------------------------------------ *)

let array_type_sym ctx span =
  match Core_env.lang (E.env ctx) Lang_item.Array_type with
  | Some s -> s
  | None -> E.intrinsic ctx span Intrinsic_id.Ty_array

let array_ty ctx span elem = CTyCon (array_type_sym ctx span, [], [ elem ])

let list_ctors ctx span =
  let sym = E.lang ctx span Lang_item.List_type in
  match Core_env.find_nominal (E.env ctx) sym with
  | Some ({ nominal_kind = Enum cs; _ } as n) -> (
      let by_name name =
        List.find_opt
          (fun (c : constructor) -> c.ctor_sym.orig_name = name)
          cs
      in
      match (by_name "Nil", by_name "Cons") with
      | Some nil, Some cons -> (n, nil, cons)
      | _ -> fail ctx span "`List` must be an enumeration with `Nil` and `Cons`")
  | _ -> fail ctx span "`List` is not an enumeration"

let list_ty ctx span elem =
  CTyCon (E.lang ctx span Lang_item.List_type, [], [ elem ])

let imm_array_lit ctx span elem terms =
  let _ = ctx in
  let _ = span in
  CIntrinsic (Intrinsic_id.Imm_array_lit, [], elem :: terms)

let build_array_from_items ops ctx span elem items =
  let arr_ty = array_ty ctx span elem in
  let chunks = ref [] in
  let current = ref [] in
  let eff = ref empty_row in
  let flush () =
    match !current with
    | [] -> ()
    | terms ->
        chunks := !chunks @ [ imm_array_lit ctx span elem (List.rev terms) ];
        current := []
  in
  List.iter
    (function
      | `Item ex ->
          let term, e_eff = ops.E.check ctx ex elem in
          eff := E.join ctx span !eff e_eff;
          current := term :: !current
      | `Spread ex ->
          flush ();
          let term, e_eff = ops.E.check ctx ex arr_ty in
          eff := E.join ctx span !eff e_eff;
          chunks := !chunks @ [ term ])
    items;
  flush ();
  let term =
    match !chunks with
    | [] -> imm_array_lit ctx span elem []
    | [ t ] -> t
    | t :: rest ->
        List.fold_left
          (fun acc x ->
            CIntrinsic (Intrinsic_id.Imm_array_append, [], [ acc; x ]))
          t rest
  in
  (term, !eff)

let infer_bracket_elem ops ctx span items =
  let first_item =
    List.find_map
      (function `Item e -> Some e | `Spread _ -> None)
      items
  in
  match first_item with
  | Some e ->
      let _, ty, _ = ops.E.infer ctx e in
      ty
  | None -> (
      match items with
      | [ `Spread e ] -> (
          let _, ty, _ = ops.E.infer ctx e in
          match whnf ctx ty with
          | CTyCon (s, _, [ elem ])
            when Symbol.equal s (array_type_sym ctx span) -> elem
          | _ ->
              fail ctx span
                "cannot infer the element type of a spread array literal")
      | [] -> fail ctx span "cannot infer the element type of an empty literal"
      | _ -> fail ctx span "cannot infer the element type of this literal")

let build_list_from_items ops ctx span elem items =
  let n, nil, cons = list_ctors ctx span in
  ignore n;
  let eff = ref empty_row in
  let terms =
    List.map
      (function
        | `Item ex ->
            let term, e_eff = ops.E.check ctx ex elem in
            eff := E.join ctx span !eff e_eff;
            term
        | `Spread _ ->
            fail ctx span "a list literal cannot contain a spread")
      items
  in
  let rec go = function
    | [] -> CDataCon (nil.ctor_sym, [ elem ], [])
    | x :: xs -> CDataCon (cons.ctor_sym, [ elem ], [ x; go xs ])
  in
  (go terms, !eff)

let try_from_array_lit _ops ctx span wanted elem raw_term raw_eff =
  match Core_env.lang (E.env ctx) Lang_item.From_array_lit with
  | None -> None
  | Some field_sym -> (
      match find_field_symbol ctx field_sym with
      | None -> None
      | Some (trait, idx) ->
          let snap = Unify.snapshot ctx.E.u in
          (try
             let view = trait_method_view ctx span trait idx in
             (match view.mv_params with
             | c_param :: elem_param :: _ ->
                 Unify.unify ctx.E.u span c_param wanted;
                 Unify.unify ctx.E.u span elem_param elem
             | _ -> fail ctx span "FromArrayLit must have two parameters");
             let goal = Option.get view.mv_goal in
             let dict = E.solve ctx span (zonk ctx goal) in
             let method_term =
               CProj { target = dict; struct_sym = trait.nominal_sym; field_idx = idx }
             in
             (match whnf ctx view.mv_ty with
             | CPi (b, arrow_eff, ret_ty) ->
                 if b.qty <> QOmega then
                   fail ctx span "FromArrayLit.fromArrayLit must take a runtime array";
                 E.sub_ty ctx span (array_ty ctx span elem) b.ty;
                 let term = CApp (method_term, QOmega, raw_term) in
                 let eff = E.join ctx span raw_eff arrow_eff in
                 Some (term, ret_ty, eff)
             | _ -> fail ctx span "FromArrayLit.fromArrayLit is not a function")
           with Diagnostic.Error _ ->
             Unify.restore ctx.E.u snap;
             None)
    )

let infer_bracket ops ctx (e : r_expr) items =
  let span = e.span in
  let elem = infer_bracket_elem ops ctx span items in
  let term, eff = build_array_from_items ops ctx span elem items in
  (term, array_ty ctx span elem, eff)

let check_bracket ops ctx (e : r_expr) items want =
  let span = e.span in
  let array_sym = array_type_sym ctx span in
  let list_sym =
    Core_env.lang (E.env ctx) Lang_item.List_type
  in
  match whnf ctx want with
  | CVar v when Unify.is_meta ctx.E.u v ->
      let elem = infer_bracket_elem ops ctx span items in
      let aty = array_ty ctx span elem in
      Unify.unify ctx.E.u span want aty;
      let term, eff = build_array_from_items ops ctx span elem items in
      Some (term, eff)
  | CTyCon (s, _, [ elem ]) when Symbol.equal s array_sym ->
      let term, eff = build_array_from_items ops ctx span elem items in
      Some (term, eff)
  | CTyCon (s, _, [ elem ]) when Option.fold ~none:false ~some:(Symbol.equal s) list_sym ->
      Some (build_list_from_items ops ctx span elem items)
  | _ -> (
      let elem = infer_bracket_elem ops ctx span items in
      let raw_term, raw_eff = build_array_from_items ops ctx span elem items in
      match try_from_array_lit ops ctx span want elem raw_term raw_eff with
      | Some (term, ret_ty, eff) ->
          E.sub_ty ctx span ret_ty want;
          Some (term, eff)
      | None ->
          fail ctx span
            "a bracketed literal must be checked against Array, List, or a FromArrayLit container")

let infer_rvar ops ctx (e : r_expr) sym =
  match E.local ctx sym with
  | Some b -> (CVar sym, b.ty, empty_row)
  | None -> (
      match builtin_sort sym with
      | Some SLevel ->
          fail ctx e.span "SLevel is only allowed as the type of a prenex erased binder"
      | Some s -> (CSort s, CSort (sort_sort s), empty_row)
      | None -> (
          match Core_env.find_nominal (E.env ctx) sym with
          | Some n ->
              let term, ty = eta_nominal ctx e.span n in
              (term, ty, empty_row)
          | None -> (
              match Core_env.find_ctor (E.env ctx) sym with
              | Some (n, c) ->
                  let view = ctor_view ctx e.span n c in
                  let term, ty, eff = elab_ctor ops ctx e.span view [] ~expected:None in
                  (term, ty, eff)
              | None -> (
                  match Core_env.find_def (E.env ctx) sym with
                  | Some d ->
                      if d.def_intrinsic = Some Intrinsic_id.Eff_mask
                         || d.def_intrinsic = Some Intrinsic_id.Eff_mask_behind
                      then
                        fail ctx e.span
                          "maskEff may not be passed as a first-class function value"
                      else if d.def_intrinsic = Some Intrinsic_id.Proof_decide then
                        Diagnostic.raise_error Diagnostic.Decide e.span
                          "decide requires an expected goal type"
                      else
                        let lvls, ty = instantiate_global ctx e.span d in
                        (CGlobal (sym, lvls), ty, empty_row)
                  | None -> (
                      match find_field_symbol ctx sym with
                      | Some (n, idx) ->
                          let view = trait_method_view ctx e.span n idx in
                          ignore view;
                          fail ctx e.span
                            ("the trait method " ^ Symbol.qualified sym
                           ^ " requires an expected type to select its dictionary"
                            )
                      | None -> fail ctx e.span "unknown global symbol"
                    )
                )
            )
        )
    )

let infer ops ctx (e : r_expr) =
  match e.desc with
  | RVar sym -> Some (infer_rvar ops ctx e sym)
  | RUnqualified_ctor (name, candidates) ->
      let n, c = pick_ctor ctx e.span name candidates None in
      let view = ctor_view ctx e.span n c in
      let term, ty, eff = elab_ctor ops ctx e.span view [] ~expected:None in
      Some (term, ty, eff)
  | RLit lit -> Some (CLit lit, Core_lint.literal_ty (E.env ctx) lit, empty_row)
  | RTuple es ->
      let answers = List.map (fun ex -> ops.E.infer ctx ex) es in
      let terms = List.map (fun (t, _, _) -> t) answers in
      let tys = List.map (fun (_, t, _) -> t) answers in
      let eff =
        List.fold_left
          (fun acc (_, _, row) -> E.join ctx e.span acc row)
          empty_row answers
      in
      (* A tuple whose components are themselves types is a tuple *type*
         (`(Nat, Bool)`); runtime tuple values have components whose types are
         not sorts. *)
      let component_sorts =
        List.map (fun ty -> match whnf ctx ty with CSort s -> Some s | _ -> None) tys
      in
      if List.for_all Option.is_some component_sorts then begin
        let level =
          List.fold_left
            (fun acc s -> level_max acc (sort_of_sort (Option.get s)))
            (LConst 0) component_sorts
        in
        Some (CTupleTy terms, CSort (SType level), eff)
      end
      else Some (CTuple terms, CTupleTy tys, eff)
  | RPi (b, row, body) ->
      let term, sort = elab_pi ops ctx e b row body in
      Some (term, CSort (SType (sort_of_sort sort)), empty_row)
  | REffRow row ->
      let r = elab_row ops ctx (Some row) e.span in
      Some (CEffRow r, CSort SEffects, empty_row)
  | RBracket items -> Some (infer_bracket ops ctx e items)
  | RUnary (op, inner) -> (
      match op with
      | `Deref ->
          Some
            (elab_lang_method ops ctx e.span Lang_item.Deref
               ~recv_expr:(Some inner) ~args:[] ~expected:None)
      | `Neg ->
          Some
            (elab_lang_method ops ctx e.span Lang_item.Num_neg
               ~recv_expr:(Some inner) ~args:[] ~expected:None))
  | RLam _ -> fail ctx e.span "cannot infer a lambda without an expected function type"
  | RApp _ -> Some (elab_apply ops ctx e None)
  | RDot (recv, `Field name) -> Some (elab_member ops ctx e.span recv name [] None)
  | RDot (recv, `TupleIdx i) -> (
      let term, ty, eff = ops.E.infer ctx recv in
      match whnf ctx ty with
      | CTupleTy ts -> (
          match List.nth_opt ts i with
          | Some ty' -> Some (CTupleProj (term, i), ty', eff)
          | None -> fail ctx e.span "tuple projection index out of bounds"
        )
      | _ -> fail ctx e.span "tuple projection expects a tuple type"
    )
  | RAscribe (inner, ty_expr) ->
      let ty = ops.E.typ ctx ty_expr in
      let term, eff = ops.E.check ctx inner ty in
      Some (term, ty, eff)
  | RLet { is_rec; pat; ty_opt; rhs; body } ->
      Some (elab_let ops ctx e None ~is_rec ~pat ~ty_opt ~rhs ~body)
  | RSeq (first, second) -> Some (elab_seq ops ctx e None first second)
  | RHole _ | RLetOp _ | RIf _ | RMatch _ | RHandle _ | RBrace _
  | RCodeQuote _ | RSplice _ | RQuasiQuote _ ->
      None

let check_literal_form ops ctx e lit expected = check_literal ops ctx e lit expected

let check ops ctx (e : r_expr) expected =
  let expects_row =
    match whnf ctx expected with CSort SEffects -> true | _ -> false
  in
  match e.desc with
  | RVar sym when expects_row && E.local ctx sym <> None ->
      let b = Option.get (E.local ctx sym) in
      E.sub_ty ctx e.span b.ty expected;
      let term =
        match whnf ctx (CVar sym) with
        | CVar v -> CEffRow { eff_items = []; eff_tail = Some v }
        | CEffRow r -> CEffRow r
        | _ -> CVar sym
      in
      Some (term, empty_row)
  | RVar sym when expects_row && E.local ctx sym = None && Core_env.find_def (E.env ctx) sym <> None ->
      let term, ty, eff = infer_rvar ops ctx e sym in
      if not (is_empty_row eff) then
        fail ctx e.span "an effect-row expression performs effects";
      E.sub_ty ctx e.span ty expected;
      let term =
        match whnf ctx term with
        | CEffRow r -> CEffRow r
        | CVar v -> CEffRow { eff_items = []; eff_tail = Some v }
        | _ -> term
      in
      Some (term, empty_row)
  | RLit lit -> check_literal_form ops ctx e lit expected
  | RUnqualified_ctor (name, candidates) ->
      let n, c = pick_ctor ctx e.span name candidates (Some expected) in
      let view = ctor_view ctx e.span n c in
      let term, _, eff = elab_ctor ops ctx e.span view [] ~expected:(Some expected) in
      Some (term, eff)
  | RVar sym when E.local ctx sym = None && is_decide_symbol ctx sym ->
      let witness = decide_witness ctx e.span expected in
      Some (witness, empty_row)
  | RVar sym when E.local ctx sym = None -> (
      match find_field_symbol ctx sym with
      | Some (n, idx) when Core_env.find_def (E.env ctx) sym = None ->
          let view = trait_method_view ctx e.span n idx in
          E.sub_ty ctx e.span view.mv_ty expected;
          let goal = Option.get view.mv_goal in
          let dict = E.solve ctx e.span (zonk ctx goal) in
          Some
            ( CProj { target = dict; struct_sym = n.nominal_sym; field_idx = idx },
              empty_row
            )
      | Some _ -> None
      | None -> None
    )
  | RApp _ ->
      let term, ty, eff = elab_apply ops ctx e (Some expected) in
      ignore ty;
      Some (term, eff)
  | RDot (recv, `Field name) ->
      let term, _, eff = elab_member ops ctx e.span recv name [] (Some expected) in
      Some (term, eff)
  | RLam (pats, body) -> Some (ops.E.lambda ctx pats (RRhs_expr body) expected)
  | REffRow row ->
      let r = elab_row ops ctx (Some row) e.span in
      E.sub_ty ctx e.span (CSort SEffects) expected;
      Some (CEffRow r, empty_row)
  | RBracket items -> check_bracket ops ctx e items expected
  | RUnary (op, inner) -> (
      match op with
      | `Deref ->
          let term, _, eff =
            elab_lang_method ops ctx e.span Lang_item.Deref
              ~recv_expr:(Some inner) ~args:[] ~expected:(Some expected)
          in
          Some (term, eff)
      | `Neg ->
          let term, _, eff =
            elab_lang_method ops ctx e.span Lang_item.Num_neg
              ~recv_expr:(Some inner) ~args:[] ~expected:(Some expected)
          in
          Some (term, eff))
  | RAscribe (inner, ty_expr) ->
      let ty = ops.E.typ ctx ty_expr in
      let term, eff = ops.E.check ctx inner ty in
      E.sub_ty ctx e.span ty expected;
      Some (term, eff)
  | RTuple es -> (
      match whnf ctx expected with
      | CTupleTy ts when List.length ts = List.length es ->
          let terms = ref [] in
          let eff = ref empty_row in
          List.iter2
            (fun ex t ->
              let term, e_eff = ops.E.check ctx ex t in
              terms := term :: !terms;
              eff := E.join ctx e.span !eff e_eff
            )
            es ts;
          Some (CTuple (List.rev !terms), !eff)
      | CSort _ ->
          let pieces =
            List.map
              (fun ex ->
                let term, ty, eff = ops.E.infer ctx ex in
                if not (is_empty_row eff) then
                  fail ctx ex.span "a tuple type component performs effects";
                match whnf ctx ty with
                | CSort s -> (term, sort_of_sort s)
                | _ -> fail ctx ex.span "a tuple type component is not a type"
              )
              es
          in
          let terms = List.map fst pieces in
          let level =
            List.fold_left (fun acc (_, l) -> level_max acc l) (LConst 0) pieces
          in
          E.sub_ty ctx e.span (CSort (SType level)) expected;
          Some (CTupleTy terms, empty_row)
      | _ -> None
    )
  | RLet { is_rec; pat; ty_opt; rhs; body } ->
      let term, _, eff =
        elab_let ops ctx e (Some expected) ~is_rec ~pat ~ty_opt ~rhs ~body
      in
      Some (term, eff)
  | RSeq (first, second) ->
      let term, _, eff = elab_seq ops ctx e (Some expected) first second in
      Some (term, eff)
  | RDot (_, `TupleIdx _) -> None
  | RVar _ | RPi _ -> None
  | RHole _ | RLetOp _ | RIf _ | RMatch _ | RHandle _ | RBrace _
  | RCodeQuote _ | RSplice _ | RQuasiQuote _ ->
      None
