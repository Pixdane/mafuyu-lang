(* Layer 2 §3.4 / §4.3: nominal declarations.

   [classify] turns one resolved top-level declaration into the explicit core
   nominal it denotes: abstract primitive/extern handles, enums and GADT
   constructors (with their implicit index telescopes), structs and traits
   (with [..Base]/[..Super] flattened in declaration order), and algebraic
   effects (whose members are operations).

   The caller has already elaborated the declaration *type*: [signature] is
   the full type of the binding with every leading auto-implicit binder in
   front (exactly what [Elaborate.header] builds).  Those auto-implicits are
   not automatically nominal parameters: a free variable contributed by the
   declared signature is one, while a free variable contributed only by an
   enum constructor is a constructor index (Vec's [m], Equal's [x]). *)

open Core_ir

let fail span message = Diagnostic.raise_error Diagnostic.Elaborate span message

let env ctx = Elab_context.env ctx

let qty_of = function `Zero -> QZero | `Omega -> QOmega

let info_of = function
  | Resolved_ast.Licit_explicit -> BExplicit
  | Resolved_ast.Licit_implicit_zero -> BImplicit
  | Resolved_ast.Licit_dict -> BDict

(* ------------------------------------------------------------------ *)
(* Syntactic nominal recognition                                      *)
(* ------------------------------------------------------------------ *)

let rec strip_arrows (e : Resolved_ast.r_expr) =
  match e.Resolved_ast.desc with
  | Resolved_ast.RPi (_, _, body) -> strip_arrows body
  | _ -> e

let builtin_sort_name = function
  | "Type" | "Level" | "Effect" | "Effects" | "Trait" -> true
  | _ -> false

let rec head_name (e : Resolved_ast.r_expr) =
  match e.Resolved_ast.desc with
  | Resolved_ast.RVar sym -> Some sym.Symbol.orig_name
  | Resolved_ast.RApp (fn, _) -> head_name fn
  | _ -> None

let ends_in_sort (e : Resolved_ast.r_expr) =
  match head_name (strip_arrows e) with
  | Some name -> builtin_sort_name name
  | None -> false

let is_type_brace (e : Resolved_ast.r_expr) =
  match e.Resolved_ast.desc with
  | Resolved_ast.RBrace (Resolved_ast.RBrace_type_decl _) -> true
  | _ -> false

let is_nominal (d : Resolved_ast.resolved_def) =
  match d.Resolved_ast.kind with
  | Resolved_ast.RDef_let (_, Resolved_ast.RRhs_enum _) -> true
  | Resolved_ast.RDef_let (_, Resolved_ast.RRhs_expr body) -> is_type_brace body
  | Resolved_ast.RDef_intrinsic _ | Resolved_ast.RDef_extern _ ->
      Option.fold ~none:false ~some:ends_in_sort d.Resolved_ast.sig_opt
  | Resolved_ast.RDef_state _ | Resolved_ast.RDef_migrate _ -> false
  | Resolved_ast.RDef_let (_, Resolved_ast.RRhs_clauses _) -> false

(* ------------------------------------------------------------------ *)
(* Expression traversal (ordered free references)                      *)
(* ------------------------------------------------------------------ *)

let rec iter_eff_item f = function
  | Resolved_ast.REff_single e | Resolved_ast.REff_spread e -> iter_expr f e

and iter_eff_row f (row : Resolved_ast.r_eff_row) =
  List.iter (iter_eff_item f) row

and iter_pattern f (p : Resolved_ast.r_pat) =
  match p.Resolved_ast.pdesc with
  | Resolved_ast.RPat_ctor (sym, ps) ->
      f sym;
      List.iter (iter_pattern f) ps
  | Resolved_ast.RPat_unqualified_ctor (_, syms, ps) ->
      List.iter f syms;
      List.iter (iter_pattern f) ps
  | Resolved_ast.RPat_tuple ps -> List.iter (iter_pattern f) ps
  | Resolved_ast.RPat_slice { prefix; rest; suffix } ->
      List.iter (iter_pattern f) prefix;
      (match rest with
      | `None | `Ignore -> ()
      | `Bind p -> iter_pattern f p);
      List.iter (iter_pattern f) suffix
  | Resolved_ast.RPat_cons (a, b) ->
      iter_pattern f a;
      iter_pattern f b
  | Resolved_ast.RPat_record { fields; _ } ->
      List.iter (fun (_, p) -> iter_pattern f p) fields
  | Resolved_ast.RPat_ascribe (p, ty) ->
      iter_pattern f p;
      iter_expr f ty
  | Resolved_ast.RPat_or (a, b) ->
      iter_pattern f a;
      iter_pattern f b
  | Resolved_ast.RPat_as (_, p) -> iter_pattern f p
  | Resolved_ast.RPat_wild | Resolved_ast.RPat_var _ | Resolved_ast.RPat_lit _ -> ()

and iter_field f (fd : Resolved_ast.r_field_decl) =
  List.iter
    (fun (b : Resolved_ast.r_binder) ->
      Option.iter (iter_expr f) b.Resolved_ast.ty_opt)
    fd.Resolved_ast.field_implicits;
  iter_expr f fd.Resolved_ast.field_ty;
  Option.iter (iter_expr f) fd.Resolved_ast.field_default

and iter_expr f (e : Resolved_ast.r_expr) =
  match e.Resolved_ast.desc with
  | Resolved_ast.RVar sym -> f sym
  | Resolved_ast.RUnqualified_ctor (_, syms) -> List.iter f syms
  | Resolved_ast.RLit _ | Resolved_ast.RHole _ -> ()
  | Resolved_ast.RTuple es -> List.iter (iter_expr f) es
  | Resolved_ast.RBracket items ->
      List.iter
        (function `Item e | `Spread e -> iter_expr f e)
        items
  | Resolved_ast.REffRow row -> iter_eff_row f row
  | Resolved_ast.RPi (b, eff, body) ->
      Option.iter (iter_expr f) b.Resolved_ast.ty_opt;
      Option.iter (iter_eff_row f) eff;
      iter_expr f body
  | Resolved_ast.RLam (ps, body) ->
      List.iter (iter_pattern f) ps;
      iter_expr f body
  | Resolved_ast.RApp (fn, arg) ->
      iter_expr f fn;
      (match arg with
      | `Positional e | `TypeApp e -> iter_expr f e
      | `Named fields -> List.iter (fun (_, e) -> iter_expr f e) fields)
  | Resolved_ast.RDot (e, _) -> iter_expr f e
  | Resolved_ast.RUnary (_, e) -> iter_expr f e
  | Resolved_ast.RLet { ty_opt; rhs; body; _ } ->
      Option.iter (iter_expr f) ty_opt;
      iter_expr f rhs;
      iter_expr f body
  | Resolved_ast.RLetOp { let_op; and_ops; pat; rhs; body } ->
      f let_op;
      List.iter
        (fun (sym, p, e) ->
          f sym;
          iter_pattern f p;
          iter_expr f e)
        and_ops;
      iter_pattern f pat;
      iter_expr f rhs;
      iter_expr f body
  | Resolved_ast.RSeq (a, b) ->
      iter_expr f a;
      iter_expr f b
  | Resolved_ast.RIf (a, b, c) ->
      iter_expr f a;
      iter_expr f b;
      iter_expr f c
  | Resolved_ast.RMatch (scrut, arms) ->
      iter_expr f scrut;
      List.iter (iterate_arm f) arms
  | Resolved_ast.RHandle { ret_arm; ops } ->
      Option.iter
        (fun (p, e) ->
          iter_pattern f p;
          iter_expr f e)
        ret_arm;
      List.iter
        (fun (op : Resolved_ast.r_handler_op) ->
          f op.Resolved_ast.eff_ctor;
          List.iter (iter_pattern f) op.Resolved_ast.params;
          iter_pattern f op.Resolved_ast.k_pat;
          iter_expr f op.Resolved_ast.body)
        ops
  | Resolved_ast.RBrace Resolved_ast.RBrace_empty -> ()
  | Resolved_ast.RBrace
      (Resolved_ast.RBrace_type_decl { embeds; fields }) ->
      List.iter (iter_expr f) embeds;
      List.iter (iter_field f) fields
  | Resolved_ast.RBrace (Resolved_ast.RBrace_record_lit { spreads; fields }) ->
      List.iter (iter_expr f) spreads;
      List.iter (fun (_, e) -> iter_expr f e) fields
  | Resolved_ast.RBrace
      (Resolved_ast.RBrace_record_upd { base; updates }) ->
      iter_expr f base;
      List.iter (fun (_, e) -> iter_expr f e) updates
  | Resolved_ast.RCodeQuote body | Resolved_ast.RSplice body ->
      iter_expr f body
  | Resolved_ast.RQuasiQuote { parts; _ } ->
      List.iter
        (function
          | `Text _ -> ()
          | `Splice e -> iter_expr f e)
        parts
  | Resolved_ast.RAscribe (body, ty) ->
      iter_expr f body;
      iter_expr f ty

and iterate_arm f (arm : Resolved_ast.r_match_arm) =
  List.iter
    (fun row -> List.iter (iter_pattern f) row)
    arm.Resolved_ast.pat_alts;
  Option.iter (iter_expr f) arm.Resolved_ast.guard;
  iter_expr f arm.Resolved_ast.rhs

let ordered_refs exprs =
  let seen = Hashtbl.create 16 in
  let out = ref [] in
  let f sym =
    if not (Hashtbl.mem seen sym.Symbol.id) then begin
      Hashtbl.add seen sym.Symbol.id ();
      out := sym :: !out
    end
  in
  List.iter (iter_expr f) exprs;
  List.rev !out

(* ------------------------------------------------------------------ *)
(* Signature peeling and nominal parameters                           *)
(* ------------------------------------------------------------------ *)

let is_level_binder ctx (b : binder) =
  match Elab_context.whnf ctx b.ty with CSort SLevel -> true | _ -> false

let peel_signature ctx ty =
  let rec go acc tm =
    match Elab_context.whnf ctx tm with
    | CPi (b, _, rest) -> go (b :: acc) rest
    | CSort sort -> (List.rev acc, sort)
    | _ -> fail Span.dummy "a nominal signature must end in a sort"
  in
  go [] ty

let apply_substitutions terms levels tm =
  let tm =
    List.fold_left
      (fun t (v, r) -> Core_term.subst v r t)
      tm terms
  in
  List.fold_left
    (fun t (v, repl) ->
      Core_lint.map_levels_tm (fun lv -> Core_term.level_subst v repl lv) t)
    tm levels

let map_sort_levels f = function
  | SType l -> SType (f l)
  | STrait l -> STrait (f l)
  | SEffect -> SEffect
  | SEffects -> SEffects
  | SLevel -> SLevel

let apply_sort_substitutions terms levels sort =
  let sort =
    List.fold_left
      (fun s (v, repl) -> map_sort_levels (Core_term.level_subst v repl) s)
      sort levels
  in
  (* Sort terms cannot mention value variables, so [terms] is unused here. *)
  ignore terms;
  sort

(* Declaration parameter patterns map positionally onto the explicit binders
   of the elaborated nominal telescope.  Leading implicit/dictionary binders
   (`{0 a : Type}`, `(ord : Ord a) =>`) are supplied by inference and never
   consume a pattern. *)
let choose_parameters span (patterns : Resolved_ast.r_pat list) binders =
  let binders = Array.of_list binders in
  let n = Array.length binders in
  let choice = Array.make n None in
  let next = ref 0 in
  let take () =
    while !next < n && binders.(!next).info <> BExplicit do incr next done;
    if !next >= n then
      fail span "nominal declaration has more parameters than its signature";
    let i = !next in
    incr next;
    i
  in
  List.iter
    (fun (p : Resolved_ast.r_pat) ->
      let sym =
        match p.Resolved_ast.pdesc with
        | Resolved_ast.RPat_var sym -> sym
        | Resolved_ast.RPat_ascribe
            ({ Resolved_ast.pdesc = Resolved_ast.RPat_var sym; _ }, _) -> sym
        | _ -> fail p.Resolved_ast.pspan "a nominal parameter must be a name"
      in
      choice.(take ()) <- Some sym)
    patterns;
  choice

let build_parameters ctx span patterns binders sort =
  let choice = choose_parameters span patterns binders in
  let rec go i acc terms levels = function
    | [] -> (List.rev acc, terms, levels)
    | b :: rest ->
        let b_ty = apply_substitutions terms levels b.ty in
        let var = match choice.(i) with Some sym -> sym | None -> b.var in
        let b' = { b with var; ty = b_ty } in
        let terms, levels =
          if is_level_binder ctx b then (terms, (b.var, LVar var) :: levels)
          else ((b.var, CVar var) :: terms, levels)
        in
        go (i + 1) (b' :: acc) terms levels rest
  in
  let params, terms, levels = go 0 [] [] [] binders in
  (params, apply_sort_substitutions terms levels sort)

let unique_vars syms =
  let seen = Hashtbl.create 16 in
  List.filter
    (fun s -> if Hashtbl.mem seen s.Symbol.id then false
      else (Hashtbl.add seen s.Symbol.id (); true))
    syms

let nominal_mem params sym = List.exists (fun (b : binder) -> Symbol.equal b.var sym) params

(* ------------------------------------------------------------------ *)
(* Companion field symbols                                            *)
(* ------------------------------------------------------------------ *)

let def_module_path (s : Symbol.t) = s.Symbol.module_path @ [ s.Symbol.orig_name ]

let find_companion ctx nominal_sym name =
  let meta = ctx.Elab_context.meta in
  let candidates =
    meta.Renamer.lookup_def_companions nominal_sym
    |> List.filter (fun (c : Renamer.companion) ->
        c.Renamer.companion_name = name
        && c.Renamer.companion_sym.Symbol.ns = Symbol.Ns_def)
  in
  match candidates with
  | [] -> None
  | c :: rest ->
      let expected = def_module_path nominal_sym in
      let exact =
        List.find_opt
          (fun (c : Renamer.companion) ->
            c.Renamer.companion_sym.Symbol.module_path = expected)
          (c :: rest)
      in
      Some (match exact with Some c -> c.Renamer.companion_sym | None -> c.Renamer.companion_sym)

let require_companion ctx nominal_sym name span =
  match find_companion ctx nominal_sym name with
  | Some sym -> sym
  | None ->
      fail span
        (Printf.sprintf "nominal member '%s' has no resolved companion symbol" name)

(* ------------------------------------------------------------------ *)
(* Small term helpers                                                 *)
(* ------------------------------------------------------------------ *)

let ensure_no_meta ctx span tm =
  let tm = Unify.zonk ctx.Elab_context.u tm in
  if Unify.has_unsolved_in ctx.Elab_context.u tm then begin
    let shown = ref "" in
    Unify.iter_tm (fun t -> match t with
      | CVar v when Unify.is_meta ctx.Elab_context.u v && !shown = "" ->
          if Unify.meta_of ctx.Elab_context.u v <> None then ()
      | _ -> ()) tm;
    ignore shown;
    Unify.iter_unsolved ctx.Elab_context.u (fun v _ ->
      if !shown = "" then shown := Symbol.qualified v);
    fail span ("elaboration left an unresolved implicit type in a nominal member: " ^ !shown)
  end;
  tm

let ensure_empty_effect ctx span (r : eff_row) =
  let r = Unify.zonk_row ctx.Elab_context.u r in
  if not (Core_ir.is_empty_row r) then
    fail span "a nominal field default must be effect-free"

(* A constructor telescope must bind every dependency before its use.  This
   orders the syntactic and meta-derived implicit binders deterministically. *)
let order_telescope span (binders : binder list) =
  let vars = List.fold_left (fun s (b : binder) -> Symbol.Set.add b.var s)
      Symbol.Set.empty binders in
  let deps (b : binder) =
    Symbol.Set.elements
      (Symbol.Set.filter
         (fun v -> not (Symbol.equal v b.var) && Symbol.Set.mem v vars)
         (Core_term.free_vars b.ty))
  in
  let state = Hashtbl.create 16 in
  let out = ref [] in
  let rec visit (b : binder) =
    match Hashtbl.find_opt state b.var.Symbol.id with
    | Some `Done -> ()
    | Some `Visiting ->
        fail span "cyclic dependency in a constructor implicit telescope"
    | None ->
        Hashtbl.add state b.var.Symbol.id `Visiting;
        List.iter
          (fun v ->
            match List.find_opt (fun (x : binder) -> Symbol.equal x.var v) binders with
            | Some dep -> visit dep
            | None -> ())
          (deps b);
        Hashtbl.replace state b.var.Symbol.id `Done;
        out := b :: !out
  in
  List.iter visit binders;
  List.rev !out

let fresh_kind ctx span =
  Unify.fresh ctx.Elab_context.u span
    ~kind:(CSort (SType (Unify.fresh_level ctx.Elab_context.u span)))

let instance ctx (n : nominal) =
  let levels, terms =
    List.partition (is_level_binder ctx) n.nominal_params
  in
  CTyCon
    ( n.nominal_sym,
      List.map (fun (b : binder) -> LVar b.var) levels,
      List.map (fun (b : binder) -> CVar b.var) terms )

let instance_term_args ctx (n : nominal) =
  let levels, terms = List.partition (is_level_binder ctx) n.nominal_params in
  ignore levels;
  List.map (fun (b : binder) -> CVar b.var) terms

let same_term ctx a b =
  Nbe.conv (env ctx) (Elab_context.whnf ctx a) (Elab_context.whnf ctx b)

(* ------------------------------------------------------------------ *)
(* Structs, traits and effects                                         *)
(* ------------------------------------------------------------------ *)

let field_qty (f : Resolved_ast.r_field_decl) = qty_of f.Resolved_ast.field_qty

(* Field implicits written as `{0 a b}` are leading erased binders of the
   member type.  Their (otherwise unannotated) universe is determined by the
   use that follows; [typ] unifies the fresh kind meta. *)
let elaborate_field_type ops ctx (f : Resolved_ast.r_field_decl) =
  let rec bind_implicits ctx acc = function
    | [] -> (ctx, List.rev acc)
    | (rb : Resolved_ast.r_binder) :: rest ->
        let ty =
          match rb.Resolved_ast.ty_opt with
          | Some expr -> ops.Elab_context.typ ctx expr
          | None -> fresh_kind ctx rb.Resolved_ast.span
        in
        let b =
          {
            var = rb.Resolved_ast.sym;
            qty = qty_of rb.Resolved_ast.qty;
            info = info_of rb.Resolved_ast.licit;
            ty;
          }
        in
        bind_implicits (Elab_context.bind ctx b) (b :: acc) rest
  in
  let ctx_impl, implicits = bind_implicits ctx [] f.Resolved_ast.field_implicits in
  let ty = ops.Elab_context.typ ctx_impl f.Resolved_ast.field_ty in
  let ty =
    List.fold_right
      (fun (b : binder) ret -> CPi (b, Core_ir.empty_row, ret))
      implicits ty
  in
  (ctx_impl, implicits, ty)

(* Elaborate a struct or trait field with its companion symbol.  [field_syms]
   is the exact symbol table recovered from the renamer's companion metadata
   (or, for inline records, the symbols discovered in field types). *)
let is_bare_decide ctx (expr : Resolved_ast.r_expr) =
  match expr.Resolved_ast.desc with
  | Resolved_ast.RVar sym when Elab_context.local ctx sym = None -> (
      match Core_env.find_def (env ctx) sym with
      | Some { def_intrinsic = Some Intrinsic_id.Proof_decide; _ } -> true
      | _ -> false)
  | _ -> false

let build_named_field ?(prior_defaults = []) ops ctx ~field_sym
    ~(f : Resolved_ast.r_field_decl) =
  let ctx_impl, implicits, ty = elaborate_field_type ops ctx f in
  let ty = ensure_no_meta ctx_impl f.Resolved_ast.field_span ty in
  List.iter
    (fun (b : binder) ->
      ignore (ensure_no_meta ctx_impl f.Resolved_ast.field_span b.ty))
    implicits;
  let binder =
    {
      var = field_sym;
      qty = field_qty f;
      info = BExplicit;
      ty;
    }
  in
  let default =
    match f.Resolved_ast.field_default with
    | None -> None
    | Some expr when binder.qty = QZero && is_bare_decide ctx_impl expr ->
        let subst_goal =
          List.fold_left
            (fun acc (v, d) -> Core_term.subst v d acc)
            ty prior_defaults
        in
        let field_vars =
          List.fold_left
            (fun acc (v, _) -> Symbol.Set.add v acc)
            Symbol.Set.empty prior_defaults
        in
        let remaining_locals =
          Symbol.Set.filter
            (fun v ->
              (not (Symbol.Set.mem v field_vars))
              && Elab_context.local ctx_impl v <> None)
            (Core_term.free_vars subst_goal)
        in
        if Symbol.Set.is_empty remaining_locals then (
          match Decide.prove (env ctx_impl) ~assumptions:[] ~goal:subst_goal with
          | Some _ -> ()
          | None ->
              Diagnostic.raise_error Diagnostic.Decide expr.Resolved_ast.span
                "the goal is not provable by the decide procedure");
        Some (CIntrinsic (Intrinsic_id.Proof_decide, [], [ ty ]))
    | Some expr ->
        let tm, eff = ops.Elab_context.check ctx_impl expr ty in
        ensure_empty_effect ctx f.Resolved_ast.field_span eff;
        Some (ensure_no_meta ctx f.Resolved_ast.field_span tm)
  in
  let field =
    {
      field_name = f.Resolved_ast.field_name;
      field_sym = Some field_sym;
      field_binder = binder;
      field_default = default;
    }
  in
  (field, Elab_context.bind ctx binder)

let find_field_index fields name =
  let rec go i = function
    | [] -> None
    | (f : field) :: rest -> if f.field_name = name then Some i else go (i + 1) rest
  in
  go 0 fields

let merge_field ctx existing (f : field) =
  match find_field_index existing f.field_name with
  | None -> existing @ [ f ]
  | Some i ->
      let old = List.nth existing i in
      if
        old.field_binder.qty <> f.field_binder.qty
        || not (same_term ctx old.field_binder.ty f.field_binder.ty)
      then
        fail Span.dummy
          (Printf.sprintf
             "field '%s' is embedded with an incompatible type" f.field_name);
      let merged =
        {
          old with
          field_sym = (match f.field_sym with Some _ -> f.field_sym | None -> old.field_sym);
          field_default =
            (match f.field_default with Some _ -> f.field_default | None -> old.field_default);
        }
      in
      List.mapi (fun j x -> if j = i then merged else x) existing

(* Substitute a base nominal's telescope by the arguments of the embed. *)
let subst_base ctx (base : nominal) (levels : level list) (args : tm list) tm =
  let level_params, term_params =
    List.partition (is_level_binder ctx) base.nominal_params
  in
  let level_subst =
    try List.map2 (fun (b : binder) lvl -> (b.var, lvl)) level_params levels
    with Invalid_argument _ ->
      fail base.nominal_span "embedded base has the wrong number of level arguments"
  in
  let term_subst =
    try List.map2 (fun (b : binder) arg -> (b.var, arg)) term_params args
    with Invalid_argument _ ->
      fail base.nominal_span "embedded base has the wrong number of arguments"
  in
  apply_substitutions term_subst level_subst tm

let embedded_nominal ctx ops expr =
  let tm = ops.Elab_context.typ ctx expr in
  match Elab_context.whnf ctx tm with
  | CTyCon (sym, levels, args) -> (
      match Core_env.find_nominal (env ctx) sym with
      | Some n -> (n, levels, args)
      | None -> fail expr.Resolved_ast.span "embedded base type is not in scope")
  | _ -> fail expr.Resolved_ast.span "an embedded base must be a nominal type"

let super_name (sym : Symbol.t) = "$super:" ^ Symbol.qualified sym

let is_super_field (f : field) =
  f.field_sym = None
  && String.length f.field_name >= 7
  && String.sub f.field_name 0 7 = "$super:"

let fresh_field_var ctx name =
  Symbol.fresh ~module_path:(Core_env.path (env ctx)) ~ns:Symbol.Ns_local name

let super_slot ctx (sym : Symbol.t) ty =
  {
    field_name = super_name sym;
    field_sym = None;
    field_binder =
      { var = fresh_field_var ctx "dict"; qty = QOmega; info = BExplicit; ty };
    field_default = None;
  }

let add_super ctx fields (sym : Symbol.t) ty =
  let duplicate =
    List.exists
      (fun (f : field) ->
        is_super_field f && same_term ctx f.field_binder.ty ty)
      fields
  in
  if duplicate then fields else fields @ [ super_slot ctx sym ty ]

let build_struct_fields ctx ops nominal_sym embeds decls =
  let core_fields =
    List.fold_left
      (fun acc embed ->
        let base, levels, args = embedded_nominal ctx ops embed in
        match base.nominal_kind with
        | Struct base_fields ->
            List.fold_left
              (fun acc (f : field) ->
                let f =
                  {
                    f with
                    field_binder =
                      {
                        f.field_binder with
                        ty = subst_base ctx base levels args f.field_binder.ty;
                      };
                    field_default =
                      Option.map (subst_base ctx base levels args) f.field_default;
                  }
                in
                merge_field ctx acc f)
              acc base_fields
        | _ ->
            fail embed.Resolved_ast.span
              "a struct may only embed another nominal struct")
      [] embeds
  in
  (* Base fields are in scope for the types/defaults of the fields declared
     after the embed, exactly as the renamer resolved them. *)
  let ctx =
    List.fold_left
      (fun ctx (f : field) -> Elab_context.bind ctx f.field_binder)
      ctx core_fields
  in
  let core_fields, _ =
    List.fold_left
      (fun (acc, ctx) (fd : Resolved_ast.r_field_decl) ->
        let sym =
          require_companion ctx nominal_sym fd.Resolved_ast.field_name
            fd.Resolved_ast.field_span
        in
        let prior_defaults =
          List.filter_map
            (fun (pf : field) ->
              Option.map (fun d -> (pf.field_binder.var, d)) pf.field_default)
            acc
        in
        let field, ctx_next =
          build_named_field ~prior_defaults ops ctx ~field_sym:sym ~f:fd
        in
        (merge_field ctx acc field, ctx_next))
      (core_fields, ctx) decls
  in
  core_fields

(* Trait superclass slots: one dictionary field per normalized super head.
   [..Super] flattens transitively and diamonds collapse on the contract head. *)
let build_trait_fields ctx ops nominal_sym embeds decls =
  let add_base acc embed =
    let base, levels, args = embedded_nominal ctx ops embed in
    match base.nominal_kind with
    | Trait base_fields ->
        let base_ty = subst_base ctx base levels args (instance ctx base) in
        let acc = add_super ctx acc base.nominal_sym base_ty in
        List.fold_left
          (fun acc (f : field) ->
            if is_super_field f then
              let ty = subst_base ctx base levels args f.field_binder.ty in
              let sym =
                match Elab_context.whnf ctx ty with
                | CTyCon (sym, _, _) -> sym
                | _ -> base.nominal_sym
              in
              add_super ctx acc sym ty
            else acc)
          acc base_fields
    | _ ->
        fail embed.Resolved_ast.span
          "a trait may only embed another nominal trait"
  in
  let core_fields = List.fold_left add_base [] embeds in
  (* Super slots are ordinary dictionary fields for the defaults that follow. *)
  let ctx =
    List.fold_left
      (fun ctx (f : field) -> Elab_context.bind ctx f.field_binder)
      ctx core_fields
  in
  let core_fields, _ =
    List.fold_left
      (fun (acc, ctx) (fd : Resolved_ast.r_field_decl) ->
        let sym =
          require_companion ctx nominal_sym fd.Resolved_ast.field_name
            fd.Resolved_ast.field_span
        in
        let field, ctx_next = build_named_field ops ctx ~field_sym:sym ~f:fd in
        let acc =
          match find_field_index acc fd.Resolved_ast.field_name with
          | Some i ->
              let old = List.nth acc i in
              if not (same_term ctx old.field_binder.ty field.field_binder.ty) then
                fail fd.Resolved_ast.field_span
                  (Printf.sprintf "duplicate trait member '%s' has a different type"
                     fd.Resolved_ast.field_name);
              List.mapi (fun j x -> if j = i then field else x) acc
          | None -> acc @ [ field ]
        in
        (acc, ctx_next))
      (core_fields, ctx) decls
  in
  core_fields

let build_effect_ops ctx ops (n : nominal) embeds fields =
  if embeds <> [] then fail n.nominal_span "an effect cannot embed a base";
  List.fold_left
    (fun acc (fd : Resolved_ast.r_field_decl) ->
      if fd.Resolved_ast.field_qty = `Zero then
        fail fd.Resolved_ast.field_span "an effect operation cannot be erased";
      if Option.is_some fd.Resolved_ast.field_default then
        fail fd.Resolved_ast.field_span "an effect operation cannot have a default";
      let sym =
        require_companion ctx n.nominal_sym fd.Resolved_ast.field_name
          fd.Resolved_ast.field_span
      in
      let _, _, ty = elaborate_field_type ops ctx fd in
      let ty = ensure_no_meta ctx fd.Resolved_ast.field_span ty in
      (match Elab_context.whnf ctx ty with
      | CPi _ -> ()
      | _ ->
          fail fd.Resolved_ast.field_span
            "an effect operation must have a function type");
      acc @ [ { op_sym = sym; op_ty = ty } ])
    [] fields

(* ------------------------------------------------------------------ *)
(* Enums and constructors                                             *)
(* ------------------------------------------------------------------ *)

(* Recover the symbols the renamer created for inline-record fields.  It does
   not retain them in [r_field_decl], but later field types/defaults mention
   the same symbols; matching by name (inside this declaration's module)
   recovers exactly those IDs. *)
let inline_field_symbols (d : Resolved_ast.resolved_def)
    (fields : Resolved_ast.r_field_decl list) =
  let fields = Array.of_list fields in
  let n = Array.length fields in
  let syms = Array.make n None in
  for i = n - 1 downto 0 do
    let fd = fields.(i) in
    let name = fd.Resolved_ast.field_name in
    let found = ref None in
    let look s =
      if !found = None
        && s.Symbol.orig_name = name
        && s.Symbol.ns = Symbol.Ns_def
        && s.Symbol.module_path = d.Resolved_ast.sym.Symbol.module_path
      then found := Some s
    in
    for j = i + 1 to n - 1 do
      iter_field look fields.(j)
    done;
    syms.(i) <-
      Some
        (match !found with
        | Some s -> s
        | None ->
            Symbol.fresh ~module_path:d.Resolved_ast.sym.Symbol.module_path
              ~ns:Symbol.Ns_def name)
  done;
  Array.to_list syms
  |> List.map (function Some sym -> sym | None -> assert false)

let free_constructor_vars nominal_params inline_syms exprs =
  let refs = ordered_refs exprs in
  unique_vars
    (List.filter
       (fun (s : Symbol.t) ->
         s.Symbol.ns = Symbol.Ns_type_var
         && not (nominal_mem nominal_params s)
         && not (List.exists (Symbol.equal s) inline_syms))
       refs)

let build_positional_payload ctx ops exprs =
  List.fold_left
    (fun (acc, ctx) expr ->
      let ty = ops.Elab_context.typ ctx expr in
      let b = Elab_context.fresh ctx ~qty:QOmega ~info:BExplicit "arg" ty in
      (acc @ [ b ], Elab_context.bind ctx b))
    ([], ctx) exprs

let build_inline_payload ctx ops (d : Resolved_ast.resolved_def) fields =
  let syms = inline_field_symbols d fields in
  let ctx, acc =
    List.fold_left2
      (fun (ctx, acc) sym (fd : Resolved_ast.r_field_decl) ->
        if fd.Resolved_ast.field_qty = `Zero then
          fail fd.Resolved_ast.field_span
            "an inline-record constructor field cannot be erased";
        let field, ctx = build_named_field ops ctx ~field_sym:sym ~f:fd
        in
        (ctx, field :: acc))
      (ctx, []) syms fields
  in
  List.rev acc, ctx

let build_constructor ~auto_map ctx ops (n : nominal)
    (d : Resolved_ast.resolved_def) (ctor : Resolved_ast.r_enum_ctor) =
  let payload_exprs =
    match ctor.Resolved_ast.payload with
    (* The resolver stores constructor positional payloads in application
       order reversed; elaboration consumes them left-to-right. *)
    | `Positional exprs -> List.rev exprs
    | `InlineRecord fields ->
        List.concat_map
          (fun (fd : Resolved_ast.r_field_decl) ->
            let implicits =
              List.filter_map
                (fun (b : Resolved_ast.r_binder) -> b.Resolved_ast.ty_opt)
                fd.Resolved_ast.field_implicits
            in
            fd.Resolved_ast.field_ty
            :: List.filter_map (fun x -> x) [ fd.Resolved_ast.field_default ]
            @ implicits)
          fields
  in
  let ret_exprs =
    match ctor.Resolved_ast.ret_ty_opt with Some e -> [ e ] | None -> []
  in
  let inline_syms =
    match ctor.Resolved_ast.payload with
    | `InlineRecord fields -> inline_field_symbols d fields
    | `Positional _ -> []
  in
  let free =
    free_constructor_vars n.nominal_params inline_syms
      (payload_exprs @ ret_exprs)
  in
  let implicits =
    List.map
      (fun (sym : Symbol.t) ->
        match Symbol.Map.find_opt sym auto_map with
        | Some b -> b
        | None ->
            {
              var = sym;
              qty = QZero;
              info = BImplicit;
              ty = fresh_kind ctx ctor.Resolved_ast.ctor_span;
            })
      free
  in
  let ctx = List.fold_left Elab_context.bind ctx implicits in
  let ctor_args, ctor_record, ctx_payload =
    match ctor.Resolved_ast.payload with
    | `Positional exprs ->
        let args, ctx = build_positional_payload ctx ops (List.rev exprs) in
        args, None, ctx
    | `InlineRecord fields ->
        let fields, ctx = build_inline_payload ctx ops d fields in
        List.map (fun field -> field.field_binder) fields, Some fields, ctx
  in
  let ret =
    match ctor.Resolved_ast.ret_ty_opt with
    | Some expr -> ops.Elab_context.typ ctx_payload expr
    | None -> instance ctx n
  in
  let rec peel erased runtime ret =
    match Elab_context.whnf ctx ret with
    | CPi (b, eff, result) ->
        if not (is_empty_row eff) then
          fail ctor.Resolved_ast.ctor_span "an enum constructor cannot perform effects";
        if b.qty = QZero then peel (b :: erased) runtime result
        else peel erased (b :: runtime) result
    | result -> List.rev erased, List.rev runtime, result
  in
  let annotated_indices, annotated_payload, ret = peel [] [] ret in
  let implicits = implicits @ annotated_indices in
  let ctor_args = match ctor_record, annotated_payload with
    | Some _, _ :: _ -> fail ctor.Resolved_ast.ctor_span "an inline-record constructor cannot add positional fields"
    | _ -> ctor_args @ annotated_payload
  in
  (match Elab_context.whnf ctx ret with
  | CTyCon (sym, _, _) when Symbol.equal sym n.nominal_sym -> ()
  | _ ->
      fail ctor.Resolved_ast.ctor_span
        "a constructor return type must be the declared nominal type");
  (* An inferred level argument of the return head is polymorphic over the
     nominal's own level parameter; the constructor telescope cannot carry a
     Level index (those are level arguments, not terms), so bind it to the
     nominal telescope and let [ctor_view] instantiate it per use. *)
  let ret, level_subst =
    match Elab_context.whnf ctx ret with
    | CTyCon (sym, lvls, _) when Symbol.equal sym n.nominal_sym ->
        let lparams, _ =
          List.partition (is_level_binder ctx) n.nominal_params
        in
        if List.length lparams <> List.length lvls then (ret, [])
        else
          let level_subst =
            List.filter_map
              (fun ((b : binder), lvl) ->
                match lvl with
                | LVar v -> (
                    match Hashtbl.find_opt ctx.Elab_context.u.Unify.levels v with
                    | Some lm when lm.Unify.lv_sol = None -> Some (v, LVar b.var)
                    | _ -> None)
                | LConst _ | LSucc _ | LMax _ -> None)
              (List.combine lparams lvls)
          in
          let ret =
            List.fold_left
              (fun tm (v, repl) ->
                Core_lint.map_levels_tm
                  (fun lv -> Core_term.level_subst v repl lv) tm)
              ret level_subst
          in
          (ret, level_subst)
    | _ -> (ret, [])
  in
  (* Implicit arguments of the return type (e.g. `Refl : Equal x x` leaves
     `Equal`'s implicit universe/type parameters to inference) become
     constructor index binders rather than escaping as metavariables. *)
  let terms =
    List.map (Unify.zonk ctx.Elab_context.u)
      (List.map (fun (b : binder) -> b.ty) implicits
       @ List.map (fun (b : binder) -> b.ty) ctor_args
       @ [ ret ])
  in
  let seen = Hashtbl.create 8 in
  let metas = ref [] in
  let note v =
    if Unify.is_meta ctx.Elab_context.u v
       && not (Hashtbl.mem seen v.Symbol.id)
    then
      match Unify.meta_of ctx.Elab_context.u v with
      | Some { m_sol = None; _ } ->
          Hashtbl.add seen v.Symbol.id ();
          metas := v :: !metas
      | _ -> ()
  in
  List.iter (fun tm -> Unify.iter_tm (fun t -> match t with CVar v -> note v | _ -> ()) tm) terms;
  let metas = List.rev !metas in
  let derived =
    List.map
      (fun sym ->
        let kind =
          match Unify.kind_of_meta ctx.Elab_context.u sym with
          | Some k -> Unify.zonk ctx.Elab_context.u k
          | None ->
              CSort (SType (Unify.fresh_level ctx.Elab_context.u ctor.Resolved_ast.ctor_span))
        in
        { var = fresh_field_var ctx "index"; qty = QZero; info = BImplicit; ty = kind })
      metas
  in
  let substs = List.map2 (fun m (b : binder) -> (m, CVar b.var)) metas derived in
  let rewrite tm =
    let tm = Unify.zonk ctx.Elab_context.u tm in
    let tm = List.fold_left (fun t (v, r) -> Core_term.subst v r t) tm substs in
    List.fold_left
      (fun t (v, repl) ->
        Core_lint.map_levels_tm (fun lv -> Core_term.level_subst v repl lv) t)
      tm level_subst
  in
  let implicits =
    List.map (fun (b : binder) -> { b with ty = rewrite b.ty }) implicits
    @ List.map (fun (b : binder) -> { b with ty = rewrite b.ty }) derived
  in
  let ctor_args =
    List.map (fun (b : binder) -> { b with ty = rewrite b.ty }) ctor_args
  in
  let ctor_record = Option.map (fun fields ->
    List.map2 (fun field binder ->
      { field with field_binder = binder; field_default = Option.map rewrite field.field_default })
      fields ctor_args) ctor_record in
  let ret = rewrite ret in
  let free = List.fold_left (fun set (b : binder) ->
    Symbol.Set.union set (Core_term.free_vars (Unify.zonk ctx.Elab_context.u b.ty)))
    (Core_term.free_vars (Unify.zonk ctx.Elab_context.u ret)) (implicits @ ctor_args) in
  let _, inherited = List.fold_right (fun (b : binder) (required, acc) ->
    if Symbol.Set.mem b.var required && not (is_level_binder ctx b)
       && not (List.exists (fun x -> Symbol.equal x.var b.var) implicits) then
      Symbol.Set.union required (Core_term.free_vars b.ty),
      { b with qty = QZero; info = BImplicit } :: acc
    else required, acc) n.nominal_params (free, []) in
  let implicits = order_telescope ctor.Resolved_ast.ctor_span (inherited @ implicits) in
  List.iter
    (fun (b : binder) ->
      ignore (ensure_no_meta ctx ctor.Resolved_ast.ctor_span b.ty))
    (implicits @ ctor_args);
  ignore (ensure_no_meta ctx ctor.Resolved_ast.ctor_span ret);
  {
    ctor_sym = ctor.Resolved_ast.ctor_sym;
    ctor_implicits = implicits;
    ctor_args;
    ctor_record;
    ctor_ret = ret;
  }

(* ------------------------------------------------------------------ *)
(* Classification                                                     *)
(* ------------------------------------------------------------------ *)

(* The driver filters a nominal's auto-implicits down to the symbols that its
   source signature mentions before building [ty].  The original definition
   still records every auto-implicit (including constructor-local indices), so
   detect the prefix by symbol identity rather than by count. *)
let signature_autos ctx (d : Resolved_ast.resolved_def) ty =
  let auto_syms =
    List.map (fun (b : Resolved_ast.r_binder) -> b.Resolved_ast.sym)
      d.Resolved_ast.auto_implicits
  in
  let is_auto sym = List.exists (Symbol.equal sym) auto_syms in
  let rec go acc tm =
    match Elab_context.whnf ctx tm with
    | CPi (b, _, rest) when is_auto b.var -> go (b :: acc) rest
    | _ -> (List.rev acc, tm)
  in
  go [] ty

let auto_map_of autos =
  List.fold_left
    (fun m (b : binder) -> Symbol.Map.add b.var b m)
    Symbol.Map.empty autos

let nominal_shape ctx d ty =
  let autos, rest = signature_autos ctx d ty in
  let auto_map = auto_map_of autos in
  let sig_binders, sort = peel_signature ctx rest in
  let patterns =
    match d.Resolved_ast.kind with
    | Resolved_ast.RDef_let (params, _) -> params
    | _ -> []
  in
  let params, sort =
    build_parameters ctx d.Resolved_ast.span patterns (autos @ sig_binders) sort
  in
  (auto_map, params, sort)

let classify ops ctx (d : Resolved_ast.resolved_def) (signature : tm option) =
  if not (is_nominal d) then None
  else
    match signature with
    | None ->
        fail d.Resolved_ast.span
          "a nominal declaration requires an elaborated type signature"
    | Some ty ->
        let auto_map, params, sort = nominal_shape ctx d ty in
        (match sort with
        | SEffects | SLevel ->
            fail d.Resolved_ast.span
              "a nominal type cannot live at sort Effects or Level"
        | SType _ | STrait _ | SEffect -> ());
        let ctx = List.fold_left Elab_context.bind ctx params in
        let nominal_sym = d.Resolved_ast.sym in
        let provisional =
          { nominal_sym; nominal_params = params; nominal_sort = sort;
            nominal_kind = Abstract; nominal_opaque = false;
            nominal_span = d.Resolved_ast.span }
        in
        let intrinsic_of_def d =
          match List.find_opt (fun (a : Resolved_ast.r_attr) -> a.r_attr_name = "intrinsic") d.Resolved_ast.attrs with
          | Some { r_attr_args = [ { desc = RLit (Literal.LString s); _ } ]; _ } -> Intrinsic_id.of_string s
          | _ -> (match d.Resolved_ast.kind with RDef_intrinsic s -> Intrinsic_id.of_string s | _ -> None)
        in
        let nominal_kind =
          match d.Resolved_ast.kind with
          | Resolved_ast.RDef_intrinsic _
            when intrinsic_of_def d = Some Intrinsic_id.Ty_void ->
              Enum []
          | Resolved_ast.RDef_intrinsic _ | Resolved_ast.RDef_extern _ -> (
              match sort with STrait _ -> Trait [] | _ -> Abstract)
          | Resolved_ast.RDef_let (_, Resolved_ast.RRhs_enum ctors) ->
              Enum
                (List.map
                   (fun ctor ->
                     build_constructor ~auto_map ctx ops provisional d ctor)
                   ctors)
          | Resolved_ast.RDef_let
              (_, Resolved_ast.RRhs_expr
                { desc = RBrace (RBrace_type_decl { embeds; fields }); _ }) -> (
              match sort with
              | SType _ ->
                  Struct (build_struct_fields ctx ops nominal_sym embeds fields)
              | STrait _ ->
                  Trait (build_trait_fields ctx ops nominal_sym embeds fields)
              | SEffect ->
                  Effect (build_effect_ops ctx ops provisional embeds fields)
              | SEffects | SLevel ->
                  fail d.Resolved_ast.span "invalid nominal sort")
          | _ -> fail d.Resolved_ast.span "not a nominal declaration"
        in
        let nominal =
          {
            nominal_sym;
            nominal_params = params;
            nominal_sort = sort;
            nominal_kind;
            nominal_opaque = (d.Resolved_ast.vis = Resolved_ast.Vis_pub_opaque);
            nominal_span = d.Resolved_ast.span;
          }
        in
        (* Every type that reaches the kernel must be free of metavariables. *)
        List.iter
          (fun (b : binder) ->
            ignore (ensure_no_meta ctx d.Resolved_ast.span b.ty))
          nominal.nominal_params;
        Some nominal

(* ------------------------------------------------------------------ *)
(* Generated member definitions                                       *)
(* ------------------------------------------------------------------ *)

let append_row span (a : eff_row) (b : eff_row) =
  let items =
    List.fold_left
      (fun acc item ->
        if List.exists (fun x -> x = item) acc then acc else acc @ [ item ])
      a.eff_items b.eff_items
  in
  let tail =
    match (a.eff_tail, b.eff_tail) with
    | None, None -> None
    | Some x, None | None, Some x -> Some x
    | Some x, Some y when Symbol.equal x y -> Some x
    | Some _, Some _ ->
        fail span "an effect wrapper has two different open rows"
  in
  { eff_items = items; eff_tail = tail }

(* Put an effect instance on the last arrow of an operation's declared type. *)
let rec effectful_arrow span (row : eff_row) tm =
  match tm with
  | CPi (b, eff, ret) -> (
      match ret with
      | CPi _ -> CPi (b, eff, effectful_arrow span row ret)
      | _ -> CPi (b, append_row span eff row, ret))
  | _ -> fail span "an effect operation must have a function type"

(* A companion operation/method quantifies the nominal type parameters; calls
   such as `State.get ()` or `Eq.eq x y` infer them, so never leave them
   explicit in the generated wrapper. *)
let wrapper_param (b : binder) =
  if b.info = BExplicit then { b with info = BImplicit } else b

let effect_wrapper ctx (n : nominal) (op : operation) index =
  let levels, _ = List.partition (is_level_binder ctx) n.nominal_params in
  if levels <> [] then
    fail n.nominal_span
      "an effect with level parameters cannot be performed by CPerform";
  let row =
    { eff_items = [ CTyCon (n.nominal_sym, [], instance_term_args ctx n) ];
      eff_tail = None }
  in
  let ty = effectful_arrow n.nominal_span row op.op_ty in
  let params = List.map wrapper_param n.nominal_params in
  let def_ty =
    List.fold_right
      (fun (b : binder) ret -> CPi (b, Core_ir.empty_row, ret))
      params ty
  in
  let rec peel acc tm =
    match tm with
    | CPi (b, _, ret) -> peel (b :: acc) ret
    | _ -> List.rev acc
  in
  let binders = peel [] ty in
  let args = List.map (fun (b : binder) -> CVar b.var) binders in
  let perform =
    CPerform
      {
        eff_sym = n.nominal_sym;
        eff_args = instance_term_args ctx n;
        op_idx = index;
        args;
      }
  in
  let body =
    List.fold_right (fun (b : binder) body -> CLam (b, body)) binders perform
  in
  let body =
    List.fold_right (fun (b : binder) body -> CLam (b, body)) params body
  in
  {
    def_sym = op.op_sym;
    def_ty;
    def_body = Some body;
    def_eff = Core_ir.empty_row;
    def_transparent = true;
    def_is_value = false;
    def_intrinsic = None;
    def_span = n.nominal_span;
  }

let trait_wrapper ctx (n : nominal) fields index (f : field) field_sym =
  let levels, _ = List.partition (is_level_binder ctx) n.nominal_params in
  if levels <> [] then
    fail n.nominal_span
      "a trait with level parameters has no first-class method wrapper";
  let dict_ty = instance ctx n in
  let dict =
    Elab_context.fresh ctx ~qty:QOmega ~info:BDict "dict" dict_ty
  in
  let target = CVar dict.var in
  let prior =
    List.filteri (fun j _ -> j < index) fields
    |> List.mapi (fun j (f : field) -> (j, f))
  in
  let ty =
    List.fold_left
      (fun t (j, (pf : field)) ->
        Core_term.subst pf.field_binder.var
          (CProj { target; struct_sym = n.nominal_sym; field_idx = j })
          t)
      f.field_binder.ty prior
  in
  let ty = ensure_no_meta ctx n.nominal_span ty in
  let params = List.map wrapper_param n.nominal_params in
  let def_ty =
    List.fold_right
      (fun (b : binder) ret -> CPi (b, Core_ir.empty_row, ret))
      params (CPi (dict, Core_ir.empty_row, ty))
  in
  let body = CProj { target; struct_sym = n.nominal_sym; field_idx = index } in
  let body = CLam (dict, body) in
  let body =
    List.fold_right (fun (b : binder) body -> CLam (b, body)) params body
  in
  {
    def_sym = field_sym;
    def_ty;
    def_body = Some body;
    def_eff = Core_ir.empty_row;
    def_transparent = true;
    def_is_value = false;
    def_intrinsic = None;
    def_span = n.nominal_span;
  }

let register_members ctx (n : nominal) =
  match n.nominal_kind with
  | Abstract | Struct _ -> []
  | Enum _ -> []
  | Effect ops ->
      List.mapi (fun i op -> effect_wrapper ctx n op i) ops
  | Trait fields ->
      List.fold_left
        (fun acc (f : field) ->
          match f.field_sym with
          | None -> acc
          | Some sym ->
              let index =
                match find_field_index fields f.field_name with
                | Some i -> i
                | None -> assert false
              in
              trait_wrapper ctx n fields index f sym :: acc)
        [] fields
      |> List.rev

(* ------------------------------------------------------------------ *)
(* Helpers for expression elaboration                                 *)
(* ------------------------------------------------------------------ *)

(* Inline-record constructors are represented as one runtime argument per
   field, in declaration order.  Return their (name, binder, index) view when
   [ctor] uses one, and [None] for an ordinary positional payload. *)
let inline_record_fields (n : nominal) (ctor : Symbol.t) =
  match n.nominal_kind with
  | Enum ctors -> (
      match List.find_opt (fun (c : constructor) -> Symbol.equal c.ctor_sym ctor) ctors with
      | None -> None
      | Some c ->
          Option.map (List.mapi (fun idx field -> field.field_name, field.field_binder, idx))
            c.ctor_record)
  | _ -> None

let field_index (n : nominal) name =
  match n.nominal_kind with
  | Struct fields | Trait fields -> find_field_index fields name
  | Enum _ | Effect _ | Abstract -> None

let super_fields (n : nominal) =
  match n.nominal_kind with
  | Trait fields -> List.filter is_super_field fields
  | _ -> []
