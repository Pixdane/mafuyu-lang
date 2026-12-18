(* Layer 2 §3.4 / §4.2: trait registration, dictionary construction and
   dependent struct literals / updates.

   This slice owns no version of the bidirectional checker, unifier or trait
   solver: every judgement goes through [Elab_context.ops].  No standard
   library name is mentioned.  Sealed traits are recognised by [Intrinsic_id.t],
   superclass slots by a nominal trait application in field position, and
   erased refinements are reproved through [Decide.prove]. *)

open Core_ir

type ctx = Elab_context.t

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

let fail _ctx span fmt =
  Printf.ksprintf (fun message -> Elab_context.error span message) fmt

let env ctx = Elab_context.env ctx

let fresh_local ctx hint =
  Symbol.fresh ~module_path:(Core_env.path (env ctx)) ~ns:Symbol.Ns_local hint

(* Parent owns effect-row-aware [Core_term.subst]; use the shared kernel
   substitution rather than a private copy. *)
let apply_all (subst : Pattern_elab.subst) tm =
  List.fold_left (fun acc (var, repl) -> Core_term.subst var repl acc) tm subst

let rec spine acc tm =
  match tm with CApp (f, _, a) -> spine (a :: acc) f | _ -> (tm, acc)

let decompose ctx span tm =
  match Elab_context.whnf ctx tm with
  | CTyCon (sym, levels, args) -> (sym, levels, args)
  | tm -> (
      let head, extra = spine [] tm in
      match head with
      | CTyCon (sym, levels, args) -> (sym, levels, args @ extra)
      | _ -> fail ctx span "expected a nominal type")

let level_param ctx (b : binder) =
  match Elab_context.whnf ctx b.ty with CSort SLevel -> true | _ -> false

let runtime_params ctx (n : nominal) =
  List.filter (fun b -> not (level_param ctx b)) n.nominal_params

let param_subst ctx span (n : nominal) args =
  let params = runtime_params ctx n in
  if List.length params <> List.length args then
    fail ctx span "nominal %s expects %d parameter(s), got %d"
      (Symbol.qualified n.nominal_sym) (List.length params) (List.length args);
  List.map2 (fun (b : binder) arg -> (b.var, arg)) params args

let field_index fields name =
  let rec go i = function
    | [] -> None
    | (f : field) :: fs -> if f.field_name = name then Some i else go (i + 1) fs
  in
  go 0 fields

let field_by_index fields idx = List.nth fields idx

let combine_effects ctx span a b =
  if is_empty_row a then b
  else if is_empty_row b then a
  else Elab_context.join ctx span a b

let free_vars = Core_term.free_vars

let rec is_decide_term ctx tm =
  match tm with
  | CIntrinsic (Intrinsic_id.Proof_decide, _, _) -> true
  | CApp (f, _, _) -> is_decide_term ctx f
  | CGlobal (sym, _) -> (
      match Core_env.find_def (env ctx) sym with
      | Some d -> d.def_intrinsic = Some Intrinsic_id.Proof_decide
      | None -> false)
  | _ -> false

let reprove ctx span goal =
  let locals, assumptions = Elab_context.decide_context ctx in
  match Decide.prove (env ctx) ~locals ~assumptions ~goal:(Elab_context.resolve ctx goal) with
  | Some witness -> witness
  | None ->
      fail ctx span
        "cannot re-establish the erased refinement field after substitution"

(* ------------------------------------------------------------------ *)
(* Impl heads                                                          *)
(* ------------------------------------------------------------------ *)

let core_qty = function `Zero -> QZero | `Omega -> QOmega

let binder_info = function
  | Resolved_ast.Licit_explicit -> BExplicit
  | Resolved_ast.Licit_implicit_zero -> BImplicit
  | Resolved_ast.Licit_dict -> BDict

let quantifier_binder ops (ctx : Elab_context.t) span (b : Resolved_ast.r_binder) =
  let ty =
    match b.ty_opt with
    | Some ty -> ops.Elab_context.typ ctx ty
    | None ->
        (* Auto-implicits have no source annotation.  The kind is a meta the
           use sites solve; an unconstrained one defaults to Type 0. *)
        let level = Unify.fresh_level ctx.u span in
        Unify.fresh ctx.u span ~kind:(CSort (SType level))
  in
  { var = b.sym; qty = core_qty b.qty; info = binder_info b.licit; ty }

let rec peel_constraints ops ctx head premises =
  match head.Resolved_ast.desc with
  | RPi (b, _, body) ->
      if b.licit <> Resolved_ast.Licit_dict then
        fail ctx b.span
          "an impl head may only carry dictionary premises before the trait application";
      let ty =
        match b.ty_opt with
        | Some ty -> ops.Elab_context.typ ctx ty
        | None -> fail ctx b.span "a dictionary premise must have a trait type"
      in
      (match Elab_context.whnf ctx ty with
      | CTyCon (sym, _, _) -> (
          match Core_env.find_nominal (env ctx) sym with
          | Some { nominal_kind = Trait _; _ } -> ()
          | _ ->
              fail ctx b.span
                "a dictionary premise must be a trait application, got %s"
                (Symbol.qualified sym))
      | _ -> fail ctx b.span "a dictionary premise must be a trait application");
      let dict = { var = b.sym; qty = QOmega; info = BDict; ty } in
      let ctx = Elab_context.bind ctx dict in
      peel_constraints ops ctx body ((dict, ty) :: premises)
  | _ -> (ctx, head, List.rev premises)

let close_quantifier (ctx : Elab_context.t) span (b : binder) =
  let ty = Unify.zonk ctx.u b.ty in
  match ty with
  | CVar v when Unify.is_meta ctx.u v -> (
      match Unify.meta_of ctx.u v with
      | Some meta ->
          meta.m_sol <- Some (CSort (SType (LConst 0)));
          { b with ty = CSort (SType (LConst 0)) }
      | None -> fail ctx span "cannot infer the kind of impl parameter %s"
                  (Symbol.qualified b.var))
  | _ ->
      if Unify.has_unsolved_in ctx.u ty then
        fail ctx span "cannot infer the kind of impl parameter %s; add an annotation"
          (Symbol.qualified b.var);
      { b with ty }

let closed_instance_term (ctx : Elab_context.t) span tm =
  let tm = Unify.zonk ctx.u tm in
  if Unify.has_unsolved_in ctx.u tm then
    fail ctx span "cannot infer the impl head unambiguously; add an @Type annotation";
  tm

(* ------------------------------------------------------------------ *)
(* Dictionary members                                                  *)
(* ------------------------------------------------------------------ *)

(* Member clauses are compiled as one multi-clause function value. *)
let dictionary_member ops ctx ty clauses =
  let arms =
    List.map
      (fun (pats, guard, body, mspan) ->
        {
          Resolved_ast.pat_alts = [ pats ];
          guard;
          rhs = body;
          arm_span = mspan;
        })
      clauses
  in
  ops.Elab_context.lambda ctx [] (Resolved_ast.RRhs_clauses arms) ty

(* Sibling field references inside dictionary members and defaults are resolved
   by inlining.  A cycle is the recursive-dictionary case, which Core_ir cannot
   express without CLetRec sharing; reject it rather than emit an unbound
   variable. *)
let resolve_sibling_terms ctx span fields raw =
  let n = List.length fields in
  let vars = Array.of_list (List.map (fun (f : field) -> f.field_binder.var) fields) in
  let raw = Array.of_list raw in
  let state = Array.make n `Unvisited in
  let rec resolve i =
    match state.(i) with
    | `Done term -> term
    | `Visiting ->
        fail ctx span
          "recursive dictionary field reference at %s: implement the field explicitly"
          (List.nth fields i).field_name
    | `Unvisited ->
        state.(i) <- `Visiting;
        let term = raw.(i) in
        let indices =
          Symbol.Set.fold
            (fun v acc ->
              let rec find j =
                if j >= n then acc
                else if Symbol.equal vars.(j) v then j :: acc
                else find (j + 1)
              in
              find 0)
            (free_vars term) []
        in
        let subst = List.map (fun j -> (vars.(j), resolve j)) indices in
        let term = apply_all subst term in
        state.(i) <- `Done term;
        term
  in
  Array.to_list (Array.mapi (fun i _ -> resolve i) raw)

(* ------------------------------------------------------------------ *)
(* Impl elaboration                                                    *)
(* ------------------------------------------------------------------ *)

let impl ops (ctx : Elab_context.t) (decl : Resolved_ast.resolved_impl) =
  let span = decl.Resolved_ast.impl_span in
  let ctx, quantifiers =
    List.fold_left
      (fun (ctx, binders) (rb : Resolved_ast.r_binder) ->
        let b = quantifier_binder ops ctx rb.span rb in
        (Elab_context.bind ctx b, binders @ [ b ]))
      (ctx, []) decl.Resolved_ast.impl_implicits
  in
  let ctx, head_expr, premises =
    peel_constraints ops ctx decl.Resolved_ast.impl_head []
  in
  let head_ty = ops.Elab_context.typ ctx head_expr in
  let trait_sym, _levels, head_args = decompose ctx span head_ty in
  let trait_nominal, trait_fields =
    match Core_env.find_nominal (env ctx) trait_sym with
    | Some ({ nominal_kind = Trait fields; _ } as n) -> (n, fields)
    | Some _ -> fail ctx span "%s is not a trait" (Symbol.qualified trait_sym)
    | None -> fail ctx span "unknown trait %s" (Symbol.qualified trait_sym)
  in
  let params = param_subst ctx span trait_nominal head_args in
  let members =
    List.fold_left
      (fun table (name, pats, guard, body, mspan) ->
        if field_index trait_fields name = None then
          fail ctx mspan "trait %s has no member %s"
            (Symbol.qualified trait_sym) name;
        let rec add acc = function
          | [] -> List.rev ((name, [ (pats, guard, body, mspan) ]) :: acc)
          | (n, clauses) :: rest when n = name ->
              List.rev_append acc ((n, clauses @ [ (pats, guard, body, mspan) ]) :: rest)
          | entry :: rest -> add (entry :: acc) rest
        in
        add [] table)
      [] decl.Resolved_ast.impl_members
  in
  (* Every sibling member name is in scope inside a member body. *)
  let param_terms = ctx.Elab_context.subst @ params in
  let member_ctx =
    List.fold_left
      (fun ctx (f : field) ->
        let ty = apply_all param_terms f.field_binder.ty in
        Elab_context.bind ctx { f.field_binder with ty })
      ctx trait_fields
  in
  let raw_terms =
    List.map
      (fun (f : field) ->
        let fty = apply_all param_terms f.field_binder.ty in
        match
          List.find_opt (fun (n, _) -> n = f.field_name) members
        with
        | Some (_, clauses) ->
            let term, eff = dictionary_member ops member_ctx fty clauses in
            let mspan = match List.rev clauses with (_, _, _, s) :: _ -> s | [] -> span in
            if f.field_binder.qty = QZero && not (is_empty_row eff) then
              fail ctx mspan "erased trait field %s must be effect-free"
                f.field_name;
            term
        | None -> (
            match f.field_default with
            | Some default -> apply_all param_terms default
            | None ->
                (* The nominal layer marks a `..Super` dictionary slot by
                   [field_sym = None]; named members always have one. *)
                if f.field_sym = None then Elab_context.solve member_ctx span fty
                else
                  fail ctx span "impl for %s is missing member %s"
                    (Symbol.qualified trait_sym) f.field_name))
      trait_fields
  in
  let terms = resolve_sibling_terms ctx span trait_fields raw_terms in
  let field_subst =
    List.map2
      (fun (f : field) term -> (f.field_binder.var, term))
      trait_fields terms
  in
  (* Reprove `= decide` erased refinements against the resolved fields. *)
  let terms =
    List.map2
      (fun (f : field) term ->
        match f.field_default with
        | Some default when is_decide_term ctx (apply_all param_terms default) ->
            let ty =
              apply_all (param_terms @ field_subst) f.field_binder.ty
            in
            if f.field_binder.qty = QZero then reprove ctx span ty else term
        | _ -> term)
      trait_fields terms
  in
  let dictionary = CStruct (trait_nominal.nominal_sym, head_args, terms) in
  let body =
    List.fold_right (fun (b : binder) body -> CLam (b, body))
      (List.map fst premises) dictionary
  in
  let body =
    List.fold_right (fun (b : binder) body -> CLam (b, body)) quantifiers body
  in
  let def_ty =
    List.fold_right (fun (b : binder) body -> CPi (b, empty_row, body))
      (List.map fst premises) head_ty
  in
  let def_ty =
    List.fold_right (fun (b : binder) body -> CPi (b, empty_row, body))
      quantifiers def_ty
  in
  let _ = Unify.finish_levels ctx.u in
  let quantifiers = List.map (close_quantifier ctx span) quantifiers in
  let head_ty = closed_instance_term ctx span head_ty in
  let prerequisites =
    List.map (fun (_, goal) -> closed_instance_term ctx span goal) premises
  in
  let def_sym =
    Symbol.fresh ~module_path:(Core_env.path (env ctx)) ~ns:Symbol.Ns_def
      ("impl:" ^ Symbol.qualified trait_sym)
  in
  (* Publish only after every dictionary field has been elaborated, so
     `..Super` solving and trait defaults never see this instance itself. *)
  Trait_db.add ctx.traits ctx.u
    {
      Trait_db.sym = def_sym;
      vars = quantifiers;
      prerequisites;
      head = head_ty;
      span;
    };
  {
    def_sym;
    def_ty = Unify.zonk ctx.u def_ty;
    def_body = Some (Unify.zonk ctx.u body);
    def_eff = empty_row;
    def_transparent = true;
    def_is_value = false;
    def_intrinsic = None;
    def_span = span;
  }

(* ------------------------------------------------------------------ *)
(* Trait registration                                                  *)
(* ------------------------------------------------------------------ *)

let attr_strings ctx (attrs : Resolved_ast.r_attr list) =
  List.filter_map
    (fun (a : Resolved_ast.r_attr) ->
      match a.r_attr_args with
      | [ { Resolved_ast.desc = RLit (Literal.LString s); _ } ] -> Some s
      | [] -> None
      | _ ->
          fail ctx a.r_attr_span
            "attribute %s expects exactly one string literal" a.r_attr_name)
    attrs

let parse_fundep ctx (n : nominal) (a : Resolved_ast.r_attr) =
  let text =
    match a.r_attr_args with
    | [ { Resolved_ast.desc = RLit (Literal.LString s); _ } ] -> s
    | _ ->
        fail ctx a.r_attr_span
          "fundep expects one string literal of the form \"a b -> c\""
  in
  let rec find_arrow i =
    if i + 1 >= String.length text then None
    else if text.[i] = '-' && text.[i + 1] = '>' then Some i
    else find_arrow (i + 1)
  in
  let at =
    match find_arrow 0 with
    | Some at -> at
    | None -> fail ctx a.r_attr_span "fundep expects the form \"input... -> output...\""
  in
  let split side =
    side
    |> String.map (fun c -> if c = ',' then ' ' else c)
    |> String.split_on_char ' '
    |> List.filter (fun s -> s <> "")
  in
  let index name =
    let rec go i = function
      | [] -> None
      | (b : binder) :: rest ->
          if b.var.Symbol.orig_name = name then Some i else go (i + 1) rest
    in
    match go 0 n.nominal_params with
    | Some i -> i
    | None ->
        fail ctx a.r_attr_span "fundep parameter %s is not declared by trait %s"
          name (Symbol.qualified n.nominal_sym)
  in
  let left = String.sub text 0 at in
  let right = String.sub text (at + 2) (String.length text - at - 2) in
  (List.map index (split left), List.map index (split right))

let fundeps ctx (n : nominal) (def : Resolved_ast.resolved_def) =
  List.filter_map
    (fun (a : Resolved_ast.r_attr) ->
      if a.r_attr_name = "fundep" then Some (parse_fundep ctx n a) else None)
    def.Resolved_ast.attrs

let sealed_tag ctx (def : Resolved_ast.resolved_def) =
  List.find_map
    (fun (a : Resolved_ast.r_attr) ->
      if a.r_attr_name <> "intrinsic" then None
      else
        match attr_strings ctx [ a ] with
        | [ name ] -> (
            match Intrinsic_id.of_string name with
            | Some
                ( ( Intrinsic_id.Trait_send | Intrinsic_id.Trait_has_field
                  | Intrinsic_id.Trait_typerep | Intrinsic_id.Trait_comptime_val )
                  as id ) ->
                Some id
            | _ -> None)
        | _ -> None)
    def.Resolved_ast.attrs

let register (ctx : Elab_context.t) (def : Resolved_ast.resolved_def) (n : Core_ir.nominal) =
  let is_trait =
    match n.nominal_sort with
    | STrait _ -> true
    | _ -> (match n.nominal_kind with Trait _ -> true | _ -> false)
  in
  if is_trait then begin
    Trait_db.register_trait ctx.traits n.nominal_sym (fundeps ctx n def);
    match sealed_tag ctx def with
    | Some id -> Trait_db.register_sealed ctx.traits n.nominal_sym id
    | None -> ()
  end

(* ------------------------------------------------------------------ *)
(* Record literals and updates                                         *)
(* ------------------------------------------------------------------ *)

let validate_provided ctx span form_name fields
    (provided : (string * Resolved_ast.r_expr) list) =
  let _ = span in
  let seen = Hashtbl.create 8 in
  List.iter
    (fun ((name, expr) : string * Resolved_ast.r_expr) ->
      let index =
        match field_index fields name with
        | Some index -> index
        | None -> fail ctx expr.Resolved_ast.span "%s has no field %s" form_name name
      in
      if Hashtbl.mem seen index then
        fail ctx expr.Resolved_ast.span "field %s is given more than once" name;
      Hashtbl.add seen index ())
    provided

(* Elaborate a struct literal.  Provided expressions are bound in source order
   first, then defaults in declaration order, and the struct is assembled in
   declaration order so Core_lint's dependent substitution stays exact. *)

let build_literal ops (ctx : Elab_context.t) span struct_sym indices (fields : field list)
    (provided : (string * Resolved_ast.r_expr) list) =
  let n = List.length fields in
  validate_provided ctx span "record literal" fields provided;
  let all_field_vars =
    List.fold_left
      (fun acc (f : field) -> Symbol.Set.add f.field_binder.var acc)
      Symbol.Set.empty fields
  in
  let provided_terms = Hashtbl.create 8 in
  let provided_lets = ref [] in
  let source_effects = ref empty_row in
  List.iter
    (fun ((name, expr) : string * Resolved_ast.r_expr) ->
      let index = Option.get (field_index fields name) in
      let f = field_by_index fields index in
      let declared_ty = apply_all ctx.Elab_context.subst f.field_binder.ty in
      let term, ty, eff =
        if Symbol.Set.is_empty (Symbol.Set.inter all_field_vars (free_vars declared_ty)) then
          let t, e = ops.Elab_context.check ctx expr declared_ty in
          (t, declared_ty, e)
        else ops.Elab_context.infer ctx expr
      in
      if f.field_binder.qty = QZero && not (is_empty_row eff) then
        fail ctx expr.Resolved_ast.span "erased field %s must be effect-free"
          f.field_name;
      source_effects := combine_effects ctx span !source_effects eff;
      let var = fresh_local ctx f.field_name in
      let b = { var; qty = f.field_binder.qty; info = BExplicit; ty } in
      Hashtbl.replace provided_terms index (b, term, not (is_empty_row eff));
      provided_lets := (b, term) :: !provided_lets)
    provided;
  let provided_lets = List.rev !provided_lets in
  let chosen = Array.make n None in
  let subst = ref [] in
  let default_lets = ref [] in
  let later_field_vars index =
    List.filteri (fun j _ -> j >= index) fields
    |> List.fold_left
         (fun acc (f : field) -> Symbol.Set.add f.field_binder.var acc)
         Symbol.Set.empty
  in
  (* A field value has to be materialised in the struct only when a later
     field's *type* mentions it (dependent substitution / `decide`).  Other
     fields are read from their CLet binder, which keeps them single-use. *)
  let needed_suffix = Array.make n Symbol.Set.empty in
  let acc = ref Symbol.Set.empty in
  for i = n - 1 downto 0 do
    needed_suffix.(i) <- !acc;
    acc :=
      Symbol.Set.union !acc
        (free_vars
           (apply_all ctx.Elab_context.subst (List.nth fields i).field_binder.ty))
  done;
  List.iteri
    (fun index (f : field) ->
      let fty = apply_all (ctx.Elab_context.subst @ !subst) f.field_binder.ty in
      let later = later_field_vars index in
      if not (Symbol.Set.is_empty (Symbol.Set.inter later (free_vars fty))) then
        fail ctx span "the type of struct field %s depends on a later field"
          f.field_name;
      match Hashtbl.find_opt provided_terms index with
      | Some (b, term, effectful) ->
          Elab_context.sub_ty ctx span b.ty fty;
          (* A runtime effect must stay single-evaluation through the CLet.
             Pure values are repeated in the struct so Core_lint's dependent
             substitution and `decide` see the value, not a binder. *)
          let value =
            if f.field_binder.qty = QOmega && effectful then CVar b.var
            else if Symbol.Set.mem f.field_binder.var needed_suffix.(index) then term
            else CVar b.var
          in
          chosen.(index) <- Some value;
          subst := !subst @ [ (f.field_binder.var, value) ]
      | None ->
          let raw =
            match f.field_default with
            | Some default -> apply_all (ctx.Elab_context.subst @ !subst) default
            | None ->
                fail ctx span "struct field %s is missing and has no default"
                  f.field_name
          in
          if not (Symbol.Set.is_empty (Symbol.Set.inter later (free_vars raw))) then
            fail ctx span "the default of struct field %s refers to a later field"
              f.field_name;
          let value = if is_decide_term ctx raw then reprove ctx span fty else raw in
          let var = fresh_local ctx f.field_name in
          let b = { var; qty = f.field_binder.qty; info = BExplicit; ty = fty } in
          let field_term =
            if Symbol.Set.mem f.field_binder.var needed_suffix.(index) then value
            else CVar var
          in
          default_lets := (b, value) :: !default_lets;
          chosen.(index) <- Some field_term;
          subst := !subst @ [ (f.field_binder.var, field_term) ])
    fields;
  let chosen =
    Array.to_list chosen
    |> List.mapi (fun i -> function
         | Some term -> term
         | None -> fail ctx span "internal error: field %d was not constructed" i)
  in
  let struct_term = CStruct (struct_sym, indices, chosen) in
  let body =
    List.fold_right
      (fun (b, value) body ->
        CLet { var = b.var; qty = b.qty; ty = b.ty; rhs = value; body })
      (List.rev !default_lets) struct_term
  in
  let term =
    List.fold_right
      (fun (b, rhs) body ->
        CLet { var = b.var; qty = b.qty; ty = b.ty; rhs; body })
      provided_lets body
  in
  (* Provided types are generated before the default binders; a type that
     mentions a later binder cannot be represented in the kernel. *)
  let bound = ref (Symbol.Map.fold (fun k _ acc -> Symbol.Set.add k acc) ctx.locals Symbol.Set.empty) in
  List.iter
    (fun (b : binder) ->
      let ty = Unify.zonk ctx.u b.ty in
      if Unify.has_unsolved_in ctx.u ty then
        fail ctx span "cannot infer the type of record binding %s"
          (Symbol.qualified b.var);
      let extra = Symbol.Set.diff (free_vars ty) !bound in
      if not (Symbol.Set.is_empty extra) then
        fail ctx span
          "the type of record binding %s depends on a later field; reorder the literal"
          (Symbol.qualified b.var);
      bound := Symbol.Set.add b.var !bound)
    (List.map (fun (b, _) -> b) provided_lets @ List.map fst !default_lets);
  (term, !source_effects)

let nominal_param_subst (n : nominal) args =
  let tparams =
    List.filter (fun (b : binder) -> b.ty <> CSort SLevel) n.nominal_params
  in
  if List.length tparams = List.length args then
    List.map2 (fun (b : binder) a -> (b.var, a)) tparams args
  else []

let check_record ops (ctx : Elab_context.t) (expr : Resolved_ast.r_expr) expected =
  let span = expr.Resolved_ast.span in
  match expr.Resolved_ast.desc with
  | RBrace (RBrace_type_decl _) -> None
  | RBrace (RBrace_record_lit { spreads; fields }) -> (
      match Elab_context.whnf ctx expected with
      | CTyCon (struct_sym, levels, args) -> (
          match Core_env.find_nominal (env ctx) struct_sym with
          | Some ({ nominal_kind = Struct decl_fields; _ } as nom) ->
              if spreads <> [] then
                fail ctx span
                  "record literal spreads (`..expr`) are not supported; give each field explicitly";
              let ctx = Elab_context.refine ctx (nominal_param_subst nom args) in
              let term, eff =
                build_literal ops ctx span struct_sym args decl_fields fields
              in
              ignore levels;
              Some (term, eff)
          | Some _ -> fail ctx span "record literal requires a nominal struct type"
          | None -> fail ctx span "unknown struct type %s" (Symbol.qualified struct_sym))
      | _ -> fail ctx span "record literal requires a nominal struct type")
  | RBrace RBrace_empty -> (
      match Elab_context.whnf ctx expected with
      | CTyCon (struct_sym, _levels, args) -> (
          match Core_env.find_nominal (env ctx) struct_sym with
          | Some ({ nominal_kind = Struct decl_fields; _ } as nom) ->
              let ctx = Elab_context.refine ctx (nominal_param_subst nom args) in
              let term, eff =
                build_literal ops ctx span struct_sym args decl_fields []
              in
              Some (term, eff)
          | _ -> None)
      | _ -> None)
  | RBrace (RBrace_record_upd { base; updates }) -> (
      match Elab_context.whnf ctx expected with
      | CTyCon (struct_sym, levels, args) -> (
          match Core_env.find_nominal (env ctx) struct_sym with
          | Some ({ nominal_kind = Struct decl_fields; _ } as nom) ->
              let ctx = Elab_context.refine ctx (nominal_param_subst nom args) in
              List.iter
                (fun ((path, e) : string list * Resolved_ast.r_expr) ->
                  match path with
                  | [ _ ] -> ()
                  | _ ->
                      fail ctx e.Resolved_ast.span
                        "nested record update paths are not supported; update the nested value explicitly")
                updates;
              let base_term, base_eff = ops.Elab_context.check ctx base expected in
              let base_var = fresh_local ctx "base" in
              let n = List.length decl_fields in
              let update_exprs = Hashtbl.create 8 in
              List.iter
                (fun ((path, e) : string list * Resolved_ast.r_expr) ->
                  match path with
                  | [ name ] -> (
                      match field_index decl_fields name with
                      | Some index ->
                          if Hashtbl.mem update_exprs index then
                            fail ctx e.Resolved_ast.span
                              "field %s is updated more than once" name;
                          Hashtbl.add update_exprs index e
                      | None ->
                          fail ctx e.Resolved_ast.span "struct has no field %s" name)
                  | _ -> ())
                updates;
              let all_field_vars =
                List.fold_left
                  (fun acc (f : field) -> Symbol.Set.add f.field_binder.var acc)
                  Symbol.Set.empty decl_fields
              in
              let update_binders = Hashtbl.create 8 in
              let update_lets = ref [] in
              let update_effects = ref empty_row in
              List.iter
                (fun ((path, e) : string list * Resolved_ast.r_expr) ->
                  match path with
                  | [ name ] ->
                      let index = Option.get (field_index decl_fields name) in
                      let f = field_by_index decl_fields index in
                      let declared_ty =
                        apply_all ctx.Elab_context.subst f.field_binder.ty
                      in
                      let term, ty, eff =
                        if
                          Symbol.Set.is_empty
                            (Symbol.Set.inter all_field_vars (free_vars declared_ty))
                        then
                          let t, ef = ops.Elab_context.check ctx e declared_ty in
                          (t, declared_ty, ef)
                        else ops.Elab_context.infer ctx e
                      in
                      if f.field_binder.qty = QZero && not (is_empty_row eff) then
                        fail ctx e.Resolved_ast.span
                          "erased field %s must be effect-free" f.field_name;
                      update_effects := combine_effects ctx span !update_effects eff;
                      let var = fresh_local ctx f.field_name in
                      let b = { var; qty = f.field_binder.qty; info = BExplicit; ty } in
                      Hashtbl.replace update_binders index
                        (b, term, not (is_empty_row eff));
                      update_lets := (b, term) :: !update_lets
                  | _ -> ())
                updates;
              let update_lets = List.rev !update_lets in
              let projection i =
                CProj
                  {
                    target = CVar base_var;
                    struct_sym = struct_sym;
                    field_idx = i;
                  }
              in
              let old_subst =
                ctx.Elab_context.subst
                @ List.mapi
                    (fun i (f : field) -> (f.field_binder.var, projection i))
                    decl_fields
              in
              let needed_suffix = Array.make n Symbol.Set.empty in
              let acc = ref Symbol.Set.empty in
              for i = n - 1 downto 0 do
                needed_suffix.(i) <- !acc;
                acc :=
                  Symbol.Set.union !acc
                    (free_vars
                       (apply_all ctx.Elab_context.subst
                          (List.nth decl_fields i).field_binder.ty))
              done;
              let chosen = Array.make n None in
              let new_subst = ref [] in
              List.iteri
                (fun index (f : field) ->
                  let new_ty =
                    apply_all
                      (ctx.Elab_context.subst @ !new_subst)
                      f.field_binder.ty
                  in
                  match Hashtbl.find_opt update_binders index with
                  | Some (b, term, effectful) ->
                      Elab_context.sub_ty ctx span b.ty new_ty;
                      let value =
                        if f.field_binder.qty = QOmega && effectful then
                          CVar b.var
                        else if
                          Symbol.Set.mem f.field_binder.var needed_suffix.(index)
                        then term
                        else CVar b.var
                      in
                      chosen.(index) <- Some value;
                      new_subst := !new_subst @ [ (f.field_binder.var, value) ]
                  | None ->
                      let projected = projection index in
                      let old_ty = apply_all old_subst f.field_binder.ty in
                      let value =
                        match f.field_default with
                        | Some default
                          when f.field_binder.qty = QZero
                               && is_decide_term ctx default ->
                            reprove ctx span new_ty
                        | _ ->
                            if not (Nbe.conv (env ctx) old_ty new_ty) then
                              fail ctx span
                                "record update changes the dependency of field %s; provide it explicitly"
                                f.field_name;
                            projected
                      in
                      chosen.(index) <- Some value;
                      new_subst :=
                        !new_subst @ [ (f.field_binder.var, value) ])
                decl_fields;
              let chosen =
                Array.to_list chosen
                |> List.mapi (fun i -> function
                     | Some term -> term
                     | None ->
                         fail ctx span
                           "internal error: updated field %d was not constructed" i)
              in
              let body =
                List.fold_right
                  (fun (b, rhs) body ->
                    CLet { var = b.var; qty = b.qty; ty = b.ty; rhs; body })
                  update_lets (CStruct (struct_sym, args, chosen))
              in
              let term =
                CLet
                  {
                    var = base_var;
                    qty = QOmega;
                    ty = expected;
                    rhs = base_term;
                    body;
                  }
              in
              ignore levels;
              Some (term, combine_effects ctx span base_eff !update_effects)
          | Some _ -> fail ctx span "record update requires a nominal struct type"
          | None -> fail ctx span "unknown struct type %s" (Symbol.qualified struct_sym))
      | _ -> fail ctx span "record update requires a nominal struct type")
  | _ -> None
