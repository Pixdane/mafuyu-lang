(* Layer 2 control-flow elaboration: pattern matches, `if`, handlers,
   `defer`, quasi-quotes, list literals and `let*` groups.

   Everything here goes through [Pattern_elab] for destructuration and through
   the shared [Elab_context] callbacks for subexpressions.  The module never
   inspects declarations: the environment is only read through [Core_env], and
   surface names (constructors, record fields, effect operations) are resolved
   against the nominal metadata already registered in it. *)

open Core_ir
open Resolved_ast
open Elab_context

module SSet = Symbol.Set

(* ------------------------------------------------------------------ *)
(* Small shared helpers                                               *)
(* ------------------------------------------------------------------ *)

let locals_scope ctx =
  Symbol.Map.fold (fun _ b acc -> b :: acc) ctx.locals []

let fresh_meta ctx span ty =
  Unify.fresh ctx.u ~scope:(locals_scope ctx) span ~kind:ty

let fresh_type ctx span =
  let level = Unify.fresh_level ctx.u span in
  Unify.fresh ctx.u ~scope:(locals_scope ctx) span
    ~kind:(CSort (SType level))

let bool_ty ctx span =
  CTyCon (Elab_context.lang ctx span Lang_item.Bool_type, [], [])

let string_ty ctx span = Elab_context.primitive ctx span Intrinsic_id.Ty_string
let unit_ty ctx span = Elab_context.primitive ctx span Intrinsic_id.Ty_unit

let bool_ctors ctx span =
  match Nbe.whnf (env ctx) (bool_ty ctx span) with
  | CTyCon (s, _, _) -> (
      match Core_env.find_nominal (env ctx) s with
      | Some { nominal_kind = Enum [ f; t ]; _ } -> (f.ctor_sym, t.ctor_sym)
      | Some { nominal_kind = Enum cs; _ } -> (
          let by_name n =
            List.find_opt (fun (c : constructor) -> c.ctor_sym.orig_name = n) cs
          in
          match (by_name "False", by_name "True") with
          | Some f, Some t -> (f.ctor_sym, t.ctor_sym)
          | _ ->
              Elab_context.error span
                "the Bool type is not a two-constructor enumeration")
      | _ ->
          Elab_context.error span
            "the Bool type is not a two-constructor enumeration")
  | _ ->
      Elab_context.error span
        "the Bool type is not a two-constructor enumeration"

let nominal_of_ty ctx ty =
  match Elab_context.whnf ctx ty with
  | CTyCon (s, _, args) ->
      Option.map (fun n -> (n, args)) (Core_env.find_nominal (env ctx) s)
  | _ -> None

let list_sym ctx span = Elab_context.lang ctx span Lang_item.List_type

let list_ctors ctx span =
  let sym = list_sym ctx span in
  match Core_env.find_nominal (env ctx) sym with
  | Some ({ nominal_kind = Enum cs; _ } as n) ->
      let by_name name =
        List.find_opt
          (fun (c : constructor) -> c.ctor_sym.orig_name = name)
          cs
      in
      (match (by_name "Nil", by_name "Cons") with
      | Some nil, Some cons -> (n, nil, cons)
      | _ ->
          Elab_context.error span
            "`List` must be an enumeration with `Nil` and `Cons`")
  | _ -> Elab_context.error span "`List` is not an enumeration"

let is_level_binder ctx (b : binder) =
  match Nbe.whnf (env ctx) b.ty with CSort SLevel -> true | _ -> false

let nominal_param_subst ctx span (n : nominal) args =
  let params = List.filter (fun b -> not (is_level_binder ctx b)) n.nominal_params in
  if List.length params <> List.length args then
    Elab_context.error span
      (Printf.sprintf "nominal %s expects %d type arguments, got %d"
         (Symbol.qualified n.nominal_sym) (List.length params)
         (List.length args));
  List.map2 (fun (b : binder) arg -> (b.var, arg)) params args

let join ctx span a b = Elab_context.join ctx span a b

let join_all ctx span = function
  | [] -> empty_row
  | x :: xs -> List.fold_left (fun acc r -> join ctx span acc r) x xs

let rec lower_pat ops ctx ~ty (p : r_pat) : Pattern_elab.pat =
  match p.pdesc with
  | RPat_wild -> Pattern_elab.Wild
  | RPat_var s -> Pattern_elab.Var s
  | RPat_lit Literal.LUnit -> Pattern_elab.Wild
  | RPat_lit l -> Pattern_elab.Lit l
  | RPat_ascribe (inner, ty_expr) ->
      let want = ops.typ ctx ty_expr in
      sub_ty ctx p.pspan ty want;
      lower_pat ops ctx ~ty inner
  | RPat_as (sym, inner) ->
      Pattern_elab.As (sym, lower_pat ops ctx ~ty inner)
  | RPat_or _ ->
      Elab_context.error p.pspan
        "an or-pattern is only allowed in a match or function clause position"
  | RPat_tuple [] -> Pattern_elab.Wild
  | RPat_tuple ps -> (
      match Elab_context.whnf ctx ty with
      | CTupleTy tys ->
          if List.length tys <> List.length ps then
            Elab_context.error p.pspan
              "tuple pattern arity does not match the tuple type";
          Pattern_elab.Tuple (List.map2 (fun t p -> lower_pat ops ctx ~ty:t p) tys ps)
      | _ ->
          Elab_context.error p.pspan
            "a tuple pattern requires a tuple type at that column")
  | RPat_slice { prefix; rest; suffix } ->
      let n, nil, cons = list_ctors ctx p.pspan in
      let elem =
        match nominal_of_ty ctx ty with
        | Some (n', [ elem ]) when Symbol.equal n'.nominal_sym n.nominal_sym -> elem
        | _ ->
            Elab_context.error p.pspan
              "a slice pattern currently requires a `List a` column"
      in
      if suffix <> [] then
        Elab_context.error p.pspan
          "a List slice pattern with a non-empty suffix is not supported";
      let tail =
        match rest with
        | `None -> Pattern_elab.Ctor (nil.ctor_sym, [])
        | `Ignore -> Pattern_elab.Wild
        | `Bind rp -> lower_pat ops ctx ~ty rp
      in
      let rec build = function
        | [] -> tail
        | head :: rest ->
            Pattern_elab.Ctor
              ( cons.ctor_sym,
                [ lower_pat ops ctx ~ty:elem head; build rest ] )
      in
      build prefix
  | RPat_cons (head, tail) ->
      let n, _nil, cons = list_ctors ctx p.pspan in
      let elem =
        match nominal_of_ty ctx ty with
        | Some (n', [ elem ]) when Symbol.equal n'.nominal_sym n.nominal_sym -> elem
        | _ ->
            Elab_context.error p.pspan
              "a list cons pattern requires a `List a` column"
      in
      Pattern_elab.Ctor
        ( cons.ctor_sym,
          [ lower_pat ops ctx ~ty:elem head; lower_pat ops ctx ~ty tail ] )
  | RPat_record { fields; has_rest = _ } ->
      let n, args =
        match nominal_of_ty ctx ty with
        | Some x -> x
        | None ->
            Elab_context.error p.pspan
              "a record pattern requires a nominal structure at that column"
      in
      let all_fields =
        match n.nominal_kind with
        | Struct fs | Trait fs -> fs
        | _ ->
            Elab_context.error p.pspan
              "a record pattern requires a nominal structure or trait"
      in
      let param_subst = nominal_param_subst ctx p.pspan n args in
      let seen = Hashtbl.create 8 in
      let lowered =
        List.map
          (fun (name, sub) ->
            if Hashtbl.mem seen name then
              Elab_context.error p.pspan
                (Printf.sprintf "duplicate record field %s in a pattern" name);
            Hashtbl.add seen name ();
            let idx =
              match
                List.find_index
                  (fun (f : field) -> f.field_name = name)
                  all_fields
              with
              | Some i -> i
              | None ->
                  Elab_context.error p.pspan
                    (Printf.sprintf "unknown record field %s" name)
            in
            let f = List.nth all_fields idx in
            let prior = List.filteri (fun i _ -> i < idx) all_fields in
            let dummy =
              CVar
                (Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local "_recv")
            in
            let prior_subst =
              List.mapi
                (fun j (pf : field) ->
                  ( pf.field_binder.var,
                    CProj
                      {
                        target = dummy;
                        struct_sym = n.nominal_sym;
                        field_idx = j;
                      } ))
                prior
            in
            let sub_ty =
              Pattern_elab.apply_all (prior_subst @ param_subst)
                f.field_binder.ty
            in
            (idx, lower_pat ops ctx ~ty:sub_ty sub))
          fields
      in
      Pattern_elab.Record lowered
  | RPat_ctor (sym, ps) -> lower_ctor ops ctx ~ty p.pspan (Some sym) [] ps
  | RPat_unqualified_ctor (name, candidates, ps) ->
      lower_ctor ops ctx ~ty p.pspan None (name :: List.map Symbol.qualified candidates) ps

and lower_ctor ops ctx ~ty span ctor_sym names ps =
  let column =
    match nominal_of_ty ctx ty with
    | Some (n, _) -> n
    | None ->
        Elab_context.error span
          "a constructor pattern requires a nominal enumeration type"
  in
  let find_in_column sym =
    match Core_env.find_ctor (env ctx) sym with
    | Some (n, c) when Symbol.equal n.nominal_sym column.nominal_sym -> Some c
    | _ -> None
  in
  let ctor =
    match ctor_sym with
    | Some sym -> (
        match find_in_column sym with
        | Some c -> c
        | None ->
            Elab_context.error span
              (Printf.sprintf "constructor %s does not belong to this column"
                 (Symbol.qualified sym)))
    | None -> (
        match column.nominal_kind with
        | Enum cs ->
            let by_name n = List.find_opt (fun (c : constructor) -> c.ctor_sym.orig_name = n) cs in
            let rec pick = function
              | [] -> None
              | name :: names -> (
                  match by_name name with
                  | Some c -> Some c
                  | None -> (
                      match
                        List.find_opt
                          (fun (c : constructor) -> Symbol.qualified c.ctor_sym = name)
                          cs
                      with
                      | Some c -> Some c
                      | None -> pick names))
            in
            (match pick names with
            | Some c -> c
            | None ->
                Elab_context.error span
                  (Printf.sprintf "unknown constructor %s for this column"
                     (String.concat "." names)))
        | _ ->
            Elab_context.error span
              "a constructor pattern requires an enumeration at that column")
  in
  let ps =
    match (ctor.ctor_record, ps) with
    | Some fields, [ { pdesc = RPat_record { fields = rec_fields; has_rest }; _ } ] ->
        List.iter
          (fun (name, _) ->
            if not (List.exists (fun (f : field) -> f.field_name = name) fields) then
              Elab_context.error span
                (Printf.sprintf "constructor %s has no field '%s'"
                   (Symbol.qualified ctor.ctor_sym) name))
          rec_fields;
        List.map
          (fun (f : field) ->
            match List.assoc_opt f.field_name rec_fields with
            | Some p -> p
            | None when has_rest -> { pdesc = RPat_wild; pspan = span }
            | None ->
                Elab_context.error span
                  (Printf.sprintf "constructor %s pattern is missing field '%s'"
                     (Symbol.qualified ctor.ctor_sym) f.field_name))
          fields
    | _ -> ps
  in
  let payload = ctor.ctor_args in
  if List.length payload <> List.length ps then
    Elab_context.error span
      (Printf.sprintf "constructor %s expects %d pattern arguments, got %d"
         (Symbol.qualified ctor.ctor_sym) (List.length payload)
         (List.length ps));
  let flexible =
    List.map (fun (b : binder) -> b.var) ctor.ctor_implicits
    @ SSet.elements (Core_term.free_vars ty)
  in
  let rigid = List.map (fun (b : binder) -> b.var) payload in
  let sigma =
    match
      Pattern_elab.refine_env ~env:(env ctx) ~span ~flexible ~rigid
        ~ret:ctor.ctor_ret ~scrut:ty
    with
    | `Refined s -> s
    | `Impossible _ -> []
  in
  let arg_tys =
    List.map (fun (b : binder) -> Pattern_elab.apply_all sigma b.ty) payload
  in
  Pattern_elab.Ctor
    (ctor.ctor_sym, List.map2 (fun t p -> lower_pat ops ctx ~ty:t p) arg_tys ps)

(* ------------------------------------------------------------------ *)
(* Or-pattern expansion for match arms                                *)
(* ------------------------------------------------------------------ *)

let cartesian f xs ys =
  List.concat_map (fun x -> List.map (fun y -> f x y) ys) xs

let rec expand_or (p : r_pat) : r_pat list =
  match p.pdesc with
  | RPat_or (a, b) -> expand_or a @ expand_or b
  | RPat_ctor (s, ps) ->
      List.fold_left
        (fun acc ps' ->
          cartesian (fun ps_acc p' -> ps_acc @ [ p' ]) acc (expand_or ps'))
        [ [] ] ps
      |> List.map (fun ps' -> { p with pdesc = RPat_ctor (s, ps') })
  | RPat_unqualified_ctor (n, cs, ps) ->
      List.fold_left
        (fun acc ps' ->
          cartesian (fun ps_acc p' -> ps_acc @ [ p' ]) acc (expand_or ps'))
        [ [] ] ps
      |> List.map (fun ps' -> { p with pdesc = RPat_unqualified_ctor (n, cs, ps') })
  | RPat_tuple ps ->
      List.fold_left
        (fun acc ps' ->
          cartesian (fun ps_acc p' -> ps_acc @ [ p' ]) acc (expand_or ps'))
        [ [] ] ps
      |> List.map (fun ps' -> { p with pdesc = RPat_tuple ps' })
  | RPat_slice { prefix; rest; suffix } ->
      let exps lists =
        List.fold_left
          (fun acc ps' ->
            cartesian (fun ps_acc p' -> ps_acc @ [ p' ]) acc (expand_or ps'))
          [ [] ] lists
      in
      let pre = exps prefix and suf = exps suffix in
      let rests =
        match rest with
        | `None -> [ `None ]
        | `Ignore -> [ `Ignore ]
        | `Bind r -> List.map (fun p -> `Bind p) (expand_or r)
      in
      List.concat_map
        (fun pre' ->
          List.concat_map
            (fun rest' ->
              List.map
                (fun suf' ->
                  { p with
                    pdesc = RPat_slice { prefix = pre'; rest = rest'; suffix = suf' } })
                suf)
            rests)
        pre
  | RPat_cons (a, b) ->
      cartesian
        (fun a' b' -> { p with pdesc = RPat_cons (a', b') })
        (expand_or a) (expand_or b)
  | RPat_record { fields; has_rest } ->
      let fields' =
        List.fold_left
          (fun acc (name, p') ->
            cartesian (fun acc_rest p'' -> acc_rest @ [ (name, p'') ]) acc (expand_or p'))
          [ [] ] fields
      in
      List.map (fun fs -> { p with pdesc = RPat_record { fields = fs; has_rest } }) fields'
  | RPat_ascribe (inner, ty) ->
      List.map (fun p' -> { p with pdesc = RPat_ascribe (p', ty) }) (expand_or inner)
  | RPat_as (v, inner) ->
      List.map (fun p' -> { p with pdesc = RPat_as (v, p') }) (expand_or inner)
  | RPat_wild | RPat_var _ | RPat_lit _ -> [ p ]

let expand_arm_patterns (arm : r_match_arm) : r_pat list list =
  let expand_row row =
    List.fold_left
      (fun acc p ->
        cartesian (fun ps p' -> ps @ [ p' ]) acc (expand_or p))
      [ [] ] row
  in
  List.concat_map expand_row arm.pat_alts

(* ------------------------------------------------------------------ *)
(* Matrix glue                                                        *)
(* ------------------------------------------------------------------ *)

let pattern_config ctx span =
  {
    Pattern_elab.cx_env = env ctx;
    cx_span = span;
    cx_bool_ty = bool_ty ctx span;
  }

let refine_row ctx sigma binds =
  let aliases =
    List.filter_map
      (fun (b : Pattern_elab.binding) ->
        match b.b_term with
        | CVar v when Symbol.equal v b.b_sym -> None
        | _ -> Some (b.b_sym, b.b_term))
      binds
  in
  let ctx = Elab_context.refine ctx (sigma @ aliases) in
  let ctx =
    List.fold_left
      (fun c (b : Pattern_elab.binding) ->
        let qty =
          match b.b_term with
          | CVar v when Symbol.equal v b.b_sym -> (
              match Symbol.Map.find_opt b.b_sym c.Elab_context.locals with
              | Some existing -> existing.qty
              | None -> b.b_qty)
          | _ -> b.b_qty
        in
        Elab_context.bind c
          { var = b.b_sym; qty; info = BExplicit; ty = b.b_ty })
      ctx binds
  in
  (ctx, aliases)

let matrix_row ops ctx ~col_tys (arm : r_match_arm) (pats_r : r_pat list) =
  if List.length pats_r <> List.length col_tys then
    Elab_context.error arm.arm_span
      (Printf.sprintf "pattern arity %d does not match %d scrutinee columns"
         (List.length pats_r) (List.length col_tys));
  let pats = List.map2 (fun t p -> lower_pat ops ctx ~ty:t p) col_tys pats_r in
  let r_guard sigma binds =
    match arm.guard with
    | None -> None
    | Some guard ->
        let inner, aliases = refine_row ctx sigma binds in
        let tm, eff =
          ops.check inner guard (bool_ty inner guard.span)
        in
        Some (Pattern_elab.apply_all aliases tm, eff)
  in
  let r_rhs sigma binds expected =
    let inner, aliases = refine_row ctx sigma binds in
    let expected = Pattern_elab.apply_all sigma expected in
    let tm, eff = ops.check inner arm.rhs expected in
    (Pattern_elab.apply_all aliases tm, eff)
  in
  { Pattern_elab.r_pats = pats; r_lets = []; r_scope = []; r_guard; r_rhs }

let compile_rows ops ctx ~span ~cols ~arms ~result =
  let cx = pattern_config ctx span in
  let col_tys = List.map snd cols in
  let rows =
    List.concat_map
      (fun arm ->
        List.map (matrix_row ops ctx ~col_tys arm) (expand_arm_patterns arm))
      arms
  in
  Pattern_elab.compile_matrix cx ~cols ~rows ~result

(* ------------------------------------------------------------------ *)
(* Match                                                              *)
(* ------------------------------------------------------------------ *)

let compile_match ops ctx ~span ~scrut_tm ~scrut_ty ~arms ~result =
  match arms with
  | [] ->
      let b = Elab_context.fresh ctx "scrut" scrut_ty in
      ( CMatch
          {
            scrut = scrut_tm;
            scrut_ty;
            motive = CLam (b, result);
            branches = [];
            impossible_ctors = [];
          },
        empty_row )
  | _ -> compile_rows ops ctx ~span ~cols:[ (scrut_tm, scrut_ty) ] ~arms ~result

let infer_match ops ctx (e : r_expr) scrut arms =
  let scrut_tm, scrut_ty, scrut_eff = ops.infer ctx scrut in
  let scrut_ty = Unify.zonk ctx.u scrut_ty in
  let result = fresh_type ctx e.span in
  let tm, branch_eff =
    compile_match ops ctx ~span:e.span ~scrut_tm ~scrut_ty ~arms ~result
  in
  (tm, result, join ctx e.span scrut_eff branch_eff)

let check_match ops ctx (e : r_expr) scrut arms want =
  let scrut_tm, scrut_ty, scrut_eff = ops.infer ctx scrut in
  let scrut_ty = Unify.zonk ctx.u scrut_ty in
  let tm, branch_eff =
    compile_match ops ctx ~span:e.span ~scrut_tm ~scrut_ty ~arms ~result:want
  in
  (tm, join ctx e.span scrut_eff branch_eff)

(* ------------------------------------------------------------------ *)
(* If                                                                 *)
(* ------------------------------------------------------------------ *)

let bool_match ctx span ~scrut ~result ~yes ~no : tm =
  let false_sym, true_sym = bool_ctors ctx span in
  let b = Elab_context.fresh ctx "if" (bool_ty ctx span) in
  CMatch
    {
      scrut;
      scrut_ty = bool_ty ctx span;
      motive = CLam (b, result);
      branches =
        [
          { ctor_sym = true_sym; bound_vars = []; rhs = yes };
          { ctor_sym = false_sym; bound_vars = []; rhs = no };
        ];
      impossible_ctors = [];
    }

let infer_if ops ctx (e : r_expr) cond yes no =
  let cond_tm, cond_eff = ops.check ctx cond (bool_ty ctx e.span) in
  let result = fresh_type ctx e.span in
  let yes_tm, yes_eff = ops.check ctx yes result in
  let no_tm, no_eff = ops.check ctx no result in
  ( bool_match ctx e.span ~scrut:cond_tm ~result ~yes:yes_tm ~no:no_tm,
    result,
    join ctx e.span (join ctx e.span cond_eff yes_eff) no_eff )

let check_if ops ctx (e : r_expr) cond yes no want =
  let cond_tm, cond_eff = ops.check ctx cond (bool_ty ctx e.span) in
  let yes_tm, yes_eff = ops.check ctx yes want in
  let no_tm, no_eff = ops.check ctx no want in
  ( bool_match ctx e.span ~scrut:cond_tm ~result:want ~yes:yes_tm ~no:no_tm,
    join ctx e.span (join ctx e.span cond_eff yes_eff) no_eff )

(* ------------------------------------------------------------------ *)
(* Quasi quotes                                                       *)
(* ------------------------------------------------------------------ *)

let infer_quasi ops ctx (e : r_expr) parts =
  let string_ty = string_ty ctx e.span in
  let display = Elab_context.lang ctx e.span Lang_item.Display_to_string in
  let piece = function
    | `Text text -> (CLit (Literal.LString text), empty_row)
    | `Splice expr ->
        let app =
          {
            desc =
              RApp
                ( { desc = RVar display; span = e.span },
                  `Positional expr );
            span = e.span;
          }
        in
        ops.check ctx app string_ty
  in
  let pieces = List.map piece parts in
  let concat = Elab_context.lang ctx e.span Lang_item.String_concat in
  let mk_concat a b =
    CApp
      ( CApp (CGlobal (concat, []), QOmega, a),
        QOmega,
        b )
  in
  let rec build acc = function
    | [] -> acc
    | (tm, _) :: rest -> build (mk_concat acc tm) rest
  in
  let tm =
    match pieces with
    | [] -> CLit (Literal.LString "")
    | (tm, _) :: rest -> build tm rest
  in
  (tm, string_ty, join_all ctx e.span (List.map snd pieces))

(* ------------------------------------------------------------------ *)
(* `let*` groups                                                      *)
(* ------------------------------------------------------------------ *)

let synthetic span desc = { desc; span }
let synthetic_pat span pdesc = { pdesc; pspan = span }

let letop_expr (e : r_expr) ~let_op ~and_ops ~pat ~rhs ~body =
  let acc, final_pat =
    List.fold_left
      (fun (acc, pat) (op, next_pat, next_rhs) ->
        ( synthetic e.span
            (RApp
               ( synthetic e.span
                   (RApp (synthetic e.span (RVar op), `Positional acc)),
                 `Positional next_rhs )),
          synthetic_pat next_pat.pspan
            (RPat_tuple [ pat; next_pat ]) ))
      (rhs, pat) and_ops
  in
  let cont = synthetic e.span (RLam ([ final_pat ], body)) in
  synthetic e.span
    (RApp
       ( synthetic e.span
           (RApp (synthetic e.span (RVar let_op), `Positional acc)),
         `Positional cont ))

(* ------------------------------------------------------------------ *)
(* Handlers                                                           *)
(* ------------------------------------------------------------------ *)

let effect_nominal ctx span sym =
  match Core_env.find_nominal (env ctx) sym with
  | Some ({ nominal_kind = Effect ops; _ } as n) -> (n, ops)
  | Some _ ->
      Elab_context.error span "only an effect can be handled"
  | None -> Elab_context.error span "the handler names an unknown effect"

let op_index span (ops : operation list) name =
  let matches =
    List.filteri
      (fun _ (op : operation) -> op.op_sym.orig_name = name)
      ops
  in
  match matches with
  | [ op ] -> (match List.find_index (fun (o : operation) -> Symbol.equal o.op_sym op.op_sym) ops with Some i -> i | None -> assert false)
  | [] -> Elab_context.error span (Printf.sprintf "unknown effect operation %s" name)
  | _ -> Elab_context.error span (Printf.sprintf "ambiguous effect operation %s" name)

let rec simple_param (p : r_pat) =
  match p.pdesc with
  | RPat_var v -> Some (`Var v)
  | RPat_wild -> Some `Wild
  | RPat_lit Literal.LUnit | RPat_tuple [] -> Some `Wild
  | RPat_ascribe (inner, _) -> simple_param inner
  | RPat_as (v, _) -> Some (`Var v)
  | _ -> None

let param_binder ctx (p : r_pat) (ty : tm) =
  match simple_param p with
  | Some (`Var v) -> (v, None)
  | Some `Wild -> ((Elab_context.fresh ctx "arg" ty).var, None)
  | None -> ((Elab_context.fresh ctx "arg" ty).var, Some p)

let rec peel_op_params ops ctx span (op_ty : tm) params =
  match params with
  | [] -> (op_ty, ctx, [], [])
  | p :: ps -> (
      match Elab_context.whnf ctx op_ty with
      | CPi (b, _, ret) ->
          (match p.pdesc with
          | RPat_ascribe (_, ty_expr) ->
              let ty = ops.typ ctx ty_expr in
              sub_ty ctx p.pspan ty b.ty
          | _ -> ());
          if b.qty <> QOmega then
            Elab_context.error p.pspan
              "an effect operation parameter must be runtime (omega)";
          let v, complex = param_binder ctx p b.ty in
          let inner = Elab_context.bind ctx { b with var = v } in
          let ret = Core_term.subst b.var (CVar v) ret in
          let op_ret, inner, bound, wraps =
            peel_op_params ops inner span ret ps
          in
          ( op_ret,
            inner,
            (v, b.ty) :: bound,
            match complex with
            | Some pat -> (v, b.ty, pat) :: wraps
            | None -> wraps )
      | _ ->
          Elab_context.error p.pspan
            "the handler binds more parameters than the operation provides")

let rec simple_cont (p : r_pat) =
  match p.pdesc with
  | RPat_var v -> Some v
  | RPat_wild -> None
  | RPat_lit Literal.LUnit | RPat_tuple [] -> None
  | RPat_ascribe (inner, _) -> simple_cont inner
  | RPat_as (v, _) -> Some v
  | _ -> Elab_context.error p.pspan "a continuation pattern must be a variable or _"

let expr_has_sym sym (e : r_expr) =
  let rec go (e : r_expr) =
    match e.desc with
    | RVar s -> Symbol.equal s sym
    | RUnqualified_ctor _ | RLit _ | RHole _ -> false
    | RTuple xs -> List.exists go xs
    | RBracket items ->
        List.exists (function `Item e | `Spread e -> go e) items
    | REffRow row -> ref_row row
    | RPi (b, eff, body) ->
        Option.fold ~none:false ~some:go b.ty_opt
        || Option.fold ~none:false ~some:ref_row eff
        || go body
    | RLam (ps, body) -> go_pats ps || go body
    | RApp (f, arg) ->
        go f
        ||
        (match arg with
        | `Positional a | `TypeApp a -> go a
        | `Named fs -> List.exists (fun (_, a) -> go a) fs)
    | RDot (e, _) | RUnary (_, e) -> go e
    | RLet { pat; ty_opt; rhs; body; _ } ->
        Option.fold ~none:false ~some:go ty_opt
        || go_pat pat || go rhs || go body
    | RLetOp { and_ops; pat; rhs; body; _ } ->
        List.exists (fun (_, p, e) -> go_pat p || go e) and_ops
        || go_pat pat || go rhs || go body
    | RSeq (a, b) | RAscribe (a, b) -> go a || go b
    | RIf (c, t, f) -> go c || go t || go f
    | RMatch (scrut, arms) ->
        go scrut
        || List.exists
             (fun arm ->
               List.exists (List.exists go_pat) arm.pat_alts
               || Option.fold ~none:false ~some:go arm.guard
               || go arm.rhs)
             arms
    | RHandle { ret_arm; ops } ->
        Option.fold ~none:false
          ~some:(fun (p, e) -> go_pat p || go e)
          ret_arm
        || List.exists
             (fun (op : r_handler_op) ->
               List.exists go_pat op.params
               || go_pat op.k_pat
               || go op.body)
             ops
    | RBrace form -> go_brace form
    | RCodeQuote e | RSplice e -> go e
    | RQuasiQuote { parts; _ } ->
        List.exists (function `Text _ -> false | `Splice e -> go e) parts
  and ref_row row =
    List.exists
      (function REff_single e | REff_spread e -> go e)
      row
  and go_pat (p : r_pat) =
    match p.pdesc with
    | RPat_wild | RPat_var _ | RPat_lit _ -> false
    | RPat_ctor (_, ps) | RPat_unqualified_ctor (_, _, ps) ->
        List.exists go_pat ps
    | RPat_tuple ps -> List.exists go_pat ps
    | RPat_slice { prefix; rest; suffix } ->
        List.exists go_pat prefix
        || (match rest with `Bind p -> go_pat p | `None | `Ignore -> false)
        || List.exists go_pat suffix
    | RPat_cons (a, b) -> go_pat a || go_pat b
    | RPat_record { fields; _ } -> List.exists (fun (_, p) -> go_pat p) fields
    | RPat_ascribe (p, ty) -> go_pat p || go ty
    | RPat_or (a, b) -> go_pat a || go_pat b
    | RPat_as (_, p) -> go_pat p
  and go_pats ps = List.exists go_pat ps
  and go_brace form =
    match form with
    | RBrace_empty -> false
    | RBrace_type_decl { embeds; fields } ->
        List.exists go embeds
        || List.exists
             (fun (f : r_field_decl) ->
               go f.field_ty
               || Option.fold ~none:false ~some:go f.field_default)
             fields
    | RBrace_record_lit { spreads; fields } ->
        List.exists go spreads
        || List.exists (fun (_, e) -> go e) fields
    | RBrace_record_upd { base; updates } ->
        go base || List.exists (fun (_, e) -> go e) updates
  in
  go e

let rec is_var_expr sym (e : r_expr) =
  match e.desc with
  | RVar s -> Symbol.equal s sym
  | RAscribe (inner, _) -> is_var_expr sym inner
  | _ -> false

let is_adopt_head ctx (e : r_expr) =
  match e.desc with
  | RVar sym -> (
      match Core_env.find_def (env ctx) sym with
      | Some d -> d.def_intrinsic = Some Intrinsic_id.Scope_adopt
      | None -> false)
      || sym.orig_name = "adopt" || sym.orig_name = "scopeAdopt"
  | RDot (_, `Field name) -> name = "adopt" || name = "scopeAdopt"
  | _ -> false

let rec flatten_app (e : r_expr) =
  match e.desc with
  | RApp (f, a) ->
      let head, args = flatten_app f in
      (head, args @ [ a ])
  | _ -> (e, [])

let rec expr_adopts ctx k (e : r_expr) =
  let go = expr_adopts ctx k in
  match e.desc with
  | RApp _ ->
      let head, args = flatten_app e in
      let adopted =
        is_adopt_head ctx head
        && List.exists
             (function `Positional a -> is_var_expr k a | `TypeApp _ | `Named _ -> false)
             args
      in
      adopted || go head || List.exists (function
        | `Positional a | `TypeApp a -> go a
        | `Named fs -> List.exists (fun (_, a) -> go a) fs) args
  | RVar _ | RUnqualified_ctor _ | RLit _ | RHole _ -> false
  | RTuple xs -> List.exists go xs
  | RBracket items -> List.exists (function `Item e | `Spread e -> go e) items
  | REffRow row -> List.exists (function REff_single e | REff_spread e -> go e) row
  | RPi (b, eff, body) ->
      Option.fold ~none:false ~some:go b.ty_opt
      || Option.fold ~none:false
           ~some:(List.exists (function REff_single e | REff_spread e -> go e))
           eff
      || go body
  | RLam (_, body)
  | RDot (body, _)
  | RUnary (_, body)
  | RCodeQuote body
  | RSplice body
  | RAscribe (body, _) -> go body
  | RLet { ty_opt; rhs; body; _ } ->
      Option.fold ~none:false ~some:go ty_opt || go rhs || go body
  | RLetOp { and_ops; rhs; body; _ } ->
      List.exists (fun (_, _, e) -> go e) and_ops || go rhs || go body
  | RSeq (a, b) -> go a || go b
  | RIf (c, t, f) -> go c || go t || go f
  | RMatch (scrut, arms) ->
      go scrut
      || List.exists
           (fun arm ->
             Option.fold ~none:false ~some:go arm.guard || go arm.rhs)
           arms
  | RHandle { ret_arm; ops } ->
      Option.fold ~none:false ~some:(fun (_, e) -> go e) ret_arm
      || List.exists (fun (op : r_handler_op) -> go op.body) ops
  | RBrace form -> expr_adopts_brace ctx k form
  | RQuasiQuote { parts; _ } ->
      List.exists (function `Text _ -> false | `Splice e -> go e) parts

and expr_adopts_brace ctx k form =
  match form with
  | RBrace_empty -> false
  | RBrace_type_decl { embeds; fields } ->
      List.exists (expr_adopts ctx k) embeds
      || List.exists
           (fun (f : r_field_decl) ->
             expr_adopts ctx k f.field_ty
             || Option.fold ~none:false ~some:(expr_adopts ctx k) f.field_default)
           fields
  | RBrace_record_lit { spreads; fields } ->
      List.exists (expr_adopts ctx k) spreads
      || List.exists (fun (_, e) -> expr_adopts ctx k e) fields
  | RBrace_record_upd { base; updates } ->
      expr_adopts ctx k base
      || List.exists (fun (_, e) -> expr_adopts ctx k e) updates

let rec tail_only ctx k (e : r_expr) =
  let has = expr_has_sym k e in
  if not has then false
  else
    match e.desc with
    | RApp _ ->
        let head, args = flatten_app e in
        (match head.desc with
        | RVar s when Symbol.equal s k -> (
            match args with
            | [ `Positional a ] -> not (expr_has_sym k a)
            | _ -> false)
        | _ -> false)
    | RSeq (a, b) -> not (expr_has_sym k a) && tail_only ctx k b
    | RIf (c, t, f) ->
        (not (expr_has_sym k c))
        && tail_only ctx k t
        && tail_only ctx k f
    | RLet { ty_opt; rhs; body; pat; _ } ->
        (not (Option.fold ~none:false ~some:(expr_has_sym k) ty_opt))
        && (not (expr_has_sym k rhs))
        && not (match pat.pdesc with
               | RPat_ascribe (_, ty) -> expr_has_sym k ty
               | _ -> false)
        && tail_only ctx k body
    | RLetOp { and_ops; rhs; body; pat; _ } ->
        (not (expr_has_sym k rhs))
        && (not (List.exists (fun (_, _, e) -> expr_has_sym k e) and_ops))
        && (not (match pat.pdesc with
               | RPat_ascribe (_, ty) -> expr_has_sym k ty
               | _ -> false))
        && tail_only ctx k body
    | RMatch (scrut, arms) ->
        (not (expr_has_sym k scrut))
        && List.for_all
             (fun arm ->
               (match arm.guard with
               | Some g -> not (expr_has_sym k g)
               | None -> true)
               && tail_only ctx k arm.rhs)
             arms
    | RHandle _ | RLam _ | RPi _ | RCodeQuote _ | RSplice _ | RQuasiQuote _ -> false
    | RAscribe (inner, _) -> tail_only ctx k inner
    | _ -> false

let classify_cont ctx k body =
  if not (expr_has_sym k body) then `Unused
  else if expr_adopts ctx k body then `Detached
  else if tail_only ctx k body then `Tail
  else `Scoped

let handler_group_clauses _span clauses =
  List.fold_left
    (fun groups clause ->
      let rec add acc = function
        | [] -> List.rev ((clause.eff_ctor, [ clause ]) :: acc)
        | (sym, cs) :: rest when Symbol.equal sym clause.eff_ctor ->
            List.rev_append acc ((sym, cs @ [ clause ]) :: rest)
        | g :: rest -> add (g :: acc) rest
      in
      add [] groups)
    [] clauses

let peel_implicits ops ctx want =
  let rec go ctx binders want =
    match Elab_context.whnf ctx want with
    | CPi (b, eff, ret) when b.info <> BExplicit ->
        if not (Core_ir.is_empty_row eff) then
          Elab_context.error Span.dummy
            "an implicit type binder may not carry an effect row";
        let ctx = Elab_context.bind ctx b in
        let ret = Core_term.subst b.var (CVar b.var) ret in
        go ctx (b :: binders) ret
    | _ -> (ctx, want, List.rev binders)
  in
  go ctx [] want
  |> fun (ctx, want, binders) ->
  (* effect rows of implicit binders are empty; [ops] unused here *)
  ignore ops;
  (ctx, want, binders)

let find_effect_instance ctx span (body_eff : eff_row) eff_sym =
  let matches item =
    match Elab_context.whnf ctx item with
    | CTyCon (s, _, args) when Symbol.equal s eff_sym -> Some args
    | _ -> None
  in
  match List.find_map matches body_eff.eff_items with
  | Some args -> args
  | None -> (
      match Core_env.find_nominal (env ctx) eff_sym with
      | Some n ->
          let _, params =
            List.partition (is_level_binder ctx) n.nominal_params
          in
          if params = [] then []
          else
            Elab_context.error span
              (Printf.sprintf
                 "the handler for effect %s is not present in the body's expected effect row"
                 (Symbol.qualified eff_sym))
      | None -> Elab_context.error span "the handler names an unknown effect")

let check_handle ops ctx (e : r_expr) want =
  match e.desc with
  | RHandle { ret_arm; ops = clauses } ->
      let span = e.span in
      let ctx, want, implicit_binders = peel_implicits ops ctx want in
      let tb, outer_eff, ans_ty =
        match Elab_context.whnf ctx want with
        | CPi (tb, outer_eff, ans_ty) when tb.info = BExplicit && tb.qty = QOmega ->
            (tb, outer_eff, ans_ty)
        | _ ->
            Elab_context.error span
              "a handler must be checked against a function type taking a body thunk"
      in
      let body_ty, body_eff =
        match Elab_context.whnf ctx tb.ty with
        | CPi (ub, body_eff, body_ty) when ub.info = BExplicit && ub.qty = QOmega ->
            (body_ty, body_eff)
        | _ ->
            Elab_context.error span
              "a handler's function domain must be a body thunk arrow"
      in
      let groups = handler_group_clauses span clauses in
      let handlers =
        List.map
          (fun (eff_sym, group_clauses) ->
            let eff_nom, effect_ops = effect_nominal ctx span eff_sym in
            let eff_args = find_effect_instance ctx span body_eff eff_sym in
            let param_subst = nominal_param_subst ctx span eff_nom eff_args in
            let seen = ref [] in
            let ops_out =
              List.map
                (fun (clause : r_handler_op) ->
                  let idx = op_index clause.op_span effect_ops clause.op_name in
                  if List.mem idx !seen then
                    Elab_context.error clause.op_span
                      "a handler has two clauses for the same effect operation";
                  seen := idx :: !seen;
                  let op = List.nth effect_ops idx in
                  let op_ty = Pattern_elab.apply_all param_subst op.op_ty in
                  let op_ret, body_ctx, core_params, wraps =
                    peel_op_params ops ctx clause.op_span op_ty clause.params
                  in
                  (match Elab_context.whnf body_ctx op_ret with
                  | CPi _ ->
                      Elab_context.error clause.op_span
                        "the handler binds fewer parameters than the operation provides"
                  | _ -> ());
                  let k_var = simple_cont clause.k_pat in
                  let mode =
                    match k_var with
                    | None -> `Unused
                    | Some k -> classify_cont ctx k clause.body
                  in
                  let make_k_arrow () =
                    let arg_b =
                      Elab_context.fresh ctx "resume_arg" op_ret
                    in
                    CPi (arg_b, outer_eff, ans_ty)
                  in
                  let k_mode, body_ctx =
                    match mode with
                    | `Unused -> (KUnused, body_ctx)
                    | `Tail ->
                        let k = Option.get k_var in
                        let ty = make_k_arrow () in
                        let body_ctx =
                          Elab_context.bind body_ctx
                            { var = k; qty = QOmega; info = BExplicit; ty }
                        in
                        (KTail (k, ty), body_ctx)
                    | `Scoped ->
                        let k = Option.get k_var in
                        let ty = make_k_arrow () in
                        let body_ctx =
                          Elab_context.bind body_ctx
                            { var = k; qty = QOmega; info = BExplicit; ty }
                        in
                        (KScoped (k, ty), body_ctx)
                    | `Detached ->
                        let k = Option.get k_var in
                        let ty =
                          CTyCon
                            ( Elab_context.intrinsic ctx span Intrinsic_id.Ty_raw_cont,
                              [],
                              [ CEffRow outer_eff; op_ret; ans_ty ] )
                        in
                        let body_ctx =
                          Elab_context.bind body_ctx
                            { var = k; qty = QOmega; info = BExplicit; ty }
                        in
                        (KDetached (k, ty), body_ctx)
                  in
                  let clause_body =
                    List.fold_right
                      (fun (v, _ty, pat) acc ->
                        let arm : r_match_arm =
                          {
                            pat_alts = [ [ pat ] ];
                            guard = None;
                            rhs = acc;
                            arm_span = clause.op_span;
                          }
                        in
                        {
                          desc =
                            RMatch
                              ({ desc = RVar v; span = clause.op_span }, [ arm ]);
                          span = clause.op_span;
                        })
                      wraps clause.body
                  in
                  let body_tm, _body_eff =
                    ops.check (Elab_context.allow body_ctx (Some outer_eff))
                      clause_body ans_ty
                  in
                  { op_idx = idx; params = core_params; k_mode; body = body_tm })
                group_clauses
            in
            let tier =
              let modes = List.map (fun (o : c_handler_op) -> o.k_mode) ops_out in
              if List.exists (function KDetached _ -> true | _ -> false) modes then
                HTier_ctl_detached
              else if List.exists (function KScoped _ -> true | _ -> false) modes then
                HTier_ctl_scoped
              else if List.exists (function KTail _ -> true | _ -> false) modes then
                HTier_tail_ops
              else HTier_abort
            in
            { tier; eff_sym; eff_args; ops = ops_out })
          groups
      in
      let ret_b = Elab_context.fresh ctx "ret" body_ty in
      let ret_ctx = Elab_context.bind ctx ret_b in
      let ret_body, _ret_eff =
        match ret_arm with
        | None ->
            sub_ty ctx span body_ty ans_ty;
            (CVar ret_b.var, empty_row)
        | Some (pat, expr) ->
            let arm : r_match_arm =
              {
                pat_alts = [ [ pat ] ];
                guard = None;
                rhs = expr;
                arm_span = pat.pspan;
              }
            in
            compile_match ops
              (Elab_context.allow ret_ctx (Some outer_eff))
              ~span ~scrut_tm:(CVar ret_b.var) ~scrut_ty:body_ty
              ~arms:[ arm ] ~result:ans_ty
      in
      let handle_term =
        CHandle
          {
            handlers;
            body = CApp (CVar tb.var, QOmega, CLit Literal.LUnit);
            body_ty;
            ans_ty;
            ret_var = ret_b.var;
            ret_body;
          }
      in
      let tm = CLam (tb, handle_term) in
      let tm =
        List.fold_right (fun b acc -> CLam (b, acc)) implicit_binders tm
      in
      Some (tm, empty_row)
  | _ -> Elab_context.error e.span "not a handler"

(* ------------------------------------------------------------------ *)
(* Lambda clauses                                                     *)
(* ------------------------------------------------------------------ *)

type simple_param_kind = SP_var of Symbol.t | SP_wild

let rec simple_kind (p : r_pat) =
  match p.pdesc with
  | RPat_var v -> Some (SP_var v)
  | RPat_wild -> Some SP_wild
  | RPat_lit Literal.LUnit | RPat_tuple [] -> Some SP_wild
  | RPat_ascribe (inner, _) -> simple_kind inner
  | RPat_as (v, _) -> Some (SP_var v)
  | _ -> None

let check_param_type ops ctx (p : r_pat) ~want =
  match p.pdesc with
  | RPat_ascribe (_, ty_expr) ->
      let ty = ops.typ ctx ty_expr in
      sub_ty ctx p.pspan ty want
  | _ -> ()

let lambda ops ctx params rhs want =
  let ctx, want, implicit_binders = peel_implicits ops ctx want in
  let wrap binders tm =
    List.fold_right (fun b acc -> CLam (b, acc)) binders tm
  in
  match (params, rhs) with
  | [], RRhs_expr expr ->
      let tm, eff = ops.check ctx expr want in
      (wrap implicit_binders tm, eff)
  | [], RRhs_enum _ ->
      Elab_context.error Span.dummy
        "an enumeration cannot be the right-hand side of a value definition"
  | _ ->
      let params =
        match rhs with
        | RRhs_clauses (arm :: _) -> (
            match arm.pat_alts with
            | row :: _ ->
                List.map
                  (fun _ -> { pdesc = RPat_wild; pspan = arm.arm_span })
                  row
            | [] -> params)
        | RRhs_clauses [] -> params
        | RRhs_expr _ | RRhs_enum _ -> params
      in
      let pending = ref params in
      let rec peel ctx want binders columns last_eff =
        match Elab_context.whnf ctx want with
        | CPi (b, eff, ret) ->
            if b.info <> BExplicit then (
              let binder = { b with var = b.var } in
              let ctx' = Elab_context.bind ctx binder in
              let ret = Core_term.subst b.var (CVar b.var) ret in
              peel ctx' ret (binder :: binders) columns eff)
            else (
              match !pending with
              | [] -> (ctx, want, List.rev binders, List.rev columns, last_eff)
              | p :: rest ->
                  pending := rest;
                  check_param_type ops ctx p ~want:b.ty;
                  let v =
                    match simple_kind p with
                    | Some (SP_var v) -> v
                    | Some SP_wild -> (Elab_context.fresh ctx "arg" b.ty).var
                    | None -> (Elab_context.fresh ctx "arg" b.ty).var
                  in
                  let binder = { b with var = v } in
                  let ctx' =
                    Elab_context.bind
                      (Elab_context.refine ctx [ (b.var, CVar v) ])
                      binder
                  in
                  let ret = Core_term.subst b.var (CVar v) ret in
                  let columns = (v, binder.ty, p) :: columns in
                  peel ctx' ret (binder :: binders) columns eff)
        | _ ->
            if !pending <> [] then
              Elab_context.error (List.hd !pending).pspan
                "the definition binds more parameters than its signature provides";
            (ctx, want, List.rev binders, List.rev columns, last_eff)
      in
      let ctx, ret, binders, columns, last_eff =
        peel ctx want [] [] empty_row
      in
      let ret = Elab_context.resolve ctx ret in
      let body =
        match rhs with
        | RRhs_expr expr -> (
            match columns with
            | [] -> ops.check ctx expr ret
            | _ ->
                let pats = List.map (fun (_, _, p) -> p) columns in
                let arms =
                  [
                    {
                      pat_alts = [ pats ];
                      guard = None;
                      rhs = expr;
                      arm_span = expr.span;
                    };
                  ]
                in
                let cols = List.map (fun (v, ty, _) -> (CVar v, ty)) columns in
                compile_rows ops ctx ~span:expr.span ~cols ~arms ~result:ret)
        | RRhs_clauses arms ->
            if columns = [] then
              (match arms with
              | arm :: _ when
                  List.exists (fun row -> row = []) arm.pat_alts ->
                  compile_rows ops ctx ~span:arm.arm_span ~cols:[] ~arms
                    ~result:ret
              | arm :: _ ->
                  Elab_context.error arm.arm_span
                    "a clause definition has no explicit parameters"
              | [] -> ops.check ctx { desc = RLit Literal.LUnit; span = Span.dummy } ret)
            else
              let cols = List.map (fun (v, ty, _) -> (CVar v, ty)) columns in
              compile_rows ops ctx ~span:(List.hd arms).arm_span ~cols ~arms
                ~result:ret
        | RRhs_enum _ ->
            Elab_context.error Span.dummy
              "an enumeration cannot be the right-hand side of a function definition"
      in
      let body_tm, body_eff = body in
      let span = match params with p :: _ -> p.pspan | [] -> Span.dummy in
      Elab_context.sub_ty ctx span (CEffRow body_eff) (CEffRow last_eff);
      let tm = wrap (implicit_binders @ binders) body_tm in
      (tm, empty_row)

(* ------------------------------------------------------------------ *)
(* Public callbacks                                                   *)
(* ------------------------------------------------------------------ *)

let infer ops ctx (e : r_expr) : answer option =
  match e.desc with
  | RMatch (scrut, arms) -> Some (infer_match ops ctx e scrut arms)
  | RIf (cond, yes, no) -> Some (infer_if ops ctx e cond yes no)
  | RQuasiQuote { parts; _ } -> Some (infer_quasi ops ctx e parts)
  | RLetOp { let_op; and_ops; pat; rhs; body } ->
      Some
        (ops.infer ctx
           (letop_expr e ~let_op ~and_ops ~pat ~rhs ~body))
  | _ -> None

let check ops ctx (e : r_expr) want : (tm * eff_row) option =
  match e.desc with
  | RMatch (scrut, arms) -> Some (check_match ops ctx e scrut arms want)
  | RIf (cond, yes, no) -> Some (check_if ops ctx e cond yes no want)
  | RHandle _ -> check_handle ops ctx e want
  | RQuasiQuote { parts; _ } ->
      let tm, ty, eff = infer_quasi ops ctx e parts in
      sub_ty ctx e.span ty want;
      Some (tm, eff)
  | RLetOp { let_op; and_ops; pat; rhs; body } ->
      Some
        (ops.check ctx
           (letop_expr e ~let_op ~and_ops ~pat ~rhs ~body)
           want)
  | _ -> None
