(* Layer 2 §3.2 / §3.3 / §4.2: scoped Miller-pattern unification, effect rows
   and trait resolution.

   Metavariables are private [Symbol.t]s (never visible in [Core_ir] output);
   each carries the local-binder telescope it may depend on.  Unification is
   deterministic: there is no backtracking, non-pattern equations are placed
   on a postponed queue and retried whenever a solution is committed.

   The same store owns universe-level metas and effect-row metas, so
   [Eff_infer] and [Trait_db] drive the row discipline through this module. *)

open Core_ir

type meta = {
  m_sym : Symbol.t;
  m_kind : tm;                (* the meta's type *)
  m_scope : binder list;      (* local binders it may mention *)
  m_span : Span.t;
  mutable m_sol : tm option;
}

type level_meta = {
  mutable lv_sol : level option;
  mutable lv_lower : int list;
}

type t = {
  mutable env : Core_env.t;
  metas : (Symbol.t, meta) Hashtbl.t;
  levels : (Symbol.t, level_meta) Hashtbl.t;
  mutable postponed : (Span.t * tm * tm) list;
}

(* Raised when an equation is not decidable yet. *)
exception Blocked

let create env =
  { env;
    metas = Hashtbl.create 64;
    levels = Hashtbl.create 8;
    postponed = [] }

let set_env t env = t.env <- env
let env t = t.env

let diagnostic span message = Diagnostic.raise_error Diagnostic.Elaborate span message

(* ------------------------------------------------------------------ *)
(* Traversal helpers                                                   *)
(* ------------------------------------------------------------------ *)

let iter_tm (f : tm -> unit) (root : tm) : unit =
  let rec go tm =
    f tm;
    match tm with
    | CVar _ | CGlobal _ | CSort _ | CLit _ -> ()
    | CEffRow r -> List.iter go r.eff_items
    | CPi (b, r, ret) -> go b.ty; List.iter go r.eff_items; go ret
    | CLam (b, body) -> go b.ty; go body
    | CApp (g, _, a) -> go g; go a
    | CLet { ty; rhs; body; _ } -> go ty; go rhs; go body
    | CLetRec (binds, body) ->
        List.iter (fun (_, ty, rhs) -> go ty; go rhs) binds;
        go body
    | CJoin { params; join_ty; join_eff; join_body; rest; _ } ->
        List.iter (fun (_, _, ty) -> go ty) params;
        go join_ty;
        List.iter go join_eff.eff_items;
        go join_body;
        go rest
    | CJump (_, args) -> List.iter go args
    | CTupleTy ts | CTuple ts -> List.iter go ts
    | CTupleProj (x, _) -> go x
    | CTyCon (_, _, args) | CDataCon (_, _, args) | CStruct (_, _, args) ->
        List.iter go args
    | CIntrinsic (_, _, args) -> List.iter go args
    | CProj { target; _ } -> go target
    | CMatch { scrut; scrut_ty; motive; branches; _ } ->
        go scrut;
        go scrut_ty;
        go motive;
        List.iter
          (fun (b : c_branch) ->
            List.iter (fun (_, _, t) -> go t) b.bound_vars;
            go b.rhs)
          branches
    | CMatchLit { scrut; ty; cases; default } ->
        go scrut;
        go ty;
        List.iter (fun (_, t) -> go t) cases;
        go default
    | CPerform { eff_args; args; _ } -> List.iter go eff_args; List.iter go args
    | CHandle { handlers; body; body_ty; ans_ty; ret_body; _ } ->
        go body;
        go body_ty;
        go ans_ty;
        go ret_body;
        List.iter
          (fun (h : c_eff_handler) ->
            List.iter go h.eff_args;
            List.iter
              (fun (op : c_handler_op) ->
                List.iter (fun (_, t) -> go t) op.params;
                (match op.k_mode with
                 | KUnused -> ()
                 | KTail (_, t) | KScoped (_, t) | KDetached (_, t) -> go t);
                go op.body)
              h.ops)
          handlers
    | CMask { eff_args; body; _ } -> List.iter go eff_args; go body
  in
  go root

let fv_tm tm = Core_term.free_vars tm

let fv_tm_scoped t tm =
  Symbol.Set.filter (fun v -> not (Hashtbl.mem t.levels v)) (Core_term.free_vars tm)

(* ------------------------------------------------------------------ *)
(* Fresh metas and universe levels                                     *)
(* ------------------------------------------------------------------ *)

let mk_meta t ?(scope = []) span kind =
  let sym = Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local "?m" in
  Hashtbl.replace t.metas sym
    { m_sym = sym; m_kind = kind; m_scope = scope; m_span = span; m_sol = None };
  sym

let fresh t ?(scope = []) span ~kind = CVar (mk_meta t ~scope span kind)
let meta_of t sym = Hashtbl.find_opt t.metas sym
let is_meta t sym = Hashtbl.mem t.metas sym

let fresh_level t ?(lower = 0) _span =
  let sym = Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local "?l" in
  Hashtbl.replace t.levels sym { lv_sol = None; lv_lower = [ lower ] };
  LVar sym

let add_level_lower t sym c =
  match Hashtbl.find_opt t.levels sym with
  | Some lm -> lm.lv_lower <- c :: lm.lv_lower
  | None -> ()

(* ------------------------------------------------------------------ *)
(* Zonking                                                             *)
(* ------------------------------------------------------------------ *)

let rec zonk t tm =
  match tm with
  | CVar v ->
      (match Hashtbl.find_opt t.metas v with
       | Some { m_sol = Some sol; _ } -> zonk t sol
       | _ -> tm)
  | CEffRow r -> CEffRow (zonk_row t r)
  | CApp (f, q, a) ->
      let f = zonk t f in
      let a = zonk t a in
      (match f with
       | CLam (b, body) -> zonk t (Core_term.subst b.var a body)
       | CTyCon (s, ls, args) -> CTyCon (s, ls, args @ [ a ])
       | _ -> CApp (f, q, a))
  | CPi (b, r, ret) -> CPi ({ b with ty = zonk t b.ty }, zonk_row t r, zonk t ret)
  | CLam (b, body) -> CLam ({ b with ty = zonk t b.ty }, zonk t body)
  | CLet { var; qty; ty; rhs; body } ->
      CLet { var; qty; ty = zonk t ty; rhs = zonk t rhs; body = zonk t body }
  | CLetRec (binds, body) ->
      CLetRec
        (List.map (fun (v, ty, rhs) -> (v, zonk t ty, zonk t rhs)) binds, zonk t body)
  | CJoin { label; params; join_ty; join_eff; join_body; rest } ->
      CJoin
        { label;
          params = List.map (fun (v, q, ty) -> (v, q, zonk t ty)) params;
          join_ty = zonk t join_ty;
          join_eff = zonk_row t join_eff;
          join_body = zonk t join_body;
          rest = zonk t rest }
  | CJump (lbl, args) -> CJump (lbl, List.map (zonk t) args)
  | CTupleTy ts -> CTupleTy (List.map (zonk t) ts)
  | CTuple ts -> CTuple (List.map (zonk t) ts)
  | CTupleProj (x, i) -> CTupleProj (zonk t x, i)
  | CTyCon (s, ls, args) -> CTyCon (s, List.map (zonk_level t) ls, List.map (zonk t) args)
  | CDataCon (s, idx, args) -> CDataCon (s, List.map (zonk t) idx, List.map (zonk t) args)
  | CStruct (s, ls, fields) -> CStruct (s, List.map (zonk t) ls, List.map (zonk t) fields)
  | CProj { target; struct_sym; field_idx } ->
      CProj { target = zonk t target; struct_sym; field_idx }
  | CMatch { scrut; scrut_ty; motive; branches; impossible_ctors } ->
      CMatch
        { scrut = zonk t scrut;
          scrut_ty = zonk t scrut_ty;
          motive = zonk t motive;
          branches =
            List.map
              (fun (b : c_branch) ->
                { b with
                  bound_vars = List.map (fun (v, q, ty) -> (v, q, zonk t ty)) b.bound_vars;
                  rhs = zonk t b.rhs })
              branches;
          impossible_ctors }
  | CMatchLit { scrut; ty; cases; default } ->
      CMatchLit
        { scrut = zonk t scrut;
          ty = zonk t ty;
          cases = List.map (fun (l, rhs) -> (l, zonk t rhs)) cases;
          default = zonk t default }
  | CPerform { eff_sym; eff_args; op_idx; args } ->
      CPerform
        { eff_sym; eff_args = List.map (zonk t) eff_args; op_idx; args = List.map (zonk t) args }
  | CHandle { handlers; body; body_ty; ans_ty; ret_var; ret_body } ->
      let zonk_cont = function
        | KUnused -> KUnused
        | KTail (v, ty) -> KTail (v, zonk t ty)
        | KScoped (v, ty) -> KScoped (v, zonk t ty)
        | KDetached (v, ty) -> KDetached (v, zonk t ty)
      in
      CHandle
        { handlers =
            List.map
              (fun (h : c_eff_handler) ->
                { h with
                  eff_args = List.map (zonk t) h.eff_args;
                  ops =
                    List.map
                      (fun (op : c_handler_op) ->
                        { op with
                          params = List.map (fun (v, ty) -> (v, zonk t ty)) op.params;
                          k_mode = zonk_cont op.k_mode;
                          body = zonk t op.body })
                      h.ops })
              handlers;
          body = zonk t body;
          body_ty = zonk t body_ty;
          ans_ty = zonk t ans_ty;
          ret_var;
          ret_body = zonk t ret_body }
  | CMask { skip; eff_sym; eff_args; body } ->
      CMask { skip; eff_sym; eff_args = List.map (zonk t) eff_args; body = zonk t body }
  | CGlobal (s, ls) -> CGlobal (s, List.map (zonk_level t) ls)
  | CIntrinsic (id, ls, args) ->
      CIntrinsic (id, List.map (zonk_level t) ls, List.map (zonk t) args)
  | CSort (SType l) -> CSort (SType (zonk_level t l))
  | CSort (STrait l) -> CSort (STrait (zonk_level t l))
  | (CSort (SEffect | SEffects | SLevel) | CLit _) as x -> x

and zonk_level t = function
  | LVar v ->
      (match Hashtbl.find_opt t.levels v with
       | Some { lv_sol = Some l; _ } -> zonk_level t l
       | _ -> LVar v)
  | (LConst _ as c) -> c
  | LSucc l -> LSucc (zonk_level t l)
  | LMax (a, b) -> LMax (zonk_level t a, zonk_level t b)

and zonk_row t (r : eff_row) =
  let items = List.map (zonk t) r.eff_items in
  match r.eff_tail with
  | None -> { eff_items = items; eff_tail = None }
  | Some v ->
      (match Hashtbl.find_opt t.metas v with
       | Some { m_sol = Some sol; _ } ->
           (match zonk t sol with
            | CEffRow r2 ->
                let r2 = zonk_row t r2 in
                { eff_items = items @ r2.eff_items; eff_tail = r2.eff_tail }
            | _ -> { eff_items = items; eff_tail = Some v })
       | _ -> { eff_items = items; eff_tail = Some v })

(* ------------------------------------------------------------------ *)
(* Occurs check                                                        *)
(* ------------------------------------------------------------------ *)

let occurs sym tm = Symbol.Set.mem sym (Core_term.free_vars tm)

(* ------------------------------------------------------------------ *)
(* Universe levels                                                     *)
(* ------------------------------------------------------------------ *)

let rec level_occurs u lvl =
  match lvl with
  | LVar v -> Symbol.equal u v
  | LConst _ -> false
  | LSucc l -> level_occurs u l
  | LMax (x, y) -> level_occurs u x || level_occurs u y

(* Normal form: maximum constant plus per-variable maximum offset. *)
let level_components lvl =
  let const = ref 0 in
  let vars = Hashtbl.create 8 in
  let bump v k =
    let old = Option.value (Hashtbl.find_opt vars v) ~default:(-1) in
    Hashtbl.replace vars v (max old k)
  in
  let rec go = function
    | LConst c -> if c > !const then const := c
    | LVar v -> bump v 0
    | LSucc l -> off l 1
    | LMax (a, b) -> go a; go b
  and off l k =
    match l with
    | LConst c -> if c + k > !const then const := c + k
    | LVar v -> bump v k
    | LSucc inner -> off inner (k + 1)
    | LMax (a, b) -> off a k; off b k
  in
  go lvl;
  (!const, vars)

let level_le_structural t a b =
  let ca, va = level_components (zonk_level t a) in
  let cb, vb = level_components (zonk_level t b) in
  ca <= cb
  && Hashtbl.fold
       (fun v k acc ->
         acc && match Hashtbl.find_opt vb v with Some m -> k <= m | None -> false)
       va true

let unify_level t span a b =
  let a = zonk_level t a and b = zonk_level t b in
  let solve v l =
    match Hashtbl.find_opt t.levels v with
    | Some lm when lm.lv_sol = None ->
        if level_occurs v l then diagnostic span "universe level occurs check failed";
        lm.lv_sol <- Some l;
        true
    | _ -> false
  in
  let rec equal x y =
    match x, y with
    | LConst c, LConst d -> c = d
    | LVar u, LVar v when Symbol.equal u v -> true
    | LSucc p, LSucc q -> equal p q
    | LMax (a1, a2), LMax (b1, b2) -> equal a1 b1 && equal a2 b2
    | LVar u, l -> solve u l
    | l, LVar v -> solve v l
    | _ -> false
  in
  if not (equal a b) then diagnostic span "universe levels differ"

(* Universe inequality.  A flexible right side accumulates constant lower
   bounds (zero by default); a flexible left side is pinned to 0. *)
let level_le t span a b =
  let a = zonk_level t a and b = zonk_level t b in
  match b with
  | LVar v ->
      (match Hashtbl.find_opt t.levels v with
       | Some lm when lm.lv_sol = None ->
           let c, vs = level_components a in
           if Hashtbl.length vs = 0 then lm.lv_lower <- c :: lm.lv_lower
           else if level_le_structural t a b then ()
           else diagnostic span "universe level cannot be determined"
       | _ ->
           if level_le_structural t a b then ()
           else diagnostic span "universe level mismatch")
  | _ ->
      if level_le_structural t a b then ()
      else
        let rec solve_lhs = function
          | LVar u ->
              (match Hashtbl.find_opt t.levels u with
               | Some lm when lm.lv_sol = None ->
                   lm.lv_sol <- Some (LConst 0);
                   true
               | _ -> false)
          | LMax (x, y) -> solve_lhs x || solve_lhs y
          | _ -> false
        in
        if not (solve_lhs a) then diagnostic span "universe level mismatch"

let finish_levels t =
  Hashtbl.iter
    (fun _ lm ->
      match lm.lv_sol with
      | None ->
          let c = List.fold_left max 0 lm.lv_lower in
          lm.lv_sol <- Some (LConst c)
      | Some _ -> ())
    t.levels

(* ------------------------------------------------------------------ *)
(* Effect row vocabulary                                               *)
(* ------------------------------------------------------------------ *)

let effect_head t tm =
  match Nbe.whnf (env t) (zonk t tm) with
  | CTyCon (s, ls, args) -> Some (s, ls, args)
  | _ -> None

let head_sym t tm = Option.map (fun (s, _, _) -> s) (effect_head t tm)

let row_meta_state t v =
  match Hashtbl.find_opt t.metas v with
  | Some { m_kind = CSort SEffects; m_sol = None; _ } -> `Unsolved
  | _ -> `Other

let tail_is_flex t = function
  | Some v -> row_meta_state t v = `Unsolved
  | None -> false

let is_row_meta t v = row_meta_state t v = `Unsolved

let solve_row_meta t span v (r : eff_row) =
  match Hashtbl.find_opt t.metas v with
  | Some m when m.m_sol = None ->
      if occurs v (CEffRow r) then diagnostic span "effect row occurs check failed";
      m.m_sol <- Some (CEffRow r)
  | _ -> diagnostic span "effect row variable is already determined"

(* The marker effects have no runtime evv slot.  They are identified through
   the intrinsic registry, never by spelling a standard-library symbol. *)
let marker_effect t s = Core_env.is_marker_sym (env t) s

(* A parameterized [Local s] effect is a marker whose constructor is the
   closed [Eff_local] intrinsic and whose single argument is the region. *)
let is_local_effect (env : Core_env.t) (tm : tm) : tm option =
  let is_local_sym s =
    match Core_env.intrinsic env Intrinsic_id.Eff_local with
    | Some ls when Symbol.equal ls s -> true
    | _ -> (
        match Core_env.find_def env s with
        | Some { def_intrinsic = Some Intrinsic_id.Eff_local; _ } -> true
        | _ -> false)
  in
  let check = function
    | CTyCon (s, _, [ arg ]) when is_local_sym s -> Some arg
    | _ -> None
  in
  match check tm with
  | Some _ as res -> res
  | None -> (
      match Nbe.whnf env tm with
      | CTyCon (s, _, [ arg ]) when is_local_sym s -> Some arg
      | _ -> None)

let same_head t a b =
  match effect_head t a, effect_head t b with
  | Some (s1, _, _), Some (s2, _, _) -> Symbol.equal s1 s2
  | _ -> false

(* Distinct effect constructors, in first-occurrence order. *)
let row_heads t (r : eff_row) =
  List.fold_left
    (fun acc item ->
      match head_sym t item with
      | Some s when not (List.exists (Symbol.equal s) acc) -> acc @ [ s ]
      | _ -> acc)
    [] r.eff_items

(* Project a row onto one effect constructor, preserving order. *)
let project t s (r : eff_row) =
  List.filter
    (fun item -> match head_sym t item with Some s' -> Symbol.equal s s' | None -> false)
    r.eff_items

let remove_first p xs =
  let rec go acc = function
    | [] -> (None, List.rev acc)
    | x :: rest -> if p x then (Some x, List.rev_append acc rest) else go (x :: acc) rest
  in
  go [] xs

(* Substitute a row tail variable in a row (used when unifying binders). *)
let subst_row var replacement (r : eff_row) =
  let items = List.map (Core_term.subst var replacement) r.eff_items in
  let eff_items, eff_tail =
    match r.eff_tail with
    | Some x when Symbol.equal x var -> (
        match replacement with
        | CVar y -> (items, Some y)
        | CEffRow r' -> (items @ r'.eff_items, r'.eff_tail)
        | _ -> (items, None))
    | t -> (items, t)
  in
  { eff_items; eff_tail }

(* ------------------------------------------------------------------ *)
(* Unification core                                                    *)
(* ------------------------------------------------------------------ *)

(* Application spine: [f a1 .. ak] -> (f, args).   A bare meta is (CVar, []). *)
let spine tm =
  let rec go acc tm =
    match tm with CApp (f, _, a) -> go (a :: acc) f | head -> (head, acc)
  in
  go [] tm

type snapshot = {
  s_metas : (Symbol.t * meta * tm option) list;
  s_levels : (Symbol.t * level_meta * level option * int list) list;
  s_postponed : (Span.t * tm * tm) list;
}

let snapshot t =
  { s_metas = Hashtbl.fold (fun k v acc -> (k, v, v.m_sol) :: acc) t.metas [];
    s_levels = Hashtbl.fold (fun k v acc -> (k, v, v.lv_sol, v.lv_lower) :: acc) t.levels [];
    s_postponed = t.postponed }

let restore t s =
  Hashtbl.clear t.metas;
  List.iter (fun (k, meta, sol) -> meta.m_sol <- sol; Hashtbl.add t.metas k meta) s.s_metas;
  Hashtbl.clear t.levels;
  List.iter (fun (k, meta, sol, lower) ->
    meta.lv_sol <- sol;
    meta.lv_lower <- lower;
    Hashtbl.add t.levels k meta) s.s_levels;
  t.postponed <- s.s_postponed

let is_unsolved_meta t v =
  match Hashtbl.find_opt t.metas v with Some { m_sol = None; _ } -> true | _ -> false

let has_unsolved_in t tm =
  let found = ref false in
  iter_tm
    (fun x ->
      match x with
      | CVar v -> if is_unsolved_meta t v then found := true
      | CEffRow r ->
          (match r.eff_tail with Some v -> if is_unsolved_meta t v then found := true | None -> ())
      | _ -> ())
    tm;
  !found

let is_marker_item t item =
  match head_sym t item with
  | Some s -> Core_env.is_marker_sym (env t) s
  | None -> false

let meta_allowed_vars (m : meta) =
  List.fold_left
    (fun acc (b : binder) -> Symbol.Set.add b.var acc)
    Symbol.Set.empty m.m_scope

(* Can [m] be instantiated with [tm] without escaping its binder telescope?
   Rigid local variables must be in [m_scope]; an out-of-scope unsolved meta
   can be pruned to [m_scope] by [prune], exactly as in Miller-pattern
   solution. *)
let meta_scope_compatible t (m : meta) tm =
  let allowed = meta_allowed_vars m in
  let ok_var v =
    if Symbol.Set.mem v allowed then true
    else if Symbol.equal v m.m_sym then false
    else
      match Hashtbl.find_opt t.metas v with
      | Some mv when mv.m_sol = None -> true
      | _ -> false
  in
  Symbol.Set.for_all ok_var (fv_tm_scoped t (zonk t tm))

let meta_can_solve_to t (m : meta) tm =
  not (occurs m.m_sym tm) && meta_scope_compatible t m tm

(* [term_in_scope t allowed tm]: every free rigid variable is in [allowed],
   and any remaining free metavariable has already been restricted (by
   [prune] or by construction) to a scope contained in [allowed]. *)
let term_in_scope t allowed tm =
  let ok_var v =
    if Symbol.Set.mem v allowed then true
    else
      match Hashtbl.find_opt t.metas v with
      | Some m when m.m_sol = None ->
          Symbol.Set.subset (meta_allowed_vars m) allowed
      | _ -> false
  in
  Symbol.Set.for_all ok_var (fv_tm_scoped t tm)

let higher_kinded t m =
  match Nbe.whnf (env t) m.m_kind with CPi _ -> true | _ -> false

let rec unify_go ?(reduced = false) t span a0 b0 =
  let a = zonk t a0 and b = zonk t b0 in
  match a, b with
  | CVar v1, CVar v2 when Symbol.equal v1 v2 -> ()
  | _ ->
      let ha, ta = spine a and hb, tb = spine b in
      (match ha with
       | CVar v when is_unsolved_meta t v ->
           let m = Option.get (meta_of t v) in
           ignore tb;
           if ta = [] then commit t span m [] b
           else if higher_kinded t m then (
             match b with
             | CTyCon (hs, ls, hargs) when List.length hargs >= List.length ta ->
                 hkt_split t span m ta (CTyCon (hs, ls, hargs))
             | _ -> commit t span m ta b)
           else commit t span m ta b
       | _ -> (
           match hb with
           | CVar v when is_unsolved_meta t v ->
               let m = Option.get (meta_of t v) in
               if tb = [] then commit t span m [] a
               else if higher_kinded t m then
                 (match a with
                  | CTyCon (hs, ls, hargs) when List.length hargs >= List.length tb ->
                      hkt_split t span m tb (CTyCon (hs, ls, hargs))
                  | _ -> commit t span m tb a)
               else commit t span m tb a
           | _ -> unify_structural ~reduced t span a b))

(* §3.2.4: deterministic right-to-left HKT spine decomposition into a partial
   application of the nominal constructor. *)
and hkt_split t span m args rhs =
  match rhs with
  | CTyCon (hs, ls, hargs) when List.length hargs >= List.length args ->
      let k = List.length args in
      let rec take n acc xs =
        if n <= 0 then (List.rev acc, xs)
        else match xs with [] -> (List.rev acc, []) | x :: rest -> take (n - 1) (x :: acc) rest
      in
      let head_args, tail_args = take (List.length hargs - k) [] hargs in
      (* The meta stands for a type constructor: solve it to an eta-expanded
         type lambda rather than a partial [CTyCon], so later trait matching
         against a nominal constructor agrees with [eta_nominal]. *)
      let rec binders n kind acc =
        if n = 0 then Some (List.rev acc)
        else
          match Nbe.whnf (env t) kind with
          | CPi (b, _, ret) ->
              let v =
                Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local b.var.Symbol.orig_name
              in
              let b' = { b with var = v } in
              let ret' = Core_term.subst b.var (CVar v) ret in
              binders (n - 1) ret' ((b', CVar v) :: acc)
          | _ -> None
      in
      (match binders k m.m_kind [] with
      | None -> diagnostic span "higher-kinded metavariable has an incompatible kind"
      | Some bs ->
          let body = CTyCon (hs, ls, head_args @ List.map snd bs) in
          let lam = List.fold_right (fun (b, _) acc -> CLam (b, acc)) bs body in
          commit t span m [] lam;
          List.iter2 (fun x y -> unify_go t span x y) args tail_args)
  | _ -> commit t span m args rhs

and unify_structural ~reduced t span a b =
  let fail_or_retry msg =
    if reduced then
      if (not (has_unsolved_in t a)) && (not (has_unsolved_in t b)) && Nbe.conv (env t) a b
      then ()
      else diagnostic span msg
    else
      let a' = zonk t (Nbe.whnf (env t) a) in
      let b' = zonk t (Nbe.whnf (env t) b) in
      unify_go ~reduced:true t span a' b'
  in
  match a, b with
  | CSort s1, CSort s2 -> unify_sort t span s1 s2
  | CEffRow r1, CEffRow r2 -> unify_eff_row t span r1 r2
  | CTyCon (s1, l1, a1), CTyCon (s2, l2, a2) ->
      if not (Symbol.equal s1 s2) then
        fail_or_retry
          (Printf.sprintf "type constructor mismatch: %s vs %s"
             (Symbol.qualified s1) (Symbol.qualified s2))
      else (
        unify_level_lists t span l1 l2;
        unify_same_arity t span a1 a2)
  | CDataCon (s1, i1, a1), CDataCon (s2, i2, a2) ->
      if not (Symbol.equal s1 s2) then fail_or_retry "constructor mismatch"
      else (
        unify_same_arity t span i1 i2;
        unify_same_arity t span a1 a2)
  | CStruct (s1, l1, f1), CStruct (s2, l2, f2) ->
      if not (Symbol.equal s1 s2) then fail_or_retry "struct mismatch"
      else (
        unify_same_arity t span l1 l2;
        unify_same_arity t span f1 f2)
  | CTupleTy x1, CTupleTy x2 | CTuple x1, CTuple x2 -> unify_same_arity t span x1 x2
  | CTupleProj (x1, i1), CTupleProj (x2, i2) when i1 = i2 -> unify_go t span x1 x2
  | CProj { target = t1; struct_sym = s1; field_idx = i1 },
    CProj { target = t2; struct_sym = s2; field_idx = i2 }
    when Symbol.equal s1 s2 && i1 = i2 ->
      unify_go t span t1 t2
  | CApp (f1, q1, x1), CApp (f2, q2, x2) when q1 = q2 ->
      let snap = snapshot t in
      (try
         unify_go t span f1 f2;
         unify_go t span x1 x2
       with Diagnostic.Error _ when not reduced ->
         restore t snap;
         fail_or_retry "types do not unify")
  | CPi (b1, e1, r1), CPi (b2, e2, r2) ->
      if b1.qty <> b2.qty then diagnostic span "function quantity mismatch";
      unify_go t span b1.ty b2.ty;
      let e2 = subst_row b2.var (CVar b1.var) e2 in
      let r2 = Core_term.subst b2.var (CVar b1.var) r2 in
      unify_eff_row t span e1 e2;
      unify_go t span r1 r2
  | CLam (b1, r1), CLam (b2, r2) ->
      if b1.qty <> b2.qty then diagnostic span "lambda quantity mismatch";
      unify_go t span b1.ty b2.ty;
      unify_go t span r1 (Core_term.subst b2.var (CVar b1.var) r2)
  | CGlobal (s1, l1), CGlobal (s2, l2) ->
      if not (Symbol.equal s1 s2) then fail_or_retry "global mismatch"
      else unify_level_lists t span l1 l2
  | CLit lit1, CLit lit2 -> if lit1 <> lit2 then diagnostic span "literal mismatch"
  | CIntrinsic (i1, l1, a1), CIntrinsic (i2, l2, a2) ->
      if i1 <> i2 then fail_or_retry "intrinsic mismatch"
      else (
        unify_level_lists t span l1 l2;
        unify_same_arity t span a1 a2)
  | CMask { skip = k1; eff_sym = s1; eff_args = a1; body = b1 },
    CMask { skip = k2; eff_sym = s2; eff_args = a2; body = b2 } ->
      if not (Symbol.equal s1 s2) then diagnostic span "mask effect mismatch";
      if k1 <> k2 then diagnostic span "mask skip depth mismatch";
      unify_same_arity t span a1 a2;
      unify_go t span b1 b2
  | CHandle h1, CHandle h2 -> unify_handle t span (CHandle h1) (CHandle h2)
  | _ -> fail_or_retry "types do not unify"

and unify_handle t span a b =
  match a, b with
  | CHandle h1, CHandle h2 ->
      if List.length h1.handlers <> List.length h2.handlers then
        diagnostic span "handler count mismatch";
      unify_go t span h1.body h2.body;
      unify_go t span h1.body_ty h2.body_ty;
      unify_go t span h1.ans_ty h2.ans_ty;
      let ret_body2 = Core_term.subst h2.ret_var (CVar h1.ret_var) h2.ret_body in
      unify_go t span h1.ret_body ret_body2;
      List.iter2
        (fun (ha : c_eff_handler) (hb : c_eff_handler) ->
          if ha.tier <> hb.tier then diagnostic span "handler tier mismatch";
          if not (Symbol.equal ha.eff_sym hb.eff_sym) then
            diagnostic span "handler effect mismatch";
          unify_same_arity t span ha.eff_args hb.eff_args;
          if List.length ha.ops <> List.length hb.ops then
            diagnostic span "handler operation count mismatch";
          List.iter2
            (fun (oa : c_handler_op) (ob : c_handler_op) ->
              if oa.op_idx <> ob.op_idx then
                diagnostic span "handler operation mismatch";
              if List.length oa.params <> List.length ob.params then
                diagnostic span "handler parameter arity mismatch";
              let rec params ps1 ps2 sub =
                match ps1, ps2 with
                | [], [] -> sub
                | (v1, ty1) :: r1, (v2, ty2) :: r2 ->
                    let ty2 = apply_subst sub ty2 in
                    unify_go t span ty1 ty2;
                    params r1 r2 ((v2, CVar v1) :: sub)
                | _ -> diagnostic span "handler parameter arity mismatch"
              in
              let sub = params oa.params ob.params [] in
              let sub =
                match oa.k_mode, ob.k_mode with
                | KUnused, KUnused -> sub
                | KTail (v1, ty1), KTail (v2, ty2)
                | KScoped (v1, ty1), KScoped (v2, ty2)
                | KDetached (v1, ty1), KDetached (v2, ty2) ->
                    unify_go t span ty1 (apply_subst sub ty2);
                    (v2, CVar v1) :: sub
                | _ -> diagnostic span "handler continuation mode mismatch"
              in
              unify_go t span oa.body (apply_subst sub ob.body))
            ha.ops hb.ops)
        h1.handlers h2.handlers
  | _ -> diagnostic span "types do not unify"

and apply_subst sub tm =
  List.fold_left (fun acc (v, repl) -> Core_term.subst v repl acc) tm sub

and unify_same_arity t span xs ys =
  if List.length xs <> List.length ys then diagnostic span "arity mismatch";
  List.iter2 (fun x y -> unify_go t span x y) xs ys

and unify_level_lists t span xs ys =
  if List.length xs <> List.length ys then diagnostic span "level arity mismatch";
  List.iter2 (fun x y -> unify_level t span x y) xs ys

and unify_sort t span s1 s2 =
  match s1, s2 with
  | SType l1, SType l2 -> unify_level t span l1 l2
  | STrait l1, STrait l2 -> unify_level t span l1 l2
  | SEffect, SEffect | SEffects, SEffects | SLevel, SLevel -> ()
  | _ -> diagnostic span "sorts differ"

(* Pruning: a free variable of [rhs] outside [allowed] that is itself an
   unsolved meta is replaced by a fresh meta restricted to [allowed].  Any
   other escape makes the equation undecidable for now, so it blocks. *)
and prune t _span rhs allowed =
  let out = Symbol.Set.diff (fv_tm_scoped t rhs) allowed in
  if Symbol.Set.is_empty out then rhs
  else begin
    let subs = ref [] in
    Symbol.Set.iter
      (fun v ->
        match Hashtbl.find_opt t.metas v with
        | Some n when n.m_sol = None ->
            let scope =
              List.filter (fun (b : binder) -> Symbol.Set.mem b.var allowed) n.m_scope
            in
            let n' = mk_meta t ~scope n.m_span n.m_kind in
            n.m_sol <- Some (CVar n');
            subs := (v, CVar n') :: !subs
        | _ -> raise Blocked)
      out;
    List.fold_left (fun acc (v, repl) -> Core_term.subst v repl acc) rhs !subs
  end

(* Commit [?m args := rhs].  Non-pattern equations and out-of-scope rigid
   variables block instead of guessing. *)
and commit t span m args rhs =
  if occurs m.m_sym rhs then diagnostic span "type occurs check failed";
  if List.exists (fun a -> occurs m.m_sym a) args then
    diagnostic span "type occurs check failed";
  let vars = List.map (function CVar v -> v | _ -> raise Blocked) args in
  if List.length (List.sort_uniq Symbol.compare vars) <> List.length vars then raise Blocked;
  let allowed =
    if vars = [] then meta_allowed_vars m else Symbol.Set.of_list vars
  in
  let rhs = prune t span rhs allowed in
  if not (term_in_scope t allowed rhs) then raise Blocked;
  let binders =
    List.map
      (fun v ->
        match List.find_opt (fun (b : binder) -> Symbol.equal b.var v) m.m_scope with
        | Some b -> b
        | None -> raise Blocked)
      vars
  in
  let body = List.fold_right (fun b acc -> CLam (b, acc)) binders rhs in
  m.m_sol <- Some body;
  ping t

and solve_bare_meta t span (m : meta) rhs =
  if m.m_sol <> None then diagnostic span "metavariable is already solved";
  if occurs m.m_sym rhs then diagnostic span "type occurs check failed";
  let allowed = meta_allowed_vars m in
  let rhs = prune t span rhs allowed in
  if not (term_in_scope t allowed rhs) then
    diagnostic span "effect region variable escapes its lexical scope";
  m.m_sol <- Some rhs;
  ping t

(* Retry postponed equations until a full pass makes no progress. *)
and ping t =
  let progressed = ref true in
  while !progressed do
    progressed := false;
    let pending = List.rev t.postponed in
    t.postponed <- [];
    List.iter
      (fun (sp, a, b) ->
        try
          unify_go t sp a b;
          progressed := true
        with Blocked -> t.postponed <- (sp, a, b) :: t.postponed)
      pending
  done

(* ------------------------------------------------------------------ *)
(* Effect row unification (Leijen rows keyed by effect constructor)    *)
(* ------------------------------------------------------------------ *)

and unify_eff_row t span a b =
  let env = env t in
  let a = zonk_row t a and b = zonk_row t b in
  match a, b with
  | { eff_items = []; eff_tail = Some va }, _
    when tail_is_flex t (Some va) && not (occurs va (CEffRow b)) ->
      solve_row_meta t span va b;
      ping t
  | _, { eff_items = []; eff_tail = Some vb }
    when tail_is_flex t (Some vb) && not (occurs vb (CEffRow a)) ->
      solve_row_meta t span vb a;
      ping t
  | _ ->
      let local_arg_match aarg earg =
        let aarg = zonk t aarg and earg = zonk t earg in
        if Nbe.conv env aarg earg then true
        else
          let solve_meta_if meta_tm target =
            match zonk t meta_tm with
            | CVar ms -> (
                match meta_of t ms with
                | Some m when m.m_sol = None && meta_can_solve_to t m target ->
                    solve_bare_meta t span m target;
                    true
                | _ -> false)
            | _ -> false
          in
          solve_meta_if aarg earg || solve_meta_if earg aarg
      in
      let marker_match a b =
        if not (is_marker_item t a && is_marker_item t b) then false
        else
          match head_sym t a, head_sym t b with
          | Some sa, Some sb when Symbol.equal sa sb -> (
              match is_local_effect env a, is_local_effect env b with
              | Some aa, Some bb -> local_arg_match aa bb
              | None, None -> true
              | _ -> false)
          | _ -> false
      in
      let item_matches x y =
        if is_marker_item t x then marker_match x y
        else
          (not (is_marker_item t y)) && same_head t x y
      in
      let pending_a = ref [] in
      let remaining_b = ref b.eff_items in
      List.iter
        (fun item ->
          let found, rest =
            remove_first (fun x -> item_matches item x) !remaining_b
          in
          match found with
          | Some y ->
              remaining_b := rest;
              unify_effect_item t span item y
          | None -> pending_a := item :: !pending_a)
        a.eff_items;
      unify_eff_tails t span a.eff_tail b.eff_tail (List.rev !pending_a) !remaining_b

and unify_eff_tails t span ta tb pending_a pending_b =
  let no_left () =
    if pending_a <> [] || pending_b <> [] then diagnostic span "effect rows disagree"
  in
  match ta, tb with
  | None, None -> no_left ()
  | Some x, Some y when Symbol.equal x y -> no_left ()
  | Some x, Some y when tail_is_flex t (Some x) && tail_is_flex t (Some y) ->
      if pending_a = [] && pending_b = [] then begin
        solve_row_meta t span y { eff_items = []; eff_tail = Some x };
        ping t
      end
      else diagnostic span "effect rows disagree"
  | Some x, Some y when tail_is_flex t (Some x) ->
      if pending_a <> [] then diagnostic span "effect rows disagree";
      solve_row_meta t span x { eff_items = pending_b; eff_tail = Some y };
      ping t
  | Some x, Some y when tail_is_flex t (Some y) ->
      if pending_b <> [] then diagnostic span "effect rows disagree";
      solve_row_meta t span y { eff_items = pending_a; eff_tail = Some x };
      ping t
  | Some x, None ->
      if pending_a <> [] then diagnostic span "effect rows disagree";
      solve_row_meta t span x { eff_items = pending_b; eff_tail = None };
      ping t
  | None, Some y ->
      if pending_b <> [] then diagnostic span "effect rows disagree";
      solve_row_meta t span y { eff_items = pending_a; eff_tail = None };
      ping t
  | Some _, Some _ -> diagnostic span "effect rows disagree"

and unify_effect_item t span a b =
  match effect_head t a, effect_head t b with
  | Some (s1, ls1, args1), Some (s2, ls2, args2) ->
      if not (Symbol.equal s1 s2) then diagnostic span "effect heads differ";
      unify_level_lists t span ls1 ls2;
      if List.length args1 <> List.length args2 then
        diagnostic span "effect arguments differ in arity";
      List.iter2 (fun x y -> unify_go t span x y) args1 args2
  | _ -> unify_go t span a b

(* §2.3 rule 4 / §3.3.3: substitution-stable sub-effect judgement. *)
and sub_eff_row t span act exp =
  let act = zonk_row t act and exp = zonk_row t exp in
  let env = env t in
  let is_marker item =
    match head_sym t item with
    | Some s -> Core_env.is_marker_sym env s
    | None -> false
  in
  let is_local item = is_local_effect env item in
  let marker_items items = List.filter is_marker items in
  let local_arg_match aarg earg =
    let aarg = zonk t aarg and earg = zonk t earg in
    if Nbe.conv env aarg earg then true
    else
      let solve_meta_if meta_tm target =
        match zonk t meta_tm with
        | CVar ms -> (
            match meta_of t ms with
            | Some m when m.m_sol = None && meta_can_solve_to t m target ->
                solve_bare_meta t span m target;
                true
            | _ -> false)
        | _ -> false
      in
      solve_meta_if aarg earg || solve_meta_if earg aarg
  in
  let marker_match a b =
    if not (is_marker a && is_marker b) then false
    else
      match head_sym t a, head_sym t b with
      | Some sa, Some sb when Symbol.equal sa sb -> (
          match is_local a, is_local b with
          | Some aa, Some bb -> local_arg_match aa bb
          | None, None -> true
          | _ -> false)
      | _ -> false
  in
  let marker_covered item markers =
    List.exists (fun m -> marker_match item m) markers
  in
  let alg_head item =
    match head_sym t item with
    | Some s when not (Core_env.is_marker_sym env s) -> Some s
    | _ -> None
  in
  let heads_of items =
    List.fold_left
      (fun acc item ->
        match alg_head item with
        | Some s ->
            if List.exists (Symbol.equal s) acc then acc else acc @ [ s ]
        | None -> acc)
      [] items
  in
  let take n xs =
    let rec go n acc = function
      | _ when n <= 0 -> List.rev acc
      | [] -> List.rev acc
      | x :: rest -> go (n - 1) (x :: acc) rest
    in
    go n [] xs
  in
  let unify_prefixes a_items e_items =
    let heads = heads_of a_items in
    List.map
      (fun s ->
        let pa = project t s { eff_items = a_items; eff_tail = None } in
        let pe = project t s { eff_items = e_items; eff_tail = None } in
        let k = min (List.length pa) (List.length pe) in
        List.iter2 (fun x y -> unify_effect_item t span x y) (take k pa) (take k pe);
        (s, k))
      heads
  in
  let unify_algebraic_positionally a_items e_items =
    let heads = heads_of (a_items @ e_items) in
    List.iter
      (fun s ->
        let pa = project t s { eff_items = a_items; eff_tail = None } in
        let pe = project t s { eff_items = e_items; eff_tail = None } in
        if List.length pa <> List.length pe then
          diagnostic span
            "open effect rows must agree on every algebraic effect constructor";
        List.iter2 (fun x y -> unify_effect_item t span x y) pa pe)
      heads
  in
  let check_markers act_items exp_items =
    let exp_markers = marker_items exp_items in
    List.iter
      (fun item ->
        if is_marker item && not (marker_covered item exp_markers) then
          diagnostic span "effect row is missing a required marker effect")
      act_items
  in
  if act.eff_items = [] && act.eff_tail = None then ()
  else begin
    (* Scope-aware innermost lexical adsorption of `Local ?s` into the
       expected row's explicit Local markers. *)
    let exp_local_args =
      List.filter_map (fun item -> is_local item) exp.eff_items
    in
    List.iter
      (fun item ->
        match is_local item with
        | Some arg -> (
            match zonk t arg with
            | CVar ms -> (
                match Hashtbl.find_opt t.metas ms with
                | Some m when m.m_sol = None ->
                    if exp_local_args <> [] then begin
                      let chosen =
                        List.find_opt
                          (fun sk ->
                            let sk = zonk t sk in
                            Nbe.conv env sk (CVar ms) || meta_can_solve_to t m sk)
                          exp_local_args
                      in
                      match chosen with
                      | Some sk ->
                          let sk = zonk t sk in
                          if not (Nbe.conv env sk (CVar ms)) then
                            solve_bare_meta t span m sk
                      | None ->
                          if not (tail_is_flex t exp.eff_tail) then
                            diagnostic span
                              "effect row region escape: Local metavariable is not permitted by any enclosing Local region"
                    end
                    else if not (tail_is_flex t exp.eff_tail) then
                      diagnostic span
                        "effect row mismatch: expected row does not allow a Local region"
                | _ -> ())
            | _ -> ())
        | None -> ())
      act.eff_items;
    let act = zonk_row t act and exp = zonk_row t exp in
    let exp_tail_flex = tail_is_flex t exp.eff_tail in
    let solve_exp_tail_with_tail v residue tail =
      let m = Option.get (meta_of t v) in
      let eff_tail =
        match tail with
        | `Fresh -> Some (mk_meta t ~scope:m.m_scope span m.m_kind)
        | `Tail r -> Some r
      in
      solve_row_meta t span v { eff_items = residue; eff_tail };
      ping t
    in
    match act.eff_tail with
    | None -> (
        match exp.eff_tail with
        | Some v when exp_tail_flex ->
            let a_alg = List.filter (fun it -> alg_head it <> None) act.eff_items in
            let e_alg = List.filter (fun it -> alg_head it <> None) exp.eff_items in
            let matched = unify_prefixes a_alg e_alg in
            let matched_tbl = Hashtbl.create 8 in
            List.iter (fun (s, k) -> Hashtbl.replace matched_tbl s k) matched;
            let exp_markers = marker_items exp.eff_items in
            let seen = Hashtbl.create 8 in
            let residue =
              List.filter_map
                (fun item ->
                  match alg_head item with
                  | Some s ->
                      let seen_i =
                        Option.value (Hashtbl.find_opt seen s) ~default:0
                      in
                      Hashtbl.replace seen s (seen_i + 1);
                      let k =
                        Option.value (Hashtbl.find_opt matched_tbl s) ~default:0
                      in
                      if seen_i < k then None else Some item
                  | None ->
                      if is_marker item then
                        if marker_covered item exp_markers then None else Some item
                      else Some item)
                act.eff_items
            in
            if residue <> [] then solve_exp_tail_with_tail v residue `Fresh
        | _ ->
            check_markers act.eff_items exp.eff_items;
            let a_alg = List.filter (fun it -> alg_head it <> None) act.eff_items in
            let heads = heads_of a_alg in
            List.iter
              (fun s ->
                let pa = project t s { eff_items = act.eff_items; eff_tail = None } in
                let pe = project t s { eff_items = exp.eff_items; eff_tail = None } in
                if List.length pa > List.length pe then
                  diagnostic span "effect row is not a subrow";
                List.iter2
                  (fun x y -> unify_effect_item t span x y)
                  pa (take (List.length pa) pe))
              heads)
    | Some r_act -> (
        match exp.eff_tail with
        | Some v_e when exp_tail_flex ->
            if Symbol.equal r_act v_e then begin
              check_markers act.eff_items exp.eff_items;
              unify_algebraic_positionally act.eff_items exp.eff_items
            end
            else begin
              let heads = heads_of (exp.eff_items @ act.eff_items) in
              let matched_tbl = Hashtbl.create 8 in
              let act_flex = tail_is_flex t (Some r_act) in
              let extra_exp = ref [] in
              List.iter
                (fun s ->
                  let pe = project t s { eff_items = exp.eff_items; eff_tail = None } in
                  let pa = project t s { eff_items = act.eff_items; eff_tail = None } in
                  let k = min (List.length pe) (List.length pa) in
                  List.iter2
                    (fun x y -> unify_effect_item t span x y)
                    (take k pe) (take k pa);
                  Hashtbl.replace matched_tbl s k;
                  if List.length pe > List.length pa then
                    if not act_flex then
                      diagnostic span
                        "open effect rows must agree on every algebraic effect constructor"
                    else
                      extra_exp :=
                        !extra_exp
                        @ List.filteri (fun i _ -> i >= k) pe)
                heads;
              let exp_markers = marker_items exp.eff_items in
              let seen = Hashtbl.create 8 in
              let residue =
                List.filter_map
                  (fun item ->
                    match alg_head item with
                    | Some s ->
                        let seen_i =
                          Option.value (Hashtbl.find_opt seen s) ~default:0
                        in
                        Hashtbl.replace seen s (seen_i + 1);
                        let k =
                          Option.value (Hashtbl.find_opt matched_tbl s) ~default:0
                        in
                        if seen_i < k then None else Some item
                    | None ->
                        if is_marker item then
                          if marker_covered item exp_markers then None else Some item
                        else Some item)
                  act.eff_items
              in
              if !extra_exp = [] then
                solve_exp_tail_with_tail v_e residue (`Tail r_act)
              else begin
                (* The actual row's open tail is flexible: instantiate it to
                   supply the expected effects that are not yet explicit. *)
                let m_act = Option.get (meta_of t r_act) in
                let fresh = mk_meta t ~scope:m_act.m_scope span m_act.m_kind in
                solve_row_meta t span r_act
                  { eff_items = !extra_exp; eff_tail = Some fresh };
                solve_exp_tail_with_tail v_e residue (`Tail fresh)
              end
            end
        | Some r_exp when Symbol.equal r_act r_exp ->
            check_markers act.eff_items exp.eff_items;
            unify_algebraic_positionally act.eff_items exp.eff_items
        | _ -> diagnostic span "open effect rows must share their tail")
  end

(* Effect-row join for sequential composition.  Markers form sets (with
   nested distinct Local regions preserved in order); algebraic effects keep
   their stack order and are merged positionally using zip_longest. *)
and join_eff_row t span a b =
  let a = zonk_row t a and b = zonk_row t b in
  let env = env t in
  let is_marker item =
    match head_sym t item with
    | Some s -> Core_env.is_marker_sym env s
    | None -> false
  in
  let is_local item = is_local_effect env item in
  let result = ref [] in
  let append item = result := !result @ [ item ] in
  let local_arg_solved_merge s1 s2 =
    let s1 = zonk t s1 and s2 = zonk t s2 in
    if Nbe.conv env s1 s2 then Some s1
    else
      let solve_meta tm target =
        match tm with
        | CVar ms -> (
            match meta_of t ms with
            | Some m when m.m_sol = None && meta_can_solve_to t m target ->
                solve_bare_meta t span m target;
                Some (zonk t target)
            | _ -> None)
        | _ -> None
      in
      match solve_meta s1 s2 with
      | Some r -> Some r
      | None -> solve_meta s2 s1
  in
  let try_add_marker item =
    match is_local item with
    | Some arg ->
        let rec search = function
          | [] -> None
          | r :: rest -> (
              match is_local r with
              | Some rarg -> (
                  match local_arg_solved_merge rarg arg with
                  | Some _ -> Some r
                  | None -> search rest)
              | None -> search rest)
        in
        (match search !result with
         | Some _ -> ()
         | None -> append item)
    | None ->
        let exists =
          List.exists
            (fun r ->
              match head_sym t item, head_sym t r with
              | Some s1, Some s2 ->
                  Symbol.equal s1 s2 && is_marker r && is_local r = None
              | _ -> false)
            !result
        in
        if not exists then append item
  in
  let a_alg_by_head = Hashtbl.create 8 in
  List.iter
    (fun item ->
      if is_marker item then try_add_marker item
      else begin
        (match head_sym t item with
         | Some s ->
             let prev = Option.value (Hashtbl.find_opt a_alg_by_head s) ~default:[] in
             Hashtbl.replace a_alg_by_head s (prev @ [ item ])
         | None -> ());
        append item
      end)
    a.eff_items;
  let b_seen = Hashtbl.create 8 in
  List.iter
    (fun item ->
      if is_marker item then try_add_marker item
      else
        match head_sym t item with
        | Some s ->
            let i = Option.value (Hashtbl.find_opt b_seen s) ~default:0 in
            Hashtbl.replace b_seen s (i + 1);
            let a_list =
              Option.value (Hashtbl.find_opt a_alg_by_head s) ~default:[]
            in
            (match List.nth_opt a_list i with
             | Some a_item -> unify_effect_item t span a_item item
             | None -> append item)
        | None -> append item)
    b.eff_items;
  let tail =
    match a.eff_tail, b.eff_tail with
    | None, None -> None
    | Some x, Some y when Symbol.equal x y -> Some x
    | Some x, Some y when tail_is_flex t (Some x) && tail_is_flex t (Some y) ->
        solve_row_meta t span y { eff_items = []; eff_tail = Some x };
        Some x
    | Some _, Some _ -> diagnostic span "effect row join has incompatible tails"
    | (Some _ as x), None | None, (Some _ as x) -> x
  in
  let items = !result in
  let heads =
    List.fold_left
      (fun acc item ->
        match head_sym t item with
        | Some s ->
            if List.exists (Symbol.equal s) acc then acc else acc @ [ s ]
        | None -> acc)
      [] items
  in
  let grouped =
    List.concat_map
      (fun s ->
        List.filter
          (fun item ->
            match head_sym t item with
            | Some s' -> Symbol.equal s s'
            | None -> false)
          items)
      heads
  in
  let unheaded =
    List.filter
      (fun item ->
        match head_sym t item with
        | Some _ -> false
        | None -> true)
      items
  in
  ping t;
  { eff_items = List.map (zonk t) (grouped @ unheaded); eff_tail = tail }

(* ------------------------------------------------------------------ *)
(* Public entry points                                                 *)
(* ------------------------------------------------------------------ *)

let unify t span a b =
  try unify_go t span a b with Blocked -> t.postponed <- (span, a, b) :: t.postponed

(* Commit a fully solved trial equation, otherwise restore its working store. *)
let try_unify t span a b =
  let snap = snapshot t in
  let previous = List.length t.postponed in
  match unify t span a b with
  | () when List.length t.postponed <= previous -> true
  | () -> restore t snap; false
  | exception Diagnostic.Error _ -> restore t snap; false

let pending_count t = List.length t.postponed

(* End of a declaration group: retry, solve level metas, then reject any
   equation that never became decidable.  Term and row metas that remain are
   *not* defaulted here; [iter_unsolved] exposes them for generalisation and
   [check_no_metas] is the gate that stops them reaching [Core_ir]. *)
let finish t =
  ping t;
  finish_levels t;
  match List.rev t.postponed with
  | [] -> ()
  | (span, a, _) :: _ ->
      let tm = zonk t a in
      let shown =
        match tm with
        | CVar v -> Symbol.qualified v
        | CTyCon (s, _, _) -> Symbol.qualified s
        | _ -> "<term>"
      in
      diagnostic span
        (Printf.sprintf
           "unable to infer implicit type or index unambiguously (%s); add an explicit @Type annotation"
           shown)

(* No unsolved metavariable may appear in a checked term (§2.3 rule 1). *)
let check_no_metas t span tm =
  if has_unsolved_in t tm then
    diagnostic span "elaboration left an unresolved metavariable in the checked term"

(* Constraint-free effect rows default to the empty closed row (§3.3.4).
   Value and type metas are never defaulted. *)
let default_eff_rows t =
  Hashtbl.iter
    (fun _ m ->
      match m.m_kind, m.m_sol with
      | CSort SEffects, None -> m.m_sol <- Some (CEffRow Core_ir.empty_row)
      | _ -> ())
    t.metas;
  ping t

(* Introspection. *)
let iter_unsolved t f =
  Hashtbl.iter
    (fun _ m -> match m.m_sol with None -> f m.m_sym m.m_kind | Some _ -> ())
    t.metas

let kind_of_meta t sym = Option.map (fun m -> m.m_kind) (meta_of t sym)
let meta_scope t sym = Option.map (fun m -> m.m_scope) (meta_of t sym)
let meta_span t sym = Option.map (fun m -> m.m_span) (meta_of t sym)
