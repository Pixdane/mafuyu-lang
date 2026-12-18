(* Layer 2 §4.1: dependent pattern-matrix compilation (LYG + index pruning).

   The matrix is compiled into nested single-layer [CMatch] / [CMatchLit]
   nodes, one decision column at a time, preserving first-match order.

   Irrefutable columns (wildcards, variables, records, tuples) are never
   decision points: they are expanded into projections, and a variable whose
   column is destructured later is bound by a [CLet] to the reconstructed
   constructor value, so no user binding is lost.

   A constructor branch is refined exactly as [Core_lint] re-checks it: the
   constructor's own telescope is unified first-order with the scrutinee type.
   Flexible variables are the constructor's implicit index binders plus the
   outer variables occurring free in the scrutinee type; payload binders are
   rigid.  Branch binders are fresh copies (capture-avoiding) typed by the
   refinement substitution, which is also handed to the branch callbacks so
   the elaborator checks each right-hand side at the refined result type.
   A constructor whose return template provably clashes with the scrutinee is
   emitted in [impossible_ctors] with a re-verifiable witness.

   Guards compile through second-class join points ([CJoin]/[CJump]): the
   remaining rows become the join body and the guard becomes a [Bool] match
   whose [False] branch tail-jumps to it, so no scrutinee is destructured
   twice and no closure is allocated (02 §2.3 rule 6). *)

open Core_ir

type pat =
  | Wild
  | Var of Symbol.t
  | As of Symbol.t * pat
  | Ctor of Symbol.t * pat list
  | Lit of Literal.t
  | Tuple of pat list
  | Record of (int * pat) list

(* Refinement: outer rigid variables that index equations solve. *)
type subst = (Symbol.t * tm) list

let apply_all (subst : subst) tm =
  List.fold_left (fun t (v, r) -> Core_term.subst v r t) tm subst

type binding = { b_sym : Symbol.t; b_qty : qty; b_term : tm; b_ty : tm }

(* [r_lets] carries bindings for variables whose column was destructured:
   they are wrapped around the right-hand side at the leaf.
   [r_scope] carries fresh existential/implicit binders introduced by
   destructuring GADT/indexed constructors so RHS elaboration has them in scope. *)
type row = {
  r_pats : pat list;
  r_lets : (Symbol.t * tm * tm) list;
  r_scope : binder list;
  r_guard : subst -> binding list -> (tm * eff_row) option;
  r_rhs : subst -> binding list -> tm -> tm * eff_row;
}

type config = {
  cx_env : Core_env.t;
  cx_span : Span.t;
  cx_bool_ty : tm;
}

let fail cx msg = Diagnostic.raise_error Diagnostic.Elaborate cx.cx_span msg
let fresh name = Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local name

(* Sequential effect union, as reconstruction not sub-effecting. *)
let union_row env (a : eff_row) (b : eff_row) =
  let items =
    List.fold_left
      (fun acc item ->
        if List.exists (fun x -> Nbe.conv env x item) acc then acc
        else acc @ [ item ])
      a.eff_items b.eff_items
  in
  let eff_tail =
    match (a.eff_tail, b.eff_tail) with
    | None, None -> None
    | Some x, None | None, Some x -> Some x
    | Some x, Some y ->
        if Symbol.equal x y then Some x
        else
          Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
            "sequential effect union has two different open row tails"
  in
  { eff_items = items; eff_tail }

(* ------------------------------------------------------------------ *)
(* First-order index refinement                                       *)
(* ------------------------------------------------------------------ *)

let occurs v tm = Symbol.Set.mem v (Core_term.free_vars tm)

let refine_env ~env ~span ~flexible ~rigid ~ret ~scrut =
  let sigma : subst ref = ref [] in
  let conflict = ref None in
  let is_flex v = List.exists (Symbol.equal v) flexible in
  let is_rigid v = List.exists (Symbol.equal v) rigid in
  let subst_now t = apply_all !sigma t in
  let fail msg = Diagnostic.raise_error Diagnostic.Elaborate span msg in
  let assign v other =
    if occurs v other then
      fail
        (Printf.sprintf "circular index equation for %s" (Symbol.qualified v))
    else if is_flex v && not (is_rigid v) then begin
      sigma := (v, other) :: !sigma;
      (* Existing solutions may mention [v]. *)
      sigma := List.map (fun (w, t) -> (w, Core_term.subst v other t)) !sigma;
      true
    end
    else false
  in
  (* Nat indices normalize to offsets [k + neutral].  Refine variable bases
     arithmetically instead of failing when offsets differ. *)
  let nat_shape tm =
    match tm with
    | Core_ir.CLit (Literal.LNat z) -> Some (z, None)
    | Core_ir.CIntrinsic
        (Intrinsic_id.Nat_add, [], [ Core_ir.CLit (Literal.LNat k); base ]) ->
        Some (k, Some base)
    | Core_ir.CDataCon (c, _, []) when Core_env.lang env Lang_item.Nat_zero = Some c ->
        Some (Z.zero, None)
    | Core_ir.CDataCon (c, _, [ base ]) when Core_env.lang env Lang_item.Nat_succ = Some c ->
        Some (Z.one, Some base)
    | _ -> None
  in
  let shifted diff base =
    if Z.equal diff Z.zero then
      match base with None -> Core_ir.CLit (Literal.LNat Z.zero) | Some u -> u
    else
      match base with
      | None -> Core_ir.CLit (Literal.LNat diff)
      | Some u ->
          Core_ir.CIntrinsic
            (Intrinsic_id.Nat_add, [], [ Core_ir.CLit (Literal.LNat diff); u ])
  in
  let rec try_nat x y =
    match (nat_shape x, nat_shape y) with
    | Some (k1, b1), Some (k2, b2) ->
        if Z.equal k1 k2 then (
          match (b1, b2) with
          | None, None -> true
          | Some u1, Some u2 -> go u1 u2; true
          | _ -> false)
        else
          let side1 =
            match b1 with
            | Some (Core_ir.CVar v) when Z.geq k2 k1 ->
                assign v (shifted (Z.sub k2 k1) b2)
            | _ -> false
          in
          if side1 then true
          else
            (match b2 with
             | Some (Core_ir.CVar v) when Z.geq k1 k2 ->
                 assign v (shifted (Z.sub k1 k2) b1)
             | _ -> false)
    | _ -> false
  and go x y =
    if !conflict <> None then ()
    else
      let x = Nbe.whnf env (subst_now x) in
      let y = Nbe.whnf env (subst_now y) in
      if Nbe.conv env x y then ()
      else
        match (x, y) with
        | CVar v, _ | _, CVar v -> (
            let other = if x = CVar v then y else x in
            if not (assign v other) then fallback x y)
        | CTyCon (s1, _, a1), CTyCon (s2, _, a2)
          when Symbol.equal s1 s2 && List.length a1 = List.length a2 ->
            List.iter2 go a1 a2
        | CDataCon (s1, _, a1), CDataCon (s2, _, a2)
          when Symbol.equal s1 s2 && List.length a1 = List.length a2 ->
            List.iter2 go a1 a2
        | CTupleTy a, CTupleTy b when List.length a = List.length b ->
            List.iter2 go a b
        | _ -> if not (try_nat x y) then fallback x y
  and fallback x y =
    match Decide.disjoint env x y with
    | Some w -> if !conflict = None then conflict := Some w
    | None ->
        fail
          "dependent index mismatch: a constructor index equation is neither \
           satisfied nor provably disjoint, so the branch cannot be refined"
  in
  go ret scrut;
  match !conflict with Some w -> `Impossible w | None -> `Refined (List.rev !sigma)

let refine cx ~flexible ~rigid ~ret ~scrut =
  refine_env ~env:cx.cx_env ~span:cx.cx_span ~flexible ~rigid ~ret ~scrut

(* ------------------------------------------------------------------ *)
(* Matrix helpers                                                     *)
(* ------------------------------------------------------------------ *)

let rec filter_map2 f xs ys =
  match (xs, ys) with
  | [], [] -> []
  | x :: xs, y :: ys -> (
      match f x y with Some z -> z :: filter_map2 f xs ys | None -> filter_map2 f xs ys)
  | _ -> invalid_arg "Pattern_elab.filter_map2"

let split_at n xs =
  let rec go i acc = function
    | rest when i = 0 -> (List.rev acc, rest)
    | [] -> (List.rev acc, [])
    | x :: rest -> go (i - 1) (x :: acc) rest
  in
  go n [] xs

let splice j repl pats =
  let before, rest = split_at j pats in
  before @ repl @ match rest with _ :: tl -> tl | [] -> []

let remove_at j xs =
  let before, rest = split_at j xs in
  match rest with _ :: tl -> before @ tl | [] -> before

let replace_at j repl xs =
  let before, rest = split_at j xs in
  before @ repl @ match rest with _ :: tl -> tl | [] -> []

let pat_at j (r : row) = List.nth_opt r.r_pats j

let rec irrefutable = function
  | Wild | Var _ | Tuple _ | Record _ -> true
  | As (_, p) -> irrefutable p
  | Ctor _ | Lit _ -> false

(* Strip `x @ p` aliases at the current matrix columns, recording the alias
   binding as a [CLet] around the leaf.  Recursive [compile] invocations
   normalize freshly spliced constructor/tuple/record columns. *)
let normalize_as cols rows =
  let strip term ty p =
    let rec go acc = function
      | As (v, inner) -> go ((v, term, ty) :: acc) inner
      | p -> (p, acc)
    in
    go [] p
  in
  List.map
    (fun (r : row) ->
      let aliases = ref [] in
      let pats =
        List.mapi
          (fun j p ->
            match List.nth_opt cols j with
            | None -> p
            | Some (term, ty) ->
                let p', binds = strip term ty p in
                aliases := !aliases @ binds;
                p')
          r.r_pats
      in
      { r with r_pats = pats; r_lets = !aliases @ r.r_lets })
    rows

let all_irrefutable r = List.for_all irrefutable r.r_pats

(* Leftmost column some row destructures. *)
let decision_column rows =
  match rows with
  | [] -> None
  | first :: _ ->
      let width = List.length first.r_pats in
      let rec go j =
        if j >= width then None
        else if
          List.exists
            (fun r ->
              match pat_at j r with
              | Some p -> not (irrefutable p)
              | None -> false)
            rows
        then Some j
        else go (j + 1)
      in
      go 0

(* ------------------------------------------------------------------ *)
(* Nominal / literal classification                                   *)
(* ------------------------------------------------------------------ *)

let nominal_of cx ty =
  match Nbe.whnf cx.cx_env ty with
  | CTyCon (s, _, args) ->
      Option.map
        (fun n -> (n, args))
        (Core_env.find_nominal cx.cx_env s)
  | _ -> None

let same_nominal cx ty sym =
  match nominal_of cx ty with
  | Some (n, _) -> Symbol.equal n.nominal_sym sym
  | None -> false

let is_nat cx ty =
  match Core_env.lang cx.cx_env Lang_item.Nat_type with
  | Some nat -> same_nominal cx ty nat
  | None -> false

let literal_kind cx ty =
  let test id kind =
    match Core_env.intrinsic cx.cx_env id with
    | Some s when same_nominal cx ty s -> Some kind
    | _ -> None
  in
  match test Intrinsic_id.Ty_int `Int with
  | Some k -> Some k
  | None -> (
      match test Intrinsic_id.Ty_float `Float with
      | Some k -> Some k
      | None -> (
          match test Intrinsic_id.Ty_char `Char with
          | Some k -> Some k
          | None -> test Intrinsic_id.Ty_string `String))

let lit_matches kind l =
  match (kind, l) with
  | `Int, Literal.LInt _ -> true
  | `Float, Literal.LFloat _ -> true
  | `Char, Literal.LChar _ -> true
  | `String, Literal.LString _ -> true
  | _ -> false

(* `Nat` literals become `Zero` / `Succ` constructor patterns, reached through
   the [nat_zero] / [nat_succ] lang items, never by name. *)
let nat_pattern cx k =
  match
    (Core_env.lang cx.cx_env Lang_item.Nat_zero,
     Core_env.lang cx.cx_env Lang_item.Nat_succ)
  with
  | Some zero, Some succ ->
      let rec build n =
        if Z.equal n Z.zero then Some (Ctor (zero, []))
        else if Z.sign n < 0 then None
        else Option.map (fun p -> Ctor (succ, [ p ])) (build (Z.pred n))
      in
      build k
  | _ -> None

(* ------------------------------------------------------------------ *)
(* Leaf compilation                                                   *)
(* ------------------------------------------------------------------ *)

let bindings_of (r : row) cols =
  let rec go pats cols acc =
    match (pats, cols) with
    | p :: ps, (term, ty) :: cs ->
        let acc =
          match p with
          | Var s -> { b_sym = s; b_qty = QOmega; b_term = term; b_ty = ty } :: acc
          | Wild | As (_, _) | Ctor _ | Lit _ | Tuple _ | Record _ -> acc
        in
        go ps cs acc
    | _, _ -> List.rev acc
  in
  let binds = go r.r_pats cols [] in
  let scope_binds =
    List.map
      (fun (b : binder) ->
        { b_sym = b.var; b_qty = b.qty; b_term = CVar b.var; b_ty = b.ty })
      r.r_scope
  in
  (* Existential constructor binders come first, followed by reconstructed
     constructor values and leaf pattern variables. *)
  scope_binds
  @ List.fold_right
      (fun (v, term, ty) acc ->
        { b_sym = v; b_qty = QOmega; b_term = term; b_ty = ty } :: acc)
      r.r_lets binds

let wrap_lets (r : row) t =
  List.fold_right
    (fun (v, term, ty) acc ->
      CLet { var = v; qty = QOmega; ty; rhs = term; body = acc })
    r.r_lets t

let rec leaves cx cols rows sigma result =
  match rows with
  | [] ->
      fail cx "match is not exhaustive: no pattern row covers the remaining case"
  | row :: rest ->
      let binds = bindings_of row cols in
      let rhs, rhs_eff = row.r_rhs sigma binds result in
      (match row.r_guard sigma binds with
      | None -> (wrap_lets row rhs, rhs_eff)
      | Some (guard, guard_eff) ->
          if rest = [] then
            fail cx
              "a guarded pattern row with no fallback row makes the match \
               partial; add a catch-all row";
          let fallback, fallback_eff = leaves cx cols rest sigma result in
          let true_sym, false_sym = bool_ctors cx in
          let label = fresh "guard_fallback" in
          let join_eff = union_row cx.cx_env (union_row cx.cx_env guard_eff rhs_eff)
              fallback_eff in
          let b =
            { var = fresh "guard"; qty = QOmega; info = BExplicit;
              ty = cx.cx_bool_ty }
          in
          ( CJoin
              {
                label;
                params = [];
                join_ty = result;
                join_eff;
                join_body = fallback;
                rest =
                  wrap_lets row
                    (CMatch
                       {
                         scrut = guard;
                         scrut_ty = cx.cx_bool_ty;
                         motive = CLam (b, result);
                         branches =
                           [
                             { ctor_sym = true_sym; bound_vars = []; rhs };
                             { ctor_sym = false_sym; bound_vars = [];
                               rhs = CJump (label, []) };
                           ];
                         impossible_ctors = [];
                       });
              },
            join_eff ))

and bool_ctors cx =
  match nominal_of cx cx.cx_bool_ty with
  | Some ({ nominal_kind = Enum [ f; t ]; _ }, _)
    when List.length
           (match Core_env.lang cx.cx_env Lang_item.Bool_type with
            | Some b -> [ b ]
            | None -> []) > 0 ->
      (* Spec 05 §3.1 declares `Bool = False | True`, so the first constructor
         is [False] and the second is [True]. *)
      (t.ctor_sym, f.ctor_sym)
  | _ -> fail cx "the Bool type is not a two-constructor enumeration"

(* ------------------------------------------------------------------ *)
(* Irrefutable expansion (records and tuples)                          *)
(* ------------------------------------------------------------------ *)

let field_projections cx ~nominal ~nominal_args ~term fields indices =
  let is_level (b : binder) =
    match Nbe.whnf cx.cx_env b.ty with CSort SLevel -> true | _ -> false
  in
  let params = List.filter (fun b -> not (is_level b)) nominal.nominal_params in
  let param_subst =
    if List.length params = List.length nominal_args then
      List.map2 (fun (b : binder) arg -> (b.var, arg)) params nominal_args
    else []
  in
  List.map
    (fun i ->
      let f = List.nth fields i in
      let prior_subst =
        List.mapi
          (fun k (pf : field) ->
            ( pf.field_binder.var,
              CProj
                {
                  target = term;
                  struct_sym = nominal.nominal_sym;
                  field_idx = k;
                } ))
          (List.filteri (fun k _ -> k < i) fields)
      in
      let ty = apply_all (prior_subst @ param_subst) f.field_binder.ty in
      ( CProj
          { target = term; struct_sym = nominal.nominal_sym; field_idx = i },
        ty ))
    indices

let struct_reconstruct ~nominal ~nominal_args ~term =
  let fields =
    List.mapi
      (fun i (_ : field) ->
        CProj
          { target = term; struct_sym = nominal.nominal_sym; field_idx = i })
      (match nominal.nominal_kind with
      | Struct fs | Trait fs -> fs
      | _ -> [])
  in
  CStruct (nominal.nominal_sym, nominal_args, fields)

(* Replace a term by another wherever it occurs syntactically.  Column terms
   are variables or projections, so structural identity is exactly the
   dependency we need to reflect into the match motive. *)
let rec replace_term ~key ~repl tm =
  if tm = key then repl
  else
    let r = replace_term ~key ~repl in
    let rrow eff = { eff with eff_items = List.map r eff.eff_items } in
    let rb (b : binder) = { b with ty = r b.ty } in
    match tm with
    | CVar _ | CGlobal _ | CSort _ | CLit _ -> tm
    | CEffRow eff -> CEffRow (rrow eff)
    | CPi (b, eff, ret) -> CPi (rb b, rrow eff, r ret)
    | CLam (b, body) -> CLam (rb b, r body)
    | CApp (f, q, a) -> CApp (r f, q, r a)
    | CLet l -> CLet { l with ty = r l.ty; rhs = r l.rhs; body = r l.body }
    | CLetRec (bs, body) ->
        CLetRec (List.map (fun (v, ty, rhs) -> (v, r ty, r rhs)) bs, r body)
    | CJoin j ->
        CJoin
          {
            j with
            params = List.map (fun (v, q, ty) -> (v, q, r ty)) j.params;
            join_ty = r j.join_ty;
            join_eff = rrow j.join_eff;
            join_body = r j.join_body;
            rest = r j.rest;
          }
    | CJump (l, args) -> CJump (l, List.map r args)
    | CTupleTy xs -> CTupleTy (List.map r xs)
    | CTuple xs -> CTuple (List.map r xs)
    | CTupleProj (t, i) -> CTupleProj (r t, i)
    | CTyCon (s, lvls, args) -> CTyCon (s, lvls, List.map r args)
    | CDataCon (s, idx, args) -> CDataCon (s, List.map r idx, List.map r args)
    | CStruct (s, idx, fields) -> CStruct (s, List.map r idx, List.map r fields)
    | CProj p -> CProj { p with target = r p.target }
    | CMatch m ->
        CMatch
          {
            m with
            scrut = r m.scrut;
            scrut_ty = r m.scrut_ty;
            motive = r m.motive;
            branches =
              List.map
                (fun (b : c_branch) ->
                  {
                    b with
                    bound_vars =
                      List.map (fun (v, q, ty) -> (v, q, r ty)) b.bound_vars;
                    rhs = r b.rhs;
                  })
                m.branches;
          }
    | CMatchLit m ->
        CMatchLit
          {
            scrut = r m.scrut;
            ty = r m.ty;
            cases = List.map (fun (l, rhs) -> (l, r rhs)) m.cases;
            default = r m.default;
          }
    | CPerform p ->
        CPerform
          {
            p with
            eff_args = List.map r p.eff_args;
            args = List.map r p.args;
          }
    | CHandle h ->
        CHandle
          {
            handlers =
              List.map
                (fun (hd : c_eff_handler) ->
                  {
                    hd with
                    eff_args = List.map r hd.eff_args;
                    ops =
                      List.map
                        (fun (o : c_handler_op) ->
                          {
                            o with
                            params = List.map (fun (v, ty) -> (v, r ty)) o.params;
                            k_mode =
                              (match o.k_mode with
                              | KUnused -> KUnused
                              | KTail (v, ty) -> KTail (v, r ty)
                              | KScoped (v, ty) -> KScoped (v, r ty)
                              | KDetached (v, ty) -> KDetached (v, r ty));
                            body = r o.body;
                          })
                        hd.ops;
                  })
                h.handlers;
            body = r h.body;
            body_ty = r h.body_ty;
            ans_ty = r h.ans_ty;
            ret_var = h.ret_var;
            ret_body = r h.ret_body;
          }
    | CMask m -> CMask { m with eff_args = List.map r m.eff_args; body = r m.body }
    | CIntrinsic (i, lvls, args) -> CIntrinsic (i, lvls, List.map r args)

let rec expand_irrefutable cx cols rows sigma result =
  let rows = normalize_as cols rows in
  let width = List.length cols in
  let rec find j =
    if j >= width then None
    else
      let has_record =
        List.exists
          (fun r ->
            match pat_at j r with Some (Record _) -> true | _ -> false)
          rows
      in
      let has_tuple =
        List.exists
          (fun r -> match pat_at j r with Some (Tuple _) -> true | _ -> false)
          rows
      in
      if has_record || has_tuple then Some j else find (j + 1)
  in
  match find 0 with
  | None -> `Stable (cols, rows, sigma, result)
  | Some j -> (
      let term, ty = List.nth cols j in
      let rec_ps = List.filter_map (fun r -> match pat_at j r with
        | Some (Record _ as p) -> Some p | _ -> None) rows in
      let tup_ps = List.filter_map (fun r -> match pat_at j r with
        | Some (Tuple _ as p) -> Some p | _ -> None) rows in
      match (rec_ps, tup_ps) with
      | _ :: _, _ -> (
          match nominal_of cx ty with
          | Some (nominal, nominal_args) -> (
              match nominal.nominal_kind with
              | Struct fields | Trait fields ->
                  let indices' =
                    List.sort_uniq compare
                      (List.concat_map
                         (fun p ->
                           match p with
                           | Record fs -> List.map fst fs
                           | _ -> [])
                         rec_ps)
                  in
                  List.iter
                    (fun i ->
                      if i < 0 || i >= List.length fields then
                        fail cx "record pattern names a field outside the structure")
                    indices';
                  let cols' = field_projections cx ~nominal ~nominal_args ~term fields indices' in
                  let value = struct_reconstruct ~nominal ~nominal_args ~term in
                  let result =
                    replace_term ~key:term ~repl:value result
                  in
                  let rows' =
                    List.map
                      (fun r ->
                        match pat_at j r with
                        | Some (Record fs) ->
                            let ps =
                              List.map
                                (fun i ->
                                  Option.value (List.assoc_opt i fs) ~default:Wild)
                                indices'
                            in
                            { r with r_pats = splice j ps r.r_pats }
                        | Some (Var v) ->
                            {
                              r with
                              r_pats =
                                splice j
                                  (List.map (fun _ -> Wild) indices')
                                  r.r_pats;
                              r_lets =
                                (v, value, ty) :: r.r_lets;
                            }
                        | Some Wild | None ->
                            { r with
                              r_pats =
                                splice j (List.map (fun _ -> Wild) indices')
                                  r.r_pats }
                        | Some _ -> r)
                      rows
                  in
                  expand_irrefutable cx (replace_at j cols' cols) rows' sigma
                    result
              | _ ->
                  fail cx
                    "a record pattern requires a nominal structure or trait")
          | None ->
              fail cx "a record pattern requires a nominal structure at that column")
      | [], _ :: _ -> (
          match Nbe.whnf cx.cx_env ty with
          | CTupleTy tys ->
              let cols' =
                List.mapi (fun i t -> (CTupleProj (term, i), t)) tys
              in
              let value =
                CTuple (List.mapi (fun i _ -> CTupleProj (term, i)) tys)
              in
              let result = replace_term ~key:term ~repl:value result in
              let rows' =
                List.map
                  (fun r ->
                    match pat_at j r with
                    | Some (Tuple ps) ->
                        if List.length ps <> List.length tys then
                          fail cx
                            "tuple pattern arity does not match the tuple type";
                        { r with r_pats = splice j ps r.r_pats }
                    | Some (Var v) ->
                        { r with
                          r_pats = splice j (List.map (fun _ -> Wild) tys) r.r_pats;
                          r_lets = (v, value, ty) :: r.r_lets }
                    | Some Wild | None ->
                        { r with
                          r_pats = splice j (List.map (fun _ -> Wild) tys) r.r_pats }
                    | Some _ -> r)
                  rows
              in
              expand_irrefutable cx (replace_at j cols' cols) rows' sigma result
          | _ -> fail cx "a tuple pattern requires a tuple type at that column")
      | [], [] -> `Stable (cols, rows, sigma, result))

(* ------------------------------------------------------------------ *)
(* Constructor and literal decisions                                  *)
(* ------------------------------------------------------------------ *)

let clone_binder counter (b : binder) =
  incr counter;
  let v = fresh (Printf.sprintf "%s#%d" b.var.orig_name !counter) in
  { b with var = v }

let concrete cx ctors =
  (* A constructor branch guard: [reachable] is decided per row. *)
  ignore cx;
  ctors

let rec compile cx cols rows sigma result =
  let rows = normalize_as cols rows in
  match rows with
  | [] ->
      fail cx "match is not exhaustive: no pattern row remains"
  | _ -> (
      match expand_irrefutable cx cols rows sigma result with
      | `Stable (cols, rows, sigma, result) ->
          if List.for_all all_irrefutable rows then
            leaves cx cols rows sigma result
          else (
            match decision_column rows with
            | None -> leaves cx cols rows sigma result
            | Some j ->
                let pats = List.filter_map (fun r -> pat_at j r) rows in
                if List.exists (function Ctor _ -> true | _ -> false) pats then
                  compile_ctor cx j cols rows sigma result
                else
                  let _, ty = List.nth cols j in
                  if is_nat cx ty then compile_nat cx j cols rows sigma result
                  else compile_lit cx j cols rows sigma result))

and compile_nat cx j cols rows sigma result =
  let rewritten =
    List.map
      (fun r ->
        match pat_at j r with
        | Some (Lit (Literal.LNat k)) -> (
            match nat_pattern cx k with
            | Some p -> { r with r_pats = splice j [ p ] r.r_pats }
            | None -> fail cx "negative literal in a Nat pattern")
        | _ -> r)
      rows
  in
  if
    List.exists
      (fun r -> match pat_at j r with Some (Lit _) -> true | _ -> false)
      rewritten
  then fail cx "a Nat column only accepts Nat literal patterns"
  else compile cx cols rewritten sigma result

and compile_lit cx j cols rows sigma result =
  let term, ty = List.nth cols j in
  let kind =
    match literal_kind cx ty with
    | Some k -> k
    | None ->
        fail cx
          "literal patterns require an Int, Float, Char or String column; Nat \
           and Bool must be matched with their constructors"
  in
  let lits =
    List.filter_map
      (fun r -> match pat_at j r with Some (Lit l) -> Some l | _ -> None)
      rows
  in
  List.iter
    (fun l ->
      if not (lit_matches kind l) then
        fail cx "literal pattern does not have the column's primitive type")
    lits;
  let has_default =
    List.exists
      (fun r ->
        match pat_at j r with
        | Some Wild | Some (Var _) | None -> true
        | _ -> false)
      rows
  in
  if not has_default then
    fail cx "match is not exhaustive: literal patterns need a catch-all row";
  let uniq = List.sort_uniq compare lits in
  let cases =
    List.map
      (fun lit ->
        let sub_rows =
          List.filter_map
            (fun r ->
              match pat_at j r with
              | Some (Lit l) when l = lit ->
                  Some { r with r_pats = splice j [] r.r_pats }
              | Some Wild | None ->
                  Some { r with r_pats = splice j [] r.r_pats }
              | Some (Var v) ->
                  Some
                    {
                      r with
                      r_pats = splice j [] r.r_pats;
                      r_lets = (v, CLit lit, ty) :: r.r_lets;
                    }
              | Some _ -> None)
            rows
        in
        let rhs, eff = compile cx (remove_at j cols) sub_rows sigma result in
        (lit, rhs, eff))
      uniq
  in
  let default_rows =
    List.filter_map
      (fun r ->
        match pat_at j r with
        | Some Wild | None -> Some { r with r_pats = splice j [] r.r_pats }
        | Some (Var v) ->
            Some
              {
                r with
                r_pats = splice j [] r.r_pats;
                r_lets = (v, term, ty) :: r.r_lets;
              }
        | Some _ -> None)
      rows
  in
  let default, default_eff =
    compile cx (remove_at j cols) default_rows sigma result
  in
  let eff =
    List.fold_left
      (fun acc (_, _, e) -> union_row cx.cx_env acc e)
      default_eff cases
  in
  ( CMatchLit
      {
        scrut = term;
        ty = result;
        cases = List.map (fun (l, rhs, _) -> (l, rhs)) cases;
        default;
      },
    eff )

and compile_ctor cx j cols rows sigma result =
  let term, ty = List.nth cols j in
  match nominal_of cx ty with
  | Some ({ nominal_kind = Enum ctors; _ }, _) ->
      ignore (concrete cx ctors);
      if ctors = [] then begin
        (* Empty elimination (e.g. Void). *)
        let b = { var = fresh "scrut"; qty = QOmega; info = BExplicit; ty } in
        ( CMatch
            {
              scrut = term;
              scrut_ty = ty;
              motive = CLam (b, replace_term ~key:term ~repl:(CVar b.var) result);
              branches = [];
              impossible_ctors = [];
            },
          empty_row )
      end
      else begin
        let outer_fv = Core_term.free_vars ty in
        let reachable (c : constructor) =
          List.exists
            (fun r ->
              match pat_at j r with
              | Some (Ctor (k, _)) -> Symbol.equal k c.ctor_sym
              | Some (As _) | Some (Lit _) | Some (Tuple _) | Some (Record _) -> false
              | Some Wild | Some (Var _) | None -> true)
            rows
        in
        let outcomes =
          List.map
            (fun (c : constructor) ->
              let implicit_names =
                List.map (fun (b : binder) -> b.var) c.ctor_implicits
              in
              let flexible =
                implicit_names @ Symbol.Set.elements outer_fv
              in
              let rigid =
                List.map (fun (b : binder) -> b.var) c.ctor_args
              in
              match
                refine cx ~flexible ~rigid ~ret:c.ctor_ret ~scrut:ty
              with
              | `Impossible w -> `Impossible w
              | `Refined s -> `Reachable s)
            ctors
        in
        let missing =
          filter_map2
            (fun (c : constructor) o ->
              match o with
              | `Reachable _ when not (reachable c) -> Some c.ctor_sym
              | _ -> None)
            ctors outcomes
        in
        if missing <> [] then
          fail cx
            (Printf.sprintf
               "match is not exhaustive: constructor %s is not covered"
               (String.concat ", " (List.map Symbol.qualified missing)));
        let impossible =
          filter_map2
            (fun (c : constructor) o ->
              match o with
              | `Impossible w -> Some (c.ctor_sym, w)
              | _ -> None)
            ctors outcomes
        in
        let built =
          filter_map2
            (fun (c : constructor) o ->
              match o with
              | `Reachable s when reachable c ->
                  Some (branch cx j cols rows sigma result s c)
              | _ -> None)
            ctors outcomes
        in
        let b = { var = fresh "scrut"; qty = QOmega; info = BExplicit; ty } in
        let eff =
          List.fold_left
            (fun acc (_, e) -> union_row cx.cx_env acc e)
            empty_row built
        in
        ( CMatch
            {
              scrut = term;
              scrut_ty = ty;
              motive = CLam (b, replace_term ~key:term ~repl:(CVar b.var) result);
              branches = List.map fst built;
              impossible_ctors = impossible;
            },
          eff )
      end
  | Some (_, _) ->
      fail cx "a constructor pattern requires an enumeration at that column"
  | None -> fail cx "a constructor pattern requires a nominal enumeration type"

and branch cx j cols rows sigma result ctor_sigma (c : constructor) =
  let counter = ref 0 in
  let clone_subst = ref [] in
  let all =
    List.map
      (fun (b : binder) ->
        let cloned = clone_binder counter b in
        let ty = apply_all !clone_subst b.ty in
        clone_subst := (b.var, CVar cloned.var) :: !clone_subst;
        { cloned with ty })
      (c.ctor_implicits @ c.ctor_args)
  in
  let ctor_sigma =
    List.map
      (fun (v, t) ->
        let v' =
          match List.assoc_opt v !clone_subst with
          | Some (CVar cv) -> cv
          | _ -> v
        in
        (v', apply_all !clone_subst t))
      ctor_sigma
  in
  let n_impl = List.length c.ctor_implicits in
  let full_sigma = ctor_sigma @ sigma in
  let ty_of (b : binder) = apply_all full_sigma b.ty in
  let bound_vars =
    List.map (fun (b : binder) -> (b.var, b.qty, ty_of b)) all
  in
  let impl_binders =
    List.map
      (fun (b : binder) -> { b with ty = ty_of b })
      (List.filteri (fun i _ -> i < n_impl) all)
  in
  let payload =
    List.filteri (fun i _ -> i >= n_impl) all
  in
  let payload_cols =
    List.map (fun (b : binder) -> (CVar b.var, ty_of b)) payload
  in
  let payload_vars = List.map (fun (b : binder) -> b.var) payload in
  let index_vars =
    List.map (fun (b : binder) -> b.var) (List.filteri (fun i _ -> i < n_impl) all)
  in
  let recon =
    CDataCon (c.ctor_sym, List.map (fun v -> CVar v) index_vars,
              List.map (fun v -> CVar v) payload_vars)
  in
  let term, col_ty = List.nth cols j in
  let result' = replace_term ~key:term ~repl:recon result in
  let sub_rows =
    List.filter_map
      (fun r ->
        let r_scope = r.r_scope @ impl_binders in
        match pat_at j r with
        | Some (Ctor (k, ps)) when Symbol.equal k c.ctor_sym ->
            if List.length ps <> List.length payload then
              fail cx
                (Printf.sprintf
                   "constructor %s expects %d pattern arguments, got %d"
                   (Symbol.qualified c.ctor_sym) (List.length payload)
                   (List.length ps));
            Some { r with r_pats = splice j ps r.r_pats; r_scope }
        | Some (Ctor (_, _)) -> None
        | Some (As _) | Some (Lit _) | Some (Tuple _) | Some (Record _) -> None
        | Some (Var v) ->
            Some
              {
                r with
                r_pats = splice j (List.map (fun _ -> Wild) payload) r.r_pats;
                r_lets =
                  (v, recon, apply_all full_sigma col_ty) :: r.r_lets;
                r_scope;
              }
        | Some Wild | None ->
            Some
              {
                r with
                r_pats = splice j (List.map (fun _ -> Wild) payload) r.r_pats;
                r_scope;
              })
      rows
  in
  let sub_cols = replace_at j payload_cols cols in
  let rhs, eff =
    compile cx sub_cols sub_rows full_sigma result'
  in
  ({ ctor_sym = c.ctor_sym; bound_vars; rhs }, eff)

(* ------------------------------------------------------------------ *)
(* Entry point                                                        *)
(* ------------------------------------------------------------------ *)

let compile_matrix cx ~cols ~rows ~result = compile cx cols rows [] result
