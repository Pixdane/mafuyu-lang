(* Layer 2 §2.3: the independent six-rule kernel checker.

   `Core_lint` never trusts the elaborator: it re-infers the type and the
   effect row of every term from scratch and re-checks every binding, universe,
   effect-row and handler invariant of §02.  The environment it receives holds
   the *prior* modules only; [check_module] adds the module under check after
   its declarations passed the structural and typing preconditions below.

   There is no metavariable and no unification here.  Sub-effecting is the
   rigid, substitution-stable judgement of §2.3.4: an open sub-row may only be
   widened by the six zero-slot physical markers (`Div`, `Local s`, `Thread`,
   `LiveState`, `Unsafe`, `FFI`), while every algebraic effect projection must
   agree exactly.  That is why `[| e] <= [State String | e]` is rejected with
   no solver involved. *)

open Core_ir

let fail span fmt =
  Format.kasprintf
    (fun message -> Diagnostic.raise_error Diagnostic.Core_lint span message)
    fmt

(* ------------------------------------------------------------------ *)
(* Context                                                            *)
(* ------------------------------------------------------------------ *)

type mode = Runtime | Type

type ctx = {
  vars : (qty * tm) Symbol.Map.t;
  row : eff_row;
  mode : mode;
  jparams : (Symbol.t * qty * tm) list Symbol.Map.t;
  jty : tm Symbol.Map.t;
  jeff : eff_row Symbol.Map.t;
  tail : bool;
  span : Span.t;
}

let empty_ctx span row : ctx =
  {
    vars = Symbol.Map.empty;
    row;
    mode = Runtime;
    jparams = Symbol.Map.empty;
    jty = Symbol.Map.empty;
    jeff = Symbol.Map.empty;
    tail = false;
    span;
  }

let bind_var ctx var qty ty = { ctx with vars = Symbol.Map.add var (qty, ty) ctx.vars }
let lookup ctx var = Symbol.Map.find_opt var ctx.vars

let bind_params ctx params =
  List.fold_left (fun c (v, q, ty) -> bind_var c v q ty) ctx params

let without_joins ctx =
  { ctx with jparams = Symbol.Map.empty; jty = Symbol.Map.empty; jeff = Symbol.Map.empty }

let no_tail ctx = { ctx with tail = false }

(* ------------------------------------------------------------------ *)
(* Universe levels and sorts                                          *)
(* ------------------------------------------------------------------ *)

let level_of_sort = function
  | SType l | STrait l -> l
  | SEffect | SEffects | SLevel -> LConst 0

let sort_sort = function
  | SType l | STrait l -> SType (LSucc l)
  | SEffect | SEffects | SLevel -> SType (LConst 0)

let sort_map_levels f = function
  | SType l -> SType (f l)
  | STrait l -> STrait (f l)
  | SEffect -> SEffect
  | SEffects -> SEffects
  | SLevel -> SLevel

(* [max c (max_i u_i + k_i)]: an unbounded atom can only be dominated by the
   same atom with at least its offset. *)
let level_le a b =
  let na = Core_term.level_nf a and nb = Core_term.level_nf b in
  na.nf_const <= nb.nf_const
  && List.for_all
       (fun (v, k) ->
         match List.assoc_opt v nb.nf_atoms with Some m -> k <= m | None -> false)
       na.nf_atoms

let level_max = Core_term.level_max

(* Total map over every level occurrence of a term, including the levels of
   globals, constructors and intrinsic applications. *)
let rec map_levels_tm f tm =
  let m = map_levels_tm f in
  let mrow r = { eff_items = List.map m r.eff_items; eff_tail = r.eff_tail } in
  let mb b = { b with ty = m b.ty } in
  let ms = function
    | SType l -> SType (f l)
    | STrait l -> STrait (f l)
    | SEffect -> SEffect
    | SEffects -> SEffects
    | SLevel -> SLevel
  in
  match tm with
  | CVar _ | CLit _ -> tm
  | CGlobal (s, ls) -> CGlobal (s, List.map f ls)
  | CSort s -> CSort (ms s)
  | CEffRow r -> CEffRow (mrow r)
  | CPi (b, e, ret) -> CPi (mb b, mrow e, m ret)
  | CLam (b, body) -> CLam (mb b, m body)
  | CApp (a, q, b) -> CApp (m a, q, m b)
  | CLet l -> CLet { l with ty = m l.ty; rhs = m l.rhs; body = m l.body }
  | CLetRec (bs, body) -> CLetRec (List.map (fun (v, t, r) -> (v, m t, m r)) bs, m body)
  | CJoin j ->
      CJoin
        {
          j with
          params = List.map (fun (v, q, t) -> (v, q, m t)) j.params;
          join_ty = m j.join_ty;
          join_eff = mrow j.join_eff;
          join_body = m j.join_body;
          rest = m j.rest;
        }
  | CJump (l, args) -> CJump (l, List.map m args)
  | CTupleTy xs -> CTupleTy (List.map m xs)
  | CTuple xs -> CTuple (List.map m xs)
  | CTupleProj (t, i) -> CTupleProj (m t, i)
  | CTyCon (s, ls, args) -> CTyCon (s, List.map f ls, List.map m args)
  | CDataCon (s, i, p) -> CDataCon (s, List.map m i, List.map m p)
  | CStruct (s, i, p) -> CStruct (s, List.map m i, List.map m p)
  | CProj p -> CProj { p with target = m p.target }
  | CMatch mm ->
      CMatch
        {
          mm with
          scrut = m mm.scrut;
          scrut_ty = m mm.scrut_ty;
          motive = m mm.motive;
          branches =
            List.map
              (fun (b : c_branch) ->
                {
                  b with
                  bound_vars = List.map (fun (v, q, t) -> (v, q, m t)) b.bound_vars;
                  rhs = m b.rhs;
                })
              mm.branches;
        }
  | CMatchLit mm ->
      CMatchLit
        {
          scrut = m mm.scrut;
          ty = m mm.ty;
          cases = List.map (fun (l, r) -> (l, m r)) mm.cases;
          default = m mm.default;
        }
  | CPerform p -> CPerform { p with eff_args = List.map m p.eff_args; args = List.map m p.args }
  | CHandle h ->
      CHandle
        {
          h with
          handlers =
            List.map
              (fun (hd : c_eff_handler) ->
                {
                  hd with
                  eff_args = List.map m hd.eff_args;
                  ops =
                    List.map
                      (fun (o : c_handler_op) ->
                        {
                          o with
                          params = List.map (fun (v, t) -> (v, m t)) o.params;
                          k_mode =
                            (match o.k_mode with
                            | KUnused -> KUnused
                            | KTail (v, t) -> KTail (v, m t)
                            | KScoped (v, t) -> KScoped (v, m t)
                            | KDetached (v, t) -> KDetached (v, m t));
                          body = m o.body;
                        })
                      hd.ops;
                })
              h.handlers;
          body = m h.body;
          body_ty = m h.body_ty;
          ans_ty = m h.ans_ty;
          ret_body = m h.ret_body;
        }
  | CMask mk -> CMask { mk with eff_args = List.map m mk.eff_args; body = m mk.body }
  | CIntrinsic (id, ls, args) -> CIntrinsic (id, List.map f ls, List.map m args)

(* ------------------------------------------------------------------ *)
(* Effect rows                                                        *)
(* ------------------------------------------------------------------ *)

let whnf env tm = Nbe.whnf env tm
let conv env a b = Nbe.conv env a b

let is_empty_row (r : eff_row) = r.eff_items = [] && r.eff_tail = None

let row_single item : eff_row = { eff_items = [ item ]; eff_tail = None }

(* A row item's head is rigid: a nominal effect, a row-local constant, or an
   abstract effect variable.  Nothing is unified. *)
let marker_ids =
  [
    Intrinsic_id.Eff_div;
    Intrinsic_id.Eff_local;
    Intrinsic_id.Eff_thread;
    Intrinsic_id.Eff_live_state;
    Intrinsic_id.Eff_unsafe;
    Intrinsic_id.Eff_ffi;
  ]

let marker_sym env id =
  match Core_env.intrinsic env id with
  | Some s -> Some s
  | None ->
      Symbol.Map.fold
        (fun sym (d : definition) acc ->
          match acc with
          | Some _ -> acc
          | None -> (
              match d.def_intrinsic with Some id' when id' = id -> Some sym | _ -> None))
        env.Core_env.defs None

let head_sym env item =
  match whnf env item with
  | CTyCon (s, _, _) -> Some s
  | CVar v -> Some v
  | CGlobal (s, _) -> Some s
  | CIntrinsic (id, _, _) when Intrinsic_id.is_marker_effect id -> marker_sym env id
  | t -> (
      (* A marker effect is an ordinary definition of sort [Effect]; when it is
         applied (or quoted) the head is still the rigid constructor. *)
      let head, _ = Core_term.spine t in
      match whnf env head with
      | CTyCon (s, _, _) -> Some s
      | CGlobal (s, _) -> Some s
      | CVar v -> Some v
      | CIntrinsic (id, _, _) when Intrinsic_id.is_marker_effect id -> marker_sym env id
      | _ -> None)

(* The rigid head symbol and positional arguments of an effect-row item.  Both
   [CTyCon (Local, [s])] and the applied-global form of a marker are accepted. *)
let item_head_args env item =
  let head, spine = Core_term.spine (whnf env item) in
  let extra = List.map snd spine in
  match whnf env head with
  | CTyCon (s, _, args0) -> Some (s, args0 @ extra)
  | CGlobal (s, _) -> Some (s, extra)
  | CVar v -> Some (v, extra)
  | CIntrinsic (id, _, args0) when Intrinsic_id.is_marker_effect id -> (
      match marker_sym env id with Some s -> Some (s, args0 @ extra) | None -> None)
  | _ -> None

let project env sym items =
  List.filter
    (fun item -> match head_sym env item with Some s -> Symbol.equal s sym | None -> false)
    items

let distinct_heads env items =
  List.fold_left
    (fun acc item ->
      match head_sym env item with
      | None -> acc
      | Some s -> if List.exists (Symbol.equal s) acc then acc else acc @ [ s ])
    [] items

let is_marker_sym env sym = Core_env.is_marker_sym env sym
let is_marker = is_marker_sym

let marker_item_equal env id a b =
  match id with
  | Intrinsic_id.Eff_local -> (
      match (item_head_args env a, item_head_args env b) with
      | Some (_, [ sa ]), Some (_, [ sb ]) -> conv env sa sb
      | Some (_, xs), Some (_, ys) ->
          List.length xs = List.length ys && List.for_all2 (conv env) xs ys
      | _ -> false)
  | _ -> true

(* §2.3.4.  [Some reason] instead of raising, so handlers and subtype probes
   can reuse the same judgement without a diagnostic. *)
let sub_eff_reason env (sub : eff_row) (sup : eff_row) : string option =
  let bad item =
    match head_sym env item with
    | Some _ -> None
    | None -> Some "effect row items must be effect heads, not rows or plain types"
  in
  match List.find_map bad sub.eff_items with
  | Some r -> Some r
  | None -> (
      match List.find_map bad sup.eff_items with
      | Some r -> Some r
      | None ->
          let heads = distinct_heads env (sub.eff_items @ sup.eff_items) in
          let prefix ps qs =
            let rec go xs ys =
              match (xs, ys) with
              | [], _ -> true
              | x :: xs', y :: ys' -> conv env x y && go xs' ys'
              | _ :: _, [] -> false
            in
            go ps qs
          in
          let marker_inclusion () =
            List.find_map
              (fun id ->
                match marker_sym env id with
                | None -> None
                | Some sym ->
                    let ps = project env sym sub.eff_items in
                    if ps = [] then None
                    else
                      let qs = project env sym sup.eff_items in
                      if
                        List.for_all
                          (fun item ->
                            List.exists (fun x -> marker_item_equal env id item x) qs)
                          ps
                      then None
                      else Some "a marker effect of the sub-row is missing from the super-row")
              marker_ids
          in
          match sub.eff_tail with
          | None ->
              (* Case A: closed sub-row; marker inclusion + algebraic prefix. *)
              (match marker_inclusion () with
              | Some r -> Some r
              | None ->
                  List.find_map
                    (fun sym ->
                      if is_marker env sym then None
                      else if prefix (project env sym sub.eff_items) (project env sym sup.eff_items)
                      then None
                      else
                        Some
                          "an algebraic effect projection of the sub-row is not a prefix of the super-row")
                    heads)
          | Some tail -> (
              (* Case B: open sub-row; the tails must be the same rigid variable
                 and every algebraic projection must agree exactly. *)
              match sup.eff_tail with
              | Some tail' when Symbol.equal tail tail' -> (
                  match marker_inclusion () with
                  | Some r -> Some r
                  | None ->
                      List.find_map
                        (fun sym ->
                          if is_marker env sym then None
                          else
                            let ps = project env sym sub.eff_items in
                            let qs = project env sym sup.eff_items in
                            if List.length ps = List.length qs then
                              if List.for_all2 (fun x y -> conv env x y) ps qs then None
                              else Some "open rows disagree on an algebraic effect constructor"
                            else
                              Some
                                "open sub-row has a different algebraic effect projection length than the super-row")
                        heads)
              | _ -> Some "an open sub-row requires the same rigid open tail in the super-row"))

let sub_eff env sub sup =
  match sub_eff_reason env sub sup with None -> true | Some _ -> false

(* Sequential union used for effect *reconstruction*.
   Markers form a set union (parameterized [Local s] instances only merge when
   their region arguments are conversion-equal).  Algebraic effects merge per
   constructor head by positional [zip_longest]: overlapping prefix positions
   must be conversion-equal and every deeper suffix is preserved, so a stack
   like [Reader Int, Reader Int] is never flattened. *)
let row_union env span (a : eff_row) (b : eff_row) =
  let merge_markers sym xs ys =
    let marker_id =
      List.find_opt
        (fun id ->
          match marker_sym env id with Some s -> Symbol.equal s sym | None -> false)
        marker_ids
    in
    let same x y =
      match marker_id with
      | Some id -> marker_item_equal env id x y
      | None -> conv env x y
    in
    let add acc x = if List.exists (fun y -> same x y) acc then acc else acc @ [ x ] in
    List.fold_left add (List.fold_left add [] xs) ys
  in
  let rec merge_stacks xs ys =
    match (xs, ys) with
    | [], ys -> ys
    | xs, [] -> xs
    | x :: xs', y :: ys' ->
        if conv env x y then x :: merge_stacks xs' ys'
        else
          let name =
            match head_sym env x with
            | Some s -> Symbol.qualified s
            | None -> "<effect>"
          in
          fail span
            "sequential effect union has conflicting instances of constructor %s"
            name
  in
  let all = a.eff_items @ b.eff_items in
  let heads = distinct_heads env all in
  let merged =
    List.concat_map
      (fun sym ->
        let xs = project env sym a.eff_items in
        let ys = project env sym b.eff_items in
        if is_marker_sym env sym then merge_markers sym xs ys else merge_stacks xs ys)
      heads
  in
  let unheaded =
    List.fold_left
      (fun acc item ->
        match head_sym env item with
        | Some _ -> acc
        | None -> if List.exists (fun x -> conv env x item) acc then acc else acc @ [ item ])
      [] all
  in
  {
    eff_items = merged @ unheaded;
    eff_tail =
      (match (a.eff_tail, b.eff_tail) with
      | None, None -> None
      | Some x, Some y when Symbol.equal x y -> Some x
      | Some x, None -> Some x
      | None, Some y -> Some y
      | Some _, Some _ ->
          fail span "sequential effect union has two different open row tails");
  }

let row_remove env item (r : eff_row) =
  let rec drop = function
    | [] -> None
    | x :: xs ->
        if conv env x item then Some xs
        else match drop xs with Some ys -> Some (x :: ys) | None -> None
  in
  match drop r.eff_items with Some items -> { r with eff_items = items } | None -> r

let row_remove_nth_eff env sym skip (r : eff_row) =
  let rec drop i acc = function
    | [] -> None
    | x :: xs ->
        (match head_sym env x with
        | Some s when Symbol.equal s sym ->
            if i = skip then Some (List.rev_append acc xs)
            else drop (i + 1) (x :: acc) xs
        | _ -> drop i (x :: acc) xs)
  in
  match drop 0 [] r.eff_items with
  | Some items -> { r with eff_items = items }
  | None -> r

let apply_subst subst tm =
  List.fold_left (fun t (v, r) -> Core_term.subst v r t) tm subst

(* ------------------------------------------------------------------ *)
(* Global resolution                                                  *)
(* ------------------------------------------------------------------ *)

let unit_ty env =
  match Core_env.intrinsic env Intrinsic_id.Ty_unit with
  | Some s -> Some (CTyCon (s, [], []))
  | None -> None

let literal_ty env (l : Literal.t) : tm =
  let intrinsic id =
    match Core_env.intrinsic env id with
    | Some s -> CTyCon (s, [], [])
    | None ->
        fail Span.dummy "literal kind has no registered intrinsic type (checked module order?)"
  in
  match l with
  | LUnit -> intrinsic Intrinsic_id.Ty_unit
  | LBool _ -> (
      match Core_env.lang env Lang_item.Bool_type with
      | Some s when Core_env.find_nominal env s <> None -> CTyCon (s, [], [])
      | _ -> intrinsic Intrinsic_id.Ty_bool)
  | LNat _ -> intrinsic Intrinsic_id.Ty_nat
  | LInt _ -> intrinsic Intrinsic_id.Ty_int
  | LFloat _ -> intrinsic Intrinsic_id.Ty_float
  | LChar _ -> intrinsic Intrinsic_id.Ty_char
  | LString _ -> intrinsic Intrinsic_id.Ty_string

let target_ty_of (n : nominal) =
  match n.nominal_sort with
  | SType l -> CSort (SType l)
  | STrait l -> CSort (STrait l)
  | SEffect -> CSort SEffect
  | SEffects -> CSort SEffects
  | SLevel -> CSort SLevel

let ctor_decl_ty (c : constructor) : tm =
  List.fold_right
    (fun b acc -> CPi (b, Core_ir.empty_row, acc))
    (c.ctor_implicits @ c.ctor_args) c.ctor_ret

let nominal_decl_ty (n : nominal) : tm =
  List.fold_right
    (fun b acc -> CPi (b, Core_ir.empty_row, acc))
    n.nominal_params (target_ty_of n)

let global_type env sym =
  match Core_env.find_def env sym with
  | Some d -> Ok d.def_ty
  | None -> (
      match Core_env.find_ctor env sym with
      | Some (_, c) -> Ok (ctor_decl_ty c)
      | None -> (
          match Core_env.find_nominal env sym with
          | Some n -> Ok (nominal_decl_ty n)
          | None -> Error "unknown global symbol"))

(* Split a telescope into its leading prenex `Level` binders. *)
let split_level_params env params =
  let rec go acc = function
    | b :: rest when (match whnf env b.ty with CSort SLevel -> true | _ -> false) ->
        go (b :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  go [] params

(* Replace the leading `{0 u : Level}` binders by explicit levels. *)
let instantiate_levels env span ty lvls =
  let rec go ty lvls =
    match whnf env ty with
    | CPi (b, eff, ret) when (match whnf env b.ty with CSort SLevel -> true | _ -> false) -> (
        if b.qty <> QZero then
          fail span "a Level parameter must be bound with quantity 0";
        if not (is_empty_row eff) then fail span "a Level binder may not carry an effect row";
        match lvls with
        | [] -> fail span "a global with Level parameters is used without its levels"
        | l :: rest ->
            let ret = map_levels_tm (Core_term.level_subst b.var l) ret in
            go ret rest)
    | _ -> (ty, lvls)
  in
  let ty, rest = go ty lvls in
  if rest <> [] then fail span "too many universe level arguments for this global";
  ty

(* ------------------------------------------------------------------ *)
(* Decide proof terms                                                 *)
(* ------------------------------------------------------------------ *)

let decide_args env tm =
  let head, args = Core_term.spine tm in
  let spine_args = List.map snd args in
  match head with
  | CIntrinsic (Intrinsic_id.Proof_decide, _, cargs) -> cargs @ spine_args
  | CGlobal (s, _) -> (
      match Core_env.intrinsic env Intrinsic_id.Proof_decide with
      | Some d when Symbol.equal d s -> spine_args
      | _ -> [])
  | _ -> []

let collect_locals ctx =
  Symbol.Map.fold (fun v (_, ty) acc -> (v, ty) :: acc) ctx.vars []

let collect_qzero_assumptions env ctx =
  Symbol.Map.fold
    (fun _ (q, ty) acc ->
      if q = QZero && Decide.equality_sides env ty <> None then ty :: acc else acc)
    ctx.vars []

(* A `decide` proof is trusted only when `Decide` independently re-derives its
   goal under the erased local facts; the elaborator's claim is never taken on
   faith. *)
let maybe_check_decide env ctx span tm =
  match decide_args env tm with
  | [ goal ] ->
      let assumptions = collect_qzero_assumptions env ctx in
      let locals = collect_locals ctx in
      if not (Decide.check env ~assumptions ~locals ~goal tm) then
        fail span "a `decide` proof term was not independently verified for its goal"
  | _ -> ()

(* The intrinsic tag of an application head, whether the head is a [CIntrinsic]
   node or a registered intrinsic global. *)
let intrinsic_head_id env tm =
  let rec reduce depth tm =
    if depth <= 0 then None
    else
      match Core_term.spine tm with
      | CIntrinsic (id, _, _), _ -> Some id
      | CGlobal (s, _), args -> (
          match Core_env.find_def env s with
          | Some { def_intrinsic = Some id; _ } -> Some id
          | Some { def_transparent = true; def_body = Some body; _ } ->
              let args = List.map snd args in
              let rec apply body args =
                match (body, args) with
                | CLam (b, rest), a :: more ->
                    apply (Core_term.subst b.var a rest) more
                | body, [] -> Some body
                | _ -> None
              in
              (match apply body args with
               | Some reduced -> reduce (depth - 1) reduced
               | None -> None)
          | _ -> None)
      | _ -> None
  in
  reduce 4 tm

(* §2.1 no_local_closure(s, a) is checked at the four flat local-allocation
   primitives whenever the region argument is a rigid region variable. *)
let check_local_allocation env span id ty =
  let relevant =
    match id with
    | Intrinsic_id.Cell_new
    | Intrinsic_id.Mut_array_empty
    | Intrinsic_id.Mut_array_make
    | Intrinsic_id.Mut_array_thaw -> true
    | _ -> false
  in
  if relevant then
    match whnf env ty with
    | CTyCon (_, _, [ region; elem ]) -> (
        match whnf env region with
        | CVar s ->
            if not (Totality.no_local_closure env s elem) then
              fail span
                "local allocation payload must not capture region %s (no_local_closure violated)"
                (Symbol.qualified s)
        | _ -> ())
    | _ -> ()

(* Compare a constructor template with the scrutinee type.  The plain solver is
   attempted first; for [WDecide_contra] we additionally consult the arithmetic
   solver under the visible QZero refinements of the local context. *)
let type_spine env tm =
  match whnf env tm with
  | CTyCon (s, lvls, args) -> Some (s, lvls, args)
  | t -> (
      let head, args = Core_term.spine t in
      let spine_args = List.map snd args in
      match whnf env head with
      | CTyCon (s, lvls, args0) -> Some (s, lvls, args0 @ spine_args)
      | _ -> None)

let local_equality_inconsistent env locals assumptions x y =
  if conv env x y then false
  else
    let assumption = CIntrinsic (Intrinsic_id.Nat_eq, [], [ x; y ]) in
    Decide.inconsistent ~locals env (assumption :: assumptions)

let local_wdecide_disjoint env locals assumptions template actual =
  let rec pairs xs ys =
    match (xs, ys) with
    | [], [] -> false
    | x :: xs', y :: ys' -> pair x y || pairs xs' ys'
    | _ -> false
  and pair x y =
    if local_equality_inconsistent env locals assumptions x y then true
    else
      let x = whnf env x and y = whnf env y in
      match (x, y) with
      | CDataCon (c1, i1, p1), CDataCon (c2, i2, p2)
        when Symbol.equal c1 c2
             && List.length i1 = List.length i2
             && List.length p1 = List.length p2 ->
          pairs i1 i2 || pairs p1 p2
      | CTyCon (s1, _, a1), CTyCon (s2, _, a2)
        when Symbol.equal s1 s2 && List.length a1 = List.length a2 ->
          pairs a1 a2
      | CTupleTy a, CTupleTy b | CTuple a, CTuple b when List.length a = List.length b ->
          pairs a b
      | _ -> false
  in
  match (type_spine env template, type_spine env actual) with
  | Some (s1, _, a1), Some (s2, _, a2)
    when Symbol.equal s1 s2 && List.length a1 = List.length a2 ->
      pairs a1 a2
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Type / effect reconstruction                                       *)
(* ------------------------------------------------------------------ *)

(* Dependent elimination on an indexed enumeration: a branch's expected
   result type is refined by the equations between the constructor's return
   indices and the scrutinee type, exactly as surface pattern elaboration
   refines them.  Only variables flexible at the match site are solved; rigid
   payload variables never are. *)
let branch_refinement_sigma env ~idx_vars ~ctor ~idx_terms ~scrut_ty =
  let ctor_ret =
    List.fold_left2
      (fun acc (b : binder) v -> Core_term.subst b.var v acc)
      ctor.ctor_ret ctor.ctor_implicits idx_terms
  in
  let flexible =
    List.fold_left
      (fun s v -> Symbol.Set.add v s)
      (Core_term.free_vars scrut_ty) idx_vars
  in
  let sigma = ref [] in
  let subst_now t = apply_subst !sigma t in
  let add v other =
    if not (Symbol.Set.mem v (Core_term.free_vars other)) then
      sigma :=
        (v, other)
        :: List.map (fun (w, t) -> (w, Core_term.subst v other t)) !sigma
  in
  let nat_shape tm =
    match tm with
    | CLit (Literal.LNat z) -> Some (z, None)
    | CIntrinsic (Intrinsic_id.Nat_add, [], [ CLit (Literal.LNat k); base ]) ->
        Some (k, Some base)
    | CDataCon (c, _, []) when Core_env.lang env Lang_item.Nat_zero = Some c ->
        Some (Z.zero, None)
    | CDataCon (c, _, [ base ]) when Core_env.lang env Lang_item.Nat_succ = Some c ->
        Some (Z.one, Some base)
    | _ -> None
  in
  let shifted diff base =
    if Z.equal diff Z.zero then
      match base with None -> CLit (Literal.LNat Z.zero) | Some u -> u
    else
      match base with
      | None -> CLit (Literal.LNat diff)
      | Some u -> CIntrinsic (Intrinsic_id.Nat_add, [], [ CLit (Literal.LNat diff); u ])
  in
  let rec go x y =
    let x = whnf env (subst_now x) and y = whnf env (subst_now y) in
    if conv env x y then ()
    else
      match (x, y) with
      | CVar v, _ when Symbol.Set.mem v flexible -> add v y
      | _, CVar v when Symbol.Set.mem v flexible -> add v x
      | CTyCon (s1, _, a1), CTyCon (s2, _, a2)
        when Symbol.equal s1 s2 && List.length a1 = List.length a2 ->
          List.iter2 go a1 a2
      | CDataCon (s1, i1, p1), CDataCon (s2, i2, p2)
        when Symbol.equal s1 s2
             && List.length i1 = List.length i2
             && List.length p1 = List.length p2 ->
          List.iter2 go i1 i2;
          List.iter2 go p1 p2
      | CTupleTy a, CTupleTy b when List.length a = List.length b ->
          List.iter2 go a b
      | _ -> (
          match (nat_shape x, nat_shape y) with
          | Some (k1, b1), Some (k2, b2) ->
              if Z.equal k1 k2 then (
                match (b1, b2) with
                | Some u1, Some u2 -> go u1 u2
                | _ -> ())
              else (
                match b1 with
                | Some (CVar v) when Z.geq k2 k1 && Symbol.Set.mem v flexible ->
                    add v (shifted (Z.sub k2 k1) b2)
                | _ -> (
                    match b2 with
                    | Some (CVar v) when Z.geq k1 k2 && Symbol.Set.mem v flexible ->
                        add v (shifted (Z.sub k1 k2) b1)
                    | _ -> ()))
          | _ -> (
              match (x, y) with
              | CIntrinsic (i1, _, a1), CIntrinsic (i2, _, a2)
                when i1 = i2 && List.length a1 = List.length a2 ->
                  List.iter2 go a1 a2
              | _ -> ()))
  in
  go ctor_ret scrut_ty;
  !sigma

let refine_branch_expected env ~idx_vars ~ctor ~idx_terms ~scrut_ty ~expected =
  let sigma = branch_refinement_sigma env ~idx_vars ~ctor ~idx_terms ~scrut_ty in
  apply_subst sigma expected

let rec infer env ctx tm : tm * eff_row = infer_go env ctx tm

and infer_go env ctx tm : tm * eff_row = infer_node env ctx tm

and check env ctx tm expected : eff_row = check_go env ctx tm expected

and infer_type env ctx tm : sort =
  let ctx = { ctx with mode = Type; tail = false } in
  let ty, eff = infer env ctx tm in
  if not (is_empty_row eff) then fail ctx.span "a type-level position must be effect-free";
  match whnf env ty with
  | CSort s -> s
  | _ -> fail ctx.span "expected a type, found a term whose type is not a sort"

(* [check_row] verifies every item has sort [Effect] and the tail is a bound
   row variable.  Rows are where erased variables legitimately appear, so items
   are checked in type mode. *)
and check_row env ctx (r : eff_row) =
  List.iter
    (fun item ->
      match infer_type env ctx item with
      | SEffect -> ()
      | _ -> fail ctx.span "an effect-row item must be an effect constructor of sort Effect")
    r.eff_items;
  match r.eff_tail with
  | None -> ()
  | Some v -> (
      match lookup ctx v with
      | Some (_, ty) when (match whnf env ty with CSort SEffects -> true | _ -> false) -> ()
      | Some _ -> fail ctx.span "the open tail of an effect row must be a variable of sort Effects"
      | None -> fail ctx.span "the open tail of an effect row is not bound in scope")

(* The only subtyping the kernel admits: universe cumulativity. *)
and sort_le env a b =
  match (whnf env a, whnf env b) with
  | CSort (SType l1), CSort (SType l2) -> level_le l1 l2
  | CSort (STrait l1), CSort (STrait l2) -> level_le l1 l2
  | CSort (STrait l1), CSort (SType l2) -> level_le l1 l2
  | _ -> false

and sub_type env actual expected =
  conv env actual expected
  || sort_le env actual expected
  ||
  match whnf env actual, whnf env expected with
  | CPi (a, ea, ra), CPi (b, eb, rb) ->
      if (a.qty = QZero && not (is_empty_row ea)) || (b.qty = QZero && not (is_empty_row eb))
      then false
      else
      let align term =
        match whnf env b.ty with
        | CSort SLevel -> map_levels_tm (Core_term.level_subst b.var (LVar a.var)) term
        | _ -> Core_term.subst b.var (CVar a.var) term
      in
      let eb = match align (CEffRow eb) with CEffRow r -> r | _ -> eb in
      a.qty = b.qty && a.info = b.info
      && sub_type env b.ty a.ty && sub_eff env ea eb && sub_type env ra (align rb)
  | CTyCon (s, ls, args), CTyCon (t, ks, wants) when Symbol.equal s t ->
      List.length ls = List.length ks && List.for_all2 Core_term.level_equal ls ks
      && (let rec check variances args wants =
           match variances, args, wants with
           | _, [], [] -> true
           | [], a :: args, b :: wants -> conv env a b && check [] args wants
           | (variance, _) :: rest, a :: args, b :: wants ->
               let valid = match variance with
                 | Positivity.Covariant -> sub_type env a b
                 | Positivity.Contravariant -> sub_type env b a
                 | Positivity.Invariant | Positivity.Irrelevant -> conv env a b
               in
               valid && check rest args wants
           | _ -> false
         in check (Positivity.summary env s) args wants)
  | _ -> false

and check_go env ctx tm expected : eff_row =
  let span = ctx.span in
  match (tm, whnf env expected) with
  | CLam (b, body), CPi (pb, peff, pret) ->
      if b.qty <> pb.qty then
        fail span "a lambda binder's quantity does not match the arrow it is checked against";
      if not (conv env b.ty pb.ty) then
        fail span "a lambda binder's type does not match the arrow";
      if pb.qty = QZero && not (is_empty_row peff) then
        fail span "a 0-quantity arrow must have an empty effect row";
      (match whnf env b.ty with
      | CSort SLevel when b.qty = QZero -> ()
      | _ -> ignore (infer_type env ctx b.ty));
      check_row env ctx peff;
      let pret = match whnf env b.ty with
        | CSort SLevel -> map_levels_tm (Core_term.level_subst pb.var (LVar b.var)) pret
        | _ -> Core_term.subst pb.var (CVar b.var) pret
      in
      let inner =
        bind_var
          { ctx with row = peff; tail = false; mode = (if b.qty = QZero then Type else ctx.mode) }
          b.var b.qty b.ty
      in
      let inner = without_joins inner in
      let eff = check env inner body pret in
      if not (sub_eff env eff peff) then
        fail span "a lambda body performs effects outside its declared arrow row";
      empty_row
  | CDataCon (ctor, indices, payload), CTyCon (owner, lvls, _) ->
      (match Core_env.find_ctor env ctor with
      | Some (n, c) when Symbol.equal owner n.nominal_sym ->
          let actual, eff = constructor_application env ctx n c lvls indices payload in
          if sub_type env actual expected then eff
          else fail span "constructor indices do not match the expected nominal type"
      | _ -> fail span "constructor does not belong to the expected nominal type")
  | _ ->
      let actual, eff = infer env ctx tm in
      if sub_type env actual expected then eff
      else
        fail span "term does not have the expected type (kernel conversion failed)"
and constructor_application env ctx n c lvls indices payload =
  let span = ctx.span in
  let lparams, _ = split_level_params env n.nominal_params in
  if List.length lparams <> List.length lvls then
    fail span "universe-polymorphic constructor needs its concrete expected type";
  let levels = match lvls with
    | [] -> Fun.id
    | _ -> map_levels_tm (fun level ->
        List.fold_left2 (fun level b arg -> Core_term.level_subst b.var arg level)
          level lparams lvls)
  in
  let rec arguments erased subst eff binders args =
    match binders, args with
    | [], [] -> subst, eff
    | b :: rest, a :: tail ->
        let ty = apply_subst subst (levels b.ty) in
        let arg_ctx = if erased then { ctx with mode = Type; tail = false } else no_tail ctx in
        let row = check env arg_ctx a ty in
        if erased && not (is_empty_row row) then
          fail span "a constructor index argument must be effect-free";
        arguments erased ((b.var, a) :: subst) (row_union env span eff row) rest tail
    | _ -> fail span "wrong number of constructor %s arguments" (if erased then "index" else "runtime")
  in
  let subst, _ = arguments true [] empty_row c.ctor_implicits indices in
  let subst, eff = arguments false subst empty_row c.ctor_args payload in
  apply_subst subst (levels c.ctor_ret), eff

(* Bind a telescope, verifying every binder type and the QZero/Level discipline.
   Binder types are in scope of strictly earlier binders. *)
and check_telescope env ctx binders =
  let rec go ctx seen = function
    | [] -> ctx
    | b :: rest ->
        if Symbol.Set.mem b.var seen then
          fail ctx.span "duplicate binder %s inside one telescope" (Symbol.qualified b.var);
        let seen = Symbol.Set.add b.var seen in
        (match whnf env b.ty with
        | CSort SLevel ->
            if b.qty <> QZero then
              fail ctx.span "a Level binder must be erased (quantity 0)"
        | _ -> ignore (infer_type env ctx b.ty));
        go (bind_var ctx b.var b.qty b.ty) seen rest
  in
  go ctx Symbol.Set.empty binders

(* Check a list of type arguments against a (possibly dependent) telescope.
   Type arguments are effect-free by construction. *)
and check_type_args env ctx params args =
  let rec go ctx subst ps xs =
    match (ps, xs) with
    | [], [] -> ()
    | p :: ps', x :: xs' ->
        let ty = apply_subst subst p.ty in
        let e = check env { ctx with mode = Type; tail = false } x ty in
        if not (is_empty_row e) then fail ctx.span "a type argument must be effect-free";
        go ctx ((p.var, x) :: subst) ps' xs'
    | _ -> fail ctx.span "wrong number of type arguments for this nominal constructor"
  in
  go ctx [] params args

(* One explicit application step, exactly as [CApp] relates to the arrow. *)
and apply_one env ctx span fty q arg : tm * eff_row =
  match whnf env fty with
  | CPi (b, arrow_eff, ret) ->
      if q <> b.qty then
        fail span "application quantity does not match the arrow binder";
      if b.qty = QZero && not (is_empty_row arrow_eff) then
        fail span "a 0-quantity arrow must have an empty effect row (effectful erased heads are forbidden)";
      if not (sub_eff env arrow_eff ctx.row) then
        fail span "calling this function performs effects outside the allowed row";
      let arg_ctx =
        if b.qty = QZero then { ctx with mode = Type; tail = false } else no_tail ctx
      in
      let e = check env arg_ctx arg b.ty in
      if b.qty = QZero && not (is_empty_row e) then
        fail span "the argument of a 0-quantity application must be effect-free";
      (Core_term.subst b.var arg ret, row_union env span arrow_eff e)
  | _ -> fail span "the applied head is not a function"

(* Apply a whole argument list at the arrow quantities declared by the type. *)
and apply_type env ctx span ty args : tm * eff_row =
  let rec go acc ty = function
    | [] -> (ty, acc)
    | a :: rest -> (
        match whnf env ty with
        | CPi (b, _, _) ->
            let ret, e = apply_one env ctx span ty b.qty a in
            go (row_union env span acc e) ret rest
        | _ -> fail span "too many arguments for this function")
  in
  go empty_row ty args

(* A well-formed effect instance head. *)
and effect_instance env ctx span sym args =
  match Core_env.find_nominal env sym with
  | Some n -> (
      match n.nominal_kind with
      | Effect _ ->
          let lparams, tparams = split_level_params env n.nominal_params in
          if lparams <> [] then
            fail span "an effect carrying universe-level parameters cannot be instantiated here";
          check_type_args env ctx tparams args;
          n
      | _ -> fail span "the construct names a nominal that is not an effect")
  | None -> fail span "the construct names an unknown effect"

and nominal_fields env span sym =
  match Core_env.find_nominal env sym with
  | Some n -> (
      match n.nominal_kind with
      | Struct fs | Trait fs -> (n, fs)
      | _ -> fail span "the construct expects a nominal struct or trait")
  | None -> fail span "the construct names an unknown nominal"

and nominal_enum env span sym =
  match Core_env.find_nominal env sym with
  | Some n -> (
      match n.nominal_kind with
      | Enum cs -> (n, cs)
      | _ -> fail span "a constructor match requires an enumeration type")
  | None -> fail span "a constructor match requires a known nominal enumeration type"

and effect_ops env span sym =
  match Core_env.find_nominal env sym with
  | Some n -> (
      match n.nominal_kind with
      | Effect ops -> (n, ops)
      | _ -> fail span "only an effect can be performed or handled")
  | None -> fail span "the construct names an unknown nominal effect"

(* ------------------------------------------------------------------ *)
(* §2.3.6 continuation discipline                                     *)
(* ------------------------------------------------------------------ *)

(* Continuation variables may never appear in a type or erased position. *)
and check_cont_not_in_types col_span resume tm =
  let forbidden = ref false in
  let check_ty t =
    if Symbol.Set.mem resume (Core_term.free_vars t) then forbidden := true
  in
  let check_row r = List.iter check_ty r.eff_items in
  let rec go tm =
    match tm with
    | CVar _ | CGlobal _ | CSort _ | CLit _ -> ()
    | CEffRow r -> check_row r
    | CPi (b, eff, ret) ->
        check_ty b.ty;
        check_row eff;
        check_ty ret
    | CLam (b, body) ->
        check_ty b.ty;
        go body
    | CApp (f, q, a) ->
        go f;
        if q = QZero then check_ty a else go a
    | CLet l ->
        check_ty l.ty;
        go l.rhs;
        go l.body
    | CLetRec (bs, body) ->
        List.iter
          (fun (_, ty, rhs) ->
            check_ty ty;
            go rhs)
          bs;
        go body
    | CJoin j ->
        List.iter (fun (_, _, ty) -> check_ty ty) j.params;
        check_ty j.join_ty;
        check_row j.join_eff;
        go j.join_body;
        go j.rest
    | CJump (_, args) -> List.iter go args
    | CTupleTy xs -> List.iter check_ty xs
    | CTuple xs -> List.iter go xs
    | CTupleProj (t, _) -> go t
    | CTyCon (_, _, args) -> List.iter check_ty args
    | CDataCon (_, idx, payload) ->
        List.iter check_ty idx;
        List.iter go payload
    | CStruct (_, idx, fs) ->
        List.iter check_ty idx;
        List.iter go fs
    | CProj { target; _ } -> go target
    | CMatch m ->
        go m.scrut;
        check_ty m.scrut_ty;
        check_ty m.motive;
        List.iter
          (fun (b : c_branch) ->
            List.iter (fun (_, _, ty) -> check_ty ty) b.bound_vars;
            go b.rhs)
          m.branches
    | CMatchLit m ->
        go m.scrut;
        check_ty m.ty;
        List.iter (fun (_, r) -> go r) m.cases;
        go m.default
    | CPerform p ->
        List.iter check_ty p.eff_args;
        List.iter go p.args
    | CHandle h ->
        check_ty h.body_ty;
        check_ty h.ans_ty;
        go h.body;
        go h.ret_body;
        List.iter
          (fun (hd : c_eff_handler) ->
            List.iter check_ty hd.eff_args;
            List.iter
              (fun (op : c_handler_op) ->
                List.iter (fun (_, ty) -> check_ty ty) op.params;
                (match op.k_mode with
                | KUnused -> ()
                | KTail (_, ty) | KScoped (_, ty) | KDetached (_, ty) -> check_ty ty);
                go op.body)
              hd.ops)
          h.handlers
    | CMask m ->
        List.iter check_ty m.eff_args;
        go m.body
    | CIntrinsic (_, _, args) -> List.iter go args
  in
  go tm;
  if !forbidden then
    fail col_span "the resume continuation appears in a type or erased position"

(* [KTail]: every occurrence is a direct [k arg] in strict tail position along
   every control-flow leaf path, and [arg] does not mention [k]. *)
and check_tail_resume col_span resume body =
  check_cont_not_in_types col_span resume body;
  let occurs tm = Symbol.Set.mem resume (Core_term.free_vars tm) in
  let nontail tm =
    if occurs tm then
      fail col_span "the tail resume variable appears outside a strict tail call"
  in
  let rec tail joins tm =
    let g = tail joins in
    match tm with
    | CApp (CVar v, q, arg) when Symbol.equal v resume ->
        if q <> QOmega then
          fail col_span "a tail resume call must be applied at runtime quantity";
        if occurs arg then
          fail col_span "the tail resume argument must not mention the resume variable"
    | CLet l ->
        nontail l.rhs;
        g l.body
    | CLetRec (bs, body) ->
        List.iter (fun (_, _, rhs) -> nontail rhs) bs;
        g body
    | CJoin j ->
        g j.join_body;
        tail (Symbol.Map.add j.label () joins) j.rest
    | CJump (label, args) ->
        List.iter nontail args;
        if not (Symbol.Map.mem label joins) then
          fail col_span "a join jump in a tail-resume branch does not lead to a tail resume call"
    | CMatch m ->
        nontail m.scrut;
        List.iter (fun (b : c_branch) -> g b.rhs) m.branches
    | CMatchLit m ->
        nontail m.scrut;
        List.iter (fun (_, r) -> g r) m.cases;
        g m.default
    | CMask m -> g m.body
    | _ ->
        if occurs tm then
          fail col_span "the tail resume variable appears in a non-tail position";
        fail col_span "a KTail branch must end in a tail call to its resume on every path"
  in
  tail Symbol.Map.empty body

(* [KScoped]: affine direct applications only, never under a closure,
   recursive binding, nested operation clause, or nested detached handler. *)
and check_scoped_resume col_span resume body =
  check_cont_not_in_types col_span resume body;
  let free tm = Symbol.Set.mem resume (Core_term.free_vars tm) in
  let rec go joins tm =
    let g = go joins in
    let sum xs = List.fold_left (fun acc t -> acc + g t) 0 xs in
    let gmax xs = List.fold_left (fun acc t -> max acc (g t)) 0 xs in
    match tm with
    | CVar v when Symbol.equal v resume ->
        fail col_span "the scoped resume variable escapes as a bare value"
    | CApp (CVar v, q, arg) when Symbol.equal v resume ->
        if q <> QOmega then
          fail col_span "the scoped resume variable must be applied at runtime quantity";
        1 + g arg
    | CLam (b, lam_body) ->
        if free lam_body || free b.ty then
          fail col_span "the scoped resume variable is captured by a closure";
        0
    | CLetRec (bs, let_body) ->
        if free tm then
          fail col_span "the scoped resume variable enters a recursive binding";
        ignore (bs, let_body);
        0
    | CHandle h ->
        let detached =
          List.exists
            (fun (hd : c_eff_handler) ->
              hd.tier = HTier_ctl_detached
              || List.exists
                   (fun (op : c_handler_op) ->
                     match op.k_mode with KDetached _ -> true | _ -> false)
                   hd.ops)
            h.handlers
        in
        if detached then (
          if free tm then
            fail col_span
              "the scoped resume variable enters a nested detached handler";
          0)
        else (
          List.iter
            (fun (hd : c_eff_handler) ->
              List.iter
                (fun (op : c_handler_op) ->
                  if free op.body then
                    fail col_span
                      "the scoped resume variable is used inside a nested operation clause")
                hd.ops)
            h.handlers;
          g h.body + g h.ret_body)
    | CJoin j ->
        let jb = g j.join_body in
        go (Symbol.Map.add j.label jb joins) j.rest
    | CJump (label, args) ->
        sum args + (match Symbol.Map.find_opt label joins with Some n -> n | None -> 0)
    | CMatch m ->
        g m.scrut + gmax (List.map (fun (b : c_branch) -> b.rhs) m.branches)
    | CMatchLit m -> g m.scrut + max (g m.default) (gmax (List.map snd m.cases))
    | CLet l -> g l.rhs + g l.body
    | CApp (fn, _, arg) -> g fn + g arg
    | CMask m -> g m.body
    | CTuple xs | CTupleTy xs -> sum xs
    | CTupleProj (t, _) | CProj { target = t; _ } -> g t
    | CDataCon (_, _, payload) -> sum payload
    | CStruct (_, _, fs) -> sum fs
    | CPerform p -> sum p.args
    | CIntrinsic (_, _, args) -> sum args
    | CEffRow _ | CSort _ | CPi _ | CLit _ | CGlobal _ | CTyCon _ -> 0
    | CVar _ -> 0
  in
  let n = go Symbol.Map.empty body in
  if n > 1 then
    fail col_span "the scoped resume variable is used more than once (not affine)"

(* [KDetached]: the raw continuation may only be handed to [Scope.adopt]. *)
and check_detached_resume env col_span resume body =
  check_cont_not_in_types col_span resume body;
  let free tm = Symbol.Set.mem resume (Core_term.free_vars tm) in
  let reduce_wrapper tm =
    let head, args = Core_term.spine tm in
    let args = List.map snd args in
    match head with
    | CGlobal (sym, _) -> (
        match Core_env.find_def env sym with
        | Some d when d.def_transparent -> (
            match d.def_body with
            | Some body ->
                let rec apply body args =
                  match (body, args) with
                  | CLam (b, rest), a :: more ->
                      apply (Core_term.subst b.var a rest) more
                  | body, [] -> Some body
                  | _ -> None
                in
                apply body args
            | None -> None)
        | _ -> None)
    | _ -> None
  in
  let rec go joins tm =
    let g = go joins in
    let sum xs = List.fold_left (fun acc t -> acc + g t) 0 xs in
    let gmax xs = List.fold_left (fun acc t -> max acc (g t)) 0 xs in
    match tm with
    | CApp _ when free tm -> (
        match reduce_wrapper tm with
        | Some tm' -> g tm'
        | None -> (
            match tm with
            | CApp (fn, _, arg) -> g fn + g arg
            | _ -> 0))
    | CVar v when Symbol.equal v resume ->
        fail col_span "a detached continuation may only be passed to Scope.adopt"
    | CApp (CVar v, _, _) when Symbol.equal v resume ->
        fail col_span "a detached continuation may only be passed to Scope.adopt"
    | CLam (b, lam_body) ->
        if free lam_body || free b.ty then
          fail col_span "a detached continuation may not be captured by a closure";
        0
    | CLetRec (bs, let_body) ->
        if free tm then
          fail col_span "a detached continuation may not enter a recursive binding";
        ignore (bs, let_body);
        0
    | CHandle h ->
        let has_detached =
          List.exists
            (fun (hd : c_eff_handler) ->
              hd.tier = HTier_ctl_detached
              || List.exists
                   (fun (op : c_handler_op) ->
                     match op.k_mode with KDetached _ -> true | _ -> false)
                   hd.ops)
            h.handlers
        in
        if has_detached && free tm then
          fail col_span "a detached continuation may not enter a nested detached handler";
        List.iter
          (fun (hd : c_eff_handler) ->
            List.iter
              (fun (op : c_handler_op) ->
                if free op.body then
                  fail col_span
                    "a detached continuation may not be used inside a nested operation clause")
              hd.ops)
          h.handlers;
        g h.body + g h.ret_body
    | CIntrinsic (Intrinsic_id.Scope_adopt, _, args) -> (
        match List.rev args with
        | CVar v :: scope :: prefix when Symbol.equal v resume ->
            if
              List.exists free (scope :: prefix)
            then
              fail col_span
                "a detached continuation may only be passed as the continuation argument to Scope.adopt";
            1
        | _ ->
            if free tm then
              fail col_span
                "a detached continuation may only be passed as the continuation argument to Scope.adopt";
            0)
    | CIntrinsic (_, _, _) ->
        if free tm then
          fail col_span "a detached continuation may only be passed to Scope.adopt";
        0
    | CJoin j ->
        let jb = g j.join_body in
        go (Symbol.Map.add j.label jb joins) j.rest
    | CJump (label, args) ->
        sum args + (match Symbol.Map.find_opt label joins with Some n -> n | None -> 0)
    | CMatch m ->
        g m.scrut + gmax (List.map (fun (b : c_branch) -> b.rhs) m.branches)
    | CMatchLit m -> g m.scrut + max (g m.default) (gmax (List.map snd m.cases))
    | CLet l -> g l.rhs + g l.body
    | CApp (fn, _, arg) -> g fn + g arg
    | CMask m -> g m.body
    | CTuple xs | CTupleTy xs -> sum xs
    | CTupleProj (t, _) | CProj { target = t; _ } -> g t
    | CDataCon (_, _, payload) -> sum payload
    | CStruct (_, _, fs) -> sum fs
    | CPerform p -> sum p.args
    | CEffRow _ | CSort _ | CPi _ | CLit _ | CGlobal _ | CTyCon _ -> 0
    | CVar _ -> 0
  in
  let n = go Symbol.Map.empty body in
  if n > 1 then
    fail col_span "the detached continuation is used more than once (not affine)"


(* ------------------------------------------------------------------ *)
(* Term reconstruction                                                *)
(* ------------------------------------------------------------------ *)

and infer_node env ctx tm : tm * eff_row =
  let span = ctx.span in
  match tm with
  | CVar v -> (
      match lookup ctx v with
      | None -> fail span "unbound local variable %s" (Symbol.qualified v)
      | Some (q, ty) ->
          if q = QZero && ctx.mode = Runtime then
            fail span "erased (0-quantity) variable %s is read in a runtime position"
              (Symbol.qualified v);
          (ty, empty_row))
  | CGlobal (s, lvls) -> (
      match global_type env s with
      | Error e -> fail span "%s: %s" (Symbol.qualified s) e
      | Ok ty ->
          (match Core_env.find_def env s with
          | Some d
            when (d.def_intrinsic = Some Intrinsic_id.Eff_mask
                 || d.def_intrinsic = Some Intrinsic_id.Eff_mask_behind) ->
              fail span
                "`maskEff`/`maskBehindEff` may not be passed as a first-class function value"
          | Some d
            when d.def_intrinsic = Some Intrinsic_id.Debug_todo && ctx.mode = Type ->
              fail span
                "an interactive `todo` placeholder may not appear in a type or erased proof position"
          | _ -> ());
          (instantiate_levels env span ty lvls, empty_row))
  | CSort SLevel -> fail span "SLevel is only allowed as the type of a prenex erased binder"
  | CSort s -> (CSort (sort_sort s), empty_row)
  | CEffRow r ->
      check_row env ctx r;
      (CSort SEffects, empty_row)
  | CLit l -> (literal_ty env l, empty_row)
  | CPi (b, eff, ret) ->
      let prenex_level = match whnf env b.ty with CSort SLevel -> true | _ -> false in
      if prenex_level && b.qty <> QZero then
        fail span "a Level binder must be erased (quantity 0)";
      (if not prenex_level then ignore (infer_type env ctx b.ty));
      if b.qty = QZero && not (is_empty_row eff) then
        fail span "a 0-quantity arrow must have an empty effect row (effectful erased heads are forbidden)";
      check_row env ctx eff;
      let s_b = if prenex_level then SLevel else infer_type env ctx b.ty in
      let s_ret = infer_type env (bind_var ctx b.var b.qty b.ty) ret in
      let level = level_max (level_of_sort s_b) (level_of_sort s_ret) in
      (CSort (SType level), empty_row)
  | CLam (b, body) ->
      (match whnf env b.ty with
      | CSort SLevel -> fail span "a lambda cannot bind a universe level"
      | _ -> ());
      ignore (infer_type env ctx b.ty);
      let inner =
        bind_var
          { ctx with tail = false; mode = (if b.qty = QZero then Type else ctx.mode) }
          b.var b.qty b.ty
      in
      let ty, eff = infer env (without_joins inner) body in
      if b.qty = QZero && not (is_empty_row eff) then
        fail span "the body of a 0-quantity lambda must be effect-free";
      (CPi (b, eff, ty), empty_row)
  | CApp (fn, q, arg) ->
      let fty, feff = infer env (no_tail ctx) fn in
      let ret, applied = apply_one env ctx span fty q arg in
      maybe_check_decide env ctx span tm;
      (match intrinsic_head_id env tm with
      | Some id -> check_local_allocation env span id ret
      | None -> ());
      (ret, row_union env span feff applied)
  | CLet { var; qty; ty; rhs; body } ->
      ignore (infer_type env ctx ty);
      let rhs_ctx = if qty = QZero then { ctx with mode = Type; tail = false } else no_tail ctx in
      let rhs_eff = check env rhs_ctx rhs ty in
      if qty = QZero && not (is_empty_row rhs_eff) then
        fail span "a 0-quantity let right-hand side must be effect-free";
      let ty_body, eff_body = infer env (bind_var ctx var qty ty) body in
      (ty_body, row_union env span rhs_eff eff_body)
  | CLetRec (bindings, body) ->
      List.iter (fun (_, ty, _) -> ignore (infer_type env ctx ty)) bindings;
      let rec_ctx = List.fold_left (fun c (v, ty, _) -> bind_var c v QOmega ty) ctx bindings in
      let rhs_effs =
        List.map
          (fun (v, ty, rhs) ->
            let eff = check env (without_joins (no_tail rec_ctx)) rhs ty in
            if not (sub_eff env eff ctx.row) then
              fail span "a recursive right-hand side performs effects outside the allowed row";
            ignore v;
            eff)
          bindings
      in
      let ty_body, eff_body = infer env (without_joins rec_ctx) body in
      (ty_body, List.fold_left (row_union env span) eff_body rhs_effs)
  | CJoin { label; params; join_ty; join_eff; join_body; rest } ->
      if Symbol.Map.mem label ctx.jparams then
        fail span "a second-class join label is reused without leaving its scope";
      ignore
        (check_telescope env ctx
           (List.map (fun (v, q, ty) -> { var = v; qty = q; info = BExplicit; ty }) params));
      ignore (infer_type env ctx join_ty);
      check_row env ctx join_eff;
      if not (sub_eff env join_eff ctx.row) then
        fail span "a join point's effect row is not allowed at its installation site";
      let jb_ctx = { (bind_params ctx params) with row = join_eff; tail = true } in
      let jb_ty, jb_eff = infer env (without_joins jb_ctx) join_body in
      if not (conv env jb_ty join_ty) then fail span "join body type does not match join_ty";
      if not (sub_eff env jb_eff join_eff) then
        fail span "join body performs effects outside join_eff";
      let rest_ctx =
        {
          ctx with
          jparams = Symbol.Map.add label params ctx.jparams;
          jty = Symbol.Map.add label join_ty ctx.jty;
          jeff = Symbol.Map.add label join_eff ctx.jeff;
          tail = true;
        }
      in
      infer env rest_ctx rest
  | CJump (label, args) -> (
      if not ctx.tail then
        fail span "a second-class jump is only allowed in the tail position of its join's rest";
      match
        ( Symbol.Map.find_opt label ctx.jparams,
          Symbol.Map.find_opt label ctx.jty,
          Symbol.Map.find_opt label ctx.jeff )
      with
      | Some params, Some join_ty, Some join_eff ->
          if List.length args <> List.length params then
            fail span "jump argument count does not match the join point's parameters";
          let effs =
            List.map2
              (fun arg (_, q, ty) ->
                let arg_ctx =
                  if q = QZero then { ctx with mode = Type; tail = false } else no_tail ctx
                in
                let e = check env arg_ctx arg ty in
                if q = QZero && not (is_empty_row e) then
                  fail span "the argument of a 0-quantity join parameter must be effect-free";
                e)
              args params
          in
          (join_ty, List.fold_left (row_union env span) join_eff effs)
      | _ -> fail span "jump to an unknown second-class label")
  | CTupleTy ts ->
      let levels =
        List.map
          (fun t ->
            match infer_type env ctx t with
            | SEffect | SEffects | SLevel -> LConst 0
            | SType l | STrait l -> l)
          ts
      in
      (CSort (SType (List.fold_left level_max (LConst 0) levels)), empty_row)
  | CTuple ts ->
      let tys, effs = List.split (List.map (fun t -> infer env (no_tail ctx) t) ts) in
      (CTupleTy tys, List.fold_left (row_union env span) empty_row effs)
  | CTupleProj (t, i) ->
      let ty, eff = infer env (no_tail ctx) t in
      (match whnf env ty with
      | CTupleTy ts -> (
          match List.nth_opt ts i with
          | Some ty' -> (ty', eff)
          | None -> fail span "tuple projection index out of bounds")
      | _ -> fail span "tuple projection expects a tuple type")
  | CTyCon (sym, lvls, args) ->
      let n =
        match Core_env.find_nominal env sym with
        | Some n -> n
        | None -> fail span "the construct names an unknown nominal type constructor"
      in
      let lparams, tparams = split_level_params env n.nominal_params in
      if List.length lparams <> List.length lvls then
        fail span "wrong number of universe level arguments for this nominal";
      List.iter (fun b -> if b.qty <> QZero then fail span "a Level parameter must be erased") lparams;
      let tparams =
        List.map
          (fun (p : binder) ->
            let ty =
              List.fold_left2
                (fun ty b l -> map_levels_tm (Core_term.level_subst b.var l) ty)
                p.ty lparams lvls
            in
            { p with ty })
          tparams
      in
      check_type_args env ctx tparams args;
      let sort =
        List.fold_left2
          (fun s b l -> sort_map_levels (Core_term.level_subst b.var l) s)
          n.nominal_sort lparams lvls
      in
      (CSort sort, empty_row)
  | CDataCon (sym, indices, payload) -> (
      match Core_env.find_ctor env sym with
      | Some (n, c) -> constructor_application env ctx n c [] indices payload
      | None -> fail span "the construct names an unknown constructor")
  | CStruct (sym, indices, fields) ->
      let n, fs = nominal_fields env span sym in
      let lparams, tparams = split_level_params env n.nominal_params in
      if lparams <> [] then
        fail span "a struct carrying universe-level parameters cannot be literaled here";
      if List.length fs <> List.length fields then
        fail span "wrong number of struct fields";
      if List.length tparams <> List.length indices then
        fail span "wrong number of struct parameter arguments";
      check_type_args env ctx tparams indices;
      (* Fields are in declaration order and may depend on earlier fields, so
         the substitution grows as each field is checked (§2.3 structs). *)
      let _, eff, _ =
        List.fold_left
          (fun (ctx, eff, subst) (f, a) ->
            let ty = apply_subst subst f.field_binder.ty in
            let arg_ctx =
              if f.field_binder.qty = QZero then { ctx with mode = Type; tail = false }
              else no_tail ctx
            in
            let e = check env arg_ctx a ty in
            if f.field_binder.qty = QZero && not (is_empty_row e) then
              fail span "an erased struct field must be effect-free";
            ( bind_var ctx f.field_binder.var f.field_binder.qty ty,
              row_union env span eff e,
              (f.field_binder.var, a) :: subst ))
          (ctx, empty_row, List.map2 (fun b a -> (b.var, a)) tparams indices)
          (List.combine fs fields)
      in
      (CTyCon (sym, [], indices), eff)
  | CProj { target; struct_sym; field_idx } ->
      let ty, eff = infer env (no_tail ctx) target in
      (match whnf env ty with
      | CTyCon (s, lvls, args) when Symbol.equal s struct_sym ->
          let n, fs = nominal_fields env span struct_sym in
          let lparams, tparams = split_level_params env n.nominal_params in
          if List.length lparams <> List.length lvls then
            fail span "struct projection lost its universe level arguments";
          if List.length tparams <> List.length args then
            fail span "struct projection lost its parameter arguments";
          let param_subst = List.map2 (fun b a -> (b.var, a)) tparams args in
          (match List.nth_opt fs field_idx with
          | None -> fail span "struct projection index out of bounds"
          | Some f ->
              if f.field_binder.qty = QZero && ctx.mode = Runtime then
                fail span
                  "projection of an erased (0-quantity) struct field in a runtime position";
              let prior = List.filteri (fun i _ -> i < field_idx) fs in
              let prior_subst =
                List.mapi
                  (fun i f ->
                    (f.field_binder.var, CProj { target; struct_sym; field_idx = i }))
                  prior
              in
              let ty = apply_subst (prior_subst @ param_subst) f.field_binder.ty in
              let ty =
                List.fold_left2
                  (fun t b l -> map_levels_tm (Core_term.level_subst b.var l) t)
                  ty lparams lvls
              in
              (ty, eff))
      | _ -> fail span "struct projection expects a value of the named struct type")
  | CMatch m ->
      let scrut_actual, scrut_eff = infer env (no_tail ctx) m.scrut in
      if not (conv env scrut_actual m.scrut_ty) then
        fail span "a match scrutinee does not have its declared scrutinee type";
      ignore (infer_type env ctx m.scrut_ty);
      let enum_nom, ctors, scrut_lvls =
        match whnf env m.scrut_ty with
        | CTyCon (s, lvls, _) ->
            let n, cs = nominal_enum env span s in
            (n, cs, lvls)
        | _ -> fail span "a constructor match requires a nominal enumeration scrutinee type"
      in
      let enum_lparams, _ = split_level_params env enum_nom.nominal_params in
      let b, mbody =
        match whnf env m.motive with
        | CLam (b, body) when b.qty = QOmega -> (b, body)
        | CLam _ -> fail span "a match motive binder must be a runtime (omega) variable"
        | _ -> fail span "a match motive must be a lambda"
      in
      if not (conv env b.ty m.scrut_ty) then
        fail span "a match motive binder type does not match the scrutinee type";
      ignore (infer_type env (bind_var ctx b.var b.qty b.ty) mbody);
      let declared = List.map (fun (c : constructor) -> c.ctor_sym) ctors in
      let branch_syms = List.map (fun (br : c_branch) -> br.ctor_sym) m.branches in
      List.iter
        (fun s ->
          if not (List.exists (Symbol.equal s) declared) then
            fail span "a match branch names a constructor outside the scrutinee enumeration";
          if List.length (List.filter (Symbol.equal s) branch_syms) > 1 then
            fail span "a match branch is duplicated")
        branch_syms;
      let impossible_syms = List.map fst m.impossible_ctors in
      List.iter
        (fun s ->
          if not (List.exists (Symbol.equal s) declared) then
            fail span "an impossibility witness names a constructor outside the scrutinee enumeration";
          if List.exists (Symbol.equal s) branch_syms then
            fail span "a constructor is both matched and claimed impossible";
          if List.length (List.filter (Symbol.equal s) impossible_syms) > 1 then
            fail span "an impossibility witness is duplicated")
        impossible_syms;
      let branch_effs =
        List.map
          (fun (br : c_branch) ->
            match Core_env.find_ctor env br.ctor_sym with
            | None -> fail span "a match branch names an unknown constructor"
            | Some (_, c) ->
                let declared = c.ctor_implicits @ c.ctor_args in
                if List.length declared <> List.length br.bound_vars then
                  fail span "a match branch binds the wrong number of constructor arguments";
                List.iter2
                  (fun b (_, q, _) ->
                    if b.qty <> q then
                      fail span
                        "a match branch binder quantity differs from the constructor declaration")
                  declared br.bound_vars;
                let ctx' =
                  check_telescope env ctx
                    (List.map
                       (fun (v, q, ty) -> { var = v; qty = q; info = BExplicit; ty })
                       br.bound_vars)
                in
                let n_impl = List.length c.ctor_implicits in
                let rec split n xs =
                  if n = 0 then ([], xs)
                  else
                    match xs with
                    | [] -> ([], [])
                    | x :: xs' ->
                        let a, b = split (n - 1) xs' in
                        (x :: a, b)
                in
                let idx_vars, payload_vars = split n_impl br.bound_vars in
                let idx_terms = List.map (fun (v, _, _) -> CVar v) idx_vars in
                let payload_terms = List.map (fun (v, _, _) -> CVar v) payload_vars in
                let sigma =
                  branch_refinement_sigma env
                    ~idx_vars:(List.map (fun (v, _, _) -> v) idx_vars)
                    ~ctor:c ~idx_terms ~scrut_ty:m.scrut_ty
                in
                let subst_lvls t =
                  if List.length enum_lparams = List.length scrut_lvls then
                    List.fold_left2
                      (fun acc lb lvl -> map_levels_tm (Core_term.level_subst lb.var lvl) acc)
                      t enum_lparams scrut_lvls
                  else t
                in
                let _ =
                  List.fold_left2
                    (fun clone_subst (db : binder) (v, _, actual_ty) ->
                      let decl_ty = apply_subst clone_subst (subst_lvls db.ty) in
                      if
                        not
                          (conv env (apply_subst sigma actual_ty)
                             (apply_subst sigma decl_ty))
                      then
                        fail span
                          "a match branch binder type differs from the constructor declaration";
                      (db.var, CVar v) :: clone_subst)
                    [] declared br.bound_vars
                in
                let recon = CDataCon (br.ctor_sym, idx_terms, payload_terms) in
                let expected = Core_term.subst b.var recon mbody in
                let expected = apply_subst sigma expected in
                check env ctx' br.rhs expected)
          m.branches
      in
      let locals = collect_locals ctx in
      let assumptions = collect_qzero_assumptions env ctx in
      List.iter
        (fun (c : constructor) ->
          if not (List.exists (Symbol.equal c.ctor_sym) branch_syms) then
            match List.assoc_opt c.ctor_sym m.impossible_ctors with
            | None ->
                fail span "match is not exhaustive: constructor %s is not covered"
                  (Symbol.qualified c.ctor_sym)
            | Some witness ->
                let plain = Decide.disjoint env c.ctor_ret m.scrut_ty in
                let verified =
                  match witness with
                  | WDisjoint_ctor -> (
                      match plain with Some WDisjoint_ctor -> true | _ -> false)
                  | WDecide_contra -> (
                      match plain with
                      | Some WDecide_contra -> true
                      | Some WDisjoint_ctor -> false
                      | None ->
                          local_wdecide_disjoint env locals assumptions c.ctor_ret
                            m.scrut_ty)
                in
                if not verified then
                  fail span
                    "a constructor was claimed impossible but the contradiction was not independently verified")
        ctors;
      let result_ty = Core_term.subst b.var m.scrut mbody in
      (result_ty, List.fold_left (row_union env span) scrut_eff branch_effs)
  | CMatchLit m ->
      let scrut_ty, scrut_eff = infer env (no_tail ctx) m.scrut in
      ignore (infer_type env ctx m.ty);
      let seen = ref [] in
      let case_effs =
        List.map
          (fun (l, rhs) ->
            if List.exists (fun x -> x = l) !seen then
              fail span "a literal match case is duplicated";
            seen := l :: !seen;
            if not (conv env (literal_ty env l) scrut_ty) then
              fail span "a literal match case does not match the scrutinee type";
            check env (no_tail ctx) rhs m.ty)
          m.cases
      in
      let dflt_eff = check env (no_tail ctx) m.default m.ty in
      ( m.ty,
        List.fold_left (row_union env span) (row_union env span scrut_eff dflt_eff) case_effs )
  | CPerform { eff_sym; eff_args; op_idx; args } ->
      let n = effect_instance env ctx span eff_sym eff_args in
      let _, ops = effect_ops env span eff_sym in
      let op =
        match List.nth_opt ops op_idx with
        | Some op -> op
        | None -> fail span "effect operation index out of bounds"
      in
      let tparams = snd (split_level_params env n.nominal_params) in
      let param_subst = List.map2 (fun b a -> (b.var, a)) tparams eff_args in
      let op_ty = apply_subst param_subst op.op_ty in
      let ret, arg_eff = apply_type env ctx span op_ty args in
      let item = CTyCon (eff_sym, [], eff_args) in
      if not (sub_eff env (row_single item) ctx.row) then
        fail span "performing this effect is outside the allowed effect row";
      (ret, row_union env span arg_eff (row_single item))
  | CHandle h ->
      ignore (infer_type env ctx h.body_ty);
      ignore (infer_type env ctx h.ans_ty);
      if h.handlers = [] then
        fail span "a handler bundle must contain at least one handled effect";
      let seen_effs = ref [] in
      let infos =
        List.map
          (fun (hd : c_eff_handler) ->
            if List.exists (Symbol.equal hd.eff_sym) !seen_effs then
              fail span "a handler bundle handles the same effect twice";
            seen_effs := hd.eff_sym :: !seen_effs;
            if is_marker_sym env hd.eff_sym then
              fail span "a physical marker effect cannot be handled";
            let n = effect_instance env ctx span hd.eff_sym hd.eff_args in
            let _, ops = effect_ops env span hd.eff_sym in
            let tparams = snd (split_level_params env n.nominal_params) in
            let param_subst = List.map2 (fun b a -> (b.var, a)) tparams hd.eff_args in
            let item = CTyCon (hd.eff_sym, [], hd.eff_args) in
            (hd, ops, param_subst, item))
          h.handlers
      in
      let items = List.map (fun (_, _, _, item) -> item) infos in
      let pushed = { eff_items = items @ ctx.row.eff_items; eff_tail = ctx.row.eff_tail } in
      let body_ctx = without_joins { ctx with row = pushed; tail = false } in
      let body_eff = check env body_ctx h.body h.body_ty in
      let outer = without_joins { ctx with tail = false } in
      let ret_eff = check env (bind_var outer h.ret_var QOmega h.body_ty) h.ret_body h.ans_ty in
      let op_effs =
        List.concat_map
          (fun ((hd : c_eff_handler), ops, param_subst, _) ->
            let seen_ops = ref [] in
            let effs =
              List.map
                (fun (o : c_handler_op) ->
                  if List.exists (fun i -> i = o.op_idx) !seen_ops then
                    fail span "a handler has two clauses for the same effect operation";
                  seen_ops := o.op_idx :: !seen_ops;
                  let op =
                    match List.nth_opt ops o.op_idx with
                    | Some op -> op
                    | None -> fail span "handler operation index out of bounds"
                  in
                  (match (hd.tier, o.k_mode) with
                  | HTier_abort, KUnused -> ()
                  | HTier_abort, _ ->
                      fail span
                        "an abort handler branch must leave its continuation unused"
                  | HTier_tail_ops, (KTail _ | KUnused) -> ()
                  | HTier_tail_ops, _ ->
                      fail span
                        "a tail-ops handler branch must use a strict tail resume or be unused"
                  | HTier_ctl_scoped, (KScoped _ | KTail _ | KUnused) -> ()
                  | HTier_ctl_scoped, _ ->
                      fail span
                        "a scoped handler branch may not detach its continuation"
                  | HTier_ctl_detached, _ -> ());
                  let op_ty = apply_subst param_subst op.op_ty in
                  let rec peel ty params ctx' =
                    match params with
                    | [] -> (
                        match whnf env ty with
                        | CPi _ ->
                            fail span
                              "a handler binds fewer parameters than the operation provides"
                        | _ -> (ty, ctx'))
                    | (v, ty_ann) :: rest -> (
                        match whnf env ty with
                        | CPi (b, _, ret) ->
                            if not (conv env ty_ann b.ty) then
                              fail span
                                "a handler parameter type does not match the operation declaration";
                            if b.qty <> QOmega then
                              fail span
                                "an effect operation parameter must be runtime (omega)";
                            let ret = Core_term.subst b.var (CVar v) ret in
                            peel ret rest (bind_var ctx' v QOmega ty_ann)
                        | _ ->
                            fail span
                              "a handler binds more parameters than the operation provides")
                  in
                  let op_ret, ctx' = peel op_ty o.params outer in
                  let ctx', eff =
                    match o.k_mode with
                    | KUnused -> (ctx', check env ctx' o.body h.ans_ty)
                    | KTail (v, ty) | KScoped (v, ty) ->
                        ignore (infer_type env ctx' ty);
                        (match whnf env ty with
                        | CPi (b, eff, ret) ->
                            if b.qty <> QOmega then
                              fail span "a resume continuation takes a runtime parameter";
                            if not (conv env b.ty op_ret) then
                              fail span
                                "a resume continuation does not consume the operation result type";
                            if not (conv env ret h.ans_ty) then
                              fail span
                                "a resume continuation does not return the handler result type";
                            if not (sub_eff env eff outer.row) then
                              fail span
                                "a resume continuation performs effects outside the handler row"
                        | _ ->
                            fail span "a resume continuation binding must have an arrow type");
                        (match o.k_mode with
                        | KTail _ -> check_tail_resume span v o.body
                        | _ -> check_scoped_resume span v o.body);
                        (bind_var ctx' v QOmega ty, check env (bind_var ctx' v QOmega ty) o.body h.ans_ty)
                    | KDetached (v, ty) ->
                        ignore (infer_type env ctx' ty);
                        (match Core_env.intrinsic env Intrinsic_id.Ty_raw_cont with
                        | Some raw_cont_sym -> (
                            match whnf env ty with
                            | CTyCon (s, [], [ ek; a; b ])
                              when Symbol.equal s raw_cont_sym ->
                                (match whnf env ek with
                                | CEffRow r ->
                                    if not (sub_eff env r outer.row) then
                                      fail span
                                        "a detached continuation performs effects outside the handler row"
                                | _ ->
                                    fail span
                                      "a detached continuation effect argument must be an effect row");
                                if not (conv env a op_ret) then
                                  fail span
                                    "a detached continuation does not consume the operation result type";
                                if not (conv env b h.ans_ty) then
                                  fail span
                                    "a detached continuation does not return the handler result type"
                            | _ ->
                                fail span
                                  "a detached continuation binding must have type RawCont")
                        | None -> ());
                        check_detached_resume env span v o.body;
                        (bind_var ctx' v QOmega ty, check env (bind_var ctx' v QOmega ty) o.body h.ans_ty)
                  in
                  ignore ctx';
                  eff)
                hd.ops
            in
            if List.length !seen_ops <> List.length ops then
              fail span "a handler must cover every operation of its effect exhaustively";
            effs)
          infos
      in
      let net_body =
        List.fold_left (fun eff (_, _, _, item) -> row_remove env item eff) body_eff infos
      in
      (h.ans_ty, List.fold_left (row_union env span) net_body (ret_eff :: op_effs))
  | CMask m ->
      if m.skip <> 0 && m.skip <> 1 then
        fail span "an effect mask may skip only slot 0 or slot 1";
      if is_marker_sym env m.eff_sym then
        fail span "`maskEff` may not mask a physical marker effect";
      ignore (effect_instance env ctx span m.eff_sym m.eff_args);
      let item = CTyCon (m.eff_sym, [], m.eff_args) in
      let matched = project env m.eff_sym ctx.row.eff_items in
      if List.length matched <= m.skip then
        fail span "the masked effect is not installed deeply enough in the current effect row";
      let target = List.nth matched m.skip in
      if not (conv env target item) then
        fail span "the masked effect slot does not match the masked effect instance";
      let reduced_row = row_remove_nth_eff env m.eff_sym m.skip ctx.row in
      let body_ctx = { ctx with row = reduced_row } in
      let body_ty, body_eval_eff = infer env body_ctx m.body in
      if not (sub_eff env body_eval_eff reduced_row) then
        fail span "evaluating the masked thunk performs effects outside the reduced effect row";
      (match whnf env body_ty with
      | CPi (b, r, result_ty) ->
          if b.qty <> QOmega then
            fail span "`maskEff` expects a thunk with a runtime unit parameter";
          (match unit_ty env with
          | Some u when not (conv env b.ty u) -> fail span "`maskEff` expects a unit thunk"
          | _ -> ());
          if not (sub_eff env r reduced_row) then
            fail span "the masked thunk performs effects outside the reduced effect row";
          (result_ty, ctx.row)
      | _ -> fail span "`maskEff` expects a function value (a unit thunk)")
  | CIntrinsic (id, lvls, args) ->
      if id = Intrinsic_id.Debug_todo && ctx.mode = Type then
        fail span
          "an interactive `todo` placeholder may not appear in a type or erased proof position";
      if id = Intrinsic_id.Eff_mask || id = Intrinsic_id.Eff_mask_behind then
        fail span
          "`maskEff`/`maskBehindEff` must be elaborated to CMask, never kept as an intrinsic call";
      if id = Intrinsic_id.Imm_array_lit then (
        match args with
        | ty :: elems ->
            let sort = infer_type env ctx ty in
            if not (sort_le env (CSort sort) (CSort (SType (LConst 0)))) then
              fail span "an immutable array literal element type must live in Type";
            let elem_effs =
              List.map
                (fun elem ->
                  let eff =
                    check env (no_tail ctx) elem ty
                  in
                  eff)
                elems
            in
            let array_sym =
              match Core_env.lang env Lang_item.Array_type with
              | Some s -> s
              | None -> (
                  match Core_env.intrinsic env Intrinsic_id.Ty_array with
                  | Some s -> s
                  | None -> fail span "the Array type is not registered in this environment")
            in
            (CTyCon (array_sym, [], [ ty ]),
             List.fold_left (row_union env span) empty_row elem_effs)
        | [] -> fail span "an immutable array literal requires an element type")
      else begin
      let sym =
        match Core_env.intrinsic env id with
        | Some s -> s
        | None ->
            fail span "intrinsic %s is not registered in this environment"
              (Intrinsic_id.to_string id)
      in
      (match Core_env.find_def env sym with
      | Some d when d.def_intrinsic = Some id -> ()
      | _ ->
          fail span "intrinsic %s is registered to an inconsistent symbol"
            (Intrinsic_id.to_string id));
      let ty = instantiate_levels env span (global_type_ty env span sym) lvls in
      let ty, eff = apply_type env ctx span ty args in
      (match id with Intrinsic_id.Proof_decide -> maybe_check_decide env ctx span tm | _ -> ());
      check_local_allocation env span id ty;
      (ty, eff)
      end

and global_type_ty env span sym =
  match global_type env sym with
  | Ok t -> t
  | Error e -> fail span "%s: %s" (Symbol.qualified sym) e

(* ------------------------------------------------------------------ *)
(* Module checking                                                    *)
(* ------------------------------------------------------------------ *)

let nominal_level_bound (n : nominal) =
  match n.nominal_sort with
  | SType l | STrait l -> Some l
  | SEffect | SEffects | SLevel -> None

let check_nominal env (n : nominal) =
  if n.nominal_sort = SLevel then
    fail n.nominal_span "a nominal type cannot live at sort SLevel";
  let ctx = check_telescope env (empty_ctx n.nominal_span empty_row) n.nominal_params in
  let bound = nominal_level_bound n in
  let check_member ctx ty =
    match bound with
    | None -> ignore (infer_type env ctx ty)
    | Some l_out ->
        let sort = infer_type env ctx ty in
        if not (level_le (level_of_sort sort) l_out) then
          fail n.nominal_span
            "a member type lives above the nominal type's declared universe level"
  in
  match n.nominal_kind with
  | Abstract -> ()
  | Struct fields | Trait fields ->
      let names = ref [] in
      List.iter
        (fun (f : field) ->
          if List.mem f.field_name !names then
            fail n.nominal_span "duplicate field name %s" f.field_name;
          names := f.field_name :: !names)
        fields;
      let ctx, _ =
        List.fold_left
          (fun (ctx, prior_defaults) (f : field) ->
            let b = f.field_binder in
            (match whnf env b.ty with
            | CSort SLevel ->
                if b.qty <> QZero then
                  fail n.nominal_span "a Level field binder must be erased (quantity 0)"
            | _ -> check_member ctx b.ty);
            (match f.field_default with
            | None -> ()
            | Some d when b.qty = QZero && decide_args env d <> [] -> (
                match decide_args env d with
                | [ goal ] ->
                    if not (conv env goal b.ty) then
                      fail n.nominal_span
                        "erased field `decide` default type mismatch";
                    let subst_goal =
                      List.fold_left
                        (fun acc (v, def_tm) -> Core_term.subst v def_tm acc)
                        goal prior_defaults
                    in
                    let remaining_locals =
                      Symbol.Set.filter
                        (fun v -> Symbol.Map.mem v ctx.vars)
                        (Core_term.free_vars subst_goal)
                    in
                    if Symbol.Set.is_empty remaining_locals then
                      let subst_d =
                        CIntrinsic (Intrinsic_id.Proof_decide, [], [ subst_goal ])
                      in
                      if not (Decide.check env ~assumptions:[] ~locals:[] ~goal:subst_goal subst_d) then
                        fail n.nominal_span
                          "a `decide` proof term was not independently verified for its goal"
                | _ ->
                    let def_ctx =
                      if b.qty = QZero then { ctx with mode = Type; tail = false }
                      else no_tail ctx
                    in
                    let eff = check env def_ctx d b.ty in
                    if not (is_empty_row eff) then
                      fail n.nominal_span "a field default value must be effect-free")
            | Some d ->
                let def_ctx =
                  if b.qty = QZero then { ctx with mode = Type; tail = false }
                  else no_tail ctx
                in
                let eff = check env def_ctx d b.ty in
                if not (is_empty_row eff) then
                  fail n.nominal_span "a field default value must be effect-free");
            let prior_defaults' =
              match f.field_default with
              | Some d -> (b.var, d) :: prior_defaults
              | None -> prior_defaults
            in
            (bind_var ctx b.var b.qty b.ty, prior_defaults'))
          (ctx, []) fields
      in
      ignore ctx
  | Enum ctors ->
      List.iter
        (fun (c : constructor) ->
          let bind_constructor_arg ~physical ctx (b : binder) =
            (match whnf env b.ty with
            | CSort SLevel ->
                if b.qty <> QZero then
                  fail n.nominal_span "a Level constructor binder must be erased"
            | _ when physical -> check_member ctx b.ty
            | _ -> ignore (infer_type env ctx b.ty));
            bind_var ctx b.var b.qty b.ty
          in
          let implicit_ctx = List.fold_left (bind_constructor_arg ~physical:false) ctx c.ctor_implicits in
          let ctx_c = match c.ctor_record with
            | None -> List.fold_left (bind_constructor_arg ~physical:true) implicit_ctx c.ctor_args
            | Some fields ->
                if List.length fields <> List.length c.ctor_args then
                  fail n.nominal_span "inline-record constructor fields do not match its payload";
                let names = Hashtbl.create (List.length fields) in
                List.fold_left2 (fun ctx field binder ->
                  if Hashtbl.mem names field.field_name then
                    fail n.nominal_span "duplicate inline-record field '%s'" field.field_name;
                  Hashtbl.add names field.field_name ();
                  let declared = field.field_binder in
                  if not (Symbol.equal declared.var binder.var) || declared.qty <> binder.qty
                     || not (conv env declared.ty binder.ty) then
                    fail n.nominal_span "inline-record field type does not match its payload position";
                  Option.iter (fun default ->
                    let eff = check env (no_tail ctx) default binder.ty in
                    if not (is_empty_row eff) then
                      fail n.nominal_span "an inline-record field default must be effect-free")
                    field.field_default;
                  bind_constructor_arg ~physical:true ctx binder) implicit_ctx fields c.ctor_args
          in
          (match whnf env c.ctor_ret with
          | CTyCon (s, _, _) when Symbol.equal s n.nominal_sym -> ()
          | _ ->
              fail n.nominal_span "constructor %s does not return the nominal type"
                (Symbol.qualified c.ctor_sym));
          check_member ctx_c c.ctor_ret;
          if List.exists (fun (b : binder) -> b.qty = QZero) c.ctor_args then
            fail n.nominal_span "a constructor runtime argument cannot be erased")
        ctors
  | Effect ops ->
      let seen = ref [] in
      let rec check_op_params ty =
        match whnf env ty with
        | CPi (b, _, ret) ->
            if b.qty <> QOmega then
              fail n.nominal_span
                "every effect operation parameter must be runtime (omega)";
            check_op_params ret
        | _ -> ()
      in
      List.iter
        (fun (op : operation) ->
          if List.exists (Symbol.equal op.op_sym) !seen then
            fail n.nominal_span "duplicate effect operation %s" (Symbol.qualified op.op_sym);
          seen := op.op_sym :: !seen;
          (match whnf env op.op_ty with
          | CPi _ -> ()
          | _ -> fail n.nominal_span "an effect operation must have a function type");
          ignore (infer_type env ctx op.op_ty);
          check_op_params op.op_ty)
        ops

let check_definition env (d : definition) =
  let ctx0 = empty_ctx d.def_span empty_row in
  ignore (infer_type env ctx0 d.def_ty);
  check_row env ctx0 d.def_eff;
  match d.def_body with
  | None -> ()
  | Some body ->
      let eff = check env { ctx0 with row = d.def_eff } body d.def_ty in
      if not (sub_eff env eff d.def_eff) then
        fail d.def_span "a definition body performs effects outside its declared effect row";
      let value_binding =
        d.def_is_value || match whnf env d.def_ty with CPi _ -> false | _ -> true
      in
      if value_binding then (
        if not (is_empty_row d.def_eff) then
          fail d.def_span "a module-level value binding must have an empty effect row";
        if not (is_empty_row eff) then
          fail d.def_span "a module-level value binding must be effect-free")

let check_module env (m : modul) =
  let seen_defs = ref [] in
  List.iter
    (fun (d : definition) ->
      if List.exists (Symbol.equal d.def_sym) !seen_defs then
        fail d.def_span "duplicate definition %s" (Symbol.qualified d.def_sym);
      seen_defs := d.def_sym :: !seen_defs)
    m.defs;
  let seen_nominals = ref [] in
  List.iter
    (fun (n : nominal) ->
      if List.exists (Symbol.equal n.nominal_sym) !seen_nominals then
        fail n.nominal_span "duplicate nominal type %s" (Symbol.qualified n.nominal_sym);
      seen_nominals := n.nominal_sym :: !seen_nominals)
    m.nominals;
  let seen_ctors = ref [] in
  List.iter
    (fun (n : nominal) ->
      match n.nominal_kind with
      | Enum cs ->
          List.iter
            (fun (c : constructor) ->
              if List.exists (Symbol.equal c.ctor_sym) !seen_ctors then
                fail n.nominal_span "duplicate constructor %s" (Symbol.qualified c.ctor_sym);
              seen_ctors := c.ctor_sym :: !seen_ctors)
            cs
      | Abstract | Struct _ | Trait _ | Effect _ -> ())
    m.nominals;
  (* Nominals of this module are visible to their own declarations (mutual
     recursion).  Definitions become visible one at a time, only after being
     checked, so no body can justify itself with an unchecked later binding. *)
  let local = Core_env.add_module env { m with defs = [] } in
  List.iter (check_nominal local) m.nominals;
  (* A module is one recursive group: every definition is visible while its
     peers are checked, exactly as [Core_env.add_module] will publish them. *)
  let full = Core_env.add_module local m in
  List.iter (check_definition full) m.defs
