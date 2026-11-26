(** Unification for the Phase 1a type kernel.

    Two properties are load bearing here:

    - Every call is transactional. On either [Blocked] or a hard [Clash] all bindings,
      level adjustments and row rewrites made during the call are rolled back through
      {!Types.Trail}.
    - A hard error always wins over a blocked one. Traversal therefore keeps looking at
      sibling positions after discovering an untouchable outer metavariable, so that e.g.
      a rigid constructor clash elsewhere in the same type is reported deterministically.

    Rows follow Leijen's scoped-label algorithm: distinct labels commute, identical labels
    compare outermost-first (duplicates shadow inner ones), and [rewrite_row] extends a
    variable tail when the requested label is absent, unless that variable is also the
    terminal tail of the other row. *)

open Types

type error = Blocked | Clash of string
type outcome = Done | Stuck | Conflict of string
type equations = (int, t) Hashtbl.t
type rewrite = Rewritten of t * t | Rewrite_stuck | Rewrite_conflict of string

let show_error = function
  | Blocked -> "unification blocked on an outer untouchable metavariable"
  | Clash message -> message

(* ------------------------------------------------------------------ *)
(* Resolution                                                          *)
(* ------------------------------------------------------------------ *)

(** Resolve links and apply local branch equations. Equations map a skolem's binder id to
    the type it was refined to by a GADT branch. *)
let rec deref equations t =
  match t with
  | TVar tv -> (
      match tv.link with Some linked -> deref equations linked | None -> t
    )
  | TSkolem (binder, _) -> (
      match equations with
      | None -> t
      | Some table -> (
          match Hashtbl.find_opt table binder.binder_id with
          | Some refined -> deref equations refined
          | None -> t
        )
    )
  | _ -> t

let rec kind_of equations t =
  match deref equations t with
  | TVar tv -> tv.kind
  | TBound b -> b.binder_kind
  | TSkolem (b, _) -> b.binder_kind
  | TCon info -> info.kind
  | TApp (f, x) -> (
      match deref equations f with
      | TCon info when is_core "Coercible" info ->
          KArrow (kind_of equations x, KConstraint)
      | _ -> (
          match kind_of equations f with KArrow (_, result) -> result | _ -> KType
        )
    )
  | TArrow _ -> KType
  | TTuple _ -> KType
  | TForall (_, body) | TQual (_, body) -> kind_of equations body
  | TRow_empty -> KRow
  | TRow_extend _ -> KRow

let kind_is equations t expected = equal_kind (kind_of equations t) expected

(* ------------------------------------------------------------------ *)
(* Occurs, impredicativity, skolem escape                              *)
(* ------------------------------------------------------------------ *)

let rec occurs equations tv t =
  match deref equations t with
  | TVar other -> other.id = tv.id
  | TBound _ | TSkolem _ | TCon _ -> false
  | TApp (f, x) -> occurs equations tv f || occurs equations tv x
  | TArrow (a, b) -> occurs equations tv a || occurs equations tv b
  | TTuple elements -> List.exists (occurs equations tv) elements
  | TForall (_, body) -> occurs equations tv body
  | TQual (constraints, body) ->
      occurs equations tv body
      || List.exists (exists_constraint_type (occurs equations tv)) constraints
  | TRow_empty -> false
  | TRow_extend (_, field, rest) -> occurs equations tv field || occurs equations tv rest

(** Metavariables only bind monotypes: nested quantifiers and evidence-bearing types must
    be checked explicitly rather than captured by a metavariable. *)
let rec contains_forall equations t =
  match deref equations t with
  | TVar _ | TBound _ | TSkolem _ | TCon _ | TRow_empty -> false
  | TApp (f, x) -> contains_forall equations f || contains_forall equations x
  | TArrow (a, b) -> contains_forall equations a || contains_forall equations b
  | TTuple elements -> List.exists (contains_forall equations) elements
  | TForall _ | TQual _ -> true
  | TRow_extend (_, field, rest) ->
      contains_forall equations field || contains_forall equations rest

(** A [TBound] only has meaning inside the [TForall] that introduces it. Unifying two
    quantified schemes substitutes both bodies with shared bound variables; a free
    metavariable must never capture one of those, or it would escape the quantifier (e.g.
    [forall a. a -> Unit] would wrongly equal [forall b. ?outer -> Unit]). *)
let rec contains_bound equations t =
  match deref equations t with
  | TBound _ -> true
  | TVar _ | TSkolem _ | TCon _ | TRow_empty -> false
  | TApp (f, x) -> contains_bound equations f || contains_bound equations x
  | TArrow (a, b) -> contains_bound equations a || contains_bound equations b
  | TTuple elements -> List.exists (contains_bound equations) elements
  | TForall (_, body) -> contains_bound equations body
  | TQual (constraints, body) ->
      contains_bound equations body
      || List.exists (exists_constraint_type (contains_bound equations)) constraints
  | TRow_extend (_, field, rest) ->
      contains_bound equations field || contains_bound equations rest

(** A skolem created in a deeper scope (higher level) must not be captured by a
    metavariable from an outer scope. *)
let rec has_escaping_skolem equations ~level t =
  match deref equations t with
  | TSkolem (_, skolem_level) -> skolem_level > level
  | TVar _ | TBound _ | TCon _ | TRow_empty -> false
  | TApp (f, x) ->
      has_escaping_skolem equations ~level f || has_escaping_skolem equations ~level x
  | TArrow (a, b) ->
      has_escaping_skolem equations ~level a || has_escaping_skolem equations ~level b
  | TTuple elements -> List.exists (has_escaping_skolem equations ~level) elements
  | TForall (_, body) -> has_escaping_skolem equations ~level body
  | TQual (constraints, body) ->
      has_escaping_skolem equations ~level body
      || List.exists
           (exists_constraint_type (has_escaping_skolem equations ~level))
           constraints
  | TRow_extend (_, field, rest) ->
      has_escaping_skolem equations ~level field
      || has_escaping_skolem equations ~level rest

(** Rémy level propagation: every free metavariable in the candidate is lowered to at most
    the level of the variable being bound. *)
let rec lower_levels equations ~target t =
  match deref equations t with
  | TVar tv -> if tv.level > target then set_level tv target
  | TBound _ | TSkolem _ | TCon _ | TRow_empty -> ()
  | TApp (f, x) ->
      lower_levels equations ~target f;
      lower_levels equations ~target x
  | TArrow (a, b) ->
      lower_levels equations ~target a;
      lower_levels equations ~target b
  | TTuple elements -> List.iter (lower_levels equations ~target) elements
  | TForall (_, body) -> lower_levels equations ~target body
  | TQual (constraints, body) ->
      List.iter (iter_constraint_types (lower_levels equations ~target)) constraints;
      lower_levels equations ~target body
  | TRow_extend (_, field, rest) ->
      lower_levels equations ~target field;
      lower_levels equations ~target rest

(* ------------------------------------------------------------------ *)
(* Combining outcomes                                                  *)
(* ------------------------------------------------------------------ *)

(** [seq first rest] keeps the stronger outcome: a hard [Conflict] beats a [Stuck], which
    beats [Done]. [rest] is only forced when [first] is not already a conflict, which is
    what lets a blocked position keep scanning sibling positions for a hard error. *)
let seq first rest =
  match first with
  | Conflict _ -> first
  | Stuck -> (
      match rest () with Conflict _ as conflict -> conflict | _ -> Stuck
    )
  | Done -> rest ()

(* ------------------------------------------------------------------ *)
(* Kind guards                                                         *)
(* ------------------------------------------------------------------ *)

let rec includes_constraint_kind = function
  | KConstraint -> true
  | KArrow (a, b) -> includes_constraint_kind a || includes_constraint_kind b
  | _ -> false

let app_kinds_ok equations f x =
  let argument_kind = kind_of equations x in
  match deref equations f with
  | TCon info when is_core "Coercible" info || is_core "TypeRep" info ->
      not (includes_constraint_kind argument_kind)
  | _ -> (
      match kind_of equations f with
      | KArrow (parameter, _) -> equal_kind parameter argument_kind
      | _ -> false
    )

let arrow_kinds_ok equations a b = kind_is equations a KType && kind_is equations b KType

(** Validate only the immediate row node. Suffixes are validated when the recursion
    reaches them, avoiding a quadratic rescan of the whole tail. *)
let row_node_ok equations row =
  match deref equations row with
  | TRow_empty -> true
  | TVar tv -> equal_kind tv.kind KRow
  | TBound b -> equal_kind b.binder_kind KRow
  | TSkolem (b, _) -> equal_kind b.binder_kind KRow
  | TRow_extend (_, field, rest) ->
      kind_is equations field KType && kind_is equations rest KRow
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Unification proper                                                  *)
(* ------------------------------------------------------------------ *)

let rec unify_t ~gadt_level equations a b =
  let a = deref equations a in
  let b = deref equations b in
  match (a, b) with
  | TVar x, TVar y ->
      if x.id = y.id then Done
      else if x.level >= y.level then bind_var ~gadt_level equations x (TVar y)
      else bind_var ~gadt_level equations y (TVar x)
  | TVar x, other | other, TVar x -> bind_var ~gadt_level equations x other
  | TCon left, TCon right ->
      if left.stamp = right.stamp then Done
      else
        Conflict
          (Printf.sprintf "cannot unify distinct type constructors %s and %s" left.name
             right.name
          )
  | TApp (f1, x1), TApp (f2, x2) ->
      if not (app_kinds_ok equations f1 x1 && app_kinds_ok equations f2 x2) then
        Conflict
          (Printf.sprintf "ill-kinded application %s ~ %s"
             (Types.show (TApp (f1, x1)))
             (Types.show (TApp (f2, x2)))
          )
      else
        seq (unify_t ~gadt_level equations f1 f2) (fun () ->
            unify_t ~gadt_level equations x1 x2
        )
  | TArrow (a1, b1), TArrow (a2, b2) ->
      if not (arrow_kinds_ok equations a1 b1 && arrow_kinds_ok equations a2 b2) then
        Conflict
          (Printf.sprintf "ill-kinded arrow %s -> %s" (Types.show a1) (Types.show b1))
      else
        seq (unify_t ~gadt_level equations a1 a2) (fun () ->
            unify_t ~gadt_level equations b1 b2
        )
  | TTuple left, TTuple right ->
      if List.length left <> List.length right then
        Conflict
          (Printf.sprintf "tuple arity mismatch: %s vs %s" (Types.show a) (Types.show b))
      else if
        not
          (List.for_all (fun element -> kind_is equations element KType) left
          && List.for_all (fun element -> kind_is equations element KType) right
          )
      then Conflict "ill-kinded tuple element"
      else unify_pairs ~gadt_level equations Done (List.combine left right)
  | TForall (binders_a, body_a), TForall (binders_b, body_b) ->
      unify_foralls ~gadt_level equations binders_a body_a binders_b body_b
  | TQual (left, body_l), TQual (right, body_r) ->
      seq (unify_constraints ~gadt_level equations left right) (fun () ->
          unify_t ~gadt_level equations body_l body_r
      )
  | TSkolem (left, _), TSkolem (right, _) ->
      if left.binder_id = right.binder_id then Done
      else
        Conflict
          (Printf.sprintf "rigid skolem %s does not match %s" left.binder_name
             right.binder_name
          )
  | TBound left, TBound right ->
      if left.binder_id = right.binder_id then Done
      else
        Conflict
          (Printf.sprintf "rigid type variable %s does not match %s" left.binder_name
             right.binder_name
          )
  | (TSkolem _ | TBound _), _ | _, (TSkolem _ | TBound _) ->
      Conflict
        (Printf.sprintf "rigid type %s does not match %s" (Types.show a) (Types.show b))
  | (TRow_empty | TRow_extend _), (TRow_empty | TRow_extend _) ->
      unify_rows ~gadt_level equations a b
  | _ -> Conflict (Printf.sprintf "cannot unify %s with %s" (Types.show a) (Types.show b))

and bind_var ~gadt_level equations tv candidate =
  let candidate = deref equations candidate in
  if occurs equations tv candidate then
    Conflict (Printf.sprintf "occurs check: ?%d occurs in %s" tv.id (Types.show candidate))
  else if contains_forall equations candidate then
    Conflict
      (Printf.sprintf "impredicative type: metavariable ?%d cannot bind %s" tv.id
         (Types.show candidate)
      )
  else if contains_bound equations candidate then
    Conflict
      (Printf.sprintf
         "rigid scoped type variable escapes: metavariable ?%d cannot bind %s" tv.id
         (Types.show candidate)
      )
  else if not (kind_is equations candidate tv.kind) then
    Conflict
      (Printf.sprintf "kind mismatch: ?%d has kind %s but candidate %s has kind %s" tv.id
         (show_kind tv.kind) (Types.show candidate)
         (show_kind (kind_of equations candidate))
      )
  else if has_escaping_skolem equations ~level:tv.level candidate then
    Conflict
      (Printf.sprintf "skolem escape: ?%d (level %d) cannot capture %s" tv.id tv.level
         (Types.show candidate)
      )
  else if tv.level < gadt_level then Stuck
  else begin
    lower_levels equations ~target:tv.level candidate;
    set_link tv candidate;
    Done
  end

and unify_foralls ~gadt_level equations binders_a body_a binders_b body_b =
  if List.length binders_a <> List.length binders_b then
    Conflict "forall quantifier arity mismatch"
  else
    let rec pair mapping_a mapping_b left right =
      match (left, right) with
      | [], [] -> Some (mapping_a, mapping_b)
      | left_binder :: left_rest, right_binder :: right_rest ->
          if not (equal_kind left_binder.binder_kind right_binder.binder_kind) then None
          else
            let shared =
              fresh_binder ~name:left_binder.binder_name left_binder.binder_kind
            in
            pair
              ((left_binder.binder_id, TBound shared) :: mapping_a)
              ((right_binder.binder_id, TBound shared) :: mapping_b)
              left_rest right_rest
      | _ -> None
    in
    match pair [] [] binders_a binders_b with
    | None -> Conflict "forall binder kinds differ"
    | Some (mapping_a, mapping_b) ->
        unify_t ~gadt_level equations
          (Types.subst mapping_a body_a)
          (Types.subst mapping_b body_b)

and unify_constraints ~gadt_level equations left right =
  match (left, right) with
  | [], [] -> Done
  | l :: ls, r :: rs ->
      seq (unify_constraint ~gadt_level equations l r) (fun () ->
          unify_constraints ~gadt_level equations ls rs
      )
  | _ -> Conflict "qualified types have different numbers of premises"

and unify_constraint ~gadt_level equations left right =
  let unify = unify_t ~gadt_level equations in
  match (left, right) with
  | CPred l, CPred r -> unify l r
  | CRowFields (l, lr), CRowFields (r, rr) -> seq (unify l r) (fun () -> unify lr rr)
  | CLacks (l, lp), CLacks (r, rp) ->
      if List.length lp <> List.length rp then Conflict "lacks clauses differ"
      else
        seq (unify l r) (fun () ->
            unify_pairs ~gadt_level equations Done (List.combine lp rp)
        )
  | CForall (l, lp, lh), CForall (r, rp, rh) ->
      unify_foralls ~gadt_level equations l (qualify lp lh) r (qualify rp rh)
  | _ -> Conflict "qualified types have different premises"

and unify_pairs ~gadt_level equations accumulated pairs =
  match pairs with
  | [] -> accumulated
  | (left, right) :: rest -> (
      let accumulated =
        seq accumulated (fun () -> unify_t ~gadt_level equations left right)
      in
      match accumulated with
      | Conflict _ -> accumulated
      | _ -> unify_pairs ~gadt_level equations accumulated rest
    )

and same_tail equations a b =
  match (deref equations a, deref equations b) with
  | TVar left, TVar right -> left.id = right.id
  | _ -> false

and has_terminal_tail equations id row =
  match deref equations row with
  | TRow_extend (_, _, rest) -> has_terminal_tail equations id rest
  | TVar tv -> tv.id = id
  | _ -> false

and unify_rows ~gadt_level equations row_a row_b =
  if not (row_node_ok equations row_a && row_node_ok equations row_b) then
    Conflict
      (Printf.sprintf "ill-kinded row unification %s ~ %s" (Types.show row_a)
         (Types.show row_b)
      )
  else
    let a = deref equations row_a in
    let b = deref equations row_b in
    match (a, b) with
    | TRow_empty, TRow_empty -> Done
    | TVar _, _ | _, TVar _ -> unify_t ~gadt_level equations a b
    | TRow_extend (label_a, field_a, tail_a), TRow_extend (label_b, field_b, tail_b) -> (
        if Symbol.equal label_a label_b then
          seq (unify_t ~gadt_level equations field_a field_b) (fun () ->
              unify_rows ~gadt_level equations tail_a tail_b
          )
        else
          match rewrite_row ~gadt_level equations ~source_tail:tail_a label_a b with
          | Rewrite_conflict message -> Conflict message
          | Rewrite_stuck -> check_blocked_row ~gadt_level equations a b
          | Rewritten (field, rest) ->
              seq (unify_t ~gadt_level equations field_a field) (fun () ->
                  unify_rows ~gadt_level equations tail_a rest
              )
      )
    | TRow_empty, TRow_extend _ | TRow_extend _, TRow_empty ->
        Conflict
          (Printf.sprintf "cannot unify rows %s and %s" (Types.show a) (Types.show b))
    | TBound left, TBound right ->
        if left.binder_id = right.binder_id then Done
        else
          Conflict
            (Printf.sprintf "rigid row variable %s does not match %s" left.binder_name
               right.binder_name
            )
    | TSkolem (left, _), TSkolem (right, _) ->
        if left.binder_id = right.binder_id then Done
        else
          Conflict
            (Printf.sprintf "rigid row skolem %s does not match %s" left.binder_name
               right.binder_name
            )
    | _ ->
        Conflict
          (Printf.sprintf "cannot unify rows %s and %s" (Types.show a) (Types.show b))

(* A locked tail cannot be rewritten, but known prefixes still constrain one
   another. Consume each label's occurrences in order before deferring. *)
and check_blocked_row ~gadt_level equations left right =
  let fields = Hashtbl.create 8 in
  let remaining = ref 0 in
  let rec collect row =
    match deref equations row with
    | TRow_extend (label, field, rest) ->
        let key = Symbol.id label in
        let queue =
          match Hashtbl.find_opt fields key with
          | Some queue -> queue
          | None ->
              let queue = Queue.create () in
              Hashtbl.add fields key queue;
              queue
        in
        Queue.add field queue;
        incr remaining;
        collect rest
    | tail -> tail
  in
  let right_tail = collect right in
  let rec compare unmatched row =
    match deref equations row with
    | TRow_extend (label, field, rest) -> (
        match Hashtbl.find_opt fields (Symbol.id label) with
        | Some queue when not (Queue.is_empty queue) ->
            let right = Queue.take queue in
            decr remaining;
            seq (unify_t ~gadt_level equations field right) (fun () ->
                compare unmatched rest
            )
        | _ -> compare true rest
      )
    | tail ->
        if (unmatched || !remaining > 0) && same_tail equations tail right_tail then
          Conflict "row unification would loop on a shared tail metavariable"
        else if !remaining > 0 then
          match tail with
          | TVar _ -> Stuck
          | _ -> Conflict "closed or rigid row is missing fields"
        else Stuck
  in
  compare false left

and rewrite_row ~gadt_level equations ~source_tail label row =
  match deref equations row with
  | TRow_extend (current, field, rest) -> (
      if Symbol.equal label current then Rewritten (field, rest)
      else
        match rewrite_row ~gadt_level equations ~source_tail label rest with
        | Rewritten (found, remaining) ->
            Rewritten (found, TRow_extend (current, field, remaining))
        | other -> other
    )
  | TRow_empty ->
      Rewrite_conflict (Printf.sprintf "row does not contain label %s" (Symbol.text label))
  | TVar tv when has_terminal_tail equations tv.id source_tail ->
      Rewrite_conflict "row unification would loop on a shared tail metavariable"
  | TVar tv -> (
      let field = fresh ~level:tv.level KType in
      let tail = fresh ~level:tv.level KRow in
      match bind_var ~gadt_level equations tv (TRow_extend (label, field, tail)) with
      | Done -> Rewritten (field, tail)
      | Stuck -> Rewrite_stuck
      | Conflict message -> Rewrite_conflict message
    )
  | other -> Rewrite_conflict (Printf.sprintf "%s is not a row" (Types.show other))

(* ------------------------------------------------------------------ *)
(* Public entry point                                                  *)
(* ------------------------------------------------------------------ *)

let make_equations = function
  | None -> None
  | Some pairs ->
      let table = Hashtbl.create (max 1 (List.length pairs)) in
      List.iter (fun (id, t) -> Hashtbl.replace table id t) pairs;
      Some table

let unify ?gadt_level ?equations t1 t2 =
  let gadt_level = match gadt_level with Some level -> level | None -> 0 in
  let equations = make_equations equations in
  let snapshot = Trail.snapshot () in
  match unify_t ~gadt_level equations t1 t2 with
  | Done ->
      Trail.commit snapshot;
      Ok ()
  | Stuck ->
      Trail.rollback snapshot;
      Error Blocked
  | Conflict message ->
      Trail.rollback snapshot;
      Error (Clash message)
