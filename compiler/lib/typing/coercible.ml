(** Complete, terminating proof search for the internal [Coercible] relation.

    The solver implements the finite-induction proof semantics of the design:

    - quantified types, constraint kinds and kind mismatches are outside the domain;
    - reflexive goals short-circuit;
    - higher-kinded goals are compared by finite eta expansion;
    - row goals require the same normalized field sequence, the same tail and pointwise
      coercible fields;
    - protocol row goals ([KTraits]) require the same member multiset and the same tail;
      protocol elements are closed ground contracts with no [newtype] representation, so
      member order is not observable; a flexible tail leaves the goal [Blocked];
    - base-kind goals combine GADT-local evidence (symmetry, transitivity and
      higher-kinded congruence) with structural role decomposition and [newtype]
      unfolding, guarded by a path-local visited-pair set and a fixed depth budget.
      Opposite-side unfoldings commute: search the pair with both unfolded once, then try
      structural and local-evidence proofs with only one side unfolded.

    Metavariables are only inspected: this module never links, levels or unlinks a
    [Types.tvar]. Every search branch receives its own immutable copy of the visited path,
    so competing candidates never prune one another. *)

type result =
  | Proved
  | Blocked
    (* An unbound metavariable prevents a decision; the caller should retry after
       unification has made progress. *)
  | Refuted of string

type env = {
  lookup_newtype : int -> (Types.binder list * Types.t) option;
      (** [Some (parameters, rhs)] only when the constructor of the [newtype] with this
          stamp is visible in the current scope. *)
  local_assumptions : (Types.t * Types.t) list;
      (** Atomic [Coercible] evidence injected by the enclosing signature or GADT branch.
      *)
  max_depth : int;
}

(* ------------------------------------------------------------------ *)
(* Result lattice                                                      *)
(* ------------------------------------------------------------------ *)

let rank = function Proved -> 2 | Blocked -> 1 | Refuted _ -> 0

(** Keep the stronger of two alternative candidate results. On equal ranks the first
    candidate wins, which keeps conflict messages deterministic. *)
let better left right = if rank left >= rank right then left else right

(** Fold lazy alternative candidates into [best], stopping as soon as one is proved. *)
let try_alternatives best alternatives =
  let rec go best = function
    | _ when match best with Some Proved -> true | _ -> false -> best
    | [] -> best
    | alternative :: rest ->
        let result = alternative () in
        let best =
          match best with
          | None -> Some result
          | Some current -> Some (better current result)
        in
        go best rest
  in
  go best alternatives

(** Conjunction of subgoals, evaluated left-to-right. A refuted subgoal settles the whole
    conjunction, so later subgoals are not searched. *)
let conjunction_lazy thunks =
  let rec go blocked = function
    | [] -> if blocked then Blocked else Proved
    | thunk :: rest -> (
        match thunk () with
        | Refuted _ as refutation -> refutation
        | Proved -> go blocked rest
        | Blocked -> go true rest
      )
  in
  go false thunks

let refuted format = Printf.ksprintf (fun message -> Refuted message) format

(* ------------------------------------------------------------------ *)
(* Kinds                                                               *)
(* ------------------------------------------------------------------ *)

let rec kind_contains_constraint = function
  | Types.KConstraint -> true
  | Types.KArrow (domain, codomain) ->
      kind_contains_constraint domain || kind_contains_constraint codomain
  | Types.KType | Types.KRow | Types.KTraits | Types.KUser _ -> false

(* ------------------------------------------------------------------ *)
(* Inspection                                                          *)
(* ------------------------------------------------------------------ *)

let rec has_quantifier t =
  match Types.repr t with
  | Types.TForall _ | Types.TQual _ -> true
  | Types.TVar _ | Types.TBound _ | Types.TSkolem _ | Types.TCon _ | Types.TRow_empty
  | Types.TTraits_empty ->
      false
  | Types.TApp (head, argument) -> has_quantifier head || has_quantifier argument
  | Types.TArrow (domain, codomain) -> has_quantifier domain || has_quantifier codomain
  | Types.TTuple elements -> List.exists has_quantifier elements
  | Types.TRow_extend (_, field, rest) -> has_quantifier field || has_quantifier rest
  | Types.TTraits_extend (member, rest) -> has_quantifier member || has_quantifier rest

let is_unbound t = match Types.repr t with Types.TVar _ -> true | _ -> false

let rec spine accumulated t =
  match Types.repr t with
  | Types.TApp (head, argument) -> spine (argument :: accumulated) head
  | head -> (head, accumulated)

let has_unbound_head t =
  let head, _ = spine [] t in
  is_unbound head

(** Normalise a fully saturated builtin arrow application to [TArrow]. Arrow kinds
    themselves keep their partial application shape so eta expansion can still apply. *)
let normalize t =
  let t = Types.repr t in
  match t with
  | Types.TApp _ -> (
      let head, arguments = spine [] t in
      match (head, arguments) with
      | Types.TCon info, [ _; _ ] when String.equal info.name "->" ->
          Types.application head arguments
      | _ -> t
    )
  | _ -> t

let row_fields row =
  let rec go accumulated t =
    match Types.repr t with
    | Types.TRow_extend (label, field, rest) -> go ((label, field) :: accumulated) rest
    | tail -> (List.rev accumulated, tail)
  in
  go [] row

(** UTF-8 (bytewise) label order. [List.stable_sort] preserves the relative order of
    duplicate labels, which is the physical slot order used for shadowing. *)
let sort_fields fields =
  List.stable_sort
    (fun (left, _) (right, _) -> String.compare (Symbol.text left) (Symbol.text right))
    fields

let rec take count items =
  if count <= 0 then []
  else match items with [] -> [] | item :: rest -> item :: take (count - 1) rest

let rec drop count items =
  if count <= 0 then items
  else match items with [] -> [] | _ :: rest -> drop (count - 1) rest

(** Read-only "could these become equal under unification?" test used by nominal
    positions. It never links a metavariable. A [false] answer is a definite hard
    conflict; [true] means either the terms already agree structurally or an unbound
    metavariable still sits in a position that could absorb the difference. *)
let rec may_equal left right =
  let left = normalize left and right = normalize right in
  match (left, right) with
  | Types.TVar _, _ | _, Types.TVar _ -> true
  | Types.TBound left_binder, Types.TBound right_binder ->
      left_binder.binder_id = right_binder.binder_id
  | Types.TSkolem (left_binder, _), Types.TSkolem (right_binder, _) ->
      left_binder.binder_id = right_binder.binder_id
  | Types.TCon left_info, Types.TCon right_info -> left_info.stamp = right_info.stamp
  | Types.TApp (left_head, left_argument), Types.TApp (right_head, right_argument) ->
      may_equal left_head right_head && may_equal left_argument right_argument
  | Types.TArrow (left_domain, left_codomain), Types.TArrow (right_domain, right_codomain)
    ->
      may_equal left_domain right_domain && may_equal left_codomain right_codomain
  | Types.TTuple left_elements, Types.TTuple right_elements ->
      List.length left_elements = List.length right_elements
      && List.for_all2 may_equal left_elements right_elements
  | Types.TRow_empty, Types.TRow_empty -> true
  | Types.TRow_extend _, Types.TRow_extend _
  | Types.TRow_extend _, Types.TRow_empty
  | Types.TRow_empty, Types.TRow_extend _ ->
      let left_fields, left_tail = row_fields left in
      let right_fields, right_tail = row_fields right in
      if
        (not (Types.equal left_tail right_tail))
        && (is_unbound left_tail || is_unbound right_tail)
      then true
      else
        let left_fields = sort_fields left_fields
        and right_fields = sort_fields right_fields in
        List.length left_fields = List.length right_fields
        && List.for_all2
             (fun (left_label, left_field) (right_label, right_field) ->
               Symbol.equal left_label right_label && may_equal left_field right_field
             )
             left_fields right_fields
        && may_equal left_tail right_tail
  | Types.TTraits_empty, Types.TTraits_empty -> true
  | Types.TTraits_extend _, Types.TTraits_extend _
  | Types.TTraits_extend _, Types.TTraits_empty
  | Types.TTraits_empty, Types.TTraits_extend _ ->
      (* Protocol rows are Gaster–Jones set rows: member order is not observable. *)
      let left_members, left_tail = Types.trait_spine left in
      let right_members, right_tail = Types.trait_spine right in
      if
        (not (Types.equal left_tail right_tail))
        && (is_unbound left_tail || is_unbound right_tail)
      then true
      else
        let rec match_members left_members right_members =
          match left_members with
          | [] -> right_members = []
          | left_member :: rest -> (
              let rec select prefix = function
                | [] -> None
                | right_member :: tail ->
                    if may_equal left_member right_member then
                      Some (List.rev_append prefix tail)
                    else select (right_member :: prefix) tail
              in
              match select [] right_members with
              | None -> false
              | Some remaining -> match_members rest remaining
            )
        in
        List.length left_members = List.length right_members
        && match_members left_members right_members
        && may_equal left_tail right_tail
  | Types.TForall _, _ | _, Types.TForall _ | Types.TQual _, _ | _, Types.TQual _ -> false
  | _ -> false

(** Symmetric, transitive closure of the atomic local evidence. This is only a search over
    the (small) assumption list and never links a metavariable. *)
let transitively_related assumptions left right =
  match assumptions with
  | [] -> false
  | assumptions ->
      let seen = ref [] in
      let rec search node =
        if Types.equal node right then true
        else if List.exists (Types.equal node) !seen then false
        else begin
          seen := node :: !seen;
          List.exists
            (fun (assumed_left, assumed_right) ->
              let assumed_left = normalize assumed_left in
              let assumed_right = normalize assumed_right in
              (Types.equal node assumed_left && search assumed_right)
              || (Types.equal node assumed_right && search assumed_left)
            )
            assumptions
        end
      in
      search left

(* ------------------------------------------------------------------ *)
(* Path-local visited pairs                                            *)
(*                                                                     *)
(* A canonical, finite key avoids relying on polymorphic equality (or  *)
(* rendering) of possibly shared/cyclic type graphs.                    *)
(* ------------------------------------------------------------------ *)

type key =
  | Key_var of int
  | Key_bound of int
  | Key_skolem of int
  | Key_con of int
  | Key_app of key * key
  | Key_arrow of key * key
  | Key_tuple of key list
  | Key_forall of int list * key
  | Key_qual of constraint_key list * key
  | Key_row_empty
  | Key_row_extend of int * key * key
  | Key_traits_empty
  | Key_traits_extend of key * key

and constraint_key =
  | Key_pred of key
  | Key_lacks of key * key list
  | Key_cforall of int list * constraint_key list * key
  | Key_row_fields of key * key

let rec key_of t =
  match Types.repr t with
  | Types.TVar variable -> Key_var variable.id
  | Types.TBound binder -> Key_bound binder.binder_id
  | Types.TSkolem (binder, _) -> Key_skolem binder.binder_id
  | Types.TCon info -> Key_con info.stamp
  | Types.TApp (head, argument) -> Key_app (key_of head, key_of argument)
  | Types.TArrow (domain, codomain) -> Key_arrow (key_of domain, key_of codomain)
  | Types.TTuple elements -> Key_tuple (List.map key_of elements)
  | Types.TForall (binders, body) ->
      Key_forall (List.map (fun binder -> binder.Types.binder_id) binders, key_of body)
  | Types.TQual (constraints, body) ->
      Key_qual (List.map key_of_constraint constraints, key_of body)
  | Types.TRow_empty -> Key_row_empty
  | Types.TRow_extend (label, field, rest) ->
      Key_row_extend (Symbol.id label, key_of field, key_of rest)
  | Types.TTraits_empty -> Key_traits_empty
  | Types.TTraits_extend (member, rest) -> Key_traits_extend (key_of member, key_of rest)

and key_of_constraint = function
  | Types.CPred predicate -> Key_pred (key_of predicate)
  | Types.CLacks (row, members) -> Key_lacks (key_of row, List.map key_of members)
  | Types.CForall (binders, premises, head) ->
      Key_cforall
        ( List.map (fun binder -> binder.Types.binder_id) binders,
          List.map key_of_constraint premises,
          key_of head
        )
  | Types.CRowFields (head, row) -> Key_row_fields (key_of head, key_of row)

(** Undirected membership: [Coercible] is symmetric. *)
let visited_pair visited left right =
  List.exists
    (fun (seen_left, seen_right) ->
      (seen_left = left && seen_right = right) || (seen_left = right && seen_right = left)
    )
    visited

(* ------------------------------------------------------------------ *)
(* Roles                                                               *)
(* ------------------------------------------------------------------ *)

(** A constructor may be observed through several [tcon_info] views (definition module
    versus [pub opaque] export). The stricter role of the two same-stamp views wins so
    that the proof can never be more permissive than either view. *)
let role_at info index =
  match List.nth_opt info.Types.roles index with
  | Some Types.Nominal -> Types.Nominal
  | Some Types.Representational -> Types.Representational
  | None -> Types.Nominal

let stricter_role left right =
  match (left, right) with
  | Types.Nominal, _ | _, Types.Nominal -> Types.Nominal
  | Types.Representational, Types.Representational -> Types.Representational

(* ------------------------------------------------------------------ *)
(* Solver                                                              *)
(* ------------------------------------------------------------------ *)

type unfolding = Both | Left | Right

let rec compare ?(unfolding = Both) env visited depth left right =
  let left = normalize left and right = normalize right in
  if has_quantifier left || has_quantifier right then
    refuted "Coercible: quantified types are outside the solver domain"
  else
    let left_kind = Types.kind_of left and right_kind = Types.kind_of right in
    if kind_contains_constraint left_kind || kind_contains_constraint right_kind then
      refuted "Coercible: kinds mentioning Constraint are outside the solver domain"
    else if not (Types.equal_kind left_kind right_kind) then
      refuted "Coercible: kinds differ (%s versus %s)" (Types.show_kind left_kind)
        (Types.show_kind right_kind)
    else if Types.equal left right then Proved
    else if transitively_related env.local_assumptions left right then Proved
    else if depth <= 0 then refuted "Coercible: proof depth exhausted"
    else
      let left_key = key_of left and right_key = key_of right in
      if visited_pair visited left_key right_key then
        refuted "Coercible: revisited type pair in the current proof path"
      else
        let visited = (left_key, right_key) :: visited in
        match local_evidence env visited depth left right with
        | Some Proved -> Proved
        | best_local -> (
            let searched =
              match left_kind with
              | Types.KArrow (argument_kind, _) ->
                  compare_eta env visited (depth - 1) left right argument_kind
              | Types.KRow -> compare_rows env visited (depth - 1) left right
              | Types.KTraits -> compare_traits env visited (depth - 1) left right
              | Types.KType | Types.KConstraint | Types.KUser _ ->
                  compare_base unfolding env visited depth left right
            in
            match best_local with Some local -> better local searched | None -> searched
          )

(** Single-step local evidence: rewrite through one assumption on either side. The outer
    [compare] already handled the symmetric/transitive closure of the whole pair;
    higher-kinded congruence below uses the transitive closure of prefix applications. *)
and local_evidence env visited depth left right =
  let step = depth - 1 in
  let best = ref None in
  let finished = ref false in
  let note result =
    if not !finished then
      begin match result with
      | Proved ->
          best := Some Proved;
          finished := true
      | other -> (
          match !best with
          | None -> best := Some other
          | Some current -> best := Some (better current other)
        )
      end
  in
  List.iter
    (fun (assumed_left, assumed_right) ->
      if not !finished then begin
        let assumed_left = normalize assumed_left in
        let assumed_right = normalize assumed_right in
        if Types.equal left assumed_left then
          note (compare env visited step assumed_right right);
        if (not !finished) && Types.equal left assumed_right then
          note (compare env visited step assumed_left right);
        if (not !finished) && Types.equal right assumed_left then
          note (compare env visited step left assumed_right);
        if (not !finished) && Types.equal right assumed_right then
          note (compare env visited step left assumed_left)
      end
    )
    env.local_assumptions;
  if (not !finished) && env.local_assumptions <> [] then begin
    (* Higher-kinded congruence: equal argument suffixes transfer evidence between
       prefix applications. Prefixes are related transitively, so [f ~ g] and [g ~ h]
       discharge [f x ~ h x] too. *)
    let left_head, left_arguments = spine [] left in
    let right_head, right_arguments = spine [] right in
    let left_count = List.length left_arguments in
    let right_count = List.length right_arguments in
    let rec check_prefix left_prefix_count =
      if (not !finished) && left_prefix_count <= left_count then begin
        let remaining = left_count - left_prefix_count in
        let right_prefix_count = right_count - remaining in
        if 0 <= right_prefix_count && right_prefix_count <= right_count then begin
          let left_prefix =
            Types.application left_head (take left_prefix_count left_arguments)
          in
          let right_prefix =
            Types.application right_head (take right_prefix_count right_arguments)
          in
          let left_suffix = drop left_prefix_count left_arguments in
          let right_suffix = drop right_prefix_count right_arguments in
          if
            List.length left_suffix = List.length right_suffix
            && List.for_all2 Types.equal left_suffix right_suffix
            && transitively_related env.local_assumptions left_prefix right_prefix
          then note Proved
        end;
        check_prefix (left_prefix_count + 1)
      end
    in
    check_prefix 0
  end;
  !best

(** Finite eta expansion for higher-kinded types. Both sides receive the same fresh rigid
    constant, so this is exactly the eta law for type constructors. *)
and compare_eta env visited depth left right argument_kind =
  let binder = Types.fresh_binder ~name:"coercible" argument_kind in
  let constant = Types.TSkolem (binder, 0) in
  compare env visited depth (Types.TApp (left, constant)) (Types.TApp (right, constant))

(** Row equivalence: identical normalized label sequence (including duplicate
    multiplicities and their physical shadowing order), identical tail, and coercible
    fields at corresponding slots. *)
and compare_rows env visited depth left right =
  let left_fields, left_tail = row_fields left in
  let right_fields, right_tail = row_fields right in
  let tails_equal = Types.equal left_tail right_tail in
  if (not tails_equal) && (is_unbound left_tail || is_unbound right_tail) then Blocked
  else
    let left_fields = sort_fields left_fields in
    let right_fields = sort_fields right_fields in
    if
      List.length left_fields <> List.length right_fields
      || not
           (List.for_all2
              (fun (left_label, _) (right_label, _) -> Symbol.equal left_label right_label)
              left_fields right_fields
           )
    then refuted "Coercible: row label sequences differ"
    else if not tails_equal then refuted "Coercible: row tails differ"
    else
      conjunction_lazy
        (List.map2
           (fun (_, left_field) (_, right_field) () ->
             compare env visited depth left_field right_field
           )
           left_fields right_fields
        )

(** Protocol rows are Gaster–Jones set rows over closed ground contracts. Member order is
    not observable, duplicates are rejected before a row ever reaches the solver, and a
    protocol element has no [newtype] representation to unfold. The relation therefore
    requires the same member multiset and the same tail; a flexible tail leaves the goal
    blocked for a later instantiation. *)
and compare_traits _env _visited _depth left right =
  let left_members, left_tail = Types.trait_spine left in
  let right_members, right_tail = Types.trait_spine right in
  let tails_equal = Types.equal left_tail right_tail in
  if (not tails_equal) && (is_unbound left_tail || is_unbound right_tail) then Blocked
  else if not tails_equal then refuted "Coercible: protocol row tails differ"
  else if List.length left_members <> List.length right_members then
    refuted "Coercible: protocol row member sets differ"
  else
    let rec match_members left_members right_members =
      match left_members with
      | [] -> right_members = []
      | left_member :: rest -> (
          let rec select prefix = function
            | [] -> None
            | right_member :: tail ->
                if Types.equal left_member right_member then
                  Some (List.rev_append prefix tail)
                else select (right_member :: prefix) tail
          in
          match select [] right_members with
          | None -> false
          | Some remaining -> match_members rest remaining
        )
    in
    if match_members left_members right_members then Proved
    else refuted "Coercible: protocol row member sets differ"

(** Direct unfolding on opposite sides commutes. Try the pair with both unfolded once,
    then the single-side paths with the opposite unfold disabled. Structural and local
    evidence steps start a new comparison, where both directions are available again. *)
and compare_base unfolding env visited depth left right =
  let step = depth - 1 in
  match decompose env visited step left right with
  | Some Proved -> Proved
  | structural -> (
      let left_expansion = if unfolding = Right then None else newtype_rhs env left in
      let right_expansion = if unfolding = Left then None else newtype_rhs env right in
      let candidate =
        match (left_expansion, right_expansion) with
        | Some left_expanded, Some right_expanded ->
            try_alternatives structural
              [
                (fun () ->
                  if step <= 0 then refuted "Coercible: proof depth exhausted"
                  else compare env visited (step - 1) left_expanded right_expanded
                );
                (fun () -> compare ~unfolding:Left env visited step left_expanded right);
                (fun () -> compare ~unfolding:Right env visited step left right_expanded);
              ]
        | Some left_expanded, None ->
            try_alternatives structural
              [ (fun () -> compare ~unfolding env visited step left_expanded right) ]
        | None, Some right_expanded ->
            try_alternatives structural
              [ (fun () -> compare ~unfolding env visited step left right_expanded) ]
        | None, None -> structural
      in
      let flexible () =
        may_equal left right || has_unbound_head left || has_unbound_head right
      in
      match candidate with
      | Some (Refuted _ as result) -> if flexible () then Blocked else result
      | Some result -> result
      | None ->
          if flexible () then Blocked
          else
            refuted "Coercible: no representational equivalence between %s and %s"
              (Types.show left) (Types.show right)
    )

(** Structural decomposition under the roles of the shared nominal head. Subgoals are
    evaluated lazily: a refuted slot settles the decomposition. *)
and decompose env visited depth left right =
  match (left, right) with
  | Types.TArrow (left_domain, left_codomain), Types.TArrow (right_domain, right_codomain)
    ->
      Some
        (conjunction_lazy
           [
             (fun () -> compare env visited depth left_domain right_domain);
             (fun () -> compare env visited depth left_codomain right_codomain);
           ]
        )
  | Types.TTuple left_elements, Types.TTuple right_elements ->
      if List.length left_elements <> List.length right_elements then
        Some (refuted "Coercible: tuple arity mismatch")
      else
        Some
          (conjunction_lazy
             (List.map2
                (fun left_element right_element () ->
                  compare env visited depth left_element right_element
                )
                left_elements right_elements
             )
          )
  | _ -> (
      let left_head, left_arguments = spine [] left in
      let right_head, right_arguments = spine [] right in
      match (left_head, right_head) with
      | Types.TCon left_info, Types.TCon right_info
        when left_info.stamp = right_info.stamp ->
          if List.length left_arguments <> List.length right_arguments then
            Some (refuted "Coercible: argument count mismatch")
          else
            Some
              (decompose_arguments env visited depth left_info right_info left_arguments
                 right_arguments
              )
      | Types.TCon left_info, Types.TCon right_info ->
          Some
            (refuted "Coercible: distinct type constructors %s and %s" left_info.name
               right_info.name
            )
      | _ ->
          Some
            (refuted "Coercible: incompatible type shapes %s and %s" (Types.show left)
               (Types.show right)
            )
    )

and decompose_arguments env visited depth left_info right_info left_arguments
    right_arguments =
  let rec thunks index left_arguments right_arguments =
    match (left_arguments, right_arguments) with
    | [], [] -> []
    | left_argument :: left_rest, right_argument :: right_rest ->
        let role = stricter_role (role_at left_info index) (role_at right_info index) in
        let thunk () =
          match role with
          | Types.Nominal -> compare_nominal left_argument right_argument
          | Types.Representational ->
              compare env visited depth left_argument right_argument
        in
        thunk :: thunks (index + 1) left_rest right_rest
    | _ -> [ (fun () -> refuted "Coercible: argument count mismatch") ]
  in
  conjunction_lazy (thunks 0 left_arguments right_arguments)

and compare_nominal left right =
  let left = normalize left and right = normalize right in
  if Types.equal left right then Proved
  else if may_equal left right then Blocked
  else
    refuted "Coercible: nominal type parameter mismatch between %s and %s"
      (Types.show left) (Types.show right)

(** One-step unfolding of a fully saturated visible [newtype]. The result is [None] for
    hidden constructors, partial applications and non-[newtype] heads. *)
and newtype_rhs env t =
  let head, arguments = spine [] t in
  match head with
  | Types.TCon info -> (
      match env.lookup_newtype info.stamp with
      | Some (parameters, rhs) when List.length parameters = List.length arguments ->
          let substitution =
            List.map2
              (fun binder argument -> (binder.Types.binder_id, argument))
              parameters arguments
          in
          Some (Types.subst substitution rhs)
      | Some _ | None -> None
    )
  | _ -> None

let solve env left right = compare env [] (max 0 env.max_depth) left right
