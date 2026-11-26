(** Global, confluent, four-phase constraint solver.

    The solver implements LANGUAGE_DESIGN §4.3.2–§4.3.3:

    - phase 1 drains unification work and applies the symmetric built-in
      [RowFields]/[Satisfies]/[TypeRep]/lacks decompositions to both the local given set
      and the pending goals;
    - phase 2 performs level-1 functional-dependency improvement for every pending goal
      and then exact level-1 resolution;
    - phase 3 runs the isolated-snapshot premise trials and emits same-level α-equivalent
      FD improvements guarded by the complete symmetric wait predicates and CHR history;
    - phase 4 reduces level 2a → 2b → 3, closes built-in predicates, discharges quantified
      goals under an incremented [gadt_level], and advances branch equalities deferred by
      outer untouchables.

    Every speculative premise check happens under {!Types.Trail} and is rolled back
    completely. The only persistent effects of a successful reduction are ordinary type
    links, fresh metavariables, evidence slots and CHR history. *)

open Types

exception Error of Diagnostic.t

(* Raised for deterministic quota exhaustion; converted to {!Error} at the
   public boundary.  Kept distinct so a premise trial cannot mistake the
   declaration-wide budget for a refuted rule. *)
exception Quota of Diagnostic.t

let error span fmt =
  Printf.ksprintf
    (fun message -> raise (Error (Diagnostic.make Diagnostic.Type span message)))
    fmt

let quota_error span fmt =
  Printf.ksprintf
    (fun message -> raise (Quota (Diagnostic.make Diagnostic.Type span message)))
    fmt

(* ------------------------------------------------------------------ *)
(* Public configuration                                                *)
(* ------------------------------------------------------------------ *)

type env = {
  traits : Trait_check.trait_info list;
  instances : Trait_check.instance_info list;
  lookup_newtype : int -> (Types.binder list * Types.t) option;
}

type given = Types.constraint_ * Evidence.t
type level = L1 | L2a | L2b | L3

let level_rank = function L1 -> 1 | L2a -> 2 | L2b -> 3 | L3 -> 4

let level_name = function
  | L1 -> "level 1 local atomic evidence"
  | L2a -> "level 2a quantified local evidence"
  | L2b -> "level 2b projected quantified evidence"
  | L3 -> "level 3 global instance"

(* ------------------------------------------------------------------ *)
(* Wanted goals                                                        *)
(* ------------------------------------------------------------------ *)

type wanted = {
  wanted_id : int;
  constraint_ : Types.constraint_;
  span : Span.t;
  ancestor_depth : int;
  gadt_level : int;
  equations : (int * Types.t) list ref;
  givens : given list;
  ev_slot : Evidence.slot;
  mutable reduction_started : bool;
}

let next_wanted_id = Atomic.make 0
let fresh_wanted_id () = Atomic.fetch_and_add next_wanted_id 1

let make_wanted ~span ~gadt_level ~equations ~givens constraint_ =
  {
    wanted_id = fresh_wanted_id ();
    constraint_;
    span;
    gadt_level;
    ancestor_depth = 0;
    equations;
    givens;
    ev_slot = ref None;
    reduction_started = false;
  }

let slot (w : wanted) = w.ev_slot
let wanted_constraint (w : wanted) = w.constraint_
let wanted_givens (w : wanted) = w.givens
let wanted_span (w : wanted) = w.span
let wanted_id (w : wanted) = w.wanted_id

let rec constraint_free_vars acc = function
  | CPred predicate -> Types.free_vars predicate @ acc
  | CRowFields (predicate, row) -> Types.free_vars predicate @ Types.free_vars row @ acc
  | CLacks (row, members) ->
      List.fold_left
        (fun acc t -> Types.free_vars t @ acc)
        (Types.free_vars row @ acc)
        members
  | CForall (_, premises, head) ->
      List.fold_left
        (fun acc c -> constraint_free_vars acc c)
        (Types.free_vars head @ acc)
        premises

let wanted_metas (w : wanted) =
  let all = constraint_free_vars [] w.constraint_ in
  let seen = Hashtbl.create 16 in
  List.filter
    (fun (tv : Types.tvar) ->
      if Hashtbl.mem seen tv.id then false
      else begin
        Hashtbl.add seen tv.id ();
        true
      end
    )
    all

(** Branch-local GADT refinements recorded as [skolem binder id -> type]. The solver reads
    goals and atoms through this view without ever mutating the source metavariables; it
    is the same mapping {!Unify.unify} consumes as [~equations]. *)
let rec refine_type equations t =
  match Types.repr t with
  | TSkolem (binder, _) as skolem -> (
      match List.assoc_opt binder.binder_id equations with
      | Some refined -> refine_type equations refined
      | None -> skolem
    )
  | TVar _ | TBound _ | TCon _ | TRow_empty -> t
  | TApp (head, argument) ->
      TApp (refine_type equations head, refine_type equations argument)
  | TArrow (left, right) ->
      TArrow (refine_type equations left, refine_type equations right)
  | TTuple elements -> TTuple (List.map (refine_type equations) elements)
  | TForall (binders, body) -> TForall (binders, refine_type equations body)
  | TQual (constraints, body) ->
      TQual
        (List.map (refine_constraint equations) constraints, refine_type equations body)
  | TRow_extend (label, field, rest) ->
      TRow_extend (label, refine_type equations field, refine_type equations rest)

and refine_constraint equations constraint_ =
  match constraint_ with
  | CPred predicate -> CPred (refine_type equations predicate)
  | CRowFields (predicate, row) ->
      CRowFields (refine_type equations predicate, refine_type equations row)
  | CLacks (row, members) ->
      CLacks (refine_type equations row, List.map (refine_type equations) members)
  | CForall (binders, premises, head) ->
      CForall
        ( binders,
          List.map (refine_constraint equations) premises,
          refine_type equations head
        )

let refined_goal (w : wanted) = refine_constraint !(w.equations) w.constraint_

(* ------------------------------------------------------------------ *)
(* Rules and atoms                                                     *)
(* ------------------------------------------------------------------ *)

type rule = {
  rule_id : int;
  rule_level : level;
  rule_binders : Types.binder list;
  rule_premises : Types.constraint_ list;
  rule_head : Types.t;
  rule_evidence : Evidence.t;
  rule_key : (string * string) option;
  rule_path : int list;
}

type atom = { atom_constraint : Types.constraint_; atom_evidence : Evidence.t }
type mode = Head | Fd of int list * int list

let mode_key = function
  | Head -> "h"
  | Fd (determinants, determined) ->
      "f:"
      ^ String.concat "," (List.map string_of_int determinants)
      ^ ">"
      ^ String.concat "," (List.map string_of_int determined)

type attempt =
  | Attempt_no
  | Attempt_unifiable
  | Attempt_blocked
  | Attempt_refuted
  | Attempt_solved of Types.t list * int

type composite = {
  parent : wanted;
  children : wanted list;
  combine : Evidence.t list -> Evidence.t;
  mutable closed : bool;
}

type state = {
  env : env;
  max_ancestor_depth : int;
  max_solver_depth : int;
  mutable steps : int;
  mutable next_rule_id : int;
  fd_history : (int * int * int, unit) Hashtbl.t;
  rule_cache : (int, rule list) Hashtbl.t;
  mutable composites : composite list;
  mutable branches : (wanted * Types.t list * Types.t list) list;
  mutable trial_depth : int;
  mutable trial_cache : (int * int * string, attempt) Hashtbl.t;
}

let create ?(max_ancestor_depth = 64) ?(max_solver_depth = 512) env =
  {
    env;
    max_ancestor_depth;
    max_solver_depth;
    steps = 0;
    next_rule_id = 100_000;
    fd_history = Hashtbl.create 32;
    rule_cache = Hashtbl.create 16;
    composites = [];
    branches = [];
    trial_depth = 0;
    trial_cache = Hashtbl.create 16;
  }

let dummy_span =
  Span.make ~file:"<solver>" ~start_line:1 ~start_column:1 ~start_offset:0 ~end_line:1
    ~end_column:1 ~end_offset:0

let bump state span =
  state.steps <- state.steps + 1;
  if state.steps > state.max_solver_depth then
    quota_error span
      "constraint solving exceeded max_solver_depth (%d) in this declaration; the \
       constraint set does not terminate under Liberal Coverage"
      state.max_solver_depth

(* ------------------------------------------------------------------ *)
(* Small helpers                                                       *)
(* ------------------------------------------------------------------ *)

module IntSet = Set.Make (Int)

let pred_parts t =
  match Types.spine t with TCon info, arguments -> Some (info, arguments) | _ -> None

let trait_by_stamp state stamp = Trait_check.find_trait_by_stamp state.env.traits stamp
let is_core_name name info = Types.is_core name info

let target_predicate (w : wanted) =
  match w.constraint_ with
  | CPred predicate -> Some (refine_type !(w.equations) predicate)
  | _ -> None

let select_nth indices items =
  let rec go acc = function
    | [] -> Some (List.rev acc)
    | index :: rest -> (
        match List.nth_opt items index with
        | Some value -> go (value :: acc) rest
        | None -> None
      )
  in
  go [] indices

let types_equal_list left right =
  List.length left = List.length right && List.for_all2 Types.equal left right

let list_subset ~equal left right =
  List.for_all (fun item -> List.exists (equal item) right) left

let lacks_symbols members =
  List.filter_map
    (fun member_ ->
      match Types.spine member_ with
      | TCon info, _ -> Some (Symbol.of_string info.name)
      | _ -> None
    )
    members

let lacks_member label members =
  List.exists (fun symbol -> Symbol.equal symbol label) (lacks_symbols members)

let filter_map2 f left right =
  let rec go acc left right =
    match (left, right) with
    | [], [] -> List.rev acc
    | x :: xs, y :: ys ->
        go (match f x y with Some value -> value :: acc | None -> acc) xs ys
    | _ -> List.rev acc
  in
  go [] left right

let has_unbound t = Types.free_vars t <> []

let rec bound_ids_of_type acc t =
  match Types.repr t with
  | TBound binder -> IntSet.add binder.binder_id acc
  | TVar _ | TSkolem _ | TCon _ | TRow_empty -> acc
  | TApp (head, argument) -> bound_ids_of_type (bound_ids_of_type acc head) argument
  | TArrow (left, right) -> bound_ids_of_type (bound_ids_of_type acc left) right
  | TTuple elements -> List.fold_left bound_ids_of_type acc elements
  | TForall (_, body) -> bound_ids_of_type acc body
  | TQual (constraints, body) ->
      let acc =
        List.fold_left
          (fun acc constraint_ ->
            match constraint_ with
            | CPred predicate -> bound_ids_of_type acc predicate
            | CRowFields (predicate, row) ->
                bound_ids_of_type (bound_ids_of_type acc predicate) row
            | CLacks (row, members) ->
                List.fold_left bound_ids_of_type (bound_ids_of_type acc row) members
            | CForall (_, premises, head) ->
                List.fold_left
                  (fun acc premise ->
                    match premise with
                    | CPred predicate -> bound_ids_of_type acc predicate
                    | CRowFields (predicate, row) ->
                        bound_ids_of_type (bound_ids_of_type acc predicate) row
                    | CLacks (row, members) ->
                        List.fold_left bound_ids_of_type (bound_ids_of_type acc row)
                          members
                    | CForall _ -> acc
                  )
                  (bound_ids_of_type acc head) premises
          )
          acc constraints
      in
      bound_ids_of_type acc body
  | TRow_extend (_, field, rest) -> bound_ids_of_type (bound_ids_of_type acc field) rest

let bound_ids t = bound_ids_of_type IntSet.empty t

(* ------------------------------------------------------------------ *)
(* One-way matching                                                    *)
(* ------------------------------------------------------------------ *)

let match_types_general ~binder_ids ~meta_ids ~pattern ~target =
  let binder_bindings = Hashtbl.create 8 in
  let meta_bindings = Hashtbl.create 8 in
  let rec take_field label row =
    match Types.repr row with
    | TRow_extend (current, field, rest) -> (
        if Symbol.equal label current then Some (field, rest)
        else
          match take_field label rest with
          | Some (nested_field, nested_rest) ->
              Some (nested_field, TRow_extend (current, field, nested_rest))
          | None -> None
      )
    | _ -> None
  in
  let rec type_ scope pattern target =
    let pattern = Types.repr pattern and target = Types.repr target in
    match pattern with
    | TVar variable when IntSet.mem variable.id meta_ids -> (
        match Hashtbl.find_opt meta_bindings variable.id with
        | Some bound -> Types.equal bound target
        | None ->
            Hashtbl.add meta_bindings variable.id target;
            true
      )
    | TVar variable -> (
        match target with TVar other -> variable.id = other.id | _ -> false
      )
    | TBound binder when IntSet.mem binder.binder_id binder_ids -> (
        match Hashtbl.find_opt binder_bindings binder.binder_id with
        | Some bound -> Types.equal bound target
        | None ->
            Hashtbl.add binder_bindings binder.binder_id target;
            true
      )
    | TBound binder -> (
        match target with
        | TBound other -> (
            match List.assoc_opt binder.binder_id scope with
            | Some mapped -> other.binder_id = mapped
            | None -> other.binder_id = binder.binder_id
          )
        | _ -> false
      )
    | TSkolem (binder, _) -> (
        match target with
        | TSkolem (other, _) -> other.binder_id = binder.binder_id
        | _ -> false
      )
    | TCon info -> (
        match target with TCon other -> other.stamp = info.stamp | _ -> false
      )
    | TApp (head, argument) -> (
        match target with
        | TApp (other_head, other_argument) ->
            type_ scope head other_head && type_ scope argument other_argument
        | _ -> false
      )
    | TArrow (left, right) -> (
        match target with
        | TArrow (other_left, other_right) ->
            type_ scope left other_left && type_ scope right other_right
        | _ -> false
      )
    | TTuple elements -> (
        match target with
        | TTuple others ->
            List.length elements = List.length others
            && List.for_all2 (type_ scope) elements others
        | _ -> false
      )
    | TForall (binders, body) -> (
        match target with
        | TForall (other_binders, other_body)
          when List.length binders = List.length other_binders
               && List.for_all2
                    (fun left right -> Types.equal_kind left.binder_kind right.binder_kind)
                    binders other_binders ->
            let scope =
              List.map2
                (fun left right -> (left.binder_id, right.binder_id))
                binders other_binders
              @ scope
            in
            type_ scope body other_body
        | _ -> false
      )
    | TQual (constraints, body) -> (
        match target with
        | TQual (other_constraints, other_body) ->
            List.length constraints = List.length other_constraints
            && List.for_all2 (constraint_ scope) constraints other_constraints
            && type_ scope body other_body
        | _ -> false
      )
    | TRow_empty -> (
        match target with TRow_empty -> true | _ -> false
      )
    | TRow_extend (label, field, rest) -> (
        match take_field label target with
        | Some (target_field, target_rest) ->
            type_ scope field target_field && row scope rest target_rest
        | None -> false
      )
  and row scope pattern target =
    match Types.repr pattern with
    | TRow_extend _ -> type_ scope pattern target
    | _ -> type_ scope pattern target
  and constraint_ scope pattern target =
    match (pattern, target) with
    | CPred left, CPred right -> type_ scope left right
    | CRowFields (left_predicate, left_row), CRowFields (right_predicate, right_row) ->
        type_ scope left_predicate right_predicate && type_ scope left_row right_row
    | CLacks (left_row, left_members), CLacks (right_row, right_members) ->
        type_ scope left_row right_row
        && list_subset ~equal:Types.equal left_members right_members
    | ( CForall (left_binders, left_premises, left_head),
        CForall (right_binders, right_premises, right_head) )
      when List.length left_binders = List.length right_binders
           && List.for_all2
                (fun left right -> Types.equal_kind left.binder_kind right.binder_kind)
                left_binders right_binders ->
        let scope =
          List.map2
            (fun left right -> (left.binder_id, right.binder_id))
            left_binders right_binders
          @ scope
        in
        List.length left_premises = List.length right_premises
        && List.for_all2 (constraint_ scope) left_premises right_premises
        && type_ scope left_head right_head
    | _ -> false
  in
  if type_ [] pattern target then
    let bindings =
      Hashtbl.fold (fun id value acc -> (id, value) :: acc) binder_bindings []
    in
    Some (List.sort (fun (left, _) (right, _) -> Int.compare left right) bindings)
  else None

let match_types binders ~pattern ~target =
  let binder_ids =
    List.fold_left
      (fun set (binder : Types.binder) -> IntSet.add binder.binder_id set)
      IntSet.empty binders
  in
  match_types_general ~binder_ids ~meta_ids:IntSet.empty ~pattern ~target

(** Replace only the snapshot-local unbound metavariables of a trial's frozen outputs by
    fresh persistent metavariables at the current [gadt_level]. Repeated identifiers map
    to the same fresh cell; outer metas and rigid variables are preserved verbatim. *)
let refresh_internal_metas ~level ~internal_from types =
  let replacements = Hashtbl.create 8 in
  let rec go t =
    match Types.repr t with
    | TVar variable when variable.id > internal_from -> (
        match Hashtbl.find_opt replacements variable.id with
        | Some replacement -> replacement
        | None ->
            let replacement = Types.fresh ~level variable.kind in
            Hashtbl.add replacements variable.id replacement;
            replacement
      )
    | TVar _ | TBound _ | TSkolem _ | TCon _ | TRow_empty -> t
    | TApp (head, argument) -> TApp (go head, go argument)
    | TArrow (left, right) -> TArrow (go left, go right)
    | TTuple elements -> TTuple (List.map go elements)
    | TForall (binders, body) -> TForall (binders, go body)
    | TQual (constraints, body) ->
        TQual (List.map (Types.map_constraint_types go) constraints, go body)
    | TRow_extend (label, field, rest) -> TRow_extend (label, go field, go rest)
  in
  List.map go types

let internal_meta_ids ~internal_from types =
  let seen = Hashtbl.create 8 in
  let rec go t =
    match Types.repr t with
    | TVar variable ->
        if variable.id > internal_from then Hashtbl.replace seen variable.id ()
    | TSkolem _ | TCon _ | TRow_empty | TBound _ -> ()
    | TApp (head, argument) ->
        go head;
        go argument
    | TArrow (left, right) ->
        go left;
        go right
    | TTuple elements -> List.iter go elements
    | TForall (_, body) -> go body
    | TQual (_, body) -> go body
    | TRow_extend (_, field, rest) ->
        go field;
        go rest
  in
  List.iter go types;
  Hashtbl.fold (fun id () acc -> IntSet.add id acc) seen IntSet.empty

(* ------------------------------------------------------------------ *)
(* Canonical α-keys                                                    *)
(* ------------------------------------------------------------------ *)

let canonical_types ~internal_from types =
  let names = Hashtbl.create 8 in
  let counter = ref 0 in
  let name_of id =
    match Hashtbl.find_opt names id with
    | Some name -> name
    | None ->
        let name = !counter in
        incr counter;
        Hashtbl.add names id name;
        name
  in
  let buffer = Buffer.create 64 in
  let row_fields row =
    let rec collect acc row =
      match Types.repr row with
      | TRow_extend (label, field, rest) -> collect ((label, field) :: acc) rest
      | rest ->
          ( List.stable_sort
              (fun (left, _) (right, _) -> Symbol.compare left right)
              (List.rev acc),
            rest
          )
    in
    collect [] row
  in
  let rec ty t =
    match Types.repr t with
    | TVar variable ->
        if variable.id > internal_from then
          Buffer.add_string buffer ("@" ^ string_of_int (name_of variable.id))
        else Buffer.add_string buffer ("?" ^ string_of_int variable.id)
    | TBound binder -> Buffer.add_string buffer ("$" ^ string_of_int binder.binder_id)
    | TSkolem (binder, _) ->
        Buffer.add_string buffer ("!" ^ string_of_int binder.binder_id)
    | TCon info -> Buffer.add_string buffer ("#" ^ string_of_int info.stamp)
    | TApp (head, argument) ->
        Buffer.add_char buffer '(';
        ty head;
        Buffer.add_char buffer ' ';
        ty argument;
        Buffer.add_char buffer ')'
    | TArrow (left, right) ->
        Buffer.add_char buffer '(';
        ty left;
        Buffer.add_string buffer "->";
        ty right;
        Buffer.add_char buffer ')'
    | TTuple elements ->
        Buffer.add_char buffer '[';
        List.iter
          (fun element ->
            ty element;
            Buffer.add_char buffer ';'
          )
          elements;
        Buffer.add_char buffer ']'
    | TForall (binders, body) ->
        Buffer.add_string buffer "forall(";
        List.iter
          (fun (binder : Types.binder) ->
            Buffer.add_string buffer (string_of_int binder.binder_id);
            Buffer.add_char buffer ','
          )
          binders;
        Buffer.add_string buffer ").";
        ty body
    | TQual (constraints, body) ->
        Buffer.add_string buffer "qual(";
        List.iter
          (fun constraint_ ->
            Buffer.add_string buffer (Trait_check.show_constraint constraint_);
            Buffer.add_char buffer ';'
          )
          constraints;
        Buffer.add_string buffer ").";
        ty body
    | TRow_empty -> Buffer.add_string buffer "{}"
    | TRow_extend _ ->
        let fields, rest = row_fields t in
        Buffer.add_char buffer '{';
        List.iter
          (fun (label, field) ->
            Buffer.add_string buffer (Symbol.text label);
            Buffer.add_char buffer ':';
            ty field;
            Buffer.add_char buffer ','
          )
          fields;
        Buffer.add_string buffer "|";
        ty rest;
        Buffer.add_char buffer '}'
  in
  List.iter
    (fun element ->
      ty element;
      Buffer.add_char buffer '|'
    )
    types;
  Buffer.contents buffer

(* ------------------------------------------------------------------ *)
(* Trait helpers                                                       *)
(* ------------------------------------------------------------------ *)

let instantiate_super (trait : Trait_check.trait_info) arguments constraint_ =
  if List.length trait.params <> List.length arguments then None
  else
    let mapping =
      List.map2
        (fun (binder : Types.binder) argument -> (binder.binder_id, argument))
        trait.params arguments
    in
    Some (Types.subst_constraint mapping constraint_)

(** [RowFields C τ1..τ_{n-1} r] propagates to [RowFields S σ1..σ_{m-1} r] when the
    superclass [S σ1..σm] of [C] does not mention C's last parameter anywhere but its own
    final argument. *)
let row_super_predicate (trait : Trait_check.trait_info) predicate
    (super : Types.constraint_) =
  let predicate_arguments =
    match pred_parts predicate with Some (_, args) -> args | None -> []
  in
  let arity = List.length trait.params in
  if arity = 0 || List.length predicate_arguments <> arity - 1 then None
  else
    let prefix_parameters =
      List.filteri (fun index _ -> index < arity - 1) trait.params
    in
    let mapping =
      List.map2
        (fun (binder : Types.binder) argument -> (binder.binder_id, argument))
        prefix_parameters predicate_arguments
    in
    match super with
    | CPred super_predicate -> (
        match pred_parts super_predicate with
        | Some (info, super_arguments) -> (
            match List.rev super_arguments with
            | TBound last :: reversed
              when last.binder_id = (List.nth trait.params (arity - 1)).binder_id
                   && not
                        (List.exists
                           (fun argument -> IntSet.mem last.binder_id (bound_ids argument))
                           reversed
                        ) ->
                let arguments = List.rev_map (Types.subst mapping) reversed in
                Some (Types.application (TCon info) arguments)
            | _ -> None
          )
        | None -> None
      )
    | _ -> None

let iter_super_slots f supers =
  let rec loop index = function
    | [] -> ()
    | super :: rest ->
        if Evidence.is_zero_slot_constraint super then begin
          f super None;
          loop index rest
        end
        else begin
          f super (Some index);
          loop (index + 1) rest
        end
  in
  loop 0 supers

let same_atom left right =
  match (left, right) with
  | CPred left, CPred right -> Types.equal left right
  | CRowFields (left_predicate, left_row), CRowFields (right_predicate, right_row) ->
      Types.equal left_predicate right_predicate && Types.equal left_row right_row
  | CLacks (left_row, left_members), CLacks (right_row, right_members) ->
      Types.equal left_row right_row && types_equal_list left_members right_members
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Given normalisation                                                 *)
(* ------------------------------------------------------------------ *)

let rec add_given_atoms atoms constraint_ evidence =
  match constraint_ with
  | CPred predicate -> (
      match Types.spine predicate with
      | TCon info, [ head; row ] when is_core_name "RowFields" info ->
          add_row_atoms atoms (CRowFields (head, row)) evidence
      | _ ->
          atoms :=
            { atom_constraint = CPred predicate; atom_evidence = evidence } :: !atoms
    )
  | CRowFields (predicate, row) ->
      add_row_atoms atoms (CRowFields (predicate, row)) evidence
  | CLacks _ ->
      atoms := { atom_constraint = constraint_; atom_evidence = evidence } :: !atoms
  | CForall _ -> ()

and add_row_atoms atoms constraint_ evidence =
  match constraint_ with
  | CRowFields (predicate, row) -> (
      match Types.repr row with
      | TRow_extend (label, field, rest) ->
          atoms :=
            {
              atom_constraint = CPred (Types.application predicate [ field ]);
              atom_evidence = Evidence.Ev_row_field (evidence, label);
            }
            :: !atoms;
          add_row_atoms atoms
            (CRowFields (predicate, rest))
            (Evidence.Ev_row_rest (evidence, label))
      | TRow_empty -> ()
      | _ ->
          atoms := { atom_constraint = constraint_; atom_evidence = evidence } :: !atoms
    )
  | _ -> atoms := { atom_constraint = constraint_; atom_evidence = evidence } :: !atoms

let super_close state atoms =
  let order = ref [] in
  let rec visit atom =
    if
      not
        (List.exists
           (fun known -> same_atom atom.atom_constraint known.atom_constraint)
           !order
        )
    then begin
      order := atom :: !order;
      match atom.atom_constraint with
      | CPred predicate -> (
          match pred_parts predicate with
          | Some (info, arguments) ->
              Option.iter
                (fun (trait : Trait_check.trait_info) ->
                  iter_super_slots
                    (fun super index ->
                      match instantiate_super trait arguments super with
                      | Some instantiated ->
                          let proof =
                            match index with
                            | None -> Evidence.Ev_zero
                            | Some index -> Evidence.Ev_super (atom.atom_evidence, index)
                          in
                          let expanded = ref [] in
                          add_given_atoms expanded instantiated proof;
                          List.iter visit (List.rev !expanded)
                      | None -> ()
                    )
                    trait.supers
                )
                (trait_by_stamp state info.stamp)
          | None -> ()
        )
      | CRowFields (predicate, row) -> (
          match pred_parts predicate with
          | Some (info, _) ->
              Option.iter
                (fun (trait : Trait_check.trait_info) ->
                  iter_super_slots
                    (fun super index ->
                      match row_super_predicate trait predicate super with
                      | Some projected ->
                          let proof =
                            match index with
                            | None -> Evidence.Ev_zero
                            | Some index ->
                                Evidence.Ev_row_super (atom.atom_evidence, index)
                          in
                          visit
                            {
                              atom_constraint = CRowFields (projected, row);
                              atom_evidence = proof;
                            }
                      | None -> ()
                    )
                    trait.supers
                )
                (trait_by_stamp state info.stamp)
          | None -> ()
        )
      | CLacks _ | CForall _ -> ()
    end
  in
  List.iter visit atoms;
  List.rev !order

let l1_atoms state (w : wanted) =
  let atoms = ref [] in
  let equations = !(w.equations) in
  List.iter
    (fun (constraint_, evidence) ->
      add_given_atoms atoms (refine_constraint equations constraint_) evidence
    )
    w.givens;
  super_close state (List.rev !atoms)

(* ------------------------------------------------------------------ *)
(* Rule construction                                                   *)
(* ------------------------------------------------------------------ *)

let build_rules state (w : wanted) =
  match Hashtbl.find_opt state.rule_cache w.wanted_id with
  | Some rules -> rules
  | None ->
      let sources = ref [] in
      List.iteri
        (fun index (constraint_, evidence) ->
          match constraint_ with
          | CForall (binders, premises, head) ->
              sources :=
                {
                  rule_id = 10_000 + index;
                  rule_level = L2a;
                  rule_binders = binders;
                  rule_premises = premises;
                  rule_head = head;
                  rule_evidence = evidence;
                  rule_key = None;
                  rule_path = [];
                }
                :: !sources
          | _ -> ()
        )
        w.givens;
      let sources = List.rev !sources in
      let projected = ref [] in
      List.iter
        (fun source ->
          (* Each source gets its own set. Fixed source binders retain their identity;
             structural equality deduplicates a diamond without conflating names,
             stamps or distinct rigid free variables. *)
          let seen = Hashtbl.create 16 in
          let rec project visited head path =
            match pred_parts head with
            | Some (info, arguments) when not (IntSet.mem info.stamp visited) ->
                let visited = IntSet.add info.stamp visited in
                Option.iter
                  (fun (trait : Trait_check.trait_info) ->
                    iter_super_slots
                      (fun super index ->
                        match (index, instantiate_super trait arguments super) with
                        | Some index, Some (CPred projected_head) -> (
                            match pred_parts projected_head with
                            | Some (projected_info, _)
                              when Option.is_some
                                     (trait_by_stamp state projected_info.stamp) ->
                                let known =
                                  Option.value
                                    (Hashtbl.find_opt seen projected_info.stamp)
                                    ~default:[]
                                in
                                if not (List.exists (Types.equal projected_head) known)
                                then begin
                                  Hashtbl.replace seen projected_info.stamp
                                    (projected_head :: known);
                                  let path = index :: path in
                                  let legal =
                                    try
                                      Trait_check.check_quantified_constraint
                                        ~traits:state.env.traits ~span:w.span
                                        ~binders:source.rule_binders
                                        ~premises:source.rule_premises
                                        ~head:projected_head;
                                      true
                                    with Trait_check.Error _ -> false
                                  in
                                  if legal then begin
                                    let rule_id = state.next_rule_id in
                                    state.next_rule_id <- rule_id + 1;
                                    projected :=
                                      {
                                        source with
                                        rule_id;
                                        rule_level = L2b;
                                        rule_head = projected_head;
                                        rule_path = List.rev path;
                                      }
                                      :: !projected
                                  end;
                                  project visited projected_head path
                                end
                            | _ -> ()
                          )
                        | _ -> ()
                      )
                      trait.supers
                  )
                  (trait_by_stamp state info.stamp)
            | _ -> ()
          in
          project IntSet.empty source.rule_head []
        )
        sources;
      let projections = List.rev !projected in
      let globals =
        List.mapi
          (fun index (instance : Trait_check.instance_info) ->
            {
              rule_id = 1_000_000 + index;
              rule_level = L3;
              rule_binders = instance.binders;
              rule_premises = instance.premises;
              rule_head = instance.head;
              rule_evidence = Evidence.Ev_zero;
              rule_key = Some (Evidence.instance_key instance);
              rule_path = [];
            }
          )
          state.env.instances
      in
      let rules = sources @ projections @ globals in
      Hashtbl.replace state.rule_cache w.wanted_id rules;
      rules

(* ------------------------------------------------------------------ *)
(* Speculative unification                                             *)
(* ------------------------------------------------------------------ *)

let speculative_unify ~equations left right =
  let snapshot = Types.Trail.snapshot () in
  let result =
    try Unify.unify ~gadt_level:0 ~equations:!equations left right
    with _ -> Error (Unify.Clash "unification failed")
  in
  Types.Trail.rollback snapshot;
  match result with
  | Ok () -> true
  | Error Unify.Blocked -> true
  | Error (Unify.Clash _) -> false

let unifiable_with equations binders left right =
  let mapping =
    List.map
      (fun (binder : Types.binder) ->
        (binder.binder_id, Types.fresh ~level:0 binder.binder_kind)
      )
      binders
  in
  speculative_unify ~equations (Types.subst mapping left) right

(* ------------------------------------------------------------------ *)
(* Goal normalisation helpers (pure)                                   *)
(* ------------------------------------------------------------------ *)

let atom_exact atom goal =
  match (atom.atom_constraint, goal) with
  | CPred left, CPred right -> Types.equal left right
  | CRowFields (left_predicate, left_row), CRowFields (right_predicate, right_row) ->
      Types.equal left_predicate right_predicate && Types.equal left_row right_row
  | CLacks (left_row, left_members), CLacks (right_row, right_members) ->
      Types.equal left_row right_row
      && list_subset ~equal:Types.equal right_members left_members
  | _ -> false

let atom_unifiable equations atom goal =
  match (atom.atom_constraint, goal) with
  | CPred left, CPred right -> speculative_unify ~equations left right
  | CRowFields (left_predicate, left_row), CRowFields (right_predicate, right_row) ->
      speculative_unify ~equations
        (TTuple [ left_predicate; left_row ])
        (TTuple [ right_predicate; right_row ])
  | CLacks (left_row, _), CLacks (right_row, _) ->
      speculative_unify ~equations left_row right_row
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Wanted/child plumbing                                               *)
(* ------------------------------------------------------------------ *)

let finish (w : wanted) evidence =
  if !(w.ev_slot) = None then
    w.ev_slot :=
      Some
        ( if Evidence.is_zero_slot_constraint w.constraint_ then Evidence.Ev_zero
          else evidence
        )

let constraint_meta_level constraint_ =
  List.fold_left
    (fun maximum (variable : Types.tvar) -> max maximum variable.level)
    0
    (constraint_free_vars [] constraint_)

(** A level strictly above every metavariable currently reachable from the goal, its
    givens and its branch equations. [Unify] protects a metavariable when its level is
    below [gadt_level], so an isolated snapshot must raise above the *maximum reachable
    level*, not merely increment [gadt_level] (inference concurrently uses arbitrary
    levels and a [lock] of zero). *)
let protected_level (w : wanted) =
  let level = constraint_meta_level w.constraint_ in
  let level =
    List.fold_left
      (fun maximum (constraint_, _) -> max maximum (constraint_meta_level constraint_))
      level w.givens
  in
  let level =
    List.fold_left
      (fun maximum (_, typ) ->
        List.fold_left
          (fun maximum (variable : Types.tvar) -> max maximum variable.level)
          maximum (Types.free_vars typ)
      )
      level !(w.equations)
  in
  max (w.gadt_level + 1) (level + 1)

let type_has_outer_meta threshold typ =
  List.exists
    (fun (variable : Types.tvar) -> variable.level < threshold)
    (Types.free_vars typ)

let constraint_has_outer_meta threshold constraint_ =
  List.exists
    (fun (variable : Types.tvar) -> variable.level < threshold)
    (constraint_free_vars [] constraint_)

let make_child state (parent : wanted) ?(givens = parent.givens)
    ?(gadt_level = parent.gadt_level) constraint_ =
  if parent.ancestor_depth + 1 > state.max_ancestor_depth then
    error parent.span
      "constraint reduction exceeded max_ancestor_depth (%d); possible cyclic constraint \
       entailment"
      state.max_ancestor_depth;
  {
    wanted_id = fresh_wanted_id ();
    constraint_;
    span = parent.span;
    ancestor_depth = parent.ancestor_depth + 1;
    gadt_level;
    equations = parent.equations;
    givens;
    ev_slot = ref None;
    reduction_started = false;
  }

let fill_binders binders mapping level =
  List.fold_left
    (fun accumulated (binder : Types.binder) ->
      if List.mem_assoc binder.binder_id accumulated then accumulated
      else (binder.binder_id, Types.fresh ~level binder.binder_kind) :: accumulated
    )
    mapping binders

let rule_binder_ids (rule : rule) =
  List.fold_left
    (fun set (binder : Types.binder) -> IntSet.add binder.binder_id set)
    IntSet.empty rule.rule_binders

let output_types (rule : rule) mode mapping =
  match mode with
  | Head -> []
  | Fd (_, determined) -> (
      match pred_parts rule.rule_head with
      | Some (_, arguments) -> (
          match select_nth determined arguments with
          | Some selected -> List.map (Types.subst mapping) selected
          | None -> []
        )
      | None -> []
    )

let mode_pattern head mode target =
  match mode with
  | Head -> Some (head, target)
  | Fd (determinants, _) -> (
      match (pred_parts head, pred_parts target) with
      | Some (rule_trait, rule_arguments), Some (target_trait, target_arguments)
        when rule_trait.stamp = target_trait.stamp -> (
          match
            ( select_nth determinants rule_arguments,
              select_nth determinants target_arguments
            )
          with
          | Some left, Some right -> Some (TTuple left, TTuple right)
          | _ -> None
        )
      | _ -> None
    )

let outputs_match (rule : rule) outputs internal_from target_determined =
  let binder_ids = rule_binder_ids rule in
  let meta_ids = internal_meta_ids ~internal_from outputs in
  match_types_general ~binder_ids ~meta_ids ~pattern:(TTuple outputs)
    ~target:(TTuple target_determined)
  <> None

(* ------------------------------------------------------------------ *)
(* Batch unification                                                   *)
(* ------------------------------------------------------------------ *)

let unify_pair_lists _state (w : wanted) lefts rights =
  let snapshot = Types.Trail.snapshot () in
  let rec go lefts rights =
    match (lefts, rights) with
    | [], [] -> `Ok
    | left :: lefts, right :: rights -> (
        match
          Unify.unify ~gadt_level:w.gadt_level ~equations:!(w.equations) left right
        with
        | Ok () -> go lefts rights
        | Error Unify.Blocked -> `Blocked
        | Error (Unify.Clash message) -> `Clash message
      )
    | _ -> `Ok
  in
  match go lefts rights with
  | `Ok ->
      Types.Trail.commit snapshot;
      `Ok
  | `Blocked ->
      Types.Trail.rollback snapshot;
      `Blocked
  | `Clash message ->
      Types.Trail.rollback snapshot;
      `Clash message

(* ------------------------------------------------------------------ *)
(* Goal normalisation                                                  *)
(* ------------------------------------------------------------------ *)

let apply_row_decomposition state working (w : wanted) predicate row =
  match Types.repr row with
  | TRow_extend (label, field, rest) ->
      let field_goal = CPred (Types.application predicate [ field ]) in
      let rest_goal = CRowFields (predicate, rest) in
      let field_child = make_child state w field_goal in
      let rest_child = make_child state w rest_goal in
      w.reduction_started <- true;
      working := !working @ [ field_child; rest_child ];
      state.composites <-
        state.composites
        @ [
            {
              parent = w;
              children = [ field_child; rest_child ];
              combine =
                (fun evidence ->
                  match evidence with
                  | [ field_evidence; rest_evidence ] ->
                      Evidence.Ev_row_extend (label, field_evidence, rest_evidence)
                  | _ -> Evidence.Ev_row_empty
                );
              closed = false;
            };
          ];
      true
  | TRow_empty ->
      finish w Evidence.Ev_row_empty;
      true
  | _ -> false

let apply_lacks state working (w : wanted) row members =
  if members = [] then begin
    finish w Evidence.Ev_zero;
    true
  end
  else
    match Types.repr row with
    | TRow_empty ->
        finish w Evidence.Ev_zero;
        true
    | TRow_extend (label, _, rest) ->
        if lacks_member label members then
          error w.span "row lacks constraint is violated by field '%s'" (Symbol.text label)
        else begin
          let rest_child = make_child state w (CLacks (rest, members)) in
          w.reduction_started <- true;
          working := !working @ [ rest_child ];
          state.composites <-
            state.composites
            @ [
                {
                  parent = w;
                  children = [ rest_child ];
                  combine = (fun _ -> Evidence.Ev_zero);
                  closed = false;
                };
              ];
          true
        end
    | TVar variable ->
        (* Phase 2b deliberately does not refine protocol row variables with lacks:
         Gaster–Jones row protocols are outside this phase.  An already-recorded
         restriction or exact local given evidence is the only safe proof. *)
        let required = lacks_symbols members in
        if List.for_all (fun symbol -> List.mem symbol variable.lacks) required then begin
          finish w Evidence.Ev_zero;
          true
        end
        else false
    | _ -> false

let normalize_pending state working =
  let changed = ref false in
  List.iter
    (fun (w : wanted) ->
      if !(w.ev_slot) = None && not w.reduction_started then
        match refined_goal w with
        | CPred predicate -> (
            match Types.spine predicate with
            | TCon info, [ predicate_head; row ] when is_core_name "RowFields" info ->
                if apply_row_decomposition state working w predicate_head row then
                  changed := true
            | _ -> ()
          )
        | CRowFields (predicate, row) ->
            if apply_row_decomposition state working w predicate row then changed := true
        | CLacks (row, members) ->
            if apply_lacks state working w row members then changed := true
        | CForall _ -> ()
    )
    !working;
  !changed

(* ------------------------------------------------------------------ *)
(* Composites and deferred branch equations                            *)
(* ------------------------------------------------------------------ *)

let settle_composites state =
  let changed = ref false in
  List.iter
    (fun composite ->
      if not composite.closed then
        let ready =
          List.for_all
            (fun (child : wanted) -> !(child.ev_slot) <> None)
            composite.children
        in
        if ready then begin
          composite.closed <- true;
          let evidence =
            List.map
              (fun (child : wanted) -> Option.get !(child.ev_slot))
              composite.children
          in
          let evidence =
            if Evidence.is_zero_slot_constraint composite.parent.constraint_ then
              Evidence.Ev_zero
            else composite.combine evidence
          in
          finish composite.parent evidence;
          changed := true
        end
    )
    state.composites;
  state.composites <- List.filter (fun composite -> not composite.closed) state.composites;
  !changed

let apply_branches state =
  let changed = ref false in
  let kept =
    List.filter
      (fun ((w, lefts, rights) as branch) ->
        if !(w.ev_slot) <> None then false
        else
          match unify_pair_lists state w lefts rights with
          | `Ok ->
              changed := true;
              false
          | `Blocked ->
              let _ = branch in
              true
          | `Clash message -> error w.span "%s" message
      )
      state.branches
  in
  state.branches <- kept;
  !changed

(* ------------------------------------------------------------------ *)
(* Four-phase solver                                                   *)
(* ------------------------------------------------------------------ *)

let rec solve_inner state ~final wants =
  let working = ref wants in
  let emit child = working := !working @ [ child ] in
  let unresolved (w : wanted) = !(w.ev_slot) = None in

  let rule_evidence_of (rule : rule) premises evidence =
    let arguments =
      filter_map2
        (fun constraint_ evidence ->
          if Evidence.is_zero_slot_constraint constraint_ then None else Some evidence
        )
        premises evidence
    in
    match rule.rule_level with
    | L2a -> Evidence.Ev_qapply (rule.rule_evidence, arguments)
    | L2b ->
        List.fold_left
          (fun accumulated index -> Evidence.Ev_super (accumulated, index))
          (Evidence.Ev_qapply (rule.rule_evidence, arguments))
          rule.rule_path
    | L3 -> (
        match rule.rule_key with
        | Some key ->
            if arguments = [] then Evidence.Ev_global key
            else Evidence.Ev_instance (key, arguments)
        | None -> Evidence.Ev_zero
      )
    | L1 -> Evidence.Ev_zero
  in

  let apply_rule (w : wanted) (rule : rule) =
    match target_predicate w with
    | None -> false
    | Some target -> (
        let head = refine_type !(w.equations) rule.rule_head in
        match match_types rule.rule_binders ~pattern:head ~target with
        | None -> false
        | Some mapping ->
            let mapping = fill_binders rule.rule_binders mapping w.gadt_level in
            let premises =
              List.map
                (fun premise ->
                  Types.map_constraint_types (Types.subst mapping) premise
                  |> refine_constraint !(w.equations)
                )
                rule.rule_premises
            in
            let children =
              List.map (fun constraint_ -> make_child state w constraint_) premises
            in
            w.reduction_started <- true;
            List.iter emit children;
            if children = [] then begin
              finish w (rule_evidence_of rule premises []);
              true
            end
            else begin
              state.composites <-
                state.composites
                @ [
                    {
                      parent = w;
                      children;
                      combine = (fun evidence -> rule_evidence_of rule premises evidence);
                      closed = false;
                    };
                  ];
              true
            end
      )
  in

  let apply_quantified (w : wanted) binders premises head =
    w.reduction_started <- true;
    let inner_level = protected_level w in
    let mapping =
      List.map
        (fun (binder : Types.binder) ->
          ( binder.binder_id,
            TSkolem
              (Types.fresh_binder ~name:binder.binder_name binder.binder_kind, inner_level)
          )
        )
        binders
    in
    let instantiate constraint_ =
      Types.map_constraint_types (Types.subst mapping) constraint_
    in
    let premises = List.map instantiate premises in
    let head = Types.subst mapping head in
    let runtime_ids = ref [] in
    let premise_givens =
      List.map
        (fun constraint_ ->
          if Evidence.is_zero_slot_constraint constraint_ then
            (constraint_, Evidence.Ev_zero)
          else
            let id = Evidence.fresh_var () in
            runtime_ids := id :: !runtime_ids;
            (constraint_, Evidence.Ev_var id)
        )
        premises
    in
    let runtime_ids = List.rev !runtime_ids in
    let child =
      make_child state w ~givens:(premise_givens @ w.givens) ~gadt_level:inner_level
        (CPred head)
    in
    emit child;
    state.composites <-
      state.composites
      @ [
          {
            parent = w;
            children = [ child ];
            combine =
              (fun evidence ->
                match evidence with
                | [ body ] -> Evidence.Ev_qlam (runtime_ids, body)
                | _ -> Evidence.Ev_qlam (runtime_ids, Evidence.Ev_zero)
              );
            closed = false;
          };
        ];
    true
  in

  let resolve_exact () =
    let changed = ref false in
    List.iter
      (fun (w : wanted) ->
        if unresolved w then
          let atoms = l1_atoms state w in
          let goal = refined_goal w in
          match List.find_opt (fun atom -> atom_exact atom goal) atoms with
          | Some atom ->
              finish w atom.atom_evidence;
              changed := true
          | None -> ()
      )
      !working;
    !changed
  in

  let l1_covers atoms info target_arguments determinants =
    List.exists
      (fun atom ->
        match atom.atom_constraint with
        | CPred atom_predicate -> (
            match pred_parts atom_predicate with
            | Some (atom_info, atom_arguments) when atom_info.stamp = info.stamp -> (
                match
                  ( select_nth determinants atom_arguments,
                    select_nth determinants target_arguments
                  )
                with
                | Some left, Some right -> types_equal_list left right
                | _ -> false
              )
            | _ -> false
          )
        | _ -> false
      )
      atoms
  in

  let collect_improvements () =
    let improvements = ref [] in
    List.iter
      (fun (w : wanted) ->
        if unresolved w then
          match target_predicate w with
          | None -> ()
          | Some predicate -> (
              match pred_parts predicate with
              | Some (info, target_arguments)
                when not (Trait_check.is_builtin_trait_info info) -> (
                  match trait_by_stamp state info.stamp with
                  | Some trait ->
                      let atoms = l1_atoms state w in
                      List.iter
                        (fun (determinants, determined) ->
                          List.iter
                            (fun atom ->
                              match atom.atom_constraint with
                              | CPred atom_predicate -> (
                                  match pred_parts atom_predicate with
                                  | Some (atom_info, atom_arguments)
                                    when atom_info.stamp = info.stamp -> (
                                      match
                                        ( select_nth determinants atom_arguments,
                                          select_nth determinants target_arguments,
                                          select_nth determined atom_arguments,
                                          select_nth determined target_arguments
                                        )
                                      with
                                      | ( Some atom_det,
                                          Some target_det,
                                          Some atom_determined,
                                          Some target_determined )
                                        when types_equal_list atom_det target_det ->
                                          if
                                            not
                                              (types_equal_list atom_determined
                                                 target_determined
                                              )
                                          then
                                            improvements :=
                                              (w, target_determined, atom_determined)
                                              :: !improvements
                                      | _ -> ()
                                    )
                                  | _ -> ()
                                )
                              | _ -> ()
                            )
                            atoms
                        )
                        trait.fundeps
                  | None -> ()
                )
              | _ -> ()
            )
      )
      !working;
    if !improvements = [] then false
    else
      let progressed = ref false in
      List.iter
        (fun (w, lefts, rights) ->
          match unify_pair_lists state w lefts rights with
          | `Ok -> progressed := true
          | `Clash message -> error w.span "%s" message
          | `Blocked ->
              let duplicate =
                List.exists
                  (fun (existing, existing_lefts, existing_rights) ->
                    existing.wanted_id = w.wanted_id
                    && types_equal_list existing_lefts lefts
                    && types_equal_list existing_rights rights
                  )
                  state.branches
              in
              if not duplicate then begin
                state.branches <- state.branches @ [ (w, lefts, rights) ];
                progressed := true
              end
        )
        (List.rev !improvements);
      !progressed
  in

  let atom_decision_blocked (w : wanted) atoms info target_arguments determinants =
    List.exists
      (fun atom ->
        match atom.atom_constraint with
        | CPred atom_predicate -> (
            match pred_parts atom_predicate with
            | Some (atom_info, atom_arguments) when atom_info.stamp = info.stamp -> (
                match
                  ( select_nth determinants atom_arguments,
                    select_nth determinants target_arguments
                  )
                with
                | Some left, Some right ->
                    (not (types_equal_list left right))
                    && unifiable_with w.equations [] (TTuple left) (TTuple right)
                | _ -> false
              )
            | _ -> false
          )
        | _ -> false
      )
      atoms
  in

  let rule_decision_blocked (w : wanted) rule determinants _target_arguments =
    match attempt_rule state w rule (Fd (determinants, [])) with
    | Attempt_unifiable -> true
    | Attempt_blocked -> rule.rule_level = L2a || rule.rule_level = L2b
    | _ -> false
  in

  let has_blocked_competitor_fd (w : wanted) info target_arguments determinants level =
    let rank = level_rank level in
    let atoms = l1_atoms state w in
    if atom_decision_blocked w atoms info target_arguments determinants then true
    else
      let rules = build_rules state w in
      List.exists
        (fun rule ->
          level_rank rule.rule_level <= rank
          && rule_decision_blocked w rule determinants target_arguments
        )
        rules
  in

  let atom_head_blocked (w : wanted) atoms predicate =
    List.exists
      (fun atom ->
        match atom.atom_constraint with
        | CPred atom_predicate ->
            (not (Types.equal atom_predicate predicate))
            && speculative_unify ~equations:w.equations atom_predicate predicate
        | CRowFields _ -> false
        | CLacks _ -> false
        | CForall _ -> false
      )
      atoms
  in

  let has_blocked_competitor_red (w : wanted) level winner =
    match target_predicate w with
    | None -> false
    | Some predicate -> (
        match pred_parts predicate with
        | None -> false
        | Some (info, target_arguments) -> (
            let rank = level_rank level in
            let atoms = l1_atoms state w in
            if atom_head_blocked w atoms predicate then true
            else
              let rules = build_rules state w in
              let head_blocked =
                List.exists
                  (fun rule ->
                    rule.rule_id <> winner.rule_id
                    && level_rank rule.rule_level <= rank
                    &&
                    match attempt_rule state w rule Head with
                    | Attempt_unifiable -> true
                    | Attempt_blocked -> rule.rule_level = L2a || rule.rule_level = L2b
                    | _ -> false
                  )
                  rules
              in
              if head_blocked then true
              else
                match trait_by_stamp state info.stamp with
                | None -> true
                | Some trait ->
                    List.exists
                      (fun (determinants, determined) ->
                        let fd_blocked =
                          atom_decision_blocked w atoms info target_arguments determinants
                          || List.exists
                               (fun rule ->
                                 rule.rule_id <> winner.rule_id
                                 && level_rank rule.rule_level <= rank
                                 && rule_decision_blocked w rule determinants
                                      target_arguments
                               )
                               rules
                        in
                        if fd_blocked then true
                        else
                          let shadowed_by_atom =
                            List.exists
                              (fun atom ->
                                match atom.atom_constraint with
                                | CPred atom_predicate -> (
                                    match pred_parts atom_predicate with
                                    | Some (atom_info, atom_arguments)
                                      when atom_info.stamp = info.stamp -> (
                                        match
                                          ( select_nth determinants atom_arguments,
                                            select_nth determinants target_arguments,
                                            select_nth determined atom_arguments,
                                            select_nth determined target_arguments
                                          )
                                        with
                                        | ( Some atom_det,
                                            Some target_det,
                                            Some atom_determined,
                                            Some target_determined ) ->
                                            types_equal_list atom_det target_det
                                            && not
                                                 (types_equal_list atom_determined
                                                    target_determined
                                                 )
                                        | _ -> false
                                      )
                                    | _ -> false
                                  )
                                | _ -> false
                              )
                              atoms
                          in
                          if shadowed_by_atom then true
                          else
                            List.exists
                              (fun rule ->
                                rule.rule_id <> winner.rule_id
                                && level_rank rule.rule_level <= rank
                                &&
                                match
                                  attempt_rule state w rule (Fd (determinants, determined))
                                with
                                | Attempt_solved (outputs, internal_from) -> (
                                    match select_nth determined target_arguments with
                                    | Some target_determined ->
                                        not
                                          (outputs_match rule outputs internal_from
                                             target_determined
                                          )
                                    | None -> false
                                  )
                                | _ -> false
                              )
                              rules
                      )
                      trait.fundeps
          )
      )
  in

  let reduce_pred (w : wanted) predicate =
    match pred_parts predicate with
    | None ->
        error w.span "constraint %s is not an applied predicate"
          (Trait_check.show_constraint (CPred predicate))
    | Some (info, arguments) -> (
        if is_core_name "Coercible" info then
          match arguments with
          | [ left; right ] -> (
              let atoms = l1_atoms state w in
              let assumptions =
                List.filter_map
                  (fun atom ->
                    match atom.atom_constraint with
                    | CPred atom_predicate -> (
                        match pred_parts atom_predicate with
                        | Some (atom_info, [ atom_left; atom_right ])
                          when is_core_name "Coercible" atom_info ->
                            Some (atom_left, atom_right)
                        | _ -> None
                      )
                    | _ -> None
                  )
                  atoms
              in
              let env =
                {
                  Coercible.lookup_newtype = state.env.lookup_newtype;
                  local_assumptions = assumptions;
                  max_depth = state.max_ancestor_depth;
                }
              in
              match Coercible.solve env left right with
              | Coercible.Proved ->
                  finish w Evidence.Ev_zero;
                  true
              | Coercible.Blocked -> false
              | Coercible.Refuted message ->
                  error w.span "Coercible proof failed: %s" message
            )
          | _ ->
              error w.span "Coercible expects exactly two type arguments but got %d"
                (List.length arguments)
        else if is_core_name "Persist" info || is_core_name "Persistable" info then
          if List.for_all (fun argument -> not (has_unbound argument)) arguments then
            error w.span
              "Persist is a declaration marker in Phase 2b; '%s' has no local given \
               dictionary and deriving full Persistable is deferred"
              (Trait_check.show_constraint (CPred predicate))
          else false
        else if is_core_name "TypeRep" info || is_core_name "Impls" info then
          if List.for_all (fun argument -> not (has_unbound argument)) arguments then
            error w.span
              "%s requires exact local given evidence in Phase 2b; global type \
               representation derivation is Phase 3"
              info.name
          else false
        else if is_core_name "RowFields" info then false
        else
          match trait_by_stamp state info.stamp with
          | None -> error w.span "unknown constraint trait '%s'" info.name
          | Some _ ->
              let rules = build_rules state w in
              let candidates level =
                List.filter
                  (fun rule ->
                    rule.rule_level = level
                    &&
                    match attempt_rule state w rule Head with
                    | Attempt_solved _ -> true
                    | _ -> false
                  )
                  rules
              in
              let try_level level next =
                let found = candidates level in
                if found = [] then next ()
                else if List.length found > 1 then
                  error w.span "ambiguous constraint %s: multiple %s candidates apply"
                    (Trait_check.show_constraint (CPred predicate))
                    (level_name level)
                else
                  let winner = List.hd found in
                  if has_blocked_competitor_red w level winner then false
                  else apply_rule w winner
              in
              try_level L2a (fun () ->
                  try_level L2b (fun () -> try_level L3 (fun () -> false))
              )
      )
  in

  let reduce_one (w : wanted) =
    if (not (unresolved w)) || w.reduction_started then false
    else
      match refined_goal w with
      | CPred predicate -> reduce_pred w predicate
      | CRowFields _ -> false
      | CLacks _ -> false
      | CForall (binders, premises, head) -> apply_quantified w binders premises head
  in

  let idempotent (w : wanted) rule determinants determined target_arguments =
    match attempt_rule state w rule (Fd (determinants, determined)) with
    | Attempt_solved (outputs, internal_from) -> (
        match select_nth determined target_arguments with
        | Some target_determined ->
            outputs_match rule outputs internal_from target_determined
        | None -> false
      )
    | _ -> false
  in

  let emit_improvement (w : wanted) outputs internal_from determined target_arguments =
    match select_nth determined target_arguments with
    | None -> false
    | Some target_determined ->
        let outputs = refresh_internal_metas ~level:w.gadt_level ~internal_from outputs in
        if List.length outputs <> List.length target_determined then false
        else
          let snapshot = Types.Trail.snapshot () in
          let rec go outputs targets =
            match (outputs, targets) with
            | [], [] -> true
            | output :: outputs, target :: targets -> (
                match
                  Unify.unify ~gadt_level:w.gadt_level ~equations:!(w.equations) output
                    target
                with
                | Ok () -> go outputs targets
                | Error Unify.Blocked -> false
                | Error (Unify.Clash message) ->
                    Types.Trail.rollback snapshot;
                    error w.span "%s" message
              )
            | _ -> false
          in
          if go outputs target_determined then begin
            Types.Trail.commit snapshot;
            true
          end
          else begin
            Types.Trail.rollback snapshot;
            false
          end
  in

  let fd_improve () =
    let progressed = ref false in
    List.iter
      (fun (w : wanted) ->
        if (not !progressed) && unresolved w then
          match target_predicate w with
          | None -> ()
          | Some predicate -> (
              match pred_parts predicate with
              | Some (info, target_arguments)
                when not (Trait_check.is_builtin_trait_info info) -> (
                  match trait_by_stamp state info.stamp with
                  | Some trait ->
                      let rules = build_rules state w in
                      List.iteri
                        (fun fd_index (determinants, determined) ->
                          if not !progressed then
                            let atoms = l1_atoms state w in
                            if l1_covers atoms info target_arguments determinants then ()
                            else
                              let levels = [ L2a; L2b; L3 ] in
                              let first_level =
                                List.find_opt
                                  (fun level ->
                                    List.exists
                                      (fun rule ->
                                        rule.rule_level = level
                                        &&
                                        match
                                          attempt_rule state w rule
                                            (Fd (determinants, determined))
                                        with
                                        | Attempt_solved _ -> true
                                        | _ -> false
                                      )
                                      rules
                                  )
                                  levels
                              in
                              match first_level with
                              | None -> ()
                              | Some level ->
                                  let candidates =
                                    List.filter
                                      (fun rule ->
                                        rule.rule_level = level
                                        &&
                                        match
                                          attempt_rule state w rule
                                            (Fd (determinants, determined))
                                        with
                                        | Attempt_solved _ -> true
                                        | _ -> false
                                      )
                                      rules
                                  in
                                  let keys =
                                    List.map
                                      (fun rule ->
                                        match
                                          attempt_rule state w rule
                                            (Fd (determinants, determined))
                                        with
                                        | Attempt_solved (outputs, internal_from) ->
                                            canonical_types ~internal_from outputs
                                        | _ -> ""
                                      )
                                      candidates
                                  in
                                  let unique_output =
                                    match keys with
                                    | [] -> false
                                    | first :: rest ->
                                        List.for_all (String.equal first) rest
                                  in
                                  if not unique_output then ()
                                  else if
                                    has_blocked_competitor_fd w info target_arguments
                                      determinants level
                                  then ()
                                  else
                                    let winner = List.hd candidates in
                                    let history =
                                      (w.wanted_id, winner.rule_id, fd_index)
                                    in
                                    if Hashtbl.mem state.fd_history history then ()
                                    else if
                                      idempotent w winner determinants determined
                                        target_arguments
                                    then ()
                                    else
                                      let emitted =
                                        match
                                          attempt_rule state w winner
                                            (Fd (determinants, determined))
                                        with
                                        | Attempt_solved (outputs, internal_from) ->
                                            emit_improvement w outputs internal_from
                                              determined target_arguments
                                        | _ -> false
                                      in
                                      if emitted then begin
                                        Hashtbl.replace state.fd_history history ();
                                        progressed := true
                                      end
                        )
                        trait.fundeps
                  | None -> ()
                )
              | _ -> ()
            )
      )
      !working;
    !progressed
  in

  let reduce_pending () =
    let changed = ref false in
    List.iter
      (fun (w : wanted) ->
        if unresolved w && not w.reduction_started then
          if reduce_one w then changed := true
      )
      !working;
    !changed
  in

  let rec loop () =
    let span = match !working with w :: _ -> w.span | [] -> dummy_span in
    bump state span;
    state.trial_cache <- Hashtbl.create 16;
    let progressed = ref false in
    if settle_composites state then progressed := true;
    if apply_branches state then progressed := true;
    if (not !progressed) && normalize_pending state working then progressed := true;
    if (not !progressed) && collect_improvements () then progressed := true;
    if (not !progressed) && resolve_exact () then progressed := true;
    if (not !progressed) && fd_improve () then progressed := true;
    if (not !progressed) && reduce_pending () then progressed := true;
    if !progressed then loop ()
  in
  loop ();
  let pending = List.filter unresolved !working in
  if final && pending <> [] then begin
    let w = List.hd pending in
    error w.span
      "cannot resolve constraint %s: missing instance, ambiguity, or a goal blocked on \
       an outer untouchable metavariable"
      (Trait_check.show_constraint w.constraint_)
  end;
  pending

(* Speculative premise trial for a rule.  All fresh metavariables are allocated after the
   snapshot, so [internal_from] identifies the snapshot-local part of the frozen outputs
   for α-equivalence and idempotence checks. *)
and perform_trial state (w : wanted) (rule : rule) mode _target mapping =
  if state.trial_depth >= state.max_ancestor_depth then Attempt_blocked
  else
    let snapshot = Types.Trail.snapshot () in
    let rollback () = Types.Trail.rollback snapshot in
    let result =
      try
        let internal_from = !Types.next_var_id in
        let level = protected_level w in
        let mapping = fill_binders rule.rule_binders mapping level in
        let premises =
          List.map
            (fun premise ->
              Types.map_constraint_types (Types.subst mapping) premise
              |> refine_constraint !(w.equations)
            )
            rule.rule_premises
        in
        let subwants =
          List.map
            (fun constraint_ ->
              make_child state w ~givens:w.givens ~gadt_level:level constraint_
            )
            premises
        in
        let sub =
          {
            state with
            steps = 0;
            fd_history = Hashtbl.create 8;
            rule_cache = Hashtbl.create 8;
            composites = [];
            branches = [];
            trial_depth = state.trial_depth + 1;
            trial_cache = Hashtbl.create 8;
          }
        in
        let outcome =
          Fun.protect
            ~finally:(fun () -> state.steps <- state.steps + sub.steps)
            (fun () ->
              try `Pending (solve_inner sub ~final:false subwants)
              with Error _ -> `Refuted
            )
        in
        let outputs =
          output_types rule mode mapping
          |> List.map (refine_type !(w.equations))
          |> List.map Types.freeze
        in
        if state.steps > state.max_solver_depth then `Quota
        else
          match outcome with
          | `Refuted -> `Attempt Attempt_refuted
          | `Pending pending ->
              if pending = [] then `Attempt (Attempt_solved (outputs, internal_from))
              else
                let blocked_on_outer =
                  List.exists
                    (fun (goal : wanted) -> pending_blocked_on_outer sub goal level)
                    pending
                  || List.exists
                       (fun (_, lefts, rights) ->
                         List.exists (type_has_outer_meta level) lefts
                         || List.exists (type_has_outer_meta level) rights
                       )
                       sub.branches
                in
                if blocked_on_outer then `Attempt Attempt_blocked
                else `Attempt Attempt_refuted
      with
      | Error _ -> `Attempt Attempt_refuted
      | exception_ -> `Raise exception_
    in
    match result with
    | `Attempt attempt ->
        rollback ();
        attempt
    | `Quota ->
        rollback ();
        quota_error w.span
          "constraint solving exceeded max_solver_depth (%d) in this declaration; the \
           constraint set does not terminate under Liberal Coverage"
          state.max_solver_depth
    | `Raise exception_ ->
        rollback ();
        raise exception_

and attempt_rule state (w : wanted) (rule : rule) mode =
  let key = (w.wanted_id, rule.rule_id, mode_key mode) in
  match Hashtbl.find_opt state.trial_cache key with
  | Some attempt -> attempt
  | None ->
      let attempt =
        match target_predicate w with
        | None -> Attempt_no
        | Some target -> (
            let head = refine_type !(w.equations) rule.rule_head in
            match mode_pattern head mode target with
            | None -> Attempt_no
            | Some (pattern, selected_target) -> (
                match match_types rule.rule_binders ~pattern ~target:selected_target with
                | Some mapping -> (
                    match rule.rule_level with
                    | L3 ->
                        (* Global instances are not probed speculatively: stage 3 uses
                           θ0 extended only by fresh unbound rule variables, and stage 4
                           spawns premise goals on the outer worklist so FD cooperation
                           is not hidden inside a rolled-back snapshot. *)
                        let snapshot = Types.Trail.snapshot () in
                        let internal_from = !Types.next_var_id in
                        let mapping =
                          fill_binders rule.rule_binders mapping (protected_level w)
                        in
                        let outputs =
                          output_types rule mode mapping
                          |> List.map (refine_type !(w.equations))
                          |> List.map Types.freeze
                        in
                        Types.Trail.rollback snapshot;
                        Attempt_solved (outputs, internal_from)
                    | L1 | L2a | L2b -> perform_trial state w rule mode target mapping
                  )
                | None ->
                    if
                      unifiable_with w.equations rule.rule_binders pattern selected_target
                    then Attempt_unifiable
                    else Attempt_no
              )
          )
      in
      Hashtbl.replace state.trial_cache key attempt;
      attempt

(* A pending goal is blocked on an *outer* metavariable only when progress on one could
   actually change its entailment: the goal itself mentions one, a level-1 atom that
   could still match mentions one, or a rule whose head is still unifiable either matches
   with blocked premises or has an outer metavariable in its head.  A ground goal with no
   such competitor is genuinely refuted and must not shadow lower-priority rules. *)
and pending_blocked_on_outer state (goal : wanted) level =
  let goal_constraint = refined_goal goal in
  if constraint_has_outer_meta level goal_constraint then true
  else
    let atoms = l1_atoms state goal in
    let atom_blocked =
      List.exists
        (fun atom ->
          (not (atom_exact atom goal_constraint))
          && atom_unifiable goal.equations atom goal_constraint
          && constraint_has_outer_meta level atom.atom_constraint
        )
        atoms
    in
    if atom_blocked then true
    else
      let rules = build_rules state goal in
      List.exists
        (fun rule ->
          match attempt_rule state goal rule Head with
          | Attempt_blocked -> true
          | Attempt_unifiable ->
              type_has_outer_meta level (refine_type !(goal.equations) rule.rule_head)
          | _ -> false
        )
        rules

(* ------------------------------------------------------------------ *)
(* Public entry point                                                  *)
(* ------------------------------------------------------------------ *)

let solve state ~final wants =
  if wants = [] then []
  else
    try solve_inner state ~final wants with Quota diagnostic -> raise (Error diagnostic)
