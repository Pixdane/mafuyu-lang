(** Static validation of [D_trait] contracts and global [D_impl] instances.

    This module deliberately contains no dictionary construction and no constraint solver:
    Phase 2a only checks declaration shapes, global coherence (including the cross-module
    table supplied by the driver), functional dependencies, the binary Paterson measure
    and the static purity rules of LANGUAGE_DESIGN §4.1–§4.3.2. The validated metadata is
    returned so [Module_iface] and the phase 2b solver can reuse it. *)

module C = Core_ast
open Types

let text = Symbol.text

exception Error of Diagnostic.t

let error phase span fmt =
  Printf.ksprintf (fun message -> raise (Error (Diagnostic.make phase span message))) fmt

let kind_error span fmt = error Diagnostic.Kind span fmt
let type_error span fmt = error Diagnostic.Type span fmt

(* ------------------------------------------------------------------ *)
(* Public metadata                                                     *)
(* ------------------------------------------------------------------ *)

type member = {
  member_name : string;
  member_signature : Types.t;
  member_has_default : bool;
  member_default_dependencies : string list;
  member_span : Span.t;
}

type trait_info = {
  name : string;
  head : Types.tcon_info;
  params : Types.binder list;
  supers : Types.constraint_ list;
  fundeps : (int list * int list) list;
  members : member list;
  span : Span.t;
  visibility : C.visibility;
  origin_module : string;
}

type instance_info = {
  head : Types.t;
  binders : Types.binder list;
  premises : Types.constraint_ list;
  span : Span.t;
  origin_module : string;
  trait_name : string;
  member_names : string list;
  visibility : C.visibility;
}

(* Instance-head comparison must not share variable identities between the two
   sides, so variable keys are never used directly as unification variables. *)
let map_trait_types f (trait : trait_info) =
  {
    trait with
    supers = List.map (Types.map_constraint_types f) trait.supers;
    members =
      List.map
        (fun (member : member) ->
          { member with member_signature = f member.member_signature }
        )
        trait.members;
  }

let map_instance_types f (instance : instance_info) =
  {
    instance with
    head = f instance.head;
    premises = List.map (Types.map_constraint_types f) instance.premises;
  }

(* ------------------------------------------------------------------ *)
(* Variables, occurrences and measures                                 *)
(* ------------------------------------------------------------------ *)

type var_key = V_bound of int | V_skolem of int * int | V_meta of int

module VarSet = Set.Make (struct
  type t = var_key

  let compare = Stdlib.compare
end)

module SSet = Set.Make (String)

let add_binders bound binders =
  List.fold_left
    (fun bound (binder : Types.binder) -> VarSet.add (V_bound binder.binder_id) bound)
    bound binders

let remove_binders set binders =
  let ids = List.map (fun (binder : Types.binder) -> binder.binder_id) binders in
  VarSet.filter
    (fun key ->
      match key with
      | V_bound id | V_skolem (id, _) -> not (List.mem id ids)
      | V_meta _ -> true
    )
    set

let rec iter_type_vars bound t f =
  match Types.repr t with
  | TVar tv ->
      let key = V_meta tv.id in
      if not (VarSet.mem key bound) then f key
  | TBound binder ->
      let key = V_bound binder.binder_id in
      if not (VarSet.mem key bound) then f key
  | TSkolem (binder, tag) ->
      let key = V_skolem (binder.binder_id, tag) in
      if not (VarSet.mem (V_bound binder.binder_id) bound) then f key
  | TCon _ | TRow_empty | TTraits_empty -> ()
  | TApp (head, argument) ->
      iter_type_vars bound head f;
      iter_type_vars bound argument f
  | TArrow (domain, codomain) ->
      iter_type_vars bound domain f;
      iter_type_vars bound codomain f
  | TTuple elements -> List.iter (fun element -> iter_type_vars bound element f) elements
  | TForall (binders, body) -> iter_type_vars (add_binders bound binders) body f
  | TQual (constraints, body) ->
      List.iter (iter_constraint_vars bound f) constraints;
      iter_type_vars bound body f
  | TRow_extend (_, field, rest) ->
      iter_type_vars bound field f;
      iter_type_vars bound rest f
  | TTraits_extend (member, rest) ->
      iter_type_vars bound member f;
      iter_type_vars bound rest f

and iter_constraint_vars bound f = function
  | CPred predicate -> iter_type_vars bound predicate f
  | CLacks (row, members) ->
      iter_type_vars bound row f;
      List.iter (fun member -> iter_type_vars bound member f) members
  | CForall (binders, premises, head) ->
      let bound = add_binders bound binders in
      List.iter (iter_constraint_vars bound f) premises;
      iter_type_vars bound head f
  | CRowFields (predicate, row) ->
      iter_type_vars bound predicate f;
      iter_type_vars bound row f

let vars_of_type t =
  let found = ref VarSet.empty in
  iter_type_vars VarSet.empty t (fun key -> found := VarSet.add key !found);
  !found

let vars_of_constraint c =
  let found = ref VarSet.empty in
  iter_constraint_vars VarSet.empty (fun key -> found := VarSet.add key !found) c;
  !found

let counts_of_type t =
  let counts = Hashtbl.create 16 in
  let bump key =
    let previous = Option.value (Hashtbl.find_opt counts key) ~default:0 in
    Hashtbl.replace counts key (previous + 1)
  in
  iter_type_vars VarSet.empty t bump;
  counts

let counts_of_constraint c =
  let counts = Hashtbl.create 16 in
  let bump key =
    let previous = Option.value (Hashtbl.find_opt counts key) ~default:0 in
    Hashtbl.replace counts key (previous + 1)
  in
  iter_constraint_vars VarSet.empty bump c;
  counts

let count_of counts key = Option.value (Hashtbl.find_opt counts key) ~default:0
let kind_has_constraint = Kind.kind_has_constraint

let rec result_kind = function
  | KArrow (_, codomain) -> result_kind codomain
  | kind -> kind

(* μ = ⟨con_count, size_all⟩ from §4.3.1. *)
let measure_add (c1, s1) (c2, s2) = (c1 + c2, s1 + s2)

let rec measure_type t =
  match Types.repr t with
  | TVar _ | TBound _ | TSkolem _ -> (0, 1)
  | TCon _ | TRow_empty | TTraits_empty -> (1, 1)
  | TApp (head, argument) -> measure_add (measure_type head) (measure_type argument)
  | TArrow (domain, codomain) ->
      measure_add (1, 1) (measure_add (measure_type domain) (measure_type codomain))
  | TTuple elements ->
      List.fold_left
        (fun measure element -> measure_add measure (measure_type element))
        (1, 1) elements
  | TForall (_, body) | TQual (_, body) -> measure_type body
  | TRow_extend (_, field, rest) ->
      measure_add (1, 1) (measure_add (measure_type field) (measure_type rest))
  | TTraits_extend (member, rest) ->
      measure_add (1, 1) (measure_add (measure_type member) (measure_type rest))

let measure_lt (c1, s1) (c2, s2) = c1 < c2 || (c1 = c2 && s1 < s2)
let measure_le (c1, s1) (c2, s2) = c1 <= c2 && s1 <= s2

let sum_measures types =
  List.fold_left (fun acc t -> measure_add acc (measure_type t)) (0, 0) types

let head_and_args t =
  match Types.spine t with
  | (TCon _ as head), arguments -> Some (head, arguments)
  | _ -> None

(** μ_C for an atomic constraint [C τ1 .. τn] (the constructor itself does not count),
    falling back to the whole type for an unusual higher-kinded head. *)
let measure_constraint_head t =
  match head_and_args t with
  | Some (_, arguments) -> sum_measures arguments
  | None -> measure_type t

let pred_measure predicate =
  match head_and_args predicate with
  | Some (_, arguments) -> sum_measures arguments
  | None -> measure_type predicate

let measure_row_fields predicate row =
  measure_add (pred_measure predicate) (measure_type row)

let measure_impls value row = measure_add (measure_type value) (measure_type row)

let measure_lacks row members =
  measure_add (1, 1) (measure_add (measure_type row) (sum_measures members))

(* ------------------------------------------------------------------ *)
(* Structured premise normalization                                    *)
(* ------------------------------------------------------------------ *)

type premise_shape =
  | ShPred of Types.t
  | ShRowFields of Types.t * Types.t
  | ShImpls of Types.t * Types.t
  | ShTypeRep of Types.t
  | ShLacks of Types.t * Types.t list

type premise = {
  premise_shape : premise_shape;
  premise_quantified : Types.binder list;
  premise_measure : int * int;
}

let is_core_con name = function
  | TCon info -> String.equal info.origin_module "Core" && String.equal info.name name
  | _ -> false

let iter_shape_vars shape f =
  match shape with
  | ShPred predicate -> iter_type_vars VarSet.empty predicate f
  | ShRowFields (predicate, row) ->
      iter_type_vars VarSet.empty predicate f;
      iter_type_vars VarSet.empty row f
  | ShImpls (value, row) ->
      iter_type_vars VarSet.empty value f;
      iter_type_vars VarSet.empty row f
  | ShTypeRep value -> iter_type_vars VarSet.empty value f
  | ShLacks (row, members) ->
      iter_type_vars VarSet.empty row f;
      List.iter (fun member -> iter_type_vars VarSet.empty member f) members

let shape_vars shape =
  let found = ref VarSet.empty in
  iter_shape_vars shape (fun key -> found := VarSet.add key !found);
  !found

let counts_of_shape shape =
  let counts = Hashtbl.create 8 in
  iter_shape_vars shape (fun key ->
      let previous = Option.value (Hashtbl.find_opt counts key) ~default:0 in
      Hashtbl.replace counts key (previous + 1)
  );
  counts

let make_premise ?(quantified = []) shape measure =
  { premise_shape = shape; premise_quantified = quantified; premise_measure = measure }

let premise_free_vars (premise : premise) =
  remove_binders (shape_vars premise.premise_shape) premise.premise_quantified

let rec expand_predicate t acc =
  match head_and_args t with
  | Some (head, [ predicate; row ]) when is_core_con "RowFields" head ->
      expand_row_fields predicate row acc
  | Some (head, [ value; row ]) when is_core_con "Impls" head ->
      expand_impls value row acc
  | Some (head, [ value ]) when is_core_con "TypeRep" head -> expand_type_rep value acc
  | _ -> make_premise (ShPred t) (measure_constraint_head t) :: acc

and expand_row_fields predicate row acc =
  match Types.repr row with
  | TRow_empty -> acc
  | TRow_extend (_, field, rest) ->
      let applied = Types.application predicate [ field ] in
      let acc = expand_predicate applied acc in
      expand_row_fields predicate rest acc
  | row ->
      make_premise (ShRowFields (predicate, row)) (measure_row_fields predicate row)
      :: acc

and expand_impls value row acc =
  match Types.repr row with
  | TRow_empty | TTraits_empty -> acc
  | TRow_extend (_, predicate, rest) ->
      let applied = Types.application predicate [ value ] in
      let acc = expand_predicate applied acc in
      expand_impls value rest acc
  | TTraits_extend (predicate, rest) ->
      let applied = Types.application predicate [ value ] in
      let acc = expand_predicate applied acc in
      expand_impls value rest acc
  | row -> make_premise (ShImpls (value, row)) (measure_impls value row) :: acc

and expand_type_rep value acc =
  let original_has_vars = not (VarSet.is_empty (vars_of_type value)) in
  let rec components t =
    match Types.repr t with
    | TApp (head, argument) -> components head @ components argument
    | TArrow (domain, codomain) -> components domain @ components codomain
    | TTuple elements -> List.concat_map components elements
    | TForall (_, body) | TQual (_, body) -> components body
    | TRow_extend (_, field, rest) -> components field @ components rest
    | TTraits_extend (member, rest) -> components member @ components rest
    | _ -> [ t ]
  in
  let parts =
    if original_has_vars then
      List.filter
        (fun part -> not (VarSet.is_empty (vars_of_type part)))
        (components value)
    else [ value ]
  in
  List.fold_left
    (fun acc part -> make_premise (ShTypeRep part) (measure_type part) :: acc)
    acc parts

let expand_constraint = function
  | CPred predicate -> List.rev (expand_predicate predicate [])
  | CRowFields (predicate, row) -> List.rev (expand_row_fields predicate row [])
  | CLacks (row, members) ->
      [ make_premise (ShLacks (row, members)) (measure_lacks row members) ]
  | CForall (binders, _, head) ->
      [ make_premise ~quantified:binders (ShPred head) (measure_constraint_head head) ]

(* ------------------------------------------------------------------ *)
(* Trait lookup                                                        *)
(* ------------------------------------------------------------------ *)

let builtin_closed_traits = [ "TypeRep"; "Coercible"; "Persist"; "Impls"; "RowFields" ]
let is_builtin_trait_name name = List.mem name builtin_closed_traits
let is_builtin_trait_info (info : Types.tcon_info) = is_builtin_trait_name info.name

let tcon_of_predicate t =
  match Types.spine t with
  | (TCon info as head), arguments -> Some (info, head, arguments)
  | _ -> None

let find_trait_by_stamp (traits : trait_info list) stamp =
  List.find_opt (fun (trait : trait_info) -> trait.head.stamp = stamp) traits

let positions types indexes =
  List.filter_map (fun index -> List.nth_opt types index) indexes

let vars_of_positions types indexes =
  List.fold_left
    (fun set t -> VarSet.union set (vars_of_type t))
    VarSet.empty (positions types indexes)

let binder_keys binders = add_binders VarSet.empty binders

(* Transitive closure of a set of head variables under the functional
   dependencies of the atomic premises (§4.3.1, Liberal Coverage). *)
let fd_closure ~traits ~premises start =
  let current = ref start in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun (premise : premise) ->
        match premise.premise_shape with
        | ShPred predicate -> (
            match tcon_of_predicate predicate with
            | Some (info, _, arguments) -> (
                match find_trait_by_stamp traits info.stamp with
                | None -> ()
                | Some trait ->
                    let bound = binder_keys premise.premise_quantified in
                    List.iter
                      (fun (determinants, determined) ->
                        let raw = vars_of_positions arguments determinants in
                        let determinant_is_local =
                          not (VarSet.is_empty (VarSet.inter raw bound))
                        in
                        if (not determinant_is_local) && VarSet.subset raw !current then begin
                          let additions =
                            VarSet.diff (vars_of_positions arguments determined) bound
                          in
                          let merged = VarSet.union !current additions in
                          if not (VarSet.equal merged !current) then begin
                            current := merged;
                            changed := true
                          end
                        end
                      )
                      trait.fundeps
              )
            | None -> ()
          )
        | ShRowFields _ | ShImpls _ | ShTypeRep _ | ShLacks _ -> ()
      )
      premises
  done;
  !current

(* ------------------------------------------------------------------ *)
(* Quantified constraints (§4.3.2)                                     *)
(* ------------------------------------------------------------------ *)

let rec check_quantified_constraint ~traits ~span ~binders ~premises ~head =
  if binders = [] then
    type_error span "a quantified constraint must bind at least one type variable";
  List.iter
    (fun (binder : Types.binder) ->
      if kind_has_constraint binder.binder_kind then
        type_error span
          "quantified variable '%s' may not have a kind containing Constraint"
          binder.binder_name
    )
    binders;
  let info, _, arguments =
    match tcon_of_predicate head with
    | Some parts -> parts
    | None ->
        type_error span
          "the head of a quantified constraint must be an applied type constructor"
  in
  if is_builtin_trait_info info then
    type_error span
      "the head of a quantified constraint may not be the built-in closed trait '%s'"
      info.name;
  let trait =
    match find_trait_by_stamp traits info.stamp with
    | Some trait -> trait
    | None ->
        type_error span
          "the head '%s' of a quantified constraint is not a declared user trait"
          info.name
  in
  if List.length arguments <> List.length trait.params then
    type_error span "quantified constraint head '%s' expects %d argument(s), but got %d"
      info.name (List.length trait.params) (List.length arguments);
  let heads = vars_of_type head in
  List.iter
    (fun (binder : Types.binder) ->
      if not (VarSet.mem (V_bound binder.binder_id) heads) then
        type_error span
          "quantified variable '%s' does not occur free in the constraint head"
          binder.binder_name
    )
    binders;
  let head_measure = measure_constraint_head head in
  let head_counts = counts_of_type head in
  List.iter
    (fun constraint_ ->
      match constraint_ with
      | CForall (inner_binders, inner_premises, inner_head) ->
          check_quantified_constraint ~traits ~span ~binders:inner_binders
            ~premises:inner_premises ~head:inner_head
      | _ -> ()
    )
    premises;
  let atoms = List.concat_map expand_constraint premises in
  List.iter
    (fun (premise : premise) ->
      let measure = premise.premise_measure in
      if fst measure > fst head_measure then
        type_error span
          "a premise of a quantified constraint has con_count %d, exceeding the head's \
           con_count %d"
          (fst measure) (fst head_measure);
      if snd measure >= snd head_measure then
        type_error span
          "a premise of a quantified constraint must have strictly smaller size_all than \
           the head (%d vs %d)"
          (snd measure) (snd head_measure);
      let free = premise_free_vars premise in
      let counts = counts_of_shape premise.premise_shape in
      Hashtbl.iter
        (fun key count ->
          if VarSet.mem key free then begin
            let head_count = count_of head_counts key in
            if count > head_count then
              type_error span
                "a premise of a quantified constraint uses a type variable more often \
                 than the constraint head does (%d > %d)"
                count head_count
          end
        )
        counts
    )
    atoms;
  (* Quantified functional-dependency coverage. *)
  let quantified = binder_keys binders in
  let premise_vars =
    List.fold_left
      (fun set (premise : premise) -> VarSet.union set (premise_free_vars premise))
      VarSet.empty atoms
  in
  List.iter
    (fun (determinants, determined) ->
      let start = VarSet.inter quantified (vars_of_positions arguments determinants) in
      let closure = fd_closure ~traits ~premises:atoms start in
      let required =
        VarSet.union
          (VarSet.inter premise_vars quantified)
          (VarSet.inter quantified (vars_of_positions arguments determined))
      in
      if not (VarSet.subset required closure) then
        type_error span
          "the quantified constraint does not cover functional dependency %s -> %s of \
           trait '%s'"
          (String.concat ","
             (List.map
                (fun index -> (List.nth trait.params index).binder_name)
                determinants
             )
          )
          (String.concat ","
             (List.map (fun index -> (List.nth trait.params index).binder_name) determined)
          )
          trait.name
    )
    trait.fundeps

(* ------------------------------------------------------------------ *)
(* Signature purity / guards (§4.2.4, §4.3.2)                          *)
(* ------------------------------------------------------------------ *)

let show_constraint = function
  | CPred predicate -> Types.show predicate
  | CLacks (row, members) ->
      Types.show row ^ " \\ {" ^ String.concat ", " (List.map Types.show members) ^ "}"
  | CForall (_, _, head) -> "forall _. ... => " ^ Types.show head
  | CRowFields (predicate, row) ->
      "RowFields " ^ Types.show predicate ^ " " ^ Types.show row

let show_shape = function
  | ShPred predicate -> Types.show predicate
  | ShRowFields (predicate, row) ->
      "RowFields " ^ Types.show predicate ^ " " ^ Types.show row
  | ShImpls (value, row) -> "Impls " ^ Types.show value ^ " " ^ Types.show row
  | ShTypeRep value -> "TypeRep " ^ Types.show value
  | ShLacks (row, members) ->
      Types.show row ^ " \\ {" ^ String.concat ", " (List.map Types.show members) ^ "}"

let rec check_constraint_signature ~traits ~span ~purity ~available c =
  ( match c with
  | CForall (binders, premises, head) ->
      check_quantified_constraint ~traits ~span ~binders ~premises ~head
  | CPred _ | CLacks _ | CRowFields _ -> ()
  );
  if purity then begin
    let free = vars_of_constraint c in
    let mentioned = VarSet.inter free available in
    if VarSet.is_empty mentioned then
      type_error span
        "constraint '%s' does not mention any type variable or row variable quantified \
         by this signature"
        (show_constraint c)
  end

and check_signature_type ~traits ~span ~purity ~available ~top t =
  match Types.repr t with
  | TForall (binders, body) ->
      List.iter
        (fun (binder : Types.binder) ->
          if kind_has_constraint binder.binder_kind then
            type_error span
              "quantified variable '%s' may not have a kind containing Constraint"
              binder.binder_name
        )
        binders;
      let available = add_binders available binders in
      check_signature_type ~traits ~span ~purity ~available ~top body
  | TQual (constraints, body) ->
      let purity_here = purity || not top in
      List.iter
        (check_constraint_signature ~traits ~span ~purity:purity_here ~available)
        constraints;
      check_signature_type ~traits ~span ~purity ~available ~top body
  | TApp (head, argument) ->
      check_signature_type ~traits ~span ~purity ~available ~top:false head;
      check_signature_type ~traits ~span ~purity ~available ~top:false argument
  | TArrow (domain, codomain) ->
      check_signature_type ~traits ~span ~purity ~available ~top:false domain;
      check_signature_type ~traits ~span ~purity ~available ~top:false codomain
  | TTuple elements ->
      List.iter
        (fun element ->
          check_signature_type ~traits ~span ~purity ~available ~top:false element
        )
        elements
  | TRow_extend (_, field, rest) ->
      check_signature_type ~traits ~span ~purity ~available ~top:false field;
      check_signature_type ~traits ~span ~purity ~available ~top:false rest
  | TTraits_extend (member, rest) ->
      check_signature_type ~traits ~span ~purity ~available ~top:false member;
      check_signature_type ~traits ~span ~purity ~available ~top:false rest
  | TVar _ | TBound _ | TSkolem _ | TCon _ | TRow_empty | TTraits_empty -> ()

(** Validate a resolved signature. [purity] may be disabled by the driver for the
    outermost qualifier of a GADT constructor head; nested qualifiers (for example in
    existential fields) keep the normal purity rule. Quantified-constraint guards are
    always validated. *)
let validate_signature ?(purity = true) ~traits span typ =
  let available = vars_of_type typ in
  check_signature_type ~traits ~span ~purity ~available ~top:true typ

(* ------------------------------------------------------------------ *)
(* Trait superclasses                                                  *)
(* ------------------------------------------------------------------ *)

let trait_heads_of_constraint = function
  | CPred predicate -> (
      match tcon_of_predicate predicate with Some (info, _, _) -> [ info ] | None -> []
    )
  | CRowFields (predicate, _) -> (
      match tcon_of_predicate predicate with Some (info, _, _) -> [ info ] | None -> []
    )
  | CLacks _ -> []
  | CForall (_, _, head) -> (
      match tcon_of_predicate head with Some (info, _, _) -> [ info ] | None -> []
    )

let measure_of_constraint = function
  | CPred predicate -> measure_constraint_head predicate
  | CRowFields (predicate, row) -> measure_row_fields predicate row
  | CLacks (row, members) -> measure_lacks row members
  | CForall (_, _, head) -> measure_constraint_head head

let check_superclass_cycle ~traits ~span (trait : trait_info) =
  let visiting = Hashtbl.create 16 in
  let finished = Hashtbl.create 16 in
  let rec visit path (trait : trait_info) =
    let stamp = trait.head.stamp in
    if Hashtbl.mem visiting stamp then begin
      type_error span "cyclic trait superclass hierarchy involving %s"
        (String.concat " -> " (List.rev (trait.name :: path)))
    end;
    if not (Hashtbl.mem finished stamp) then begin
      Hashtbl.replace visiting stamp ();
      List.iter
        (fun info ->
          match find_trait_by_stamp traits info.stamp with
          | Some parent -> visit (trait.name :: path) parent
          | None -> ()
        )
        (List.concat_map trait_heads_of_constraint trait.supers);
      Hashtbl.remove visiting stamp;
      Hashtbl.replace finished stamp ()
    end
  in
  visit [] trait

let head_application (trait : trait_info) =
  List.fold_left
    (fun head (binder : Types.binder) -> TApp (head, TBound binder))
    (TCon trait.head) trait.params

let list_find_index predicate xs =
  let rec go index = function
    | [] -> None
    | x :: rest -> if predicate x then Some index else go (index + 1) rest
  in
  go 0 xs

let check_superclasses ~traits ~span (trait : trait_info) =
  let parameter_keys = binder_keys trait.params in
  let parameter_counts = counts_of_type (head_application trait) in
  let head_measure = measure_constraint_head (head_application trait) in
  List.iter
    (fun super ->
      ( match super with
      | CLacks _ ->
          kind_error span "trait '%s' may not use a lacks constraint as a superclass"
            trait.name
      | CForall (binders, premises, head) ->
          check_quantified_constraint ~traits ~span ~binders ~premises ~head
      | CPred _ | CRowFields _ -> ()
      );
      let variables = vars_of_constraint super in
      VarSet.iter
        (fun key ->
          match key with
          | V_bound _ when VarSet.mem key parameter_keys -> ()
          | V_bound _ ->
              kind_error span
                "trait '%s' has a superclass constraint that introduces a type variable \
                 outside its parameter list"
                trait.name
          | V_meta _ ->
              kind_error span
                "trait '%s' has a superclass constraint containing an unbound type \
                 variable"
                trait.name
          | V_skolem _ ->
              kind_error span
                "trait '%s' has a superclass constraint containing a rigid skolem"
                trait.name
        )
        variables;
      let counts = counts_of_constraint super in
      Hashtbl.iter
        (fun key count ->
          match key with
          | V_bound _ ->
              if count > count_of parameter_counts key then
                kind_error span
                  "superclass constraint of trait '%s' repeats a parameter more often \
                   than the contract head does"
                  trait.name
          | _ -> ()
        )
        counts;
      let measure = measure_of_constraint super in
      if not (measure_le measure head_measure) then
        kind_error span
          "superclass constraint of trait '%s' is expanding (measure (%d, %d) exceeds \
           contract head measure (%d, %d))"
          trait.name (fst measure) (snd measure) (fst head_measure) (snd head_measure)
    )
    trait.supers

(* ------------------------------------------------------------------ *)
(* Default-method dependency graph                                     *)
(* ------------------------------------------------------------------ *)

let rec pattern_binders bound (pattern : C.pattern) =
  match pattern.C.node with
  | C.P_var name -> SSet.add (text name) bound
  | C.P_con (_, patterns) | C.P_tuple patterns ->
      List.fold_left pattern_binders bound patterns
  | C.P_variant (_, inner) -> Option.fold ~none:bound ~some:(pattern_binders bound) inner
  | C.P_variant_peel (_, inner) | C.P_annot (inner, _) -> pattern_binders bound inner
  | C.P_record fields ->
      List.fold_left
        (fun bound (_, pattern) -> pattern_binders bound pattern)
        bound fields
  | C.P_row_record (fields, tail) ->
      let bound =
        List.fold_left
          (fun bound (_, pattern) -> pattern_binders bound pattern)
          bound fields
      in
      Option.fold ~none:bound ~some:(pattern_binders bound) tail
  | C.P_wild | C.P_literal _ | C.P_type _ -> bound

let member_calls member_names expr =
  let found = ref SSet.empty in
  let note_qname bound qname =
    match qname with
    | [ last ] ->
        let name = text last in
        if (not (SSet.mem name bound)) && List.mem name member_names then
          found := SSet.add name !found
    | _ -> ()
  in
  let rec go bound (expr : C.expr) =
    match expr.C.node with
    | C.E_var qname -> note_qname bound qname
    | C.E_con _ | C.E_literal _ | C.E_variant _ | C.E_type _ | C.E_row_empty -> ()
    | C.E_annot (value, _) | C.E_neg value | C.E_variant_inject (_, value) ->
        go bound value
    | C.E_select (value, _) | C.E_row_remove (value, _) -> go bound value
    | C.E_tuple values -> List.iter (go bound) values
    | C.E_record fields -> List.iter (fun (_, value) -> go bound value) fields
    | C.E_row_extend (value, fields) | C.E_row_update (value, fields) ->
        go bound value;
        List.iter (fun (_, value) -> go bound value) fields
    | C.E_apply (function_, argument) ->
        go bound function_;
        go bound argument
    | C.E_seq (first, second) ->
        go bound first;
        go bound second
    | C.E_if (condition, yes, no) ->
        go bound condition;
        go bound yes;
        go bound no
    | C.E_fun (pattern, body) -> go (pattern_binders bound pattern) body
    | C.E_match (value, arms) ->
        go bound value;
        List.iter
          (fun (arm : C.arm) -> go (pattern_binders bound arm.arm_pattern) arm.arm_body)
          arms
    | C.E_let (group, body) ->
        let extended =
          List.fold_left
            (fun bound (binding : C.binding) -> SSet.add (text binding.bind_name) bound)
            bound group.bindings
        in
        let value_bound = if group.recursive then extended else bound in
        List.iter
          (fun (binding : C.binding) -> go value_bound binding.bind_value)
          group.bindings;
        go extended body
  in
  go SSet.empty expr;
  !found

let check_default_cycle ~span trait provided =
  let remaining =
    List.filter
      (fun (member : member) ->
        member.member_has_default && not (SSet.mem member.member_name provided)
      )
      trait.members
  in
  let names = List.map (fun (member : member) -> member.member_name) remaining in
  let by_name = Hashtbl.create (max 4 (List.length remaining)) in
  List.iter
    (fun (member : member) -> Hashtbl.replace by_name member.member_name member)
    remaining;
  let status = Hashtbl.create (max 4 (List.length remaining)) in
  let rec visit path name =
    match Hashtbl.find_opt status name with
    | Some 1 ->
        type_error span "the default methods of trait '%s' form a dependency cycle: %s"
          trait.name
          (String.concat " -> " (List.rev (name :: path)))
    | Some 2 -> ()
    | _ ->
        Hashtbl.replace status name 1;
        let member = Hashtbl.find by_name name in
        List.iter
          (fun dependency ->
            if List.mem dependency names then visit (name :: path) dependency
          )
          member.member_default_dependencies;
        Hashtbl.replace status name 2
  in
  List.iter
    (fun (member : member) ->
      if not (Hashtbl.mem status member.member_name) then visit [] member.member_name
    )
    remaining

(* ------------------------------------------------------------------ *)
(* Instance-head unification (global overlap / FD exclusion)           *)
(* ------------------------------------------------------------------ *)

(* [Kind.instance_signature] records every free instance variable in [binders] with
   [TBound] occurrences in the head and premises.  Quantifying the head over those
   binders and instantiating it therefore yields a copy whose variables are fresh
   metavariables, without touching the recorded instance.  [Types.instantiate] creates
   each fresh variable through [fresh_from_binder], so a quantified row variable's
   [proto_lacks] (the declaration-time [lacks_given] set) carries into the probe and the
   Gaster–Jones rigid-row guards see it. *)
let freshened_head (instance : instance_info) =
  Types.instantiate ~level:0 (Types.TForall (instance.binders, instance.head))

(* The real unifier includes Leijen row rewriting and alpha-renaming of [TForall], so
   instance overlap is decided by the same relation the rest of the checker uses.  The
   outer snapshot makes the probe transactional even though [Unify.unify] itself commits
   on success. *)
let with_trail f =
  let snapshot = Types.Trail.snapshot () in
  Fun.protect ~finally:(fun () -> Types.Trail.rollback snapshot) f

let instances_unifiable left right =
  match
    with_trail (fun () -> Unify.unify (freshened_head left) (freshened_head right))
  with
  | Ok () -> true
  | Error _ -> false

let instance_trait_stamp (instance : instance_info) =
  match Types.spine instance.head with TCon info, _ -> Some info.stamp | _ -> None

let instance_arguments (instance : instance_info) =
  match Types.spine instance.head with TCon _, arguments -> arguments | _ -> []

let arguments_of_type t =
  match Types.spine t with TCon _, arguments -> arguments | _ -> []

let fd_deciding_unifiable left right (determinants, _) =
  let left_arguments = positions (arguments_of_type (freshened_head left)) determinants in
  let right_arguments =
    positions (arguments_of_type (freshened_head right)) determinants
  in
  if List.length left_arguments <> List.length right_arguments then false
  else
    with_trail (fun () ->
        List.for_all2
          (fun left right ->
            match Unify.unify left right with Ok () -> true | Error _ -> false
          )
          left_arguments right_arguments
    )

(* ------------------------------------------------------------------ *)
(* Program analysis                                                    *)
(* ------------------------------------------------------------------ *)

let find_declaration types name =
  List.find_opt
    (fun (declaration : Kind.declaration) -> String.equal declaration.name name)
    types

let nominal_of_declaration ~env types span name =
  let entry =
    match find_declaration types name with
    | Some declaration -> Some declaration.Kind.entry
    | None -> (
        match env.Kind.lookup_type [ name ] with Some entry -> Some entry | None -> None
      )
  in
  match entry with
  | Some (Kind.Nominal nominal) -> nominal
  | Some _ ->
      kind_error span "'%s' is declared as an alias, not as a nominal constraint" name
  | None -> kind_error span "missing type header for trait '%s'" name

let scope_of_params params =
  List.map (fun (binder : Types.binder) -> (binder.binder_name, TBound binder)) params

let collect_trait ~env ~types ~module_name (decl : C.decl)
    (visibility, supers, name, parameters, fundeps, member_declarations) =
  let trait_name = text name in
  if is_builtin_trait_name trait_name then
    kind_error decl.C.span
      "the built-in closed trait '%s' may not be redeclared or forged" trait_name;
  if parameters = [] then
    kind_error decl.C.span "trait '%s' must declare at least one parameter" trait_name;
  let nominal = nominal_of_declaration ~env types decl.C.span trait_name in
  let params = nominal.Kind.parameters in
  if List.length params <> List.length parameters then
    kind_error decl.C.span
      "trait '%s' has an inconsistent parameter header (%d declared, %d resolved)"
      trait_name (List.length parameters) (List.length params);
  if params = [] then
    kind_error decl.C.span "trait '%s' must declare at least one parameter" trait_name;
  List.iter
    (fun (binder : Types.binder) ->
      if kind_has_constraint binder.binder_kind then
        kind_error decl.C.span
          "trait parameter '%s' may not have a kind containing Constraint"
          binder.binder_name
    )
    params;
  if result_kind nominal.Kind.info.kind <> KConstraint then
    kind_error decl.C.span "trait '%s' must have result kind Constraint" trait_name;
  if List.length nominal.Kind.info.variances <> List.length params then
    kind_error decl.C.span "trait '%s' has inconsistent variance metadata" trait_name;
  List.iter
    (fun variance ->
      if variance <> Invariant then
        kind_error decl.C.span
          "trait parameters of '%s' must all be invariant in the contract constructor"
          trait_name
    )
    nominal.Kind.info.variances;
  if List.length nominal.Kind.info.roles <> List.length params then
    kind_error decl.C.span "trait '%s' has inconsistent role metadata" trait_name;
  List.iter
    (fun role ->
      if role <> Nominal then
        kind_error decl.C.span "trait parameters of '%s' must all have nominal roles"
          trait_name
    )
    nominal.Kind.info.roles;
  let scope = scope_of_params params in
  let supers =
    List.map
      (fun constraint_ ->
        let resolved = Kind.constraint_in_scope env scope constraint_ in
        ( match resolved with
        | CLacks _ ->
            kind_error constraint_.C.span
              "trait '%s' may not use a lacks constraint as a superclass" trait_name
        | _ -> ()
        );
        resolved
      )
      supers
  in
  let parameter_names =
    List.map (fun (binder : Types.binder) -> binder.binder_name) params
  in
  let index_of name =
    match list_find_index (String.equal name) parameter_names with
    | Some index -> index
    | None ->
        kind_error decl.C.span
          "function dependency mentions '%s', which is not a parameter of trait '%s'" name
          trait_name
  in
  let fundeps =
    List.map
      (fun (determinants, determined) ->
        if determinants = [] then
          kind_error decl.C.span
            "function dependency of trait '%s' has an empty determinant set" trait_name;
        if determined = [] then
          kind_error decl.C.span
            "function dependency of trait '%s' has an empty determined set" trait_name;
        ( List.map (fun symbol -> index_of (text symbol)) determinants,
          List.map (fun symbol -> index_of (text symbol)) determined
        )
      )
      fundeps
  in
  let seen = Hashtbl.create (max 4 (List.length member_declarations)) in
  let raw_members =
    List.map
      (fun (member_name, typ, default) ->
        let name = text member_name in
        if Hashtbl.mem seen name then
          kind_error typ.C.span "duplicate member '%s' in trait '%s'" name trait_name;
        Hashtbl.add seen name ();
        let signature = Kind.signature ~scope env typ in
        (name, signature, Option.is_some default, default, typ.C.span)
      )
      member_declarations
  in
  let names = List.map (fun (name, _, _, _, _) -> name) raw_members in
  let members =
    List.map
      (fun (member_name, signature, has_default, default, member_span) ->
        let dependencies =
          match default with
          | None -> []
          | Some body -> SSet.elements (member_calls names body)
        in
        ( {
            member_name;
            member_signature = signature;
            member_has_default = has_default;
            member_default_dependencies = dependencies;
            member_span;
          }
          : member
          )
      )
      raw_members
  in
  List.iter
    (fun (member : member) ->
      let binders, _, body = Types.peel member.member_signature in
      List.iter
        (fun (binder : Types.binder) ->
          if kind_has_constraint binder.binder_kind then
            kind_error member.member_span
              "quantified variable '%s' in the signature of member '%s' may not have a \
               kind containing Constraint"
              binder.binder_name member.member_name
        )
        binders;
      match Types.repr body with
      | TArrow _ -> ()
      | _ ->
          kind_error member.member_span
            "trait member '%s' must have a function type 'τ1 -> τ2' (write 'empty : Unit \
             -> a' for a constant)"
            member.member_name
    )
    members;
  ( {
      name = trait_name;
      head = nominal.Kind.info;
      params;
      supers;
      fundeps;
      members;
      span = decl.C.span;
      visibility;
      origin_module = module_name;
    }
    : trait_info
    )

let instance_trait ~env ~local_traits ~all_traits ~span name =
  let trait_name = text name in
  if is_builtin_trait_name trait_name then
    type_error span "the built-in closed trait '%s' may not be implemented" trait_name;
  match
    List.find_opt
      (fun (trait : trait_info) -> String.equal trait.name trait_name)
      local_traits
  with
  | Some trait -> trait
  | None -> (
      match env.Kind.lookup_type [ trait_name ] with
      | Some (Kind.Nominal nominal) -> (
          if is_builtin_trait_info nominal.Kind.info then
            type_error span "the built-in closed trait '%s' may not be implemented"
              nominal.Kind.info.name;
          match find_trait_by_stamp all_traits nominal.Kind.info.stamp with
          | Some trait -> trait
          | None ->
              type_error span "trait '%s' is not registered in the prior module table"
                trait_name
        )
      | Some _ -> type_error span "'%s' does not name a constraint contract" trait_name
      | None -> type_error span "unknown trait '%s'" trait_name
    )

let head_type_of_instance span name arguments =
  List.fold_left
    (fun head argument -> C.at span (C.T_app (head, argument)))
    (C.at span (C.T_con [ name ]))
    arguments

let check_instance_premises ~traits ~span (instance : instance_info) =
  let head_vars = vars_of_type instance.head in
  let head_counts = counts_of_type instance.head in
  let head_measure = measure_constraint_head instance.head in
  let atoms = List.concat_map expand_constraint instance.premises in
  List.iter
    (fun constraint_ ->
      match constraint_ with
      | CForall (binders, premises, head) ->
          check_quantified_constraint ~traits ~span ~binders ~premises ~head
      | _ -> ()
    )
    instance.premises;
  List.iter
    (fun (premise : premise) ->
      let free = premise_free_vars premise in
      if VarSet.is_empty free then
        type_error span
          "instance premise '%s' is a ground constraint unrelated to the instance head"
          (show_shape premise.premise_shape);
      if not (VarSet.subset free head_vars) then
        type_error span
          "instance premise introduces a type variable that is not determined by the \
           instance head";
      let counts = counts_of_shape premise.premise_shape in
      Hashtbl.iter
        (fun key count ->
          if VarSet.mem key free then begin
            let head_count = count_of head_counts key in
            if count > head_count then
              type_error span
                "instance premise uses a type variable more often than the instance head \
                 does (%d > %d)"
                count head_count
          end
        )
        counts;
      if not (measure_lt premise.premise_measure head_measure) then
        type_error span
          "instance premise does not satisfy the Paterson condition (measure (%d, %d) is \
           not strictly below the head measure (%d, %d))"
          (fst premise.premise_measure) (snd premise.premise_measure) (fst head_measure)
          (snd head_measure)
    )
    atoms;
  atoms

let check_minimal_visibility ~span (trait : trait_info) (instance : instance_info) =
  if trait.visibility <> C.Private then begin
    let check_info (info : Types.tcon_info) =
      if info.visibility = C.Private then
        type_error span
          "the instance head exposes private type '%s' under a public contract" info.name
    in
    let rec check_type t =
      match Types.repr t with
      | TCon info -> check_info info
      | TApp (head, argument) ->
          check_type head;
          check_type argument
      | TArrow (domain, codomain) ->
          check_type domain;
          check_type codomain
      | TTuple elements -> List.iter check_type elements
      | TForall (_, body) -> check_type body
      | TQual (constraints, body) ->
          List.iter (Types.iter_constraint_types check_type) constraints;
          check_type body
      | TRow_extend (_, field, rest) ->
          check_type field;
          check_type rest
      | TTraits_extend (member, rest) ->
          check_type member;
          check_type rest
      | TVar _ | TBound _ | TSkolem _ | TRow_empty | TTraits_empty -> ()
    in
    List.iter check_type (instance_arguments instance)
  end

let check_orphan ~is_root ~module_name ~span (trait : trait_info)
    (instance : instance_info) =
  if not is_root then begin
    let owns_trait = String.equal trait.origin_module module_name in
    let owns_argument =
      List.exists
        (fun argument ->
          match Types.spine argument with
          | TCon info, _ -> String.equal info.origin_module module_name
          | _ -> false
        )
        (instance_arguments instance)
    in
    if (not owns_trait) && not owns_argument then
      type_error span
        "orphan instance: module '%s' owns neither the contract '%s' nor a top-level \
         type constructor in the instance head"
        module_name trait.name
  end

let check_member_coverage ~span (trait : trait_info) (instance : instance_info) =
  let members = trait.members in
  let member_names = List.map (fun (member : member) -> member.member_name) members in
  let provided = Hashtbl.create (max 4 (List.length instance.member_names)) in
  List.iter
    (fun name ->
      if not (List.mem name member_names) then
        type_error span "instance defines '%s', which is not a member of trait '%s'" name
          trait.name;
      if Hashtbl.mem provided name then
        type_error span "instance defines member '%s' more than once" name;
      Hashtbl.add provided name ()
    )
    instance.member_names;
  List.iter
    (fun (member : member) ->
      if (not member.member_has_default) && not (Hashtbl.mem provided member.member_name)
      then
        type_error span "instance for trait '%s' is missing required member '%s'"
          trait.name member.member_name
    )
    members;
  check_default_cycle ~span trait (SSet.of_list instance.member_names)

let check_coverage ~traits ~span (trait : trait_info) (instance : instance_info) premises
    =
  let arguments = instance_arguments instance in
  List.iter
    (fun (determinants, determined) ->
      let start = vars_of_positions arguments determinants in
      let closure = fd_closure ~traits ~premises start in
      let required = vars_of_positions arguments determined in
      if not (VarSet.subset required closure) then
        type_error span
          "instance does not satisfy the Liberal Coverage condition for functional \
           dependency %s -> %s of trait '%s'"
          (String.concat ","
             (List.map
                (fun index -> (List.nth trait.params index).binder_name)
                determinants
             )
          )
          (String.concat ","
             (List.map (fun index -> (List.nth trait.params index).binder_name) determined)
          )
          trait.name
    )
    trait.fundeps

let check_global_coherence ~span (trait : trait_info) (instance : instance_info) existing
    =
  List.iter
    (fun (other : instance_info) ->
      match (instance_trait_stamp instance, instance_trait_stamp other) with
      | Some left, Some right when left = right ->
          if instances_unifiable instance other then
            type_error span
              "instance overlaps an existing global instance for the same contract (%s \
               vs %s)"
              (Types.show instance.head) (Types.show other.head);
          List.iter
            (fun ((_, _) as fundep) ->
              if fd_deciding_unifiable instance other fundep then
                type_error span
                  "instance determining arguments overlap an existing global instance \
                   for the same functional dependency"
            )
            trait.fundeps
      | _ -> ()
    )
    existing

let check_instance ~env ~is_root ~module_name ~local_traits ~all_traits ~prior_instances
    ~accepted (decl : C.decl)
    (visibility, premises_ast, name, arguments, member_declarations) =
  if visibility = C.Public_opaque then
    type_error decl.C.span
      "an instance may not be declared 'pub opaque'; instances are always global";
  let trait = instance_trait ~env ~local_traits ~all_traits ~span:decl.C.span name in
  if List.length arguments <> List.length trait.params then
    type_error decl.C.span "instance for trait '%s' expects %d argument(s), but got %d"
      trait.name (List.length trait.params) (List.length arguments);
  let head_type = head_type_of_instance decl.C.span name arguments in
  let binders, premises, head =
    Kind.instance_signature env ~span:decl.C.span head_type premises_ast
  in
  ( match Types.spine head with
  | TCon info, head_arguments
    when info.stamp = trait.head.stamp
         && List.length head_arguments = List.length trait.params ->
      ()
  | _ ->
      type_error decl.C.span "resolved instance head does not match contract '%s'"
        trait.name
  );
  let member_names =
    List.map (fun (member_name, _) -> text member_name) member_declarations
  in
  let instance : instance_info =
    {
      head;
      binders;
      premises;
      span = decl.C.span;
      origin_module = module_name;
      trait_name = trait.name;
      member_names;
      visibility;
    }
  in
  let atoms = check_instance_premises ~traits:all_traits ~span:decl.C.span instance in
  check_minimal_visibility ~span:decl.C.span trait instance;
  check_orphan ~is_root ~module_name ~span:decl.C.span trait instance;
  check_member_coverage ~span:decl.C.span trait instance;
  check_coverage ~traits:all_traits ~span:decl.C.span trait instance atoms;
  check_global_coherence ~span:decl.C.span trait instance (!accepted @ prior_instances);
  accepted := instance :: !accepted;
  instance

let check ~env ~types ~is_root ~prior_traits ~prior_instances ~module_name program =
  let trait_declarations =
    List.filter_map
      (fun (decl : C.decl) ->
        match decl.C.node with
        | C.D_trait (visibility, supers, name, parameters, fundeps, members) ->
            Some (decl, (visibility, supers, name, parameters, fundeps, members))
        | _ -> None
      )
      program
  in
  let seen_traits = Hashtbl.create (max 4 (List.length trait_declarations)) in
  List.iter
    (fun (decl, (_, _, name, _, _, _)) ->
      let name = text name in
      if Hashtbl.mem seen_traits name then
        kind_error decl.C.span "duplicate trait declaration '%s'" name;
      Hashtbl.add seen_traits name ()
    )
    trait_declarations;
  let local_traits =
    List.map
      (fun (decl, detail) -> collect_trait ~env ~types ~module_name decl detail)
      trait_declarations
  in
  let all_traits = prior_traits @ local_traits in
  List.iter
    (fun (trait : trait_info) ->
      List.iter
        (fun (member : member) ->
          validate_signature ~traits:all_traits member.member_span member.member_signature
        )
        trait.members;
      check_superclasses ~traits:all_traits ~span:trait.span trait;
      check_superclass_cycle ~traits:all_traits ~span:trait.span trait
    )
    local_traits;
  let accepted = ref [] in
  let local_instances =
    List.filter_map
      (fun (decl : C.decl) ->
        match decl.C.node with
        | C.D_impl (visibility, premises, name, arguments, members) ->
            Some
              (check_instance ~env ~is_root ~module_name ~local_traits ~all_traits
                 ~prior_instances ~accepted decl
                 (visibility, premises, name, arguments, members)
              )
        | _ -> None
      )
      program
  in
  (local_traits, local_instances)

(* ------------------------------------------------------------------ *)
(* Generated instances (newtype deriving)                              *)
(* ------------------------------------------------------------------ *)

(** Validate an instance synthesized by [Deriving.generate] with the same Phase 2a
    premises/coherence contract applied to an explicit [D_impl]. The driver supplies the
    already-accepted local instances and the prior-module table in [existing]; this
    function does not mutate any global registry. *)
let validate_generated_instance ~traits ~is_root ~module_name ~(trait : trait_info)
    ~existing (instance : instance_info) =
  ( match Types.spine instance.head with
  | TCon info, arguments
    when info.stamp = trait.head.stamp && List.length arguments = List.length trait.params
    ->
      ()
  | _ ->
      type_error instance.span "generated instance head does not match contract '%s'"
        trait.name
  );
  let atoms = check_instance_premises ~traits ~span:instance.span instance in
  check_minimal_visibility ~span:instance.span trait instance;
  check_orphan ~is_root ~module_name ~span:instance.span trait instance;
  check_member_coverage ~span:instance.span trait instance;
  check_coverage ~traits ~span:instance.span trait instance atoms;
  check_global_coherence ~span:instance.span trait instance existing;
  instance
