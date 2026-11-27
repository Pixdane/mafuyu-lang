(** Compile-time [Persist] proof and opaque-representation validation.

    [Persist] is a zero-runtime-slot property: its proof never constructs a dictionary, so
    this module only decides whether the static structure of a type is a finite
    first-order value that can be rebuilt after a hot update. The decision procedure is
    pure: every speculative unification used for GADT index feasibility runs inside a
    local {!Types.Trail} snapshot that is always rolled back.

    A ground use site is checked against the constructor classes visible at those indices.
    A non-ground use site cannot use an index clash as a reachability proof (a rigid [n]
    can still be [Zero]), so it falls back to the declaration-level coinductive rule of
    §7.2.2: assume the type's own runtime parameters persist and require every constructor
    payload to persist. *)
type result = Proved | Blocked | Refuted of string

open Types

let is_core = Types.is_core
let refute fmt = Printf.ksprintf (fun message -> Refuted message) fmt

(* A hard refutation dominates a blocked obligation: if any part is definitely not
   persistable the whole type is not persistable, regardless of unresolved
   metavariables elsewhere. *)
let combine results =
  match List.find_opt (function Refuted _ -> true | _ -> false) results with
  | Some refuted -> refuted
  | None ->
      if List.exists (function Blocked -> true | _ -> false) results then Blocked
      else Proved

(* ------------------------------------------------------------------ *)
(* Assumptions                                                         *)
(* ------------------------------------------------------------------ *)

type assumptions = { types : Types.t list; rows : Types.t list }
(** Local persistence facts. [types] holds types known to satisfy [Persist]; [rows] holds
    [Row RType] values all of whose fields are known to satisfy it (the zero-slot reading
    of [RowFields Persist r]). *)

let empty_assumptions = { types = []; rows = [] }

let assumed_type assumptions candidate =
  List.exists (fun assumption -> Types.equal assumption candidate) assumptions.types

let assumed_row assumptions candidate =
  List.exists (fun assumption -> Types.equal assumption candidate) assumptions.rows

let with_types assumptions extra = { assumptions with types = extra @ assumptions.types }
let with_rows assumptions extra = { assumptions with rows = extra @ assumptions.rows }
let is_persist_head info = is_core "Persist" info

let assumptions_of_givens givens =
  let types = ref [] and rows = ref [] in
  let add_predicate predicate =
    match Types.spine predicate with
    | TCon head, [ argument ] when is_persist_head head -> types := argument :: !types
    | TCon head, [ predicate; row ] when is_core "RowFields" head -> (
        match Types.spine predicate with
        | TCon row_head, [] when is_core "Persist" row_head -> rows := row :: !rows
        | _ -> ()
      )
    | _ -> ()
  in
  let add = function
    | CPred predicate -> add_predicate predicate
    | CRowFields (predicate, row) -> (
        match Types.spine predicate with
        | TCon head, [] when is_core "Persist" head -> rows := row :: !rows
        | _ -> ()
      )
    | CLacks _ | CForall _ -> ()
  in
  List.iter add givens;
  { types = List.rev !types; rows = List.rev !rows }

(* ------------------------------------------------------------------ *)
(* Structural helpers                                                  *)
(* ------------------------------------------------------------------ *)

let split_arrows t =
  let rec go acc t =
    match Types.repr t with
    | TArrow (argument, rest) -> go (argument :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  go [] t

(** Record fields are stored as getter schemes [T params -> field]; the persistable shape
    is the getter codomain. *)
let record_field_type scheme =
  let _binders, _premises, body = Types.peel scheme in
  match Types.repr body with TArrow (_, field) -> Some field | _ -> None

let parameter_mapping binders arguments =
  let rec go acc binders arguments =
    match (binders, arguments) with
    | binder :: binders, argument :: arguments ->
        go ((binder.binder_id, argument) :: acc) binders arguments
    | _ -> List.rev acc
  in
  go [] binders arguments

(** Parameters assumed persistable while validating a declaration: [Type] parameters
    directly, [Row RType] parameters field-by-field. *)
let parameter_assumptions binders =
  List.fold_left
    (fun assumptions binder ->
      if Types.equal_kind binder.binder_kind KType then
        with_types assumptions [ Types.TBound binder ]
      else if Types.equal_kind binder.binder_kind KRow then
        with_rows assumptions [ Types.TBound binder ]
      else assumptions
    )
    empty_assumptions binders

let rec runtime_relevant_kind = function
  | KType | KRow -> true
  | KArrow (_, result) -> runtime_relevant_kind result
  | KConstraint | KTraits | KUser _ -> false

let rec is_ground t =
  match Types.repr t with
  | TVar _ | TBound _ | TSkolem _ | TForall _ | TQual _ -> false
  | TCon _ | TRow_empty | TTraits_empty -> true
  | TApp (f, x) | TArrow (f, x) -> is_ground f && is_ground x
  | TTuple elements -> List.for_all is_ground elements
  | TRow_extend (_, field, rest) -> is_ground field && is_ground rest
  | TTraits_extend (protocol, rest) -> is_ground protocol && is_ground rest

(* ------------------------------------------------------------------ *)
(* Occurrence checks                                                   *)
(* ------------------------------------------------------------------ *)

let rec occurs_binder id t =
  match Types.repr t with
  | TVar _ | TCon _ | TRow_empty -> false
  | TBound binder -> binder.binder_id = id
  | TSkolem (binder, _) -> binder.binder_id = id
  | TApp (f, x) | TArrow (f, x) -> occurs_binder id f || occurs_binder id x
  | TTuple elements -> List.exists (occurs_binder id) elements
  | TForall (binders, body) ->
      (not (List.exists (fun binder -> binder.binder_id = id) binders))
      && occurs_binder id body
  | TQual (constraints, body) ->
      List.exists (Types.exists_constraint_type (occurs_binder id)) constraints
      || occurs_binder id body
  | TRow_extend (_, field, rest) -> occurs_binder id field || occurs_binder id rest
  | TTraits_empty -> false
  | TTraits_extend (protocol, rest) -> occurs_binder id protocol || occurs_binder id rest

let is_bare_type_variable t =
  match Types.repr t with
  | TVar tv -> Types.equal_kind tv.kind KType
  | TSkolem (binder, _) -> Types.equal_kind binder.binder_kind KType
  | TBound binder -> Types.equal_kind binder.binder_kind KType
  | _ -> false

let exact_binder binder t =
  match Types.repr t with
  | TBound candidate -> candidate.binder_id = binder.binder_id
  | TSkolem (candidate, _) -> candidate.binder_id = binder.binder_id
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Recursion keys                                                      *)
(* ------------------------------------------------------------------ *)

type visit_key = Exact of int * Types.t list | Family of int * Types.t list

let same_arguments left right =
  List.length left = List.length right && List.for_all2 Types.equal left right

let same_visit_key left right =
  match (left, right) with
  | Exact (left_stamp, left_args), Exact (right_stamp, right_args)
  | Family (left_stamp, left_args), Family (right_stamp, right_args) ->
      left_stamp = right_stamp && same_arguments left_args right_args
  | _ -> false

(** [Exact] distinguishes ground index classes; [Family] keeps only parameters that can
    influence runtime data, because the family rule checks every constructor. *)
let visit_key mode nominal arguments =
  let selected =
    match mode with
    | `Exact -> arguments
    | `Family ->
        List.filter_map
          (fun (parameter, argument) ->
            if runtime_relevant_kind parameter.binder_kind then Some argument else None
          )
          (List.combine nominal.Kind.parameters arguments)
  in
  let frozen = List.map Types.freeze selected in
  match mode with
  | `Exact -> Exact (nominal.Kind.info.stamp, frozen)
  | `Family -> Family (nominal.Kind.info.stamp, frozen)

(* ------------------------------------------------------------------ *)
(* Core proof                                                          *)
(* ------------------------------------------------------------------ *)

type context = { current_module : string; lookup_nominal : int -> Kind.nominal option }

let fuel_limit = 512

let primitive info arguments =
  if
    is_core "Unit" info || is_core "Bool" info || is_core "Int" info
    || is_core "Float" info || is_core "String" info || is_core "TypeId" info
  then Some (arguments = [])
  else None

let rec prove_type context assumptions ~visiting ~fuel t =
  let t = Types.repr t in
  if assumed_type assumptions t then Proved
  else
    match t with
    | TForall _ | TQual _ ->
        refute "polymorphic type '%s' is not persistable" (Types.show t)
    | TArrow _ -> refute "function type is not persistable"
    | TTuple elements ->
        combine (List.map (prove_type context assumptions ~visiting ~fuel) elements)
    | TCon info -> prove_application context assumptions ~visiting ~fuel info [] t
    | TApp _ -> (
        let head, arguments = Types.spine t in
        match Types.repr head with
        | TCon info ->
            prove_application context assumptions ~visiting ~fuel info arguments t
        | TVar tv ->
            if Types.equal_kind tv.kind KType then Blocked
            else
              refute "cannot prove Persist for the higher-kinded metavariable '%s'"
                (Types.show head)
        | TSkolem (binder, _) | TBound binder ->
            refute "type variable '%s' is not known to be persistable" binder.binder_name
        | TArrow _ -> refute "function type is not persistable"
        | _ -> refute "cannot prove Persist for type application '%s'" (Types.show t)
      )
    | TVar tv ->
        if Types.equal_kind tv.kind KType then Blocked
        else if Types.equal_kind tv.kind KRow then
          prove_row context assumptions ~visiting ~fuel t
        else
          refute "cannot prove Persist for metavariable '%s' of kind %s" (Types.show t)
            (Types.show_kind tv.kind)
    | TSkolem (binder, _) | TBound binder ->
        if Types.equal_kind binder.binder_kind KType then
          refute "type variable '%s' is not known to be persistable" binder.binder_name
        else refute "variable '%s' is not a first-order value type" binder.binder_name
    | TRow_empty -> Proved
    | TRow_extend _ -> prove_row context assumptions ~visiting ~fuel t
    | TTraits_empty | TTraits_extend _ ->
        refute "protocol row is not a persistable value type"

and prove_row context assumptions ~visiting ~fuel row =
  let row = Types.repr row in
  if assumed_row assumptions row then Proved
  else
    match row with
    | TRow_empty -> Proved
    | TRow_extend (_, field, rest) ->
        combine
          [
            prove_type context assumptions ~visiting ~fuel field;
            prove_row context assumptions ~visiting ~fuel rest;
          ]
    | TVar tv ->
        if Types.equal_kind tv.kind KRow then Blocked
        else
          refute "row variable '%s' is not known to satisfy RowFields Persist"
            (Types.show row)
    | TSkolem (binder, _) | TBound binder ->
        refute "row variable '%s' is not known to satisfy RowFields Persist"
          binder.binder_name
    | TTraits_empty | TTraits_extend _ -> refute "protocol row is not a field row"
    | TCon _ | TApp _ | TArrow _ | TTuple _ | TForall _ | TQual _ ->
        refute "cannot prove RowFields Persist for '%s'" (Types.show row)

and prove_application context assumptions ~visiting ~fuel info arguments target =
  match primitive info arguments with
  | Some true -> Proved
  | Some false -> refute "primitive type '%s' expects no arguments" info.name
  | None -> (
      if is_core "Any" info then
        match arguments with
        | [ _row ] ->
            (* [pack] statically requires [Persist a]; an [Any] value can therefore
               only contain a persistable payload. *)
            Proved
        | _ -> refute "type 'Any' must be applied to exactly one protocol row"
      else if is_core "Rec" info || is_core "Variant" info then
        match arguments with
        | [ row ] -> prove_row context assumptions ~visiting ~fuel row
        | _ -> refute "type '%s' must be applied to exactly one field row" info.name
      else if is_core "Ref" info then
        refute "mutable reference type 'Ref' is not persistable"
      else if is_core "Array" info then
        refute "mutable array type 'Array' is not persistable"
      else if String.equal info.name "->" then refute "function type is not persistable"
      else if is_core "Set" info then
        match arguments with
        | [ element ] -> prove_type context assumptions ~visiting ~fuel element
        | _ -> refute "type 'Set' must be applied to exactly one argument"
      else if is_core "Map" info then
        match arguments with
        | [ key; value ] ->
            combine
              [
                prove_type context assumptions ~visiting ~fuel key;
                prove_type context assumptions ~visiting ~fuel value;
              ]
        | _ -> refute "type 'Map' must be applied to exactly two arguments"
      else
        match context.lookup_nominal info.stamp with
        | None -> refute "type '%s' has no checked nominal declaration" info.name
        | Some nominal ->
            prove_nominal context assumptions ~visiting ~fuel nominal arguments target
    )

and prove_nominal context assumptions ~visiting ~fuel nominal arguments target =
  let parameter_count = List.length nominal.Kind.parameters in
  if List.length arguments <> parameter_count then
    refute "type '%s' is not fully applied (%d of %d arguments)" nominal.Kind.info.name
      (List.length arguments) parameter_count
  else
    (* Opaque capability is a property of the declaration, independent of the
       instantiation, so a missing capability is a deterministic refutation even
       when a type argument is still undecided. *)
    let capability =
      if nominal.Kind.info.visibility <> Core_ast.Public_opaque then
        if nominal.Kind.layout = Kind.Abstract then
          match nominal.Kind.persistable with
          | Some true -> `Validated
          | Some false ->
              `Refuted
                (refute "abstract type '%s' is not persistable" nominal.Kind.info.name)
          | None ->
              if
                nominal.Kind.persist_marker
                && String.equal nominal.Kind.info.origin_module "Core"
              then `Validated
              else `Structural
        else `Structural
      else
        match nominal.Kind.persistable with
        | Some true -> `Validated
        | Some false ->
            `Refuted (refute "opaque type '%s' is not persistable" nominal.Kind.info.name)
        | None ->
            if String.equal nominal.Kind.info.origin_module context.current_module then
              if nominal.Kind.persist_marker then `Local_representation
              else
                `Refuted
                  (refute "opaque type '%s' does not declare 'deriving (Persist)'"
                     nominal.Kind.info.name
                  )
            else
              `Refuted
                (refute
                   "opaque type '%s' is not exported with a validated Persist capability"
                   nominal.Kind.info.name
                )
    in
    match capability with
    | `Refuted refuted -> refuted
    | `Validated | `Local_representation | `Structural -> (
        (* Use sites conservatively require every runtime-relevant parameter to
           persist.  Higher-kinded parameters cannot be constrained by [Persist]; a
           declaration that needs them in a payload fails representation validation
           instead. *)
        let argument_results =
          List.filter_map
            (fun (parameter, argument) ->
              if Types.equal_kind parameter.binder_kind KType then
                Some (prove_type context assumptions ~visiting ~fuel argument)
              else if Types.equal_kind parameter.binder_kind KRow then
                Some (prove_row context assumptions ~visiting ~fuel argument)
              else None
            )
            (List.combine nominal.Kind.parameters arguments)
        in
        match combine argument_results with
        | Refuted _ as refuted -> refuted
        | Blocked -> Blocked
        | Proved -> (
            match capability with
            | `Refuted refuted -> refuted
            | `Validated -> Proved
            | `Local_representation ->
                validate_nominal_representation context ~visiting ~fuel nominal
            | `Structural ->
                if is_ground target then
                  let key = visit_key `Exact nominal arguments in
                  if List.exists (same_visit_key key) visiting then Proved
                  else if fuel <= 0 then
                    refute
                      "recursive expansion of '%s' does not converge; cannot prove \
                       Persist"
                      nominal.Kind.info.name
                  else
                    prove_nominal_body context ~validation:false assumptions
                      ~visiting:(key :: visiting) ~fuel:(fuel - 1) nominal arguments
                      ~target:(Some target)
                else
                  (* Described by runtime-relevant arguments whose persistence has
                     already been established above.  An undecided higher-kinded
                     constructor cannot be checked by [Persist], so wait for it. *)
                  let unchecked_runtime_unground =
                    List.exists
                      (fun (parameter, argument) ->
                        runtime_relevant_kind parameter.binder_kind
                        && (not (Types.equal_kind parameter.binder_kind KType))
                        && (not (Types.equal_kind parameter.binder_kind KRow))
                        && not (is_ground argument)
                      )
                      (List.combine nominal.Kind.parameters arguments)
                  in
                  if unchecked_runtime_unground then Blocked
                  else
                    (* Rigid or undecided indices: use the declaration-level family
                       rule, which checks every constructor for every index. *)
                    validate_nominal_representation context ~visiting ~fuel nominal
          )
      )

and prove_nominal_body context ~validation assumptions ~visiting ~fuel nominal arguments
    ~target =
  let mapping = parameter_mapping nominal.Kind.parameters arguments in
  let assumptions =
    if validation then
      let extra = parameter_assumptions nominal.Kind.parameters in
      { types = extra.types @ assumptions.types; rows = extra.rows @ assumptions.rows }
    else assumptions
  in
  match nominal.Kind.layout with
  | Kind.Abstract ->
      if is_core "Set" nominal.Kind.info || is_core "Map" nominal.Kind.info then Proved
      else if
        validation && nominal.Kind.persist_marker
        && String.equal nominal.Kind.info.origin_module "Core"
      then Proved
      else
        refute "abstract type '%s' has no inspectable persistable representation"
          nominal.Kind.info.name
  | Kind.Newtype -> (
      match nominal.Kind.newtype_rhs with
      | Some (binders, payload) ->
          let payload_mapping = parameter_mapping binders arguments in
          prove_type context assumptions ~visiting ~fuel
            (Types.subst payload_mapping payload)
      | None ->
          refute "newtype '%s' has no recorded representation" nominal.Kind.info.name
    )
  | Kind.Record ->
      combine
        (List.map
           (fun (_name, scheme) ->
             match record_field_type scheme with
             | None ->
                 refute "record field of '%s' has no field type" nominal.Kind.info.name
             | Some field ->
                 prove_type context assumptions ~visiting ~fuel (Types.subst mapping field)
           )
           nominal.Kind.fields
        )
  | Kind.Sum ->
      combine
        (List.map
           (fun (name, constructor) ->
             check_constructor context ~validation assumptions ~visiting ~fuel ~target
               nominal arguments name constructor
           )
           nominal.Kind.constructors
        )

and check_constructor context ~validation assumptions ~visiting ~fuel ~target nominal
    arguments name (constructor : Kind.constructor) =
  let binders, premises, body = Types.peel constructor.scheme in
  let parameter_ids = List.map (fun binder -> binder.binder_id) nominal.Kind.parameters in
  let parameter_index binder =
    let rec find index = function
      | [] -> None
      | candidate :: rest ->
          if candidate.binder_id = binder.binder_id then Some index
          else find (index + 1) rest
    in
    find 0 nominal.Kind.parameters
  in
  let parameter_mapping =
    List.filter_map
      (fun binder ->
        match parameter_index binder with
        | Some index -> Some (binder.binder_id, List.nth arguments index)
        | None -> None
      )
      binders
  in
  let body = Types.subst parameter_mapping body in
  let payloads, result = split_arrows body in
  let explicit =
    List.filter (fun binder -> not (List.mem binder.binder_id parameter_ids)) binders
  in
  let indexed, existential =
    List.partition (fun binder -> occurs_binder binder.binder_id result) explicit
  in
  let explicit_mapping =
    List.map
      (fun binder ->
        let instantiate =
          if validation then Types.skolem_from_binder ~level:0 binder
          else if
            List.exists (fun candidate -> candidate.binder_id = binder.binder_id) indexed
          then Types.fresh_from_binder ~level:0 binder
          else Types.skolem_from_binder ~level:0 binder
        in
        (binder.binder_id, instantiate)
      )
      explicit
  in
  let mapping = parameter_mapping @ explicit_mapping in
  let payloads = List.map (Types.subst mapping) payloads in
  let result = Types.subst mapping result in
  let feasibility =
    match target with
    | None -> `Feasible
    | Some target -> (
        (* [target] is ground here: only ground applications use per-index
           constructor filtering. *)
        match Unify.unify result target with
        | Ok () -> `Feasible
        | Error (Unify.Clash _) -> `Infeasible
        | Error Unify.Blocked -> `Unknown
      )
  in
  match feasibility with
  | `Infeasible -> Proved
  | `Unknown -> Blocked
  | `Feasible -> (
      let extra_types = ref [] in
      let type_rep_variables = ref [] in
      let premise_error = ref None in
      let reject constraint_ =
        premise_error :=
          Some
            (refute
               "GADT constructor '%s' has premise '%s'; persistable GADT premises may \
                only be TypeRep and Persist of a bare type variable"
               name
               (Types.show_constraint constraint_)
            )
      in
      List.iter
        (fun constraint_ ->
          match constraint_ with
          | CPred predicate -> (
              match Types.spine predicate with
              | TCon head, arguments when is_core "TypeRep" head ->
                  type_rep_variables := arguments @ !type_rep_variables
              | TCon head, [ argument ] when is_persist_head head ->
                  if is_bare_type_variable argument then
                    extra_types := Types.subst mapping argument :: !extra_types
                  else
                    premise_error :=
                      Some
                        (refute
                           "GADT constructor '%s' has the non-atomic Persist premise \
                            '%s'; only Persist of a bare type variable is persistable"
                           name
                           (Types.show_constraint constraint_)
                        )
              | _ -> reject constraint_
            )
          | CLacks _ | CRowFields _ | CForall _ -> reject constraint_
        )
        premises;
      match !premise_error with
      | Some error -> error
      | None -> (
          let type_rep_for binder =
            List.exists (exact_binder binder) !type_rep_variables
          in
          let persist_premise_for binder =
            List.exists
              (fun constraint_ ->
                match constraint_ with
                | CPred predicate -> (
                    match Types.spine predicate with
                    | TCon head, [ argument ] when is_persist_head head ->
                        exact_binder binder argument
                    | _ -> false
                  )
                | CLacks _ | CRowFields _ | CForall _ -> false
              )
              premises
          in
          let missing_type_rep =
            List.find_opt (fun binder -> not (type_rep_for binder)) existential
          in
          let missing_persist =
            List.find_opt
              (fun binder ->
                Types.equal_kind binder.binder_kind KType
                && List.exists (occurs_binder binder.binder_id) payloads
                && not (persist_premise_for binder)
              )
              existential
          in
          match (missing_type_rep, missing_persist) with
          | Some binder, _ ->
              refute
                "existential type variable '%s' of constructor '%s' lacks a TypeRep \
                 premise"
                binder.binder_name name
          | None, Some binder ->
              refute
                "existential type variable '%s' of constructor '%s' occurs in a payload \
                 but lacks a Persist premise"
                binder.binder_name name
          | None, None ->
              let local =
                if validation then (
                  let indexed_types = ref [] and indexed_rows = ref [] in
                  List.iter
                    (fun binder ->
                      let instantiated = List.assoc binder.binder_id mapping in
                      if Types.equal_kind binder.binder_kind KType then
                        indexed_types := instantiated :: !indexed_types
                      else if Types.equal_kind binder.binder_kind KRow then
                        indexed_rows := instantiated :: !indexed_rows
                    )
                    indexed;
                  {
                    types =
                      List.rev !extra_types @ List.rev !indexed_types @ assumptions.types;
                    rows = List.rev !indexed_rows @ assumptions.rows;
                  }
                )
                else with_types assumptions (List.rev !extra_types)
              in
              combine (List.map (prove_type context local ~visiting ~fuel) payloads)
        )
    )

and validate_nominal_representation context ~visiting ~fuel nominal =
  let arguments = List.map (fun binder -> Types.TBound binder) nominal.Kind.parameters in
  let key = visit_key `Family nominal arguments in
  if List.exists (same_visit_key key) visiting then Proved
  else if fuel <= 0 then
    refute "recursive expansion of '%s' does not converge; cannot prove Persist"
      nominal.Kind.info.name
  else
    prove_nominal_body context ~validation:true empty_assumptions
      ~visiting:(key :: visiting) ~fuel:(fuel - 1) nominal arguments ~target:None

(* ------------------------------------------------------------------ *)
(* Public entry points                                                 *)
(* ------------------------------------------------------------------ *)

let with_snapshot f =
  let snapshot = Types.Trail.snapshot () in
  let outcome = try Ok (f ()) with raised -> Error raised in
  Types.Trail.rollback snapshot;
  match outcome with Ok result -> result | Error raised -> raise raised

let prove ~current_module ~lookup_nominal ~givens t =
  let context = { current_module; lookup_nominal } in
  let assumptions = assumptions_of_givens givens in
  with_snapshot (fun () -> prove_type context assumptions ~visiting:[] ~fuel:fuel_limit t)

let validate_opaque ~current_module ~lookup_nominal (nominal : Kind.nominal) =
  let context = { current_module; lookup_nominal } in
  with_snapshot (fun () ->
      if is_core "Set" nominal.Kind.info || is_core "Map" nominal.Kind.info then Proved
      else if
        nominal.Kind.info.visibility = Core_ast.Public_opaque
        && not nominal.Kind.persist_marker
      then
        refute "opaque type '%s' does not declare 'deriving (Persist)'"
          nominal.Kind.info.name
      else validate_nominal_representation context ~visiting:[] ~fuel:fuel_limit nominal
  )
