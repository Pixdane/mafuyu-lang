(** Complete [newtype] deriving for the Phase 2b contract system.

    For every [newtype N p1..pm = Con Rhs deriving (P1..Pk)] this module validates the
    Generalized Newtype Deriving rules of LANGUAGE_DESIGN §2.3 and returns the generated
    instance metadata together with the bottom dictionary goal [P T_rhs].

    The module deliberately produces no runtime dictionaries: the driver lowers the
    returned pairs into GND forwarding stubs. The only external constraint machinery it
    uses is the shared one-way matcher {!Solver.match_types} (to reduce the bottom goal
    through the global instance table) and the Phase 2a [Coercible] proof search (to
    validate every derived method type).

    All failures are raised as [Trait_check.Error] so the existing driver diagnostic
    handling needs no extra exception case. *)

module C = Core_ast
open Types

let error phase span fmt =
  Printf.ksprintf
    (fun message -> raise (Trait_check.Error (Diagnostic.make phase span message)))
    fmt

let type_error span fmt = error Diagnostic.Type span fmt
let kind_error span fmt = error Diagnostic.Kind span fmt

(* ------------------------------------------------------------------ *)
(* Small helpers                                                       *)
(* ------------------------------------------------------------------ *)

let sym = Symbol.text

let is_forbidden_derived_trait name =
  List.mem name [ "TypeRep"; "Coercible"; "Impls"; "RowFields"; "Satisfies" ]

let is_persist_marker name = String.equal name "Persist"

let find_trait_by_name traits name =
  List.find_opt
    (fun (trait : Trait_check.trait_info) -> String.equal trait.name name)
    traits

let find_trait_by_stamp traits stamp =
  List.find_opt (fun (trait : Trait_check.trait_info) -> trait.head.stamp = stamp) traits

let resolve_trait ~env traits name =
  match find_trait_by_name traits name with
  | Some trait -> Some trait
  | None -> (
      match env.Kind.lookup_type [ name ] with
      | Some (Kind.Nominal nominal) -> find_trait_by_stamp traits nominal.Kind.info.stamp
      | Some (Kind.Alias _) | None -> None
    )

let split_at count items =
  let rec loop count taken rest =
    if count <= 0 then (List.rev taken, rest)
    else
      match rest with
      | [] -> (List.rev taken, [])
      | item :: rest -> loop (count - 1) (item :: taken) rest
  in
  loop count [] items

let rec arrow_arity = function
  | KArrow (_, result) -> 1 + arrow_arity result
  | KType | KConstraint | KRow | KTraits | KUser _ -> 0

let rec occurs_binder binder_id t =
  match repr t with
  | TVar _ | TCon _ | TRow_empty | TTraits_empty -> false
  | TBound binder -> binder.binder_id = binder_id
  | TSkolem (binder, _) -> binder.binder_id = binder_id
  | TApp (head, argument) ->
      occurs_binder binder_id head || occurs_binder binder_id argument
  | TArrow (domain, codomain) ->
      occurs_binder binder_id domain || occurs_binder binder_id codomain
  | TTuple elements -> List.exists (occurs_binder binder_id) elements
  | TForall (binders, body) ->
      if List.exists (fun (binder : binder) -> binder.binder_id = binder_id) binders then
        false
      else occurs_binder binder_id body
  | TQual (constraints, body) ->
      List.exists (occurs_constraint binder_id) constraints
      || occurs_binder binder_id body
  | TRow_extend (_, field, rest) ->
      occurs_binder binder_id field || occurs_binder binder_id rest
  | TTraits_extend (member, rest) ->
      occurs_binder binder_id member || occurs_binder binder_id rest

and occurs_constraint binder_id = function
  | CPred predicate -> occurs_binder binder_id predicate
  | CLacks (row, members) ->
      occurs_binder binder_id row || List.exists (occurs_binder binder_id) members
  | CForall (binders, premises, head) ->
      if List.exists (fun (binder : binder) -> binder.binder_id = binder_id) binders then
        false
      else
        List.exists (occurs_constraint binder_id) premises || occurs_binder binder_id head
  | CRowFields (predicate, row) ->
      occurs_binder binder_id predicate || occurs_binder binder_id row

let alist_equal left right =
  List.length left = List.length right
  && List.for_all2
       (fun (left_id, left_type) (right_id, right_type) ->
         left_id = right_id && Types.equal left_type right_type
       )
       left right

let equal_type_list left right =
  List.length left = List.length right
  && List.for_all2 (fun left right -> Types.equal left right) left right

let equal_constraint left right =
  match (left, right) with
  | CPred left, CPred right -> Types.equal left right
  | CRowFields (left_predicate, left_row), CRowFields (right_predicate, right_row) ->
      Types.equal left_predicate right_predicate && Types.equal left_row right_row
  | CLacks (left_row, left_members), CLacks (right_row, right_members) ->
      Types.equal left_row right_row && equal_type_list left_members right_members
  | ( CForall (left_binders, left_premises, left_head),
      CForall (right_binders, right_premises, right_head) ) ->
      Types.equal
        (TForall (left_binders, Types.qualify left_premises left_head))
        (TForall (right_binders, Types.qualify right_premises right_head))
  | (CPred _ | CRowFields _ | CLacks _ | CForall _), _ -> false

(* ------------------------------------------------------------------ *)
(* Local newtype declarations                                          *)
(* ------------------------------------------------------------------ *)

type newtype = {
  nt_name : string;
  nt_span : Span.t;
  nt_info : tcon_info;
  nt_params : binder list;
  nt_rhs : t;
  nt_deriving : string list;
}

let collect_newtypes ~types program =
  let table = Hashtbl.create 16 in
  List.iter
    (fun (declaration : Kind.declaration) ->
      match declaration.entry with
      | Kind.Nominal nominal when nominal.layout = Kind.Newtype ->
          Hashtbl.replace table declaration.name nominal
      | Kind.Nominal _ | Kind.Alias _ -> ()
    )
    types;
  List.filter_map
    (fun (decl : C.decl) ->
      match decl.node with
      | C.D_newtype (_visibility, definition) ->
          let name = sym definition.newtype_name in
          let nominal =
            match Hashtbl.find_opt table name with
            | Some nominal -> nominal
            | None ->
                kind_error decl.span "missing nominal header for newtype declaration '%s'"
                  name
          in
          let params, rhs =
            match nominal.Kind.newtype_rhs with
            | Some representation -> representation
            | None ->
                kind_error decl.span
                  "newtype declaration '%s' has no resolved representation" name
          in
          if List.length params <> List.length nominal.Kind.parameters then
            kind_error decl.span "newtype '%s' has inconsistent parameter metadata" name;
          Some
            {
              nt_name = name;
              nt_span = decl.span;
              nt_info = nominal.Kind.info;
              nt_params = nominal.Kind.parameters;
              nt_rhs = rhs;
              nt_deriving = List.map sym definition.newtype_deriving;
            }
      | _ -> None
    )
    program

let referenced_stamps _newtype (type_ : t) =
  let found = ref [] in
  let note (info : tcon_info) =
    if not (List.exists (fun (info' : tcon_info) -> info'.stamp = info.stamp) !found) then
      found := info :: !found
  in
  let rec go t =
    match repr t with
    | TCon info -> note info
    | TApp (head, argument) ->
        go head;
        go argument
    | TArrow (domain, codomain) ->
        go domain;
        go codomain
    | TTuple elements -> List.iter go elements
    | TForall (_, body) -> go body
    | TQual (constraints, body) ->
        List.iter (Types.iter_constraint_types go) constraints;
        go body
    | TRow_extend (_, field, rest) ->
        go field;
        go rest
    | TTraits_extend (member, rest) ->
        go member;
        go rest
    | TVar _ | TBound _ | TSkolem _ | TRow_empty | TTraits_empty -> ()
  in
  go type_;
  List.rev !found

(* ------------------------------------------------------------------ *)
(* Deriving guards                                                     *)
(* ------------------------------------------------------------------ *)

let rec has_nested_quantifier t =
  match repr t with
  | TForall _ | TQual _ -> true
  | TApp (head, argument) -> has_nested_quantifier head || has_nested_quantifier argument
  | TArrow (domain, codomain) ->
      has_nested_quantifier domain || has_nested_quantifier codomain
  | TTuple elements -> List.exists has_nested_quantifier elements
  | TRow_extend (_, field, rest) ->
      has_nested_quantifier field || has_nested_quantifier rest
  | TTraits_extend (member, rest) ->
      has_nested_quantifier member || has_nested_quantifier rest
  | TVar _ | TBound _ | TSkolem _ | TCon _ | TRow_empty | TTraits_empty -> false

(* Follow the whole superclass closure under a substitution from a parent contract's
   parameters to the arguments at the use site, rejecting any [TypeRep] constraint that
   mentions the derived parameter.  This keeps [TypeRep N] and [TypeRep Rhs] distinct. *)
let check_no_typerep_superclass ~traits ~span ~parameter_id supers =
  let rec check_predicate substitution predicate =
    let predicate = Types.subst substitution predicate in
    match Types.spine predicate with
    | TCon info, arguments when Types.is_core "TypeRep" info ->
        if List.exists (occurs_binder parameter_id) arguments then
          type_error span
            "cannot derive a contract whose superclass closure requires TypeRep of the \
             derived parameter"
    | TCon info, arguments -> (
        match find_trait_by_stamp traits info.stamp with
        | Some parent when List.length parent.params = List.length arguments ->
            let substitution =
              List.map2
                (fun (binder : binder) argument -> (binder.binder_id, argument))
                parent.params arguments
            in
            List.iter (check_constraint substitution) parent.supers
        | Some _ | None -> ()
      )
    | _ -> ()
  and check_constraint substitution constraint_ =
    match constraint_ with
    | CPred predicate -> check_predicate substitution predicate
    | CRowFields _ | CLacks _ -> ()
    | CForall (_binders, premises, head) ->
        List.iter (check_constraint substitution) premises;
        check_predicate substitution head
  in
  List.iter (check_constraint []) supers

let check_trait_guards ~traits ~span (trait : Trait_check.trait_info) =
  if List.length trait.params <> 1 then
    kind_error span
      "deriving supports exactly one contract parameter, but '%s' declares %d" trait.name
      (List.length trait.params);
  let parameter = List.hd trait.params in
  if Kind.kind_has_constraint parameter.binder_kind then
    kind_error span
      "the derived contract parameter of '%s' may not have a kind containing Constraint"
      trait.name;
  check_no_typerep_superclass ~traits ~span ~parameter_id:parameter.binder_id trait.supers;
  List.iter
    (fun (member : Trait_check.member) ->
      let _binders, premises, body = Types.peel member.member_signature in
      if has_nested_quantifier body then
        type_error member.member_span
          "cannot derive contract '%s': method '%s' has a Rank-N type, which is not \
           supported by newtype deriving"
          trait.name member.member_name;
      List.iter
        (fun constraint_ ->
          if occurs_constraint parameter.binder_id constraint_ then
            type_error member.member_span
              "cannot derive contract '%s': the premises of method '%s' mention the \
               derived parameter '%s'"
              trait.name member.member_name parameter.binder_name
        )
        premises
    )
    trait.members

(* ------------------------------------------------------------------ *)
(* Derivation plans                                                    *)
(* ------------------------------------------------------------------ *)

type plan = {
  plan_newtype : newtype;
  plan_prefix : binder list;
  plan_new : t;
  plan_rhs : t;
  plan_bottom : constraint_;
}

let build_plan ~span ~(trait : Trait_check.trait_info) newtype =
  let parameter = List.hd trait.params in
  let arity = arrow_arity parameter.binder_kind in
  let parameter_count = List.length newtype.nt_params in
  if parameter_count < arity then
    kind_error span
      "cannot derive '%s' for newtype '%s': the contract parameter has kind %s, but the \
       newtype has only %d parameter(s)"
      trait.name newtype.nt_name
      (Types.show_kind parameter.binder_kind)
      parameter_count;
  let prefix, tail = split_at (parameter_count - arity) newtype.nt_params in
  let rhs =
    if arity = 0 then newtype.nt_rhs
    else begin
      let head, arguments = Types.spine newtype.nt_rhs in
      if List.length arguments < arity then
        kind_error span
          "cannot derive '%s' for newtype '%s': the representation does not end in the \
           last %d parameter(s)"
          trait.name newtype.nt_name arity;
      let prefix_arguments, tail_arguments =
        split_at (List.length arguments - arity) arguments
      in
      List.iter2
        (fun argument (binder : binder) ->
          if not (Types.equal argument (TBound binder)) then
            kind_error span
              "cannot derive '%s' for newtype '%s': the representation is not eta-equal \
               to its last %d parameter(s)"
              trait.name newtype.nt_name arity
        )
        tail_arguments tail;
      let rhs =
        List.fold_left (fun head argument -> TApp (head, argument)) head prefix_arguments
      in
      if List.exists (fun (binder : binder) -> occurs_binder binder.binder_id rhs) tail
      then
        kind_error span
          "cannot derive '%s' for newtype '%s': the eta-reduced representation still \
           mentions a trailing parameter"
          trait.name newtype.nt_name;
      rhs
    end
  in
  let new_type =
    List.fold_left
      (fun head (binder : binder) -> TApp (head, TBound binder))
      (TCon newtype.nt_info) prefix
  in
  if not (Types.equal_kind (Types.kind_of new_type) parameter.binder_kind) then
    kind_error span
      "cannot derive '%s' for newtype '%s': the derived type has kind %s, but the \
       contract parameter expects %s"
      trait.name newtype.nt_name
      (Types.show_kind (Types.kind_of new_type))
      (Types.show_kind parameter.binder_kind);
  if not (Types.equal_kind (Types.kind_of rhs) parameter.binder_kind) then
    kind_error span
      "cannot derive '%s' for newtype '%s': the representation has kind %s, but the \
       contract parameter expects %s"
      trait.name newtype.nt_name
      (Types.show_kind (Types.kind_of rhs))
      (Types.show_kind parameter.binder_kind);
  {
    plan_newtype = newtype;
    plan_prefix = prefix;
    plan_new = new_type;
    plan_rhs = rhs;
    plan_bottom = CPred (TApp (TCon trait.head, rhs));
  }

let check_method_coercibility ~lookup_newtype ~newtypes_by_stamp
    ~(trait : Trait_check.trait_info) plan =
  let parameter = List.hd trait.params in
  let local_lookup stamp =
    match Hashtbl.find_opt newtypes_by_stamp stamp with
    | Some newtype -> Some (newtype.nt_params, newtype.nt_rhs)
    | None -> lookup_newtype stamp
  in
  let environment : Coercible.env =
    { lookup_newtype = local_lookup; local_assumptions = []; max_depth = 64 }
  in
  List.iter
    (fun (member : Trait_check.member) ->
      let binders, _premises, body = Types.peel member.member_signature in
      (* The rigid instantiation must inherit the binder's [proto_lacks]; a plain fresh
         binder would silently drop the declared lacks on protocol row variables. *)
      let skolems =
        List.map
          (fun (binder : binder) ->
            (binder.binder_id, Types.skolem_from_binder ~level:0 binder)
          )
          binders
      in
      let left = Types.subst ((parameter.binder_id, plan.plan_rhs) :: skolems) body in
      let right = Types.subst ((parameter.binder_id, plan.plan_new) :: skolems) body in
      match Coercible.solve environment left right with
      | Coercible.Proved -> ()
      | Coercible.Blocked ->
          type_error member.member_span
            "cannot derive contract '%s' for newtype '%s': the type of method '%s' does \
             not have a decidable Coercible proof"
            trait.name plan.plan_newtype.nt_name member.member_name
      | Coercible.Refuted reason ->
          type_error member.member_span
            "cannot derive contract '%s' for newtype '%s': method '%s' fails the \
             Coercible check (%s)"
            trait.name plan.plan_newtype.nt_name member.member_name reason
    )
    trait.members

(* ------------------------------------------------------------------ *)
(* Bottom-goal reduction and the joint residual fixed point             *)
(* ------------------------------------------------------------------ *)

let instance_trait_stamp (instance : Trait_check.instance_info) =
  match Types.spine instance.head with TCon info, _ -> Some info.stamp | _ -> None

let find_matching_instance ~span ~instances predicate =
  let head, _ = Types.spine predicate in
  match head with
  | TCon info -> (
      let candidates =
        List.filter
          (fun (instance : Trait_check.instance_info) ->
            instance_trait_stamp instance = Some info.stamp
          )
          instances
      in
      let matches =
        List.filter_map
          (fun (instance : Trait_check.instance_info) ->
            match
              Solver.match_types instance.binders ~pattern:instance.head ~target:predicate
            with
            | Some substitution -> Some (instance, substitution)
            | None -> None
          )
          candidates
      in
      match matches with
      | [] -> None
      | [ match_ ] -> Some match_
      | _ ->
          type_error span
            "newtype deriving reduction of '%s' is ambiguous between several global \
             instances"
            (Types.show predicate)
    )
  | _ -> None

type expansion = {
  ex_residuals : constraint_ list ref;
  ex_edges : (int * (int * t) list) list ref;
}

let expand_plan ~span ~(trait : Trait_check.trait_info) ~(plans : plan array)
    ~plan_by_stamp ~instances plan =
  let expansion = { ex_residuals = ref []; ex_edges = ref [] } in
  let add_residual constraint_ =
    if not (List.exists (equal_constraint constraint_) !(expansion.ex_residuals)) then
      expansion.ex_residuals := !(expansion.ex_residuals) @ [ constraint_ ]
  in
  let add_edge target substitution =
    if
      not
        (List.exists
           (fun (target', substitution') ->
             target = target' && alist_equal substitution substitution'
           )
           !(expansion.ex_edges)
        )
    then expansion.ex_edges := !(expansion.ex_edges) @ [ (target, substitution) ]
  in
  let group_target predicate =
    match Types.spine predicate with
    | TCon info, [ argument ] when info.stamp = trait.head.stamp -> (
        match Types.spine argument with
        | TCon newtype_info, arguments -> (
            match Hashtbl.find_opt plan_by_stamp newtype_info.stamp with
            | Some target -> Some (target, arguments)
            | None -> None
          )
        | _ -> None
      )
    | _ -> None
  in
  let substitution_into target arguments =
    let target_plan = plans.(target) in
    if List.length arguments <> List.length target_plan.plan_prefix then None
    else
      let variables =
        List.for_all
          (fun argument -> match repr argument with TBound _ -> true | _ -> false)
          arguments
      in
      if not variables then None
      else
        Some
          (List.map2
             (fun (binder : binder) argument -> (binder.binder_id, argument))
             target_plan.plan_prefix arguments
          )
  in
  let rec expand_constraint ~steps ~path constraint_ =
    match constraint_ with
    | CPred predicate -> (
        match Types.spine predicate with
        | TCon info, [ row_predicate; row ] when Types.is_core "RowFields" info ->
            expand_row_fields ~steps ~path row_predicate row
        | _ -> expand_predicate ~steps ~path predicate
      )
    | CRowFields (predicate, row) -> expand_row_fields ~steps ~path predicate row
    | CLacks _ | CForall _ -> add_residual constraint_
  and expand_row_fields ~steps ~path predicate row =
    match repr row with
    | TRow_empty -> ()
    | TRow_extend (_, field, rest) ->
        expand_predicate ~steps ~path (Types.application predicate [ field ]);
        expand_row_fields ~steps ~path predicate rest
    | _ -> add_residual (CRowFields (predicate, row))
  and expand_predicate ~steps ~path predicate =
    let current = CPred predicate in
    if List.exists (equal_constraint current) path then
      type_error span
        "newtype deriving encountered a cyclic reduction while resolving '%s'"
        (Types.show predicate);
    if List.length path > 256 then
      type_error span "newtype deriving exceeded its reduction depth while resolving '%s'"
        (Types.show predicate);
    match group_target predicate with
    | Some (target, arguments) -> (
        match substitution_into target arguments with
        | Some substitution ->
            if steps = 0 then
              type_error span
                "newtype deriving for '%s' would be unguarded: the representation \
                 reduces directly to the same newtype group"
                trait.name;
            add_edge target substitution
        | None ->
            (* A non-regular recursive occurrence is left as a residual premise; the
               standard Paterson check rejects it unless an explicit instance covers
               it. *)
            expand_global ~steps ~path predicate
      )
    | None -> expand_global ~steps ~path predicate
  and expand_global ~steps ~path predicate =
    match find_matching_instance ~span ~instances predicate with
    | None -> add_residual (CPred predicate)
    | Some (instance, substitution) ->
        let path = CPred predicate :: path in
        let premises =
          List.map
            (fun constraint_ -> Types.subst_constraint substitution constraint_)
            instance.premises
        in
        List.iter (expand_constraint ~steps:(steps + 1) ~path) premises
  in
  expand_constraint ~steps:0 ~path:[] plan.plan_bottom;
  expansion

let residual_fixed_point ~plans ~expansions =
  let closures = Array.map (fun expansion -> ref !(expansion.ex_residuals)) expansions in
  let changed = ref true in
  while !changed do
    changed := false;
    Array.iteri
      (fun index (_plan : plan) ->
        List.iter
          (fun (target, substitution) ->
            List.iter
              (fun constraint_ ->
                let constraint_ = Types.subst_constraint substitution constraint_ in
                if not (List.exists (equal_constraint constraint_) !(closures.(index)))
                then begin
                  closures.(index) := !(closures.(index)) @ [ constraint_ ];
                  changed := true
                end
              )
              !(closures.(target))
          )
          !(expansions.(index).ex_edges)
      )
      plans
  done;
  Array.to_list closures

(* ------------------------------------------------------------------ *)
(* Trait ordering                                                      *)
(* ------------------------------------------------------------------ *)

let trait_dependencies ~traits ~requested name =
  match find_trait_by_name traits name with
  | None -> []
  | Some trait ->
      List.filter_map
        (fun superclass ->
          match Trait_check.trait_heads_of_constraint superclass with
          | info :: _ -> if List.mem info.name requested then Some info.name else None
          | [] -> None
        )
        trait.supers

let sort_requested_traits ~traits ~span newtypes =
  let requested =
    List.fold_left
      (fun requested newtype ->
        List.fold_left
          (fun requested name ->
            if List.mem name requested then requested else requested @ [ name ]
          )
          requested newtype.nt_deriving
      )
      [] newtypes
  in
  let status = Hashtbl.create (max 4 (List.length requested)) in
  let ordered = ref [] in
  let rec visit name =
    match Hashtbl.find_opt status name with
    | Some 1 ->
        type_error span "cyclic contract superclass ordering while deriving (%s)" name
    | Some 2 -> ()
    | Some _ -> ()
    | None ->
        Hashtbl.replace status name 1;
        List.iter visit
          (List.sort_uniq String.compare (trait_dependencies ~traits ~requested name));
        Hashtbl.replace status name 2;
        ordered := name :: !ordered
  in
  List.iter visit requested;
  List.rev !ordered

(* ------------------------------------------------------------------ *)
(* One group / one contract                                            *)
(* ------------------------------------------------------------------ *)

let check_deriving_names newtype =
  let seen = Hashtbl.create 8 in
  List.iter
    (fun name ->
      if Hashtbl.mem seen name then
        type_error newtype.nt_span "newtype '%s' derives contract '%s' more than once"
          newtype.nt_name name;
      Hashtbl.add seen name ()
    )
    newtype.nt_deriving

let generate_group_trait ~module_name ~is_root ~env ~traits ~instances ~lookup_newtype
    ~generated_instances ~generated_pairs ~newtypes_by_stamp ~span ~trait_name group =
  if is_persist_marker trait_name then []
  else begin
    if is_forbidden_derived_trait trait_name then
      type_error span "the built-in closed trait '%s' may not be derived" trait_name;
    let trait =
      match resolve_trait ~env traits trait_name with
      | Some trait -> trait
      | None ->
          type_error span
            "unknown trait '%s' cannot be derived (it is not a user-declared Constraint \
             contract)"
            trait_name
    in
    check_trait_guards ~traits ~span trait;
    let members =
      List.filter (fun newtype -> List.mem trait_name newtype.nt_deriving) group
    in
    let plans =
      List.map (fun newtype -> build_plan ~span:newtype.nt_span ~trait newtype) members
    in
    List.iter
      (fun plan ->
        check_method_coercibility ~lookup_newtype ~newtypes_by_stamp ~trait plan
      )
      plans;
    let plans = Array.of_list plans in
    let plan_by_stamp = Hashtbl.create (Array.length plans) in
    Array.iteri
      (fun index (plan : plan) ->
        Hashtbl.replace plan_by_stamp plan.plan_newtype.nt_info.stamp index
      )
      plans;
    let expansions =
      Array.map
        (fun plan ->
          expand_plan ~span:plan.plan_newtype.nt_span ~trait ~plans ~plan_by_stamp
            ~instances:(!generated_instances @ instances)
            plan
        )
        plans
    in
    let closures = residual_fixed_point ~plans ~expansions in
    List.mapi
      (fun index (plan : plan) ->
        let premise_list = List.nth closures index in
        let member_names =
          List.map (fun (member : Trait_check.member) -> member.member_name) trait.members
        in
        let instance : Trait_check.instance_info =
          {
            head = TApp (TCon trait.head, plan.plan_new);
            binders = plan.plan_prefix;
            premises = !premise_list;
            span = plan.plan_newtype.nt_span;
            origin_module = module_name;
            trait_name = trait.name;
            member_names;
            visibility = C.Public;
          }
        in
        ignore
          (Trait_check.validate_generated_instance ~traits ~is_root ~module_name ~trait
             ~existing:(!generated_instances @ instances)
             instance
          );
        generated_instances := !generated_instances @ [ instance ];
        generated_pairs := !generated_pairs @ [ (instance, plan.plan_bottom) ];
        (instance, plan.plan_bottom)
      )
      (Array.to_list plans)
  end

(* ------------------------------------------------------------------ *)
(* Entry point                                                         *)
(* ------------------------------------------------------------------ *)

let generate ~module_name ~is_root ~env ~types ~traits ~instances ~lookup_newtype program
    =
  let newtypes = collect_newtypes ~types program in
  List.iter check_deriving_names newtypes;
  if newtypes = [] then []
  else begin
    let newtypes_by_stamp = Hashtbl.create (List.length newtypes) in
    let index_by_stamp = Hashtbl.create (List.length newtypes) in
    List.iteri
      (fun index newtype ->
        Hashtbl.replace newtypes_by_stamp newtype.nt_info.stamp newtype;
        Hashtbl.replace index_by_stamp newtype.nt_info.stamp index
      )
      newtypes;
    let dependencies stamp =
      match Hashtbl.find_opt newtypes_by_stamp stamp with
      | None -> []
      | Some newtype ->
          List.filter_map
            (fun (info : tcon_info) ->
              if Hashtbl.mem newtypes_by_stamp info.stamp then Some info.stamp else None
            )
            (referenced_stamps newtype newtype.nt_rhs)
    in
    let stamp_order stamp =
      Option.value (Hashtbl.find_opt index_by_stamp stamp) ~default:max_int
    in
    let groups =
      Scc.groups dependencies (List.map (fun newtype -> newtype.nt_info.stamp) newtypes)
    in
    let generated_instances = ref [] in
    let generated_pairs = ref [] in
    List.iter
      (fun stamps ->
        let members =
          List.filter_map (Hashtbl.find_opt newtypes_by_stamp) stamps
          |> List.sort (fun left right ->
              Int.compare
                (stamp_order left.nt_info.stamp)
                (stamp_order right.nt_info.stamp)
          )
        in
        if List.exists (fun newtype -> newtype.nt_deriving <> []) members then begin
          let span =
            match members with
            | newtype :: _ -> newtype.nt_span
            | [] -> Span.initial module_name
          in
          let trait_names = sort_requested_traits ~traits ~span members in
          List.iter
            (fun trait_name ->
              ignore
                (generate_group_trait ~module_name ~is_root ~env ~traits ~instances
                   ~lookup_newtype ~generated_instances ~generated_pairs
                   ~newtypes_by_stamp ~span ~trait_name members
                )
            )
            trait_names
        end
      )
      groups;
    !generated_pairs
  end
