(** Monomorphic kind checking, header/namespace collection, saturated aliases and
    constructor schemes. This module deliberately contains no solver and no constraint
    entailment: it validates declaration shapes and turns Core types into internal
    [Types.t] values. *)

module C = Core_ast
open Types

type constructor = { scheme : Types.t; owner : Types.tcon_info; gadt : bool }
type nominal_layout = Abstract | Record | Sum | Newtype

type nominal = {
  info : Types.tcon_info;
  layout : nominal_layout;
  constructors : (string * constructor) list;
  fields : (string * Types.t) list;
  parameters : Types.binder list;
  export_variances : Types.variance list;
  newtype_rhs : (Types.binder list * Types.t) option;
  persist_marker : bool;
  mutable persistable : bool option;
}

type type_entry =
  | Nominal of nominal
  | Alias of { params : Types.binder list; body : Types.t; kind : Types.kind }

type env = {
  lookup_kind : string list -> Types.kind option;
  lookup_type : string list -> type_entry option;
}

type declaration = { name : string; visibility : C.visibility; entry : type_entry }
type scope = (string * Types.t) list

type checked_headers = {
  env : env;
  kinds : (string * C.visibility * Types.kind) list;
  types : declaration list;
}

exception Error of Diagnostic.t

let error span fmt =
  Printf.ksprintf
    (fun message -> raise (Error (Diagnostic.make Diagnostic.Kind span message)))
    fmt

let qtexts (q : C.qname) = List.map Symbol.text q
let sym = Symbol.text
let no_span = Span.initial ""

let rec kind_has_constraint = function
  | KConstraint -> true
  | KArrow (a, b) -> kind_has_constraint a || kind_has_constraint b
  | KType | KRow | KTraits | KUser _ -> false

let fold_arrows kinds result = List.fold_right (fun k acc -> KArrow (k, acc)) kinds result

let entry_kind = function
  | Nominal n -> n.info.kind
  | Alias { params; kind; _ } ->
      fold_arrows (List.map (fun b -> b.binder_kind) params) kind

(* Names that desugaring or the Core bootstrap hardwires without a module
   qualification.  A user declaration may not shadow them: doing so would make
   [Rec]/[Variant]/[Unit]/[->] silently mean the user's type. *)
let reserved_type_names =
  [
    "->";
    "Unit";
    "Bool";
    "Int";
    "Float";
    "String";
    "TypeId";
    "Ref";
    "Array";
    "Rec";
    "Variant";
    "Any";
    "Set";
    "Map";
  ]

let is_reserved_type_name name = List.exists (String.equal name) reserved_type_names

let check_reserved span name =
  if is_reserved_type_name name then
    error span "cannot redeclare the reserved Core primitive type '%s'" name

let is_builtin_arrow env head =
  match head with
  | TCon info when String.equal info.name "->" -> (
      match env.lookup_type [ "->" ] with
      | Some (Nominal n) -> n.info.stamp = info.stamp
      | _ -> false
    )
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Parameters                                                          *)
(* ------------------------------------------------------------------ *)

let rec convert_kind ~lookup_kind ~relaxed span (k : C.kind) : Types.kind =
  match k with
  | C.K_type -> KType
  | C.K_constraint -> KConstraint
  | C.K_row -> KRow
  | C.K_traits -> KTraits
  | C.K_user q -> (
      match lookup_kind (qtexts q) with
      | Some k -> k
      | None ->
          if relaxed then KType
          else error span "unknown kind '%s'" (String.concat "." (qtexts q))
    )
  | C.K_arrow (a, b) ->
      KArrow
        ( convert_kind ~lookup_kind ~relaxed span a,
          convert_kind ~lookup_kind ~relaxed span b
        )

type param = {
  p_name : string;
  p_binder : Types.binder;
  p_kind : Types.kind;
  p_decl : C.variance;
  p_role : C.role;
}

let make_params ~lookup_kind ~relaxed ~allow_constraint span (params : C.ty_param list) :
    param list =
  let seen = Hashtbl.create (max 4 (List.length params)) in
  List.map
    (fun (p : C.ty_param) ->
      let name = sym p.param_name in
      if Hashtbl.mem seen name then begin
        error span "duplicate type parameter '%s'" name
      end;
      Hashtbl.add seen name ();
      let kind =
        match p.param_kind with
        | None -> KType
        | Some k -> convert_kind ~lookup_kind ~relaxed span k
      in
      if (not allow_constraint) && kind_has_constraint kind then begin
        error span "type parameter '%s' may not have a kind containing Constraint" name
      end;
      let binder = Types.fresh_binder ~name kind in
      {
        p_name = name;
        p_binder = binder;
        p_kind = kind;
        p_decl = p.param_variance;
        p_role = p.param_role;
      }
    )
    params

let initial_variance ~builtin (p : param) =
  match p.p_decl with
  | C.Invariant -> Invariant
  | C.Covariant -> Covariant
  | C.Contravariant -> Contravariant
  | C.Infer -> if builtin then Invariant else Bivariant

let join_role (a : Types.role) (b : Types.role) : Types.role =
  match (a, b) with
  | Types.Nominal, _ | _, Types.Nominal -> Types.Nominal
  | _ -> Types.Representational

let role_of_param (p : param) : Types.role =
  match p.p_role with
  | C.Nominal -> Types.Nominal
  | C.Infer_role -> Types.Representational

let builtin_type_roles name (params : param list) : Types.role list =
  match name with
  | "->" | "Rec" | "Variant" | "Ref" | "Array" ->
      List.map (fun _ -> Types.Representational) params
  | "Any" | "Set" | "Map" -> List.map (fun _ -> Types.Nominal) params
  | _ -> List.map role_of_param params

(* The interface of a [pub opaque] nominal exposes the variance that the author
   explicitly wrote, otherwise invariant.  Roles always export as nominal. *)
let export_variance_of_param (p : param) : Types.variance =
  match p.p_decl with
  | C.Covariant -> Covariant
  | C.Contravariant -> Contravariant
  | C.Invariant | C.Infer -> Invariant

let fold_param_kinds (ps : param list) result =
  fold_arrows (List.map (fun p -> p.p_kind) ps) result

let param_binders (ps : param list) = List.map (fun p -> p.p_binder) ps
let params_scope (ps : param list) = List.map (fun p -> (p.p_name, TBound p.p_binder)) ps

let con_app info ps =
  List.fold_left (fun acc p -> TApp (acc, TBound p.p_binder)) (TCon info) ps

let quantify ps body =
  match param_binders ps with [] -> body | binders -> TForall (binders, body)

let arrow_chain args result =
  List.fold_right (fun arg acc -> TArrow (arg, acc)) args result

(* ------------------------------------------------------------------ *)
(* Quantifiers                                                         *)
(* ------------------------------------------------------------------ *)

let make_quantifiers ~lookup_kind span (qvars : C.qvar list) =
  let seen = Hashtbl.create (max 4 (List.length qvars)) in
  List.map
    (fun ((name, kind) : C.qvar) ->
      let name = sym name in
      if Hashtbl.mem seen name then begin
        error span "duplicate quantifier '%s'" name
      end;
      Hashtbl.add seen name ();
      let kind =
        match kind with
        | None -> KType
        | Some k -> convert_kind ~lookup_kind ~relaxed:false span k
      in
      if kind_has_constraint kind then begin
        error span "quantified variable '%s' may not have kind Constraint" name
      end;
      Types.fresh_binder ~name kind
    )
    qvars

let quantifiers env qvars = make_quantifiers ~lookup_kind:env.lookup_kind no_span qvars

(* ------------------------------------------------------------------ *)
(* Type resolution                                                     *)
(* ------------------------------------------------------------------ *)

let is_arrow_con_ast (t : C.typ) =
  match t.C.node with
  | C.T_con q -> (
      match List.rev (qtexts q) with "->" :: _ -> true | _ -> false
    )
  | _ -> false

let rec flatten_ast_app (t : C.typ) =
  match t.C.node with
  | C.T_app (f, a) ->
      let head, args = flatten_ast_app f in
      (head, args @ [ a ])
  | _ -> (t, [])

let rec flatten_t_app t =
  match Types.repr t with
  | TApp (f, a) ->
      let head, args = flatten_t_app f in
      (head, args @ [ a ])
  | head -> (head, [])

let check_expected span expected actual =
  match expected with
  | None -> ()
  | Some expected ->
      if not (Types.equal_kind expected actual) then
        error span "expected a type of kind %s but found %s" (Types.show_kind expected)
          (Types.show_kind actual)

let split_leading_forall t =
  let rec loop acc t =
    match t with
    | TForall (binders, body) -> loop (acc @ binders) body
    | body -> (acc, body)
  in
  loop [] t

let split_arrows t =
  let rec loop acc t =
    match t with
    | TArrow (arg, body) -> loop (arg :: acc) body
    | result -> (List.rev acc, result)
  in
  loop [] t

(* ------------------------------------------------------------------ *)
(* Protocol rows ([Row RProto])                                        *)
(* ------------------------------------------------------------------ *)

let builtin_closed_constraints =
  [ "TypeRep"; "Coercible"; "Persist"; "Impls"; "RowFields" ]

let is_builtin_closed_constraint (info : Types.tcon_info) =
  String.equal info.Types.origin_module "Core"
  && List.exists (String.equal info.Types.name) builtin_closed_constraints

let rec types_closed (t : Types.t) =
  match Types.repr t with
  | TVar _ | TBound _ | TSkolem _ | TForall _ | TQual _ -> false
  | TCon _ | TRow_empty | TTraits_empty -> true
  | TApp (f, x) | TArrow (f, x) -> types_closed f && types_closed x
  | TTuple elements -> List.for_all types_closed elements
  | TRow_extend (_, field, rest) -> types_closed field && types_closed rest
  | TTraits_extend (member, rest) -> types_closed member && types_closed rest

(** A protocol member is a closed ground user constraint constructor or a closed partial
    application of one: [P : Type -> Constraint], no variables, no builtin predicate. *)
let protocol_element_ok span (t : Types.t) =
  if not (Types.equal_kind (Types.kind_of t) (KArrow (KType, KConstraint))) then begin
    error span "protocol element %s must have kind Type -> Constraint, but has kind %s"
      (Types.show t)
      (Types.show_kind (Types.kind_of t))
  end;
  if not (types_closed t) then begin
    error span "protocol element %s must be closed and ground (no type variables)"
      (Types.show t)
  end;
  match Types.spine t with
  | TCon info, _ when is_builtin_closed_constraint info ->
      error span "builtin closed constraint '%s' is not permitted in a protocol row"
        info.name
  | TCon _, _ -> ()
  | _ ->
      error span "protocol element %s must be headed by a user constraint constructor"
        (Types.show t)

let protocol_elements_distinct span (members : Types.t list) =
  let rec go = function
    | [] -> ()
    | member :: rest ->
        if List.exists (Types.equal member) rest then begin
          error span "duplicate protocol %s in a protocol row" (Types.show member)
        end;
        go rest
  in
  go members

(** A rigid protocol row variable may only be extended with the protocols its signature
    declared in [lacks_given]. *)
let check_rigid_protocol_lacks span (members : Types.t list) (tail : Types.t) =
  match Types.repr tail with
  | TSkolem (binder, _) when Types.equal_kind binder.binder_kind KTraits ->
      let missing =
        List.filter
          (fun member -> not (List.exists (Types.equal member) binder.proto_lacks))
          members
      in
      if missing <> [] then begin
        error span
          "rigid row variable '%s' lacks the protocols %s; declare them as 'where %s \\ \
           { ... }'"
          binder.binder_name
          (String.concat ", " (List.map Types.show missing))
          binder.binder_name
      end
  | _ -> ()

let add_proto_lack (binder : Types.binder) member =
  if not (List.exists (Types.equal member) binder.proto_lacks) then
    binder.proto_lacks <- binder.proto_lacks @ [ member ]

(** Collect the implicit [lacks_given] set of every quantified [Traits] row variable:
    flattened protocol prefixes [{P..|r}] and explicit [r \\ {Q..}] clauses. *)
let rec collect_proto_lacks (t : Types.t) =
  match Types.repr t with
  | TForall (_, body) -> collect_proto_lacks body
  | TTraits_extend _ ->
      let members, tail = Types.trait_spine t in
      ( match Types.repr tail with
      | TBound binder when Types.equal_kind binder.binder_kind KTraits ->
          (* The whole flattened prefix is prohibited from the residual tail, not just
             the innermost extension. *)
          List.iter (add_proto_lack binder) members
      | _ -> ()
      );
      List.iter collect_proto_lacks members;
      collect_proto_lacks tail
  | TRow_extend (_, field, rest) ->
      collect_proto_lacks field;
      collect_proto_lacks rest
  | TApp (f, x) | TArrow (f, x) ->
      collect_proto_lacks f;
      collect_proto_lacks x
  | TTuple elements -> List.iter collect_proto_lacks elements
  | TQual (constraints, body) ->
      List.iter collect_proto_lacks_constraint constraints;
      collect_proto_lacks body
  | TVar _ | TBound _ | TSkolem _ | TCon _ | TRow_empty | TTraits_empty -> ()

and collect_proto_lacks_constraint (constraint_ : Types.constraint_) =
  match constraint_ with
  | CPred predicate -> collect_proto_lacks predicate
  | CLacks (row, members) ->
      ( match Types.repr row with
      | TBound binder when Types.equal_kind binder.binder_kind KTraits ->
          List.iter (add_proto_lack binder) members
      | _ -> ()
      );
      List.iter collect_proto_lacks members
  | CRowFields (head, row) ->
      collect_proto_lacks head;
      collect_proto_lacks row
  | CForall (_, premises, head) ->
      List.iter collect_proto_lacks_constraint premises;
      collect_proto_lacks head

let rec resolve_internal ?expected ~env ~scope ~active ~depth (t : C.typ) : Types.t =
  let result =
    match t.C.node with
    | C.T_var name -> (
        let name = sym name in
        match List.assoc_opt name scope with
        | Some value -> value
        | None -> error t.C.span "unbound type variable '%s'" name
      )
    | C.T_con q -> (
        match env.lookup_type (qtexts q) with
        | None ->
            error t.C.span "unknown type constructor '%s'" (String.concat "." (qtexts q))
        | Some (Nominal n) -> TCon n.info
        | Some (Alias { params; body; _ }) ->
            expand_alias ~env ~scope ~active ~depth ~span:t.C.span q ~params ~body []
      )
    | C.T_tuple items ->
        TTuple
          (List.map (resolve_internal ~env ~scope ~active ~depth ~expected:KType) items)
    | C.T_app _ ->
        let head, args = flatten_ast_app t in
        let head_t =
          match head.C.node with
          | C.T_con q -> (
              match env.lookup_type (qtexts q) with
              | Some (Alias { params; body; _ }) ->
                  expand_alias ~env ~scope ~active ~depth ~span:t.C.span q ~params ~body
                    args
              | _ ->
                  apply_spine ~env ~scope ~active ~depth ~span:t.C.span
                    (resolve_internal ~env ~scope ~active ~depth head)
                    args
            )
          | _ ->
              apply_spine ~env ~scope ~active ~depth ~span:t.C.span
                (resolve_internal ~env ~scope ~active ~depth head)
                args
        in
        head_t
    | C.T_forall (qvars, body) ->
        let binders = make_quantifiers ~lookup_kind:env.lookup_kind t.C.span qvars in
        let scope =
          List.fold_left2
            (fun scope (name, _) binder -> (sym name, TBound binder) :: scope)
            scope qvars binders
        in
        let body = resolve_internal ~env ~scope ~active ~depth body in
        collect_proto_lacks body;
        TForall (binders, body)
    | C.T_kinded (typ, kind) ->
        let kind =
          convert_kind ~lookup_kind:env.lookup_kind ~relaxed:false t.C.span kind
        in
        resolve_internal ~env ~scope ~active ~depth ~expected:kind typ
    | C.T_qualified (constraints, body) ->
        let constraints =
          List.map (resolve_constraint ~env ~scope ~active ~depth) constraints
        in
        let body = resolve_internal ~env ~scope ~active ~depth ?expected body in
        Types.qualify constraints body
    | C.T_row (items, tail) ->
        resolve_row ~env ~scope ~active ~depth ~span:t.C.span ~expected items tail
  in
  check_expected t.C.span expected (Types.kind_of result);
  result

and expand_alias ~env ~scope ~active ~depth ~span q ~params ~body args =
  let key = String.concat "." (qtexts q) in
  if List.exists (String.equal key) active then begin
    error span "cyclic type alias involving '%s'" key
  end;
  if depth > 512 then begin
    error span "type alias expansion for '%s' exceeded the depth limit" key
  end;
  let arity = List.length params in
  if List.length args < arity then begin
    error span "type alias '%s' must be fully applied (%d argument%s)" key arity
      (if arity = 1 then "" else "s")
  end;
  let rec split n xs =
    if n = 0 then ([], xs)
    else
      match xs with
      | [] -> ([], [])
      | x :: rest ->
          let taken, left = split (n - 1) rest in
          (x :: taken, left)
  in
  let used, extra = split arity args in
  let resolved_args =
    List.map2
      (fun (binder : Types.binder) arg ->
        resolve_internal ~env ~scope ~active ~depth ~expected:binder.binder_kind arg
      )
      params used
  in
  let replacements =
    List.map2
      (fun (binder : Types.binder) arg -> (binder.binder_id, arg))
      params resolved_args
  in
  let body = Types.subst replacements body in
  apply_spine ~env ~scope ~active:(key :: active) ~depth:(depth + 1) ~span body extra

and apply_spine ~env ~scope ~active ~depth ~span head args =
  match (Types.repr head, args) with
  | _, [] -> head
  | TCon info, _ when Types.is_core "Coercible" info ->
      apply_coercible_spine ~env ~scope ~active ~depth ~span head args
  | TCon info, _ when Types.is_core "TypeRep" info ->
      apply_type_rep_spine ~env ~scope ~active ~depth ~span head args
  | _, a1 :: a2 :: rest when is_builtin_arrow env head ->
      let a1 = resolve_internal ~env ~scope ~active ~depth ~expected:KType a1 in
      let a2 = resolve_internal ~env ~scope ~active ~depth ~expected:KType a2 in
      apply_spine ~env ~scope ~active ~depth ~span (TArrow (a1, a2)) rest
  | _, arg :: rest -> (
      match Types.kind_of head with
      | KArrow (parameter, _) ->
          let arg = resolve_internal ~env ~scope ~active ~depth ~expected:parameter arg in
          let applied = TApp (head, arg) in
          let applied =
            match flatten_t_app applied with
            | TCon info, [ left; right ] when is_builtin_arrow env (TCon info) ->
                TArrow (left, right)
            | _ -> applied
          in
          apply_spine ~env ~scope ~active ~depth ~span applied rest
      | _ ->
          error span "type constructor is applied to an argument but has no function kind"
    )

(** [Coercible] is declared over an erased kind placeholder [k]: both arguments may have
    any concrete kind, provided they agree. *)
and apply_coercible_spine ~env ~scope ~active ~depth ~span head args =
  match args with
  | [] -> head
  | first :: rest -> (
      let first = resolve_internal ~env ~scope ~active ~depth first in
      let first_kind = Types.kind_of first in
      match rest with
      | [] -> TApp (head, first)
      | second :: extra ->
          let second =
            resolve_internal ~env ~scope ~active ~depth ~expected:first_kind second
          in
          let applied = TApp (TApp (head, first), second) in
          apply_spine ~env ~scope ~active ~depth ~span applied extra
    )

and kind_allowed_for_type_rep = function KConstraint -> false | _ -> true

(** [TypeRep] also uses an erased kind placeholder and accepts any concrete non-constraint
    kind. *)
and apply_type_rep_spine ~env ~scope ~active ~depth ~span head args =
  match args with
  | [] -> head
  | arg :: rest ->
      let arg = resolve_internal ~env ~scope ~active ~depth arg in
      let kind = Types.kind_of arg in
      if not (kind_allowed_for_type_rep kind) then begin
        error span "TypeRep expects a type of concrete kind but found %s"
          (Types.show_kind kind)
      end;
      if not (Reflection.in_domain arg) then begin
        error span
          "TypeRep expects a term in the reflection domain, but found %s (kind %s); \
           forall/qualified terms and builtin closed constraints are excluded"
          (Types.show arg) (Types.show_kind kind)
      end;
      apply_spine ~env ~scope ~active ~depth ~span (TApp (head, arg)) rest

and resolve_row ~env ~scope ~active ~depth ~span ~expected items tail =
  let flavor =
    match expected with
    | Some kind when Types.equal_kind kind KRow -> Some KRow
    | Some kind when Types.equal_kind kind KTraits -> Some KTraits
    | _ -> None
  in
  match items with
  | C.Row_traits [] -> (
      match (flavor, tail) with
      | Some KRow, None -> TRow_empty
      | Some KRow, Some tail ->
          resolve_internal ~env ~scope ~active ~depth ~expected:KRow tail
      | Some KTraits, None -> TTraits_empty
      | Some KTraits, Some tail ->
          resolve_internal ~env ~scope ~active ~depth ~expected:KTraits tail
      | Some kind, _ ->
          error span "an empty row cannot have kind %s" (Types.show_kind kind)
      | None, Some tail ->
          let tail = resolve_internal ~env ~scope ~active ~depth tail in
          let kind = Types.kind_of tail in
          if not (Types.equal_kind kind KRow || Types.equal_kind kind KTraits) then
            error span "a row tail must have kind Row or Traits, but has kind %s"
              (Types.show_kind kind);
          tail
      | None, None ->
          error span
            "empty row '{}' is ambiguous; write 'Rec {}' / 'Any {}' or annotate it as \
             '({} : Row)' / '({} : Traits)'"
    )
  | C.Row_traits predicates -> (
      match flavor with
      | Some KRow ->
          error span
            "a traits row cannot be used where a Row is expected; protocol rows have \
             kind Traits"
      | _ ->
          let resolved =
            List.map
              (fun predicate ->
                resolve_internal ~env ~scope ~active ~depth
                  ~expected:(KArrow (KType, KConstraint))
                  predicate
              )
              predicates
          in
          let tail =
            match tail with
            | None -> TTraits_empty
            | Some tail ->
                resolve_internal ~env ~scope ~active ~depth ~expected:KTraits tail
          in
          let row =
            List.fold_right
              (fun member rest -> TTraits_extend (member, rest))
              resolved tail
          in
          let spine, _ = Types.trait_spine row in
          List.iter (protocol_element_ok span) spine;
          protocol_elements_distinct span spine;
          check_rigid_protocol_lacks span spine tail;
          row
    )
  | C.Row_fields fields ->
      let tail =
        match tail with
        | None -> TRow_empty
        | Some tail -> resolve_internal ~env ~scope ~active ~depth ~expected:KRow tail
      in
      List.fold_right
        (fun (label, field) tail ->
          let field = resolve_internal ~env ~scope ~active ~depth ~expected:KType field in
          TRow_extend (label, field, tail)
        )
        fields tail

and resolve_constraint ~env ~scope ~active ~depth (c : C.constraint_) : Types.constraint_
    =
  match c.C.node with
  | C.C_pred predicate -> (
      let predicate =
        resolve_internal ~env ~scope ~active ~depth ~expected:KConstraint predicate
      in
      match Types.spine predicate with
      | TCon info, [ head; row ] when Types.is_core "RowFields" info ->
          CRowFields (head, row)
      | _ -> CPred predicate
    )
  | C.C_lacks (row, members) ->
      let row = sym row in
      let row_type =
        match List.assoc_opt row scope with
        | Some value ->
            if not (Types.equal_kind (Types.kind_of value) KTraits) then
              error c.C.span
                "lacks constraint on row variable '%s' requires a Traits kind; Row lacks \
                 constraints are written as part of the row type"
                row;
            value
        | None -> error c.C.span "unbound row variable '%s' in a lacks constraint" row
      in
      let resolved_members =
        List.map
          (fun member ->
            resolve_internal ~env ~scope ~active ~depth
              ~expected:(KArrow (KType, KConstraint))
              member
          )
          members
      in
      List.iter (protocol_element_ok c.C.span) resolved_members;
      protocol_elements_distinct c.C.span resolved_members;
      CLacks (row_type, resolved_members)
  | C.C_forall (qvars, constraints, body) ->
      let binders = make_quantifiers ~lookup_kind:env.lookup_kind c.C.span qvars in
      let scope =
        List.fold_left2
          (fun scope (name, _) binder -> (sym name, TBound binder) :: scope)
          scope qvars binders
      in
      let premises =
        List.map (resolve_constraint ~env ~scope ~active ~depth) constraints
      in
      let head = resolve_internal ~env ~scope ~active ~depth ~expected:KConstraint body in
      CForall (binders, premises, head)
  | C.C_row_fields (predicate, row) ->
      let predicate =
        resolve_internal ~env ~scope ~active ~depth
          ~expected:(KArrow (KType, KConstraint))
          predicate
      in
      let row = resolve_internal ~env ~scope ~active ~depth ~expected:KRow row in
      CRowFields (predicate, row)

let resolve ?(scope = []) ?expected env typ =
  resolve_internal ?expected ~env ~scope ~active:[] ~depth:0 typ

let constraint_in_scope env scope (c : C.constraint_) : Types.constraint_ =
  resolve_constraint ~env ~scope ~active:[] ~depth:0 c

let rec contains_forall_or_qual (t : Types.t) =
  match Types.repr t with
  | TForall _ | TQual _ -> true
  | TCon _ | TVar _ | TBound _ | TSkolem _ | TRow_empty | TTraits_empty -> false
  | TApp (f, x) | TArrow (f, x) -> contains_forall_or_qual f || contains_forall_or_qual x
  | TTuple elements -> List.exists contains_forall_or_qual elements
  | TRow_extend (_, field, rest) ->
      contains_forall_or_qual field || contains_forall_or_qual rest
  | TTraits_extend (member, rest) ->
      contains_forall_or_qual member || contains_forall_or_qual rest

let rec contains_builtin_constraint (t : Types.t) =
  match Types.repr t with
  | TCon info -> is_builtin_closed_constraint info
  | TApp (f, x) | TArrow (f, x) ->
      contains_builtin_constraint f || contains_builtin_constraint x
  | TTuple elements -> List.exists contains_builtin_constraint elements
  | TForall (binders, body) ->
      List.exists
        (fun (binder : Types.binder) ->
          List.exists contains_builtin_constraint binder.proto_lacks
        )
        binders
      || contains_builtin_constraint body
  | TQual (constraints, body) ->
      List.exists contains_builtin_constraint_constraint constraints
      || contains_builtin_constraint body
  | TVar _ | TBound _ | TSkolem _ | TRow_empty | TTraits_empty -> false
  | TRow_extend (_, field, rest) ->
      contains_builtin_constraint field || contains_builtin_constraint rest
  | TTraits_extend (member, rest) ->
      contains_builtin_constraint member || contains_builtin_constraint rest

and contains_builtin_constraint_constraint (constraint_ : Types.constraint_) =
  Types.exists_constraint_type contains_builtin_constraint constraint_

(** Resolve [type tau] (a first-class [TypeId] expression). The kind is synthesised from
    the term itself: a bare [{}] is ambiguous between [Row] and [Traits] and is rejected
    with a hint to annotate it or write [Rec {}] / [Any {}]. The resolved term must be in
    the [TypeRep] domain. *)
let resolve_type_id ?(scope = []) env (typ : C.typ) : Types.t =
  let resolved = resolve_internal ~env ~scope ~active:[] ~depth:0 typ in
  let kind = Types.kind_of resolved in
  if Types.equal_kind kind KConstraint then begin
    error typ.C.span
      "type_id expects a monomorphic type, row or kinded term, not a Constraint"
  end;
  if contains_forall_or_qual resolved then begin
    error typ.C.span
      "type_id expects a monomorphic term: forall and qualified types are outside the \
       TypeRep domain"
  end;
  if contains_builtin_constraint resolved then begin
    error typ.C.span
      "type_id cannot reflect a builtin closed constraint \
       (TypeRep/Coercible/Persist/Impls/RowFields)"
  end;
  if not (Reflection.in_domain resolved) then begin
    error typ.C.span "type_id expects a term in the TypeRep reflection domain"
  end;
  resolved

(* ------------------------------------------------------------------ *)
(* Signature closure                                                   *)
(* ------------------------------------------------------------------ *)

let infer_free_binders ~env ~span ~scope ~roots ~constraint_roots : Types.binder list =
  let module SMap = Map.Make (String) in
  let bound0 =
    List.fold_left
      (fun map (name, value) -> SMap.add name (Types.kind_of value) map)
      SMap.empty scope
  in
  let variables = Hashtbl.create 8 in
  let order = ref [] in
  let add name kind =
    if kind_has_constraint kind then begin
      error span "free type variable '%s' may not have kind Constraint" name
    end;
    match Hashtbl.find_opt variables name with
    | None ->
        Hashtbl.add variables name kind;
        order := name :: !order
    | Some previous ->
        if not (Types.equal_kind previous kind) then
          error span "free type variable '%s' is used at inconsistent kinds" name
  in
  let extend binders bound =
    List.fold_left (fun map (name, kind) -> SMap.add name kind map) bound binders
  in
  let special_core_app (t : C.typ) =
    match t.C.node with
    | C.T_app _ -> (
        let head, args = flatten_ast_app t in
        match head.C.node with
        | C.T_con q -> (
            match env.lookup_type (qtexts q) with
            | Some (Nominal n) when Types.is_core "Coercible" n.info ->
                Some (`Coercible args)
            | Some (Nominal n) when Types.is_core "TypeRep" n.info -> Some (`TypeRep args)
            | _ -> None
          )
        | _ -> None
      )
    | _ -> None
  in
  let rec scan bound (t : C.typ) expected : Types.kind option =
    match t.C.node with
    | C.T_var name -> (
        let name = sym name in
        match SMap.find_opt name bound with
        | Some kind -> Some kind
        | None ->
            let kind = match expected with Some k -> k | None -> KType in
            add name kind;
            Some kind
      )
    | C.T_con q -> (
        match env.lookup_type (qtexts q) with
        | Some entry -> Some (entry_kind entry)
        | None -> None
      )
    | C.T_tuple items ->
        List.iter (fun item -> ignore (scan bound item (Some KType))) items;
        Some KType
    | C.T_app _ -> (
        match special_core_app t with
        | Some (`Coercible [ first; second ]) ->
            let first_kind =
              match scan bound first None with Some kind -> kind | None -> KType
            in
            let second_kind =
              match scan bound second (Some first_kind) with
              | Some kind -> kind
              | None -> first_kind
            in
            if not (Types.equal_kind first_kind second_kind) then begin
              error t.C.span
                "Coercible expects both arguments to have the same kind, but found %s \
                 and %s"
                (Types.show_kind first_kind) (Types.show_kind second_kind)
            end;
            Some KConstraint
        | Some (`Coercible [ first ]) ->
            let first_kind =
              match scan bound first None with Some kind -> kind | None -> KType
            in
            Some (KArrow (first_kind, KConstraint))
        | Some (`TypeRep [ argument ]) ->
            let kind =
              match scan bound argument None with Some kind -> kind | None -> KType
            in
            if not (kind_allowed_for_type_rep kind) then begin
              error t.C.span "TypeRep expects a type of concrete kind but found %s"
                (Types.show_kind kind)
            end;
            Some KConstraint
        | _ -> (
            let head, args = flatten_ast_app t in
            match head.C.node with
            | C.T_var name when not (SMap.mem (sym name) bound) ->
                let argument_kinds =
                  List.map
                    (fun arg ->
                      match scan bound arg None with Some kind -> kind | None -> KType
                    )
                    args
                in
                let result = match expected with Some kind -> kind | None -> KType in
                add (sym name) (fold_arrows argument_kinds result);
                Some result
            | _ -> (
                match scan bound head None with
                | Some kind ->
                    let rec apply kind args =
                      match args with
                      | [] -> Some kind
                      | arg :: rest -> (
                          match kind with
                          | KArrow (parameter, result) ->
                              ignore (scan bound arg (Some parameter));
                              apply result rest
                          | _ ->
                              List.iter (fun arg -> ignore (scan bound arg None)) args;
                              None
                        )
                    in
                    apply kind args
                | None ->
                    List.iter (fun arg -> ignore (scan bound arg None)) args;
                    None
              )
          )
      )
    | C.T_forall (qvars, body) -> (
        let binders =
          List.map
            (fun ((name, kind) : C.qvar) ->
              let kind =
                match kind with
                | None -> KType
                | Some kind ->
                    convert_kind ~lookup_kind:env.lookup_kind ~relaxed:false t.C.span kind
              in
              if kind_has_constraint kind then begin
                error t.C.span "quantified variable '%s' may not have kind Constraint"
                  (sym name)
              end;
              (sym name, kind)
            )
            qvars
        in
        let bound = extend binders bound in
        let body_kind = scan bound body expected in
        match expected with Some kind -> Some kind | None -> body_kind
      )
    | C.T_qualified (constraints, body) ->
        List.iter (scan_constraint bound) constraints;
        scan bound body expected
    | C.T_kinded (typ, kind) ->
        let kind =
          convert_kind ~lookup_kind:env.lookup_kind ~relaxed:false t.C.span kind
        in
        ignore (scan bound typ (Some kind));
        Some kind
    | C.T_row (items, tail) -> (
        let expected_row =
          match expected with Some kind -> Types.equal_kind kind KRow | None -> false
        in
        let expected_traits =
          match expected with Some kind -> Types.equal_kind kind KTraits | None -> false
        in
        match items with
        | C.Row_fields fields ->
            List.iter (fun (_, field) -> ignore (scan bound field (Some KType))) fields;
            ( match tail with
            | None -> ()
            | Some tail -> ignore (scan bound tail (Some KRow))
            );
            Some KRow
        | C.Row_traits [] -> (
            if expected_row then begin
              ( match tail with
              | None -> ()
              | Some tail -> ignore (scan bound tail (Some KRow))
              );
              Some KRow
            end
            else if expected_traits then begin
              ( match tail with
              | None -> ()
              | Some tail -> ignore (scan bound tail (Some KTraits))
              );
              Some KTraits
            end
            else match tail with None -> None | Some tail -> scan bound tail None
          )
        | C.Row_traits predicates ->
            List.iter
              (fun predicate ->
                ignore (scan bound predicate (Some (KArrow (KType, KConstraint))))
              )
              predicates;
            ( match tail with
            | None -> ()
            | Some tail -> ignore (scan bound tail (Some KTraits))
            );
            Some KTraits
      )
  and scan_constraint bound (c : C.constraint_) =
    match c.C.node with
    | C.C_pred predicate -> ignore (scan bound predicate (Some KConstraint))
    | C.C_lacks (row, members) ->
        let row = sym row in
        List.iter (fun member -> ignore (scan bound member None)) members;
        if not (SMap.mem row bound) then begin
          add row KTraits
        end
    | C.C_forall (qvars, constraints, body) ->
        let binders =
          List.map
            (fun ((name, kind) : C.qvar) ->
              let kind =
                match kind with
                | None -> KType
                | Some kind ->
                    convert_kind ~lookup_kind:env.lookup_kind ~relaxed:false c.C.span kind
              in
              (sym name, kind)
            )
            qvars
        in
        let bound = extend binders bound in
        List.iter (scan_constraint bound) constraints;
        ignore (scan bound body (Some KConstraint))
    | C.C_row_fields (predicate, row) ->
        ignore (scan bound predicate (Some (KArrow (KType, KConstraint))));
        ignore (scan bound row (Some KRow))
  in
  List.iter (fun (typ, expected) -> ignore (scan bound0 typ expected)) roots;
  List.iter (scan_constraint bound0) constraint_roots;
  let names = List.rev !order in
  List.map (fun name -> Types.fresh_binder ~name (Hashtbl.find variables name)) names

let close_signature ~env ~scope ~span (typ : C.typ) : Types.t =
  let binders =
    infer_free_binders ~env ~span ~scope ~roots:[ (typ, Some KType) ] ~constraint_roots:[]
  in
  let free_scope = List.map (fun b -> (b.binder_name, TBound b)) binders in
  let resolved =
    resolve_internal ~env ~scope:(free_scope @ scope) ~active:[] ~depth:0 ~expected:KType
      typ
  in
  collect_proto_lacks resolved;
  let explicit, body = split_leading_forall resolved in
  match binders @ explicit with [] -> body | all -> TForall (all, body)

let signature ?(scope = []) env typ = close_signature ~env ~scope ~span:typ.C.span typ

(** Infer the kinds required by branch-local pattern variables. [qvars] keeps its order
    and explicit kinds are honoured; a qvar without an explicit kind must be inferable
    from the constructor expectations in [roots]. Every returned entry is [(name, kind)].
*)
let infer_pattern_binders ~scope ~env ~span ~roots ~qvars : (string * Types.kind) list =
  let explicit =
    List.map
      (fun ((name, kind) : C.qvar) ->
        let name = sym name in
        match kind with
        | None -> (name, None)
        | Some kind ->
            let kind =
              convert_kind ~lookup_kind:env.lookup_kind ~relaxed:false span kind
            in
            (name, Some kind)
      )
      qvars
  in
  let seed_scope =
    List.fold_left
      (fun scope (name, kind) ->
        match kind with
        | None -> scope
        | Some kind -> (name, TBound (fresh_binder ~name kind)) :: scope
      )
      scope explicit
  in
  let inferred =
    infer_free_binders ~env ~span ~scope:seed_scope
      ~roots:(List.map (fun typ -> (typ, None)) roots)
      ~constraint_roots:[]
  in
  let inferred_kind name =
    match
      List.find_opt
        (fun (binder : Types.binder) -> String.equal binder.binder_name name)
        inferred
    with
    | Some binder -> binder.binder_kind
    | None -> KType
  in
  let qvar_names = List.map fst explicit in
  let resolved_qvars =
    List.map
      (fun (name, kind) ->
        match kind with
        | Some kind -> (name, kind)
        | None ->
            if
              not
                (List.exists
                   (fun (binder : Types.binder) -> String.equal binder.binder_name name)
                   inferred
                )
            then
              error span
                "cannot infer the kind of pattern type variable '%s'; annotate it as \
                 '(forall (%s : Kind). ...)'"
                name name;
            (name, inferred_kind name)
      )
      explicit
  in
  let extra =
    List.filter_map
      (fun (binder : Types.binder) ->
        if List.exists (String.equal binder.binder_name) qvar_names then None
        else Some (binder.binder_name, binder.binder_kind)
      )
      inferred
  in
  resolved_qvars @ extra

(** Resolve an instance head together with its premises, inferring the instance's free
    parameters from both jointly. The result is [binders, premises, head] with the head
    constrained to kind [Constraint]. *)
let instance_signature env ~span (head : C.typ) (premises : C.constraint_ list) :
    Types.binder list * Types.constraint_ list * Types.t =
  let binders =
    infer_free_binders ~env ~span ~scope:[]
      ~roots:[ (head, Some KConstraint) ]
      ~constraint_roots:premises
  in
  let scope = List.map (fun b -> (b.binder_name, TBound b)) binders in
  let head =
    resolve_internal ~env ~scope ~active:[] ~depth:0 ~expected:KConstraint head
  in
  let premises = List.map (resolve_constraint ~env ~scope ~active:[] ~depth:0) premises in
  collect_proto_lacks head;
  List.iter collect_proto_lacks_constraint premises;
  (binders, premises, head)

(* ------------------------------------------------------------------ *)
(* GADT restricted parameters (syntactic positivity input)             *)
(* ------------------------------------------------------------------ *)

module SSet = Set.Make (String)

let rec occurs_free_name bound name (t : C.typ) =
  match t.C.node with
  | C.T_var n -> (not (SSet.mem (sym n) bound)) && String.equal (sym n) name
  | C.T_con _ -> false
  | C.T_tuple items -> List.exists (occurs_free_name bound name) items
  | C.T_app (f, a) -> occurs_free_name bound name f || occurs_free_name bound name a
  | C.T_forall (qvars, body) ->
      let bound = List.fold_left (fun set (n, _) -> SSet.add (sym n) set) bound qvars in
      occurs_free_name bound name body
  | C.T_qualified (constraints, body) ->
      List.exists (occurs_free_constraint bound name) constraints
      || occurs_free_name bound name body
  | C.T_kinded (typ, _) -> occurs_free_name bound name typ
  | C.T_row (items, tail) -> (
      occurs_free_row_items bound name items
      || match tail with None -> false | Some tail -> occurs_free_name bound name tail
    )

and occurs_free_row_items bound name = function
  | C.Row_fields fields ->
      List.exists (fun (_, field) -> occurs_free_name bound name field) fields
  | C.Row_traits predicates -> List.exists (occurs_free_name bound name) predicates

and occurs_free_constraint bound name (c : C.constraint_) =
  match c.C.node with
  | C.C_pred predicate -> occurs_free_name bound name predicate
  | C.C_lacks (row, members) ->
      String.equal (sym row) name || List.exists (occurs_free_name bound name) members
  | C.C_forall (qvars, constraints, body) ->
      let bound = List.fold_left (fun set (n, _) -> SSet.add (sym n) set) bound qvars in
      List.exists (occurs_free_constraint bound name) constraints
      || occurs_free_name bound name body
  | C.C_row_fields (predicate, row) ->
      occurs_free_name bound name predicate || occurs_free_name bound name row

let rec occurs_bound id typ =
  match Types.repr typ with
  | Types.TBound binder -> binder.binder_id = id
  | Types.TSkolem (binder, _) -> binder.binder_id = id
  | Types.TVar _ | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty -> false
  | Types.TApp (function_, argument)
  | Types.TArrow (function_, argument)
  | Types.TTraits_extend (function_, argument) ->
      occurs_bound id function_ || occurs_bound id argument
  | Types.TTuple elements -> List.exists (occurs_bound id) elements
  | Types.TForall (binders, body) ->
      (not (List.exists (fun (binder : Types.binder) -> binder.binder_id = id) binders))
      && occurs_bound id body
  | Types.TQual (constraints, body) ->
      List.exists (Types.exists_constraint_type (occurs_bound id)) constraints
      || occurs_bound id body
  | Types.TRow_extend (_, field, rest) -> occurs_bound id field || occurs_bound id rest

let validate_persist_constructor_conditions span type_name ~explicit ~result_arguments
    conditions =
  let explicit_ids =
    List.map (fun (binder : Types.binder) -> binder.binder_id) explicit
  in
  let bare_existential binder =
    List.mem binder.Types.binder_id explicit_ids
    && not (List.exists (occurs_bound binder.Types.binder_id) result_arguments)
  in
  let reject () =
    error span
      "constructor conditions of the persistent type '%s' may only use 'TypeRep b' and \
       bare-variable 'Persist b' for existential variables b"
      type_name
  in
  List.iter
    (function
      | Types.CPred predicate -> (
          match Types.spine predicate with
          | Types.TCon info, [ argument ] when Types.is_core "TypeRep" info -> (
              match Types.repr argument with
              | Types.TBound binder when bare_existential binder -> ()
              | _ -> reject ()
            )
          | Types.TCon info, [ argument ] when Types.is_core "Persist" info -> (
              match Types.repr argument with
              | Types.TBound binder
                when Types.equal_kind binder.binder_kind Types.KType
                     && bare_existential binder ->
                  ()
              | _ -> reject ()
            )
          | _ -> reject ()
        )
      | Types.CLacks _ | Types.CRowFields _ | Types.CForall _ -> reject ()
      )
    conditions

let rec peel_gadt_prefix (t : C.typ) =
  match t.C.node with
  | C.T_forall (qvars, body) ->
      let bound, constraints, body = peel_gadt_prefix body in
      let bound = List.fold_left (fun set (n, _) -> SSet.add (sym n) set) bound qvars in
      (bound, constraints, body)
  | C.T_qualified (constraints, body) ->
      let bound, rest, body = peel_gadt_prefix body in
      (bound, constraints @ rest, body)
  | C.T_kinded (typ, _) -> peel_gadt_prefix typ
  | _ -> (SSet.empty, [], t)

let rec peel_arrow_result (t : C.typ) =
  match t.C.node with
  | C.T_app (f, rhs) -> (
      match f.C.node with
      | C.T_app (g, _) when is_arrow_con_ast g -> peel_arrow_result rhs
      | _ -> t
    )
  | C.T_kinded (typ, _) -> peel_arrow_result typ
  | _ -> t

let gadt_restricted (def : C.type_def) (params : param list) : bool array =
  let restricted = Array.make (List.length params) false in
  let restrict_occurrences bound typ =
    List.iteri
      (fun index (param : param) ->
        if occurs_free_name bound param.p_name typ then restricted.(index) <- true
      )
      params
  in
  ( match def.type_rhs with
  | C.Record _ -> ()
  | C.Sum constructors ->
      List.iter
        (fun constructor ->
          match constructor with
          | C.Ctor _ -> ()
          | C.Gadt (_, signature) ->
              let bound, constraints, body = peel_gadt_prefix signature in
              let result = peel_arrow_result body in
              let head, args = flatten_ast_app result in
              let head_matches =
                match head.C.node with
                | C.T_con q -> (
                    match List.rev (qtexts q) with
                    | name :: _ -> String.equal name (sym def.type_name)
                    | [] -> false
                  )
                | _ -> false
              in
              if not head_matches then
                Array.fill restricted 0 (Array.length restricted) true
              else begin
                (* Every result index must be the corresponding declared parameter
                   itself. A non-identity index restricts that parameter, and every
                   declared parameter occurring inside that index. *)
                List.iteri
                  (fun position arg ->
                    let identity =
                      position < List.length params
                      &&
                      match arg.C.node with
                      | C.T_var name ->
                          let name = sym name in
                          String.equal name (List.nth params position).p_name
                          && not (SSet.mem name bound)
                      | _ -> false
                    in
                    if not identity then begin
                      if position < List.length params then restricted.(position) <- true;
                      restrict_occurrences bound arg
                    end
                  )
                  args;
                (* Parameters missing from a short result tuple are non-identity. *)
                List.iteri
                  (fun index (_ : param) ->
                    if index >= List.length args then restricted.(index) <- true
                  )
                  params;
                (* A parameter repeated across several result indices is non-linear,
                   even when each individual occurrence is syntactically identity. *)
                List.iteri
                  (fun index (param : param) ->
                    List.iteri
                      (fun position arg ->
                        if position <> index && occurs_free_name bound param.p_name arg
                        then restricted.(index) <- true
                      )
                      args
                  )
                  params;
                (* Constructor constraints force every parameter they mention. *)
                List.iter
                  (fun constraint_ ->
                    List.iteri
                      (fun index (param : param) ->
                        if occurs_free_constraint bound param.p_name constraint_ then
                          restricted.(index) <- true
                      )
                      params
                  )
                  constraints
              end
        )
        constructors
  );
  restricted

(* ------------------------------------------------------------------ *)
(* Variance of nominal data (simple positive validation)               *)
(* ------------------------------------------------------------------ *)

type signs = { pos : bool; neg : bool }

let no_signs = { pos = false; neg = false }
let positive = { pos = true; neg = false }
let negative = { pos = false; neg = true }
let both = { pos = true; neg = true }
let join s1 s2 = { pos = s1.pos || s2.pos; neg = s1.neg || s2.neg }

let variance_signs = function
  | Bivariant -> no_signs
  | Covariant -> positive
  | Contravariant -> negative
  | Invariant -> both

let signs_variance s =
  if s.pos && s.neg then Invariant
  else if s.pos then Covariant
  else if s.neg then Contravariant
  else Bivariant

let flip_signs s = { pos = s.neg; neg = s.pos }

let compose_signs context variance =
  let inner = variance_signs variance in
  if (not inner.pos) && not inner.neg then no_signs
  else if context.pos && context.neg then both
  else if context.pos then inner
  else if context.neg then flip_signs inner
  else no_signs

type occurrence = { signs : signs; nominal : bool }

let no_occurrence = { signs = no_signs; nominal = false }

let join_occurrence left right =
  { signs = join left.signs right.signs; nominal = left.nominal || right.nominal }

let rec mentions_target target (t : Types.t) =
  match Types.repr t with
  | TVar _ | TCon _ | TRow_empty -> false
  | TBound binder | TSkolem (binder, _) -> binder.binder_id = target
  | TApp (head, argument) | TArrow (head, argument) ->
      mentions_target target head || mentions_target target argument
  | TTuple items -> List.exists (mentions_target target) items
  | TForall (_, body) -> mentions_target target body
  | TQual (constraints, body) ->
      List.exists (mentions_constraint_target target) constraints
      || mentions_target target body
  | TRow_extend (_, field, tail) ->
      mentions_target target field || mentions_target target tail
  | TTraits_empty -> false
  | TTraits_extend (member, tail) ->
      mentions_target target member || mentions_target target tail

and mentions_constraint_target target (constraint_ : Types.constraint_) =
  match constraint_ with
  | CPred predicate -> mentions_target target predicate
  | CLacks (row, members) ->
      mentions_target target row || List.exists (mentions_target target) members
  | CForall (_, premises, head) ->
      List.exists (mentions_constraint_target target) premises
      || mentions_target target head
  | CRowFields (head, row) -> mentions_target target head || mentions_target target row

let forced_occurrence = { signs = both; nominal = true }

let rec occurrences target pol rol (t : Types.t) : occurrence =
  match Types.repr t with
  | TVar _ -> no_occurrence
  | TBound binder ->
      if binder.binder_id = target then
        { signs = pol; nominal = (match rol with Types.Nominal -> true | _ -> false) }
      else no_occurrence
  | TSkolem (binder, _) ->
      if binder.binder_id = target then
        { signs = pol; nominal = (match rol with Types.Nominal -> true | _ -> false) }
      else no_occurrence
  | TCon _ -> no_occurrence
  | TApp _ -> application_occurrences target pol rol t
  | TArrow (argument, result) ->
      join_occurrence
        (occurrences target (flip_signs pol) rol argument)
        (occurrences target pol rol result)
  | TTuple items ->
      List.fold_left
        (fun acc item -> join_occurrence acc (occurrences target pol rol item))
        no_occurrence items
  | TForall (_, body) -> occurrences target pol rol body
  | TQual (constraints, body) ->
      let from_constraints =
        List.fold_left
          (fun acc constraint_ ->
            if mentions_constraint_target target constraint_ then
              join_occurrence acc forced_occurrence
            else acc
          )
          no_occurrence constraints
      in
      join_occurrence from_constraints (occurrences target pol rol body)
  | TRow_empty -> no_occurrence
  | TRow_extend (_, field, tail) ->
      join_occurrence (occurrences target pol rol field) (occurrences target pol rol tail)
  | TTraits_empty -> no_occurrence
  | TTraits_extend (member, tail) ->
      join_occurrence (occurrences target pol rol member) (occurrences target pol rol tail)

and application_occurrences target pol rol (t : Types.t) : occurrence =
  let head, args = flatten_t_app t in
  let args = List.mapi (fun index arg -> (index, arg)) args in
  match Types.repr head with
  | TCon info ->
      List.fold_left
        (fun acc (index, arg) ->
          let variance =
            match List.nth_opt info.variances index with
            | Some variance -> variance
            | None -> Invariant
          in
          let argument_role =
            match List.nth_opt info.roles index with
            | Some role -> role
            | None -> Types.Nominal
          in
          let inner_pol = compose_signs pol variance in
          let inner_rol = join_role rol argument_role in
          join_occurrence acc (occurrences target inner_pol inner_rol arg)
        )
        no_occurrence args
  | TBound binder ->
      let head_occurrence =
        if binder.binder_id = target then
          { signs = pol; nominal = (match rol with Types.Nominal -> true | _ -> false) }
        else no_occurrence
      in
      List.fold_left
        (fun acc (_, arg) ->
          join_occurrence acc (occurrences target both Types.Nominal arg)
        )
        head_occurrence args
  | TSkolem (binder, _) ->
      let head_occurrence =
        if binder.binder_id = target then
          { signs = pol; nominal = (match rol with Types.Nominal -> true | _ -> false) }
        else no_occurrence
      in
      List.fold_left
        (fun acc (_, arg) ->
          join_occurrence acc (occurrences target both Types.Nominal arg)
        )
        head_occurrence args
  | _ ->
      let head_occurrence = occurrences target pol rol head in
      List.fold_left
        (fun acc (_, arg) ->
          join_occurrence acc (occurrences target both Types.Nominal arg)
        )
        head_occurrence args

let replace_nth xs index value =
  List.mapi (fun i current -> if i = index then value else current) xs

(* ------------------------------------------------------------------ *)
(* Internal header states                                              *)
(* ------------------------------------------------------------------ *)

type nominal_state = {
  ns_name : string;
  ns_span : Span.t;
  ns_info : Types.tcon_info;
  ns_params : param list;
  ns_layout : nominal_layout;
  ns_persist_marker : bool;
  ns_restricted : bool array;
  mutable ns_ctors : (string * constructor) list;
  mutable ns_fields : (string * Types.t) list;
  mutable ns_variance_types : Types.t list;
  mutable ns_newtype_rhs : (Types.binder list * Types.t) option;
}

type alias_state = {
  as_name : string;
  as_span : Span.t;
  as_params : param list;
  as_raw : C.typ;
  mutable as_body : Types.t option;
  mutable as_kind : Types.kind;
}

type entry_state = Nominal_state of nominal_state | Alias_state of alias_state

let entry_of_state (state : entry_state) : type_entry =
  match state with
  | Nominal_state state ->
      Nominal
        {
          info = state.ns_info;
          layout = state.ns_layout;
          constructors = state.ns_ctors;
          fields = state.ns_fields;
          parameters = param_binders state.ns_params;
          export_variances = List.map export_variance_of_param state.ns_params;
          newtype_rhs = state.ns_newtype_rhs;
          persist_marker = state.ns_persist_marker;
          persistable = None;
        }
  | Alias_state state ->
      let params = param_binders state.as_params in
      let body = match state.as_body with Some body -> body | None -> TRow_empty in
      Alias { params; body; kind = state.as_kind }

type kind_state = {
  ks_name : string;
  ks_span : Span.t;
  ks_stamp : int;
  ks_kind : Types.kind;
  mutable ks_ctors : (string * Types.kind list) list;
}

(* ------------------------------------------------------------------ *)
(* Headers                                                             *)
(* ------------------------------------------------------------------ *)

let next_user_kind_stamp = ref 1_000_000

let fresh_user_kind name =
  let stamp = !next_user_kind_stamp in
  incr next_user_kind_stamp;
  (stamp, KUser (stamp, name))

let builtin_kind = function
  | "Type" -> Some KType
  | "Constraint" -> Some KConstraint
  | "Row" -> Some KRow
  | "Traits" -> Some KTraits
  | _ -> None

let headers ~module_name ~is_stdlib ~imports (program : C.program) : checked_headers =
  let local_types : (string, entry_state) Hashtbl.t = Hashtbl.create 32 in
  let local_kinds : (string, Types.kind) Hashtbl.t = Hashtbl.create 16 in
  let kind_states : (string, kind_state) Hashtbl.t = Hashtbl.create 8 in
  let kind_order : kind_state list ref = ref [] in
  let type_order : (string * C.visibility * entry_state) list ref = ref [] in
  let kind_outputs : (string * C.visibility * Types.kind) list ref = ref [] in
  let alias_states : alias_state list ref = ref [] in
  let nominal_pending :
      (nominal_state * [ `Type of C.type_def | `Newtype of C.newtype_def ]) list ref =
    ref []
  in
  let trait_pending :
      ( nominal_state
      * param list
      * C.constraint_ list
      * (C.name * C.typ * C.expr option) list
      * Span.t
      )
      list
      ref =
    ref []
  in
  let local_key (q : string list) =
    match q with
    | [ name ] -> Some name
    | [ module_; name ] when String.equal module_ module_name -> Some name
    | _ -> None
  in
  let lookup_kind q =
    match local_key q with
    | Some name -> (
        match Hashtbl.find_opt local_kinds name with
        | Some kind -> Some kind
        | None -> imports.lookup_kind q
      )
    | None -> imports.lookup_kind q
  in
  let lookup_type q =
    match local_key q with
    | Some name -> (
        match Hashtbl.find_opt local_types name with
        | Some state -> Some (entry_of_state state)
        | None -> imports.lookup_type q
      )
    | None -> imports.lookup_type q
  in
  let env = { lookup_kind; lookup_type } in
  let add_kind name visibility kind =
    kind_outputs := (name, visibility, kind) :: !kind_outputs
  in
  (* Pass 1: kind names, so that any parameter or constructor kind may refer
     forward to another declaration in this module. *)
  List.iter
    (fun (decl : C.decl) ->
      match decl.C.node with
      | C.D_kind (_, name, _) ->
          let name = sym name in
          let stamp, kind = fresh_user_kind name in
          Hashtbl.replace local_kinds name kind;
          let state =
            {
              ks_name = name;
              ks_span = decl.C.span;
              ks_stamp = stamp;
              ks_kind = kind;
              ks_ctors = [];
            }
          in
          Hashtbl.replace kind_states name state;
          kind_order := state :: !kind_order
      | C.D_builtin (visibility, C.B_kind name) when is_stdlib ->
          let name = sym name in
          let kind =
            match builtin_kind name with
            | Some kind -> kind
            | None -> snd (fresh_user_kind name)
          in
          Hashtbl.replace local_kinds name kind;
          add_kind name visibility kind
      | _ -> ()
    )
    program;
  (* Pass 2: type headers.  Every nominal constructor metadata record is
     allocated before any body is resolved, enabling forward references. *)
  let add_type name visibility state =
    Hashtbl.replace local_types name state;
    type_order := (name, visibility, state) :: !type_order
  in
  let marked_persist = List.exists (fun name -> String.equal (sym name) "Persist") in
  List.iter
    (fun (decl : C.decl) ->
      match decl.C.node with
      | C.D_type (visibility, def) ->
          check_reserved decl.C.span (sym def.type_name);
          let params =
            make_params ~lookup_kind ~relaxed:false ~allow_constraint:false decl.C.span
              def.type_params
          in
          let restricted = gadt_restricted def params in
          let variances =
            List.mapi
              (fun index param ->
                if restricted.(index) then Invariant
                else initial_variance ~builtin:false param
              )
              params
          in
          let roles =
            List.mapi
              (fun index param ->
                if restricted.(index) then Types.Nominal else role_of_param param
              )
              params
          in
          let info =
            Types.make_con ~origin_module:module_name ~visibility ~name:(sym def.type_name)
              ~kind:(fold_param_kinds params KType)
              ~variances ~roles
          in
          let state =
            {
              ns_name = sym def.type_name;
              ns_span = decl.C.span;
              ns_info = info;
              ns_params = params;
              ns_layout = (match def.type_rhs with C.Record _ -> Record | C.Sum _ -> Sum);
              ns_persist_marker = marked_persist def.type_deriving;
              ns_restricted = restricted;
              ns_ctors = [];
              ns_fields = [];
              ns_variance_types = [];
              ns_newtype_rhs = None;
            }
          in
          add_type (sym def.type_name) visibility (Nominal_state state);
          nominal_pending := !nominal_pending @ [ (state, `Type def) ]
      | C.D_newtype (visibility, def) ->
          check_reserved decl.C.span (sym def.newtype_name);
          let params =
            make_params ~lookup_kind ~relaxed:false ~allow_constraint:false decl.C.span
              def.newtype_params
          in
          let variances = List.map (initial_variance ~builtin:false) params in
          let roles = List.map role_of_param params in
          let info =
            Types.make_con ~origin_module:module_name ~visibility
              ~name:(sym def.newtype_name)
              ~kind:(fold_param_kinds params KType)
              ~variances ~roles
          in
          let state =
            {
              ns_name = sym def.newtype_name;
              ns_span = decl.C.span;
              ns_info = info;
              ns_params = params;
              ns_layout = Newtype;
              ns_persist_marker = marked_persist def.newtype_deriving;
              ns_restricted = Array.make (List.length params) false;
              ns_ctors = [];
              ns_fields = [];
              ns_variance_types = [];
              ns_newtype_rhs = None;
            }
          in
          add_type (sym def.newtype_name) visibility (Nominal_state state);
          nominal_pending := !nominal_pending @ [ (state, `Newtype def) ]
      | C.D_alias (visibility, name, params, body) ->
          check_reserved decl.C.span (sym name);
          if visibility = C.Public_opaque then begin
            error decl.C.span
              "a transparent alias cannot be declared 'pub opaque'; only opaque nominal \
               type/newtype declarations have a representation boundary"
          end;
          let params =
            make_params ~lookup_kind ~relaxed:false ~allow_constraint:false decl.C.span
              params
          in
          let state =
            {
              as_name = sym name;
              as_span = decl.C.span;
              as_params = params;
              as_raw = body;
              as_body = None;
              as_kind = KType;
            }
          in
          Hashtbl.replace local_types (sym name) (Alias_state state);
          alias_states := state :: !alias_states;
          add_type (sym name) visibility (Alias_state state)
      | C.D_trait (visibility, supers, name, params, _fundeps, members) ->
          check_reserved decl.C.span (sym name);
          let params =
            make_params ~lookup_kind ~relaxed:false ~allow_constraint:false decl.C.span
              params
          in
          let variances = List.map (fun _ -> Invariant) params in
          let roles = List.map (fun _ -> Types.Nominal) params in
          let info =
            Types.make_con ~origin_module:module_name ~visibility ~name:(sym name)
              ~kind:(fold_param_kinds params KConstraint)
              ~variances ~roles
          in
          let state =
            {
              ns_name = sym name;
              ns_span = decl.C.span;
              ns_info = info;
              ns_params = params;
              ns_layout = Abstract;
              ns_persist_marker = false;
              ns_restricted = Array.make (List.length params) false;
              ns_ctors = [];
              ns_fields = [];
              ns_variance_types = [];
              ns_newtype_rhs = None;
            }
          in
          add_type (sym name) visibility (Nominal_state state);
          trait_pending :=
            !trait_pending @ [ (state, params, supers, members, decl.C.span) ]
      | C.D_builtin (visibility, C.B_type (name, params, result_kind, deriving)) ->
          let params =
            make_params ~lookup_kind ~relaxed:true ~allow_constraint:true decl.C.span
              params
          in
          let result_kind =
            convert_kind ~lookup_kind ~relaxed:true decl.C.span result_kind
          in
          let info =
            Types.make_con ~origin_module:module_name ~visibility ~name:(sym name)
              ~kind:(fold_param_kinds params result_kind)
              ~variances:
                (List.map (fun param -> initial_variance ~builtin:true param) params)
              ~roles:(builtin_type_roles (sym name) params)
          in
          let state =
            {
              ns_name = sym name;
              ns_span = decl.C.span;
              ns_info = info;
              ns_params = params;
              ns_layout = Abstract;
              ns_persist_marker = marked_persist deriving;
              ns_restricted = Array.make (List.length params) false;
              ns_ctors = [];
              ns_fields = [];
              ns_variance_types = [];
              ns_newtype_rhs = None;
            }
          in
          add_type (sym name) visibility (Nominal_state state)
      | C.D_builtin (visibility, C.B_trait (name, params)) ->
          let params =
            make_params ~lookup_kind ~relaxed:true ~allow_constraint:true decl.C.span
              params
          in
          let info =
            Types.make_con ~origin_module:module_name ~visibility ~name:(sym name)
              ~kind:(fold_param_kinds params KConstraint)
              ~variances:(List.map (fun _ -> Invariant) params)
              ~roles:(List.map (fun _ -> Types.Nominal) params)
          in
          let state =
            {
              ns_name = sym name;
              ns_span = decl.C.span;
              ns_info = info;
              ns_params = params;
              ns_layout = Abstract;
              ns_persist_marker = false;
              ns_restricted = Array.make (List.length params) false;
              ns_ctors = [];
              ns_fields = [];
              ns_variance_types = [];
              ns_newtype_rhs = None;
            }
          in
          add_type (sym name) visibility (Nominal_state state)
      | C.D_kind (visibility, name, constructors) ->
          let state = Hashtbl.find kind_states (sym name) in
          let converted =
            List.map
              (fun (constructor, argument_kinds) ->
                ( sym constructor,
                  List.map
                    (fun kind -> convert_kind ~lookup_kind ~relaxed:false decl.C.span kind)
                    argument_kinds
                )
              )
              constructors
          in
          state.ks_ctors <- converted;
          add_kind state.ks_name visibility state.ks_kind;
          List.iter
            (fun (constructor, argument_kinds) ->
              check_reserved decl.C.span constructor;
              let info =
                Types.make_con ~origin_module:module_name ~visibility ~name:constructor
                  ~kind:(fold_arrows argument_kinds state.ks_kind)
                  ~variances:(List.map (fun _ -> Invariant) argument_kinds)
                  ~roles:(List.map (fun _ -> Types.Nominal) argument_kinds)
              in
              let entry_state =
                Nominal_state
                  {
                    ns_name = constructor;
                    ns_span = decl.C.span;
                    ns_info = info;
                    ns_params = [];
                    ns_layout = Abstract;
                    ns_persist_marker = false;
                    ns_restricted = [||];
                    ns_ctors = [];
                    ns_fields = [];
                    ns_variance_types = [];
                    ns_newtype_rhs = None;
                  }
              in
              add_type constructor visibility entry_state
            )
            converted
      | C.D_use _ | C.D_val _ | C.D_let _ | C.D_impl _ | C.D_open _ | C.D_extend _
      | C.D_override _ | C.D_pattern _
      | C.D_builtin (_, (C.B_kind _ | C.B_val _)) ->
          ()
    )
    program;
  (* Validate inductive kind declarations: no empty kinds, only Type or a
     declared user kind as constructor arguments, and a finite closed ground
     term reachable through a base constructor. *)
  let kind_list = List.rev !kind_order in
  List.iter
    (fun state ->
      if state.ks_ctors = [] then begin
        error state.ks_span "kind '%s' has no constructors" state.ks_name
      end;
      List.iter
        (fun (constructor, arguments) ->
          List.iter
            (function
              | KType | KUser _ -> ()
              | KArrow _ ->
                  error state.ks_span
                    "constructor '%s' of kind '%s' takes a function-kind argument; only \
                     Type or a declared kind is permitted"
                    constructor state.ks_name
              | KConstraint ->
                  error state.ks_span
                    "constructor '%s' of kind '%s' takes a Constraint argument"
                    constructor state.ks_name
              | KRow | KTraits ->
                  error state.ks_span
                    "constructor '%s' of kind '%s' takes a row-kind argument" constructor
                    state.ks_name
              )
            arguments
        )
        state.ks_ctors
    )
    kind_list;
  let local_stamps = Hashtbl.create 8 in
  List.iter (fun state -> Hashtbl.replace local_stamps state.ks_stamp ()) kind_list;
  let inhabited = Hashtbl.create 8 in
  List.iter (fun state -> Hashtbl.replace inhabited state.ks_stamp false) kind_list;
  let continue = ref true in
  while !continue do
    continue := false;
    List.iter
      (fun state ->
        if not (Hashtbl.find inhabited state.ks_stamp) then
          let has_base =
            List.exists
              (fun (_, arguments) ->
                List.for_all
                  (function
                    | KType -> true
                    | KUser (stamp, _) ->
                        if Hashtbl.mem local_stamps stamp then
                          Hashtbl.find inhabited stamp
                        else true
                    | KArrow _ | KConstraint | KRow | KTraits -> false
                    )
                  arguments
              )
              state.ks_ctors
          in
          if has_base then begin
            Hashtbl.replace inhabited state.ks_stamp true;
            continue := true
          end
      )
      kind_list
  done;
  List.iter
    (fun state ->
      if not (Hashtbl.find inhabited state.ks_stamp) then
        error state.ks_span
          "kind '%s' has no finite closed ground term (no inductive base case)"
          state.ks_name
    )
    kind_list;
  (* Resolve aliases in dependency order.  [Scc.groups] emits dependencies
     first, so every alias body sees complete dependency bodies; a group with
     more than one member (or a self edge) is a cycle and is rejected even if
     the alias is never used. *)
  let alias_states_ordered = List.rev !alias_states in
  let alias_by_name = Hashtbl.create 8 in
  List.iter
    (fun (state : alias_state) -> Hashtbl.replace alias_by_name state.as_name state)
    alias_states_ordered;
  let alias_dependencies name =
    let state = Hashtbl.find alias_by_name name in
    let rec of_typ acc (t : C.typ) =
      match t.C.node with
      | C.T_con q -> (
          match local_key (qtexts q) with
          | Some dependency when Hashtbl.mem alias_by_name dependency -> dependency :: acc
          | _ -> acc
        )
      | C.T_var _ -> acc
      | C.T_tuple items -> List.fold_left of_typ acc items
      | C.T_app (f, a) -> of_typ (of_typ acc f) a
      | C.T_forall (_, body) -> of_typ acc body
      | C.T_kinded (typ, _) -> of_typ acc typ
      | C.T_qualified (constraints, body) ->
          let acc = List.fold_left of_constraint acc constraints in
          of_typ acc body
      | C.T_row (items, tail) -> (
          let acc =
            match items with
            | C.Row_fields fields ->
                List.fold_left (fun acc (_, field) -> of_typ acc field) acc fields
            | C.Row_traits predicates -> List.fold_left of_typ acc predicates
          in
          match tail with None -> acc | Some tail -> of_typ acc tail
        )
    and of_constraint acc (c : C.constraint_) =
      match c.C.node with
      | C.C_pred predicate -> of_typ acc predicate
      | C.C_lacks (_, members) -> List.fold_left of_typ acc members
      | C.C_forall (_, constraints, body) ->
          let acc = List.fold_left of_constraint acc constraints in
          of_typ acc body
      | C.C_row_fields (predicate, row) -> of_typ (of_typ acc predicate) row
    in
    List.sort_uniq String.compare (of_typ [] state.as_raw)
  in
  let alias_names =
    List.map (fun (state : alias_state) -> state.as_name) alias_states_ordered
  in
  let alias_groups = Scc.groups alias_dependencies alias_names in
  List.iter
    (fun group ->
      match group with
      | [] -> ()
      | [ name ] ->
          let state = Hashtbl.find alias_by_name name in
          if List.exists (String.equal name) (alias_dependencies name) then begin
            error state.as_span "cyclic type alias involving '%s'" name
          end;
          let scope = params_scope state.as_params in
          let body =
            resolve_internal ~env ~scope ~active:[ name ] ~depth:0 state.as_raw
          in
          state.as_body <- Some body;
          state.as_kind <- Types.kind_of body
      | name :: _ ->
          let state = Hashtbl.find alias_by_name name in
          error state.as_span "cyclic type alias involving '%s'" name
    )
    alias_groups;
  (* Resolve nominal bodies.  All constructor names share one module-wide
     runtime namespace used by the interface summary. *)
  let constructor_names : (string, string) Hashtbl.t = Hashtbl.create 16 in
  let register_constructor span owner name =
    if Hashtbl.mem constructor_names name then begin
      error span "duplicate constructor name '%s' (already declared by '%s')" name
        (Hashtbl.find constructor_names name)
    end;
    Hashtbl.add constructor_names name owner
  in
  let resolve_nominal state definition =
    let scope = params_scope state.ns_params in
    match definition with
    | `Type def -> (
        match def.C.type_rhs with
        | C.Record fields ->
            let seen = Hashtbl.create (max 4 (List.length fields)) in
            let raw_types, schemes =
              List.fold_left
                (fun (raw_types, schemes) (name, typ) ->
                  let name = sym name in
                  if Hashtbl.mem seen name then begin
                    error state.ns_span "duplicate field '%s' in the declaration of '%s'"
                      name state.ns_name
                  end;
                  Hashtbl.add seen name ();
                  let field_type =
                    resolve_internal ~env ~scope ~active:[] ~depth:0 ~expected:KType typ
                  in
                  let scheme =
                    quantify state.ns_params
                      (TArrow (con_app state.ns_info state.ns_params, field_type))
                  in
                  (field_type :: raw_types, (name, scheme) :: schemes)
                )
                ([], []) fields
            in
            state.ns_fields <- List.rev schemes;
            state.ns_variance_types <- List.rev raw_types
        | C.Sum constructors ->
            let variance_types = ref [] in
            let schemes =
              List.map
                (fun constructor ->
                  match constructor with
                  | C.Ctor (name, arguments) ->
                      let name = sym name in
                      register_constructor state.ns_span state.ns_name name;
                      let arguments =
                        List.map
                          (resolve_internal ~env ~scope ~active:[] ~depth:0
                             ~expected:KType
                          )
                          arguments
                      in
                      variance_types := List.rev_append arguments !variance_types;
                      let result = con_app state.ns_info state.ns_params in
                      let scheme =
                        quantify state.ns_params (arrow_chain arguments result)
                      in
                      (name, { scheme; owner = state.ns_info; gadt = false })
                  | C.Gadt (name, signature) ->
                      let name = sym name in
                      register_constructor state.ns_span state.ns_name name;
                      let resolved =
                        resolve_internal ~env ~scope ~active:[] ~depth:0 ~expected:KType
                          signature
                      in
                      let explicit, conditions, body = Types.peel resolved in
                      let arguments, result = split_arrows body in
                      if state.ns_persist_marker then
                        validate_persist_constructor_conditions state.ns_span
                          state.ns_name ~explicit
                          ~result_arguments:
                            (let _, result_arguments = flatten_t_app result in
                             result_arguments
                            )
                          conditions;
                      variance_types := List.rev_append arguments !variance_types;
                      let head, result_arguments = flatten_t_app result in
                      ( match head with
                      | TCon info when info.stamp = state.ns_info.stamp -> ()
                      | _ ->
                          error state.ns_span
                            "constructor '%s' does not return the declared type '%s'" name
                            state.ns_name
                      );
                      if List.length result_arguments <> List.length state.ns_params then begin
                        error state.ns_span
                          "constructor '%s' returns '%s' with %d argument(s), but the \
                           type declares %d parameter(s)"
                          name state.ns_name
                          (List.length result_arguments)
                          (List.length state.ns_params)
                      end;
                      let binders = param_binders state.ns_params @ explicit in
                      let body = Types.qualify conditions body in
                      let scheme =
                        match binders with [] -> body | _ -> TForall (binders, body)
                      in
                      (name, { scheme; owner = state.ns_info; gadt = true })
                )
                constructors
            in
            state.ns_ctors <- schemes;
            state.ns_fields <- [];
            state.ns_variance_types <- List.rev !variance_types
      )
    | `Newtype def ->
        let constructor = sym def.C.newtype_ctor in
        register_constructor state.ns_span state.ns_name constructor;
        let payload =
          resolve_internal ~env ~scope ~active:[] ~depth:0 ~expected:KType
            def.C.newtype_payload
        in
        let result = con_app state.ns_info state.ns_params in
        let scheme = quantify state.ns_params (TArrow (payload, result)) in
        state.ns_ctors <-
          [ (constructor, { scheme; owner = state.ns_info; gadt = false }) ];
        state.ns_fields <- [];
        state.ns_variance_types <- [ payload ];
        state.ns_newtype_rhs <- Some (param_binders state.ns_params, payload)
  in
  let nominal_by_name :
      ( string,
        nominal_state * [ `Type of C.type_def | `Newtype of C.newtype_def ]
      )
      Hashtbl.t =
    Hashtbl.create 16
  in
  List.iter
    (fun (state, definition) ->
      Hashtbl.replace nominal_by_name state.ns_name (state, definition)
    )
    !nominal_pending;
  let rec type_dependencies acc (t : C.typ) =
    match t.C.node with
    | C.T_con q -> (
        match local_key (qtexts q) with
        | Some name when Hashtbl.mem nominal_by_name name -> name :: acc
        | _ -> acc
      )
    | C.T_var _ -> acc
    | C.T_tuple items -> List.fold_left type_dependencies acc items
    | C.T_app (f, a) -> type_dependencies (type_dependencies acc f) a
    | C.T_forall (_, body) -> type_dependencies acc body
    | C.T_kinded (typ, _) -> type_dependencies acc typ
    | C.T_qualified (constraints, body) ->
        type_dependencies (List.fold_left constraint_dependencies acc constraints) body
    | C.T_row (items, tail) -> (
        let acc =
          match items with
          | C.Row_fields fields ->
              List.fold_left
                (fun acc (_, field) -> type_dependencies acc field)
                acc fields
          | C.Row_traits predicates -> List.fold_left type_dependencies acc predicates
        in
        match tail with None -> acc | Some tail -> type_dependencies acc tail
      )
  and constraint_dependencies acc (c : C.constraint_) =
    match c.C.node with
    | C.C_pred predicate -> type_dependencies acc predicate
    | C.C_lacks (_, members) -> List.fold_left type_dependencies acc members
    | C.C_forall (_, constraints, body) ->
        type_dependencies (List.fold_left constraint_dependencies acc constraints) body
    | C.C_row_fields (predicate, row) ->
        type_dependencies (type_dependencies acc predicate) row
  in
  let nominal_dependencies name =
    let _, definition = Hashtbl.find nominal_by_name name in
    let acc =
      match definition with
      | `Type def -> (
          match def.C.type_rhs with
          | C.Record fields ->
              List.fold_left (fun acc (_, typ) -> type_dependencies acc typ) [] fields
          | C.Sum constructors ->
              List.fold_left
                (fun acc constructor ->
                  match constructor with
                  | C.Ctor (_, arguments) ->
                      List.fold_left type_dependencies acc arguments
                  | C.Gadt (_, signature) -> type_dependencies acc signature
                )
                [] constructors
        )
      | `Newtype def -> type_dependencies [] def.C.newtype_payload
    in
    List.sort_uniq String.compare acc
  in
  let nominal_names = List.map (fun (state, _) -> state.ns_name) !nominal_pending in
  let nominal_groups = Scc.groups nominal_dependencies nominal_names in
  List.iter
    (fun group ->
      List.iter
        (fun name ->
          let state, definition = Hashtbl.find nominal_by_name name in
          resolve_nominal state definition
        )
        group
    )
    nominal_groups;
  (* Recompute the SCC ordering from the resolved field and constructor
     argument types: alias expansion may have introduced a nominal constructor
     that was not syntactically present in the declaration source. *)
  let nominal_by_stamp : (int, nominal_state) Hashtbl.t = Hashtbl.create 16 in
  List.iter
    (fun (state, _) -> Hashtbl.replace nominal_by_stamp state.ns_info.stamp state)
    !nominal_pending;
  let rec resolved_dependencies_of_type acc (t : Types.t) =
    match Types.repr t with
    | TCon info -> (
        match Hashtbl.find_opt nominal_by_stamp info.stamp with
        | Some state -> state.ns_name :: acc
        | None -> acc
      )
    | TApp (f, a) -> resolved_dependencies_of_type (resolved_dependencies_of_type acc f) a
    | TArrow (argument, result) ->
        resolved_dependencies_of_type (resolved_dependencies_of_type acc argument) result
    | TTuple items -> List.fold_left resolved_dependencies_of_type acc items
    | TForall (_, body) -> resolved_dependencies_of_type acc body
    | TQual (constraints, body) ->
        let acc = ref acc in
        List.iter
          (Types.iter_constraint_types (fun typ ->
               acc := resolved_dependencies_of_type !acc typ
           )
          )
          constraints;
        resolved_dependencies_of_type !acc body
    | TRow_extend (_, field, tail) ->
        resolved_dependencies_of_type (resolved_dependencies_of_type acc field) tail
    | TTraits_extend (member, tail) ->
        resolved_dependencies_of_type (resolved_dependencies_of_type acc member) tail
    | TVar _ | TBound _ | TSkolem _ | TRow_empty | TTraits_empty -> acc
  in
  let resolved_nominal_dependencies name =
    let state, _ = Hashtbl.find nominal_by_name name in
    List.sort_uniq String.compare
      (List.fold_left resolved_dependencies_of_type [] state.ns_variance_types)
  in
  let resolved_nominal_groups = Scc.groups resolved_nominal_dependencies nominal_names in
  (* Reject unguarded newtype recursion.  A newtype occurrence is guarded only
     below a concrete data/function constructor; bare applications of type
     variables do not guard. *)
  let newtypes_by_stamp : (int, nominal_state) Hashtbl.t = Hashtbl.create 8 in
  let newtype_names = ref [] in
  List.iter
    (fun (state, _) ->
      if state.ns_layout = Newtype && state.ns_newtype_rhs <> None then begin
        Hashtbl.replace newtypes_by_stamp state.ns_info.stamp state;
        newtype_names := state.ns_name :: !newtype_names
      end
    )
    !nominal_pending;
  let newtype_names = List.sort_uniq String.compare !newtype_names in
  let unguarded_dependencies name =
    let state, _ = Hashtbl.find nominal_by_name name in
    match state.ns_newtype_rhs with
    | None -> []
    | Some (_, payload) ->
        let edges = ref [] in
        let rec visit (t : Types.t) =
          match Types.repr t with
          | TCon info -> (
              match Hashtbl.find_opt newtypes_by_stamp info.stamp with
              | Some target -> edges := target.ns_name :: !edges
              | None -> ()
            )
          | TApp _ -> (
              let head, args = flatten_t_app t in
              ( match Types.repr head with
              | TCon info -> (
                  match Hashtbl.find_opt newtypes_by_stamp info.stamp with
                  | Some target -> edges := target.ns_name :: !edges
                  | None -> ()
                )
              | _ -> ()
              );
              (* Concrete constructor heads guard the whole application;
                 variable heads do not, so their arguments stay uninterrupted. *)
              match Types.repr head with
              | TCon info when not (Hashtbl.mem newtypes_by_stamp info.stamp) -> ()
              | _ -> List.iter visit args
            )
          | TForall (_, body) -> visit body
          | TQual (_, body) -> visit body
          | TRow_extend (_, field, tail) ->
              visit field;
              visit tail
          | TTraits_extend (member, tail) ->
              visit member;
              visit tail
          | TVar _ | TBound _ | TSkolem _ | TArrow _ | TTuple _ | TRow_empty
          | TTraits_empty ->
              ()
        in
        visit payload;
        List.sort_uniq String.compare !edges
  in
  let colours = Hashtbl.create 8 in
  let rec check_acyclic path name =
    match Hashtbl.find_opt colours name with
    | Some 1 ->
        let state, _ = Hashtbl.find nominal_by_name name in
        let cycle = String.concat " -> " (List.rev (name :: path)) in
        error state.ns_span
          "newtype '%s' has an unguarded recursive occurrence (cycle: %s)" name cycle
    | Some 2 -> ()
    | _ ->
        Hashtbl.replace colours name 1;
        List.iter (check_acyclic (name :: path)) (unguarded_dependencies name);
        Hashtbl.replace colours name 2
  in
  List.iter (check_acyclic []) newtype_names;
  (* Variance and role metadata are proved jointly, SCC by SCC: dependencies are
     fully proved before their users, and inside a mutually recursive group every
     member starts at the corresponding bottom. *)
  let compute_occurrence state index =
    let target = (List.nth state.ns_params index).p_binder.binder_id in
    List.fold_left
      (fun acc field ->
        join_occurrence acc (occurrences target positive Types.Representational field)
      )
      no_occurrence state.ns_variance_types
  in
  List.iter
    (fun group ->
      let members =
        List.map (fun name -> fst (Hashtbl.find nominal_by_name name)) group
      in
      List.iter
        (fun state ->
          List.iteri
            (fun index (param : param) ->
              let variance =
                if state.ns_restricted.(index) then Invariant
                else
                  match param.p_decl with
                  | C.Invariant -> Invariant
                  | C.Covariant -> Covariant
                  | C.Contravariant -> Contravariant
                  | C.Infer -> Bivariant
              in
              let role =
                if state.ns_restricted.(index) then Types.Nominal else role_of_param param
              in
              state.ns_info.variances <-
                replace_nth state.ns_info.variances index variance;
              state.ns_info.roles <- replace_nth state.ns_info.roles index role;
              if state.ns_restricted.(index) then
                match param.p_decl with
                | C.Covariant | C.Contravariant ->
                    error state.ns_span
                      "GADT index parameter '%s' of '%s' is restricted and must be \
                       invariant"
                      param.p_name state.ns_name
                | C.Infer | C.Invariant -> ()
            )
            state.ns_params
        )
        members;
      let changed = ref true in
      let iterations = ref 0 in
      let max_iterations = (8 * (List.length members + 1)) + 8 in
      while !changed && !iterations < max_iterations do
        changed := false;
        incr iterations;
        List.iter
          (fun state ->
            List.iteri
              (fun index (param : param) ->
                let found = compute_occurrence state index in
                let old_variance = List.nth state.ns_info.variances index in
                let desired_variance =
                  if state.ns_restricted.(index) then Invariant
                  else
                    match param.p_decl with
                    | C.Invariant -> Invariant
                    | C.Covariant ->
                        if found.signs.neg then begin
                          error state.ns_span
                            "type parameter '%s' of '%s' is declared covariant but \
                             occurs in a contravariant position"
                            param.p_name state.ns_name
                        end;
                        Covariant
                    | C.Contravariant ->
                        if found.signs.pos then begin
                          error state.ns_span
                            "type parameter '%s' of '%s' is declared contravariant but \
                             occurs in a covariant position"
                            param.p_name state.ns_name
                        end;
                        Contravariant
                    | C.Infer ->
                        signs_variance (join (variance_signs old_variance) found.signs)
                in
                if desired_variance <> old_variance then begin
                  state.ns_info.variances <-
                    replace_nth state.ns_info.variances index desired_variance;
                  changed := true
                end;
                let old_role = List.nth state.ns_info.roles index in
                let desired_role =
                  if found.nominal then join_role old_role Types.Nominal
                  else if state.ns_restricted.(index) then Types.Nominal
                  else old_role
                in
                if desired_role <> old_role then begin
                  state.ns_info.roles <-
                    replace_nth state.ns_info.roles index desired_role;
                  changed := true
                end
              )
              state.ns_params
          )
          members
      done;
      if !changed then
        match members with
        | state :: _ ->
            error state.ns_span
              "variance and role inference did not converge for the recursive \
               declaration group of '%s'"
              state.ns_name
        | [] -> ()
    )
    resolved_nominal_groups;
  (* Trait declarations: superclass and member signatures. *)
  List.iter
    (fun (_state, params, supers, members, span) ->
      let scope = params_scope params in
      List.iter
        (fun constraint_ ->
          ignore (resolve_constraint ~env ~scope ~active:[] ~depth:0 constraint_)
        )
        supers;
      List.iter
        (fun (_name, typ, _default) -> ignore (close_signature ~env ~scope ~span typ))
        members
    )
    !trait_pending;
  (* User-facing signatures: standalone values and annotated patterns. *)
  List.iter
    (fun (decl : C.decl) ->
      match decl.C.node with
      | C.D_val (_, _, typ) ->
          ignore (close_signature ~env ~scope:[] ~span:decl.C.span typ)
      | C.D_pattern (_, _, _, Some typ, _) ->
          ignore (close_signature ~env ~scope:[] ~span:decl.C.span typ)
      | C.D_builtin (_, C.B_val (_, typ, _)) when not is_stdlib ->
          ignore (close_signature ~env ~scope:[] ~span:decl.C.span typ)
      | _ -> ()
    )
    program;
  let types =
    List.map
      (fun (name, visibility, state) -> { name; visibility; entry = entry_of_state state })
      (List.rev !type_order)
  in
  let kinds = List.rev !kind_outputs in
  { env; kinds; types }
