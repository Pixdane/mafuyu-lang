(** Shared front-end pattern compiler.

    Surface patterns (including bidirectional pattern synonyms, total views and partial
    views) are resolved against the same scopes {!Infer} used, lowered into the
    deterministic {!Decision_ir}, and checked with a Lower-Your-Guards style coverage
    analysis. The compiler never mutates the type graph: GADT constructor reachability is
    decided on a private clone of the scrutinee type. *)

module C = Core_ast
module D = Decision_ir

type constructor = { runtime : D.constructor; signature : Kind.constructor }

type nominal = {
  constructors : constructor list;
  fields : (string * Types.t) list;
  visibility : C.visibility;
  owner : string;
  layout : Kind.nominal_layout;
}

type scope = {
  resolve_value : string list -> D.global option;
  resolve_constructor : string list -> constructor option;
  resolve_pattern : string list -> D.global option;
}

type definition = {
  params : Symbol.t list;
  scheme : Types.t;
  rhs : Typed_ast.pattern_rhs;
}

type env = {
  current : string;
  scope : string -> scope;
  nominal : int -> nominal option;
  definition : D.global -> definition;
  promoted : Types.kind -> Types.tcon_info list;
      (** Closed [KUser] constructor heads for type-pattern exhaustiveness. *)
}

exception Error of Diagnostic.t

let error span fmt =
  Printf.ksprintf
    (fun message -> raise (Error (Diagnostic.make Diagnostic.Pattern span message)))
    fmt

let text = Symbol.text
let qtexts (q : C.qname) = List.map text q

(* Evidence locals use names source pattern binders cannot spell. *)
let evidence_key id = "$ev" ^ string_of_int id
let scope_opt env module_name = try Some (env.scope module_name) with Not_found -> None
let definition_opt env global = try Some (env.definition global) with Not_found -> None

(* ------------------------------------------------------------------ *)
(* Type inspection                                                     *)
(* ------------------------------------------------------------------ *)

let split_arrows ty =
  let rec go acc ty =
    match Types.repr ty with
    | Types.TArrow (domain, codomain) -> go (domain :: acc) codomain
    | rest -> (List.rev acc, rest)
  in
  go [] ty

let nominal_of_typ env ty =
  let head, _arguments = Types.spine (Types.repr ty) in
  match Types.repr head with Types.TCon info -> env.nominal info.stamp | _ -> None

let prim_app_arg name ty =
  match Types.repr ty with
  | Types.TApp (head, argument) -> (
      match Types.repr head with
      | Types.TCon info when String.equal info.name name -> Some argument
      | _ -> None
    )
  | _ -> None

(** Row entries outermost first, including duplicate (shadowing) labels. *)
let row_entries row =
  let rec go acc ty =
    match Types.repr ty with
    | Types.TRow_extend (label, field, rest) -> go ((label, field) :: acc) rest
    | Types.TRow_empty -> (List.rev acc, true)
    | _ -> (List.rev acc, false)
  in
  go [] row

let rec row_field row label =
  match Types.repr row with
  | Types.TRow_extend (current, field, rest) ->
      if Symbol.equal current label then Some field else row_field rest label
  | _ -> None

let row_remove row label =
  let rec go ty =
    match Types.repr ty with
    | Types.TRow_extend (current, field, rest) ->
        if Symbol.equal current label then Some (field, rest)
        else
          Option.map
            (fun (found, remaining) ->
              (found, Types.TRow_extend (current, field, remaining))
            )
            (go rest)
    | _ -> None
  in
  go row

let variant_row ty = prim_app_arg "Variant" ty

let variant_parts ty label =
  match variant_row ty with
  | None -> None
  | Some row -> (
      match row_remove row label with
      | Some (field, rest) -> (
          match Types.repr ty with
          | Types.TApp (head, _) -> Some (field, Types.TApp (head, rest))
          | _ -> Some (field, ty)
        )
      | None -> None
    )

let primitive_name ty =
  match Types.repr ty with Types.TCon info -> Some info.name | _ -> None

let constructor_owner (constructor : constructor) : Types.tcon_info =
  constructor.signature.Kind.owner

let constructor_stamp constructor = (constructor_owner constructor).Types.stamp

(* ------------------------------------------------------------------ *)
(* Non-mutating GADT feasibility                                       *)
(* ------------------------------------------------------------------ *)

(** Clone every touchable metavariable and rigid skolem of the scrutinee to a fresh
    metavariable, preserving sharing between repeated occurrences. Nothing in the original
    type graph is linked, so constructor feasibility checks are independent of each other
    and of the branch currently being checked. *)
let clone_for_check ty =
  let mapping = Hashtbl.create 16 in
  let find_or_add key kind lacks =
    match Hashtbl.find_opt mapping key with
    | Some cloned -> cloned
    | None ->
        let cloned = Types.fresh ~level:0 kind in
        ( match cloned with
        | Types.TVar cell when lacks <> [] -> Types.set_proto_lacks cell lacks
        | _ -> ()
        );
        Hashtbl.add mapping key cloned;
        cloned
  in
  let rec go ty =
    match Types.repr ty with
    | Types.TVar cell -> find_or_add (0, cell.id) cell.kind cell.proto_lacks
    | Types.TSkolem (binder, _) ->
        find_or_add (1, binder.binder_id) binder.binder_kind binder.proto_lacks
    | Types.TBound _ | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty -> ty
    | Types.TApp (head, argument) -> Types.TApp (go head, go argument)
    | Types.TArrow (domain, codomain) -> Types.TArrow (go domain, go codomain)
    | Types.TTuple elements -> Types.TTuple (List.map go elements)
    | Types.TForall (binders, body) -> Types.TForall (binders, go body)
    | Types.TQual (constraints, body) ->
        Types.TQual (List.map (Types.map_constraint_types go) constraints, go body)
    | Types.TRow_extend (label, field, rest) ->
        Types.TRow_extend (label, go field, go rest)
    | Types.TTraits_extend (protocol, rest) -> Types.TTraits_extend (go protocol, go rest)
  in
  go ty

let instantiate_signature scheme =
  Types.instantiate ~level:0 scheme |> Types.strip_qualification

(** Returns the constructor argument types instantiated under the unification that made
    the constructor reachable. [None] means a concrete clash. *)
let feasible _env scrutinee (signature : Kind.constructor) =
  let instantiated = instantiate_signature signature.scheme in
  let arguments, result = split_arrows instantiated in
  let cloned = clone_for_check scrutinee in
  match Unify.unify ~gadt_level:0 cloned result with
  | Ok () -> Some arguments
  | Error Unify.Blocked -> Some arguments
  | Error (Unify.Clash _) -> None

let nominal_is_hidden env (nominal : nominal) =
  (not (String.equal nominal.owner env.current))
  &&
  match nominal.visibility with
  | C.Public -> false
  | C.Public_opaque | C.Private -> true

let is_nominal_record env ty =
  match prim_app_arg "Rec" ty with
  | Some _ -> false
  | None -> (
      match nominal_of_typ env ty with
      | Some nominal -> nominal.layout = Kind.Record && not (nominal_is_hidden env nominal)
      | None -> false
    )

(** Field schemes of a nominal record are [forall params. Rec params -> field], so the
    coverage type is the codomain after unifying the domain with the record type under
    inspection. Both sides of that unification are private copies. *)
let nominal_field_type _env record_ty scheme =
  let instantiated = instantiate_signature scheme in
  match Types.repr instantiated with
  | Types.TArrow (domain, codomain) -> (
      let cloned = clone_for_check record_ty in
      match Unify.unify ~gadt_level:0 domain cloned with
      | Ok () | Error Unify.Blocked -> codomain
      | Error (Unify.Clash _) -> codomain
    )
  | other -> other

let record_entries env ty =
  let canonical entries =
    List.stable_sort
      (fun (left, _) (right, _) -> String.compare (Symbol.text left) (Symbol.text right))
      entries
  in
  match prim_app_arg "Rec" ty with
  | Some row -> Some (canonical (fst (row_entries row)))
  | None -> (
      match nominal_of_typ env ty with
      | Some nominal
        when nominal.layout = Kind.Record && not (nominal_is_hidden env nominal) ->
          Some
            (canonical
               (List.map
                  (fun (label, scheme) ->
                    (Symbol.of_string label, nominal_field_type env ty scheme)
                  )
                  nominal.fields
               )
            )
      | _ -> None
    )

(* ------------------------------------------------------------------ *)
(* Resolved patterns                                                   *)
(* ------------------------------------------------------------------ *)

type rp = { rnode : rp_node; rtyp : Types.t; rspan : Span.t }

and rp_node =
  | R_wild
  | R_var of string
  | R_lit of C.literal
  | R_ctor of constructor * int list * rp list
      (** Constructor, sealed dictionary evidence ids in declaration order, then the
          surface arguments. *)
  | R_tuple of rp list
  | R_record of (Symbol.t * rp) list
  | R_row of (Symbol.t * rp) list * rp option
  | R_variant of Symbol.t * rp option
  | R_peel of Symbol.t * rp
  | R_view of {
      global : D.global;
      partial : bool;
      params : rp list;
      arg_types : Types.t list;
    }
  | R_hidden of rp
  | R_reflect of {
      matched : Types.t;
      kind : Types.kind;
      subject : Types.kind option;
      evidence : (int * Types.t) list;
    }  (** First-order reflected type pattern over a [TypeId] scrutinee. *)
  | R_any of { rep : int; dicts : int; payload : rp }
      (** [Any (type t, payload)] unpacking pattern. *)

let rp span typ node = { rnode = node; rtyp = typ; rspan = span }

(* The view scheme lists its projected types as leading domains. Specialize
   these domains at the type of this particular matched value. *)
let view_argument_types scheme typ params =
  let fallback () = List.map (fun param -> param.rtyp) params in
  let rec take remaining ty acc =
    if remaining = 0 then
      match Unify.unify (clone_for_check typ) ty with
      | Ok () -> List.rev acc
      | Error _ -> fallback ()
    else
      match Types.repr ty with
      | Types.TArrow (domain, codomain) -> take (remaining - 1) codomain (domain :: acc)
      | _ -> fallback ()
  in
  take (List.length params) (instantiate_signature scheme) []

let global_owner (owner, _name) = owner

(** Whether a bidirectional synonym exposes an opaque representation across a module
    boundary. Such a pattern remains compilable but is always refutable for LYG. *)
let rec opaque_global env depth global =
  if depth > 32 then true
  else
    match definition_opt env global with
    | None -> false
    | Some definition -> (
        match definition.rhs with
        | Typed_ast.View _ -> false
        | Typed_ast.Synonym pattern -> (
            let owner = global_owner global in
            match scope_opt env owner with
            | None -> true
            | Some scope -> opaque_pattern env scope (depth + 1) pattern
          )
      )

and opaque_pattern env scope depth (pattern : Typed_ast.pattern) =
  let recurse = opaque_pattern env scope depth in
  match pattern.Typed_ast.node with
  | Typed_ast.P_wild | Typed_ast.P_var _ | Typed_ast.P_literal _ | Typed_ast.P_type _ ->
      false
  | Typed_ast.P_annot (inner, _) -> opaque_pattern env scope depth inner
  | Typed_ast.P_tuple patterns -> List.exists recurse patterns
  | Typed_ast.P_con (qname, arguments) ->
      let from_constructor =
        match scope.resolve_constructor (qtexts qname) with
        | Some constructor -> (
            match env.nominal (constructor_stamp constructor) with
            | Some nominal -> nominal_is_hidden env nominal
            | None -> false
          )
        | None -> (
            match scope.resolve_pattern (qtexts qname) with
            | Some global -> opaque_global env (depth + 1) global
            | None -> false
          )
      in
      from_constructor || List.exists recurse arguments
  | Typed_ast.P_variant (_, payload) -> Option.fold ~none:false ~some:recurse payload
  | Typed_ast.P_variant_peel (_, inner) -> opaque_pattern env scope depth inner
  | Typed_ast.P_record fields ->
      List.exists (fun (_, inner) -> opaque_pattern env scope depth inner) fields
  | Typed_ast.P_evidence (_, inner) -> opaque_pattern env scope depth inner
  | Typed_ast.P_reflect _ -> false
  | Typed_ast.P_any any -> opaque_pattern env scope depth any.Typed_ast.any_payload
  | Typed_ast.P_row_record (fields, tail) ->
      List.exists (fun (_, inner) -> opaque_pattern env scope depth inner) fields
      || Option.fold ~none:false ~some:recurse tail

let core_scope env = scope_opt env "Core"

let core_constructor env path =
  match core_scope env with
  | None -> None
  | Some scope -> (
      match scope.resolve_constructor path with
      | Some _ as found -> found
      | None -> (
          match path with
          | [ name ] -> scope.resolve_constructor [ "Core"; name ]
          | _ -> None
        )
    )

let resolve_constructor env scope path =
  match scope.resolve_constructor path with
  | Some _ as found -> found
  | None -> (
      match path with
      | [ "Some" ] | [ "Core"; "Some" ] -> core_constructor env path
      | _ -> None
    )

let resolve_pattern_global scope path = scope.resolve_pattern path

let rec resolve_pattern env ~subst ~module_name (pattern : Typed_ast.pattern) =
  let scope =
    match scope_opt env module_name with
    | Some scope -> scope
    | None ->
        error pattern.Typed_ast.span "unknown module scope '%s' for pattern resolution"
          module_name
  in
  let here = resolve_pattern env ~subst ~module_name in
  let typ = pattern.Typed_ast.typ in
  match pattern.Typed_ast.node with
  | Typed_ast.P_wild -> rp pattern.span typ R_wild
  | Typed_ast.P_var name -> (
      match List.assoc_opt (text name) subst with
      | Some resolved -> resolved
      | None -> rp pattern.span typ (R_var (text name))
    )
  | Typed_ast.P_literal literal -> rp pattern.span typ (R_lit literal)
  | Typed_ast.P_annot (inner, _) -> resolve_pattern env ~subst ~module_name inner
  | Typed_ast.P_type _ ->
      error pattern.span "a type pattern is only valid in a TypeId match"
  | Typed_ast.P_reflect reflect ->
      rp pattern.span typ
        (R_reflect
           {
             matched = reflect.Typed_ast.reflect_typ;
             kind = reflect.Typed_ast.reflect_kind;
             subject = reflect.Typed_ast.reflect_subject;
             evidence = reflect.Typed_ast.reflect_evidence;
           }
        )
  | Typed_ast.P_any any ->
      rp pattern.span typ
        (R_any
           {
             rep = any.Typed_ast.any_rep;
             dicts = any.Typed_ast.any_dicts;
             payload = here any.Typed_ast.any_payload;
           }
        )
  | Typed_ast.P_tuple patterns -> rp pattern.span typ (R_tuple (List.map here patterns))
  | Typed_ast.P_record fields ->
      rp pattern.span typ
        (R_record (List.map (fun (label, inner) -> (label, here inner)) fields))
  | Typed_ast.P_row_record (fields, tail) ->
      rp pattern.span typ
        (R_row
           ( List.map (fun (label, inner) -> (label, here inner)) fields,
             Option.map here tail
           )
        )
  | Typed_ast.P_variant (name, payload) ->
      rp pattern.span typ (R_variant (name, Option.map here payload))
  | Typed_ast.P_variant_peel (name, inner) ->
      rp pattern.span typ (R_peel (name, here inner))
  | Typed_ast.P_evidence (ids, inner) -> (
      let inner = here inner in
      match inner.rnode with
      | R_ctor (constructor, [], arguments) ->
          rp inner.rspan inner.rtyp (R_ctor (constructor, ids, arguments))
      | R_ctor _ ->
          error pattern.span "duplicate sealed dictionary evidence on a constructor"
      | _ ->
          error pattern.span
            "sealed dictionary evidence is only valid on a GADT data constructor"
    )
  | Typed_ast.P_con (qname, arguments) -> (
      let arguments = List.map here arguments in
      let path = qtexts qname in
      match resolve_constructor env scope path with
      | Some constructor -> rp pattern.span typ (R_ctor (constructor, [], arguments))
      | None -> (
          match resolve_pattern_global scope path with
          | None ->
              error pattern.span "unbound constructor or pattern '%s'"
                (String.concat "." path)
          | Some global -> (
              match definition_opt env global with
              | None ->
                  error pattern.span "missing definition for pattern '%s'"
                    (String.concat "." path)
              | Some definition -> (
                  match definition.rhs with
                  | Typed_ast.View (partial, _) ->
                      let arg_types =
                        view_argument_types definition.scheme typ arguments
                      in
                      rp pattern.span typ
                        (R_view { global; partial; params = arguments; arg_types })
                  | Typed_ast.Synonym body ->
                      let names = List.map text definition.params in
                      if List.length names <> List.length arguments then
                        error pattern.span
                          "pattern synonym '%s' expects %d arguments but was given %d"
                          (String.concat "." path) (List.length names)
                          (List.length arguments);
                      let substituted = List.combine names arguments in
                      let owner = global_owner global in
                      let expanded =
                        resolve_pattern env ~subst:substituted ~module_name:owner body
                      in
                      if opaque_global env 0 global then
                        rp pattern.span typ (R_hidden expanded)
                      else expanded
                )
            )
        )
    )

let require_distinct span names =
  match names with
  | [] | [ _ ] -> ()
  | _ ->
      let seen = Hashtbl.create (List.length names) in
      List.iter
        (fun name ->
          let id = Symbol.id name in
          if Hashtbl.mem seen id then
            error span "duplicate pattern binder '%s'" (text name);
          Hashtbl.add seen id ()
        )
        names

let check_binders (pattern : Typed_ast.pattern) =
  require_distinct pattern.span (List.map fst (Typed_ast.pattern_bindings pattern))

let resolve_root env pattern =
  check_binders pattern;
  resolve_pattern env ~subst:[] ~module_name:env.current pattern

(* ------------------------------------------------------------------ *)
(* LYG coverage patterns                                               *)
(* ------------------------------------------------------------------ *)

type np = { np_node : np_node; np_typ : Types.t }

and np_node =
  | N_wild
  | N_lit of C.literal
  | N_ctor of constructor * np list
  | N_tuple of np list
  | N_record of Symbol.t list * np list
  | N_variant of Symbol.t * np
  | N_peel of Symbol.t * np
  | N_view of D.global * Types.t list * np list
  | N_opaque

let wild ty = { np_node = N_wild; np_typ = ty }
let opaque_np ty = { np_node = N_opaque; np_typ = ty }

let labels_equal left right =
  List.length left = List.length right && List.for_all2 Symbol.equal left right

let rec collect_row_fields fields tail =
  match tail with
  | None -> (fields, `Closed)
  | Some pattern -> (
      match pattern.rnode with
      | R_wild | R_var _ -> (fields, `Open)
      | R_row (more, rest) -> collect_row_fields (fields @ more) rest
      | R_record more -> collect_row_fields (fields @ more) None
      | _ -> (fields, `Other)
    )

let rec canonical_record env typ fields tail =
  let nominal_record = is_nominal_record env typ in
  match record_entries env typ with
  | None -> opaque_np typ
  | Some entries ->
      let patterns = Hashtbl.create 8 in
      List.iter
        (fun (label, pattern) ->
          let key = Symbol.id label in
          let queue =
            match Hashtbl.find_opt patterns key with
            | Some queue -> queue
            | None ->
                let queue = Queue.create () in
                Hashtbl.add patterns key queue;
                queue
          in
          Queue.add pattern queue
        )
        fields;
      let missing = ref false in
      let arguments =
        List.map
          (fun (label, field) ->
            match Hashtbl.find_opt patterns (Symbol.id label) with
            | Some queue when not (Queue.is_empty queue) -> to_np env (Queue.take queue)
            | _ -> (
                match tail with
                | `Open -> wild field
                | `Closed | `Other ->
                    if not nominal_record then missing := true;
                    wild field
              )
          )
          entries
      in
      let extras =
        Hashtbl.fold (fun _ queue acc -> acc || not (Queue.is_empty queue)) patterns false
      in
      if extras || (!missing && tail <> `Open) || tail = `Other then opaque_np typ
      else { np_node = N_record (List.map fst entries, arguments); np_typ = typ }

and to_np env pattern =
  let typ = pattern.rtyp in
  match pattern.rnode with
  | R_wild | R_var _ -> wild typ
  | R_lit literal -> { np_node = N_lit literal; np_typ = typ }
  | R_hidden _ -> opaque_np typ
  | R_ctor (constructor, _, arguments) ->
      { np_node = N_ctor (constructor, List.map (to_np env) arguments); np_typ = typ }
  | R_tuple elements ->
      { np_node = N_tuple (List.map (to_np env) elements); np_typ = typ }
  | R_record fields -> canonical_record env typ fields `Closed
  | R_row (fields, tail) ->
      let fields, tail = collect_row_fields fields tail in
      canonical_record env typ fields tail
  | R_variant (name, payload) ->
      let payload =
        match payload with
        | Some payload -> to_np env payload
        | None -> (
            match variant_row typ with
            | Some row -> (
                match row_field row name with
                | Some field -> wild field
                | None -> wild Types.TRow_empty
              )
            | None -> wild Types.TRow_empty
          )
      in
      { np_node = N_variant (name, payload); np_typ = typ }
  | R_peel (name, inner) -> { np_node = N_peel (name, to_np env inner); np_typ = typ }
  | R_view { partial = true; _ } -> opaque_np typ
  | R_view { global; partial = false; params; arg_types; _ } ->
      { np_node = N_view (global, arg_types, List.map (to_np env) params); np_typ = typ }
  | R_reflect _ | R_any _ -> opaque_np typ

(* ------------------------------------------------------------------ *)
(* Type domains and inhabitedness                                      *)
(* ------------------------------------------------------------------ *)

type head =
  | H_ctor of constructor * Types.t list
  | H_tuple of Types.t list
  | H_record of Symbol.t list * Types.t list
  | H_variant of Symbol.t * Types.t
  | H_peel of Symbol.t * Types.t * Types.t
  | H_literal of C.literal
  | H_view of D.global * Types.t list

let head_key = function
  | H_ctor (constructor, _) -> "c" ^ string_of_int constructor.runtime.tag
  | H_tuple types -> "t" ^ string_of_int (List.length types)
  | H_record (labels, _) ->
      "r"
      ^ String.concat "," (List.map (fun label -> string_of_int (Symbol.id label)) labels)
  | H_variant (label, _) -> "v" ^ string_of_int (Symbol.id label)
  | H_peel (label, _, _) -> "p" ^ string_of_int (Symbol.id label)
  | H_literal literal -> "l" ^ C.show_literal literal
  | H_view ((owner, name), _) -> "w" ^ owner ^ "." ^ name

let head_types = function
  | H_ctor (_, types) | H_tuple types | H_record (_, types) | H_view (_, types) -> types
  | H_variant (_, field) -> [ field ]
  | H_peel (_, _, rest) -> [ rest ]
  | H_literal _ -> []

let unique_head heads =
  let seen = Hashtbl.create 16 in
  List.filter
    (fun head ->
      let key = head_key head in
      if Hashtbl.mem seen key then false
      else begin
        Hashtbl.add seen key ();
        true
      end
    )
    heads

let rec inhabited env depth ty =
  if depth > 12 then true
  else
    match Types.repr ty with
    | Types.TVar _ | Types.TBound _ | Types.TSkolem _ -> true
    | Types.TArrow _ -> true
    | Types.TTuple elements -> List.for_all (inhabited env (depth + 1)) elements
    | Types.TForall (_, body) | Types.TQual (_, body) -> inhabited env (depth + 1) body
    | Types.TRow_empty | Types.TTraits_empty | Types.TTraits_extend _ -> true
    | Types.TRow_extend (_, field, rest) ->
        inhabited env (depth + 1) field && inhabited env (depth + 1) rest
    | Types.TCon _ | Types.TApp _ -> (
        let next = inhabited env (depth + 1) in
        match variant_row ty with
        | Some row ->
            let entries, closed = row_entries row in
            (not closed) || List.exists (fun (_, field) -> next field) entries
        | None -> (
            match nominal_of_typ env ty with
            | Some nominal when nominal_is_hidden env nominal -> true
            | Some { layout = Kind.Sum | Kind.Newtype; constructors; _ } ->
                List.exists
                  (fun constructor ->
                    match feasible env ty constructor.signature with
                    | None -> false
                    | Some arguments -> List.for_all next arguments
                  )
                  constructors
            | _ -> (
                match record_entries env ty with
                | Some entries -> List.for_all (fun (_, field) -> next field) entries
                | None -> true
              )
          )
      )

let repeated_variant_label ty =
  match variant_row ty with
  | None -> None
  | Some row ->
      let seen = Hashtbl.create 8 in
      let rec go = function
        | [] -> None
        | (label, _) :: rest ->
            let key = Symbol.id label in
            if Hashtbl.mem seen key then Some label
            else begin
              Hashtbl.add seen key ();
              go rest
            end
      in
      go (fst (row_entries row))

let variant_domain ty =
  match variant_row ty with
  | None -> ([], false)
  | Some row ->
      let entries, closed = row_entries row in
      let labels =
        let seen = Hashtbl.create 8 in
        List.filter_map
          (fun (label, field) ->
            if Hashtbl.mem seen (Symbol.id label) then None
            else begin
              Hashtbl.add seen (Symbol.id label) ();
              Some (H_variant (label, field))
            end
          )
          entries
      in
      (labels, closed)

let nominal_domain env ty =
  match nominal_of_typ env ty with
  | Some nominal when nominal_is_hidden env nominal -> ([], false)
  | Some { layout = Kind.Sum | Kind.Newtype; constructors; _ } ->
      let constructors =
        List.filter_map
          (fun constructor ->
            match feasible env ty constructor.signature with
            | None -> None
            | Some arguments -> Some (H_ctor (constructor, arguments))
          )
          constructors
      in
      (constructors, true)
  | _ -> (
      match record_entries env ty with
      | Some entries -> ([ H_record (List.map fst entries, List.map snd entries) ], true)
      | None -> ([], false)
    )

let domain env ty =
  match Types.repr ty with
  | Types.TTuple elements -> ([ H_tuple elements ], true)
  | _ -> (
      match prim_app_arg "Rec" ty with
      | Some _ ->
          let entries =
            match record_entries env ty with Some entries -> entries | None -> []
          in
          ([ H_record (List.map fst entries, List.map snd entries) ], true)
      | None -> (
          match variant_row ty with
          | Some _ -> variant_domain ty
          | None -> (
              match primitive_name ty with
              | Some "Unit" -> ([ H_literal C.L_unit ], true)
              | Some "Bool" ->
                  ([ H_literal (C.L_bool true); H_literal (C.L_bool false) ], true)
              | Some "Int" | Some "Float" | Some "String" -> ([], false)
              | Some _ -> nominal_domain env ty
              | None -> nominal_domain env ty
            )
        )
    )

(* ------------------------------------------------------------------ *)
(* Coverage matrices                                                   *)
(* ------------------------------------------------------------------ *)

let np_is_wild pattern = match pattern.np_node with N_wild -> true | _ -> false
let row_all_wild row = List.for_all np_is_wild row

let head_of_np pattern =
  match pattern.np_node with
  | N_ctor (constructor, arguments) ->
      Some (H_ctor (constructor, List.map (fun argument -> argument.np_typ) arguments))
  | N_tuple elements -> Some (H_tuple (List.map (fun element -> element.np_typ) elements))
  | N_record (labels, arguments) ->
      Some (H_record (labels, List.map (fun argument -> argument.np_typ) arguments))
  | N_variant (label, payload) -> Some (H_variant (label, payload.np_typ))
  | N_peel (label, inner) -> Some (H_peel (label, Types.TRow_empty, inner.np_typ))
  | N_lit literal -> Some (H_literal literal)
  | N_view (global, types, _) -> Some (H_view (global, types))
  | N_wild | N_opaque -> None

let heads_of_firsts firsts = List.filter_map head_of_np firsts |> unique_head

let literal_equal left right =
  match (left, right) with
  | C.L_int a, C.L_int b -> (
      String.equal a b
      ||
      match (int_of_string_opt a, int_of_string_opt b) with
      | Some a, Some b -> a = b
      | _ -> false
    )
  | C.L_float a, C.L_float b -> (
      String.equal a b
      ||
      match (float_of_string_opt a, float_of_string_opt b) with
      | Some a, Some b -> a = b
      | _ -> false
    )
  | _ -> C.equal_literal left right

let rec exact_variant label field pattern =
  match pattern.np_node with
  | N_wild -> Some (wild field)
  | N_variant (current, payload) when Symbol.equal current label -> Some payload
  | N_peel (current, inner) when not (Symbol.equal current label) ->
      exact_variant label field inner
  | _ -> None

let specialize head matrix =
  List.filter_map
    (function
      | [] -> None
      | cell :: rest -> (
          match (head, cell.np_node) with
          | H_variant (label, field), _ ->
              Option.map (fun payload -> payload :: rest) (exact_variant label field cell)
          | _, N_wild -> Some (List.map wild (head_types head) @ rest)
          | H_ctor (expected, _), N_ctor (ctor, args)
            when expected.runtime.tag = ctor.runtime.tag ->
              Some (args @ rest)
          | H_tuple _, N_tuple args -> Some (args @ rest)
          | H_record (expected, _), N_record (labels, args)
            when labels_equal expected labels ->
              Some (args @ rest)
          | H_peel (expected, _, _), N_peel (label, inner)
            when Symbol.equal label expected ->
              Some (inner :: rest)
          | H_literal expected, N_lit literal when literal_equal literal expected ->
              Some rest
          | H_view (expected, _), N_view (global, _, args) when global = expected ->
              Some (args @ rest)
          | _ -> None
        )
      )
    matrix

let peel_label firsts =
  let rec go = function
    | [] -> None
    | { np_node = N_peel (label, _); _ } :: _ -> Some label
    | _ :: rest -> go rest
  in
  go firsts

(* Peels of other labels commute with this removal, but their nested patterns
   must still be specialized for the removed slot. *)
let rec after_peel label pattern =
  match pattern.np_node with
  | N_wild -> Some pattern
  | N_variant (current, _) when not (Symbol.equal current label) -> Some pattern
  | N_peel (current, inner) when Symbol.equal current label -> Some inner
  | N_peel (current, inner) ->
      Option.map
        (fun inner -> { pattern with np_node = N_peel (current, inner) })
        (after_peel label inner)
  | _ -> None

let specialize_peel matrix label rest_ty =
  List.filter_map
    (function
      | [] -> None
      | cell :: rest ->
          Option.map
            (fun cell -> { cell with np_typ = rest_ty } :: rest)
            (after_peel label cell)
      )
    matrix

let head_inhabited env head = List.for_all (inhabited env 0) (head_types head)

let witness_head typ head tail =
  let rec split n reversed tail =
    if n = 0 then (List.rev reversed, tail)
    else
      match tail with
      | arg :: rest -> split (n - 1) (arg :: reversed) rest
      | [] -> invalid_arg "Pattern: inconsistent witness arity"
  in
  let args, rest = split (List.length (head_types head)) [] tail in
  let node =
    match (head, args) with
    | H_ctor (constructor, _), args -> N_ctor (constructor, args)
    | H_tuple _, args -> N_tuple args
    | H_record (labels, _), args -> N_record (labels, args)
    | H_variant (label, _), [ arg ] -> N_variant (label, arg)
    | H_peel (label, _, _), [ arg ] -> N_peel (label, arg)
    | H_literal literal, [] -> N_lit literal
    | H_view (global, types), args -> N_view (global, types, args)
    | _ -> invalid_arg "Pattern: inconsistent witness head"
  in
  Some ({ np_node = node; np_typ = typ } :: rest)

let rec uncovered env types matrix =
  match matrix with
  | [] ->
      if List.for_all (inhabited env 0) types then Some (List.map wild types) else None
  | _ -> (
      if List.exists row_all_wild matrix then None
      else
        let first_row = List.hd matrix in
        if first_row = [] then None
        else
          let first = List.hd first_row in
          let column_type = match types with ty :: _ -> ty | [] -> first.np_typ in
          if not (inhabited env 0 column_type) then None
          else
            let firsts = List.map List.hd matrix in
            if List.for_all np_is_wild firsts then
              match uncovered env (List.tl types) (List.map List.tl matrix) with
              | None -> None
              | Some rest -> Some (wild column_type :: rest)
            else if List.exists (fun first -> first.np_node = N_opaque) firsts then
              let matrix =
                List.filter
                  (fun row ->
                    match (List.hd row).np_node with N_opaque -> false | _ -> true
                  )
                  matrix
              in
              if matrix = [] then
                if List.for_all (inhabited env 0) types then Some (List.map wild types)
                else None
              else uncovered env types matrix
            else if
              List.exists
                (fun first -> match first.np_node with N_view _ -> true | _ -> false)
                firsts
            then
              let views =
                List.filter_map
                  (fun first ->
                    match first.np_node with
                    | N_view (global, types, _) -> Some (global, types)
                    | _ -> None
                  )
                  firsts
                |> List.fold_left
                     (fun acc ((global, _types) as view) ->
                       if List.exists (fun ((seen, _), _) -> seen = global) acc then acc
                       else (view, `Seen) :: acc
                     )
                     []
                |> List.rev |> List.map fst
              in
              let rec try_views = function
                | [] ->
                    let remaining =
                      List.filter
                        (fun row ->
                          match (List.hd row).np_node with N_view _ -> false | _ -> true
                        )
                        matrix
                    in
                    if remaining = [] then
                      if List.for_all (inhabited env 0) types then
                        Some (List.map wild types)
                      else None
                    else uncovered env types remaining
                | (global, arg_types) :: rest -> (
                    let branch = specialize (H_view (global, arg_types)) matrix in
                    match uncovered env (arg_types @ List.tl types) branch with
                    | None -> None
                    | Some _ -> try_views rest
                  )
              in
              try_views views
            else
              let peel =
                match peel_label firsts with
                | Some label -> Some label
                | None -> repeated_variant_label column_type
              in
              match peel with
              | Some label -> (
                  match variant_parts column_type label with
                  | None -> uncovered env types (specialize_peel matrix label column_type)
                  | Some (field, rest_ty) -> (
                      let field_inhabited = inhabited env 0 field in
                      let label_branch =
                        if field_inhabited then
                          uncovered env (field :: List.tl types)
                            (specialize (H_variant (label, field)) matrix)
                        else None
                      in
                      match label_branch with
                      | Some rest ->
                          witness_head column_type (H_variant (label, field)) rest
                      | None -> (
                          match
                            uncovered env (rest_ty :: List.tl types)
                              (specialize_peel matrix label rest_ty)
                          with
                          | None -> None
                          | Some rest ->
                              witness_head column_type
                                (H_peel (label, field, rest_ty))
                                rest
                        )
                    )
                )
              | None ->
                  let domain_heads, complete = domain env column_type in
                  let known =
                    if complete then domain_heads
                    else unique_head (domain_heads @ heads_of_firsts firsts)
                  in
                  let rec try_heads = function
                    | [] -> (
                        if complete then None
                        else
                          let defaults =
                            List.filter (fun row -> np_is_wild (List.hd row)) matrix
                          in
                          if defaults = [] then
                            if List.for_all (inhabited env 0) types then
                              Some (List.map wild types)
                            else None
                          else
                            match
                              uncovered env (List.tl types) (List.map List.tl defaults)
                            with
                            | None -> None
                            | Some rest -> Some (wild column_type :: rest)
                      )
                    | head :: rest -> (
                        if not (head_inhabited env head) then try_heads rest
                        else
                          let branch = specialize head matrix in
                          match
                            uncovered env (head_types head @ List.tl types) branch
                          with
                          | Some tail -> witness_head column_type head tail
                          | None -> try_heads rest
                      )
                  in
                  try_heads known
    )

(* Intersect a new row with the uncovered space. Earlier effectful guards
   cannot prove coverage, so an opaque candidate is treated as a wildcard. *)
let rec useful env types matrix query =
  if List.exists row_all_wild matrix then false
  else if row_all_wild query then Option.is_some (uncovered env types matrix)
  else
    match (types, query) with
    | typ :: types, cell :: rest -> (
        let for_head head =
          match specialize head [ query ] with
          | [ query ] ->
              useful env (head_types head @ types) (specialize head matrix) query
          | _ -> false
        in
        let for_peel label field rest_ty =
          for_head (H_variant (label, field))
          ||
          match specialize_peel [ query ] label rest_ty with
          | [ query ] ->
              useful env (rest_ty :: types) (specialize_peel matrix label rest_ty) query
          | _ -> false
        in
        let match_wild () =
          let firsts =
            List.filter_map (function cell :: _ -> Some cell | [] -> None) matrix
          in
          let peel =
            match peel_label firsts with
            | Some _ as label -> label
            | None -> repeated_variant_label typ
          in
          let split =
            Option.bind peel (fun label ->
                Option.map
                  (fun (field, rest) -> (label, field, rest))
                  (variant_parts typ label)
            )
          in
          match split with
          | Some (label, field, rest_ty) -> for_peel label field rest_ty
          | None ->
              let heads, complete = domain env typ in
              if complete then List.exists for_head heads
              else
                let defaults =
                  List.filter_map
                    (function { np_node = N_wild; _ } :: rest -> Some rest | _ -> None)
                    matrix
                in
                useful env types defaults rest
        in
        match cell.np_node with
        | N_wild -> match_wild ()
        | N_opaque -> useful env (typ :: types) matrix (wild typ :: rest)
        | N_peel (label, _) -> (
            match variant_parts typ label with
            | Some (field, rest_ty) -> for_peel label field rest_ty
            | None -> true
          )
        | N_ctor (constructor, _) -> (
            match feasible env typ constructor.signature with
            | Some arguments -> for_head (H_ctor (constructor, arguments))
            | None -> false
          )
        | _ -> (
            match head_of_np cell with Some head -> for_head head | None -> false
          )
      )
    | _ -> invalid_arg "Pattern: inconsistent coverage matrix"

let literal_text = function
  | C.L_unit -> "()"
  | C.L_bool true -> "true"
  | C.L_bool false -> "false"
  | C.L_int value -> value
  | C.L_float value -> value
  | C.L_string value -> Printf.sprintf "%S" value

let rec np_text pattern =
  match pattern.np_node with
  | N_wild | N_opaque -> "_"
  | N_lit literal -> literal_text literal
  | N_ctor (constructor, arguments) ->
      if arguments = [] then constructor.runtime.name
      else
        constructor.runtime.name ^ " " ^ String.concat " " (List.map atomic_text arguments)
  | N_tuple elements -> "(" ^ String.concat ", " (List.map np_text elements) ^ ")"
  | N_record (labels, arguments) ->
      "#{ "
      ^ String.concat ", "
          (List.map2
             (fun label argument -> text label ^ " = " ^ np_text argument)
             labels arguments
          )
      ^ " }"
  | N_variant (label, payload) -> "`" ^ text label ^ " " ^ np_text payload
  | N_peel (label, inner) -> "-`" ^ text label ^ " " ^ np_text inner
  | N_view ((_, name), _, _) -> name ^ " _"

and atomic_text pattern =
  match pattern.np_node with
  | N_wild | N_opaque | N_lit _ | N_variant _ | N_peel _ | N_view _ -> np_text pattern
  | _ -> "(" ^ np_text pattern ^ ")"

(* ------------------------------------------------------------------ *)
(* Decision-tree compilation                                           *)
(* ------------------------------------------------------------------ *)

type state = { mutable next : int }

let fresh state =
  let id = state.next in
  state.next <- id + 1;
  id

type path_step =
  | P_tuple_item of int
  | P_field of Symbol.t * int
  | P_ctor_arg of int * int * int
  | P_payload
  | P_row_rest of Symbol.t list
  | P_peel of Symbol.t
  | P_view_arg of D.global * int
  | P_partial_arg of D.local * D.global * int

type path = path_step list

type decision = {
  ids : state;
  mutable memo_local : D.local option;
  mutable memo_slots : ((D.global * path) * int) list;
  mutable memo_next : int;
}

let make_decision ids = { ids; memo_local = None; memo_slots = []; memo_next = 0 }

let memo_slot decision path global =
  let slot_local =
    match decision.memo_local with
    | Some local -> local
    | None ->
        let local = fresh decision.ids in
        decision.memo_local <- Some local;
        local
  in
  match List.assoc_opt (global, path) decision.memo_slots with
  | Some index -> (slot_local, index)
  | None ->
      let index = decision.memo_next in
      decision.memo_next <- index + 1;
      decision.memo_slots <- ((global, path), index) :: decision.memo_slots;
      (slot_local, index)

let option_some_tag env =
  match core_constructor env [ "Some" ] with
  | Some constructor -> constructor.runtime.tag
  | None -> invalid_arg "Pattern: Core.Some is missing"

let count_label label labels =
  List.fold_left (fun n other -> if Symbol.equal label other then n + 1 else n) 0 labels

let rec field_access span label depth (access : D.expr) =
  match access.node with
  | D.Project (D.Row_rest removed, base) ->
      field_access span label (depth + count_label label removed) base
  | _ -> D.at span (D.Project (D.Field (label, depth), access))

let rec field_path label depth = function
  | P_row_rest removed :: path ->
      field_path label (depth + count_label label removed) path
  | path -> P_field (label, depth) :: path

let row_rest_path labels path =
  let rec combine labels = function
    | P_row_rest removed :: path -> combine (List.rev_append removed labels) path
    | path ->
        if labels = [] then path else P_row_rest (List.sort Symbol.compare labels) :: path
  in
  combine labels path

(* ------------------------------------------------------------------ *)
(* Reflected type patterns                                             *)
(* ------------------------------------------------------------------ *)

(** Deterministic shape of a reflected pattern. Leaves are either a runtime type
    representation (closed subterm) or a branch binder that receives a projected
    [VTypeRep]. *)
type reflect_shape =
  | S_rep of D.expr
  | S_app of reflect_shape * reflect_shape
  | S_skolem of Types.binder
  | S_row of (Symbol.t * reflect_shape) list

let rec reflect_rep span (typ : Types.t) : D.expr option =
  let at node = D.at span node in
  match Types.repr typ with
  | Types.TCon info ->
      let stamp, name = Reflection.identity info in
      Some (at (D.Typerep_con (stamp, name)))
  | Types.TApp (head, argument) -> (
      match (reflect_rep span head, reflect_rep span argument) with
      | Some head, Some argument -> Some (at (D.Typerep_app (head, argument)))
      | _ -> None
    )
  | Types.TArrow (domain, codomain) -> (
      let arrow_stamp, arrow_name = Reflection.arrow in
      let arrow = at (D.Typerep_con (arrow_stamp, arrow_name)) in
      match (reflect_rep span domain, reflect_rep span codomain) with
      | Some domain, Some codomain ->
          Some (at (D.Typerep_app (at (D.Typerep_app (arrow, domain)), codomain)))
      | _ -> None
    )
  | Types.TTuple members ->
      let tuple_stamp, tuple_name = Reflection.tuple (List.length members) in
      let tuple = at (D.Typerep_con (tuple_stamp, tuple_name)) in
      let rec apply head = function
        | [] -> Some head
        | member :: rest -> (
            match reflect_rep span member with
            | Some member -> apply (at (D.Typerep_app (head, member))) rest
            | None -> None
          )
      in
      apply tuple members
  | Types.TRow_empty -> Some (at (D.Typerep_row_type []))
  | Types.TRow_extend _ -> (
      let rec fields acc row =
        match Types.repr row with
        | Types.TRow_extend (label, field, rest) -> fields ((label, field) :: acc) rest
        | Types.TRow_empty -> Some (List.rev acc)
        | _ -> None
      in
      match fields [] typ with
      | Some fields ->
          let rec build acc = function
            | [] -> Some (List.rev acc)
            | (label, field) :: rest -> (
                match reflect_rep span field with
                | Some field -> build ((label, field) :: acc) rest
                | None -> None
              )
          in
          Option.map (fun fields -> at (D.Typerep_row_type fields)) (build [] fields)
      | None -> None
    )
  | Types.TTraits_empty -> Some (at (D.Typerep_row_proto []))
  | Types.TTraits_extend _ ->
      let members, tail = Types.trait_spine typ in
      if not (match Types.repr tail with Types.TTraits_empty -> true | _ -> false) then
        None
      else
        let rec build acc = function
          | [] -> Some (List.rev acc)
          | member :: rest -> (
              match reflect_rep span member with
              | Some member -> build (member :: acc) rest
              | None -> None
            )
        in
        Option.map (fun members -> at (D.Typerep_row_proto members)) (build [] members)
  | Types.TVar _ | Types.TBound _ | Types.TSkolem _ | Types.TForall _ | Types.TQual _ ->
      None

let rec reflect_shape_of span (typ : Types.t) : reflect_shape =
  let skolem binder = S_skolem binder in
  match Types.repr typ with
  | Types.TSkolem (binder, _) -> skolem binder
  | Types.TBound binder -> skolem binder
  | Types.TVar _ -> invalid_arg "Pattern: unresolved metavariable in a reflected pattern"
  | Types.TApp (head, argument) ->
      S_app (reflect_shape_of span head, reflect_shape_of span argument)
  | Types.TArrow (domain, codomain) ->
      let arrow_stamp, arrow_name = Reflection.arrow in
      S_app
        ( S_app
            ( S_rep (D.at span (D.Typerep_con (arrow_stamp, arrow_name))),
              reflect_shape_of span domain
            ),
          reflect_shape_of span codomain
        )
  | Types.TTuple members ->
      let tuple_stamp, tuple_name = Reflection.tuple (List.length members) in
      let tuple = S_rep (D.at span (D.Typerep_con (tuple_stamp, tuple_name))) in
      List.fold_left
        (fun head member -> S_app (head, reflect_shape_of span member))
        tuple members
  | Types.TRow_empty -> (
      match reflect_rep span typ with
      | Some rep -> S_rep rep
      | None -> invalid_arg "Pattern: empty row representation"
    )
  | Types.TRow_extend _ ->
      let rec fields acc row =
        match Types.repr row with
        | Types.TRow_extend (label, field, rest) -> fields ((label, field) :: acc) rest
        | Types.TRow_empty -> List.rev acc
        | _ -> invalid_arg "Pattern: open row in a reflected pattern"
      in
      S_row
        (List.map
           (fun (label, field) -> (label, reflect_shape_of span field))
           (fields [] typ)
        )
  | Types.TTraits_empty -> (
      match reflect_rep span typ with
      | Some rep -> S_rep rep
      | None -> invalid_arg "Pattern: empty protocol row representation"
    )
  | Types.TTraits_extend _ -> (
      match reflect_rep span typ with
      | Some rep -> S_rep rep
      | None -> invalid_arg "Pattern: open protocol row in a reflected type pattern"
    )
  | Types.TCon _ -> (
      match reflect_rep span typ with
      | Some rep -> S_rep rep
      | None -> invalid_arg "Pattern: unrepresentable reflected constructor"
    )
  | Types.TForall _ | Types.TQual _ ->
      invalid_arg "Pattern: quantified type in a reflected pattern"

let rec compile_reflect_shape decision locals access shape evidence k fail =
  match shape with
  | S_rep rep ->
      let span = rep.D.span in
      D.at span (D.If (D.at span (D.Typerep_same (access, rep)), k locals, fail))
  | S_skolem binder -> (
      let evidence =
        List.find_opt
          (fun (_, typ) ->
            match Types.repr typ with
            | Types.TSkolem (other, _) -> other.Types.binder_id = binder.Types.binder_id
            | _ -> false
          )
          evidence
      in
      match evidence with
      | Some (id, _) -> (
          match List.assoc_opt (evidence_key id) locals with
          | Some local ->
              D.at access.D.span
                (D.If
                   ( D.at access.D.span
                       (D.Typerep_same (access, D.at access.D.span (D.Var (D.Local local)))
                       ),
                     k locals,
                     fail
                   )
                )
          | None ->
              let local = fresh decision.ids in
              D.at access.D.span
                (D.Let (local, access, k ((evidence_key id, local) :: locals)))
        )
      | None -> k locals
    )
  | S_app (head, argument) ->
      let span = access.D.span in
      let then_ =
        compile_reflect_shape decision locals
          (D.at span (D.Project (D.Typerep_app_fun, access)))
          head evidence
          (fun locals ->
            compile_reflect_shape decision locals
              (D.at span (D.Project (D.Typerep_app_arg, access)))
              argument evidence k fail
          )
          fail
      in
      D.at span (D.Test (D.Typerep_is_app, access, then_, fail))
  | S_row fields ->
      let span = access.D.span in
      let labels = List.map fst fields in
      let labels = List.sort Symbol.compare labels in
      let rec go locals = function
        | [] -> k locals
        | (label, field) :: rest ->
            compile_reflect_shape decision locals
              (D.at span (D.Project (D.Typerep_row_type_field label, access)))
              field evidence
              (fun locals -> go locals rest)
              fail
      in
      D.at span (D.Test (D.Typerep_is_row_type labels, access, go locals fields, fail))

let rec compile_rp env decision locals access path rp k fail =
  let at node = D.at rp.rspan node in
  match rp.rnode with
  | R_wild -> k locals
  | R_var name ->
      let local = fresh decision.ids in
      let locals = (name, local) :: locals in
      at (D.Let (local, access, k locals))
  | R_hidden inner -> compile_rp env decision locals access path inner k fail
  | R_lit literal -> at (D.Test (D.Literal_is literal, access, k locals, fail))
  | R_tuple elements ->
      let rec go locals index = function
        | [] -> k locals
        | element :: rest ->
            let projected = at (D.Project (D.Tuple_item index, access)) in
            compile_rp env decision locals projected (P_tuple_item index :: path) element
              (fun locals -> go locals (index + 1) rest)
              fail
      in
      go locals 0 elements
  | R_record fields ->
      compile_fields env decision locals access path rp.rspan
        ~scoped:(not (is_nominal_record env rp.rtyp))
        fields k fail
  | R_row (fields, tail) ->
      let after locals =
        match tail with
        | None -> k locals
        | Some pattern ->
            let labels = List.map fst fields in
            let rest =
              if labels = [] then access else at (D.Project (D.Row_rest labels, access))
            in
            compile_rp env decision locals rest (row_rest_path labels path) pattern k fail
      in
      compile_fields env decision locals access path rp.rspan ~scoped:true fields after
        fail
  | R_ctor (constructor, sealed, arguments) ->
      let arity = constructor.runtime.arity in
      let offset =
        let count = arity - constructor.runtime.source_arity in
        if count < 0 then 0 else count
      in
      let success =
        let rec dictionaries locals index = function
          | [] -> arguments_loop locals 0 arguments
          | id :: rest ->
              if constructor.runtime.erased then
                error rp.rspan
                  "sealed dictionary evidence is not available on an erased newtype \
                   constructor";
              let projected =
                if arity <= 1 then
                  D.at rp.rspan (D.Project (D.Constructor_arg (arity, 0), access))
                else D.at rp.rspan (D.Project (D.Constructor_arg (arity, index), access))
              in
              let local = fresh decision.ids in
              D.at rp.rspan
                (D.Let
                   ( local,
                     projected,
                     dictionaries ((evidence_key id, local) :: locals) (index + 1) rest
                   )
                )
        and arguments_loop locals index = function
          | [] -> k locals
          | argument :: rest ->
              let projected =
                if constructor.runtime.erased then access
                else if arity <= 1 then
                  D.at rp.rspan (D.Project (D.Constructor_arg (arity, 0), access))
                else
                  D.at rp.rspan
                    (D.Project (D.Constructor_arg (arity, offset + index), access))
              in
              compile_rp env decision locals projected
                (P_ctor_arg (constructor.runtime.tag, arity, offset + index) :: path)
                argument
                (fun locals -> arguments_loop locals (index + 1) rest)
                fail
        in
        dictionaries locals 0 sealed
      in
      if not constructor.runtime.erased then
        at (D.Test (D.Tag_is constructor.runtime.tag, access, success, fail))
      else success
  | R_variant (label, payload) -> (
      match payload with
      | None -> at (D.Test (D.Poly_is label, access, k locals, fail))
      | Some payload ->
          let projected = at (D.Project (D.Payload, access)) in
          let success =
            compile_rp env decision locals projected (P_payload :: path) payload k fail
          in
          at (D.Test (D.Poly_is label, access, success, fail))
    )
  | R_peel (label, inner) ->
      let peeled = at (D.Project (D.Peel label, access)) in
      let success =
        compile_rp env decision locals peeled (P_peel label :: path) inner k fail
      in
      at (D.Test (D.Poly_is label, access, fail, success))
  | R_view { global; partial = false; params; arg_types = _ } ->
      let slot_local, slot_index = memo_slot decision path global in
      let view_local = fresh decision.ids in
      let call = at (D.Memo_apply (slot_local, slot_index, global, access)) in
      let view_access = at (D.Var (D.Local view_local)) in
      let scalar = List.length params = 1 in
      let rec components locals index = function
        | [] -> k locals
        | param :: rest ->
            let projected =
              if scalar then view_access
              else at (D.Project (D.Tuple_item index, view_access))
            in
            compile_rp env decision locals projected
              (P_view_arg (global, index) :: path)
              param
              (fun locals -> components locals (index + 1) rest)
              fail
      in
      at (D.Let (view_local, call, components locals 0 params))
  | R_view { global; partial = true; params; arg_types = _ } ->
      let option_local = fresh decision.ids in
      let function_access = at (D.Var (D.Global global)) in
      let call = at (D.Apply (function_access, access)) in
      let option_access = at (D.Var (D.Local option_local)) in
      let payload_access = at (D.Project (D.Constructor_arg (1, 0), option_access)) in
      let scalar = List.length params = 1 in
      let rec components locals index = function
        | [] -> k locals
        | param :: rest ->
            let projected =
              if scalar then payload_access
              else at (D.Project (D.Tuple_item index, payload_access))
            in
            compile_rp env decision locals projected
              (P_partial_arg (option_local, global, index) :: path)
              param
              (fun locals -> components locals (index + 1) rest)
              fail
      in
      let success = components locals 0 params in
      let test =
        at (D.Test (D.Tag_is (option_some_tag env), option_access, success, fail))
      in
      at (D.Let (option_local, call, test))
  | R_reflect { matched; evidence; _ } ->
      let shape = reflect_shape_of rp.rspan matched in
      compile_reflect_shape decision locals access shape evidence k fail
  | R_any { rep; dicts; payload } ->
      let rep_local = fresh decision.ids in
      let dicts_local = fresh decision.ids in
      let locals =
        (evidence_key rep, rep_local) :: (evidence_key dicts, dicts_local) :: locals
      in
      let payload_access = at (D.Project (D.Any_payload, access)) in
      let body =
        compile_rp env decision locals payload_access (P_payload :: path) payload k fail
      in
      at
        (D.Let
           ( rep_local,
             at (D.Project (D.Any_rep, access)),
             at (D.Let (dicts_local, at (D.Project (D.Any_dicts, access)), body))
           )
        )

and compile_fields env decision locals access path span ~scoped fields k fail =
  let rec go previous locals = function
    | [] -> k locals
    | (label, pattern) :: rest ->
        let depth = if scoped then count_label label previous else 0 in
        let previous = if scoped then label :: previous else previous in
        compile_rp env decision locals
          (field_access span label depth access)
          (field_path label depth path) pattern
          (fun locals -> go previous locals rest)
          fail
  in
  go [] locals fields

let wrap_memo decision (tree : D.expr) =
  match decision.memo_local with
  | None -> tree
  | Some slot -> D.at tree.span (D.Memo_scope (slot, tree))

(* ------------------------------------------------------------------ *)
(* Exhaustiveness and redundancy                                       *)
(* ------------------------------------------------------------------ *)

let check_match_coverage env span root_type rows =
  match rows with
  | [] ->
      if inhabited env 0 root_type then
        error span "non-exhaustive match: no branch can match this value"
  | _ -> (
      match uncovered env [ root_type ] rows with
      | None -> ()
      | Some witness -> (
          match witness with
          | missing :: _ ->
              error span "non-exhaustive match; missing pattern: %s" (np_text missing)
          | [] -> error span "non-exhaustive match; missing pattern: _"
        )
    )

let check_redundancy env root_type resolved rows =
  let previous = ref [] in
  List.iter2
    (fun (_, pattern) row ->
      if
        (not (useful env [ root_type ] !previous row))
        || (!previous <> [] && Option.is_none (uncovered env [ root_type ] !previous))
      then error pattern.rspan "this match branch is unreachable";
      previous := row :: !previous
    )
    resolved rows

(* ------------------------------------------------------------------ *)
(* TypeId reflection and Any coverage                                  *)
(* ------------------------------------------------------------------ *)

let is_type_id_type (typ : Types.t) =
  match Types.repr typ with Types.TCon info -> Types.is_core "TypeId" info | _ -> false

let any_row_of (typ : Types.t) =
  match Types.repr typ with
  | Types.TApp (head, row) -> (
      match Types.repr head with
      | Types.TCon info when Types.is_core "Any" info -> Some row
      | _ -> None
    )
  | _ -> None

type type_pat = TP_any | TP_con of Types.tcon_info * type_pat list | TP_other

let rec type_pat_of_type (typ : Types.t) =
  match Types.repr typ with
  | Types.TSkolem _ | Types.TBound _ | Types.TVar _ -> TP_any
  | Types.TCon info -> TP_con (info, [])
  | Types.TApp _ -> (
      let head, arguments = Types.spine typ in
      match Types.repr head with
      | Types.TCon info -> TP_con (info, List.map type_pat_of_type arguments)
      | _ -> TP_any
    )
  | Types.TArrow _ | Types.TTuple _ | Types.TRow_empty | Types.TRow_extend _
  | Types.TTraits_empty | Types.TTraits_extend _ | Types.TForall _ | Types.TQual _ ->
      TP_other

let reflect_coverage_pattern typ =
  let seen = Hashtbl.create 4 in
  let rec linear typ =
    match Types.repr typ with
    | Types.TSkolem (binder, _) | Types.TBound binder ->
        if Hashtbl.mem seen binder.binder_id then false
        else (
          Hashtbl.add seen binder.binder_id ();
          true
        )
    | Types.TApp (a, b)
    | Types.TArrow (a, b)
    | Types.TRow_extend (_, a, b)
    | Types.TTraits_extend (a, b) ->
        linear a && linear b
    | Types.TTuple types -> List.for_all linear types
    | Types.TVar _ | Types.TForall _ | Types.TQual _ | Types.TCon _ | Types.TRow_empty
    | Types.TTraits_empty ->
        true
  in
  if linear typ then type_pat_of_type typ else TP_other

type type_witness = W_any | W_con of Types.tcon_info * type_witness list

let rec kind_arrows acc kind =
  match kind with
  | Types.KArrow (argument, result) -> kind_arrows (argument :: acc) result
  | result -> (List.rev acc, result)

(** Specialize a whole matrix row at once, preserving correlations between arguments.
    Querying with a wildcard checks exhaustiveness; querying with the next pattern checks
    whether it covers anything new. *)
let rec type_pat_uncovered env kinds matrix query =
  if matrix = [] then Some (List.map (fun _ -> W_any) query)
  else
    match (kinds, query) with
    | [], [] -> None
    | kind :: rest_kinds, head :: rest_query -> (
        let specialize (constructor : Types.tcon_info) argument_kinds arguments =
          let arity = List.length arguments in
          let specialized =
            List.filter_map
              (function
                | TP_any :: rest -> Some (List.init arity (fun _ -> TP_any) @ rest)
                | TP_con (info, arguments) :: rest
                  when info.stamp = constructor.stamp && List.length arguments = arity ->
                    Some (arguments @ rest)
                | _ -> None
                )
              matrix
          in
          let rec split count acc values =
            if count = 0 then (List.rev acc, values)
            else
              match values with
              | value :: values -> split (count - 1) (value :: acc) values
              | [] -> (List.rev acc, [])
          in
          Option.map
            (fun witness ->
              let arguments, rest = split arity [] witness in
              W_con (constructor, arguments) :: rest
            )
            (type_pat_uncovered env (argument_kinds @ rest_kinds) specialized
               (arguments @ rest_query)
            )
        in
        match head with
        | TP_con (constructor, arguments) ->
            let kinds, _ = kind_arrows [] constructor.kind in
            specialize constructor (List.take (List.length arguments) kinds) arguments
        | TP_any | TP_other -> (
            let defaults =
              List.filter_map (function TP_any :: rest -> Some rest | _ -> None) matrix
            in
            match type_pat_uncovered env rest_kinds defaults rest_query with
            | None -> None
            | Some missing -> (
                match (kind, head) with
                | Types.KUser _, TP_any -> (
                    match env.promoted kind with
                    | [] -> Some (W_any :: missing)
                    | constructors -> (
                        let present (constructor : Types.tcon_info) =
                          List.exists
                            (function
                              | TP_con (info, _) :: _ -> info.stamp = constructor.stamp
                              | _ -> false
                              )
                            matrix
                        in
                        let arguments (constructor : Types.tcon_info) =
                          let kinds, _ = kind_arrows [] constructor.kind in
                          (kinds, List.map (fun _ -> TP_any) kinds)
                        in
                        match List.find_opt (fun c -> not (present c)) constructors with
                        | Some constructor ->
                            let kinds, _ = arguments constructor in
                            Some
                              (W_con (constructor, List.map (fun _ -> W_any) kinds)
                              :: missing
                              )
                        | None ->
                            List.find_map
                              (fun constructor ->
                                let kinds, pats = arguments constructor in
                                specialize constructor kinds pats
                              )
                              constructors
                      )
                  )
                | _ -> Some (W_any :: missing)
              )
          )
      )
    | _ -> invalid_arg "Pattern: type-pattern query/kind arity mismatch"

let rec type_witness_text = function
  | W_any -> "_"
  | W_con (info, []) -> info.Types.name
  | W_con (info, arguments) ->
      info.Types.name ^ " "
      ^ String.concat " "
          (List.map
             (fun argument ->
               match argument with
               | W_any -> "_"
               | _ -> "(" ^ type_witness_text argument ^ ")"
             )
             arguments
          )

let rp_irrefutable (pattern : rp) =
  match pattern.rnode with
  | R_wild | R_var _ -> true
  | R_reflect { matched; subject; _ } -> (
      match (subject, Types.repr matched) with
      | Some _, (Types.TSkolem _ | Types.TBound _) -> true
      | _ -> false
    )
  | R_any _ | R_lit _ | R_ctor _ | R_tuple _ | R_record _ | R_row _ | R_variant _
  | R_peel _ | R_view _ | R_hidden _ ->
      false

let rec rp_payload_irrefutable (pattern : rp) =
  match pattern.rnode with
  | R_wild | R_var _ -> true
  | R_hidden inner -> rp_payload_irrefutable inner
  | R_tuple members -> List.for_all rp_payload_irrefutable members
  | R_record fields ->
      List.for_all (fun (_, member) -> rp_payload_irrefutable member) fields
  | R_row (fields, tail) -> (
      List.for_all (fun (_, member) -> rp_payload_irrefutable member) fields
      && match tail with None -> true | Some tail -> rp_payload_irrefutable tail
    )
  | R_lit _ | R_ctor _ | R_variant _ | R_peel _ | R_view _ | R_reflect _ | R_any _ ->
      false

let any_irrefutable (pattern : rp) =
  match pattern.rnode with
  | R_wild | R_var _ -> true
  | R_any { payload; _ } -> rp_payload_irrefutable payload
  | _ -> false

let closed_type_uncovered env kind matrix =
  match kind with
  | Some (Types.KUser _ as kind) -> type_pat_uncovered env [ kind ] matrix [ TP_any ]
  | _ -> Some [ W_any ]

let check_reflect_coverage env span resolved =
  let rec check kind matrix complete = function
    | [] -> (
        if not complete then
          match kind with
          | Some (Types.KUser _ as kind) -> (
              match closed_type_uncovered env (Some kind) matrix with
              | None -> ()
              | Some witness ->
                  let witness =
                    match witness with
                    | witness :: _ -> type_witness_text witness
                    | [] -> "_"
                  in
                  error span "non-exhaustive type match; missing pattern: type %s" witness
            )
          | _ -> error span "non-exhaustive match on TypeId; add a _ fallback branch"
      )
    | (pattern : rp) :: rest -> (
        if complete then error pattern.rspan "this match branch is unreachable";
        if rp_irrefutable pattern then (
          if closed_type_uncovered env kind matrix = None then
            error pattern.rspan "this match branch is unreachable";
          check kind matrix true rest
        )
        else
          match pattern.rnode with
          | R_reflect { matched; kind; subject; _ } ->
              let query = reflect_coverage_pattern matched in
              if type_pat_uncovered env [ kind ] matrix [ query ] = None then
                error pattern.rspan "this match branch is unreachable";
              check subject ([ query ] :: matrix) false rest
          | _ ->
              error pattern.rspan
                "only type patterns, wildcards or variables can match a TypeId"
      )
  in
  check None [] false resolved

let check_any_coverage span resolved =
  let complete = ref false in
  List.iter
    (fun (pattern : rp) ->
      if !complete then error pattern.rspan "this match branch is unreachable";
      if any_irrefutable pattern then complete := true
    )
    resolved;
  if not !complete then
    error span "non-exhaustive match on Any; missing pattern: Any (type t, _)"

(* ------------------------------------------------------------------ *)
(* Expression lowering                                                 *)
(* ------------------------------------------------------------------ *)

type locals = (string * D.local) list

let resolve_value_local locals path =
  match path with [ name ] -> List.assoc_opt name locals | _ -> None

let resolve_value_global env path =
  match scope_opt env env.current with
  | Some scope -> scope.resolve_value path
  | None -> None

let resolve_constructor_current env path =
  match scope_opt env env.current with
  | Some scope -> resolve_constructor env scope path
  | None -> None

let resolve_pattern_current env path =
  match scope_opt env env.current with
  | Some scope -> resolve_pattern_global scope path
  | None -> None

let lower_variant_payload span payload =
  match payload with
  | None -> D.at span (D.Literal C.L_unit)
  | Some expression -> expression

(* ------------------------------------------------------------------ *)
(* Evidence lowering                                                   *)
(* ------------------------------------------------------------------ *)

let rec lower_evidence_node state lookup span (ev : Evidence.t) : D.expr =
  let at node = D.at span node in
  let recurse = lower_evidence_node state lookup span in
  let apply head arguments =
    List.fold_left
      (fun function_ argument -> at (D.Apply (function_, recurse argument)))
      head arguments
  in
  match ev with
  | Evidence.Ev_zero ->
      error span "internal error: zero-slot evidence has no runtime representation"
  | Evidence.Ev_var id -> (
      match lookup id with
      | Some local -> at (D.Var (D.Local local))
      | None -> error span "internal error: unbound dictionary evidence variable %d" id
    )
  | Evidence.Ev_global global -> at (D.Var (D.Global global))
  | Evidence.Ev_super (dict, index) -> at (D.Dict_super (recurse dict, index))
  | Evidence.Ev_instance (global, arguments) ->
      let apply_arguments head arguments =
        List.fold_left
          (fun function_ argument ->
            at (D.Apply (function_, at (D.Make_once (recurse argument))))
          )
          head arguments
      in
      apply_arguments (at (D.Var (D.Global global))) arguments
  | Evidence.Ev_qapply (function_, []) ->
      (* A quantified dictionary with no remaining runtime premises is compiled as a
         one-argument closure; the eager argument is ignored. *)
      at (D.Apply (recurse function_, at (D.Literal Core_ast.L_unit)))
  | Evidence.Ev_qapply (function_, arguments) -> apply (recurse function_) arguments
  | Evidence.Ev_qlam (ids, body) ->
      let bound = List.map (fun id -> (id, fresh state)) ids in
      let lookup id =
        match List.assoc_opt id bound with Some local -> Some local | None -> lookup id
      in
      let body = lower_evidence_node state lookup span body in
      let parameters = if bound = [] then [ fresh state ] else List.map snd bound in
      List.fold_right (fun local body -> at (D.Fun (local, body))) parameters body
  | Evidence.Ev_row_empty -> at D.Row_dict_empty
  | Evidence.Ev_row_extend (label, field, tail) ->
      at (D.Row_dict_extend (label, recurse field, recurse tail))
  | Evidence.Ev_row_super (dict, index) -> at (D.Row_dict_super (recurse dict, index))
  | Evidence.Ev_row_field (dict, label) -> at (D.Row_dict_field (label, recurse dict))
  | Evidence.Ev_row_rest (dict, label) -> at (D.Row_dict_rest (label, recurse dict))
  | Evidence.Ev_typerep_con (stamp, name) -> at (D.Typerep_con (stamp, name))
  | Evidence.Ev_typerep_app (function_, argument) ->
      at (D.Typerep_app (recurse function_, recurse argument))
  | Evidence.Ev_typerep_row_type_empty -> at (D.Typerep_row_type [])
  | Evidence.Ev_typerep_row_type (label, field, rest) ->
      at (D.Typerep_row_type_extend (label, recurse field, recurse rest))
  | Evidence.Ev_typerep_row_proto_empty -> at (D.Typerep_row_proto [])
  | Evidence.Ev_typerep_row_proto (member, rest) ->
      at (D.Typerep_row_proto_extend (recurse member, recurse rest))
  | Evidence.Ev_typerep_app_fun typ -> at (D.Project (D.Typerep_app_fun, recurse typ))
  | Evidence.Ev_typerep_app_arg typ -> at (D.Project (D.Typerep_app_arg, recurse typ))
  | Evidence.Ev_typerep_row_type_field (typ, label) ->
      at (D.Project (D.Typerep_row_type_field label, recurse typ))
  | Evidence.Ev_typerep_row_type_rest (typ, label) ->
      at (D.Project (D.Typerep_row_type_rest label, recurse typ))
  | Evidence.Ev_typerep_row_proto_remove (row, proto) ->
      at (D.Project (D.Typerep_row_proto_remove (recurse proto), recurse row))
  | Evidence.Ev_proto_empty -> at D.Proto_dict_empty
  | Evidence.Ev_proto_extend (proto, dict, rest) ->
      at (D.Proto_dict_extend (recurse proto, recurse dict, recurse rest))
  | Evidence.Ev_proto_find (proto, dict) ->
      at (D.Proto_dict_find (recurse proto, recurse dict))
  | Evidence.Ev_proto_remove (proto, dict) ->
      at (D.Proto_dict_remove (recurse proto, recurse dict))
  | Evidence.Ev_lazy dict -> at (D.Make_once (recurse dict))
  | Evidence.Ev_force dict -> at (D.Force_once (recurse dict))

let lower_slot state lookup span slot =
  match !slot with
  | Some ev -> lower_evidence_node state lookup span ev
  | None ->
      error span "internal error: dictionary evidence was not resolved before lowering"

let rec lower_expr state env locals (expression : Typed_ast.expr) =
  let at node = D.at expression.Typed_ast.span node in
  match expression.Typed_ast.node with
  | Typed_ast.E_var qname -> (
      let path = qtexts qname in
      match resolve_value_local locals path with
      | Some local -> at (D.Var (D.Local local))
      | None -> (
          match resolve_value_global env path with
          | Some global -> at (D.Var (D.Global global))
          | None -> error expression.span "unbound value '%s'" (String.concat "." path)
        )
    )
  | Typed_ast.E_con qname -> (
      let path = qtexts qname in
      match resolve_constructor_current env path with
      | Some constructor -> at (D.Constructor constructor.runtime)
      | None -> (
          match resolve_pattern_current env path with
          | Some global -> at (D.Var (D.Global global))
          | None ->
              error expression.span "unbound constructor or pattern '%s'"
                (String.concat "." path)
        )
    )
  | Typed_ast.E_literal literal -> at (D.Literal literal)
  | Typed_ast.E_variant name ->
      at (D.Poly (name, lower_variant_payload expression.span None))
  | Typed_ast.E_type (_, _, slot) ->
      lower_slot state
        (fun id -> List.assoc_opt (evidence_key id) locals)
        expression.Typed_ast.span slot
  | Typed_ast.E_annot (inner, _) -> lower_expr state env locals inner
  | Typed_ast.E_tuple elements ->
      at (D.Tuple (List.map (lower_expr state env locals) elements))
  | Typed_ast.E_record fields ->
      at
        (D.Record
           (List.map
              (fun (label, value) -> (label, lower_expr state env locals value))
              fields
           )
        )
  | Typed_ast.E_row_empty -> at (D.Record [])
  | Typed_ast.E_row_extend (base, fields) ->
      at
        (D.Row_extend
           ( List.map
               (fun (label, value) -> (label, lower_expr state env locals value))
               fields,
             lower_expr state env locals base
           )
        )
  | Typed_ast.E_row_update (base, fields) ->
      at
        (D.Row_update
           ( lower_expr state env locals base,
             List.map
               (fun (label, value) -> (label, lower_expr state env locals value))
               fields
           )
        )
  | Typed_ast.E_row_remove (base, label) ->
      at (D.Row_remove (lower_expr state env locals base, label))
  | Typed_ast.E_select (receiver, label) ->
      at (D.Project (D.Field (label, 0), lower_expr state env locals receiver))
  | Typed_ast.E_apply ({ Typed_ast.node = Typed_ast.E_variant name; _ }, payload) ->
      at (D.Poly (name, lower_expr state env locals payload))
  | Typed_ast.E_apply (function_, argument) ->
      at
        (D.Apply
           (lower_expr state env locals function_, lower_expr state env locals argument)
        )
  | Typed_ast.E_variant_inject (name, payload) ->
      at (D.Inject (name, lower_expr state env locals payload))
  | Typed_ast.E_neg inner -> at (D.Neg (lower_expr state env locals inner))
  | Typed_ast.E_seq (first, second) ->
      at (D.Seq (lower_expr state env locals first, lower_expr state env locals second))
  | Typed_ast.E_if (condition, then_, else_) ->
      at
        (D.If
           ( lower_expr state env locals condition,
             lower_expr state env locals then_,
             lower_expr state env locals else_
           )
        )
  | Typed_ast.E_evidence_apply (function_, slots) ->
      let lookup id = List.assoc_opt (evidence_key id) locals in
      let function_ = lower_expr state env locals function_ in
      List.fold_left
        (fun function_ slot ->
          at (D.Apply (function_, lower_slot state lookup expression.Typed_ast.span slot))
        )
        function_ slots
  | Typed_ast.E_evidence_fun (ids, body) ->
      let bound = List.map (fun id -> (id, fresh state)) ids in
      let locals =
        List.map (fun (id, local) -> (evidence_key id, local)) bound @ locals
      in
      let body = lower_expr state env locals body in
      List.fold_right (fun (_, local) body -> at (D.Fun (local, body))) bound body
  | Typed_ast.E_evidence slot ->
      lower_slot state
        (fun id -> List.assoc_opt (evidence_key id) locals)
        expression.Typed_ast.span slot
  | Typed_ast.E_fun (pattern, body) -> lower_function state env locals pattern body
  | Typed_ast.E_match (scrutinee, arms) ->
      lower_match state env locals expression.span scrutinee arms
  | Typed_ast.E_let (group, body) ->
      let names =
        List.map
          (fun (binding : Typed_ast.binding) -> (text binding.name, fresh state))
          group.bindings
      in
      let all_locals = names @ locals in
      let values =
        if group.recursive then
          List.map2
            (fun (binding : Typed_ast.binding) (_, local) ->
              (local, lower_expr state env all_locals binding.value)
            )
            group.bindings names
        else
          let rec go environment = function
            | [] -> []
            | ((binding : Typed_ast.binding), (name, local)) :: rest ->
                let value = lower_expr state env environment binding.value in
                (local, value) :: go ((name, local) :: environment) rest
          in
          go locals (List.combine group.bindings names)
      in
      let body = lower_expr state env all_locals body in
      if values = [] then body else at (D.Let_group (group.recursive, values, body))

and lower_match state env locals span scrutinee arms =
  let root = fresh state in
  let scrutinee_expr = lower_expr state env locals scrutinee in
  let root_access = D.at scrutinee.Typed_ast.span (D.Var (D.Local root)) in
  let resolved =
    List.map (fun (arm : Typed_ast.arm) -> (arm, resolve_root env arm.arm_pattern)) arms
  in
  let root_type = scrutinee.Typed_ast.typ in
  let patterns = List.map snd resolved in
  ( if is_type_id_type root_type then check_reflect_coverage env span patterns
    else
      match any_row_of root_type with
      | Some _ -> check_any_coverage span patterns
      | None ->
          let rows = List.map (fun rp -> [ to_np env rp ]) patterns in
          check_match_coverage env span root_type rows;
          check_redundancy env root_type resolved rows
  );
  let decision = make_decision state in
  let rec build = function
    | [] -> D.at span (D.Fail "match failure")
    | ((arm : Typed_ast.arm), rp) :: rest ->
        let target = build rest in
        let label = fresh state in
        let body =
          compile_rp env decision locals root_access [] rp
            (fun locals -> lower_expr state env locals arm.arm_body)
            (D.at span (D.Jump label))
        in
        D.at span (D.Join (label, target, body))
  in
  let tree = wrap_memo decision (build resolved) in
  D.at span (D.Let (root, scrutinee_expr, tree))

and lower_function state env locals (pattern : Typed_ast.pattern) body =
  let root = fresh state in
  let resolved = resolve_root env pattern in
  let root_type = pattern.Typed_ast.typ in
  ( if is_type_id_type root_type then check_reflect_coverage env pattern.span [ resolved ]
    else
      match any_row_of root_type with
      | Some _ -> check_any_coverage pattern.span [ resolved ]
      | None -> (
          let row = [ to_np env resolved ] in
          match uncovered env [ root_type ] [ row ] with
          | None -> ()
          | Some _ ->
              error pattern.span
                "non-exhaustive function argument pattern; add a match expression"
        )
  );
  let decision = make_decision state in
  let access = D.at pattern.span (D.Var (D.Local root)) in
  let failure = D.at pattern.span (D.Fail "function argument match failure") in
  let tree =
    compile_rp env decision locals access [] resolved
      (fun locals -> lower_expr state env locals body)
      failure
  in
  D.at pattern.span (D.Fun (root, wrap_memo decision tree))

(* ------------------------------------------------------------------ *)
(* Entry points                                                        *)
(* ------------------------------------------------------------------ *)

let make_state ?(min_local = 0) evidence =
  let maximum =
    List.fold_left (fun maximum (_, local) -> max maximum local) (-1) evidence
  in
  { next = max min_local (maximum + 1) }

let lower_with_evidence ?(min_local = 0) env evidence expression =
  let locals = List.map (fun (id, local) -> (evidence_key id, local)) evidence in
  lower_expr (make_state ~min_local evidence) env locals expression

let lower_evidence ?(min_local = 0) span evidence (value : Evidence.t) =
  let lookup id = List.assoc_opt id evidence in
  lower_evidence_node (make_state ~min_local evidence) lookup span value

let lower env expression = lower_with_evidence env [] expression

(** Runtime construction function for a bidirectional pattern synonym. *)
let lower_synonym env definition =
  let state = make_state [] in
  match definition.rhs with
  | Typed_ast.View (_, value) -> lower_expr state env [] value
  | Typed_ast.Synonym pattern ->
      check_binders pattern;
      require_distinct pattern.span definition.params;
      let names = List.map text definition.params in
      let locals = List.map (fun name -> (name, fresh state)) names in
      let lookup_locals name =
        match List.assoc_opt name locals with
        | Some local -> local
        | None -> error pattern.span "unbound pattern synonym parameter '%s'" name
      in
      let rec construct (pattern : Typed_ast.pattern) =
        let at node = D.at pattern.Typed_ast.span node in
        match pattern.Typed_ast.node with
        | Typed_ast.P_var name -> at (D.Var (D.Local (lookup_locals (text name))))
        | Typed_ast.P_literal literal -> at (D.Literal literal)
        | Typed_ast.P_annot (inner, _) -> construct inner
        | Typed_ast.P_tuple elements -> at (D.Tuple (List.map construct elements))
        | Typed_ast.P_record fields ->
            ( match nominal_of_typ env pattern.typ with
            | Some { layout = Kind.Record; fields = declared; _ } ->
                require_distinct pattern.span (List.map fst fields);
                List.iter
                  (fun (name, _) ->
                    if
                      not
                        (List.exists
                           (fun (label, _) -> String.equal name (text label))
                           fields
                        )
                    then error pattern.span "record synonym is missing field '%s'" name
                  )
                  declared
            | _ -> ()
            );
            at
              (D.Record (List.map (fun (label, inner) -> (label, construct inner)) fields))
        | Typed_ast.P_row_record (fields, tail) -> (
            let fields =
              List.map (fun (label, inner) -> (label, construct inner)) fields
            in
            match tail with
            | None -> at (D.Record fields)
            | Some tail -> at (D.Row_extend (fields, construct tail))
          )
        | Typed_ast.P_variant (name, payload) ->
            at
              (D.Poly
                 (name, lower_variant_payload pattern.span (Option.map construct payload))
              )
        | Typed_ast.P_variant_peel (_, _) ->
            error pattern.span "a peeled variant pattern cannot construct a value"
        | Typed_ast.P_wild ->
            error pattern.span "a wildcard cannot appear in a pattern synonym"
        | Typed_ast.P_type _ -> error pattern.span "type patterns are not constructible"
        | Typed_ast.P_reflect _ | Typed_ast.P_any _ ->
            error pattern.span
              "reflected type patterns and Any unpacking are not constructible"
        | Typed_ast.P_evidence (_, _) ->
            error pattern.span
              "a pattern synonym cannot construct a constructor that seals dictionary \
               evidence"
        | Typed_ast.P_con (qname, arguments) -> (
            let path = qtexts qname in
            let arguments = List.map construct arguments in
            match resolve_constructor_current env path with
            | Some constructor ->
                List.fold_left
                  (fun function_ argument -> at (D.Apply (function_, argument)))
                  (at (D.Constructor constructor.runtime))
                  arguments
            | None -> (
                match resolve_pattern_current env path with
                | Some global ->
                    ( match (env.definition global).rhs with
                    | Typed_ast.View _ ->
                        error pattern.span "a view is not a bidirectional constructor"
                    | Typed_ast.Synonym _ -> ()
                    );
                    List.fold_left
                      (fun function_ argument -> at (D.Apply (function_, argument)))
                      (at (D.Var (D.Global global)))
                      arguments
                | None ->
                    error pattern.span "unbound constructor or pattern '%s'"
                      (String.concat "." path)
              )
          )
      in
      let body = construct pattern in
      List.fold_right
        (fun (_, local) body -> D.at pattern.span (D.Fun (local, body)))
        locals body
