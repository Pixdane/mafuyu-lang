(** Bidirectional Hindley–Milner inference with Rémy levels, Simple Subsumption rank-N
    checking, whole-program value restriction, GADT branch refinement and Leijen-style row
    records/variants.

    Phase 1a deliberately keeps the surface syntax: the result is a {!Typed_ast} tree in
    which every expression and pattern node carries the resolved {!Types.t}. There is no
    lowering, exhaustiveness analysis or constraint solving here. *)

type pattern_entry = { pattern_scheme : Types.t; bidirectional : bool }

type env = {
  current_module : string;
  kinds : Kind.env;
  lookup_value : string list -> Types.t option;
  lookup_constructor : string list -> Kind.constructor option;
  lookup_pattern : string list -> pattern_entry option;
  records : Kind.nominal list;
  lookup_newtype : int -> (Types.binder list * Types.t) option;
      (** Visible constructor axioms only: a [newtype] stamp maps to its parameters and
          underlying representation when the constructor is in the current scope. *)
  solver : Solver.env;
      (** Trait and instance tables consumed by the constraint solver. *)
  validate_signature : Span.t -> Types.t -> unit;
      (** Driver-provided trait declaration check for resolved annotations and prepared
          binding signatures. *)
}

type binding_input = {
  binding : Core_ast.binding;
  span : Span.t;
  signature : Types.t option;
}

exception Error of Diagnostic.t

module String_set = Set.Make (String)

let text = Symbol.text
let qname_path (qname : Core_ast.qname) = List.map text qname
let qname_string path = String.concat "." path

(* ------------------------------------------------------------------ *)
(* Diagnostics                                                         *)
(* ------------------------------------------------------------------ *)

let error span fmt =
  Printf.ksprintf
    (fun message -> raise (Error (Diagnostic.make Diagnostic.Type span message)))
    fmt

let kind_guard f = try f () with Kind.Error diagnostic -> raise (Error diagnostic)

(* ------------------------------------------------------------------ *)
(* Typing context                                                      *)
(* ------------------------------------------------------------------ *)

type deferred_item = {
  left : Types.t;
  right : Types.t;
  lock : int;
  equations : (int * Types.t) list ref;
  span : Span.t;
}

type state = {
  mutable level : int;
  mutable lock : int;
  mutable deferred : deferred_item list;
  solver : Solver.state;
  mutable wanted : Solver.wanted list;
  mutable givens : (Types.constraint_ * Evidence.t) list;
  mutable pack_rows : (Types.tvar * Types.t) list;
      (** Row metavariables introduced by a [Core.pack] instantiation, paired with the
          packed type argument. Only these may be closed to [{}] by the late orphan-tail
          default, and only for a concrete packed type. *)
}
(** Wanted constraints are solved per declaration. [wanted] keeps the pending items in
    creation order; [givens] is the current lexical evidence scope (signature parameters,
    instance premises and GADT-sealed dictionaries). Both are captured by
    {!Solver.make_wanted} at the instantiation site, so leaving a branch cannot invalidate
    a deferred goal. *)

type ctx = {
  env : env;
  st : state;
  locals : (string * Types.t) list;
  module_bindings : (string * Types.t) list;
  type_scope : (string * Types.t) list;
  equations : (int * Types.t) list ref;
  mono_local : bool;
  checking_synonym : bool;
}

let fresh_ty ctx = Types.fresh ~level:ctx.st.level Types.KType
let fresh_row ctx = Types.fresh ~level:ctx.st.level Types.KRow

(** Dereference links and branch-local skolem refinements at the head. *)
let rec top ctx ty =
  match Types.repr ty with
  | Types.TSkolem (binder, _) as rigid -> (
      match List.assoc_opt binder.binder_id !(ctx.equations) with
      | Some refined -> top ctx refined
      | None -> rigid
    )
  | resolved -> resolved

let with_locals ctx bindings = { ctx with locals = bindings @ ctx.locals }

(* ------------------------------------------------------------------ *)
(* Primitive (Core) type constructors                                  *)
(* ------------------------------------------------------------------ *)

let primitive_entry ctx name =
  match ctx.env.kinds.lookup_type [ "Core"; name ] with
  | Some _ as entry -> entry
  | None -> ctx.env.kinds.lookup_type [ name ]

let prim_info_opt ctx name =
  match primitive_entry ctx name with
  | Some (Kind.Nominal nominal) -> Some nominal.info
  | _ -> None

let prim_info ctx span name =
  match prim_info_opt ctx name with
  | Some info -> info
  | None -> error span "builtin type '%s' is not in scope" name

let prim_con ctx span name = Types.TCon (prim_info ctx span name)
let prim_app ctx span name argument = Types.TApp (prim_con ctx span name, argument)

let prim_app_arg ctx name ty =
  match Types.repr ty with
  | Types.TApp (head, argument) -> (
      match Types.repr head with
      | Types.TCon constructor -> (
          match prim_info_opt ctx name with
          | Some info when info.stamp = constructor.stamp -> Some argument
          | _ -> None
        )
      | _ -> None
    )
  | _ -> None

let unit_ty ctx span = prim_con ctx span "Unit"
let int_ty ctx span = prim_con ctx span "Int"
let float_ty ctx span = prim_con ctx span "Float"
let bool_ty ctx span = prim_con ctx span "Bool"
let string_ty ctx span = prim_con ctx span "String"
let type_id_ty ctx span = prim_con ctx span "TypeId"

(** Build a built-in predicate application such as [TypeRep t], [Persist t] or [Impls t r]
    from the nominal trait head in the core environment. *)
let builtin_predicate ctx span name arguments =
  List.fold_left
    (fun head argument -> Types.TApp (head, argument))
    (prim_con ctx span name) arguments

let type_rep_predicate ctx span typ = builtin_predicate ctx span "TypeRep" [ typ ]
let persist_predicate ctx span typ = builtin_predicate ctx span "Persist" [ typ ]
let impls_predicate ctx span typ row = builtin_predicate ctx span "Impls" [ typ; row ]

let literal_ty ctx span = function
  | Core_ast.L_unit -> unit_ty ctx span
  | Core_ast.L_bool _ -> bool_ty ctx span
  | Core_ast.L_int _ -> int_ty ctx span
  | Core_ast.L_float _ -> float_ty ctx span
  | Core_ast.L_string _ -> string_ty ctx span

let is_prim_ty ctx name ty =
  match Types.repr ty with
  | Types.TCon constructor -> (
      match prim_info_opt ctx name with
      | Some info -> info.stamp = constructor.stamp
      | None -> false
    )
  | _ -> false

let is_type_id ctx ty = is_prim_ty ctx "TypeId" (top ctx ty)

(* ------------------------------------------------------------------ *)
(* Rows and nominal records                                            *)
(* ------------------------------------------------------------------ *)

let row_of_fields fields tail =
  List.fold_right
    (fun (label, field) rest -> Types.TRow_extend (label, field, rest))
    fields tail

let rec_ty ctx span row = prim_app ctx span "Rec" row
let variant_ty ctx span row = prim_app ctx span "Variant" row

type field_lookup = Found of Types.t | Unknown | Missing

let rec find_field label row =
  match Types.repr row with
  | Types.TRow_extend (current, field, rest) ->
      if Symbol.equal current label then Found field else find_field label rest
  | Types.TVar _ -> Unknown
  | Types.TRow_empty -> Missing
  | _ -> Missing

let rec remove_field label row =
  match Types.repr row with
  | Types.TRow_extend (current, field, rest) -> (
      if Symbol.equal current label then Found rest
      else
        match remove_field label rest with
        | Found rest' -> Found (Types.TRow_extend (current, field, rest'))
        | other -> other
    )
  | Types.TVar _ -> Unknown
  | Types.TRow_empty -> Missing
  | _ -> Missing

let record_of_info ctx stamp =
  List.find_opt
    (fun (nominal : Kind.nominal) -> nominal.info.stamp = stamp)
    ctx.env.records

let nominal_head ctx ty =
  match Types.repr (top ctx ty) with
  | Types.TCon constructor -> Some constructor
  | Types.TApp _ -> (
      let head, _arguments = Types.spine (top ctx ty) in
      match Types.repr head with Types.TCon constructor -> Some constructor | _ -> None
    )
  | _ -> None

let instantiate ctx ty = Types.instantiate ~level:ctx.st.level ty

(* ------------------------------------------------------------------ *)
(* Structured constraints and scoped Coercible evidence               *)
(* ------------------------------------------------------------------ *)

let map_constraint_types = Types.map_constraint_types
let constraint_exists = Types.exists_constraint_type
let show_constraint = Types.show_constraint
let peel_leading = Types.peel
let qualify = Types.qualify

(** Lexical evidence scope. Signature parameters and GADT-sealed dictionaries are valid
    only for the current branch or checked body, so the caller restores the outer scope
    after the body has been typed. Pending goals copied the scope when they were created,
    which keeps a deferred proof valid across the restore. *)
let with_given_scope ctx f =
  let saved = ctx.st.givens in
  Fun.protect ~finally:(fun () -> ctx.st.givens <- saved) f

let add_given ctx constraint_ evidence =
  ctx.st.givens <- (constraint_, evidence) :: ctx.st.givens

(** [Coercible], [Persist], [CLacks] and zero-slot [RowFields] proofs are erased at
    compile time; only the remaining constraints receive a runtime dictionary slot. *)
let nonzero_slot constraint_ = not (Evidence.is_zero_slot_constraint constraint_)

(** Enqueue one wanted proof obligation. The returned slot is filled by the solver and is
    only meaningful for non-zero-slot constraints. *)
let enqueue_constraint ctx ~span constraint_ =
  let wanted =
    Solver.make_wanted ~span ~gadt_level:ctx.st.lock ~equations:ctx.equations
      ~givens:ctx.st.givens constraint_
  in
  ctx.st.wanted <- wanted :: ctx.st.wanted;
  (constraint_, Solver.slot wanted)

let wanted_constraints ctx ~span constraints =
  List.map (enqueue_constraint ctx ~span) constraints

let evidence_apply span slots expr typ =
  match slots with
  | [] -> expr
  | slots -> Typed_ast.at span typ (Typed_ast.E_evidence_apply (expr, slots))

(** Instantiate a scheme for a use site. The quantified variables are freshly
    instantiated, and every constraint becomes a wanted goal whose evidence slot must be
    applied to the value expression by the caller via {!evidence_apply}. Only non-zero
    slot constraints appear in the returned list, in declaration order. *)
let impls_rows constraint_ =
  let rows = ref [] in
  Types.iter_constraint_types
    (fun typ ->
      match Types.spine (Types.repr typ) with
      | Types.TCon head, [ subject; row ] when Types.is_core "Impls" head -> (
          match Types.repr row with
          | Types.TVar tvar -> rows := (tvar, subject) :: !rows
          | _ -> ()
        )
      | _ -> ()
    )
    constraint_;
  !rows

let instantiate_use ?(pack = false) ctx ~span typ =
  let binders, constraints, body = peel_leading typ in
  let mapping =
    List.map
      (fun binder ->
        (binder.Types.binder_id, Types.fresh_from_binder ~level:ctx.st.level binder)
      )
      binders
  in
  let body = if mapping = [] then body else Types.subst mapping body in
  let constraints = List.map (Types.subst_constraint mapping) constraints in
  if pack then
    List.iter
      (fun constraint_ -> ctx.st.pack_rows <- impls_rows constraint_ @ ctx.st.pack_rows)
      constraints;
  let slots =
    List.filter_map
      (fun (constraint_, slot) -> if nonzero_slot constraint_ then Some slot else None)
      (wanted_constraints ctx ~span constraints)
  in
  (body, slots)

(** Physical runtime arity and surface arity of a constructor scheme. Sealed dictionary
    evidence occupies one leading payload slot per non-zero-slot constraint; zero-slot
    proofs are erased and therefore never change the runtime layout. *)
let constructor_arities scheme =
  let _binders, constraints, body = peel_leading scheme in
  let rec arrows count typ =
    match Types.repr typ with
    | Types.TArrow (_, codomain) -> arrows (count + 1) codomain
    | _ -> count
  in
  let source = arrows 0 body in
  let slots =
    List.fold_left
      (fun count constraint_ ->
        if Evidence.is_zero_slot_constraint constraint_ then count else count + 1
      )
      0 constraints
  in
  (source + slots, source)

(** Instantiate a polymorphic type without generating proof obligations: used when two
    types are merely compared and the expression has already been dictionary-abstracted.
*)
let instantiate_type ctx typ =
  let binders, _constraints, body = peel_leading typ in
  let mapping =
    List.map
      (fun binder ->
        (binder.Types.binder_id, Types.fresh_from_binder ~level:ctx.st.level binder)
      )
      binders
  in
  if mapping = [] then body else Types.subst mapping body

(** Instantiate the type of an expression that is being used as a value: instantiate its
    leading quantifiers, enqueue the corresponding dictionaries and apply them. *)
let use_expr ctx ~span (expression : Typed_ast.expr) =
  let body, slots = instantiate_use ctx ~span expression.Typed_ast.typ in
  (body, evidence_apply span slots expression body)

(** Free metavariables that occur inside constraints: an expansive binding may not
    generalise them, because the proof obligation would silently become a scheme promise.
*)
let constraint_metas typ =
  let seen = Hashtbl.create 8 in
  let found = ref [] in
  let add typ =
    List.iter
      (fun (tvar : Types.tvar) ->
        if not (Hashtbl.mem seen tvar.Types.id) then begin
          Hashtbl.add seen tvar.Types.id ();
          found := tvar :: !found
        end
      )
      (Types.free_vars typ)
  in
  let rec go typ =
    match Types.repr typ with
    | Types.TQual (constraints, body) ->
        List.iter (Types.iter_constraint_types add) constraints;
        go body
    | Types.TForall (_, body) -> go body
    | Types.TApp (head, argument) ->
        go head;
        go argument
    | Types.TArrow (domain, codomain) ->
        go domain;
        go codomain
    | Types.TTuple elements -> List.iter go elements
    | Types.TRow_extend (_, field, rest) | Types.TTraits_extend (field, rest) ->
        go field;
        go rest
    | Types.TVar _ | Types.TBound _ | Types.TSkolem _ | Types.TCon _ | Types.TRow_empty
    | Types.TTraits_empty ->
        ()
  in
  go typ;
  List.rev !found

(* ------------------------------------------------------------------ *)
(* Variance and value restriction                                      *)
(* ------------------------------------------------------------------ *)

type polarity = Positive | Negative | Neutral

let flip = function Positive -> Negative | Negative -> Positive | Neutral -> Neutral

let under_variance variance polarity =
  match variance with
  | Types.Covariant -> polarity
  | Types.Contravariant -> flip polarity
  | Types.Invariant -> Neutral
  | Types.Bivariant -> Positive

let occurs_bad ~matches ty =
  let rec go polarity ty =
    let ty = Types.repr ty in
    match ty with
    | Types.TVar tvar -> matches (`Var tvar) && polarity <> Positive
    | Types.TBound binder -> matches (`Bound binder) && polarity <> Positive
    | Types.TSkolem (binder, _) -> matches (`Skolem binder) && polarity <> Positive
    | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty -> false
    | Types.TApp _ -> (
        let head, arguments = Types.spine ty in
        match Types.repr head with
        | Types.TCon constructor ->
            let rec check variances args =
              match (variances, args) with
              | _, [] -> false
              | Types.Bivariant :: rest, _ :: tail -> check rest tail
              | variance :: rest, arg :: tail ->
                  go (under_variance variance polarity) arg || check rest tail
              | [], _ -> List.exists (go Neutral) args
            in
            check constructor.variances arguments
        | _ -> go Neutral head || List.exists (go Neutral) arguments
      )
    | Types.TArrow (domain, codomain) -> go (flip polarity) domain || go polarity codomain
    | Types.TTuple elements -> List.exists (go polarity) elements
    | Types.TForall (_, body) -> go Neutral body
    | Types.TQual (constraints, body) ->
        (* A variable mentioned by a constraint is not safely generalisable at all: the
           constraint would silently be dropped or left ambiguous. *)
        List.exists (constraint_exists (go Neutral)) constraints || go polarity body
    | Types.TRow_extend (_, field, rest) -> go polarity field || go polarity rest
    | Types.TTraits_extend (protocol, rest) -> go Neutral protocol || go Neutral rest
  in
  go Positive ty

let tvar_occurs_bad tvar ty =
  occurs_bad
    ~matches:(function `Var other -> other.Types.id = tvar.Types.id | _ -> false)
    ty

let bound_occurs_bad binder ty =
  occurs_bad
    ~matches:(function
      | `Bound other -> other.Types.binder_id = binder.Types.binder_id | _ -> false
      )
    ty

(* ------------------------------------------------------------------ *)
(* Substitution / generalisation                                       *)
(* ------------------------------------------------------------------ *)

let rec subst_vars mapping ty =
  match Types.repr ty with
  | Types.TVar tvar -> (
      match List.assoc_opt tvar.Types.id mapping with
      | Some replacement -> replacement
      | None -> Types.TVar tvar
    )
  | Types.TBound _ | Types.TSkolem _ | Types.TCon _ | Types.TRow_empty
  | Types.TTraits_empty ->
      ty
  | Types.TApp (head, argument) ->
      Types.TApp (subst_vars mapping head, subst_vars mapping argument)
  | Types.TArrow (domain, codomain) ->
      Types.TArrow (subst_vars mapping domain, subst_vars mapping codomain)
  | Types.TTuple elements -> Types.TTuple (List.map (subst_vars mapping) elements)
  | Types.TForall (binders, body) -> Types.TForall (binders, subst_vars mapping body)
  | Types.TQual (constraints, body) ->
      Types.TQual
        ( List.map (map_constraint_types (subst_vars mapping)) constraints,
          subst_vars mapping body
        )
  | Types.TRow_extend (label, field, rest) ->
      Types.TRow_extend (label, subst_vars mapping field, subst_vars mapping rest)
  | Types.TTraits_extend (protocol, rest) ->
      Types.TTraits_extend (subst_vars mapping protocol, subst_vars mapping rest)

let rec rename_skolems mapping ty =
  match Types.repr ty with
  | Types.TSkolem (binder, _) -> (
      match List.assoc_opt binder.Types.binder_id mapping with
      | Some replacement -> replacement
      | None -> ty
    )
  | Types.TVar _ | Types.TBound _ | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty
    ->
      ty
  | Types.TApp (head, argument) ->
      Types.TApp (rename_skolems mapping head, rename_skolems mapping argument)
  | Types.TArrow (domain, codomain) ->
      Types.TArrow (rename_skolems mapping domain, rename_skolems mapping codomain)
  | Types.TTuple elements -> Types.TTuple (List.map (rename_skolems mapping) elements)
  | Types.TForall (binders, body) -> Types.TForall (binders, rename_skolems mapping body)
  | Types.TQual (constraints, body) ->
      Types.TQual
        ( List.map (map_constraint_types (rename_skolems mapping)) constraints,
          rename_skolems mapping body
        )
  | Types.TRow_extend (label, field, rest) ->
      Types.TRow_extend (label, rename_skolems mapping field, rename_skolems mapping rest)
  | Types.TTraits_extend (protocol, rest) ->
      Types.TTraits_extend (rename_skolems mapping protocol, rename_skolems mapping rest)

let rec occurs_skolem binder_id ty =
  match Types.repr ty with
  | Types.TSkolem (binder, _) -> binder.Types.binder_id = binder_id
  | Types.TVar _ | Types.TBound _ | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty
    ->
      false
  | Types.TApp (head, argument) ->
      occurs_skolem binder_id head || occurs_skolem binder_id argument
  | Types.TArrow (domain, codomain) ->
      occurs_skolem binder_id domain || occurs_skolem binder_id codomain
  | Types.TTuple elements -> List.exists (occurs_skolem binder_id) elements
  | Types.TForall (_, body) -> occurs_skolem binder_id body
  | Types.TQual (constraints, body) ->
      List.exists (constraint_exists (occurs_skolem binder_id)) constraints
      || occurs_skolem binder_id body
  | Types.TRow_extend (_, field, rest) | Types.TTraits_extend (field, rest) ->
      occurs_skolem binder_id field || occurs_skolem binder_id rest

(** A skolem created at or above [from_level] belongs to the current branch and must not
    appear in any type that survives the branch. *)
let rec has_skolem_from from_level ty =
  match Types.repr ty with
  | Types.TSkolem (_, level) -> level >= from_level
  | Types.TVar _ | Types.TBound _ | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty
    ->
      false
  | Types.TApp (head, argument) ->
      has_skolem_from from_level head || has_skolem_from from_level argument
  | Types.TArrow (domain, codomain) ->
      has_skolem_from from_level domain || has_skolem_from from_level codomain
  | Types.TTuple elements -> List.exists (has_skolem_from from_level) elements
  | Types.TForall (_, body) -> has_skolem_from from_level body
  | Types.TQual (constraints, body) ->
      List.exists (constraint_exists (has_skolem_from from_level)) constraints
      || has_skolem_from from_level body
  | Types.TRow_extend (_, field, rest) | Types.TTraits_extend (field, rest) ->
      has_skolem_from from_level field || has_skolem_from from_level rest

let abstract_metas ~level ~allow ~protected ty =
  let candidates =
    List.filter
      (fun (v : Types.tvar) ->
        if v.level <= level || protected v.id then false
        else if allow v then true
        else (
          Types.set_level v level;
          false
        )
      )
      (Types.free_vars ty)
  in
  if candidates = [] then ([], ty)
  else
    let candidates =
      List.sort (fun (a : Types.tvar) b -> compare a.Types.id b.Types.id) candidates
    in
    let binders =
      List.map
        (fun (v : Types.tvar) -> Types.fresh_binder ~name:"a" v.Types.kind)
        candidates
    in
    let mapping =
      List.map2
        (fun (v : Types.tvar) binder -> (v.Types.id, Types.TBound binder))
        candidates binders
    in
    (binders, subst_vars mapping ty)

let close_scheme ?(protected = fun _ -> false) ~level ~expansive ty =
  let allow body (v : Types.tvar) = (not expansive) || not (tvar_occurs_bad v body) in
  match Types.repr ty with
  | Types.TForall (binders, body) ->
      let extra, body' = abstract_metas ~level ~allow:(allow body) ~protected body in
      Types.TForall (binders @ extra, body')
  | body ->
      let binders, body' = abstract_metas ~level ~allow:(allow body) ~protected body in
      if binders = [] then body' else Types.TForall (binders, body')

let mono_type ~level ~protected ty =
  List.iter
    (fun (v : Types.tvar) ->
      if v.level > level && not (protected v.id) then Types.set_level v level
    )
    (Types.free_vars ty);
  ty

(* Deferred implications and pending proof obligations may still constrain these cells.
   Do not close them over a local scheme or lower them below the lock that will retry
   them. *)
let protected_metas (st : state) =
  let ids = Hashtbl.create 16 in
  let protect typ =
    List.iter (fun (v : Types.tvar) -> Hashtbl.replace ids v.id ()) (Types.free_vars typ)
  in
  List.iter
    (fun (item : deferred_item) ->
      protect item.left;
      protect item.right;
      List.iter (fun (_, typ) -> protect typ) !(item.equations)
    )
    st.deferred;
  List.iter
    (fun wanted -> Types.iter_constraint_types protect (Solver.wanted_constraint wanted))
    st.wanted;
  Hashtbl.mem ids

(* ------------------------------------------------------------------ *)
(* Pure syntactic value restriction                                    *)
(* ------------------------------------------------------------------ *)

let rec strip_annotations (expr : Core_ast.expr) =
  match expr.node with
  | Core_ast.E_annot (inner, _) -> strip_annotations inner
  | _ -> expr

let application_spine expr =
  let rec peel arguments expr =
    let expr = strip_annotations expr in
    match expr.Core_ast.node with
    | Core_ast.E_apply (function_, argument) -> peel (argument :: arguments) function_
    | _ -> (expr, arguments)
  in
  peel [] expr

let rec nonexpansive (expr : Core_ast.expr) =
  match (strip_annotations expr).node with
  | Core_ast.E_var _ | Core_ast.E_con _ | Core_ast.E_literal _ | Core_ast.E_variant _
  | Core_ast.E_type _ | Core_ast.E_fun _ | Core_ast.E_row_empty ->
      true
  | Core_ast.E_tuple elements -> List.for_all nonexpansive elements
  | Core_ast.E_record fields -> List.for_all (fun (_, value) -> nonexpansive value) fields
  | Core_ast.E_row_extend (base, fields) ->
      nonexpansive base && List.for_all (fun (_, value) -> nonexpansive value) fields
  | Core_ast.E_row_update (base, fields) ->
      nonexpansive base && List.for_all (fun (_, value) -> nonexpansive value) fields
  | Core_ast.E_row_remove (base, _) -> nonexpansive base
  | Core_ast.E_variant_inject (_, payload) -> nonexpansive payload
  | Core_ast.E_apply _ -> (
      let head, arguments = application_spine (strip_annotations expr) in
      match (strip_annotations head).node with
      | Core_ast.E_con _ | Core_ast.E_variant _ -> List.for_all nonexpansive arguments
      | _ -> false
    )
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Unification with deferral                                          *)
(* ------------------------------------------------------------------ *)

let raw_unify ~lock ~equations left right =
  Unify.unify ~gadt_level:lock ~equations left right

let defer ctx ~lock ~span left right =
  ctx.st.deferred <-
    { left; right; lock; equations = ctx.equations; span } :: ctx.st.deferred

let unify_at ctx ?lock ~span left right =
  let lock = match lock with Some level -> level | None -> ctx.st.lock in
  match raw_unify ~lock ~equations:!(ctx.equations) left right with
  | Ok () -> ()
  | Error Unify.Blocked -> defer ctx ~lock ~span left right
  | Error (Unify.Clash message) -> error span "%s" message

(** Collect branch equations, pairing repeated skolem occurrences as extra equalities
    instead of silently overwriting the first refinement. *)
let rec collect_refinements left right ((equations, obligations) as accumulator) =
  let left = Types.repr left and right = Types.repr right in
  match (left, right) with
  | Types.TCon a, Types.TCon b when a.Types.stamp = b.Types.stamp -> Some accumulator
  | Types.TApp (f1, x1), Types.TApp (f2, x2) -> (
      match collect_refinements f1 f2 accumulator with
      | None -> None
      | Some accumulator -> collect_refinements x1 x2 accumulator
    )
  | Types.TArrow (a1, b1), Types.TArrow (a2, b2) -> (
      match collect_refinements a1 a2 accumulator with
      | None -> None
      | Some accumulator -> collect_refinements b1 b2 accumulator
    )
  | Types.TTuple lefts, Types.TTuple rights when List.length lefts = List.length rights ->
      let rec pairs lefts rights accumulator =
        match (lefts, rights) with
        | [], [] -> Some accumulator
        | left :: lefts, right :: rights -> (
            match collect_refinements left right accumulator with
            | None -> None
            | Some accumulator -> pairs lefts rights accumulator
          )
        | _ -> None
      in
      pairs lefts rights accumulator
  | Types.TSkolem (a, _), Types.TSkolem (b, _) when a.Types.binder_id = b.Types.binder_id
    ->
      Some accumulator
  | Types.TSkolem (binder, _), refined | refined, Types.TSkolem (binder, _) -> (
      if occurs_skolem binder.Types.binder_id refined then None
      else
        match List.assoc_opt binder.Types.binder_id equations with
        | Some existing -> Some (equations, (existing, refined) :: obligations)
        | None -> Some ((binder.Types.binder_id, refined) :: equations, obligations)
    )
  | Types.TVar _, _ | _, Types.TVar _ -> Some accumulator
  | Types.TRow_empty, Types.TRow_empty -> Some accumulator
  | Types.TRow_extend (l1, f1, r1), Types.TRow_extend (l2, f2, r2) when Symbol.equal l1 l2
    -> (
      match collect_refinements f1 f2 accumulator with
      | None -> None
      | Some accumulator -> collect_refinements r1 r2 accumulator
    )
  | _ -> None

let rec unify_refining ctx ~span left right =
  match raw_unify ~lock:ctx.st.lock ~equations:!(ctx.equations) left right with
  | Ok () -> ()
  | Error Unify.Blocked -> defer ctx ~lock:ctx.st.lock ~span left right
  | Error (Unify.Clash message) -> (
      match collect_refinements left right (!(ctx.equations), []) with
      | None -> error span "%s" message
      | Some (equations, obligations) ->
          let fresh =
            List.filter
              (fun (id, refined) ->
                (not (List.mem_assoc id !(ctx.equations)))
                && not (occurs_skolem id refined)
              )
              equations
          in
          if fresh = [] && obligations = [] then error span "%s" message
          else begin
            ctx.equations := fresh @ !(ctx.equations);
            List.iter
              (fun (left, right) -> unify_refining ctx ~span left right)
              obligations;
            match raw_unify ~lock:ctx.st.lock ~equations:!(ctx.equations) left right with
            | Ok () -> ()
            | Error Unify.Blocked -> defer ctx ~lock:ctx.st.lock ~span left right
            | Error (Unify.Clash refined_message) -> error span "%s" refined_message
          end
    )

(** Retry W_branch constraints after the enclosing group reaches its fixed point. Oldest
    first, so diagnostics are deterministic. *)
let resolve_deferred ctx =
  let rec loop () =
    let items = List.rev ctx.st.deferred in
    ctx.st.deferred <- [];
    let progress = ref false in
    let remaining =
      List.filter
        (fun (item : deferred_item) ->
          match
            raw_unify ~lock:item.lock ~equations:!(item.equations) item.left item.right
          with
          | Ok () ->
              progress := true;
              false
          | Error Unify.Blocked -> true
          | Error (Unify.Clash message) -> error item.span "%s" message
        )
        items
    in
    ctx.st.deferred <- List.rev remaining;
    if !progress then loop ()
    else
      match remaining with
      | [] -> ()
      | item :: _ ->
          error item.span
            "cannot resolve branch-local type equality: an outer untouchable \
             metavariable is still undetermined"
  in
  loop ()

(** Close an isolated [Core.pack] row tail to [{}] at the declaration's final boundary.
    Ambient rows and rows shared with other constraints are never defaulted. A ground
    payload can default its fresh result row when that row is absent from the function's
    input types, as in [let main () = pack 42]. *)
let close_orphan_impls ctx ~observable =
  let visible = Hashtbl.create 16 in
  let add typ =
    List.iter
      (fun (tvar : Types.tvar) -> Hashtbl.replace visible tvar.Types.id ())
      (Types.free_vars typ)
  in
  List.iter (fun (_, typ) -> add typ) ctx.locals;
  List.iter (fun (_, typ) -> add typ) ctx.module_bindings;
  List.iter (fun (_, typ) -> add typ) ctx.type_scope;
  let wanted_count = Hashtbl.create 16 in
  List.iter
    (fun (wanted : Solver.wanted) ->
      Types.iter_constraint_types
        (fun typ ->
          List.iter
            (fun (tvar : Types.tvar) ->
              let count =
                Option.value (Hashtbl.find_opt wanted_count tvar.Types.id) ~default:0
              in
              Hashtbl.replace wanted_count tvar.Types.id (count + 1)
            )
            (Types.free_vars typ)
        )
        (Solver.wanted_constraint wanted)
    )
    ctx.st.wanted;
  List.iter
    (fun (constraint_, _) -> Types.iter_constraint_types add constraint_)
    ctx.st.givens;
  List.iter
    (fun (item : deferred_item) ->
      add item.left;
      add item.right;
      List.iter (fun (_, typ) -> add typ) !(item.equations)
    )
    ctx.st.deferred;
  let contains row_id typ =
    List.exists (fun (cell : Types.tvar) -> cell.id = row_id) (Types.free_vars typ)
  in
  let rec direct_any row_id typ =
    match Types.repr typ with
    | Types.TArrow (input, result) when not (contains row_id input) ->
        direct_any row_id result
    | Types.TApp (head, row) -> (
        match (Types.repr head, Types.repr row) with
        | Types.TCon info, Types.TVar cell -> Types.is_core "Any" info && cell.id = row_id
        | _ -> false
      )
    | _ -> false
  in
  List.iter
    (fun (tvar, subject) ->
      match Types.repr (Types.TVar tvar) with
      | Types.TVar row ->
          let count = Option.value (Hashtbl.find_opt wanted_count row.id) ~default:0 in
          if
            count = 1
            && (not (Hashtbl.mem visible row.id))
            && List.for_all
                 (fun typ ->
                   (not (contains row.id typ))
                   || (Reflection.is_ground subject && direct_any row.id typ)
                 )
                 observable
          then Types.set_link row Types.TTraits_empty
      | _ -> ()
    )
    ctx.st.pack_rows

(** Discharge the pending proof obligations after the enclosing unification has settled. A
    non-final boundary keeps blocked goals for an outer expected type to determine; the
    final boundary reports the solver's deterministic diagnostic. *)
let solve_wanted ?(observable = []) ctx ~final =
  if final then close_orphan_impls ctx ~observable;
  let pending = Solver.solve ctx.st.solver ~final (List.rev ctx.st.wanted) in
  ctx.st.wanted <- List.rev pending

(** Fixed-point settling: branch equalities may bind the metavariables that had blocked a
    goal, so the equalities must be retried before the proofs are inspected. *)
let settle ?(observable = []) ctx ~final =
  resolve_deferred ctx;
  solve_wanted ~observable ctx ~final

(* ------------------------------------------------------------------ *)
(* Kind / signature resolution                                         *)
(* ------------------------------------------------------------------ *)

let resolve_type_unchecked ctx typ =
  kind_guard (fun () ->
      Kind.resolve ~scope:ctx.type_scope ~expected:Types.KType ctx.env.kinds typ
  )

let resolve_type ctx typ =
  let resolved = resolve_type_unchecked ctx typ in
  ctx.env.validate_signature typ.Core_ast.span resolved;
  resolved

(** Resolve the argument of [type tau]: unique synthesizable kind and no ambiguous empty
    row. The [TypeRep] domain is validated by the caller after resolution. *)
let resolve_type_id ctx typ =
  kind_guard (fun () -> Kind.resolve_type_id ~scope:ctx.type_scope ctx.env.kinds typ)

let require_type_id_domain span resolved =
  if not (Reflection.in_domain resolved) then
    error span
      "type %s is outside the TypeRep domain: quantified types, builtin constraint \
       predicates and higher-kinded forms cannot be reflected"
      (Types.show resolved)

let resolve_signature ctx typ =
  let resolved =
    kind_guard (fun () -> Kind.signature ~scope:ctx.type_scope ctx.env.kinds typ)
  in
  ctx.env.validate_signature typ.Core_ast.span resolved;
  resolved

let quantifiers ctx qvars = kind_guard (fun () -> Kind.quantifiers ctx.env.kinds qvars)

let kind_arrow parameters result =
  List.fold_right
    (fun parameter result -> Types.TArrow (parameter, result))
    parameters result

(* ------------------------------------------------------------------ *)
(* Annotation scanning (ScopedTypeVariables / implicit foralls)        *)
(* ------------------------------------------------------------------ *)

let rec pattern_has_annotation (pattern : Core_ast.pattern) =
  match pattern.node with
  | Core_ast.P_annot _ -> true
  | Core_ast.P_con (_, patterns) | Core_ast.P_tuple patterns ->
      List.exists pattern_has_annotation patterns
  | Core_ast.P_variant (_, payload) -> (
      match payload with None -> false | Some pattern -> pattern_has_annotation pattern
    )
  | Core_ast.P_variant_peel (_, inner) -> pattern_has_annotation inner
  | Core_ast.P_row_record (fields, tail) -> (
      List.exists (fun (_, pattern) -> pattern_has_annotation pattern) fields
      || match tail with None -> false | Some pattern -> pattern_has_annotation pattern
    )
  | Core_ast.P_record fields ->
      List.exists (fun (_, pattern) -> pattern_has_annotation pattern) fields
  | Core_ast.P_wild | Core_ast.P_var _ | Core_ast.P_literal _ | Core_ast.P_type _ -> false

let rec value_has_annotations (expr : Core_ast.expr) =
  match expr.node with
  | Core_ast.E_fun (pattern, body) ->
      pattern_has_annotation pattern || value_has_annotations body
  | Core_ast.E_annot _ -> true
  | _ -> false

let has_annotations = value_has_annotations

(** Annotation types on the outer function/result chain, in source order. *)
let annotation_types (expr : Core_ast.expr) =
  let rec go (expr : Core_ast.expr) acc =
    match expr.node with
    | Core_ast.E_fun (pattern, body) ->
        let acc =
          match pattern.node with Core_ast.P_annot (_, typ) -> typ :: acc | _ -> acc
        in
        go body acc
    | Core_ast.E_annot (_, typ) -> typ :: acc
    | _ -> acc
  in
  List.rev (go expr [])

(** Implicitly quantify the free annotation variables. [Kind.signature] on a synthetic
    tuple infers their kinds, which is what makes
    [let convert (v : [ `B Bool | r ]) : [ `A Int | r ]] give [r : Row] rather than
    defaulting it to [Type]. *)
let implicit_binders ctx expr =
  match annotation_types expr with
  | [] -> ([], ctx)
  | types ->
      let synthetic =
        { Core_ast.node = Core_ast.T_tuple types; span = expr.Core_ast.span }
      in
      let scheme =
        kind_guard (fun () -> Kind.signature ~scope:ctx.type_scope ctx.env.kinds synthetic)
      in
      let binders =
        match Types.repr scheme with
        | Types.TForall (binders, _) ->
            List.filter
              (fun binder -> not (List.mem_assoc binder.Types.binder_name ctx.type_scope))
              binders
        | _ -> []
      in
      let scope =
        List.map (fun binder -> (binder.Types.binder_name, Types.TBound binder)) binders
      in
      (binders, { ctx with type_scope = scope @ ctx.type_scope })

(* ------------------------------------------------------------------ *)
(* Binding plans                                                       *)
(* ------------------------------------------------------------------ *)

type partial_plan = {
  plan_binders : Types.binder list;
  plan_skolems : (int * Types.t) list;
  plan_scope : (string * Types.t) list;
  plan_type : Types.t;
  plan_span : Span.t;
}

type mode =
  | Signature of Types.t
  | Partial of partial_plan
  | Recursive of Types.t
  | Synth

let mode_entry_type = function
  | Signature scheme -> scheme
  | Partial plan -> plan.plan_type
  | Recursive placeholder -> placeholder
  | Synth -> invalid_arg "non-recursive binding in a recursive group"

(* A qualifier in a binding's return annotation is required before calling
   the function, not after evaluating its result. Rank-N result quantifiers
   retain their own position and scope. *)
let rec binding_arrow parameters result =
  match Types.repr result with
  | Types.TQual (constraints, body) -> qualify constraints (binding_arrow parameters body)
  | _ -> kind_arrow parameters result

let derive_signature ctx (expr : Core_ast.expr) =
  let binders, ctx = implicit_binders ctx expr in
  let rec build (expr : Core_ast.expr) parameters =
    match expr.node with
    | Core_ast.E_fun (pattern, body) -> (
        match pattern.node with
        | Core_ast.P_annot (_, annotation) ->
            build body (resolve_type ctx annotation :: parameters)
        | Core_ast.P_literal Core_ast.L_unit ->
            build body (unit_ty ctx pattern.span :: parameters)
        | _ -> None
      )
    | Core_ast.E_annot (_, result) ->
        let result = resolve_type ctx result in
        let body = binding_arrow (List.rev parameters) result in
        Some (if binders = [] then body else Types.TForall (binders, body))
    | _ -> None
  in
  build expr []

let plan_partial ctx (expr : Core_ast.expr) =
  let binders, ctx = implicit_binders ctx expr in
  let skolems =
    List.map
      (fun binder ->
        let fresh =
          Types.fresh_binder ~name:binder.Types.binder_name binder.Types.binder_kind
        in
        (binder, Types.TSkolem (fresh, ctx.st.level), fresh)
      )
      binders
  in
  let scope =
    List.map (fun (_, skolem, fresh) -> (fresh.Types.binder_name, skolem)) skolems
  in
  let ctx = { ctx with type_scope = scope @ ctx.type_scope } in
  let rec build (expr : Core_ast.expr) parameters =
    match expr.node with
    | Core_ast.E_fun (pattern, body) ->
        let parameter =
          match pattern.node with
          | Core_ast.P_annot (_, annotation) -> resolve_type ctx annotation
          | Core_ast.P_literal Core_ast.L_unit -> unit_ty ctx pattern.span
          | _ -> fresh_ty ctx
        in
        build body (parameter :: parameters)
    | Core_ast.E_annot (_, result) -> (List.rev parameters, resolve_type ctx result)
    | _ -> (List.rev parameters, fresh_ty ctx)
  in
  let parameters, result = build expr [] in
  let skolem_map =
    List.map
      (fun (original, skolem, _) ->
        let key =
          match skolem with
          | Types.TSkolem (binder, _) -> binder.Types.binder_id
          | _ -> assert false
        in
        (key, Types.TBound original)
      )
      skolems
  in
  {
    plan_binders = binders;
    plan_skolems = skolem_map;
    plan_scope = scope;
    plan_type = binding_arrow parameters result;
    plan_span = expr.Core_ast.span;
  }

let prepare_mode ctx ~recursive ~signature ~binding =
  let infer () = if recursive then Recursive (fresh_ty ctx) else Synth in
  match signature with
  | Some scheme -> Signature scheme
  | None ->
      if binding.Core_ast.bind_fully_annotated then
        match derive_signature ctx binding.Core_ast.bind_value with
        | Some scheme -> Signature scheme
        | None -> infer ()
      else if has_annotations binding.Core_ast.bind_value then
        Partial (plan_partial ctx binding.Core_ast.bind_value)
      else infer ()

let mode_scheme ctx ~level ~expansive ~mono (value : Typed_ast.expr) mode =
  let protected = protected_metas ctx.st in
  let close = close_scheme ~level ~expansive ~protected in
  let finish = if mono then mono_type ~level ~protected else close in
  let check_constraints span typ =
    if expansive then
      List.iter
        (fun (tvar : Types.tvar) ->
          if tvar.Types.level > level && not (protected tvar.Types.id) then
            error span
              "value restriction: a type variable occurs in a constraint of an expansive \
               expression"
        )
        (constraint_metas typ)
  in
  match mode with
  | Signature scheme -> close scheme
  | Partial plan ->
      let own = rename_skolems plan.plan_skolems plan.plan_type in
      check_constraints plan.plan_span own;
      if expansive then
        List.iter
          (fun binder ->
            if bound_occurs_bad binder own then
              error plan.plan_span
                "value restriction: type variable '%s' of an expansive expression occurs \
                 in a non-covariant position"
                binder.Types.binder_name
          )
          plan.plan_binders;
      let scheme =
        if plan.plan_binders = [] then own else Types.TForall (plan.plan_binders, own)
      in
      finish scheme
  | Recursive typ ->
      check_constraints value.Typed_ast.span typ;
      finish typ
  | Synth ->
      check_constraints value.Typed_ast.span value.Typed_ast.typ;
      finish value.Typed_ast.typ

let enforce_recursive_binding (binding : Core_ast.binding) =
  match (strip_annotations binding.bind_value).node with
  | Core_ast.E_fun _ -> ()
  | _ ->
      error binding.bind_value.span
        "recursive binding '%s' must have an explicit function right-hand side"
        (text binding.bind_name)

(* ------------------------------------------------------------------ *)
(* Pattern typing                                                      *)
(* ------------------------------------------------------------------ *)

let lookup_constructor_opt ctx qname = ctx.env.lookup_constructor (qname_path qname)
let lookup_pattern_opt ctx qname = ctx.env.lookup_pattern (qname_path qname)

let lookup_value ctx span qname =
  let path = qname_path qname in
  let module_value name =
    match List.assoc_opt name ctx.module_bindings with
    | Some _ as found -> found
    | None -> ctx.env.lookup_value path
  in
  let scheme =
    match path with
    | [ name ] -> (
        match List.assoc_opt name ctx.locals with
        | Some _ as local -> local
        | None -> module_value name
      )
    | [ modul; name ] when String.equal modul ctx.env.current_module -> module_value name
    | _ -> ctx.env.lookup_value path
  in
  match scheme with
  | Some scheme -> scheme
  | None -> error span "unbound value '%s'" (qname_string path)

(* Free indices are distinct bare bound variables in the constructor result.
   Any remaining binders in such a signature are existential in patterns. *)
let uniform_result_binders body =
  let rec result ty =
    match Types.repr ty with Types.TArrow (_, codomain) -> result codomain | ty -> ty
  in
  let _, arguments = Types.spine (result body) in
  let rec collect seen = function
    | [] -> Some seen
    | Types.TBound binder :: rest when not (List.mem binder.Types.binder_id seen) ->
        collect (binder.Types.binder_id :: seen) rest
    | _ -> None
  in
  collect [] arguments

let constructor_refines (constructor : Kind.constructor) =
  constructor.Kind.gadt
  &&
  let binders, constraints, body = peel_leading constructor.Kind.scheme in
  constraints <> []
  ||
  match uniform_result_binders body with
  | None -> true
  | Some indices -> List.length indices <> List.length binders

(** Instantiate a constructor for a pattern. Result indices become ordinary metavariables,
    while existential binders become rigid branch-local skolems; constructor constraints
    are returned (already instantiated) so the arm can assume them locally. *)
let constructor_pattern_parts ctx (constructor : Kind.constructor) =
  let binders, constraints, body = peel_leading constructor.Kind.scheme in
  let indices = if constructor.Kind.gadt then uniform_result_binders body else None in
  let mapping =
    List.map
      (fun binder ->
        let id = binder.Types.binder_id and kind = binder.Types.binder_kind in
        let ty =
          match indices with
          | Some indices when List.mem id indices ->
              Types.fresh_from_binder ~level:ctx.st.level binder
          | _ when constructor.Kind.gadt ->
              Types.skolem_from_binder ~level:ctx.st.level
                (Types.fresh_binder ~name:binder.Types.binder_name kind)
          | _ -> Types.fresh_from_binder ~level:ctx.st.level binder
        in
        (id, ty)
      )
      binders
  in
  let constraints = List.map (Types.subst_constraint mapping) constraints in
  let body = if mapping = [] then body else Types.subst mapping body in
  (constraints, body, constructor.Kind.gadt && Option.is_none indices)

let rec pattern_refines ctx (pattern : Core_ast.pattern) =
  match pattern.node with
  | Core_ast.P_con (qname, patterns) -> (
      match lookup_constructor_opt ctx qname with
      | Some constructor ->
          constructor_refines constructor || List.exists (pattern_refines ctx) patterns
      | None -> List.exists (pattern_refines ctx) patterns
    )
  | Core_ast.P_variant (_, payload) -> (
      match payload with None -> false | Some pattern -> pattern_refines ctx pattern
    )
  | Core_ast.P_variant_peel (_, inner) -> pattern_refines ctx inner
  | Core_ast.P_annot (inner, _) -> pattern_refines ctx inner
  | Core_ast.P_tuple patterns -> List.exists (pattern_refines ctx) patterns
  | Core_ast.P_record fields ->
      List.exists (fun (_, pattern) -> pattern_refines ctx pattern) fields
  | Core_ast.P_row_record (fields, tail) -> (
      List.exists (fun (_, pattern) -> pattern_refines ctx pattern) fields
      || match tail with None -> false | Some pattern -> pattern_refines ctx pattern
    )
  | Core_ast.P_wild | Core_ast.P_var _ | Core_ast.P_literal _ | Core_ast.P_type _ -> false

let rec constructor_arguments span ty patterns =
  match patterns with
  | [] -> (
      match Types.repr ty with
      | Types.TArrow _ -> error span "constructor pattern is applied to too few arguments"
      | _ -> (ty, [])
    )
  | pattern :: rest -> (
      match Types.repr ty with
      | Types.TArrow (domain, codomain) ->
          let result, pairs = constructor_arguments span codomain rest in
          (result, (pattern, domain) :: pairs)
      | _ ->
          error span
            "constructor pattern has more arguments than the constructor type %s accepts"
            (Types.show ty)
    )

(* ------------------------------------------------------------------ *)
(* Reflected type patterns and Any unpacking                           *)
(* ------------------------------------------------------------------ *)

let qname_last path = match List.rev path with last :: _ -> Some last | [] -> None

let is_any_qname qname =
  match qname_last (qname_path qname) with Some "Any" -> true | _ -> false

(** Recognise the unique [Any (type t, payload)] unpacking pattern. *)
let rec any_unpack_pattern (pattern : Core_ast.pattern) =
  match pattern.Core_ast.node with
  | Core_ast.P_annot (inner, _) -> any_unpack_pattern inner
  | Core_ast.P_con
      ( qname,
        [
          {
            Core_ast.node =
              Core_ast.P_tuple
                [ { Core_ast.node = Core_ast.P_type variable; _ }; payload ];
            _;
          };
        ]
      )
    when is_any_qname qname ->
      Some (qname, variable, payload)
  | _ -> None

(** Convert an internal kind back to raw syntax for seeding branch quantifiers. *)
let rec core_kind_of_types = function
  | Types.KType -> Core_ast.K_type
  | Types.KConstraint -> Core_ast.K_constraint
  | Types.KRow -> Core_ast.K_row
  | Types.KTraits -> Core_ast.K_traits
  | Types.KUser (_, name) -> Core_ast.K_user [ Symbol.of_string name ]
  | Types.KArrow (left, right) ->
      Core_ast.K_arrow (core_kind_of_types left, core_kind_of_types right)

(** A bare [type t] pattern adopts the static subject's kind. *)
let rec bare_type_variable (t : Core_ast.typ) =
  match t.Core_ast.node with
  | Core_ast.T_var name -> Some (text name)
  | Core_ast.T_kinded (inner, _) -> bare_type_variable inner
  | _ -> None

let rec strip_pattern_annotation (pattern : Core_ast.pattern) =
  match pattern.Core_ast.node with
  | Core_ast.P_annot (inner, _) -> strip_pattern_annotation inner
  | _ -> pattern

(** Free type variables mentioned by a raw pattern type. The reflected branch must bind
    every one of them with its own [forall] list; outer captures are rejected. *)
let rec raw_type_vars acc (t : Core_ast.typ) =
  match t.Core_ast.node with
  | Core_ast.T_var name -> if List.mem (text name) acc then acc else text name :: acc
  | Core_ast.T_con _ -> acc
  | Core_ast.T_tuple members -> List.fold_left raw_type_vars acc members
  | Core_ast.T_app (head, argument) -> raw_type_vars (raw_type_vars acc head) argument
  | Core_ast.T_forall (qvars, body) ->
      let bound = List.map (fun (name, _) -> text name) qvars in
      List.filter (fun name -> not (List.mem name bound)) (raw_type_vars acc body)
  | Core_ast.T_qualified (constraints, body) ->
      List.fold_left
        (fun acc constraint_ -> raw_constraint_vars acc constraint_)
        (raw_type_vars acc body) constraints
  | Core_ast.T_kinded (inner, _) -> raw_type_vars acc inner
  | Core_ast.T_row (items, tail) -> (
      let acc =
        match items with
        | Core_ast.Row_fields fields ->
            List.fold_left (fun acc (_, ty) -> raw_type_vars acc ty) acc fields
        | Core_ast.Row_traits elements -> List.fold_left raw_type_vars acc elements
      in
      match tail with None -> acc | Some tail -> raw_type_vars acc tail
    )

and raw_constraint_vars acc (constraint_ : Core_ast.constraint_) =
  match constraint_.Core_ast.node with
  | Core_ast.C_pred typ -> raw_type_vars acc typ
  | Core_ast.C_lacks (_, members) -> List.fold_left raw_type_vars acc members
  | Core_ast.C_forall (qvars, premises, body) ->
      let bound = List.map (fun (name, _) -> text name) qvars in
      let acc =
        List.fold_left
          (fun acc premise -> raw_constraint_vars acc premise)
          (raw_type_vars acc body) premises
      in
      List.filter (fun name -> not (List.mem name bound)) acc
  | Core_ast.C_row_fields (predicate, row) ->
      raw_type_vars (raw_type_vars acc predicate) row

(** Reject higher-order and open shapes. A reflected branch is a first-order constructor
    tree, a closed row, or a bare branch binder. *)
let validate_reflect_shape span (matched : Types.t) =
  let error_open () =
    error span "an open row tail is not allowed in a reflected type pattern: %s"
      (Types.show matched)
  in
  let rec go t =
    match Types.repr t with
    | Types.TCon _ | Types.TSkolem _ | Types.TBound _ -> ()
    | Types.TVar _ ->
        error span
          "a reflected type pattern may only use type variables bound by its own \
           [forall]: %s"
          (Types.show t)
    | Types.TApp (head, argument) -> (
        match Types.repr head with
        | Types.TCon _ | Types.TApp _ ->
            go head;
            go argument
        | Types.TVar _ | Types.TSkolem _ | Types.TBound _ ->
            error span
              "higher-order type patterns are not supported; pattern %s applies a type \
               variable"
              (Types.show matched)
        | Types.TArrow _ | Types.TTuple _ | Types.TForall _ | Types.TQual _
        | Types.TRow_empty | Types.TRow_extend _ | Types.TTraits_empty
        | Types.TTraits_extend _ ->
            error span "invalid reflected type pattern: %s" (Types.show matched)
      )
    | Types.TArrow (left, right) ->
        go left;
        go right
    | Types.TTuple members -> List.iter go members
    | Types.TRow_empty -> ()
    | Types.TRow_extend (_, field, rest) -> (
        go field;
        match Types.repr rest with Types.TRow_empty -> () | _ -> error_open ()
      )
    | Types.TTraits_empty -> ()
    | Types.TTraits_extend (member, rest) -> (
        if not (Reflection.is_ground member) then
          error span "a reflected protocol row element must be closed and ground: %s"
            (Types.show member);
        match Types.repr rest with Types.TTraits_empty -> () | _ -> error_open ()
      )
    | Types.TForall _ | Types.TQual _ ->
        error span "a reflected type pattern may not contain a quantified type"
  in
  go matched

(** Add a local [TypeRep] atom for every branch binder occurring in the reflected shape,
    in deterministic pre-order. Returns [(evidence id, binder type)]. *)
let collect_reflect_evidence ctx span ~allowed (matched : Types.t) =
  let rec go acc t =
    match Types.repr t with
    | Types.TSkolem (binder, _) ->
        if not (List.mem binder.Types.binder_id allowed) then
          error span
            "type variable '%s' escapes into a reflected pattern without being bound by \
             this branch"
            binder.Types.binder_name
        else if List.mem_assoc binder.Types.binder_id acc then acc
        else begin
          let id = Evidence.fresh_var () in
          add_given ctx (Types.CPred (type_rep_predicate ctx span t)) (Evidence.Ev_var id);
          (binder.Types.binder_id, (id, t)) :: acc
        end
    | Types.TApp (head, argument) -> go (go acc head) argument
    | Types.TArrow (left, right) -> go (go acc left) right
    | Types.TTuple members -> List.fold_left go acc members
    | Types.TRow_extend (_, field, rest) -> go (go acc field) rest
    | Types.TTraits_extend (member, rest) -> go (go acc member) rest
    | Types.TVar _ ->
        error span "a reflected pattern contains an unresolved type variable"
    | Types.TCon _ | Types.TBound _ | Types.TRow_empty | Types.TTraits_empty -> acc
    | Types.TForall _ | Types.TQual _ -> acc
  in
  List.map snd (List.rev (go [] matched))

(** The static subject of a TypeId match, when the scrutinee is syntactically [type tau]
    (possibly annotated). *)
let rec static_type_subject (expression : Typed_ast.expr) =
  match expression.Typed_ast.node with
  | Typed_ast.E_type (_, resolved, _) -> Some resolved
  | Typed_ast.E_annot (inner, _) -> static_type_subject inner
  | _ -> None

let rec check_pattern_node ctx (pattern : Core_ast.pattern) expected =
  let at typ node = Typed_ast.at pattern.span typ node in
  match pattern.node with
  | Core_ast.P_wild -> (at expected Typed_ast.P_wild, [])
  | Core_ast.P_var name -> (at expected (Typed_ast.P_var name), [ (text name, expected) ])
  | Core_ast.P_literal literal ->
      let ty = literal_ty ctx pattern.span literal in
      unify_at ctx ~span:pattern.span expected ty;
      (at ty (Typed_ast.P_literal literal), [])
  | Core_ast.P_annot (inner, annotation) ->
      let ty = resolve_type ctx annotation in
      unify_at ctx ~span:pattern.span expected ty;
      let inner', bindings = check_pattern_node ctx inner ty in
      (at ty (Typed_ast.P_annot (inner', annotation)), bindings)
  | Core_ast.P_type _ ->
      error pattern.span
        "a type pattern is only valid in a match whose scrutinee is a TypeId"
  | Core_ast.P_tuple patterns ->
      let element_types =
        match Types.repr expected with
        | Types.TTuple elements when List.length elements = List.length patterns ->
            elements
        | _ ->
            let elements = List.map (fun _ -> fresh_ty ctx) patterns in
            unify_at ctx ~span:pattern.span expected (Types.TTuple elements);
            elements
      in
      let typed, bindings =
        check_pattern_pairs ctx (List.combine patterns element_types)
      in
      (at expected (Typed_ast.P_tuple typed), bindings)
  | Core_ast.P_con (qname, patterns) -> (
      match lookup_constructor_opt ctx qname with
      | Some constructor ->
          let constraints, scheme, refining = constructor_pattern_parts ctx constructor in
          let sealed =
            if ctx.checking_synonym then begin
              ( match constraints with
              | [] -> ()
              | constraint_ :: _ ->
                  error pattern.span
                    "a constrained constructor cannot appear in a pattern synonym: %s"
                    (show_constraint constraint_)
              );
              []
            end
            else
              List.filter_map
                (fun constraint_ ->
                  if Evidence.is_zero_slot_constraint constraint_ then begin
                    add_given ctx constraint_ Evidence.Ev_zero;
                    None
                  end
                  else begin
                    let id = Evidence.fresh_var () in
                    add_given ctx constraint_ (Evidence.Ev_var id);
                    Some id
                  end
                )
                constraints
          in
          let result, pairs = constructor_arguments pattern.span scheme patterns in
          if refining then unify_refining ctx ~span:pattern.span result expected
          else unify_at ctx ~span:pattern.span result expected;
          let typed, bindings = check_pattern_pairs ctx pairs in
          let typed = at expected (Typed_ast.P_con (qname, typed)) in
          let typed =
            match sealed with
            | [] -> typed
            | ids -> at expected (Typed_ast.P_evidence (ids, typed))
          in
          (typed, bindings)
      | None -> (
          match lookup_pattern_opt ctx qname with
          | Some entry ->
              let scheme = instantiate ctx entry.pattern_scheme in
              let result, pairs = constructor_arguments pattern.span scheme patterns in
              unify_at ctx ~span:pattern.span result expected;
              let typed, bindings = check_pattern_pairs ctx pairs in
              (at expected (Typed_ast.P_con (qname, typed)), bindings)
          | None ->
              error pattern.span "unbound constructor or pattern '%s'"
                (qname_string (qname_path qname))
        )
    )
  | Core_ast.P_variant (name, payload) ->
      let payload_ty =
        match payload with None -> unit_ty ctx pattern.span | Some _ -> fresh_ty ctx
      in
      let row = fresh_row ctx in
      let ty = variant_ty ctx pattern.span (Types.TRow_extend (name, payload_ty, row)) in
      unify_at ctx ~span:pattern.span expected ty;
      let payload', bindings =
        match payload with
        | None -> (None, [])
        | Some payload ->
            let payload', bindings = check_pattern_node ctx payload payload_ty in
            (Some payload', bindings)
      in
      (at ty (Typed_ast.P_variant (name, payload')), bindings)
  | Core_ast.P_variant_peel (name, inner) ->
      let field_ty = fresh_ty ctx in
      let rest = fresh_row ctx in
      let ty = variant_ty ctx pattern.span (Types.TRow_extend (name, field_ty, rest)) in
      unify_at ctx ~span:pattern.span expected ty;
      let inner_ty = variant_ty ctx pattern.span rest in
      let inner', bindings = check_pattern_node ctx inner inner_ty in
      (at ty (Typed_ast.P_variant_peel (name, inner')), bindings)
  | Core_ast.P_record fields -> (
      match nominal_head ctx expected with
      | None -> structural_record_pattern ctx pattern expected fields
      | Some constructor -> (
          match record_of_info ctx constructor.Types.stamp with
          | None -> structural_record_pattern ctx pattern expected fields
          | Some nominal ->
              let typed, bindings =
                List.fold_left
                  (fun (typed, bindings) (label, (pattern : Core_ast.pattern)) ->
                    match List.assoc_opt (text label) nominal.Kind.fields with
                    | None ->
                        error pattern.span "record type %s has no field '%s'"
                          constructor.Types.name (text label)
                    | Some scheme ->
                        let inst = instantiate ctx scheme in
                        let field_ty =
                          match Types.repr inst with
                          | Types.TArrow (domain, codomain) ->
                              unify_at ctx ~span:pattern.span domain expected;
                              codomain
                          | _ ->
                              error pattern.span "invalid field scheme for '%s'"
                                (text label)
                        in
                        let pattern', inner_bindings =
                          check_pattern_node ctx pattern field_ty
                        in
                        ( (label, pattern') :: typed,
                          List.rev_append inner_bindings bindings
                        )
                  )
                  ([], []) fields
              in
              (at expected (Typed_ast.P_record (List.rev typed)), List.rev bindings)
        )
    )
  | Core_ast.P_row_record (fields, tail) ->
      let field_types = List.map (fun (label, _) -> (label, fresh_ty ctx)) fields in
      let rest = match tail with None -> Types.TRow_empty | Some _ -> fresh_row ctx in
      let row = row_of_fields field_types rest in
      let ty = rec_ty ctx pattern.span row in
      unify_at ctx ~span:pattern.span expected ty;
      let typed, bindings =
        List.fold_left
          (fun (typed, bindings) ((label, pattern), (_, field_ty)) ->
            let pattern', inner_bindings = check_pattern_node ctx pattern field_ty in
            ((label, pattern') :: typed, List.rev_append inner_bindings bindings)
          )
          ([], [])
          (List.combine fields field_types)
      in
      let tail', tail_bindings =
        match tail with
        | None -> (None, [])
        | Some tail ->
            let tail_ty = rec_ty ctx pattern.span rest in
            let tail', bindings = check_pattern_node ctx tail tail_ty in
            (Some tail', bindings)
      in
      ( at ty (Typed_ast.P_row_record (List.rev typed, tail')),
        List.rev_append bindings tail_bindings
      )

and check_pattern_pairs ctx pairs =
  let rec go typed bindings = function
    | [] -> (List.rev typed, List.rev bindings)
    | (pattern, expected) :: rest ->
        let pattern', inner = check_pattern_node ctx pattern expected in
        go (pattern' :: typed) (List.rev_append inner bindings) rest
  in
  go [] [] pairs

and structural_record_pattern ctx (pattern : Core_ast.pattern) expected fields =
  let field_types = List.map (fun (label, _) -> (label, fresh_ty ctx)) fields in
  let row = row_of_fields field_types Types.TRow_empty in
  let ty = rec_ty ctx pattern.span row in
  unify_at ctx ~span:pattern.span expected ty;
  let typed, bindings =
    List.fold_left
      (fun (typed, bindings) ((label, pattern), (_, field_ty)) ->
        let pattern', inner = check_pattern_node ctx pattern field_ty in
        ((label, pattern') :: typed, List.rev_append inner bindings)
      )
      ([], [])
      (List.combine fields field_types)
  in
  (Typed_ast.at pattern.span ty (Typed_ast.P_record (List.rev typed)), List.rev bindings)

(* ------------------------------------------------------------------ *)
(* Structural record/variant projection helpers                        *)
(* ------------------------------------------------------------------ *)

let as_rec ctx span ty =
  match prim_app_arg ctx "Rec" (top ctx ty) with
  | Some row -> row
  | None ->
      let row = fresh_row ctx in
      unify_at ctx ~span ty (rec_ty ctx span row);
      row

let as_variant ctx span ty =
  match prim_app_arg ctx "Variant" (top ctx ty) with
  | Some row -> row
  | None ->
      let row = fresh_row ctx in
      unify_at ctx ~span ty (variant_ty ctx span row);
      row

let select_structural ctx span row label =
  match find_field label row with
  | Found field_ty -> field_ty
  | Unknown ->
      let field_ty = fresh_ty ctx and rest = fresh_row ctx in
      unify_at ctx ~span row (Types.TRow_extend (label, field_ty, rest));
      field_ty
  | Missing -> error span "record type has no field '%s'" (text label)

let select_type ctx span receiver_ty label =
  let receiver_ty = top ctx receiver_ty in
  match prim_app_arg ctx "Rec" receiver_ty with
  | Some row -> select_structural ctx span row label
  | None -> (
      match nominal_head ctx receiver_ty with
      | Some constructor -> (
          match record_of_info ctx constructor.Types.stamp with
          | Some nominal -> (
              match List.assoc_opt (text label) nominal.Kind.fields with
              | None ->
                  error span "record type %s has no field '%s'" constructor.Types.name
                    (text label)
              | Some scheme -> (
                  let inst = instantiate ctx scheme in
                  match Types.repr inst with
                  | Types.TArrow (domain, codomain) ->
                      unify_at ctx ~span domain receiver_ty;
                      codomain
                  | _ -> error span "invalid field scheme for '%s'" (text label)
                )
            )
          | None -> error span "type %s is not a record" constructor.Types.name
        )
      | None -> (
          match Types.repr receiver_ty with
          | Types.TVar _ ->
              let field_ty = fresh_ty ctx and row = fresh_row ctx in
              unify_at ctx ~span receiver_ty
                (rec_ty ctx span (Types.TRow_extend (label, field_ty, row)));
              field_ty
          | _ ->
              error span "cannot select field '%s' from a value of type %s" (text label)
                (Types.show receiver_ty)
        )
    )

let arrow_of ctx span expected =
  match top ctx expected with
  | Types.TArrow (domain, codomain) -> (domain, codomain)
  | Types.TVar _ ->
      let domain = fresh_ty ctx and codomain = fresh_ty ctx in
      unify_at ctx ~span expected (Types.TArrow (domain, codomain));
      (domain, codomain)
  | other -> error span "expected a function type but found %s" (Types.show other)

(* ------------------------------------------------------------------ *)
(* Expressions                                                         *)
(* ------------------------------------------------------------------ *)

let rec infer_expr ctx (expr : Core_ast.expr) : Typed_ast.expr =
  let at typ node = Typed_ast.at expr.span typ node in
  match expr.node with
  | Core_ast.E_var qname ->
      let scheme = lookup_value ctx expr.span qname in
      let pack =
        match qname with
        | ([ name ] | [ _; name ]) when String.equal (text name) "pack" ->
            Option.exists
              (fun builtin -> scheme == builtin)
              (ctx.env.lookup_value [ "Core"; "pack" ])
        | _ -> false
      in
      let body, slots = instantiate_use ~pack ctx ~span:expr.span scheme in
      evidence_apply expr.span slots (at body (Typed_ast.E_var qname)) body
  | Core_ast.E_con qname ->
      let scheme =
        match lookup_constructor_opt ctx qname with
        | Some constructor -> constructor.Kind.scheme
        | None -> (
            match lookup_pattern_opt ctx qname with
            | Some entry when entry.bidirectional -> entry.pattern_scheme
            | _ ->
                error expr.span "unbound constructor '%s'"
                  (qname_string (qname_path qname))
          )
      in
      let body, slots = instantiate_use ctx ~span:expr.span scheme in
      evidence_apply expr.span slots (at body (Typed_ast.E_con qname)) body
  | Core_ast.E_literal literal ->
      at (literal_ty ctx expr.span literal) (Typed_ast.E_literal literal)
  | Core_ast.E_variant name ->
      let row = fresh_row ctx in
      at
        (variant_ty ctx expr.span (Types.TRow_extend (name, unit_ty ctx expr.span, row)))
        (Typed_ast.E_variant name)
  | Core_ast.E_type typ ->
      let resolved = resolve_type_id ctx typ in
      require_type_id_domain expr.span resolved;
      let _, slot =
        enqueue_constraint ctx ~span:expr.span
          (Types.CPred (type_rep_predicate ctx expr.span resolved))
      in
      at (type_id_ty ctx expr.span) (Typed_ast.E_type (typ, resolved, slot))
  | Core_ast.E_annot (inner, annotation) ->
      let ty = resolve_type ctx annotation in
      let inner' = check_scheme ctx inner ty in
      at ty (Typed_ast.E_annot (inner', annotation))
  | Core_ast.E_tuple elements ->
      let elements' = List.map (infer_expr ctx) elements in
      at
        (Types.TTuple (List.map (fun element -> element.Typed_ast.typ) elements'))
        (Typed_ast.E_tuple elements')
  | Core_ast.E_record fields ->
      let fields' =
        List.map (fun (label, value) -> (label, infer_expr ctx value)) fields
      in
      let row =
        row_of_fields
          (List.map (fun (label, value) -> (label, value.Typed_ast.typ)) fields')
          Types.TRow_empty
      in
      at (rec_ty ctx expr.span row) (Typed_ast.E_record fields')
  | Core_ast.E_row_empty ->
      at (rec_ty ctx expr.span Types.TRow_empty) Typed_ast.E_row_empty
  | Core_ast.E_row_extend (base, fields) ->
      let base' = infer_expr ctx base in
      let base_row = as_rec ctx base.span base'.Typed_ast.typ in
      let fields' =
        List.map (fun (label, value) -> (label, infer_expr ctx value)) fields
      in
      let row =
        row_of_fields
          (List.map (fun (label, value) -> (label, value.Typed_ast.typ)) fields')
          base_row
      in
      at (rec_ty ctx expr.span row) (Typed_ast.E_row_extend (base', fields'))
  | Core_ast.E_row_update (base, fields) ->
      let base' = infer_expr ctx base in
      let row = as_rec ctx base.span base'.Typed_ast.typ in
      let fields' =
        List.map
          (fun (label, value) ->
            match find_field label row with
            | Found field_ty -> (label, check_expr ctx value field_ty)
            | Unknown ->
                let field_ty = fresh_ty ctx and rest = fresh_row ctx in
                unify_at ctx ~span:value.Core_ast.span row
                  (Types.TRow_extend (label, field_ty, rest));
                (label, check_expr ctx value field_ty)
            | Missing -> error expr.span "record type has no field '%s'" (text label)
          )
          fields
      in
      at base'.Typed_ast.typ (Typed_ast.E_row_update (base', fields'))
  | Core_ast.E_row_remove (base, label) ->
      let base' = infer_expr ctx base in
      let row = as_rec ctx base.span base'.Typed_ast.typ in
      let rest =
        match remove_field label row with
        | Found rest -> rest
        | Unknown ->
            let field_ty = fresh_ty ctx and rest = fresh_row ctx in
            unify_at ctx ~span:expr.span row (Types.TRow_extend (label, field_ty, rest));
            rest
        | Missing -> error expr.span "record type has no field '%s'" (text label)
      in
      at (rec_ty ctx expr.span rest) (Typed_ast.E_row_remove (base', label))
  | Core_ast.E_select (receiver, label) ->
      let receiver' = infer_expr ctx receiver in
      at
        (select_type ctx expr.span receiver'.Typed_ast.typ label)
        (Typed_ast.E_select (receiver', label))
  | Core_ast.E_apply ({ Core_ast.node = Core_ast.E_variant name; span }, payload) ->
      let payload = infer_expr ctx payload in
      let typ =
        variant_ty ctx expr.span
          (Types.TRow_extend (name, payload.Typed_ast.typ, fresh_row ctx))
      in
      let tag =
        Typed_ast.at span (Types.TArrow (payload.typ, typ)) (Typed_ast.E_variant name)
      in
      at typ (Typed_ast.E_apply (tag, payload))
  | Core_ast.E_apply (function_, argument) ->
      let function' = infer_expr ctx function_ in
      let function_ty, function' = use_expr ctx ~span:function_.Core_ast.span function' in
      let domain, codomain =
        match top ctx function_ty with
        | Types.TArrow (domain, codomain) -> (domain, codomain)
        | Types.TVar _ ->
            let domain = fresh_ty ctx and codomain = fresh_ty ctx in
            unify_at ctx ~span:expr.span function_ty (Types.TArrow (domain, codomain));
            (domain, codomain)
        | other ->
            error expr.span "expression of type %s is not a function" (Types.show other)
      in
      let argument' = check_expr ctx argument domain in
      at codomain (Typed_ast.E_apply (function', argument'))
  | Core_ast.E_variant_inject (name, payload) ->
      let payload' = infer_expr ctx payload in
      let row = as_variant ctx payload.span payload'.Typed_ast.typ in
      let payload_ty = fresh_ty ctx in
      at
        (variant_ty ctx expr.span (Types.TRow_extend (name, payload_ty, row)))
        (Typed_ast.E_variant_inject (name, payload'))
  | Core_ast.E_neg inner ->
      let inner' = infer_expr ctx inner in
      let ty =
        if is_prim_ty ctx "Float" (top ctx inner'.Typed_ast.typ) then
          float_ty ctx expr.span
        else begin
          unify_at ctx ~span:inner.span inner'.Typed_ast.typ (int_ty ctx inner.span);
          int_ty ctx expr.span
        end
      in
      at ty (Typed_ast.E_neg inner')
  | Core_ast.E_seq (first, second) ->
      let first' = infer_expr ctx first in
      let second' = infer_expr ctx second in
      ignore first';
      at second'.Typed_ast.typ (Typed_ast.E_seq (first', second'))
  | Core_ast.E_if (condition, then_, else_) ->
      let condition' = check_expr ctx condition (bool_ty ctx condition.span) in
      let then' = infer_expr ctx then_ in
      let else' = infer_expr ctx else_ in
      unify_at ctx ~span:expr.span then'.Typed_ast.typ else'.Typed_ast.typ;
      at then'.Typed_ast.typ (Typed_ast.E_if (condition', then', else'))
  | Core_ast.E_fun (pattern, body) ->
      let domain = fresh_ty ctx in
      let pattern', body' = function_parts ctx pattern body domain None in
      at (Types.TArrow (domain, body'.Typed_ast.typ)) (Typed_ast.E_fun (pattern', body'))
  | Core_ast.E_match (scrutinee, arms) ->
      infer_match ctx expr.span scrutinee arms ~expected:None
  | Core_ast.E_let (group, body) ->
      let bindings, ctx' = infer_let_group ctx group in
      let body' = infer_expr ctx' body in
      at body'.Typed_ast.typ
        (Typed_ast.E_let
           (({ recursive = group.recursive; bindings } : Typed_ast.let_group), body')
        )

and check_expr ctx (expr : Core_ast.expr) expected : Typed_ast.expr =
  let at typ node = Typed_ast.at expr.span typ node in
  match Types.repr expected with
  | Types.TForall _ | Types.TQual _ -> check_scheme ctx expr expected
  | _ -> (
      match expr.node with
      | Core_ast.E_fun (pattern, body) ->
          let domain, codomain = arrow_of ctx expr.span expected in
          let pattern', body' = function_parts ctx pattern body domain (Some codomain) in
          at (Types.TArrow (domain, codomain)) (Typed_ast.E_fun (pattern', body'))
      | Core_ast.E_match (scrutinee, arms) ->
          check_match ctx expr.span scrutinee arms expected
      | Core_ast.E_let (group, body) ->
          let bindings, ctx' = infer_let_group ctx group in
          let body' = check_expr ctx' body expected in
          at expected
            (Typed_ast.E_let
               (({ recursive = group.recursive; bindings } : Typed_ast.let_group), body')
            )
      | Core_ast.E_if (condition, then_, else_) ->
          let condition' = check_expr ctx condition (bool_ty ctx condition.span) in
          let then' = check_expr ctx then_ expected in
          let else' = check_expr ctx else_ expected in
          at expected (Typed_ast.E_if (condition', then', else'))
      | Core_ast.E_seq (first, second) ->
          let first' = infer_expr ctx first in
          let second' = check_expr ctx second expected in
          at expected (Typed_ast.E_seq (first', second'))
      | Core_ast.E_tuple elements -> (
          match Types.repr expected with
          | Types.TTuple element_types
            when List.length element_types = List.length elements ->
              let elements' = List.map2 (check_expr ctx) elements element_types in
              at expected (Typed_ast.E_tuple elements')
          | _ -> infer_and_unify ctx expr expected
        )
      | Core_ast.E_record fields -> (
          match nominal_head ctx expected with
          | Some constructor -> (
              match record_of_info ctx constructor.Types.stamp with
              | Some nominal ->
                  let check_field seen (label, value) =
                    let name = text label in
                    if String_set.mem name seen then
                      error value.Core_ast.span "duplicate field '%s'" name;
                    String_set.add name seen
                  in
                  let actual = List.fold_left check_field String_set.empty fields in
                  List.iter
                    (fun (name, _) ->
                      if not (String_set.mem name actual) then
                        error expr.span "record type %s requires field '%s'"
                          constructor.name name
                    )
                    nominal.Kind.fields;
                  let fields =
                    List.map
                      (fun (label, value) ->
                        let field_ty =
                          select_type ctx value.Core_ast.span expected label
                        in
                        (label, check_expr ctx value field_ty)
                      )
                      fields
                  in
                  at expected (Typed_ast.E_record fields)
              | None -> infer_and_unify ctx expr expected
            )
          | None -> infer_and_unify ctx expr expected
        )
      | Core_ast.E_annot (inner, annotation) ->
          let ty = resolve_type ctx annotation in
          let inner' = check_scheme ctx inner ty in
          let body, inner' = use_expr ctx ~span:expr.span inner' in
          unify_at ctx ~span:expr.span body expected;
          at expected (Typed_ast.E_annot (inner', annotation))
      | Core_ast.E_neg inner ->
          if is_prim_ty ctx "Float" (top ctx expected) then
            let inner' = check_expr ctx inner (float_ty ctx inner.span) in
            at (float_ty ctx expr.span) (Typed_ast.E_neg inner')
          else
            let inner' = check_expr ctx inner (int_ty ctx inner.span) in
            let ty = int_ty ctx expr.span in
            unify_at ctx ~span:expr.span ty expected;
            at ty (Typed_ast.E_neg inner')
      | _ -> infer_and_unify ctx expr expected
    )

and infer_and_unify ctx expr expected =
  let typed = infer_expr ctx expr in
  let body, typed = use_expr ctx ~span:expr.span typed in
  unify_at ctx ~span:expr.span body expected;
  { typed with Typed_ast.typ = expected }

and check_scheme ctx (expr : Core_ast.expr) scheme =
  let binders, constraints, body = peel_leading scheme in
  if binders = [] && constraints = [] then check_expr ctx expr body
  else begin
    let qualified = qualify constraints body in
    let expansive = not (nonexpansive expr) in
    if expansive then
      List.iter
        (fun binder ->
          if bound_occurs_bad binder qualified then
            error expr.span
              "value restriction: quantified type variable '%s' occurs in a \
               non-covariant position or in a constraint of an expansive expression"
              binder.Types.binder_name
        )
        binders;
    let saved_level = ctx.st.level and saved_lock = ctx.st.lock in
    if binders <> [] then ctx.st.level <- saved_level + 1;
    let mapping =
      List.map
        (fun binder ->
          (binder.Types.binder_id, Types.skolem_from_binder ~level:ctx.st.level binder)
        )
        binders
    in
    let scope =
      List.map
        (fun (_, skolem) ->
          match skolem with
          | Types.TSkolem (binder, _) -> (binder.Types.binder_name, skolem)
          | _ -> assert false
        )
        mapping
    in
    let body' = if mapping = [] then body else Types.subst mapping body in
    let constraints' = List.map (Types.subst_constraint mapping) constraints in
    let inner_ctx = { ctx with type_scope = scope @ ctx.type_scope } in
    let typed =
      if expansive then begin
        ( match List.find_opt nonzero_slot constraints' with
        | Some constraint_ ->
            error expr.span
              "value restriction: an expansive expression cannot be given a constrained \
               type that needs a runtime dictionary: %s"
              (show_constraint constraint_)
        | None -> ()
        );
        ignore (wanted_constraints inner_ctx ~span:expr.span constraints');
        check_expr inner_ctx expr body'
      end
      else begin
        let evidence_ids, givens =
          List.fold_right
            (fun constraint_ (ids, givens) ->
              if Evidence.is_zero_slot_constraint constraint_ then
                (ids, (constraint_, Evidence.Ev_zero) :: givens)
              else
                let id = Evidence.fresh_var () in
                (id :: ids, (constraint_, Evidence.Ev_var id) :: givens)
            )
            constraints' ([], [])
        in
        let typed =
          with_given_scope ctx (fun () ->
              ctx.st.givens <- givens @ ctx.st.givens;
              check_expr inner_ctx expr body'
          )
        in
        match evidence_ids with
        | [] -> typed
        | ids -> Typed_ast.at expr.span scheme (Typed_ast.E_evidence_fun (ids, typed))
      end
    in
    ctx.st.level <- saved_level;
    ctx.st.lock <- saved_lock;
    solve_wanted ctx ~final:false;
    { typed with Typed_ast.typ = scheme }
  end

and infer_match ctx span scrutinee arms ~expected =
  let scrutinee' = infer_expr ctx scrutinee in
  let subject = static_type_subject scrutinee' in
  let typed_arms =
    List.map
      (fun arm -> check_arm ?subject ctx arm scrutinee'.Typed_ast.typ ~expected)
      arms
  in
  let result_ty =
    match expected with
    | Some ty -> ty
    | None -> (
        match typed_arms with
        | [] -> error span "cannot infer the type of an empty match expression"
        | first :: rest ->
            List.iter
              (fun arm ->
                unify_at ctx ~span:arm.Typed_ast.arm_body.span
                  first.Typed_ast.arm_body.typ arm.Typed_ast.arm_body.typ
              )
              rest;
            first.Typed_ast.arm_body.typ
      )
  in
  Typed_ast.at span result_ty (Typed_ast.E_match (scrutinee', typed_arms))

and check_match ctx span scrutinee arms expected =
  let scrutinee' = infer_expr ctx scrutinee in
  let subject = static_type_subject scrutinee' in
  let typed_arms =
    List.map
      (fun arm ->
        check_arm ?subject ctx arm scrutinee'.Typed_ast.typ ~expected:(Some expected)
      )
      arms
  in
  Typed_ast.at span expected (Typed_ast.E_match (scrutinee', typed_arms))

and function_parts ctx pattern body domain expected =
  if pattern_refines ctx pattern then
    let arm : Core_ast.arm = { arm_vars = []; arm_pattern = pattern; arm_body = body } in
    let checked = check_arm ctx arm domain ~expected in
    (checked.Typed_ast.arm_pattern, checked.Typed_ast.arm_body)
  else
    with_given_scope ctx (fun () ->
        let pattern, bindings = check_pattern_node ctx pattern domain in
        let ctx = with_locals ctx bindings in
        let body =
          match expected with
          | Some typ -> check_expr ctx body typ
          | None -> infer_expr ctx body
        in
        solve_wanted ctx ~final:false;
        (pattern, body)
    )

and introduce_arm_vars ctx qvars =
  if qvars = [] then (ctx, [])
  else
    let binders = quantifiers ctx qvars in
    let skolems =
      List.map (fun binder -> Types.skolem_from_binder ~level:ctx.st.level binder) binders
    in
    let scope =
      List.map2 (fun binder skolem -> (binder.Types.binder_name, skolem)) binders skolems
    in
    ({ ctx with type_scope = scope @ ctx.type_scope }, scope)

(** Dispatch a match branch: the unique [Any] unpacking shape, a [TypeId] reflection
    branch (with the optional static subject [type tau]), or an ordinary pattern. *)
and check_arm ?subject ctx (arm : Core_ast.arm) scrutinee_ty ~expected =
  match any_unpack_pattern arm.arm_pattern with
  | Some (qname, variable, payload)
    when lookup_constructor_opt ctx qname = None && lookup_pattern_opt ctx qname = None ->
      check_any_arm ctx arm scrutinee_ty variable payload ~expected
  | _ ->
      if is_type_id ctx scrutinee_ty then check_reflect_arm ?subject ctx arm ~expected
      else check_ordinary_arm ctx arm scrutinee_ty ~expected

(** [match type tau with | forall k. type (...) -> ...]. The branch introduces rigid
    binders for its own quantified type variables, refines the static subject when one is
    available, injects one [TypeRep] dictionary per binder and checks the body under the
    usual anti-escape lock. *)
and check_reflect_arm ?subject ctx (arm : Core_ast.arm) ~expected =
  let arm =
    let stripped = strip_pattern_annotation arm.arm_pattern in
    if stripped == arm.arm_pattern then arm else { arm with arm_pattern = stripped }
  in
  match arm.arm_pattern.Core_ast.node with
  | Core_ast.P_type type_pattern ->
      let pattern = arm.arm_pattern in
      let saved_givens = ctx.st.givens in
      Fun.protect
        ~finally:(fun () -> ctx.st.givens <- saved_givens)
        (fun () ->
          let saved_level = ctx.st.level and saved_lock = ctx.st.lock in
          ctx.st.level <- saved_level + 1;
          ctx.st.lock <- saved_level + 1;
          let declared = List.map (fun (name, _) -> text name) arm.arm_vars in
          List.iter
            (fun name ->
              if not (List.mem name declared) then
                error pattern.span
                  "type variable '%s' in a reflected pattern must be bound by this \
                   branch's forall"
                  name
            )
            (raw_type_vars [] type_pattern);
          let used = raw_type_vars [] type_pattern in
          List.iter
            (fun name ->
              if not (List.mem name used) then
                error pattern.span "branch type variable '%s' is not bound by its pattern"
                  name
            )
            declared;
          let qvars = arm.arm_vars in
          let qvars =
            match (subject, bare_type_variable type_pattern) with
            | Some subject, Some bare ->
                let raw_kind = core_kind_of_types (Types.kind_of subject) in
                List.map
                  (fun ((name, kind) as qvar) ->
                    if String.equal (text name) bare then
                      match kind with None -> (name, Some raw_kind) | Some _ -> qvar
                    else qvar
                  )
                  qvars
            | None, Some _ ->
                error pattern.span
                  "a bare reflected type binder requires a scrutinee of the form 'type τ'"
            | _ -> qvars
          in
          let inferred =
            kind_guard (fun () ->
                Kind.infer_pattern_binders ~scope:[] ~env:ctx.env.kinds ~span:pattern.span
                  ~roots:[ type_pattern ] ~qvars
            )
          in
          let binders =
            List.map (fun (name, kind) -> Types.fresh_binder ~name kind) inferred
          in
          let skolems =
            List.map
              (fun binder -> Types.skolem_from_binder ~level:ctx.st.level binder)
              binders
          in
          let scope =
            List.map2
              (fun binder skolem -> (binder.Types.binder_name, skolem))
              binders skolems
          in
          let ctx_branch =
            {
              ctx with
              type_scope = scope @ ctx.type_scope;
              equations = ref !(ctx.equations);
            }
          in
          let inherited = List.length !(ctx_branch.equations) in
          let matched =
            kind_guard (fun () ->
                Kind.resolve_type_id ~scope:ctx_branch.type_scope ctx.env.kinds
                  type_pattern
            )
          in
          require_type_id_domain pattern.span matched;
          validate_reflect_shape pattern.span matched;
          let matched_kind = Types.kind_of matched in
          Option.iter
            (fun subject ->
              if not (Types.equal_kind (Types.kind_of subject) matched_kind) then
                error pattern.span
                  "reflected pattern %s has kind %s but the matched TypeId has kind %s"
                  (Types.show matched)
                  (Types.show_kind matched_kind)
                  (Types.show_kind (Types.kind_of subject));
              unify_refining ctx_branch ~span:pattern.span subject matched
            )
            subject;
          let allowed =
            List.filter_map
              (function
                | Types.TSkolem (binder, _) -> Some binder.Types.binder_id | _ -> None
                )
              skolems
          in
          let evidence =
            collect_reflect_evidence ctx_branch pattern.span ~allowed matched
          in
          let typed =
            Typed_ast.at pattern.span matched
              (Typed_ast.P_reflect
                 {
                   reflect_typ = matched;
                   reflect_kind = matched_kind;
                   reflect_subject = Option.map Types.kind_of subject;
                   reflect_evidence = evidence;
                 }
              )
          in
          let body =
            check_branch_body ctx ctx_branch ~saved_level ~inherited pattern.span
              arm.arm_body ~expected ~locals:[]
          in
          ctx.st.level <- saved_level;
          ctx.st.lock <- saved_lock;
          solve_wanted ctx ~final:false;
          { Typed_ast.arm_vars = arm.arm_vars; arm_pattern = typed; arm_body = body }
        )
  | Core_ast.P_wild | Core_ast.P_var _ ->
      check_ordinary_arm ctx arm (type_id_ty ctx arm.arm_pattern.span) ~expected
  | _ ->
      error arm.arm_pattern.span
        "only [type ...] patterns, wildcards or variables can match a TypeId value"

(** [Any (type t, payload)]: open the existential, inject [TypeRep t], [Persist t], every
    statically known protocol dictionary and the residual [Impls t r] row dictionary. *)
and check_any_arm ctx (arm : Core_ast.arm) scrutinee_ty variable payload ~expected =
  let pattern = arm.arm_pattern in
  let saved_givens = ctx.st.givens in
  Fun.protect
    ~finally:(fun () -> ctx.st.givens <- saved_givens)
    (fun () ->
      let saved_level = ctx.st.level and saved_lock = ctx.st.lock in
      ctx.st.level <- saved_level + 1;
      ctx.st.lock <- saved_level + 1;
      let variable_name =
        match bare_type_variable variable with
        | Some name -> name
        | None ->
            error pattern.span
              "Any unpacking requires a bare type variable: Any (type t, x)"
      in
      let declared = List.map (fun (name, _) -> text name) arm.arm_vars in
      if declared <> [ variable_name ] then
        error pattern.span
          "Any unpacking must quantify exactly the existential type variable '%s'"
          variable_name;
      ( match
          List.find_opt
            (fun (other, _) -> String.equal (text other) variable_name)
            arm.arm_vars
        with
      | Some ((_, Some _) as qvar) ->
          let resolved_kind =
            match quantifiers ctx [ qvar ] with
            | binder :: _ -> binder.Types.binder_kind
            | [] -> Types.KType
          in
          if not (Types.equal_kind resolved_kind Types.KType) then
            error pattern.span
              "the Any existential type variable '%s' must have kind Type" variable_name
      | _ -> ()
      );
      let binder = Types.fresh_binder ~name:variable_name Types.KType in
      let skolem = Types.skolem_from_binder ~level:ctx.st.level binder in
      let ctx_branch =
        {
          ctx with
          type_scope = (variable_name, skolem) :: ctx.type_scope;
          equations = ref !(ctx.equations);
        }
      in
      let inherited = List.length !(ctx_branch.equations) in
      let row =
        match prim_app_arg ctx "Any" (top ctx scrutinee_ty) with
        | Some row -> row
        | None ->
            error pattern.span "Any unpacking requires a value of type Any; found %s"
              (Types.show scrutinee_ty)
      in
      let rep_id = Evidence.fresh_var () in
      add_given ctx_branch
        (Types.CPred (type_rep_predicate ctx pattern.span skolem))
        (Evidence.Ev_var rep_id);
      add_given ctx_branch
        (Types.CPred (persist_predicate ctx pattern.span skolem))
        Evidence.Ev_zero;
      (* The solver projects members and the residual only if the branch uses them.
         Repacking under the original row uses this dictionary unchanged. *)
      let dicts_id = Evidence.fresh_var () in
      add_given ctx_branch
        (Types.CPred (impls_predicate ctx pattern.span skolem row))
        (Evidence.Ev_var dicts_id);
      let payload', bindings = check_pattern_node ctx_branch payload skolem in
      let typed =
        Typed_ast.at pattern.span scrutinee_ty
          (Typed_ast.P_any
             { any_rep = rep_id; any_dicts = dicts_id; any_payload = payload' }
          )
      in
      let body =
        check_branch_body ctx ctx_branch ~saved_level ~inherited pattern.span arm.arm_body
          ~expected ~locals:bindings
      in
      ctx.st.level <- saved_level;
      ctx.st.lock <- saved_lock;
      solve_wanted ctx ~final:false;
      { Typed_ast.arm_vars = arm.arm_vars; arm_pattern = typed; arm_body = body }
    )

(** Shared branch body checking: an unknown result cannot depend on a fresh local type
    equation, and no branch-local skolem may escape into the result. *)
and check_branch_body ctx ctx_branch ~saved_level ~inherited span body_ast ~expected
    ~locals =
  let result_unknown =
    match expected with
    | None -> true
    | Some ty -> (
        match top ctx ty with Types.TVar _ -> true | _ -> false
      )
  in
  if result_unknown && List.length !(ctx_branch.equations) > inherited then
    error span "a pattern with a local type equality requires a known result type";
  let ctx_body =
    { ctx_branch with locals = locals @ ctx_branch.locals; mono_local = true }
  in
  let body =
    match expected with
    | Some ty when not result_unknown -> check_expr ctx_body body_ast ty
    | _ -> infer_expr ctx_body body_ast
  in
  if result_unknown then
    Option.iter
      (fun ty -> unify_at ctx ~span:body_ast.Core_ast.span ty body.Typed_ast.typ)
      expected;
  if has_skolem_from (saved_level + 1) body.Typed_ast.typ then
    error body_ast.Core_ast.span
      "a local existential or branch type variable escapes its match arm";
  body

and check_ordinary_arm ctx (arm : Core_ast.arm) scrutinee_ty ~expected =
  let saved_givens = ctx.st.givens in
  Fun.protect
    ~finally:(fun () -> ctx.st.givens <- saved_givens)
    (fun () ->
      let refining = pattern_refines ctx arm.arm_pattern || arm.arm_vars <> [] in
      let saved_level = ctx.st.level and saved_lock = ctx.st.lock in
      if refining then begin
        ctx.st.level <- saved_level + 1;
        ctx.st.lock <- saved_level + 1
      end;
      let equations = ref !(ctx.equations) in
      let inherited = List.length !(ctx.equations) in
      let ctx_branch = { ctx with equations } in
      let ctx_branch, _scope = introduce_arm_vars ctx_branch arm.arm_vars in
      let pattern', bindings =
        check_pattern_node ctx_branch arm.arm_pattern scrutinee_ty
      in
      let result_unknown =
        match expected with
        | None -> true
        | Some ty -> (
            match top ctx ty with Types.TVar _ -> true | _ -> false
          )
      in
      if result_unknown && List.length !equations > inherited then
        error arm.arm_pattern.span
          "a GADT pattern with a local type equality requires a known result type";
      let ctx_body =
        { ctx_branch with locals = bindings @ ctx_branch.locals; mono_local = true }
      in
      let body =
        if refining then (
          match expected with
          | Some ty when not result_unknown -> check_expr ctx_body arm.arm_body ty
          | _ ->
              let body = infer_expr ctx_body arm.arm_body in
              if has_skolem_from (saved_level + 1) body.Typed_ast.typ then
                error arm.arm_body.span
                  "a local existential or branch type variable escapes its match arm";
              body
        )
        else begin
          ctx.st.level <- saved_level;
          ctx.st.lock <- saved_lock;
          let ctx_body = with_locals ctx bindings in
          match expected with
          | Some ty -> check_expr ctx_body arm.arm_body ty
          | None -> infer_expr ctx_body arm.arm_body
        end
      in
      ctx.st.level <- saved_level;
      ctx.st.lock <- saved_lock;
      (* Infer an unknown result under the lock, but only unify it with the outer
     expectation once we know it uses neither local equations nor skolems. *)
      if refining && result_unknown then
        Option.iter
          (fun ty -> unify_at ctx ~span:arm.arm_body.span ty body.Typed_ast.typ)
          expected;
      solve_wanted ctx ~final:false;
      { Typed_ast.arm_vars = arm.arm_vars; arm_pattern = pattern'; arm_body = body }
    )

and check_mode ctx (value : Core_ast.expr) mode =
  match mode with
  | Signature scheme -> check_scheme ctx value scheme
  | Partial plan ->
      check_expr
        { ctx with type_scope = plan.plan_scope @ ctx.type_scope }
        value plan.plan_type
  | Synth -> infer_expr ctx value
  | Recursive placeholder ->
      let typed = infer_expr ctx value in
      unify_at ctx ~span:value.span placeholder typed.Typed_ast.typ;
      typed

and infer_let_group ctx (group : Core_ast.let_group) =
  let outer = ctx.st.level in
  if group.recursive then begin
    List.iter enforce_recursive_binding group.bindings;
    ctx.st.level <- outer + 1;
    let modes =
      List.map
        (fun binding -> prepare_mode ctx ~recursive:true ~signature:None ~binding)
        group.bindings
    in
    let entries =
      List.map2
        (fun binding mode -> (text binding.Core_ast.bind_name, mode_entry_type mode))
        group.bindings modes
    in
    let ctx_group = { ctx with locals = entries @ ctx.locals } in
    let values =
      List.map2
        (fun binding mode -> check_mode ctx_group binding.Core_ast.bind_value mode)
        group.bindings modes
    in
    ctx.st.level <- outer;
    solve_wanted ctx ~final:false;
    let bindings =
      List.map2
        (fun binding (mode, value) ->
          let expansive = not (nonexpansive binding.Core_ast.bind_value) in
          let scheme =
            mode_scheme ctx ~level:outer ~expansive ~mono:ctx.mono_local value mode
          in
          {
            Typed_ast.name = binding.Core_ast.bind_name;
            scheme;
            value;
            span = binding.Core_ast.bind_value.span;
            core = binding;
          }
        )
        group.bindings (List.combine modes values)
    in
    let ctx' =
      {
        ctx with
        locals =
          List.map
            (fun binding -> (text binding.Typed_ast.name, binding.Typed_ast.scheme))
            bindings
          @ ctx.locals;
      }
    in
    (bindings, ctx')
  end
  else
    let rec loop ctx_acc bindings values =
      match bindings with
      | [] -> (List.rev values, ctx_acc)
      | binding :: rest ->
          ctx.st.level <- outer + 1;
          let mode = prepare_mode ctx_acc ~recursive:false ~signature:None ~binding in
          let value = check_mode ctx_acc binding.Core_ast.bind_value mode in
          ctx.st.level <- outer;
          solve_wanted ctx_acc ~final:false;
          let expansive = not (nonexpansive binding.Core_ast.bind_value) in
          let scheme =
            mode_scheme ctx_acc ~level:outer ~expansive ~mono:ctx_acc.mono_local value
              mode
          in
          let typed =
            {
              Typed_ast.name = binding.Core_ast.bind_name;
              scheme;
              value;
              span = binding.Core_ast.bind_value.span;
              core = binding;
            }
          in
          let ctx_acc =
            {
              ctx_acc with
              locals = (text binding.Core_ast.bind_name, scheme) :: ctx_acc.locals;
            }
          in
          loop ctx_acc rest (typed :: values)
    in
    loop ctx group.bindings []

(* ------------------------------------------------------------------ *)
(* Entry points                                                        *)
(* ------------------------------------------------------------------ *)

let make_context env =
  {
    env;
    st =
      {
        level = 0;
        lock = 0;
        deferred = [];
        solver = Solver.create env.solver;
        wanted = [];
        givens = [];
        pack_rows = [];
      };
    locals = [];
    module_bindings = [];
    type_scope = [];
    equations = ref [];
    mono_local = false;
    checking_synonym = false;
  }

(** Check one instance or default method body. [givens] are the instance premises plus the
    dictionary under construction; [scheme] is the member's full polymorphic type and its
    leading [forall]/[where] binders become method evidence parameters. Free rigid
    instance/trait parameters are supplied as [type_scope] so annotations in the body can
    mention them. The solver is finalised for this body: any unprovable or stuck method
    constraint is an error. *)
let check_method env ?(type_scope = []) ~givens ~scheme expr =
  let ctx = make_context env in
  ctx.st.level <- 1;
  (* Free binders from the contract/instance header are rigid at this check's level,
     not uninstantiated scheme binders. The same skolem must occur in the method
     domain, the annotation scope and its local dictionary assumptions. *)
  let type_scope, mapping =
    List.fold_right
      (fun (name, typ) (scope, mapping) ->
        match Types.repr typ with
        | Types.TBound binder ->
            let skolem = Types.skolem_from_binder ~level:ctx.st.level binder in
            ((name, skolem) :: scope, (binder.binder_id, skolem) :: mapping)
        | _ -> ((name, typ) :: scope, mapping)
      )
      type_scope ([], [])
  in
  ctx.st.givens <-
    List.map
      (fun (constraint_, evidence) ->
        (Types.subst_constraint mapping constraint_, evidence)
      )
      givens;
  let ctx = { ctx with type_scope } in
  let typed = check_scheme ctx expr (Types.subst mapping scheme) in
  settle ctx ~final:true ~observable:[ typed.Typed_ast.typ ];
  typed

let typed_binding (input : binding_input) value scheme =
  {
    Typed_ast.name = input.binding.Core_ast.bind_name;
    scheme;
    value;
    span = input.span;
    core = input.binding;
  }

let check_group env ~recursive inputs =
  let ctx = make_context env in
  match inputs with
  | [] -> []
  | _ ->
      List.iter
        (fun (input : binding_input) ->
          match input.signature with
          | Some scheme -> env.validate_signature input.span scheme
          | None -> ()
        )
        inputs;
      if recursive then begin
        List.iter (fun input -> enforce_recursive_binding input.binding) inputs;
        ctx.st.level <- 1;
        let modes =
          List.map
            (fun input ->
              prepare_mode ctx ~recursive:true ~signature:input.signature
                ~binding:input.binding
            )
            inputs
        in
        let entries =
          List.map2
            (fun input mode ->
              (text input.binding.Core_ast.bind_name, mode_entry_type mode)
            )
            inputs modes
        in
        let ctx_group = { ctx with module_bindings = entries } in
        let values =
          List.map2
            (fun input mode -> check_mode ctx_group input.binding.Core_ast.bind_value mode)
            inputs modes
        in
        ctx.st.level <- 0;
        settle ctx ~final:true
          ~observable:(List.map (fun value -> value.Typed_ast.typ) values);
        List.map2
          (fun input (mode, value) ->
            let expansive = not (nonexpansive input.binding.Core_ast.bind_value) in
            let scheme = mode_scheme ctx ~level:0 ~expansive ~mono:false value mode in
            typed_binding input value scheme
          )
          inputs (List.combine modes values)
      end
      else
        let rec loop ctx_acc inputs values =
          match inputs with
          | [] -> (List.rev values, ctx_acc)
          | input :: rest ->
              ctx.st.level <- 1;
              let mode =
                prepare_mode ctx_acc ~recursive:false ~signature:input.signature
                  ~binding:input.binding
              in
              let value = check_mode ctx_acc input.binding.Core_ast.bind_value mode in
              ctx.st.level <- 0;
              settle ctx_acc ~final:true ~observable:[ value.Typed_ast.typ ];
              let expansive = not (nonexpansive input.binding.Core_ast.bind_value) in
              let scheme =
                mode_scheme ctx_acc ~level:0 ~expansive ~mono:false value mode
              in
              let typed = typed_binding input value scheme in
              let ctx_acc =
                {
                  ctx_acc with
                  module_bindings =
                    (text input.binding.Core_ast.bind_name, scheme)
                    :: ctx_acc.module_bindings;
                }
              in
              loop ctx_acc rest (typed :: values)
        in
        fst (loop ctx inputs [])

let check_pattern env span params result result_rhs =
  let ctx = make_context env in
  ctx.st.level <- 1;
  let result_binders, ctx, matched =
    match result with
    | None -> ([], ctx, fresh_ty ctx)
    | Some typ ->
        let scheme = resolve_signature ctx typ in
        let binders, constraints, body = peel_leading scheme in
        if constraints <> [] then
          error typ.span "qualified pattern declarations cannot carry dictionary evidence";
        let scope =
          List.map (fun binder -> (binder.Types.binder_name, Types.TBound binder)) binders
        in
        (binders, { ctx with type_scope = scope @ ctx.type_scope }, body)
  in
  let parameter_names = List.map text params in
  let build_scheme arguments =
    let body = kind_arrow arguments matched in
    let scheme =
      if result_binders = [] then body else Types.TForall (result_binders, body)
    in
    close_scheme ~level:0 ~expansive:false scheme
  in
  match result_rhs with
  | Core_ast.Pat_synonym pattern ->
      let typed, bindings =
        check_pattern_node { ctx with checking_synonym = true } pattern matched
      in
      let arguments =
        List.map
          (fun name ->
            match List.assoc_opt name bindings with
            | Some ty -> ty
            | None -> error span "pattern argument '%s' is not bound by its pattern" name
          )
          parameter_names
      in
      ctx.st.level <- 0;
      settle ctx ~final:true ~observable:[ matched ];
      ( { pattern_scheme = build_scheme arguments; bidirectional = true },
        Typed_ast.Synonym typed
      )
  | Core_ast.Pat_view (partial, view_name, body) ->
      let value =
        Core_ast.at body.Core_ast.span
          (Core_ast.E_fun (Core_ast.at body.Core_ast.span (Core_ast.P_var view_name), body)
          )
      in
      let typed = infer_expr ctx value in
      let domain, codomain =
        match Types.repr typed.Typed_ast.typ with
        | Types.TArrow (domain, codomain) -> (domain, codomain)
        | _ -> error span "a view pattern must be a function"
      in
      unify_at ctx ~span domain matched;
      let arguments =
        let payload =
          if partial then
            match prim_app_arg ctx "Option" (top ctx codomain) with
            | Some payload -> payload
            | None -> error span "a partial view must return Option"
          else codomain
        in
        if parameter_names = [] then []
        else
          match Types.repr payload with
          | Types.TTuple elements when List.length elements = List.length parameter_names
            ->
              elements
          | _ when List.length parameter_names = 1 -> [ payload ]
          | _ -> error span "a view pattern must return a tuple matching its arguments"
      in
      ctx.st.level <- 0;
      settle ctx ~final:true ~observable:[ matched ];
      ( { pattern_scheme = build_scheme arguments; bidirectional = false },
        Typed_ast.View (partial, typed)
      )

(* ------------------------------------------------------------------ *)
(* Open multiple dispatch (Phase 3b)                                   *)
(* ------------------------------------------------------------------ *)

type open_layout = {
  dispatch_vars : string list;
  dispatch_positions : int list;
  value_positions : int list;
  value_param_index : int list;
}
(** Layout of an open function's dispatch scrutinee: which positions carry [type a]
    patterns, which carry value arguments, and how those value positions map back to the
    signature's parameter order. *)

type open_group = {
  open_node : Open_dispatch.type_pat list;
  open_rep_ids : int list;
      (** Evidence id of the [TypeRep] of each canonical node variable, in order. *)
  open_arms : Typed_ast.arm list;
  open_value_types : Types.t list;  (** Value-slot types, in scrutinee order. *)
  open_result : Types.t;
  open_con_infos : (int * Types.tcon_info) list;
      (** Nominal constructors mentioned by the node, for ownership and visibility. *)
}

type open_checked = {
  open_layout : open_layout;
  open_dimensions : int;
  open_dispatch_rep_ids : int list;
      (** Evidence id of the [TypeRep] premise for each dispatched dimension. *)
  open_premise_ids : int list;
      (** Evidence id of every runtime (non-zero-slot) signature premise, in order. *)
  open_value_param_index : int list;
  open_groups : open_group list;
}

let open_error span format =
  Printf.ksprintf (fun message -> error span "%s" message) format

let rec arrow_parts acc typ =
  match Types.repr typ with
  | Types.TArrow (domain, codomain) -> arrow_parts (domain :: acc) codomain
  | result -> (List.rev acc, result)

let pattern_position span arity (pattern : Core_ast.pattern) index =
  if arity = 1 then pattern
  else
    match pattern.Core_ast.node with
    | Core_ast.P_tuple elements when List.length elements = arity ->
        List.nth elements index
    | _ ->
        open_error span
          "open dispatch requires a %d-tuple pattern covering every dispatched type and \
           value argument"
          arity

let instantiate_scheme ctx scheme =
  let binders, constraints, body = peel_leading scheme in
  let mapping =
    List.map
      (fun (binder : Types.binder) ->
        (binder.binder_id, Types.fresh_from_binder ~level:ctx.st.level binder)
      )
      binders
  in
  ( binders,
    mapping,
    List.map (Types.subst_constraint mapping) constraints,
    Types.subst mapping body
  )

let premise_ids constraints =
  List.map
    (fun constraint_ ->
      if Evidence.is_zero_slot_constraint constraint_ then 0 else Evidence.fresh_var ()
    )
    constraints

let type_rep_premise constraints ids predicate =
  let rec find constraints ids =
    match (constraints, ids) with
    | constraint_ :: rest, id :: rest_ids -> (
        match constraint_ with
        | Types.CPred head -> (
            match Types.spine head with
            | Types.TCon info, [ argument ]
              when Types.is_core "TypeRep" info && Types.equal argument predicate ->
                Some id
            | _ -> find rest rest_ids
          )
        | _ -> find rest rest_ids
      )
    | _ -> None
  in
  find constraints ids

(** Shared clause checker for [open], [extend] and [override]. *)
let check_open_arms env ~span ~scheme ~layout ~arms ~require_root =
  let ctx = make_context env in
  ctx.st.level <- 1;
  let binders, _, body0 = peel_leading scheme in
  let binder_by_name name =
    List.find_opt
      (fun (binder : Types.binder) -> String.equal binder.binder_name name)
      binders
  in
  List.iter
    (fun name ->
      match binder_by_name name with
      | Some binder ->
          if not (Types.equal_kind binder.Types.binder_kind Types.KType) then
            open_error span
              "dispatching on type variable '%s' requires kind Type, but it has kind %s"
              name
              (Types.show_kind binder.Types.binder_kind)
      | None ->
          open_error span
            "dispatched type variable '%s' is not quantified by the open function's \
             signature"
            name
    )
    layout.dispatch_vars;
  let parameter_types, _ = arrow_parts [] body0 in
  if List.length layout.value_positions <> List.length parameter_types then
    open_error span
      "the dispatch scrutinee covers %d value arguments but the signature takes %d"
      (List.length layout.value_positions)
      (List.length parameter_types);
  if layout.dispatch_positions = [] then
    open_error span
      "an open function must dispatch on at least one `type` argument in its match";
  let arity =
    List.length layout.dispatch_positions + List.length layout.value_positions
  in
  let _, constraints0, _ = peel_leading scheme in
  let premise_ids0 = premise_ids constraints0 in
  let dispatch_rep_ids =
    List.map
      (fun name ->
        let binder =
          match binder_by_name name with Some binder -> binder | None -> assert false
        in
        match type_rep_premise constraints0 premise_ids0 (Types.TBound binder) with
        | Some id when id <> 0 -> id
        | _ ->
            open_error span
              "open function signature must list an explicit `TypeRep %s` premise" name
      )
      layout.dispatch_vars
  in
  let runtime_premise_ids = List.filter (fun id -> id <> 0) premise_ids0 in
  let plans =
    List.map
      (fun (arm : Core_ast.arm) ->
        let arm =
          let stripped = strip_pattern_annotation arm.arm_pattern in
          if stripped == arm.arm_pattern then arm else { arm with arm_pattern = stripped }
        in
        let arm_binders = quantifiers ctx arm.arm_vars in
        List.iter
          (fun (binder : Types.binder) ->
            if not (Types.equal_kind binder.binder_kind Types.KType) then
              open_error arm.arm_pattern.span
                "a dispatch type pattern variable must have kind Type, but '%s' has kind \
                 %s"
                binder.binder_name
                (Types.show_kind binder.binder_kind)
          )
          arm_binders;
        let scope =
          List.map
            (fun (binder : Types.binder) -> (binder.binder_name, Types.TBound binder))
            arm_binders
        in
        let types =
          List.map
            (fun position ->
              let element = pattern_position span arity arm.arm_pattern position in
              match element.Core_ast.node with
              | Core_ast.P_type typ -> (
                  try Kind.resolve ~scope ~expected:Types.KType env.kinds typ
                  with Kind.Error diagnostic -> raise (Error diagnostic)
                )
              | Core_ast.P_wild ->
                  (* Each type-position wildcard is an independent fresh node variable. *)
                  Types.TBound (Types.fresh_binder ~name:"_" Types.KType)
              | _ ->
                  open_error element.span
                    "open dispatch requires a `type` pattern or `_` at every dispatched \
                     position"
            )
            layout.dispatch_positions
        in
        let conversion =
          try Open_dispatch.of_types types
          with Open_dispatch.Error message -> open_error span "%s" message
        in
        let values =
          List.map
            (fun position ->
              let element = pattern_position span arity arm.arm_pattern position in
              ( match element.Core_ast.node with
              | Core_ast.P_type _ ->
                  open_error element.span
                    "a type pattern may only appear at a dispatched position"
              | _ -> ()
              );
              element
            )
            layout.value_positions
        in
        (conversion, arm_binders, values, arm)
      )
      arms
  in
  let groups = ref [] in
  List.iter
    (fun (conversion, arm_binders, values, arm) ->
      let node = conversion.Open_dispatch.node in
      match
        List.find_opt
          (fun (candidate, _, _, _) -> Open_dispatch.equal_node candidate node)
          !groups
      with
      | Some _ ->
          groups :=
            List.map
              (fun (candidate, infos, clauses, first) ->
                if Open_dispatch.equal_node candidate node then
                  ( candidate,
                    infos,
                    (conversion, arm_binders, values, arm) :: clauses,
                    first
                  )
                else (candidate, infos, clauses, first)
              )
              !groups
      | None ->
          groups :=
            !groups
            @ [
                ( node,
                  conversion.Open_dispatch.infos,
                  [ (conversion, arm_binders, values, arm) ],
                  conversion.Open_dispatch.variables
                );
              ]
    )
    plans;
  if
    require_root
    && not
         (List.exists
            (fun (node, _, _, _) ->
              Open_dispatch.is_root (List.length layout.dispatch_positions) node
            )
            !groups
         )
  then
    open_error span
      "an open function's base definition must contain the all-wildcard root node %s"
      (Open_dispatch.render_node
         (Open_dispatch.root (List.length layout.dispatch_positions))
      );
  let checked_groups =
    List.map
      (fun (node, infos, clauses, _) ->
        let saved_givens = ctx.st.givens in
        Fun.protect
          ~finally:(fun () -> ctx.st.givens <- saved_givens)
          (fun () ->
            let saved_level = ctx.st.level and saved_lock = ctx.st.lock in
            ctx.st.level <- saved_level + 1;
            ctx.st.lock <- saved_level + 1;
            let group_binders, mapping, constraints, body =
              instantiate_scheme ctx scheme
            in
            let all_parameters, result = arrow_parts [] body in
            let slot_types =
              List.map (List.nth all_parameters) layout.value_param_index
            in
            let ids = premise_ids constraints in
            List.iter2
              (fun constraint_ id ->
                add_given ctx constraint_
                  (if id = 0 then Evidence.Ev_zero else Evidence.Ev_var id)
              )
              constraints ids;
            let dispatch_types =
              List.map
                (fun name ->
                  match
                    List.find_opt
                      (fun (binder : Types.binder) -> String.equal binder.binder_name name)
                      group_binders
                  with
                  | Some binder -> List.assoc binder.binder_id mapping
                  | None -> assert false
                )
                layout.dispatch_vars
            in
            List.iter
              (fun predicate ->
                match type_rep_premise constraints ids predicate with
                | Some id when id <> 0 -> ()
                | _ ->
                    open_error span
                      "internal error: dispatched type variable lost its TypeRep premise"
              )
              dispatch_types;
            let variable_count = Open_dispatch.var_count node in
            let skolems =
              Array.init variable_count (fun index ->
                  Types.skolem_from_binder ~level:ctx.st.level
                    (Types.fresh_binder ~name:(Printf.sprintf "t%d" index) Types.KType)
              )
            in
            let node_types = Open_dispatch.to_types ~vars:skolems ~infos node in
            List.iter2
              (fun dispatch node_type -> unify_at ctx ~span dispatch node_type)
              dispatch_types node_types;
            let rep_ids = Array.init variable_count (fun _ -> Evidence.fresh_var ()) in
            List.iteri
              (fun index skolem ->
                add_given ctx
                  (Types.CPred (type_rep_predicate ctx span skolem))
                  (Evidence.Ev_var rep_ids.(index))
              )
              (Array.to_list skolems);
            if slot_types = [] && List.length clauses <> 1 then
              open_error span
                "a dispatch node with no value arguments accepts exactly one clause";
            let typed_arms =
              List.rev_map
                (fun (conversion, arm_binders, values, (arm : Core_ast.arm)) ->
                  let arm_scope =
                    List.filter_map
                      (fun (binder : Types.binder) ->
                        match
                          List.assoc_opt binder.binder_id
                            conversion.Open_dispatch.variables
                        with
                        | Some index -> Some (binder.binder_name, skolems.(index))
                        | None -> None
                      )
                      arm_binders
                  in
                  let ctx_branch =
                    {
                      ctx with
                      type_scope = arm_scope @ ctx.type_scope;
                      equations = ref !(ctx.equations);
                    }
                  in
                  let rec check_values types patterns =
                    match (types, patterns) with
                    | [], [] -> ([], [])
                    | ty :: types, pattern :: patterns ->
                        let typed, bound = check_pattern_node ctx_branch pattern ty in
                        let typed_rest, bound_rest = check_values types patterns in
                        (typed :: typed_rest, bound @ bound_rest)
                    | _ -> open_error span "internal error: value slot mismatch"
                  in
                  let typed_values, bindings = check_values slot_types values in
                  let ctx_body =
                    {
                      ctx_branch with
                      locals = bindings @ ctx_branch.locals;
                      mono_local = true;
                    }
                  in
                  let body = check_expr ctx_body arm.arm_body result in
                  solve_wanted ctx ~final:false;
                  let value_type = Types.TTuple slot_types in
                  let pattern =
                    Typed_ast.at arm.arm_pattern.span value_type
                      (Typed_ast.P_tuple typed_values)
                  in
                  { Typed_ast.arm_vars = []; arm_pattern = pattern; arm_body = body }
                )
                clauses
            in
            ctx.st.level <- saved_level;
            ctx.st.lock <- saved_lock;
            {
              open_node = node;
              open_rep_ids = Array.to_list rep_ids;
              open_arms = typed_arms;
              open_value_types = slot_types;
              open_result = result;
              open_con_infos = infos;
            }
          )
      )
      !groups
  in
  ctx.st.level <- 0;
  {
    open_layout = layout;
    open_dimensions = List.length layout.dispatch_positions;
    open_dispatch_rep_ids = dispatch_rep_ids;
    open_premise_ids = runtime_premise_ids;
    open_value_param_index = layout.value_param_index;
    open_groups = checked_groups;
  }

(** Parse the pure-dispatch body of a base [open]:
    [fun p1 .. pm -> (match (type a, p1, ...) with ... : result)]. *)
let open_layout_of_value env ~span scheme value =
  let rec unwrap parameters expr =
    match expr.Core_ast.node with
    | Core_ast.E_fun (pattern, body) -> unwrap (pattern :: parameters) body
    | Core_ast.E_annot (inner, _) -> (List.rev parameters, inner)
    | _ ->
        open_error expr.Core_ast.span
          "an open function body must be a single top-level match covered by the result \
           annotation"
  in
  let parameters, match_expr = unwrap [] value in
  let scrutinee, arms =
    match match_expr.Core_ast.node with
    | Core_ast.E_match (scrutinee, arms) -> (scrutinee, arms)
    | _ ->
        open_error match_expr.Core_ast.span
          "an open function body must be exactly one match expression"
  in
  let binders, _, _ = peel_leading scheme in
  let binder_names =
    List.map (fun (binder : Types.binder) -> binder.binder_name) binders
  in
  let parameter_name (pattern : Core_ast.pattern) =
    match strip_pattern_annotation pattern with
    | { Core_ast.node = Core_ast.P_var name; _ } -> text name
    | _ ->
        open_error pattern.span
          "every open function parameter must be a plain variable bound in the dispatch \
           tuple"
  in
  let parameter_names = List.map parameter_name parameters in
  let elements =
    match scrutinee.Core_ast.node with
    | Core_ast.E_tuple elements -> elements
    | _ -> [ scrutinee ]
  in
  let dispatch_vars = ref [] and dispatch_positions = ref [] in
  let value_positions = ref [] and value_param_index = ref [] in
  List.iteri
    (fun position element ->
      match element.Core_ast.node with
      | Core_ast.E_type { Core_ast.node = Core_ast.T_var name; _ }
        when List.mem (text name) binder_names ->
          dispatch_vars := text name :: !dispatch_vars;
          dispatch_positions := position :: !dispatch_positions
      | Core_ast.E_var [ name ] when List.mem (text name) parameter_names ->
          let name = text name in
          let index =
            let rec find index = function
              | [] -> open_error element.span "internal error: unbound open parameter"
              | candidate :: rest ->
                  if String.equal candidate name then index else find (index + 1) rest
            in
            find 0 parameter_names
          in
          value_positions := position :: !value_positions;
          value_param_index := index :: !value_param_index
      | _ ->
          open_error element.span
            "the dispatch scrutinee must contain `type a` arguments and the function's \
             value parameters"
    )
    elements;
  let dispatch_vars = List.rev !dispatch_vars
  and dispatch_positions = List.rev !dispatch_positions
  and value_positions = List.rev !value_positions
  and value_param_index = List.rev !value_param_index in
  let sorted = List.sort compare value_param_index in
  let expected = List.init (List.length parameters) Fun.id in
  if sorted <> expected then
    open_error span
      "the dispatch scrutinee must bind every function parameter exactly once";
  ignore env;
  ({ dispatch_vars; dispatch_positions; value_positions; value_param_index }, arms)

let check_open env ~span ~scheme ~value =
  let layout, arms = open_layout_of_value env ~span scheme value in
  check_open_arms env ~span ~scheme ~layout ~arms ~require_root:true

let patch_layout ~dispatch_vars ~dispatch_positions ~value_count =
  let all = List.init (List.length dispatch_positions + value_count) Fun.id in
  let value_positions =
    List.filter (fun position -> not (List.mem position dispatch_positions)) all
  in
  if List.length value_positions <> value_count then
    invalid_arg "Infer.patch_layout: dispatch positions out of range";
  {
    dispatch_vars;
    dispatch_positions;
    value_positions;
    value_param_index = List.init value_count Fun.id;
  }

let check_open_patch env ~span ~scheme ~layout ~arms =
  check_open_arms env ~span ~scheme ~layout ~arms ~require_root:false
