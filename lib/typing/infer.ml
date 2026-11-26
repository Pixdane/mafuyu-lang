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
let instantiate_use ctx ~span typ =
  let binders, constraints, body = peel_leading typ in
  let mapping =
    List.map
      (fun binder ->
        (binder.Types.binder_id, Types.fresh ~level:ctx.st.level binder.Types.binder_kind)
      )
      binders
  in
  let body = if mapping = [] then body else Types.subst mapping body in
  let constraints = List.map (Types.subst_constraint mapping) constraints in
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
        (binder.Types.binder_id, Types.fresh ~level:ctx.st.level binder.Types.binder_kind)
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
    | Types.TRow_extend (_, field, rest) ->
        go field;
        go rest
    | Types.TVar _ | Types.TBound _ | Types.TSkolem _ | Types.TCon _ | Types.TRow_empty ->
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
    | Types.TCon _ | Types.TRow_empty -> false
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
  | Types.TBound _ | Types.TSkolem _ | Types.TCon _ | Types.TRow_empty -> ty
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

let rec rename_skolems mapping ty =
  match Types.repr ty with
  | Types.TSkolem (binder, _) -> (
      match List.assoc_opt binder.Types.binder_id mapping with
      | Some replacement -> replacement
      | None -> ty
    )
  | Types.TVar _ | Types.TBound _ | Types.TCon _ | Types.TRow_empty -> ty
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

let rec occurs_skolem binder_id ty =
  match Types.repr ty with
  | Types.TSkolem (binder, _) -> binder.Types.binder_id = binder_id
  | Types.TVar _ | Types.TBound _ | Types.TCon _ | Types.TRow_empty -> false
  | Types.TApp (head, argument) ->
      occurs_skolem binder_id head || occurs_skolem binder_id argument
  | Types.TArrow (domain, codomain) ->
      occurs_skolem binder_id domain || occurs_skolem binder_id codomain
  | Types.TTuple elements -> List.exists (occurs_skolem binder_id) elements
  | Types.TForall (_, body) -> occurs_skolem binder_id body
  | Types.TQual (constraints, body) ->
      List.exists (constraint_exists (occurs_skolem binder_id)) constraints
      || occurs_skolem binder_id body
  | Types.TRow_extend (_, field, rest) ->
      occurs_skolem binder_id field || occurs_skolem binder_id rest

(** A skolem created at or above [from_level] belongs to the current branch and must not
    appear in any type that survives the branch. *)
let rec has_skolem_from from_level ty =
  match Types.repr ty with
  | Types.TSkolem (_, level) -> level >= from_level
  | Types.TVar _ | Types.TBound _ | Types.TCon _ | Types.TRow_empty -> false
  | Types.TApp (head, argument) ->
      has_skolem_from from_level head || has_skolem_from from_level argument
  | Types.TArrow (domain, codomain) ->
      has_skolem_from from_level domain || has_skolem_from from_level codomain
  | Types.TTuple elements -> List.exists (has_skolem_from from_level) elements
  | Types.TForall (_, body) -> has_skolem_from from_level body
  | Types.TQual (constraints, body) ->
      List.exists (constraint_exists (has_skolem_from from_level)) constraints
      || has_skolem_from from_level body
  | Types.TRow_extend (_, field, rest) ->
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

(** Discharge the pending proof obligations after the enclosing unification has settled. A
    non-final boundary keeps blocked goals for an outer expected type to determine; the
    final boundary reports the solver's deterministic diagnostic. *)
let solve_wanted ctx ~final =
  let pending = Solver.solve ctx.st.solver ~final (List.rev ctx.st.wanted) in
  ctx.st.wanted <- List.rev pending

(** Fixed-point settling: branch equalities may bind the metavariables that had blocked a
    goal, so the equalities must be retried before the proofs are inspected. *)
let settle ctx ~final =
  resolve_deferred ctx;
  solve_wanted ctx ~final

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
          | Some indices when List.mem id indices -> Types.fresh ~level:ctx.st.level kind
          | _ when constructor.Kind.gadt ->
              let fresh = Types.fresh_binder ~name:binder.Types.binder_name kind in
              Types.TSkolem (fresh, ctx.st.level)
          | _ -> Types.fresh ~level:ctx.st.level kind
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
  | Core_ast.P_type _ -> error pattern.span "type patterns are not part of Phase 1a"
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
      let body, slots = instantiate_use ctx ~span:expr.span scheme in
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
      let resolved = resolve_type_unchecked ctx typ in
      at (type_id_ty ctx expr.span) (Typed_ast.E_type (typ, resolved))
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
          let fresh =
            Types.fresh_binder ~name:binder.Types.binder_name binder.Types.binder_kind
          in
          (binder.Types.binder_id, Types.TSkolem (fresh, ctx.st.level))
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
  let typed_arms =
    List.map (fun arm -> check_arm ctx arm scrutinee'.Typed_ast.typ ~expected) arms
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
  let typed_arms =
    List.map
      (fun arm -> check_arm ctx arm scrutinee'.Typed_ast.typ ~expected:(Some expected))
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
      List.map
        (fun binder ->
          Types.TSkolem
            ( Types.fresh_binder ~name:binder.Types.binder_name binder.Types.binder_kind,
              ctx.st.level
            )
        )
        binders
    in
    let scope =
      List.map2 (fun binder skolem -> (binder.Types.binder_name, skolem)) binders skolems
    in
    ({ ctx with type_scope = scope @ ctx.type_scope }, scope)

and check_arm ctx (arm : Core_ast.arm) scrutinee_ty ~expected =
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
            let fresh = Types.fresh_binder ~name binder.binder_kind in
            let skolem = Types.TSkolem (fresh, ctx.st.level) in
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
  settle ctx ~final:true;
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
        settle ctx ~final:true;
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
              settle ctx_acc ~final:true;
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
      settle ctx ~final:true;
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
      settle ctx ~final:true;
      ( { pattern_scheme = build_scheme arguments; bidirectional = false },
        Typed_ast.View (partial, typed)
      )
