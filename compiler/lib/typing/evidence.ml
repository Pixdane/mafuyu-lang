(** Explicit, type-directed dictionary evidence. IDs name lexical evidence bindings;
    dictionary globals live in a separate, unspellable namespace. *)

type t =
  | Ev_zero
  | Ev_var of int
  | Ev_global of (string * string)
  | Ev_super of t * int
  | Ev_instance of (string * string) * t list
  | Ev_qapply of t * t list
  | Ev_qlam of int list * t
  | Ev_row_empty
  | Ev_row_extend of Symbol.t * t * t
  | Ev_row_super of t * int
  | Ev_row_field of t * Symbol.t
  | Ev_row_rest of t * Symbol.t
  | Ev_lazy of t
  | Ev_force of t
  | Ev_typerep_con of (int * string)
  | Ev_typerep_app of t * t
  | Ev_typerep_row_type_empty
  | Ev_typerep_row_type of Symbol.t * t * t
  | Ev_typerep_row_proto_empty
  | Ev_typerep_row_proto of t * t
  | Ev_typerep_app_fun of t
  | Ev_typerep_app_arg of t
  | Ev_typerep_row_type_field of t * Symbol.t
  | Ev_typerep_row_type_rest of t * Symbol.t
  | Ev_typerep_row_proto_remove of t * t
      (** [(row, protocol)]: project the protocol element out of a protocol-row
          representation. The row is the scrutinee and the protocol is the witness. *)
  | Ev_proto_empty
  | Ev_proto_extend of t * t * t
      (** [(protocol_witness, member, rest)]: insert [member] into the ordered runtime row
          dictionary under the protocol's [TypeRep.id]. *)
  | Ev_proto_find of t * t
      (** [(protocol_witness, dictionary)]: lookup a protocol member dictionary. *)
  | Ev_proto_remove of t * t
      (** [(protocol_witness, dictionary)]: remove the protocol entry, yielding the tail
          [Impls] dictionary. *)

type slot = t option ref

let next_var = Atomic.make 0
let fresh_var () = Atomic.fetch_and_add next_var 1

let instance_key (instance : Trait_check.instance_info) =
  ( instance.origin_module,
    Printf.sprintf "@instance:%s:%d" instance.trait_name (Span.start_offset instance.span)
  )

let row_predicate_is_zero predicate =
  match Types.spine predicate with
  | Types.TCon head, [ _ ] -> Types.is_core "Coercible" head
  | Types.TCon head, [] -> Types.is_core "Persist" head
  | _ -> false

let rec is_zero_slot_constraint = function
  | Types.CLacks _ -> true
  | Types.CRowFields (predicate, _) -> row_predicate_is_zero predicate
  | Types.CPred predicate -> (
      match Types.spine predicate with
      | Types.TCon head, [ predicate; _ ] when Types.is_core "RowFields" head ->
          row_predicate_is_zero predicate
      | Types.TCon head, _ ->
          Types.is_core "Coercible" head || Types.is_core "Persist" head
      | _ -> false
    )
  | Types.CForall (_, premises, head) ->
      is_zero_slot_constraint (Types.CPred head)
      && List.for_all is_zero_slot_constraint premises

(** Reflect a ground type into the exact runtime [TypeRep] construction. Only closed
    shapes accepted by the reflection domain are produced here: nominal heads,
    applications, arrows/tuples (encoded through the shared reserved constructor
    identities), closed type rows and closed protocol rows. Protocol rows are closed by
    [Kind] before this is called, so any surviving variable is a hard internal error
    rather than a lossy pseudo-identity. *)
let rec reflect_ground typ =
  match Types.repr typ with
  | Types.TCon info -> Ev_typerep_con (Reflection.identity info)
  | Types.TApp (head, argument) ->
      Ev_typerep_app (reflect_ground head, reflect_ground argument)
  | Types.TArrow (domain, codomain) ->
      Ev_typerep_app
        ( Ev_typerep_app (Ev_typerep_con Reflection.arrow, reflect_ground domain),
          reflect_ground codomain
        )
  | Types.TTuple elements ->
      let constructor = Ev_typerep_con (Reflection.tuple (List.length elements)) in
      List.fold_left
        (fun applied element -> Ev_typerep_app (applied, reflect_ground element))
        constructor elements
  | Types.TRow_empty -> Ev_typerep_row_type_empty
  | Types.TRow_extend (label, field, rest) ->
      Ev_typerep_row_type (label, reflect_ground field, reflect_ground rest)
  | Types.TTraits_empty -> Ev_typerep_row_proto_empty
  | Types.TTraits_extend (protocol, rest) ->
      Ev_typerep_row_proto (reflect_ground protocol, reflect_ground rest)
  | Types.TVar _ | Types.TBound _ | Types.TSkolem _ | Types.TForall _ | Types.TQual _ ->
      invalid_arg "Evidence.reflect_ground: type is not ground"

(** Move only subdictionary calls whose free evidence variables are available at
    dictionary construction. The supplied capture allocates a shared once cell, never
    evaluates its expression. A method-local or quantified parameter keeps the dependent
    call in its original lexical scope. *)
let hoist_calls ~available ~capture evidence =
  let rec scoped available = function
    | Ev_zero | Ev_global _ | Ev_row_empty | Ev_typerep_con _ | Ev_typerep_row_type_empty
    | Ev_typerep_row_proto_empty | Ev_proto_empty ->
        true
    | Ev_var id -> available id
    | Ev_super (base, _)
    | Ev_row_super (base, _)
    | Ev_row_field (base, _)
    | Ev_row_rest (base, _)
    | Ev_lazy base
    | Ev_force base
    | Ev_typerep_app_fun base
    | Ev_typerep_app_arg base
    | Ev_typerep_row_type_field (base, _)
    | Ev_typerep_row_type_rest (base, _) ->
        scoped available base
    | Ev_instance (_, arguments) -> List.for_all (scoped available) arguments
    | Ev_qapply (fn, arguments) ->
        scoped available fn && List.for_all (scoped available) arguments
    | Ev_qlam (parameters, body) ->
        scoped (fun id -> List.mem id parameters || available id) body
    | Ev_row_extend (_, field, rest) -> scoped available field && scoped available rest
    | Ev_typerep_app (fn, argument) -> scoped available fn && scoped available argument
    | Ev_typerep_row_type (_, field, rest) ->
        scoped available field && scoped available rest
    | Ev_typerep_row_proto (protocol, rest) ->
        scoped available protocol && scoped available rest
    | Ev_typerep_row_proto_remove (row, protocol) ->
        scoped available row && scoped available protocol
    | Ev_proto_extend (protocol, member, rest) ->
        scoped available protocol && scoped available member && scoped available rest
    | Ev_proto_find (protocol, dictionary) | Ev_proto_remove (protocol, dictionary) ->
        scoped available protocol && scoped available dictionary
  in
  let rec rewrite = function
    | (Ev_instance _ | Ev_qapply _ | Ev_row_super _) as call when scoped available call ->
        Ev_force (Ev_var (capture call))
    | Ev_instance (key, arguments) -> Ev_instance (key, List.map rewrite arguments)
    | Ev_qapply (fn, arguments) -> Ev_qapply (rewrite fn, List.map rewrite arguments)
    | Ev_qlam (parameters, body) -> Ev_qlam (parameters, rewrite body)
    | Ev_super (base, index) -> Ev_super (rewrite base, index)
    | Ev_row_super (base, index) -> Ev_row_super (rewrite base, index)
    | Ev_row_extend (label, field, rest) ->
        Ev_row_extend (label, rewrite field, rewrite rest)
    | Ev_row_field (base, label) -> Ev_row_field (rewrite base, label)
    | Ev_row_rest (base, label) -> Ev_row_rest (rewrite base, label)
    | Ev_lazy base -> Ev_lazy (rewrite base)
    | Ev_force base -> Ev_force (rewrite base)
    | Ev_typerep_app (fn, argument) -> Ev_typerep_app (rewrite fn, rewrite argument)
    | Ev_typerep_row_type (label, field, rest) ->
        Ev_typerep_row_type (label, rewrite field, rewrite rest)
    | Ev_typerep_row_proto (protocol, rest) ->
        Ev_typerep_row_proto (rewrite protocol, rewrite rest)
    | Ev_typerep_app_fun base -> Ev_typerep_app_fun (rewrite base)
    | Ev_typerep_app_arg base -> Ev_typerep_app_arg (rewrite base)
    | Ev_typerep_row_type_field (base, label) ->
        Ev_typerep_row_type_field (rewrite base, label)
    | Ev_typerep_row_type_rest (base, label) ->
        Ev_typerep_row_type_rest (rewrite base, label)
    | Ev_typerep_row_proto_remove (row, protocol) ->
        Ev_typerep_row_proto_remove (rewrite row, rewrite protocol)
    | Ev_proto_extend (protocol, member, rest) ->
        Ev_proto_extend (rewrite protocol, rewrite member, rewrite rest)
    | Ev_proto_find (protocol, dictionary) ->
        Ev_proto_find (rewrite protocol, rewrite dictionary)
    | Ev_proto_remove (protocol, dictionary) ->
        Ev_proto_remove (rewrite protocol, rewrite dictionary)
    | ( Ev_zero | Ev_var _ | Ev_global _ | Ev_row_empty | Ev_typerep_con _
      | Ev_typerep_row_type_empty | Ev_typerep_row_proto_empty | Ev_proto_empty ) as leaf
      ->
        leaf
  in
  rewrite evidence
