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

(** Move only subdictionary calls whose free evidence variables are available at
    dictionary construction. The supplied capture allocates a shared once cell, never
    evaluates its expression. A method-local or quantified parameter keeps the dependent
    call in its original lexical scope. *)
let hoist_calls ~available ~capture evidence =
  let rec scoped available = function
    | Ev_zero | Ev_global _ | Ev_row_empty -> true
    | Ev_var id -> available id
    | Ev_super (base, _)
    | Ev_row_super (base, _)
    | Ev_row_field (base, _)
    | Ev_row_rest (base, _)
    | Ev_lazy base
    | Ev_force base ->
        scoped available base
    | Ev_instance (_, arguments) -> List.for_all (scoped available) arguments
    | Ev_qapply (fn, arguments) ->
        scoped available fn && List.for_all (scoped available) arguments
    | Ev_qlam (parameters, body) ->
        scoped (fun id -> List.mem id parameters || available id) body
    | Ev_row_extend (_, field, rest) -> scoped available field && scoped available rest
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
    | (Ev_zero | Ev_var _ | Ev_global _ | Ev_row_empty) as leaf -> leaf
  in
  rewrite evidence
