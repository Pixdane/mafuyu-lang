(** Canonical compiler identities for reflection. Structural arrows and tuples have
    reserved stamps; all declared constructors keep their positive nominal stamp. *)

let arrow = (min_int, "->")
let tuple arity = (-1 - arity, "Tuple" ^ string_of_int arity)

let identity (info : Types.tcon_info) =
  if Types.is_core "->" info then arrow else (info.stamp, info.name)

let closed_builtin (info : Types.tcon_info) =
  String.equal info.origin_module "Core"
  &&
  match info.name with
  | "TypeRep" | "Coercible" | "Persist" | "Impls" | "RowFields" -> true
  | _ -> false

let rec admissible typ =
  match Types.repr typ with
  | Types.TForall _ | Types.TQual _ -> false
  | Types.TCon info -> not (closed_builtin info)
  | Types.TVar _ | Types.TSkolem _ | Types.TBound _ | Types.TRow_empty
  | Types.TTraits_empty ->
      true
  | Types.TApp (left, right)
  | Types.TArrow (left, right)
  | Types.TRow_extend (_, left, right)
  | Types.TTraits_extend (left, right) ->
      admissible left && admissible right
  | Types.TTuple members -> List.for_all admissible members

let in_domain typ = Types.kind_of typ <> Types.KConstraint && admissible typ

let rec is_ground typ =
  match Types.repr typ with
  | Types.TVar _ | Types.TSkolem _ | Types.TBound _ | Types.TForall _ | Types.TQual _ ->
      false
  | Types.TCon _ | Types.TRow_empty | Types.TTraits_empty -> true
  | Types.TApp (left, right)
  | Types.TArrow (left, right)
  | Types.TRow_extend (_, left, right)
  | Types.TTraits_extend (left, right) ->
      is_ground left && is_ground right
  | Types.TTuple members -> List.for_all is_ground members
