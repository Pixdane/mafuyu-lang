type t
(** The in-memory interface of a checked module; private definitions and opaque
    representations are absent. *)

val create :
  kinds:(string * Core_ast.visibility * Types.kind) list ->
  types:Kind.declaration list ->
  values:(string * Types.t) list ->
  patterns:(string * Infer.pattern_entry) list ->
  t

val find_kind : t -> string -> Types.kind option
val find_type : t -> string -> Kind.type_entry option
val find_value : t -> string -> Types.t option
val find_pattern : t -> string -> Infer.pattern_entry option
val find_constructor : t -> string -> Kind.constructor option
val values : t -> (string * Types.t) list
val types : t -> (string * Kind.type_entry) list
