type t
(** A checked module's in-memory interface. Private names and opaque representations are
    absent from public lookup. *)

val create :
  kinds:(string * Core_ast.visibility * Types.kind) list ->
  types:Kind.declaration list ->
  values:(string * Types.t) list ->
  patterns:(string * Infer.pattern_entry) list ->
  traits:Trait_check.trait_info list ->
  instances:Trait_check.instance_info list ->
  t

val find_kind : t -> string -> Types.kind option
val find_type : t -> string -> Kind.type_entry option
val find_value : t -> string -> Types.t option

val find_value_target : t -> string -> (Types.t * string) option
(** The public scheme and its runtime binding name (which may be a method selector). *)

val method_key : Trait_check.trait_info -> int -> string
val find_trait_method : Trait_check.trait_info -> string -> (Types.t * string) option

val unqualified_methods :
  Trait_check.trait_info list -> (Types.t * string) Map.Make(String).t

val find_pattern : t -> string -> Infer.pattern_entry option
val find_constructor : t -> string -> Kind.constructor option
val values : t -> (string * Types.t) list
val types : t -> (string * Kind.type_entry) list

val persistence_nominals : t -> Kind.nominal list
(** Stamped metadata for structural persistence only. No additional names are exported,
    and opaque payloads are absent even here. *)

val traits : t -> Trait_check.trait_info list
val instances : t -> Trait_check.instance_info list
