type t
(** A checked module's in-memory interface. Private names and opaque representations are
    absent from public lookup. *)

type open_decl = {
  open_decl_name : string;
  open_decl_span : Span.t;
  open_decl_visibility : Core_ast.visibility;
  open_decl_scheme : Types.t;
  open_decl_layout : Infer.open_layout;
  open_decl_nodes : Open_dispatch.type_pat list list;
}

type open_patch_kind = Extend | Override

type open_patch = {
  patch_owner : string;
  patch_name : string;
  patch_kind : open_patch_kind;
  patch_nodes : Open_dispatch.type_pat list list;
}

val create :
  kinds:(string * Core_ast.visibility * Types.kind) list ->
  types:Kind.declaration list ->
  values:(string * Types.t) list ->
  patterns:(string * Infer.pattern_entry) list ->
  traits:Trait_check.trait_info list ->
  instances:Trait_check.instance_info list ->
  open_fns:open_decl list ->
  open_patches:open_patch list ->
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

val open_fns : t -> open_decl list
val open_patches : t -> open_patch list
val find_open : t -> string -> open_decl option
val traits : t -> Trait_check.trait_info list
val instances : t -> Trait_check.instance_info list
