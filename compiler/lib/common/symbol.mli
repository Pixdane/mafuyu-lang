type namespace = Ns_def | Ns_local | Ns_ctor of t | Ns_type_var

and t = private {
  id : int;
  orig_name : string;
  module_path : string list;
  hygiene_scope : int;
  ns : namespace;
}

val fresh : ?hygiene_scope:int -> module_path:string list -> ns:namespace -> string -> t
val compare : t -> t -> int
val equal : t -> t -> bool
val qualified : t -> string

module Map : Map.S with type key = t
module Set : Set.S with type elt = t
