type t

val of_dependencies : (Symbol.t * Symbol.Set.t) list -> t
val dependencies : t -> Symbol.t -> Symbol.Set.t

(** Local strongly connected components, with dependencies before callers. *)
val sccs : t -> Symbol.t list list

(** Topological order of the supplied vertices, or a closed cycle. Edges to
    vertices outside the supplied graph do not affect its order. *)
val topological : compare:('a -> 'a -> int) -> ('a * 'a list) list -> ('a list, 'a list) result
