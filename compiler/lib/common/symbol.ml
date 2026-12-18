type namespace = Ns_def | Ns_local | Ns_ctor of t | Ns_type_var

and t = {
  id : int;
  orig_name : string;
  module_path : string list;
  hygiene_scope : int;
  ns : namespace;
}

let next = Atomic.make 0

let fresh ?(hygiene_scope = 0) ~module_path ~ns orig_name =
  { id = Atomic.fetch_and_add next 1; orig_name; module_path; hygiene_scope; ns }

let compare a b = Int.compare a.id b.id
let equal a b = a.id = b.id
let qualified s = String.concat "." (s.module_path @ [ s.orig_name ])

module Ordered = struct
  type nonrec t = t

  let compare = compare
end

module Map = Map.Make (Ordered)
module Set = Set.Make (Ordered)
