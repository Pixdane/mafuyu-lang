(* Controlled erased-type boundary used by generated OCaml 5 code for GADT
   narrowing and Rank-N slots.  All uses are explicit, paired, and local. *)

type boxed = Obj.t

let box (x : 'a) : boxed = Obj.repr x

let unbox (x : boxed) : 'a = Obj.obj x

let cast (x : 'a) : 'b = Obj.magic x
