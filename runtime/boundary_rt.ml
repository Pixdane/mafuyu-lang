(* Zero-allocation local non-local exits for Boundary.run / Boundary.break. *)

let next_id_key : int ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref 0)

let fresh_id () : int =
  let cell = Domain.DLS.get next_id_key in
  let id = !cell in
  cell := id + 1;
  id

type 'a t = { id : int }

let create () : 'a t = { id = fresh_id () }

exception Boundary_break of int * Obj.t

let break (b : 'a t) (v : 'a) : 'b =
  raise_notrace (Boundary_break (b.id, Obj.repr v))

let run (body : 'a t -> 'a) : 'a =
  let b = create () in
  try body b with Boundary_break (id, v) when id = b.id -> Obj.obj v
