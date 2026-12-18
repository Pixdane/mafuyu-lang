(* Mutable local arrays backing MutArray s a.  Physically these are native
   OCaml arrays, which preserves the unboxed Float array representation. *)

type 'a t = 'a array

let empty () : 'a t = [||]

let make (n : Nat.t) (v : 'a) : 'a t =
  match Nat.to_int_opt n with
  | Some i -> Array.make i v
  | None -> invalid_arg "MutArray.make: length out of range"

let thaw (a : 'a array) : 'a t = Array.copy a

let length (a : 'a t) : Nat.t = Nat.of_int (Array.length a)

let index (a : 'a t) (i : Nat.t) : int option =
  match Nat.to_int_opt i with
  | Some j when j >= 0 && j < Array.length a -> Some j
  | _ -> None

let get_cps (none : 'r) (some : 'a -> 'r) (a : 'a t) (i : Nat.t) : 'r =
  match index a i with
  | Some j -> some (Array.get a j)
  | None -> none

let set (a : 'a t) (i : Nat.t) (v : 'a) : bool =
  match index a i with
  | Some j ->
      Array.set a j v;
      true
  | None -> false

let blit (src : 'a t) (src_off : Nat.t) (dst : 'a t) (dst_off : Nat.t)
    (len : Nat.t) : bool =
  match
    ( Nat.to_int_opt src_off,
      Nat.to_int_opt dst_off,
      Nat.to_int_opt len )
  with
  | Some s, Some d, Some l ->
      let slen = Array.length src in
      let dlen = Array.length dst in
      if s < 0 || d < 0 || l < 0 then false
      else if s > slen || l > slen - s then false
      else if d > dlen || l > dlen - d then false
      else (
        Array.blit src s dst d l;
        true)
  | _ -> false

let freeze_slice (a : 'a t) (off : Nat.t) (len : Nat.t) : 'a array =
  match (Nat.to_int_opt off, Nat.to_int_opt len) with
  | Some o, Some l when o >= 0 && l >= 0 && o <= Array.length a
                        && l <= Array.length a - o ->
      if o = 0 && l = Array.length a then a else Array.sub a o l
  | _ -> invalid_arg "MutArray.freeze_slice: slice out of bounds"
