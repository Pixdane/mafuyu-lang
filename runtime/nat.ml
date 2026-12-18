(* Non-negative arbitrary-precision natural numbers (Mafuyu Nat). *)

type t = Z.t

let zero = Z.zero

let succ n = Z.succ n

let to_z z = z

let of_z_opt z = if Z.sign z < 0 then None else Some z

let of_int_opt n = if n < 0 then None else Some (Z.of_int n)

let of_int n =
  match of_int_opt n with
  | Some z -> z
  | None -> invalid_arg "Nat.of_int: negative integer"

let is_decimal s =
  let len = String.length s in
  if len = 0 then false
  else
    let rec loop i =
      if i >= len then true
      else
        let c = String.unsafe_get s i in
        if c >= '0' && c <= '9' then loop (i + 1) else false
    in
    loop 0

let of_string s =
  if is_decimal s then Z.of_string s
  else invalid_arg "Nat.of_string: expected a non-negative decimal integer"

let to_string = Z.to_string

let add a b = Z.add a b

let sub_sat a b =
  let r = Z.sub a b in
  if Z.sign r < 0 then Z.zero else r

let mul a b = Z.mul a b

let div_opt a b = if Z.equal b Z.zero then None else Some (Z.div a b)

let mod_opt a b = if Z.equal b Z.zero then None else Some (Z.rem a b)

let eq = Z.equal

let lt = Z.lt

let le = Z.leq

let compare = Z.compare

let to_int_opt z = if Z.fits_int z then Some (Z.to_int z) else None

let to_int z =
  match to_int_opt z with
  | Some i -> i
  | None -> invalid_arg "Nat.to_int: integer out of range"
