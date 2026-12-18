type t =
  | LUnit
  | LBool of bool
  | LNat of Z.t
  | LInt of int64
  | LFloat of float
  | LChar of Uchar.t
  | LString of string
