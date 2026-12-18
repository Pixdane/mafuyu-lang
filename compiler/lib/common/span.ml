type t = { start_pos : Lexing.position; end_pos : Lexing.position }

let make start_pos end_pos = { start_pos; end_pos }
let dummy = make Lexing.dummy_pos Lexing.dummy_pos
let join first last = make first.start_pos last.end_pos

let pp formatter { start_pos; end_pos } =
  let column p = p.Lexing.pos_cnum - p.pos_bol + 1 in
  Format.fprintf formatter "%s:%d:%d-%d:%d" start_pos.pos_fname start_pos.pos_lnum
    (column start_pos) end_pos.pos_lnum (column end_pos)
