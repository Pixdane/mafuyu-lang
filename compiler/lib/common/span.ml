(** Source spans.

    Columns are 1-based byte columns (not code points) and offsets are 0-based byte
    offsets into the source file. This keeps spans exact for UTF-8 sources while still
    allowing a human-readable line:column. *)

type position = { line : int; column : int; offset : int } [@@deriving show, eq]
type t = { file : string; start_pos : position; end_pos : position } [@@deriving show, eq]

let position_of_lex (p : Lexing.position) =
  { line = max 1 p.pos_lnum; column = p.pos_cnum - p.pos_bol + 1; offset = p.pos_cnum }

(** [of_positions start stop] builds a span from two lexer positions, as produced by
    sedlex or hand-rolled lexers. *)
let of_positions (start_p : Lexing.position) (stop_p : Lexing.position) =
  {
    file = start_p.pos_fname;
    start_pos = position_of_lex start_p;
    end_pos = position_of_lex stop_p;
  }

let make ~file ~start_line ~start_column ~start_offset ~end_line ~end_column ~end_offset =
  {
    file;
    start_pos = { line = start_line; column = start_column; offset = start_offset };
    end_pos = { line = end_line; column = end_column; offset = end_offset };
  }

let to_lexing_position file p =
  {
    Lexing.pos_fname = file;
    pos_lnum = p.line;
    pos_bol = p.offset - (p.column - 1);
    pos_cnum = p.offset;
  }

(** The start of the span as a [Lexing.position] (byte offset in [pos_cnum], 1-based line
    in [pos_lnum], byte column encoded through [pos_bol]). *)
let start t = to_lexing_position t.file t.start_pos

(** The end of the span as a [Lexing.position]. *)
let stop t = to_lexing_position t.file t.end_pos

let start_line t = t.start_pos.line
let start_column t = t.start_pos.column
let start_offset t = t.start_pos.offset
let end_line t = t.end_pos.line
let end_column t = t.end_pos.column
let end_offset t = t.end_pos.offset
let file t = t.file

(** [merge a b] covers both spans. The result keeps the earlier start and later end; [a]'s
    file name wins when they differ. *)
let merge a b =
  let start_pos =
    if a.start_pos.offset <= b.start_pos.offset then a.start_pos else b.start_pos
  in
  let end_pos = if a.end_pos.offset >= b.end_pos.offset then a.end_pos else b.end_pos in
  { file = a.file; start_pos; end_pos }

(** [with_end a b] extends [a] to end where [b] ends (if later). *)
let with_end a b = merge a b

let is_empty t = t.start_pos.offset >= t.end_pos.offset
let to_string t = Printf.sprintf "%s:%d:%d" t.file t.start_pos.line t.start_pos.column

(** An artificial zero-width span at the beginning of [file]. Useful for errors that have
    no source location (e.g. an unreadable input file). *)
let initial file =
  let p = { line = 1; column = 1; offset = 0 } in
  { file; start_pos = p; end_pos = p }
