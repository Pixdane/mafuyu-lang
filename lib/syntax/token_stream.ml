open Parser

type triple = token * Lexing.position * Lexing.position
type t = { raw : unit -> triple; mutable pending : triple list }

let create raw = { raw; pending = [] }

let take stream =
  match stream.pending with
  | [] -> stream.raw ()
  | token :: remaining ->
      stream.pending <- remaining;
      token

let probe stream classify =
  let consumed = ref [] in
  let read () =
    let ((token, _, _) as positioned) = take stream in
    consumed := positioned :: !consumed;
    token
  in
  let result = classify read in
  stream.pending <- List.rev_append !consumed stream.pending;
  result

(* A type declaration starts with [type Name params =]; [type] in an
   expression or pattern instead consumes one atomic type. Look through the
   declaration head to distinguish these uses without making newlines tokens. *)
let declaration_follows stream =
  probe stream (fun read ->
      let rec params () =
        match read () with
        | EQUAL -> true
        | LIDENT _ -> params ()
        | PLUS | MINUS -> (
            match read () with LIDENT _ -> params () | _ -> false
          )
        | LPAREN -> (
            let token = match read () with NOMINAL -> read () | token -> token in
            let token = match token with PLUS | MINUS -> read () | token -> token in
            match token with
            | LIDENT _ -> (
                match read () with RPAREN -> params () | COLON -> kind 0 | _ -> false
              )
            | _ -> false
          )
        | _ -> false
      and kind depth =
        match read () with
        | LPAREN -> kind (depth + 1)
        | RPAREN -> if depth = 0 then params () else kind (depth - 1)
        | UIDENT _ | LIDENT _ | DOT | ARROW -> kind depth
        | _ -> false
      in
      match read () with UIDENT _ -> params () | _ -> false
  )

(* A trait parameter and a type argument share spelling until the end of the
   prologue. Tag the keyword if a context arrow appears before the body. *)
let context_follows stream =
  probe stream (fun read ->
      let rec scan depth =
        match read () with
        | FAT_ARROW when depth = 0 -> true
        | EOF -> false
        | EQUAL | USE | PUB | BUILTIN | KIND | TYPE | ALIAS | NEWTYPE | TRAIT | IMPL
        | OPEN | EXTEND | OVERRIDE | PATTERN | VAL | LET
          when depth = 0 ->
            false
        | LPAREN | LBRACKET | LBRACE | HASH_LBRACE -> scan (depth + 1)
        | RPAREN | RBRACKET | RBRACE -> depth > 0 && scan (depth - 1)
        | _ -> scan depth
      in
      scan 0
  )

let next_is_upper stream =
  let ((token, _, _) as positioned) = take stream in
  stream.pending <- positioned :: stream.pending;
  match token with UIDENT _ -> true | _ -> false

let next stream =
  match take stream with
  | TYPE, start_pos, end_pos when declaration_follows stream ->
      (TYPE_DECL, start_pos, end_pos)
  | DOT, start_pos, end_pos when next_is_upper stream -> (DOT_UPPER, start_pos, end_pos)
  | TRAIT, start_pos, end_pos when context_follows stream ->
      (TRAIT_CONTEXT, start_pos, end_pos)
  | IMPL, start_pos, end_pos when context_follows stream ->
      (IMPL_CONTEXT, start_pos, end_pos)
  | positioned -> positioned

let lexbuf_feed stream lexbuf =
  let token, start_pos, end_pos = next stream in
  lexbuf.Lexing.lex_start_p <- start_pos;
  lexbuf.Lexing.lex_curr_p <- end_pos;
  token
