(** Sedlex-based UTF-8 lexer for the Mafuyu surface syntax.

    All positions are byte based: [pos_cnum] is a 0-based byte offset and [pos_bol] the
    byte offset of the current line, so [Span.of_positions] yields 1-based byte columns.

    Strings are decoded with OCaml-style escapes (including decimal [\ddd], [\xHH],
    [\oNNN] and [\u{...}]); the payload is the decoded byte string so that the printer can
    re-escape exactly what was written. *)

open Parser

type t = {
  source : string;
  lexbuf : Sedlexing.lexbuf;
  mutable last_start : Lexing.position;
  mutable last_end : Lexing.position;
}

exception Error of Diagnostic.t

let create ~filename source =
  let lexbuf = Sedlexing.Utf8.from_string source in
  Sedlexing.set_filename lexbuf filename;
  let initial =
    { Lexing.pos_fname = filename; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }
  in
  { source; lexbuf; last_start = initial; last_end = initial }

let error t span fmt =
  Printf.ksprintf
    (fun message ->
      raise
        (Error
           (Diagnostic.make Diagnostic.Lex span message |> Diagnostic.with_source t.source)
        )
    )
    fmt

let lexeme_suffix t drop =
  let start, stop = Sedlexing.bytes_loc t.lexbuf in
  let start = start + drop in
  String.sub t.source start (stop - start)

let span_of_current t =
  let start_p, stop_p = Sedlexing.lexing_bytes_positions t.lexbuf in
  Span.of_positions start_p stop_p

let finish t token =
  let start_p, stop_p = Sedlexing.lexing_bytes_positions t.lexbuf in
  t.last_start <- start_p;
  t.last_end <- stop_p;
  token

let bytes_of_lexeme t = lexeme_suffix t 0

let keyword = function
  | "use" -> USE
  | "pub" -> PUB
  | "opaque" -> OPAQUE
  | "builtin" -> BUILTIN
  | "kind" -> KIND
  | "type" -> TYPE
  | "alias" -> ALIAS
  | "newtype" -> NEWTYPE
  | "trait" -> TRAIT
  | "impl" -> IMPL
  | "open" -> OPEN
  | "extend" -> EXTEND
  | "override" -> OVERRIDE
  | "pattern" -> PATTERN
  | "val" -> VAL
  | "let" -> LET
  | "rec" -> REC
  | "and" -> AND
  | "deriving" -> DERIVING
  | "forall" -> FORALL
  | "in" -> IN
  | "nominal" -> NOMINAL
  | "fun" -> FUN
  | "if" -> IF
  | "then" -> THEN
  | "else" -> ELSE
  | "match" -> MATCH
  | "with" -> WITH
  | "view" -> VIEW
  | "true" -> TRUE
  | "false" -> FALSE
  | "_" -> UNDERSCORE
  | name -> LIDENT name

let hex_value = function
  | '0' .. '9' as c -> Some (Char.code c - Char.code '0')
  | 'a' .. 'f' as c -> Some (10 + Char.code c - Char.code 'a')
  | 'A' .. 'F' as c -> Some (10 + Char.code c - Char.code 'A')
  | _ -> None

let decode_string t span raw =
  let length = String.length raw in
  let limit =
    length - 1
    (* exclusive bound of the closing quote *)
  in
  let buffer = Buffer.create (max 0 (length - 2)) in
  let add_byte byte =
    if byte < 0 || byte > 255 then error t span "escape sequence out of byte range";
    Buffer.add_char buffer (Char.chr byte)
  in
  let add_uchar value =
    if value < 0 || value > 0x10ffff || (value >= 0xd800 && value <= 0xdfff) then
      error t span "escape sequence is not a valid Unicode scalar value";
    Buffer.add_utf_8_uchar buffer (Uchar.of_int value)
  in
  let read_digits ~base ~max_digits ~what from =
    let value = ref 0 in
    let count = ref 0 in
    let i = ref from in
    let continue = ref true in
    while !continue && !i < limit && !count < max_digits do
      match hex_value raw.[!i] with
      | Some digit when digit < base ->
          value := (!value * base) + digit;
          incr count;
          incr i
      | _ -> continue := false
    done;
    if !count = 0 then error t span "empty %s escape sequence" what;
    (!i, !value)
  in
  let rec loop i =
    if i >= limit then Buffer.contents buffer
    else if raw.[i] <> '\\' then (
      Buffer.add_char buffer raw.[i];
      loop (i + 1)
    )
    else escape (i + 1)
  and escape i =
    if i >= limit then error t span "unterminated escape sequence";
    match raw.[i] with
    | '\\' ->
        Buffer.add_char buffer '\\';
        loop (i + 1)
    | '"' ->
        Buffer.add_char buffer '"';
        loop (i + 1)
    | '\'' ->
        Buffer.add_char buffer '\'';
        loop (i + 1)
    | 'n' ->
        Buffer.add_char buffer '\n';
        loop (i + 1)
    | 't' ->
        Buffer.add_char buffer '\t';
        loop (i + 1)
    | 'r' ->
        Buffer.add_char buffer '\r';
        loop (i + 1)
    | 'b' ->
        Buffer.add_char buffer '\b';
        loop (i + 1)
    | ' ' ->
        Buffer.add_char buffer ' ';
        loop (i + 1)
    | 'x' ->
        let next, value =
          read_digits ~base:16 ~max_digits:2 ~what:"hexadecimal" (i + 1)
        in
        add_byte value;
        loop next
    | 'o' ->
        let next, value = read_digits ~base:8 ~max_digits:3 ~what:"octal" (i + 1) in
        add_byte value;
        loop next
    | '0' .. '9' ->
        let next, value = read_digits ~base:10 ~max_digits:3 ~what:"decimal" i in
        add_byte value;
        loop next
    | 'u' when i + 1 < limit && raw.[i + 1] = '{' ->
        let j = ref (i + 2) in
        let value = ref 0 in
        let count = ref 0 in
        while !j < limit && raw.[!j] <> '}' do
          ( match hex_value raw.[!j] with
          | Some digit ->
              value := (!value * 16) + digit;
              incr count
          | None -> error t span "invalid Unicode escape sequence"
          );
          incr j
        done;
        if !j >= limit then error t span "unterminated Unicode escape sequence";
        if !count = 0 || !count > 6 then error t span "invalid Unicode escape sequence";
        add_uchar !value;
        loop (!j + 1)
    | '\n' ->
        (* OCaml-style line continuation: skip the newline and following
         indentation. *)
        let j = ref (i + 1) in
        while !j < limit && (raw.[!j] = ' ' || raw.[!j] = '\t') do
          incr j
        done;
        loop !j
    | _ -> error t span "invalid escape sequence in string literal"
  in
  loop 1

let rec block_comment t start_p depth =
  let lexbuf = t.lexbuf in
  match%sedlex lexbuf with
  | "(*" -> block_comment t start_p (depth + 1)
  | "*)" -> if depth > 1 then block_comment t start_p (depth - 1)
  | eof ->
      let _, stop_p = Sedlexing.lexing_bytes_positions lexbuf in
      error t (Span.of_positions start_p stop_p) "unterminated block comment"
  | any -> block_comment t start_p depth
  | _ -> assert false

let rec token t =
  let lexbuf = t.lexbuf in
  match%sedlex lexbuf with
  (* Whitespace and comments. *)
  | Plus (Chars " \t\r\n") -> token t
  | "//", Star (Compl ('\n' | '\r')) -> token t
  | "(*" ->
      let start_p, _ = Sedlexing.lexing_bytes_positions lexbuf in
      block_comment t start_p 1;
      token t
  (* Composite tokens that must beat their prefixes. *)
  | "view?" -> finish t VIEW_OPT
  | "#{" -> finish t HASH_LBRACE
  | '-', '`', 'A' .. 'Z', Star ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'') ->
      finish t (PEEL_TAG (lexeme_suffix t 2))
  | '+', '`', 'A' .. 'Z', Star ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'') ->
      finish t (INJECT_TAG (lexeme_suffix t 2))
  | '`', 'A' .. 'Z', Star ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'') ->
      finish t (POLY_TAG (lexeme_suffix t 1))
  (* Literals. *)
  | '0' .. '9', Star ('0' .. '9' | '_'), '.', '0' .. '9', Star ('0' .. '9' | '_') ->
      finish t (FLOAT (bytes_of_lexeme t))
  | '0' .. '9', Star ('0' .. '9' | '_') -> finish t (INT (bytes_of_lexeme t))
  | '"', Star (Compl ('"' | '\\') | '\\', any), '"' ->
      let span = span_of_current t in
      finish t (STRING (decode_string t span (bytes_of_lexeme t)))
  | '"' -> error t (span_of_current t) "unterminated string literal"
  (* Identifiers and keywords. *)
  | ('a' .. 'z' | '_'), Star ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'') ->
      finish t (keyword (bytes_of_lexeme t))
  | 'A' .. 'Z', Star ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'') ->
      finish t (UIDENT (bytes_of_lexeme t))
  (* Multi-character operators and punctuation. *)
  | "->" -> finish t ARROW
  | "=>" -> finish t FAT_ARROW
  | "==" -> finish t EQEQ
  | "!=" -> finish t NEQ
  | "<=" -> finish t LE
  | ">=" -> finish t GE
  | ".." -> finish t DOTDOT
  (* Unicode aliases (Lean-style). *)
  | 0x2200 -> finish t FORALL (* ∀ *)
  | 0x2208 -> finish t IN (* ∈ *)
  | 0x2192 -> finish t ARROW (* → *)
  | 0x21d2 -> finish t FAT_ARROW (* ⇒ *)
  | 0x2216 -> finish t BACKSLASH (* ∖ *)
  | 0x3bb -> finish t FUN (* λ *)
  (* Single-character punctuation and operators. *)
  | '(' -> finish t LPAREN
  | ')' -> finish t RPAREN
  | '{' -> finish t LBRACE
  | '}' -> finish t RBRACE
  | '[' -> finish t LBRACKET
  | ']' -> finish t RBRACKET
  | ',' -> finish t COMMA
  | ';' -> finish t SEMI
  | ':' -> finish t COLON
  | '|' -> finish t PIPE
  | '=' -> finish t EQUAL
  | '\\' -> finish t BACKSLASH
  | '+' -> finish t PLUS
  | '-' -> finish t MINUS
  | '*' -> finish t STAR
  | '/' -> finish t SLASH
  | '<' -> finish t LT
  | '>' -> finish t GT
  | '.' -> finish t DOT
  | eof -> finish t EOF
  | any ->
      let raw = bytes_of_lexeme t in
      error t (span_of_current t) "unexpected character %S" raw
  | _ -> assert false

let next t =
  try
    let token = token t in
    (token, t.last_start, t.last_end)
  with Sedlexing.MalFormed ->
    let position = Sedlexing.lexing_bytes_position_curr t.lexbuf in
    let span = Span.of_positions position position in
    raise
      (Error
         (Diagnostic.make Diagnostic.Lex span "malformed UTF-8 sequence"
         |> Diagnostic.with_source t.source
         )
      )
