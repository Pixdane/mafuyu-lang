(* Sedlex-based UTF-8 lexer for Mafuyu v2.

   Two-stage pipeline (01 sections 1.1-1.4):
   - Stage 1 [scan_raw]: raw token stream with exact spans, unicode synonyms,
     tight-dot / tight-prefix-star disambiguation, quasiquotes and comments.
   - Stage 2 [apply_layout] and contextual post-passes: deterministic layout
     delimiters, declaration classification, contextual soft keywords and ZERO_KW. *)

type mode = Normal | Code_quote | Quasi_interp of string | Splice of int

type state = {
  lexbuf : Sedlexing.lexbuf;
  source : Uchar.t array;
  line_starts : int array;
  filename : string;
  mutable modes : mode list;
  mutable prev_end : int option;
  mutable prev_atom : bool;
  mutable last_span : Span.t;
  mutable at_line_start : bool;
}

let uchar_int c = Uchar.to_int c
let is_digit c = c >= Char.code '0' && c <= Char.code '9'
let is_lower_start c =
  (c >= Char.code 'a' && c <= Char.code 'z') || c = Char.code '_'
let is_upper_start c = c >= Char.code 'A' && c <= Char.code 'Z'
let is_ident_continue c =
  is_digit c
  || (c >= Char.code 'a' && c <= Char.code 'z')
  || (c >= Char.code 'A' && c <= Char.code 'Z')
  || c = Char.code '_' || c = Char.code '\''
let is_upper_continue c =
  is_digit c
  || (c >= Char.code 'a' && c <= Char.code 'z')
  || (c >= Char.code 'A' && c <= Char.code 'Z')
  || c = Char.code '_'

let compute_line_starts source =
  let starts = ref [ 0 ] in
  Array.iteri
    (fun i u -> if uchar_int u = 10 then starts := (i + 1) :: !starts)
    source;
  Array.of_list (List.rev !starts)

let find_line starts idx =
  let lo = ref 0 in
  let hi = ref (Array.length starts - 1) in
  while !lo < !hi do
    let mid = (!lo + !hi + 1) / 2 in
    if starts.(mid) <= idx then lo := mid else hi := mid - 1
  done;
  !lo

let position_at st idx =
  let line = find_line st.line_starts idx in
  {
    Lexing.pos_fname = st.filename;
    pos_lnum = line + 1;
    pos_bol = st.line_starts.(line);
    pos_cnum = idx;
  }

let span_of_indices st a b = Span.make (position_at st a) (position_at st b)

let current_index st = (Sedlexing.lexing_position_curr st.lexbuf).Lexing.pos_cnum
let start_index st = (Sedlexing.lexing_position_start st.lexbuf).Lexing.pos_cnum
let current_pos st = position_at st (current_index st)

let raise_lex st start_idx message =
  let stop = max (start_idx + 1) (current_index st) in
  Diagnostic.raise_error Diagnostic.Lexer (span_of_indices st start_idx stop) message

let is_closing_atom = function
  | Parser.LIDENT _ | Parser.UIDENT _ | Parser.INT _ | Parser.FLOAT _
  | Parser.CHAR _ | Parser.STRING _ | Parser.HOLE _ | Parser.UNDERSCORE
  | Parser.RPAREN | Parser.RBRACK | Parser.RBRACE | Parser.CODE_QUOTE_CLOSE
  | Parser.QQ_CLOSE | Parser.QUASI_RAW _ | Parser.DOT_LIDENT _
  | Parser.DOT_UIDENT _ | Parser.DOT_INT _ ->
      true
  | _ -> false

let emit_from st start_idx tok =
  let stop = current_index st in
  let span = span_of_indices st start_idx stop in
  st.last_span <- span;
  st.prev_end <- Some stop;
  st.prev_atom <- is_closing_atom tok;
  st.at_line_start <- false;
  tok

let emit st tok = emit_from st (start_index st) tok

let rec skip_block_comment st start_idx depth previous =
  match Sedlexing.next st.lexbuf with
  | None ->
      Diagnostic.raise_error Diagnostic.Lexer (span_of_indices st start_idx (current_index st))
        "unterminated block comment"
  | Some c ->
      let ci = uchar_int c in
      if previous = Some (Char.code '/') && ci = Char.code '*' then
        skip_block_comment st start_idx (depth + 1) None
      else if previous = Some (Char.code '*') && ci = Char.code '/' then
        if depth = 1 then () else skip_block_comment st start_idx (depth - 1) None
      else skip_block_comment st start_idx depth (Some ci)

let consume_while st predicate =
  let start = current_index st in
  let len = Array.length st.source in
  let i = ref start in
  while !i < len && predicate st.source.(!i) do
    incr i
  done;
  for _ = start to !i - 1 do
    ignore (Sedlexing.next st.lexbuf)
  done;
  !i - start

let slice st first last =
  if last <= first then ""
  else
    let buffer = Buffer.create (last - first) in
    for i = first to last - 1 do
      Buffer.add_utf_8_uchar buffer st.source.(i)
    done;
    Buffer.contents buffer

let hex_value c =
  let c = uchar_int c in
  if c >= Char.code '0' && c <= Char.code '9' then Some (c - Char.code '0')
  else if c >= Char.code 'a' && c <= Char.code 'f' then
    Some (c - Char.code 'a' + 10)
  else if c >= Char.code 'A' && c <= Char.code 'F' then
    Some (c - Char.code 'A' + 10)
  else None

let decode_escapes st start_idx (chars : Uchar.t array) ~what =
  let buffer = Buffer.create (Array.length chars) in
  let n = Array.length chars in
  let i = ref 0 in
  let fail message =
    Diagnostic.raise_error Diagnostic.Lexer (span_of_indices st start_idx (current_index st))
      (what ^ ": " ^ message)
  in
  let add c =
    try Buffer.add_utf_8_uchar buffer (Uchar.of_int c)
    with Invalid_argument _ -> fail "invalid Unicode scalar value"
  in
  let read_hex count =
    if !i + count > n then fail "truncated hexadecimal escape";
    let value = ref 0 in
    for _ = 1 to count do
      match hex_value chars.(!i) with
      | Some digit ->
          value := (!value * 16) + digit;
          incr i
      | None -> fail "invalid hexadecimal digit"
    done;
    !value
  in
  while !i < n do
    let c = uchar_int chars.(!i) in
    incr i;
    if c = Char.code '\\' then begin
      if !i >= n then fail "trailing backslash";
      let e = uchar_int chars.(!i) in
      incr i;
      match e with
      | 110 (* n *) -> Buffer.add_char buffer '\n'
      | 116 (* t *) -> Buffer.add_char buffer '\t'
      | 114 (* r *) -> Buffer.add_char buffer '\r'
      | 98 (* b *) -> Buffer.add_char buffer '\b'
      | 102 (* f *) -> Buffer.add_char buffer '\012'
      | 48 (* 0 *) -> Buffer.add_char buffer '\000'
      | 92 (* backslash *) -> Buffer.add_char buffer '\\'
      | 34 (* quote *) -> Buffer.add_char buffer '"'
      | 39 (* apostrophe *) -> Buffer.add_char buffer '\''
      | 10 (* newline continuation *) -> ()
      | 120 (* x *) -> add (read_hex 2)
      | 117 (* u *) ->
          if !i < n && uchar_int chars.(!i) = Char.code '{' then begin
            incr i;
            let value = ref 0 in
            let digits = ref 0 in
            while !i < n && uchar_int chars.(!i) <> Char.code '}' do
              (match hex_value chars.(!i) with
              | Some digit ->
                  value := (!value * 16) + digit;
                  incr digits
              | None -> fail "invalid hexadecimal digit in \\u{...}");
              incr i
            done;
            if !i >= n then fail "unterminated \\u{...} escape";
            incr i;
            if !digits = 0 then fail "empty \\u{...} escape";
            add !value
          end
          else add (read_hex 4)
      | other -> fail (Printf.sprintf "unknown escape \\U+%04X" other)
    end
    else add c
  done;
  Buffer.contents buffer

let codepoints_of_utf8 s =
  let lexbuf = Sedlexing.Utf8.from_string s in
  let rec loop acc =
    match Sedlexing.next lexbuf with
    | None -> List.rev acc
    | Some u -> loop (u :: acc)
  in
  loop []

let codepoints_of_string source =
  let lexbuf = Sedlexing.Utf8.from_string source in
  let out = ref [] in
  let rec loop () =
    match Sedlexing.next lexbuf with
    | None -> ()
    | Some u ->
        out := u :: !out;
        loop ()
  in
  loop ();
  Array.of_list (List.rev !out)

let make_string st start_idx lexbuf =
  let chars = Sedlexing.lexeme lexbuf in
  let body = Array.sub chars 1 (Array.length chars - 2) in
  Parser.STRING (decode_escapes st start_idx body ~what:"string")

let make_char st start_idx lexbuf =
  let chars = Sedlexing.lexeme lexbuf in
  let body = Array.sub chars 1 (Array.length chars - 2) in
  let decoded = decode_escapes st start_idx body ~what:"character" in
  match codepoints_of_utf8 decoded with
  | [ u ] -> Parser.CHAR u
  | _ ->
      Diagnostic.raise_error Diagnostic.Lexer
        (span_of_indices st start_idx (current_index st))
        "character literal must contain exactly one Unicode scalar value"

let keyword = function
  | "import" -> Some Parser.IMPORT
  | "extern" -> Some Parser.EXTERN
  | "impl" -> Some Parser.IMPL
  | "let" -> Some Parser.LET
  | "rec" -> Some Parser.REC
  | "if" -> Some Parser.IF
  | "then" -> Some Parser.THEN
  | "else" -> Some Parser.ELSE
  | "match" -> Some Parser.MATCH
  | "handle" -> Some Parser.HANDLE
  | "forall" -> Some Parser.FORALL
  | _ -> None

let quasi_close_at st i pipes =
  let len = Array.length st.source in
  if i + pipes >= len then false
  else begin
    let ok = ref true in
    for k = 0 to pipes - 1 do
      if uchar_int st.source.(i + k) <> Char.code '|' then ok := false
    done;
    !ok && uchar_int st.source.(i + pipes) = Char.code ']'
  end

let scan_quasi_raw st start_idx ~tag ~pipes =
  let len = Array.length st.source in
  let content_start = current_index st in
  let i = ref content_start in
  let found = ref false in
  while (not !found) && !i < len do
    if quasi_close_at st !i pipes then found := true else incr i
  done;
  if not !found then raise_lex st start_idx "unterminated quasiquote";
  for _ = content_start to !i + pipes do
    ignore (Sedlexing.next st.lexbuf)
  done;
  let content = slice st content_start !i in
  emit_from st start_idx (Parser.QUASI_RAW (tag, content))

let rec read_raw_modes st =
  let start_idx = current_index st in
  match st.modes with
    | Code_quote :: _ ->
        if current_index st >= Array.length st.source then
          raise_lex st start_idx "unterminated code quote"
        else if quasi_close_at st (current_index st) 1 then begin
          let tok_start = current_index st in
          ignore (Sedlexing.next st.lexbuf);
          ignore (Sedlexing.next st.lexbuf);
          st.modes <- List.tl st.modes;
          emit_from st tok_start Parser.CODE_QUOTE_CLOSE
        end
        else normal_token st
    | Quasi_interp _ :: _ ->
        let len = Array.length st.source in
        if current_index st >= len then
          raise_lex st start_idx "unterminated quasiquote interpolation"
        else begin
          let content_start = current_index st in
          let i = ref content_start in
          let stop = ref `Eof in
          while !i < len && !stop = `Eof do
            if
              !i + 1 < len
              && uchar_int st.source.(!i) = Char.code '$'
              && uchar_int st.source.(!i + 1) = Char.code '('
            then stop := `Splice
            else if quasi_close_at st !i 1 then stop := `Close
            else incr i
          done;
          if !i > content_start then begin
            let tok_start = current_index st in
            for _ = content_start to !i - 1 do
              ignore (Sedlexing.next st.lexbuf)
            done;
            emit_from st tok_start (Parser.STRING (slice st content_start !i))
          end
          else
            match !stop with
            | `Splice ->
                let tok_start = current_index st in
                ignore (Sedlexing.next st.lexbuf);
                ignore (Sedlexing.next st.lexbuf);
                st.modes <- Splice 0 :: st.modes;
                emit_from st tok_start Parser.SPLICE_OPEN
            | `Close ->
                let tok_start = current_index st in
                ignore (Sedlexing.next st.lexbuf);
                ignore (Sedlexing.next st.lexbuf);
                st.modes <- List.tl st.modes;
                emit_from st tok_start Parser.QQ_CLOSE
            | `Eof ->
                Diagnostic.raise_error Diagnostic.Lexer
                  (span_of_indices st start_idx (current_index st))
                  "unterminated quasiquote interpolation"
        end
    | Splice _ :: _ | Normal :: _ | [] -> normal_token st

and normal_token st =
  let lexbuf = st.lexbuf in
  let lex_start () = start_index st in
  match%sedlex lexbuf with
  | Plus (Chars " \t\r\n") ->
      let s = lex_start () in
      let e = current_index st in
      let at_start = ref st.at_line_start in
      for i = s to e - 1 do
        let c = uchar_int st.source.(i) in
        if c = 10 then at_start := true
        else if c = 13 then ()
        else if c = 9 then begin
          if !at_start then
            Diagnostic.raise_error Diagnostic.Lexer (span_of_indices st i (i + 1))
              "tab character is not allowed in indentation"
        end
        else if c = 32 then ()
      done;
      st.at_line_start <- !at_start;
      read_raw_modes st
  | "//", Star (Compl '\n') ->
      st.at_line_start <- false;
      read_raw_modes st
  | "/*" ->
      let s = lex_start () in
      skip_block_comment st s 1 None;
      st.at_line_start <- false;
      read_raw_modes st
  | 0x03bb, ':', '{' ->
      let s = lex_start () in
      emit_from st s Parser.THUNK_LBRACE
  | 0x03bb, ':' ->
      let s = lex_start () in
      emit_from st s Parser.THUNK_OPEN
  | 0x03bb ->
      let s = lex_start () in
      emit_from st s Parser.BACKSLASH
  | "\\:{" ->
      let s = lex_start () in
      emit_from st s Parser.THUNK_LBRACE
  | "\\:" ->
      let s = lex_start () in
      emit_from st s Parser.THUNK_OPEN
  | "\\" ->
      let s = lex_start () in
      emit_from st s Parser.BACKSLASH
  | 0x2200 ->
      let s = lex_start () in
      emit_from st s Parser.FORALL
  | 0x2218 ->
      let s = lex_start () in
      emit_from st s Parser.OP_COMPOSE
  | 0x2261 ->
      let s = lex_start () in
      emit_from st s Parser.OP_PROP_EQ
  | 0x2260 ->
      let s = lex_start () in
      emit_from st s Parser.OP_NE
  | 0x2264 ->
      let s = lex_start () in
      emit_from st s Parser.OP_LE
  | 0x2265 ->
      let s = lex_start () in
      emit_from st s Parser.OP_GE
  | "let", Plus (Chars "?!$&*+|^~%<>") ->
      let s = lex_start () in
      emit_from st s (Parser.LET_OP (Sedlexing.Utf8.lexeme lexbuf))
  | "and", Plus (Chars "?!$&*+|^~%<>") ->
      let s = lex_start () in
      emit_from st s (Parser.AND_OP (Sedlexing.Utf8.lexeme lexbuf))
  | "??" ->
      let s = lex_start () in
      emit_from st s Parser.OP_COALESCE
  | '?',
    Star
      (Chars
         "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") ->
      let s = lex_start () in
      let text = Sedlexing.Utf8.lexeme lexbuf in
      emit_from st s (Parser.HOLE (String.sub text 1 (String.length text - 1)))
  | 'A' .. 'Z',
    Star
      (Chars
         "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") ->
      let s = lex_start () in
      emit_from st s (Parser.UIDENT (Sedlexing.Utf8.lexeme lexbuf))
  | ('a' .. 'z' | '_'),
    Star
      (Chars
         "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'") ->
      let s = lex_start () in
      let text = Sedlexing.Utf8.lexeme lexbuf in
      if text = "_" then emit_from st s Parser.UNDERSCORE
      else
        (match keyword text with
        | Some tok -> emit_from st s tok
        | None -> emit_from st s (Parser.LIDENT text))
  | Plus ('0' .. '9'), '.', Plus ('0' .. '9'),
    Opt (('e' | 'E'), Opt ('+' | '-'), Plus ('0' .. '9')) ->
      let s = lex_start () in
      emit_from st s (Parser.FLOAT (Sedlexing.Utf8.lexeme lexbuf))
  | Plus ('0' .. '9'), ('e' | 'E'), Opt ('+' | '-'), Plus ('0' .. '9') ->
      let s = lex_start () in
      emit_from st s (Parser.FLOAT (Sedlexing.Utf8.lexeme lexbuf))
  | Plus ('0' .. '9') ->
      let s = lex_start () in
      emit_from st s (Parser.INT (Sedlexing.Utf8.lexeme lexbuf))
  | '"', Star (Compl ('"' | '\\') | '\\', any), '"' ->
      let s = lex_start () in
      let tok = make_string st s lexbuf in
      emit_from st s tok
  | '\'', Star (Compl ('\'' | '\\') | '\\', any), '\'' ->
      let s = lex_start () in
      let tok = make_char st s lexbuf in
      emit_from st s tok
  | '"' ->
      let s = lex_start () in
      raise_lex st s "unterminated string literal"
  | '\'' ->
      let s = lex_start () in
      raise_lex st s "unterminated character literal"
  | "[|" ->
      let s = lex_start () in
      st.modes <- Code_quote :: st.modes;
      emit_from st s Parser.CODE_QUOTE_OPEN
  | '[',
    ('a' .. 'z' | 'A' .. 'Z' | '_'),
    Star
      (Chars
         "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"),
    '|', Star '|' ->
      let s = lex_start () in
      let text = Sedlexing.Utf8.lexeme lexbuf in
      let bar = String.index text '|' in
      let tag = String.sub text 1 (bar - 1) in
      let pipes = String.length text - bar in
      if pipes = 1 && tag <> "r" && tag <> "ocaml" then begin
        st.modes <- Quasi_interp tag :: st.modes;
        emit_from st s (Parser.QQ_OPEN_INTERP tag)
      end
      else scan_quasi_raw st s ~tag ~pipes
  | "#![" ->
      let s = lex_start () in
      emit_from st s Parser.HASH_BANG_LBRACK
  | "#[" ->
      let s = lex_start () in
      emit_from st s Parser.HASH_LBRACK
  | "@{" ->
      let s = lex_start () in
      emit_from st s Parser.AT_LBRACE
  | "@" ->
      let s = lex_start () in
      emit_from st s Parser.AT
  | "->[" ->
      let s = lex_start () in
      emit_from st s Parser.ARROW_LBRACK
  | "~>[" ->
      let s = lex_start () in
      emit_from st s Parser.TILDE_LBRACK
  | "->" ->
      let s = lex_start () in
      emit_from st s Parser.ARROW
  | "~>" ->
      let s = lex_start () in
      emit_from st s Parser.TILDE_ARROW
  | "=>" ->
      let s = lex_start () in
      emit_from st s Parser.FAT_ARROW
  | "..<" ->
      let s = lex_start () in
      emit_from st s Parser.OP_RANGE_LT
  | "..=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_RANGE_EQ
  | ".." ->
      let s = lex_start () in
      emit_from st s Parser.DOTDOT
  | ".==" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_EQ
  | ".!=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_NE
  | ".**" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_POW
  | ".&." ->
      let s = lex_start () in
      emit_from st s Parser.OP_BIT_AND
  | ".^." ->
      let s = lex_start () in
      emit_from st s Parser.OP_BIT_XOR
  | ".|." ->
      let s = lex_start () in
      emit_from st s Parser.OP_BIT_OR
  | ".<=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_LE
  | ".>=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_GE
  | ".~" ->
      let s = lex_start () in
      emit_from st s Parser.OP_LENS_SET
  | ".+" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_ADD
  | ".-" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_SUB
  | ".*" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_MUL
  | "./" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_DIV
  | ".%" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_REM
  | ".<" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_LT
  | ".>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOT_GT
  | "." ->
      let s = lex_start () in
      let pos = current_index st in
      let len = Array.length st.source in
      let adjacent_left =
        match st.prev_end with Some e -> e = s | None -> false
      in
      let prev_line = st.last_span.end_pos.pos_lnum in
      let cur_line = (position_at st s).pos_lnum in
      let continuation = st.prev_atom && prev_line < cur_line in
      let next_c =
        if pos < len then Some (uchar_int st.source.(pos)) else None
      in
      let field_start =
        match next_c with
        | Some c when c = Char.code '{' -> true
        | Some c when is_lower_start c || is_upper_start c || is_digit c -> true
        | _ -> false
      in
      let eligible =
        st.prev_atom && (adjacent_left || (continuation && field_start))
      in
      if not eligible then emit_from st s Parser.OP_COMPOSE
      else begin
        match next_c with
        | Some c when c = Char.code '{' ->
            ignore (Sedlexing.next lexbuf);
            emit_from st s Parser.DOT_LBRACE
        | Some c when is_lower_start c ->
            let i = current_index st in
            let count =
              consume_while st (fun u -> is_ident_continue (uchar_int u))
            in
            emit_from st s (Parser.DOT_LIDENT (slice st i (i + count)))
        | Some c when is_upper_start c ->
            let i = current_index st in
            let count =
              consume_while st (fun u -> is_upper_continue (uchar_int u))
            in
            emit_from st s (Parser.DOT_UIDENT (slice st i (i + count)))
        | Some c when is_digit c ->
            let i = current_index st in
            let count = consume_while st (fun u -> is_digit (uchar_int u)) in
            let text = slice st i (i + count) in
            let index =
              try int_of_string text
              with Failure _ ->
                Diagnostic.raise_error Diagnostic.Lexer
                  (span_of_indices st s (i + count)) "tuple index out of range"
            in
            emit_from st s (Parser.DOT_INT index)
        | _ -> emit_from st s Parser.OP_COMPOSE
      end
  | "===" ->
      let s = lex_start () in
      emit_from st s Parser.OP_PROP_EQ
  | "==>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_IMPLIES
  | "=<<" ->
      let s = lex_start () in
      emit_from st s Parser.OP_BIND_L
  | "==" ->
      let s = lex_start () in
      emit_from st s Parser.OP_EQ
  | "=" ->
      let s = lex_start () in
      emit_from st s Parser.EQ
  | "!=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_NE
  | "!" ->
      let s = lex_start () in
      emit_from st s Parser.OP_NOT
  | ">>=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_BIND_R
  | ">>>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_LSR
  | ">>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_ASR
  | ">=>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_KLEISLI_R
  | ">=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_GE
  | "><" ->
      let s = lex_start () in
      emit_from st s Parser.OP_CROSS
  | ">" ->
      let s = lex_start () in
      emit_from st s Parser.OP_GT
  | "<=<" ->
      let s = lex_start () in
      emit_from st s Parser.OP_KLEISLI_L
  | "<<" ->
      let s = lex_start () in
      emit_from st s Parser.OP_SHL
  | "<->" ->
      let s = lex_start () in
      emit_from st s Parser.OP_IFF
  | "<|>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_ALT
  | "<|" ->
      let s = lex_start () in
      emit_from st s Parser.OP_PIPE_L
  | "<$>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_FMAP
  | "<$" ->
      let s = lex_start () in
      emit_from st s Parser.OP_FMAP_L
  | "<&>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_FMAP_FLIP
  | "<*>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_AP
  | "<*" ->
      let s = lex_start () in
      emit_from st s Parser.OP_AP_L
  | "<+>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_SPACE_CONCAT
  | "<>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DIAMOND
  | "<=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_LE
  | "<" ->
      let s = lex_start () in
      emit_from st s Parser.OP_LT
  | "|>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_PIPE
  | "||" ->
      let s = lex_start () in
      emit_from st s Parser.OP_OR
  | "&&" ->
      let s = lex_start () in
      emit_from st s Parser.OP_AND
  | "|" ->
      let s = lex_start () in
      emit_from st s Parser.PIPE
  | "::" ->
      let s = lex_start () in
      emit_from st s Parser.OP_CONS
  | ":=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_ASSIGN
  | ":" ->
      let s = lex_start () in
      emit_from st s Parser.COLON
  | "++=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_CONCAT_ASSIGN
  | "++" ->
      let s = lex_start () in
      emit_from st s Parser.OP_CONCAT
  | "+=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_ADD_ASSIGN
  | "+" ->
      let s = lex_start () in
      emit_from st s Parser.OP_ADD
  | "-=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_SUB_ASSIGN
  | "-" ->
      let s = lex_start () in
      emit_from st s Parser.OP_SUB
  | "*=" ->
      let s = lex_start () in
      emit_from st s Parser.OP_MUL_ASSIGN
  | "*>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_AP_R
  | "*@" ->
      let s = lex_start () in
      emit_from st s Parser.OP_MATMUL
  | "*^" ->
      let s = lex_start () in
      emit_from st s Parser.OP_SCALE_L
  | "**" ->
      let s = lex_start () in
      emit_from st s Parser.OP_POW
  | "*" ->
      let s = lex_start () in
      let pos = current_index st in
      let len = Array.length st.source in
      let adjacent_left =
        match st.prev_end with Some e -> e = s | None -> false
      in
      let left_atom = st.prev_atom && adjacent_left in
      let next_ok =
        pos < len
        &&
        let c = uchar_int st.source.(pos) in
        (c >= Char.code 'a' && c <= Char.code 'z')
        || (c >= Char.code 'A' && c <= Char.code 'Z')
        || (c >= Char.code '0' && c <= Char.code '9')
        || c = Char.code '_' || c = Char.code '?'
        || c = Char.code '(' || c = Char.code '[' || c = Char.code '{'
      in
      if (not left_atom) && next_ok then emit_from st s Parser.PREFIX_STAR
      else emit_from st s Parser.OP_MUL
  | "$(" ->
      let s = lex_start () in
      st.modes <- Splice 0 :: st.modes;
      emit_from st s Parser.SPLICE_OPEN
  | "$>" ->
      let s = lex_start () in
      emit_from st s Parser.OP_FMAP_R
  | "$" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DOLLAR
  | "%~" ->
      let s = lex_start () in
      emit_from st s Parser.OP_LENS_OVER
  | "%" ->
      let s = lex_start () in
      emit_from st s Parser.OP_REM
  | "/^" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DIV_SCALE
  | "/" ->
      let s = lex_start () in
      emit_from st s Parser.OP_DIV
  | "^." ->
      let s = lex_start () in
      emit_from st s Parser.OP_LENS_GET
  | "^?" ->
      let s = lex_start () in
      emit_from st s Parser.OP_PRISM_GET
  | "^*" ->
      let s = lex_start () in
      emit_from st s Parser.OP_SCALE_R
  | "~" ->
      let s = lex_start () in
      emit_from st s Parser.OP_BIT_NOT
  | "(" ->
      let s = lex_start () in
      (match st.modes with
      | Splice depth :: rest -> st.modes <- Splice (depth + 1) :: rest
      | _ -> ());
      emit_from st s Parser.LPAREN
  | ")" ->
      let s = lex_start () in
      (match st.modes with
      | Splice 0 :: rest ->
          st.modes <- rest;
          emit_from st s Parser.RPAREN
      | Splice depth :: rest ->
          st.modes <- Splice (depth - 1) :: rest;
          emit_from st s Parser.RPAREN
      | _ -> emit_from st s Parser.RPAREN)
  | "{" ->
      let s = lex_start () in
      emit_from st s Parser.LBRACE
  | "}" ->
      let s = lex_start () in
      emit_from st s Parser.RBRACE
  | "[" ->
      let s = lex_start () in
      emit_from st s Parser.LBRACK
  | "]" ->
      let s = lex_start () in
      emit_from st s Parser.RBRACK
  | "," ->
      let s = lex_start () in
      emit_from st s Parser.COMMA
  | ";" ->
      let s = lex_start () in
      emit_from st s Parser.SEMI
  | eof ->
      let idx = current_index st in
      let p = position_at st idx in
      st.last_span <- Span.make p p;
      Parser.EOF
  | _ ->
      let s = lex_start () in
      let c = Sedlexing.lexeme_char lexbuf 0 in
      Diagnostic.raise_error Diagnostic.Lexer (span_of_indices st s (s + 1))
        (Printf.sprintf "unexpected character U+%04X" (uchar_int c))

(* ------------------------------------------------------------------ *)
(* Pre-layout passes: contextual `as`, `forall` dot, `{ |` fusion.     *)

let contextualize_as tokens =
  let rec loop st acc = function
    | [] -> List.rev acc
    | (tok, span) :: rest ->
        let line = span.Span.start_pos.pos_lnum in
        let st' =
          match (tok, st) with
          | Parser.IMPORT, _ -> Some (line, false)
          | _, Some (l, items) ->
              if line <> l then None
              else if tok = Parser.DOT_LBRACE then Some (l, true)
              else Some (l, items)
          | _, None -> None
        in
        let tok' =
          match (tok, st') with
          | Parser.LIDENT "as", Some (_, false) -> Parser.KW_AS
          | _ -> tok
        in
        loop st' ((tok', span) :: acc) rest
  in
  loop None [] tokens

let advance_pos_one p = { p with Lexing.pos_cnum = p.Lexing.pos_cnum + 1 }

let split_dot_span span =
  let mid = advance_pos_one span.Span.start_pos in
  (Span.make span.Span.start_pos mid, Span.make mid span.Span.end_pos)

let normalize_forall tokens =
  let rec loop depths acc = function
    | [] -> List.rev acc
    | (Parser.FORALL, s) :: rest ->
        loop (0 :: depths) ((Parser.FORALL, s) :: acc) rest
    | (Parser.LPAREN, s) :: rest ->
        loop (List.map (fun d -> d + 1) depths) ((Parser.LPAREN, s) :: acc) rest
    | (Parser.RPAREN, s) :: rest ->
        loop
          (List.map (fun d -> max 0 (d - 1)) depths)
          ((Parser.RPAREN, s) :: acc) rest
    | (Parser.OP_COMPOSE, s) :: rest
      when (match depths with 0 :: _ -> true | _ -> false) ->
        loop (List.tl depths) ((Parser.FORALL_DOT, s) :: acc) rest
    | (Parser.DOT_LIDENT x, s) :: rest
      when (match depths with 0 :: _ -> true | _ -> false) ->
        let dot_span, ident_span = split_dot_span s in
        loop (List.tl depths)
          ((Parser.LIDENT x, ident_span) :: (Parser.FORALL_DOT, dot_span) :: acc)
          rest
    | (Parser.DOT_UIDENT x, s) :: rest
      when (match depths with 0 :: _ -> true | _ -> false) ->
        let dot_span, ident_span = split_dot_span s in
        loop (List.tl depths)
          ((Parser.UIDENT x, ident_span) :: (Parser.FORALL_DOT, dot_span) :: acc)
          rest
    | (tok, s) :: rest -> loop depths ((tok, s) :: acc) rest
  in
  loop [] [] tokens

let fuse_brace_pipe tokens =
  let rec loop acc = function
    | (Parser.LBRACE, s1) :: (Parser.PIPE, s2) :: rest ->
        let span = Span.make s1.Span.start_pos s2.Span.end_pos in
        loop ((Parser.BRACE_PIPE, span) :: acc) rest
    | x :: rest -> loop (x :: acc) rest
    | [] -> List.rev acc
  in
  loop [] tokens

(* ------------------------------------------------------------------ *)
(* Deterministic layout post-pass (01 section 1.4).                    *)

let token_col (_, span) =
  span.Span.start_pos.pos_cnum - span.Span.start_pos.pos_bol

let is_infix_or_cont_op = function
  | Parser.OP_DOLLAR | Parser.OP_PIPE_L | Parser.OP_BIND_L | Parser.OP_KLEISLI_L
  | Parser.OP_PIPE | Parser.OP_BIND_R | Parser.OP_KLEISLI_R
  | Parser.OP_IMPLIES | Parser.OP_LENS_SET | Parser.OP_LENS_OVER
  | Parser.OP_IFF | Parser.OP_OR | Parser.OP_AND
  | Parser.OP_EQ | Parser.OP_NE | Parser.OP_LT | Parser.OP_LE
  | Parser.OP_GT | Parser.OP_GE | Parser.OP_PROP_EQ
  | Parser.OP_DOT_EQ | Parser.OP_DOT_NE | Parser.OP_DOT_LT
  | Parser.OP_DOT_LE | Parser.OP_DOT_GT | Parser.OP_DOT_GE
  | Parser.OP_COALESCE | Parser.OP_ALT
  | Parser.OP_FMAP | Parser.OP_FMAP_FLIP | Parser.OP_AP | Parser.OP_AP_L
  | Parser.OP_AP_R | Parser.OP_FMAP_L | Parser.OP_FMAP_R
  | Parser.OP_CONS | Parser.OP_CONCAT | Parser.OP_DIAMOND
  | Parser.OP_SPACE_CONCAT | Parser.OP_RANGE_LT | Parser.OP_RANGE_EQ
  | Parser.OP_BIT_OR | Parser.OP_BIT_XOR | Parser.OP_BIT_AND
  | Parser.OP_SHL | Parser.OP_ASR | Parser.OP_LSR
  | Parser.OP_ADD | Parser.OP_SUB | Parser.OP_DOT_ADD | Parser.OP_DOT_SUB
  | Parser.OP_MUL | Parser.OP_DIV | Parser.OP_REM | Parser.OP_DOT_MUL
  | Parser.OP_DOT_DIV | Parser.OP_DOT_REM | Parser.OP_MATMUL
  | Parser.OP_SCALE_L | Parser.OP_SCALE_R | Parser.OP_DIV_SCALE
  | Parser.OP_CROSS | Parser.OP_NOT | Parser.OP_BIT_NOT | Parser.OP_POW
  | Parser.OP_DOT_POW | Parser.OP_LENS_GET | Parser.OP_PRISM_GET
  | Parser.OP_COMPOSE | Parser.OP_ASSIGN | Parser.OP_ADD_ASSIGN
  | Parser.OP_SUB_ASSIGN | Parser.OP_MUL_ASSIGN | Parser.OP_CONCAT_ASSIGN ->
      true
  | _ -> false

let is_continuation_start tok =
  is_infix_or_cont_op tok
  || match tok with
     | Parser.DOT_LIDENT _ | Parser.DOT_UIDENT _ | Parser.DOT_INT _
     | Parser.DOT_LBRACE | Parser.ELSE | Parser.THEN | Parser.AND_OP _
     | Parser.ARROW | Parser.TILDE_ARROW | Parser.FAT_ARROW
     | Parser.ARROW_LBRACK | Parser.TILDE_LBRACK
     | Parser.RPAREN | Parser.RBRACK | Parser.RBRACE ->
         true
     | _ -> false

let is_continuation_end tok =
  is_infix_or_cont_op tok
  || match tok with
     | Parser.EQ | Parser.COLON | Parser.COMMA | Parser.SEMI
     | Parser.ARROW | Parser.TILDE_ARROW | Parser.FAT_ARROW
     | Parser.ARROW_LBRACK | Parser.TILDE_LBRACK | Parser.PIPE
     | Parser.DOTDOT | Parser.DOT_LBRACE | Parser.ARROW_INDENT
     | Parser.THUNK_INDENT ->
         true
     | _ -> false

let is_plain_opener = function
  | Parser.EQ | Parser.OP_ASSIGN | Parser.OP_ADD_ASSIGN | Parser.OP_SUB_ASSIGN
  | Parser.OP_MUL_ASSIGN | Parser.OP_CONCAT_ASSIGN | Parser.THEN
  | Parser.ELSE ->
      true
  | _ -> false

let is_keyword_led = function
  | Parser.HASH_LBRACK | Parser.HASH_BANG_LBRACK | Parser.IMPORT
  | Parser.EXTERN | Parser.IMPL | Parser.LET | Parser.LET_OP _
  | Parser.IF | Parser.MATCH | Parser.HANDLE | Parser.FORALL ->
      true
  | _ -> false

let is_explicit_closer = function
  | Parser.RPAREN | Parser.RBRACK | Parser.RBRACE
  | Parser.CODE_QUOTE_CLOSE | Parser.QQ_CLOSE ->
      true
  | _ -> false

let scan_depth_after tok depth =
  match tok with
  | Parser.LPAREN | Parser.LBRACK | Parser.LBRACE | Parser.THUNK_LBRACE
  | Parser.AT_LBRACE | Parser.BRACE_PIPE | Parser.HASH_LBRACK
  | Parser.HASH_BANG_LBRACK | Parser.CODE_QUOTE_OPEN
  | Parser.SPLICE_OPEN | Parser.QQ_OPEN_INTERP _ ->
      depth + 1
  | Parser.RPAREN | Parser.RBRACK | Parser.RBRACE
  | Parser.CODE_QUOTE_CLOSE | Parser.QQ_CLOSE ->
      max 0 (depth - 1)
  | _ -> depth

let classify_decl tokens =
  match tokens with
  | [] -> None
  | (first_tok, first_span) :: _ -> (
      if is_keyword_led first_tok then None
      else
        let rec loop prev_line depth saw_colon = function
          | [] -> if saw_colon then Some Parser.DECL_SIG else None
          | (Parser.EOF, _) :: _ ->
              if saw_colon then Some Parser.DECL_SIG else None
          | ((tok, span) as item) :: rest ->
              let line = span.Span.start_pos.pos_lnum in
              let col = token_col item in
              let new_line = prev_line < line in
              if
                new_line && depth = 0 && col = 0
                && not (is_continuation_start tok)
              then
                if saw_colon then Some Parser.DECL_SIG else None
              else if depth = 0 && tok = Parser.EQ then Some Parser.DECL_DEF
              else
                let saw_colon' =
                  saw_colon || (depth = 0 && tok = Parser.COLON)
                in
                let depth' = scan_depth_after tok depth in
                loop span.Span.end_pos.pos_lnum depth' saw_colon' rest
        in
        loop first_span.Span.start_pos.pos_lnum 0 false tokens)

type zero_bracket = Z_paren | Z_bracket | Z_attr | Z_brace | Z_block

let contextualize_zero tokens =
  let stack = ref [] in
  let pop_top target =
    match !stack with
    | k :: rest when k = target -> stack := rest
    | _ -> ()
  in
  let rec loop prev attr_close acc = function
    | [] -> List.rev acc
    | (tok, span) :: rest ->
        let prev_allows =
          match prev with
          | Some Parser.LPAREN | Some Parser.LBRACE
          | Some Parser.THUNK_LBRACE ->
              true
          | Some (Parser.COMMA | Parser.INDENT_SEMI | Parser.SEMI) ->
              (match !stack with Z_brace :: _ -> true | _ -> false)
          | Some Parser.RBRACK ->
              attr_close && (match !stack with Z_brace :: _ -> true | _ -> false)
          | _ -> false
        in
        let next_is_lident =
          match rest with (Parser.LIDENT _, _) :: _ -> true | _ -> false
        in
        let tok' =
          if tok = Parser.INT "0" && prev_allows && next_is_lident then
            Parser.ZERO_KW
          else tok
        in
        let attr_close' =
          match tok with
          | Parser.LPAREN | Parser.SPLICE_OPEN ->
              stack := Z_paren :: !stack;
              false
          | Parser.LBRACK -> stack := Z_bracket :: !stack; false
          | Parser.HASH_LBRACK | Parser.HASH_BANG_LBRACK ->
              stack := Z_attr :: !stack;
              false
          | Parser.LBRACE | Parser.THUNK_LBRACE | Parser.AT_LBRACE
          | Parser.BRACE_PIPE ->
              stack := Z_brace :: !stack;
              false
          | Parser.INDENT_LBRACE | Parser.INDENT_PIPE_OPEN
          | Parser.ARROW_INDENT | Parser.THUNK_INDENT ->
              stack := Z_block :: !stack;
              false
          | Parser.RPAREN -> pop_top Z_paren; false
          | Parser.RBRACK ->
              let was_attr =
                match !stack with Z_attr :: _ -> true | _ -> false
              in
              (match !stack with
              | (Z_bracket | Z_attr) :: _ -> stack := List.tl !stack
              | _ -> ());
              was_attr
          | Parser.RBRACE -> pop_top Z_brace; false
          | Parser.INDENT_RBRACE -> pop_top Z_block; false
          | _ -> false
        in
        loop (Some tok') attr_close' ((tok', span) :: acc) rest
  in
  loop None false [] tokens

type arm_frame = {
  acol : int;
  ahandle : bool;
  aarrows : bool;
  mutable apat : bool;
}

type layout_frame =
  | F_paren
  | F_bracket
  | F_attr of bool
  | F_brace of int option
  | F_brace_pipe of arm_frame
  | F_code_quote
  | F_quasi
  | F_indent_block of int
  | F_indent_pipes of arm_frame

let rec parent_col = function
  | [] -> 0
  | F_indent_block c :: _ -> c
  | F_indent_pipes a :: _ -> a.acol
  | F_brace (Some c) :: _ -> c
  | F_brace None :: rest -> parent_col rest
  | F_brace_pipe _ :: rest -> parent_col rest
  | F_paren :: rest | F_bracket :: rest | F_attr _ :: rest
  | F_code_quote :: rest | F_quasi :: rest ->
      parent_col rest

let matching_explicit frame tok =
  match (frame, tok) with
  | F_paren, Parser.RPAREN -> true
  | (F_bracket | F_attr _), Parser.RBRACK -> true
  | (F_brace _ | F_brace_pipe _), Parser.RBRACE -> true
  | F_code_quote, Parser.CODE_QUOTE_CLOSE -> true
  | F_quasi, Parser.QQ_CLOSE -> true
  | _ -> false

let apply_layout raw_tokens =
  let out = ref [] in
  let frames = ref [] in
  let prev_raw = ref None in
  let skip_newline = ref false in
  let match_pending = ref false in
  let handle_pending = ref false in
  let lambda_pending = ref false in
  let lambda_pipe_pending = ref false in
  let top_after_attr = ref false in
  let item_start = ref false in
  let emit_v tok span = out := (tok, span) :: !out in
  let pop_layout span =
    let rec loop () =
      match !frames with
      | (F_indent_block _ | F_indent_pipes _) :: rest ->
          emit_v Parser.INDENT_RBRACE span;
          frames := rest;
          loop ()
      | _ -> ()
    in
    loop ()
  in
  let rec loop = function
    | [] -> List.rev !out
    | (Parser.EOF, span) :: rest ->
        let rec pop_eof () =
          match !frames with
          | (F_indent_block _ | F_indent_pipes _) :: tl ->
              emit_v Parser.INDENT_RBRACE span;
              frames := tl;
              pop_eof ()
          | _ -> ()
        in
        pop_eof ();
        emit_v Parser.EOF span;
        ignore rest;
        List.rev !out
    | ((tok, span) as item) :: rest ->
        let new_line =
          match !prev_raw with
          | None -> true
          | Some (_, ps) ->
              span.Span.start_pos.pos_lnum > ps.Span.end_pos.pos_lnum
        in
        let col = token_col item in
        let cur_cont = is_continuation_start tok in
        let skip = !skip_newline in
        skip_newline := false;
        if new_line && not skip then begin
          let rec pop_dedent () =
            match !frames with
            | F_indent_block c :: tl when col < c ->
                emit_v Parser.INDENT_RBRACE span;
                frames := tl;
                pop_dedent ()
            | F_indent_pipes a :: tl
              when col < a.acol || (col = a.acol && tok <> Parser.PIPE) ->
                emit_v Parser.INDENT_RBRACE span;
                frames := tl;
                pop_dedent ()
            | _ -> ()
          in
          pop_dedent ();
          let pending_pipe =
            !match_pending || !handle_pending || !lambda_pipe_pending
          in
          if
            tok = Parser.PIPE && pending_pipe
            && col >= parent_col !frames
          then begin
            let is_handle = !handle_pending in
            emit_v Parser.INDENT_PIPE_OPEN span;
            let arm =
              { acol = col; ahandle = is_handle; aarrows = true; apat = true }
            in
            frames := F_indent_pipes arm :: !frames;
            match_pending := false;
            handle_pending := false;
            lambda_pending := false;
            lambda_pipe_pending := false
          end
          else begin
            match !frames with
            | [] ->
                if col = 0 && not cur_cont then begin
                  emit_v Parser.TOP_SEP span;
                  item_start := true
                end
            | F_indent_block c :: _ when col = c ->
                let prev_cont =
                  match !prev_raw with
                  | Some (pt, _) -> is_continuation_end pt
                  | None -> false
                in
                if (not cur_cont) && not prev_cont then
                  emit_v Parser.INDENT_SEMI span
            | F_brace (Some c) :: _ when col = c ->
                let prev_cont =
                  match !prev_raw with
                  | Some (pt, _) -> is_continuation_end pt
                  | None -> false
                in
                if (not cur_cont) && not prev_cont then
                  emit_v Parser.INDENT_SEMI span
            | _ -> ()
          end
        end;
        if is_explicit_closer tok then pop_layout span;
        if
          !frames = [] && (!item_start || !top_after_attr)
          && tok <> Parser.EOF
        then begin
          (match classify_decl (item :: rest) with
          | Some d -> emit_v d span
          | None -> ());
          item_start := false;
          top_after_attr := false
        end;
        let next =
          match rest with
          | (Parser.EOF, _) :: _ -> None
          | (nt, ns) :: _ -> Some (nt, ns)
          | [] -> None
        in
        let next_deeper c_parent =
          match next with
          | None -> None
          | Some (nt, ns) ->
              if
                ns.Span.start_pos.pos_lnum > span.Span.end_pos.pos_lnum
                && token_col (nt, ns) > c_parent
              then Some (nt, token_col (nt, ns))
              else None
        in
        let next_newline_ge c_parent =
          match next with
          | None -> None
          | Some (nt, ns) ->
              if
                ns.Span.start_pos.pos_lnum > span.Span.end_pos.pos_lnum
                && token_col (nt, ns) >= c_parent
              then Some (nt, token_col (nt, ns))
              else None
        in
        let emitted_tok =
          match tok with
          | Parser.BACKSLASH ->
              emit_v Parser.BACKSLASH span;
              lambda_pending := true;
              lambda_pipe_pending := true;
              Parser.BACKSLASH
          | Parser.MATCH ->
              emit_v Parser.MATCH span;
              match_pending := true;
              Parser.MATCH
          | Parser.HANDLE ->
              emit_v Parser.HANDLE span;
              handle_pending := true;
              Parser.HANDLE
          | Parser.BRACE_PIPE ->
              let is_handle = !handle_pending in
              match_pending := false;
              handle_pending := false;
              lambda_pending := false;
              lambda_pipe_pending := false;
              emit_v Parser.BRACE_PIPE span;
              let arm =
                { acol = col; ahandle = is_handle; aarrows = true; apat = true }
              in
              frames := F_brace_pipe arm :: !frames;
              Parser.BRACE_PIPE
          | Parser.PIPE ->
              emit_v Parser.PIPE span;
              (match !frames with
              | F_indent_pipes a :: _
              | F_brace_pipe a :: _
                when a.aarrows ->
                  a.apat <- true
              | _ -> ());
              Parser.PIPE
          | Parser.THUNK_OPEN -> (
              let c_parent = parent_col !frames in
              match next_deeper c_parent with
              | Some (_, nc) ->
                  emit_v Parser.THUNK_INDENT span;
                  frames := F_indent_block nc :: !frames;
                  skip_newline := true;
                  Parser.THUNK_INDENT
              | None ->
                  emit_v Parser.THUNK_OPEN span;
                  Parser.THUNK_OPEN)
          | Parser.ARROW -> (
              let is_lambda = !lambda_pending in
              let arm_info =
                match !frames with
                | F_indent_pipes a :: _
                | F_brace_pipe a :: _
                  when a.aarrows && a.apat ->
                    Some a
                | _ -> None
              in
              lambda_pending := false;
              if is_lambda then
                let c_parent = parent_col !frames in
                match next_deeper c_parent with
                | Some (_, nc) ->
                    emit_v Parser.ARROW_INDENT span;
                    frames := F_indent_block nc :: !frames;
                    skip_newline := true;
                    Parser.ARROW_INDENT
                | None ->
                    emit_v Parser.ARROW span;
                    Parser.ARROW
              else begin
                (match arm_info with
                | Some a -> a.apat <- false
                | None -> ());
                emit_v Parser.ARROW span;
                let is_arm_arrow = Option.is_some arm_info in
                if is_arm_arrow then begin
                  let c_parent = parent_col !frames in
                  match next_deeper c_parent with
                  | Some (_, nc) ->
                      emit_v Parser.INDENT_LBRACE span;
                      frames := F_indent_block nc :: !frames;
                      skip_newline := true
                  | None -> ()
                end;
                Parser.ARROW
              end)
          | t when is_plain_opener t ->
              emit_v t span;
              let c_parent = parent_col !frames in
              if t = Parser.EQ then begin
                match next_newline_ge c_parent with
                | Some (Parser.PIPE, nc) ->
                    emit_v Parser.INDENT_PIPE_OPEN span;
                    let arm =
                      { acol = nc; ahandle = false; aarrows = false; apat = false }
                    in
                    frames := F_indent_pipes arm :: !frames;
                    skip_newline := true
                | _ -> (
                    match next_deeper c_parent with
                    | Some (_, nc) ->
                        emit_v Parser.INDENT_LBRACE span;
                        frames := F_indent_block nc :: !frames;
                        skip_newline := true
                    | None -> ())
              end
              else begin
                match next_deeper c_parent with
                | Some (_, nc) ->
                    emit_v Parser.INDENT_LBRACE span;
                    frames := F_indent_block nc :: !frames;
                    skip_newline := true
                | None -> ()
              end;
              t
          | t ->
              emit_v t span;
              (match t with
              | Parser.LPAREN | Parser.SPLICE_OPEN ->
                  frames := F_paren :: !frames
              | Parser.LBRACK | Parser.ARROW_LBRACK | Parser.TILDE_LBRACK ->
                  frames := F_bracket :: !frames
              | Parser.HASH_LBRACK -> frames := F_attr false :: !frames
              | Parser.HASH_BANG_LBRACK -> frames := F_attr true :: !frames
              | Parser.LBRACE ->
                  let align =
                    match next with
                    | Some (nt, ns) when nt <> Parser.EOF ->
                        Some (token_col (nt, ns))
                    | _ -> None
                  in
                  frames := F_brace align :: !frames;
                  (match next with
                  | Some (_, ns)
                    when ns.Span.start_pos.pos_lnum > span.Span.end_pos.pos_lnum ->
                      skip_newline := true
                  | _ -> ())
              | Parser.THUNK_LBRACE | Parser.AT_LBRACE ->
                  frames := F_brace None :: !frames
              | Parser.CODE_QUOTE_OPEN -> frames := F_code_quote :: !frames
              | Parser.QQ_OPEN_INTERP _ -> frames := F_quasi :: !frames
              | _ -> ());
              (match (t, !frames) with
              | Parser.RPAREN, F_paren :: tl -> frames := tl
              | Parser.RBRACK, F_bracket :: tl -> frames := tl
              | Parser.RBRACK, F_attr bang :: tl ->
                  frames := tl;
                  if tl = [] && not bang then top_after_attr := true
              | Parser.RBRACE, F_brace _ :: tl -> frames := tl
              | Parser.RBRACE, F_brace_pipe _ :: tl -> frames := tl
              | Parser.CODE_QUOTE_CLOSE, F_code_quote :: tl -> frames := tl
              | Parser.QQ_CLOSE, F_quasi :: tl -> frames := tl
              | _ -> ());
              t
        in
        (match tok with
        | Parser.BACKSLASH -> ()
        | _ -> lambda_pipe_pending := false);
        prev_raw := Some (emitted_tok, span);
        ignore matching_explicit;
        loop rest
  in
  loop raw_tokens

let scan_raw ?(filename = "<input>") source =
  let lexbuf = Sedlexing.Utf8.from_string source in
  Sedlexing.set_filename lexbuf filename;
  let source_arr = codepoints_of_string source in
  let state =
    {
      lexbuf;
      source = source_arr;
      line_starts = compute_line_starts source_arr;
      filename;
      modes = [ Normal ];
      prev_end = None;
      prev_atom = false;
      last_span = Span.dummy;
      at_line_start = true;
    }
  in
  let rec collect acc =
    let tok = read_raw_modes state in
    match tok with
    | Parser.EOF -> List.rev ((tok, state.last_span) :: acc)
    | _ -> collect ((tok, state.last_span) :: acc)
  in
  collect []

let contextualize_return tokens =
  let is_open_other = function
    | Parser.LBRACE | Parser.BRACE_PIPE | Parser.INDENT_LBRACE
    | Parser.INDENT_PIPE_OPEN | Parser.AT_LBRACE | Parser.DOT_LBRACE
    | Parser.THUNK_LBRACE | Parser.ARROW_INDENT | Parser.THUNK_INDENT
    | Parser.LPAREN | Parser.SPLICE_OPEN
    | Parser.LBRACK | Parser.ARROW_LBRACK | Parser.TILDE_LBRACK
    | Parser.HASH_LBRACK | Parser.HASH_BANG_LBRACK
    | Parser.CODE_QUOTE_OPEN | Parser.QQ_OPEN_INTERP _ ->
        true
    | _ -> false
  in
  let is_close = function
    | Parser.RBRACE | Parser.INDENT_RBRACE | Parser.RPAREN | Parser.RBRACK
    | Parser.CODE_QUOTE_CLOSE | Parser.QQ_CLOSE ->
        true
    | _ -> false
  in
  let rec loop stack prev acc = function
    | [] -> List.rev acc
    | (tok, span) :: rest ->
        let in_handle = match stack with `Handle :: _ -> true | _ -> false in
        let tok' =
          match (tok, prev, in_handle) with
          | Parser.LIDENT "return", Some (Parser.BRACE_PIPE | Parser.PIPE), true ->
              Parser.KW_RETURN
          | _ -> tok
        in
        let stack' =
          match (tok', prev) with
          | (Parser.BRACE_PIPE | Parser.INDENT_PIPE_OPEN), Some Parser.HANDLE ->
              `Handle :: stack
          | t, _ when is_open_other t -> `Other :: stack
          | t, _ when is_close t -> (
              match stack with _ :: tl -> tl | [] -> [])
          | _ -> stack
        in
        loop stack' (Some tok') ((tok', span) :: acc) rest
  in
  loop [] None [] tokens

let tokens ?(filename = "<input>") source =
  let raw = scan_raw ~filename source in
  raw |> contextualize_as |> normalize_forall |> fuse_brace_pipe
  |> apply_layout |> contextualize_return |> contextualize_zero
