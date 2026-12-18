let make_lexer tokens =
  let lexbuf = Lexing.from_string "" in
  let initial =
    match tokens with
    | (_, span) :: _ -> span.Span.start_pos
    | [] ->
        let position = Lexing.dummy_pos in
        { position with Lexing.pos_fname = "<input>" }
  in
  lexbuf.Lexing.lex_start_p <- initial;
  lexbuf.Lexing.lex_curr_p <- initial;
  let remaining = ref tokens in
  let last_span = ref (Span.make initial initial) in
  let token _ =
    match !remaining with
    | (token, span) :: rest ->
        remaining := rest;
        last_span := span;
        lexbuf.Lexing.lex_start_p <- span.Span.start_pos;
        lexbuf.Lexing.lex_curr_p <- span.Span.end_pos;
        token
    | [] ->
        let position = (!last_span).Span.end_pos in
        lexbuf.Lexing.lex_start_p <- position;
        lexbuf.Lexing.lex_curr_p <- position;
        Parser.EOF
  in
  (lexbuf, token, last_span)

let parse ?(filename = "<input>") source =
  let tokens = Lexer.tokens ~filename source in
  let lexbuf, token, last_span = make_lexer tokens in
  try Parser.file token lexbuf with
  | Parser.Error ->
      Diagnostic.raise_error Diagnostic.Parser !last_span "syntax error"
