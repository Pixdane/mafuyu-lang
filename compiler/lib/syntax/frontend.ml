(** Unified frontend entry points: parsing and desugaring. *)

let read_file path = In_channel.with_open_bin path In_channel.input_all

let parse_string ?(filename = "<string>") source =
  let lexer = Lexer.create ~filename source in
  let tokens = Token_stream.create (fun () -> Lexer.next lexer) in
  let lexbuf = Lexing.from_string "" in
  let initial =
    { Lexing.pos_fname = filename; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }
  in
  lexbuf.Lexing.lex_start_p <- initial;
  lexbuf.Lexing.lex_curr_p <- initial;
  try Ok (Parser.program (Token_stream.lexbuf_feed tokens) lexbuf) with
  | Lexer.Error diagnostic -> Error diagnostic
  | Diagnostic.Parse_error diagnostic -> Error (Diagnostic.with_source source diagnostic)
  | Parser.Error ->
      Error
        (Diagnostic.make Diagnostic.Parse
           (Span.of_positions lexbuf.Lexing.lex_start_p lexbuf.Lexing.lex_curr_p)
           "unexpected token"
        |> Diagnostic.with_source source
        )

let unreadable path message = Diagnostic.make Diagnostic.Lex (Span.initial path) message

let parse_file path =
  match read_file path with
  | source -> parse_string ~filename:path source
  | exception Sys_error message -> Error (unreadable path message)

let desugar_string ?(filename = "<string>") ?(is_stdlib = false) source =
  match parse_string ~filename source with
  | Error diagnostic -> Error diagnostic
  | Ok program -> (
      match Desugar.desugar ~is_stdlib program with
      | Ok core -> Ok core
      | Error diagnostic -> Error (Diagnostic.with_source source diagnostic)
    )

(** Parse and desugar a file with a single read. *)
let desugar_file path =
  match read_file path with
  | source -> desugar_string ~filename:path source
  | exception Sys_error message -> Error (unreadable path message)

(** Load the bootstrap standard library. With no [path], the build-generated
    [Stdlib_source.source] is used; an explicit [path] reads that file. Bootstrap input is
    lowered with the permissions required for [builtin]. *)
let load_stdlib ?path () =
  match path with
  | Some path -> (
      match read_file path with
      | source -> desugar_string ~filename:path ~is_stdlib:true source
      | exception Sys_error message -> Error (unreadable path message)
    )
  | None -> desugar_string ~filename:"stdlib/core.mf" ~is_stdlib:true Stdlib_source.source
