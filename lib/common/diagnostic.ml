(** Structured lexical, syntactic and desugaring diagnostics with Grace rendering (source
    snippets, colours) as required by the spec. *)

type phase = Lex | Parse | Desugar | Module | Kind | Type | Pattern | Runtime
[@@deriving show, eq]

type t = { phase : phase; span : Span.t; message : string; source : string option }
[@@deriving show, eq]

exception Parse_error of t

let make phase span message = { phase; span; message; source = None }
let with_source source t = { t with source = Some source }
let with_span span t = { t with span }
let message t = t.message

let phase_name = function
  | Lex -> "lexical error"
  | Parse -> "syntax error"
  | Desugar -> "desugaring error"
  | Module -> "module error"
  | Kind -> "kind error"
  | Type -> "type error"
  | Pattern -> "pattern error"
  | Runtime -> "runtime error"

(* Grace's [Message.t] is documented to be ASCII and free of control
   characters; sources and names can contain arbitrary UTF-8, so normalise
   control characters only and keep the rest of the bytes intact. *)
let sanitize_message message =
  let buffer = Buffer.create (String.length message) in
  String.iter
    (fun c ->
      let code = Char.code c in
      if code < 0x20 || code = 0x7f then Buffer.add_char buffer ' '
      else Buffer.add_char buffer c
    )
    message;
  Buffer.contents buffer

let header t =
  Printf.sprintf "%s:%d:%d: %s: %s" t.span.file t.span.start_pos.line
    t.span.start_pos.column (phase_name t.phase) t.message

let grace_config ~color =
  let config : Grace_ansi_renderer.Config.t = Grace_ansi_renderer.Config.default in
  match color with
  | None -> config
  | Some enabled -> { config with use_ansi = Some enabled }

(* Grace requires UTF-8 source lines. Substitute invalid and non-printing
   bytes for display without moving any offsets used by the diagnostic. *)
let sanitize_source source =
  let replacement = ref None in
  let length = String.length source in
  let rec scan offset =
    if offset < length then (
      let decoded = String.get_utf_8_uchar source offset in
      let width = Uchar.utf_decode_length decoded in
      let code = Uchar.to_int (Uchar.utf_decode_uchar decoded) in
      ( if
          (not (Uchar.utf_decode_is_valid decoded))
          || (code < 0x20 && code <> 0x09 && code <> 0x0A)
          || (code >= 0x7F && code <= 0x9F)
        then
          let bytes =
            match !replacement with
            | Some bytes -> bytes
            | None ->
                let bytes = Bytes.of_string source in
                replacement := Some bytes;
                bytes
          in
          Bytes.fill bytes offset width '?'
      );
      scan (offset + width)
    )
  in
  scan 0;
  match !replacement with Some bytes -> Bytes.unsafe_to_string bytes | None -> source

let render ?color t =
  match t.source with
  | None -> header t
  | Some content ->
      let content = sanitize_source content in
      let source : Grace.Source.t =
        `String ({ name = Some t.span.file; content } : Grace.Source.string_source)
      in
      let length = String.length content in
      let clamp offset = max 0 (min length offset) in
      let start_offset = clamp t.span.start_pos.offset in
      let end_offset = max start_offset (clamp t.span.end_pos.offset) in
      let range =
        Grace.Range.create ~source
          (Grace.Byte_index.of_int start_offset)
          (Grace.Byte_index.of_int end_offset)
      in
      let label =
        Grace.Diagnostic.Label.createf ~range ~priority:Grace.Diagnostic.Priority.Primary
          "%s" (phase_name t.phase)
      in
      let diagnostic =
        Grace.Diagnostic.createf ~labels:[ label ] Grace.Diagnostic.Severity.Error "%s"
          (sanitize_message t.message)
      in
      Format.asprintf "%a"
        (Grace_ansi_renderer.pp_diagnostic ?code_to_string:None
           ~config:(grace_config ~color)
        )
        diagnostic
