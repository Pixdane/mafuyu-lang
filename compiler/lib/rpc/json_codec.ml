(* Small self-contained RFC 8259 JSON parser and serializer.

   No external JSON dependency is needed by the editor-agnostic JSON-RPC
   session protocol.  Numbers are preserved verbatim as strings so integer
   identifiers and schemaEpoch values round-trip exactly. *)

type t =
  | Null
  | Bool of bool
  | Number of string
  | String of string
  | Array of t list
  | Object of (string * t) list

exception Parse_error of string * int

let error message pos = raise (Parse_error (message, pos))

(* ------------------------------------------------------------------ *)
(* Parser                                                              *)
(* ------------------------------------------------------------------ *)

let is_ws = function ' ' | '\t' | '\n' | '\r' -> true | _ -> false

let hex_value = function
  | '0' .. '9' as c -> Some (Char.code c - Char.code '0')
  | 'a' .. 'f' as c -> Some (Char.code c - Char.code 'a' + 10)
  | 'A' .. 'F' as c -> Some (Char.code c - Char.code 'A' + 10)
  | _ -> None

let add_utf8_codepoint buf cp =
  if cp <= 0x7F then Buffer.add_char buf (Char.chr cp)
  else if cp <= 0x7FF then begin
    Buffer.add_char buf (Char.chr (0xC0 lor (cp lsr 6)));
    Buffer.add_char buf (Char.chr (0x80 lor (cp land 0x3F)))
  end
  else if cp <= 0xFFFF then begin
    Buffer.add_char buf (Char.chr (0xE0 lor (cp lsr 12)));
    Buffer.add_char buf (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
    Buffer.add_char buf (Char.chr (0x80 lor (cp land 0x3F)))
  end
  else begin
    Buffer.add_char buf (Char.chr (0xF0 lor (cp lsr 18)));
    Buffer.add_char buf (Char.chr (0x80 lor ((cp lsr 12) land 0x3F)));
    Buffer.add_char buf (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
    Buffer.add_char buf (Char.chr (0x80 lor (cp land 0x3F)))
  end

let parse (input : string) : (t, string) result =
  let n = String.length input in
  let pos = ref 0 in
  let skip_ws () =
    while !pos < n && is_ws input.[!pos] do
      incr pos
    done
  in
  let peek () = if !pos < n then Some input.[!pos] else None in
  let expect ch =
    if !pos >= n then error ("unexpected end of input, expected " ^ String.make 1 ch) !pos
    else if input.[!pos] <> ch then
      error (Printf.sprintf "expected '%c' at offset %d" ch !pos) !pos
    else incr pos
  in
  let parse_hex4 () =
    let value = ref 0 in
    for _ = 0 to 3 do
      if !pos >= n then error "truncated \\u escape" !pos;
      match hex_value input.[!pos] with
      | Some d ->
          value := (!value lsl 4) lor d;
          incr pos
      | None -> error "invalid hex digit in \\u escape" !pos
    done;
    !value
  in
  let parse_string () =
    expect '"';
    let buf = Buffer.create 32 in
    let rec loop () =
      if !pos >= n then error "unterminated string" !pos;
      let c = input.[!pos] in
      incr pos;
      match c with
      | '"' -> Buffer.contents buf
      | '\\' ->
          if !pos >= n then error "unterminated escape" !pos;
          let esc = input.[!pos] in
          incr pos;
          (match esc with
          | '"' -> Buffer.add_char buf '"'
          | '\\' -> Buffer.add_char buf '\\'
          | '/' -> Buffer.add_char buf '/'
          | 'b' -> Buffer.add_char buf '\b'
          | 'f' -> Buffer.add_char buf '\012'
          | 'n' -> Buffer.add_char buf '\n'
          | 'r' -> Buffer.add_char buf '\r'
          | 't' -> Buffer.add_char buf '\t'
          | 'u' ->
              let cp = parse_hex4 () in
              if cp >= 0xD800 && cp <= 0xDBFF then begin
                if
                  !pos + 1 < n
                  && input.[!pos] = '\\'
                  && input.[!pos + 1] = 'u'
                then begin
                  pos := !pos + 2;
                  let lo = parse_hex4 () in
                  if lo >= 0xDC00 && lo <= 0xDFFF then
                    let combined =
                      0x10000 + (((cp - 0xD800) lsl 10) lor (lo - 0xDC00))
                    in
                    add_utf8_codepoint buf combined
                  else error "invalid low surrogate" (!pos - 4)
                end
                else error "missing low surrogate" !pos
              end
              else if cp >= 0xDC00 && cp <= 0xDFFF then
                error "unexpected low surrogate" (!pos - 4)
              else add_utf8_codepoint buf cp
          | _ -> error (Printf.sprintf "invalid escape '\\%c'" esc) (!pos - 1));
          loop ()
      | c when Char.code c < 0x20 ->
          error "unescaped control character in string" (!pos - 1)
      | c ->
          Buffer.add_char buf c;
          loop ()
    in
    loop ()
  in
  let parse_number () =
    let start = !pos in
    (match peek () with
    | Some '-' -> incr pos
    | _ -> ());
    (match peek () with
    | Some '0' ->
        incr pos;
        (match peek () with
        | Some ('0' .. '9') -> error "leading zero in number" !pos
        | _ -> ())
    | Some ('1' .. '9') ->
        incr pos;
        while !pos < n && input.[!pos] >= '0' && input.[!pos] <= '9' do
          incr pos
        done
    | _ -> error "invalid number" !pos);
    (match peek () with
    | Some '.' ->
        incr pos;
        (match peek () with
        | Some ('0' .. '9') ->
            while !pos < n && input.[!pos] >= '0' && input.[!pos] <= '9' do
              incr pos
            done
        | _ -> error "invalid fractional part" !pos)
    | _ -> ());
    (match peek () with
    | Some ('e' | 'E' as e) ->
        incr pos;
        ignore e;
        (match peek () with
        | Some ('+' | '-') -> incr pos
        | _ -> ());
        (match peek () with
        | Some ('0' .. '9') ->
            while !pos < n && input.[!pos] >= '0' && input.[!pos] <= '9' do
              incr pos
            done
        | _ -> error "invalid exponent" !pos)
    | _ -> ());
    Number (String.sub input start (!pos - start))
  in
  let rec parse_value depth =
    if depth > 512 then error "JSON nesting too deep" !pos;
    skip_ws ();
    match peek () with
    | None -> error "unexpected end of input" !pos
    | Some 'n' ->
        if !pos + 4 <= n && String.sub input !pos 4 = "null" then begin
          pos := !pos + 4;
          Null
        end
        else error "invalid literal" !pos
    | Some 't' ->
        if !pos + 4 <= n && String.sub input !pos 4 = "true" then begin
          pos := !pos + 4;
          Bool true
        end
        else error "invalid literal" !pos
    | Some 'f' ->
        if !pos + 5 <= n && String.sub input !pos 5 = "false" then begin
          pos := !pos + 5;
          Bool false
        end
        else error "invalid literal" !pos
    | Some '"' -> String (parse_string ())
    | Some ('-' | '0' .. '9') -> parse_number ()
    | Some '[' ->
        incr pos;
        skip_ws ();
        (match peek () with
        | Some ']' ->
            incr pos;
            Array []
        | _ ->
            let rec elems acc =
              let v = parse_value (depth + 1) in
              skip_ws ();
              match peek () with
              | Some ',' ->
                  incr pos;
                  elems (v :: acc)
              | Some ']' ->
                  incr pos;
                  Array (List.rev (v :: acc))
              | _ -> error "expected ',' or ']' in array" !pos
            in
            elems [])
    | Some '{' ->
        incr pos;
        skip_ws ();
        (match peek () with
        | Some '}' ->
            incr pos;
            Object []
        | _ ->
            let rec members acc =
              skip_ws ();
              if peek () <> Some '"' then error "expected object key string" !pos;
              let key = parse_string () in
              skip_ws ();
              expect ':';
              let v = parse_value (depth + 1) in
              skip_ws ();
              match peek () with
              | Some ',' ->
                  incr pos;
                  members ((key, v) :: acc)
              | Some '}' ->
                  incr pos;
                  Object (List.rev ((key, v) :: acc))
              | _ -> error "expected ',' or '}' in object" !pos
            in
            members [])
    | Some c ->
        error (Printf.sprintf "unexpected character '%c' at offset %d" c !pos) !pos
  in
  try
    let value = parse_value 0 in
    skip_ws ();
    if !pos <> n then error "trailing characters after JSON value" !pos;
    Ok value
  with Parse_error (message, offset) ->
    Error (Printf.sprintf "JSON parse error at byte %d: %s" offset message)

(* ------------------------------------------------------------------ *)
(* Serializer                                                          *)
(* ------------------------------------------------------------------ *)

let escape_string buf s =
  Buffer.add_char buf '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string buf "\\\""
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\b' -> Buffer.add_string buf "\\b"
      | '\012' -> Buffer.add_string buf "\\f"
      | '\n' -> Buffer.add_string buf "\\n"
      | '\r' -> Buffer.add_string buf "\\r"
      | '\t' -> Buffer.add_string buf "\\t"
      | c when Char.code c < 0x20 ->
          Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char buf c)
    s;
  Buffer.add_char buf '"'

let to_string (value : t) : string =
  let buf = Buffer.create 128 in
  let rec write = function
    | Null -> Buffer.add_string buf "null"
    | Bool true -> Buffer.add_string buf "true"
    | Bool false -> Buffer.add_string buf "false"
    | Number s -> Buffer.add_string buf s
    | String s -> escape_string buf s
    | Array values ->
        Buffer.add_char buf '[';
        List.iteri
          (fun i v ->
            if i > 0 then Buffer.add_char buf ',';
            write v)
          values;
        Buffer.add_char buf ']'
    | Object members ->
        Buffer.add_char buf '{';
        List.iteri
          (fun i (key, v) ->
            if i > 0 then Buffer.add_char buf ',';
            escape_string buf key;
            Buffer.add_char buf ':';
            write v)
          members;
        Buffer.add_char buf '}'
  in
  write value;
  Buffer.contents buf

(* ------------------------------------------------------------------ *)
(* Accessors and constructors                                          *)
(* ------------------------------------------------------------------ *)

let member key = function
  | Object members -> List.assoc_opt key members
  | _ -> None

let as_string = function String s -> Some s | _ -> None
let as_bool = function Bool b -> Some b | _ -> None
let as_array = function Array xs -> Some xs | _ -> None
let as_object = function Object m -> Some m | _ -> None

let as_int = function
  | Number s -> int_of_string_opt s
  | _ -> None

let as_float = function
  | Number s -> float_of_string_opt s
  | _ -> None

let int n = Number (string_of_int n)
let float f = Number (Printf.sprintf "%.17g" f)

let field key value = (key, value)

let fields_of_option = function
  | Some (key, value) -> [ (key, value) ]
  | None -> []
