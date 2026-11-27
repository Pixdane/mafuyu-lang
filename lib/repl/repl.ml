(** Interactive session: declarations, expression evaluation and meta commands.

    The session is a single synthetic module named [Repl] (file [Repl.mf]). External files
    loaded with [:load] come first in the source list so the session module is always the
    entry module. Declarations extend the session buffer and are published through
    {!Hot_reload}; expressions are compiled and evaluated against a throwaway world so
    that a failed expression never disturbs the session snapshot. *)

let session_filename = "Repl.mf"
let session_module = "Repl"
let entry_name = "__repl_it"
let tty_out () = Unix.isatty Unix.stdout

let default_read_line () =
  if Unix.isatty Unix.stdin then (fun () ->
    match LNoise.linenoise "> " with
    | None -> None
    | Some line ->
        ( if String.trim line <> "" then
            match LNoise.history_add line with Ok () -> () | Error _ -> ()
        );
        Some line
  )
  else fun () -> try Some (input_line stdin) with End_of_file -> None

let emit print message =
  print message;
  if message = "" || message.[String.length message - 1] <> '\n' then print "\n"

let render diagnostic = Diagnostic.render ~color:(tty_out ()) diagnostic

type state = {
  mutable loaded : (string * string) list;
  mutable buffer : string;
  mutable snapshot : Hot_reload.snapshot option;
}

(** Turn an exception raised while building or running a world into a diagnostic. *)
let capture thunk =
  match thunk () with
  | value -> Ok value
  | exception Eval.Runtime_error (span, message) ->
      Error (Diagnostic.make Diagnostic.Runtime span message)
  | exception Value.Error message ->
      Error (Diagnostic.make Diagnostic.Runtime (Span.initial session_filename) message)

let read_source path =
  match In_channel.with_open_bin path In_channel.input_all with
  | source -> Ok source
  | exception Sys_error message ->
      Error (Diagnostic.make Diagnostic.Lex (Span.initial path) message)

let expression_source state line =
  state.buffer ^ "\nlet " ^ entry_name ^ " () = " ^ line ^ "\n"

let expression_sources state line =
  state.loaded @ [ (session_filename, expression_source state line) ]

let compile_or_reload state sources =
  match
    capture (fun () ->
        match state.snapshot with
        | Some previous -> Hot_reload.reload previous sources
        | None -> Hot_reload.compile sources
    )
  with
  | Ok result -> result
  | Error diagnostic -> Error diagnostic

let session_module_of (checked : Driver.checked_module list) =
  match
    List.find_opt
      (fun (module_ : Driver.checked_module) -> String.equal module_.name session_module)
      checked
  with
  | Some module_ -> Some module_
  | None -> (
      match List.rev checked with [] -> None | module_ :: _ -> Some module_
    )

let find_binding checked name =
  match session_module_of checked with
  | None -> None
  | Some module_ ->
      List.fold_left
        (fun found declaration ->
          match declaration with
          | Typed_ast.Value (_, binding) when String.equal (Symbol.text binding.name) name
            ->
              Some binding
          | _ -> found
        )
        None module_.typed

let last_value_declaration (compiled : Driver.lowered) =
  match session_module_of compiled.checked with
  | None -> None
  | Some module_ ->
      List.fold_left
        (fun found declaration ->
          match declaration with
          | Typed_ast.Value (_, binding) -> Some binding
          | _ -> found
        )
        None module_.typed

let rec strip_quantifiers typ =
  match Types.repr typ with
  | Types.TForall (_, body) | Types.TQual (_, body) -> strip_quantifiers body
  | typ -> typ

(** The result type of [let __repl_it () = e]: drop the quantifiers and the single arrow
    that the synthetic binding introduces. *)
let result_type typ =
  match Types.repr (strip_quantifiers typ) with
  | Types.TArrow (_, codomain) -> codomain
  | typ -> typ

let type_of_expression state line =
  match Driver.typecheck_sources (expression_sources state line) with
  | Error diagnostic -> Error diagnostic
  | Ok checked -> (
      match find_binding checked entry_name with
      | Some binding -> Ok (result_type binding.scheme)
      | None ->
          Error
            (Diagnostic.make Diagnostic.Type
               (Span.initial session_filename)
               "could not determine the type of the expression"
            )
    )

let evaluate state print line =
  match type_of_expression state line with
  | Error diagnostic -> emit print (render diagnostic)
  | Ok typ -> (
      match
        Driver.compile_lowered ~root:session_module (expression_sources state line)
      with
      | Error diagnostic -> emit print (render diagnostic)
      | Ok compiled -> (
          match capture (fun () -> Driver.build_world compiled) with
          | Error diagnostic -> emit print (render diagnostic)
          | Ok world -> (
              match World.global world (compiled.Driver.entry, entry_name) with
              | None -> emit print "error: the expression produced no value"
              | Some function_ -> (
                  match
                    capture (fun () -> Eval.apply_value world function_ Value.VUnit)
                  with
                  | Error diagnostic -> emit print (render diagnostic)
                  | Ok value ->
                      emit print
                        (Printf.sprintf "%s : %s" (Value.show value) (Types.show typ))
                )
            )
        )
    )

let words line =
  let length = String.length line in
  let is_space = function ' ' | '\t' -> true | _ -> false in
  let rec skip index =
    if index < length && is_space line.[index] then skip (index + 1) else index
  in
  let rec take index =
    if index < length && not (is_space line.[index]) then take (index + 1) else index
  in
  let rec loop index acc =
    let index = skip index in
    if index >= length then List.rev acc
    else
      let stop = take index in
      loop stop (String.sub line index (stop - index) :: acc)
  in
  loop 0 []

let declaration_keywords =
  [
    "let";
    "val";
    "type";
    "newtype";
    "alias";
    "kind";
    "trait";
    "impl";
    "open";
    "extend";
    "override";
    "pattern";
    "use";
  ]

let declaration_kind line =
  match words line with
  | ("pub" | "private") :: keyword :: _ when List.mem keyword declaration_keywords ->
      Some keyword
  | keyword :: _ when List.mem keyword declaration_keywords -> Some keyword
  | _ -> None

let split_command text =
  let length = String.length text in
  let rec find index =
    if index >= length then length
    else match text.[index] with ' ' | '\t' -> index | _ -> find (index + 1)
  in
  let index = find 0 in
  let command = String.sub text 0 index in
  let argument =
    if index >= length then ""
    else String.trim (String.sub text (index + 1) (length - index - 1))
  in
  (command, argument)

let add_declaration state print line kind =
  let next_buffer = if state.buffer = "" then line else state.buffer ^ "\n" ^ line in
  let sources = state.loaded @ [ (session_filename, next_buffer) ] in
  match compile_or_reload state sources with
  | Error diagnostic -> emit print (render diagnostic)
  | Ok snapshot -> (
      state.buffer <- next_buffer;
      state.snapshot <- Some snapshot;
      if String.equal kind "let" || String.equal kind "val" then
        match last_value_declaration snapshot.Hot_reload.compiled with
        | None -> ()
        | Some binding ->
            emit print
              (Printf.sprintf "val %s : %s" (Symbol.text binding.name)
                 (Types.show binding.scheme)
              )
    )

let read_sources files =
  let rec loop acc = function
    | [] -> Ok (List.rev acc)
    | file :: rest -> (
        match read_source file with
        | Error diagnostic -> Error diagnostic
        | Ok source -> loop ((file, source) :: acc) rest
      )
  in
  loop [] files

let load_files state print files =
  match read_sources files with
  | Error diagnostic -> emit print (render diagnostic)
  | Ok additions -> (
      let loaded = state.loaded @ additions in
      let sources = loaded @ [ (session_filename, state.buffer) ] in
      match compile_or_reload state sources with
      | Error diagnostic -> emit print (render diagnostic)
      | Ok snapshot ->
          state.loaded <- loaded;
          state.snapshot <- Some snapshot;
          List.iter
            (fun (file, _) -> emit print (Printf.sprintf "loaded: %s" file))
            additions
    )

let reload_files state print =
  match read_sources (List.map fst state.loaded) with
  | Error diagnostic -> emit print (render diagnostic)
  | Ok loaded -> (
      let sources = loaded @ [ (session_filename, state.buffer) ] in
      match compile_or_reload state sources with
      | Error diagnostic -> emit print (render diagnostic)
      | Ok snapshot ->
          state.loaded <- loaded;
          state.snapshot <- Some snapshot;
          emit print "reloaded"
    )

let help_lines =
  [
    ":help             show this help";
    ":type <expr>      show the type of an expression without evaluating it";
    ":load <file>...   load source files into the session";
    ":reload           re-read every loaded file from disk";
    ":reset            clear declarations, loaded files and the snapshot";
    ":quit             leave the session";
  ]

let handle_meta state print text =
  let command, argument = split_command text in
  match command with
  | ":help" ->
      List.iter (emit print) help_lines;
      false
  | ":type" ->
      ( if argument = "" then emit print "error: :type expects an expression"
        else
          match type_of_expression state argument with
          | Ok typ -> emit print (Types.show typ)
          | Error diagnostic -> emit print (render diagnostic)
      );
      false
  | ":load" ->
      ( match words argument with
      | [] -> emit print "error: :load expects at least one file"
      | files -> load_files state print files
      );
      false
  | ":reload" ->
      reload_files state print;
      false
  | ":reset" ->
      state.loaded <- [];
      state.buffer <- "";
      state.snapshot <- None;
      emit print "reset";
      false
  | ":quit" -> true
  | _ ->
      emit print (Printf.sprintf "error: unknown command %s" command);
      false

let rec loop state print read_line =
  match read_line () with
  | None -> ()
  | Some raw ->
      let line = String.trim raw in
      if line = "" then loop state print read_line
      else if line.[0] = ':' then
        if handle_meta state print line then () else loop state print read_line
      else (
        ( match declaration_kind line with
        | Some kind -> add_declaration state print line kind
        | None -> evaluate state print line
        );
        loop state print read_line
      )

let run ?(print = print_string) ?read_line () =
  let read_line =
    match read_line with Some read_line -> read_line | None -> default_read_line ()
  in
  let state = { loaded = []; buffer = ""; snapshot = None } in
  loop state print read_line;
  if tty_out () then print "\n"
