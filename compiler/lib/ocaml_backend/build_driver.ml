(* Native build driver for the OCaml 5 backend.

   The driver turns `Anf_ir.modul` into a temporary `.ml` file, locates the
   workspace's `mafuyu_runtime` archive (plus zarith and unix), invokes
   `ocamlopt` (through `ocamlfind` when available), and returns a runnable
   native binary.  `compile_and_run` is the small differential-testing entry
   point used by the VM/native differential harness. *)

let write_file path contents =
  Out_channel.with_open_bin path (fun channel ->
      Out_channel.output_string channel contents)

let trim s = String.trim s

let shell_quote s = Filename.quote s

let command_exists name =
  Sys.command
    (Printf.sprintf "command -v %s >/dev/null 2>&1" (shell_quote name))
  = 0

let run_capture command =
  let channel = Unix.open_process_in (command ^ " 2>&1") in
  let buffer = Buffer.create 1024 in
  (try
     while true do
       Buffer.add_string buffer (input_line channel);
       Buffer.add_char buffer '\n'
     done
   with End_of_file -> ());
  let status = Unix.close_process_in channel in
  let code =
    match status with
    | Unix.WEXITED code -> code
    | Unix.WSIGNALED signal -> 128 + signal
    | Unix.WSTOPPED signal -> 128 + signal
  in
  (code, trim (Buffer.contents buffer))

let first_line s =
  match String.index_opt s '\n' with
  | Some i -> String.sub s 0 i
  | None -> s

let rec find_file_under ~depth directory name =
  if depth < 0 || not (Sys.file_exists directory) then None
  else
    let candidate = Filename.concat directory name in
    if Sys.file_exists candidate && not (Sys.is_directory candidate) then
      Some candidate
    else
      let entries =
        try Array.to_list (Sys.readdir directory)
        with Sys_error _ -> []
      in
      let rec go = function
        | [] -> None
        | entry :: rest ->
            let path = Filename.concat directory entry in
            if Sys.is_directory path then
              match find_file_under ~depth:(depth - 1) path name with
              | Some _ as found -> found
              | None -> go rest
            else go rest
      in
      go entries

let ancestors path =
  let rec go acc path =
    let parent = Filename.dirname path in
    if String.equal parent path then acc else go (parent :: acc) parent
  in
  List.rev (go [ path ] path)

let find_runtime_dir ?runtime_dir () =
  match runtime_dir with
  | Some dir -> Some dir
  | None -> (
      match Sys.getenv_opt "MAFUYU_RUNTIME_DIR" with
      | Some dir when Sys.file_exists (Filename.concat dir "mafuyu_runtime.cmxa")
        ->
          Some dir
      | _ ->
          let roots =
            List.concat
              [
                ancestors (Sys.getcwd ());
                (let exe = Sys.executable_name in
                 if Filename.is_relative exe then [] else ancestors exe);
              ]
          in
          let candidate root =
            Filename.concat root "_build/default/runtime"
          in
          List.find_opt
            (fun root ->
              Sys.file_exists
                (Filename.concat (candidate root) "mafuyu_runtime.cmxa"))
            roots
          |> Option.map candidate)

let ocamlc_where () =
  let code, output = run_capture "ocamlc -where" in
  if code <> 0 then None
  else
    let path = first_line output in
    if path = "" then None else Some path

let findlib_query package =
  if not (command_exists "ocamlfind") then None
  else
    let code, output = run_capture (Printf.sprintf "ocamlfind query %s" (shell_quote package)) in
    if code <> 0 then None
    else
      let path = first_line output in
      if path = "" then None else Some path

let runtime_include_dirs runtime_dir =
  let cmi = find_file_under ~depth:6 runtime_dir "mafuyu_runtime.cmi" in
  let cmx = find_file_under ~depth:6 runtime_dir "mafuyu_runtime.cmx" in
  runtime_dir
  :: List.filter_map (Option.map Filename.dirname) [ cmi; cmx ]

let counter = ref 0

let make_temp_dir () =
  let base = Filename.get_temp_dir_name () in
  let rec create () =
    incr counter;
    let dir =
      Filename.concat base
        (Printf.sprintf "mafuyu_native_%d_%d" (Unix.getpid ()) !counter)
    in
    try
      Unix.mkdir dir 0o700;
      dir
    with Unix.Unix_error (Unix.EEXIST, _, _) -> create ()
  in
  create ()

let rec remove_tree path =
  if Sys.file_exists path then
    if Sys.is_directory path then begin
      Array.iter
        (fun entry -> remove_tree (Filename.concat path entry))
        (try Sys.readdir path with Sys_error _ -> [||]);
      (try Unix.rmdir path with Unix.Unix_error _ -> ())
    end
    else try Unix.unlink path with Unix.Unix_error _ -> ()

let compile_command ~ocamlfind ~packages ~include_dirs ~runtime_archive ~source
    ~output =
  let includes =
    String.concat " "
      (List.map (fun dir -> "-I " ^ shell_quote dir) include_dirs)
  in
  match ocamlfind with
  | Some tool ->
      let packages = String.concat "," ("zarith" :: "unix" :: packages) in
      Printf.sprintf
        "%s ocamlopt -package %s -linkpkg -g -w +a-4-9-40-41-42-44-45-70 -warn-error +a %s %s %s -o %s"
        (shell_quote tool) (shell_quote packages) includes
        (shell_quote runtime_archive) (shell_quote source) (shell_quote output)
  | None ->
      if packages <> [] then
        raise
          (Failure
             "ocamlfind is required when #![ocaml_dep(...)] packages are present");
      let where =
        match ocamlc_where () with
        | Some path -> path
        | None -> raise (Failure "ocamlc -where failed")
      in
      let unix_dir = Filename.concat where "unix" in
      let zarith =
        match findlib_query "zarith" with
        | Some path -> path
        | None -> raise (Failure "cannot locate the zarith library")
      in
      Printf.sprintf
        "ocamlopt -g -w +a-4-9-40-41-42-44-45-70 -warn-error +a -I %s -I %s %s %s %s %s %s -o %s"
        (shell_quote zarith) (shell_quote unix_dir) includes
        (shell_quote (Filename.concat zarith "zarith.cmxa"))
        (shell_quote (Filename.concat unix_dir "unix.cmxa"))
        (shell_quote runtime_archive) (shell_quote source)
        (shell_quote output)

let build ?(deny_todo = false) ?entry_sym ?(ocaml_deps = []) ?runtime_dir
    (moduls : Anf_ir.modul list) : (string, string) result =
  try
    if not (command_exists "ocamlopt") then
      raise (Failure "ocamlopt was not found on PATH");
    let source =
      Ocaml_emit.emit ~deny_todo ?entry_sym ~print_result:true moduls
    in
    let runtime_dir =
      match find_runtime_dir ?runtime_dir () with
      | Some dir -> dir
      | None ->
          raise
            (Failure
               "cannot locate mafuyu_runtime.cmxa; build runtime/ or set MAFUYU_RUNTIME_DIR")
    in
    let runtime_archive = Filename.concat runtime_dir "mafuyu_runtime.cmxa" in
    if not (Sys.file_exists runtime_archive) then
      raise
        (Failure
           (Printf.sprintf "missing runtime archive %s" runtime_archive));
    let dir = make_temp_dir () in
    let cleanup () = remove_tree dir in
    try
      let source_path = Filename.concat dir "program.ml" in
      let binary = Filename.concat dir "program.exe" in
      write_file source_path source;
      let ocamlfind =
        if command_exists "ocamlfind" then Some "ocamlfind" else None
      in
      let command =
        compile_command ~ocamlfind ~packages:ocaml_deps
          ~include_dirs:(runtime_include_dirs runtime_dir)
          ~runtime_archive ~source:source_path ~output:binary
      in
      let code, output = run_capture command in
      if code <> 0 then begin
        cleanup ();
        Error
          (Printf.sprintf "ocamlopt failed (%d):\n%s\n\n--- generated source ---\n%s"
             code output source)
      end
      else Ok binary
    with exn ->
      cleanup ();
      raise exn
  with
  | Failure message -> Error message
  | Ocaml_emit.Emit_error message -> Error message
  | Sys_error message -> Error message
  | Unix.Unix_error (error, function_name, argument) ->
      Error
        (Printf.sprintf "%s: %s(%s)" function_name (Unix.error_message error)
           argument)

let run_binary binary =
  let stdout_path = binary ^ ".stdout" in
  let stderr_path = binary ^ ".stderr" in
  let command =
    Printf.sprintf "%s > %s 2> %s" (shell_quote binary)
      (shell_quote stdout_path) (shell_quote stderr_path)
  in
  let code = Sys.command command in
  let read path =
    try In_channel.with_open_bin path In_channel.input_all with Sys_error _ -> ""
  in
  let stdout = read stdout_path in
  let stderr = read stderr_path in
  if code = 0 then Ok stdout
  else
    Error
      (Printf.sprintf "generated program exited with status %d:\n%s%s" code
         stdout stderr)

let compile_and_run ?(deny_todo = false) ?entry_sym ?(ocaml_deps = [])
    ?runtime_dir (moduls : Anf_ir.modul list) : (string, string) result =
  match build ~deny_todo ?entry_sym ~ocaml_deps ?runtime_dir moduls with
  | Error message -> Error message
  | Ok binary ->
      let directory = Filename.dirname binary in
      Fun.protect
        ~finally:(fun () -> remove_tree directory)
        (fun () -> run_binary binary)

(* Convenience for callers that want the generated OCaml source without
   running the compiler. *)
let emit_source ?(deny_todo = false) ?entry_sym ?(print_result = true)
    (moduls : Anf_ir.modul list) : (string, string) result =
  try Ok (Ocaml_emit.emit ~deny_todo ?entry_sym ~print_result moduls)
  with Ocaml_emit.Emit_error message -> Error message
