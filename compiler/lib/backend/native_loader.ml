(** Compiling and loading the native backend's generated OCaml plugins.

    {!Ocaml_codegen} turns the shared ANF IR into a self-contained OCaml module that
    registers an installer with {!Native_host}. This module locates the [mafuyu_lang]
    build artifacts at runtime, compiles the generated module into a private [.cmxs]
    through [ocamlopt], loads it with {!Dynlink.loadfile_private} and hands the captured
    installers to either a freshly created world ({!run_native}) or the currently
    published world of a {!t} ({!upgrade_world}).

    Plugins are only loaded out of band: an upgrade that loses the world race, or that
    would exceed the configured byte budget, is discarded without touching the published
    world. *)

type upgrade_status =
  | Upgraded of { cmxs_bytes : int }
  | Stale_discarded
  | Budget_exceeded

type t = {
  max_cmxs_bytes : int;
  loaded_bytes : int Atomic.t;
  active_world : World.t Atomic.t;
}

let default_max_cmxs_bytes = 64 * 1024 * 1024

let create ?(max_cmxs_bytes = default_max_cmxs_bytes) world =
  { max_cmxs_bytes; loaded_bytes = Atomic.make 0; active_world = Atomic.make world }

let active_world t = Atomic.get t.active_world
let set_active_world t world = Atomic.set t.active_world world

(* -------------------------------------------------------------------------- *)
(* Diagnostics                                                                *)
(* -------------------------------------------------------------------------- *)

let runtime_error message = Diagnostic.make Diagnostic.Runtime (Span.initial "") message

let protect_entry thunk =
  try Ok (thunk ()) with
  | Eval.Runtime_error (span, message) ->
      Error (Diagnostic.make Diagnostic.Runtime span message)
  | Value.Error message -> Error (runtime_error message)
  | Sys_error message -> Error (runtime_error message)
  | Dynlink.Error error ->
      Error (runtime_error ("dynamic loading failed: " ^ Dynlink.error_message error))
  | Failure message -> Error (runtime_error message)

(* -------------------------------------------------------------------------- *)
(* Locating the runtime build artifacts                                       *)
(* -------------------------------------------------------------------------- *)

let is_directory path = try Sys.is_directory path with Sys_error _ -> false

(* The dune layout puts the wrapped library's interfaces next to each other:
     _build/default/compiler/lib/.mafuyu_lang.objs/byte
     _build/default/compiler/lib/.mafuyu_lang.objs/native
   Both the CLI ([_build/default/compiler/bin/main.exe]) and the test executables
   ([_build/default/compiler/test/*.exe]) sit below [_build/default/compiler]. *)
let artifacts_in library =
  let objects = Filename.concat library ".mafuyu_lang.objs" in
  let byte = Filename.concat objects "byte" in
  let native = Filename.concat objects "native" in
  if is_directory byte && is_directory native then Some (byte, native) else None

let artifacts root =
  match artifacts_in (Filename.concat root "lib") with
  | Some _ as found -> found
  | None -> artifacts_in (Filename.concat (Filename.concat root "compiler") "lib")

let absolute path =
  if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path

let rec search_upwards directory =
  match artifacts directory with
  | Some dirs -> Some dirs
  | None ->
      let parent = Filename.dirname directory in
      if String.equal parent directory then None else search_upwards parent

(* Installed layout: [ocamlfind query mafuyu-lang] points at the directory
   holding the library's interfaces. *)
let ocamlfind_artifacts () =
  try
    let output = Filename.temp_file "mafuyu_ocamlfind" ".out" in
    Fun.protect
      ~finally:(fun () -> try Sys.remove output with Sys_error _ -> ())
      (fun () ->
        let command =
          Printf.sprintf "ocamlfind query mafuyu-lang > %s 2> /dev/null"
            (Filename.quote output)
        in
        if Sys.command command <> 0 then None
        else
          let channel = open_in_bin output in
          let line =
            Fun.protect
              ~finally:(fun () -> close_in_noerr channel)
              (fun () -> try input_line channel with End_of_file -> "")
          in
          let directory = String.trim line in
          if (not (String.equal directory "")) && is_directory directory then
            let native = Filename.concat directory "native" in
            Some (directory, if is_directory native then native else directory)
          else None
      )
  with Sys_error _ | Unix.Unix_error _ -> None

let plugin_artifacts () =
  let executable = try absolute Sys.executable_name with Sys_error _ -> "" in
  let found =
    if String.equal executable "" then None
    else search_upwards (Filename.dirname executable)
  in
  let cwd = try Some (absolute (Sys.getcwd ())) with Sys_error _ -> None in
  let found =
    match found with
    | Some _ as found -> found
    | None -> (
        match cwd with Some directory -> search_upwards directory | None -> None
      )
  in
  match found with
  | Some dirs -> Ok dirs
  | None -> (
      match ocamlfind_artifacts () with
      | Some dirs -> Ok dirs
      | None ->
          Error
            (runtime_error
               "the mafuyu_lang build artifacts were not found: expected \
                lib/.mafuyu_lang.objs/{byte,native} beside the executable or in an \
                ancestor of the working directory, and `ocamlfind query mafuyu-lang` \
                failed"
            )
    )

(* -------------------------------------------------------------------------- *)
(* Compiling a plugin                                                         *)
(* -------------------------------------------------------------------------- *)

type plugin = {
  directory : string;
  ml_file : string;
  cmxs_file : string;
  stderr_file : string;
  cmxs_bytes : int;
}

let temp_counter = Atomic.make 0
let remove_quietly path = try Sys.remove path with Sys_error _ -> ()

(* The plugin directory is private to one compilation, so removing everything
   inside it is safe (compiler intermediates included). *)
let cleanup_directory directory =
  ( try
      Array.iter
        (fun name -> remove_quietly (Filename.concat directory name))
        (Sys.readdir directory)
    with Sys_error _ -> ()
  );
  try Unix.rmdir directory with Unix.Unix_error _ -> ()

let fresh_workspace () =
  try
    let base = Filename.get_temp_dir_name () in
    let rec attempt () =
      let n = Atomic.fetch_and_add temp_counter 1 in
      let directory =
        Filename.concat base (Printf.sprintf "mafuyu_native_%d_%d" (Unix.getpid ()) n)
      in
      match Unix.mkdir directory 0o700 with
      | () -> (directory, n)
      | exception Unix.Unix_error (Unix.EEXIST, _, _) -> attempt ()
    in
    Ok (attempt ())
  with Unix.Unix_error (error, _, _) -> Error (Unix.error_message error)

let write_source path content =
  try
    let channel = open_out_bin path in
    Fun.protect
      ~finally:(fun () -> close_out_noerr channel)
      (fun () -> output_string channel content);
    Ok ()
  with Sys_error message -> Error message

let read_quietly path =
  try
    let channel = open_in_bin path in
    Fun.protect
      ~finally:(fun () -> close_in_noerr channel)
      (fun () -> really_input_string channel (in_channel_length channel))
  with Sys_error _ | End_of_file -> ""

let stat_size path =
  try Ok (Unix.stat path).Unix.st_size
  with Unix.Unix_error (error, _, _) ->
    Error (Printf.sprintf "cannot stat %s: %s" path (Unix.error_message error))

let compile_plugin modules : (plugin, Diagnostic.t) result =
  match plugin_artifacts () with
  | Error diagnostic -> Error diagnostic
  | Ok (byte_dir, native_dir) -> (
      if not Dynlink.is_native then
        Error
          (runtime_error
             "the native backend requires a native executable: generated plugins are \
              compiled to .cmxs files, which the bytecode runtime cannot load"
          )
      else
        let source = Ocaml_codegen.emit_modules modules in
        match fresh_workspace () with
        | Error message ->
            Error (runtime_error ("cannot create a plugin directory: " ^ message))
        | Ok (directory, n) -> (
            let stem = Printf.sprintf "mafuyu_native_%d" n in
            let ml_file = Filename.concat directory (stem ^ ".ml") in
            let cmxs_file = Filename.concat directory (stem ^ ".cmxs") in
            let stderr_file = Filename.concat directory (stem ^ ".stderr") in
            let fail message =
              cleanup_directory directory;
              Error (runtime_error message)
            in
            match write_source ml_file source with
            | Error message -> fail message
            | Ok () -> (
                let command =
                  Printf.sprintf "cd %s && ocamlopt -shared -o %s -I %s -I %s %s 2> %s"
                    (Filename.quote directory) (Filename.quote cmxs_file)
                    (Filename.quote byte_dir) (Filename.quote native_dir)
                    (Filename.quote ml_file) (Filename.quote stderr_file)
                in
                match
                  try Ok (Sys.command command) with Sys_error message -> Error message
                with
                | Error message -> fail message
                | Ok 0 -> (
                    match stat_size cmxs_file with
                    | Error message -> fail message
                    | Ok cmxs_bytes ->
                        Ok { directory; ml_file; cmxs_file; stderr_file; cmxs_bytes }
                  )
                | Ok status ->
                    let stderr = String.trim (read_quietly stderr_file) in
                    fail
                      (Printf.sprintf "ocamlopt failed (exit status %d): %s" status stderr)
              )
          )
    )

let load_plugin plugin : ((World.t -> unit) list, Diagnostic.t) result =
  try
    Dynlink.loadfile_private plugin.cmxs_file;
    Ok (Native_host.take_units ())
  with
  | Dynlink.Error error ->
      Error (runtime_error ("dynamic loading failed: " ^ Dynlink.error_message error))
  | Sys_error message -> Error (runtime_error message)
  | Failure message -> Error (runtime_error message)

(* Generate, compile and load in one step. The plugin's installers are captured
   here; its files are removed once they can no longer be needed. *)
let build_plugin ?print:_ modules : ((World.t -> unit) list * int, Diagnostic.t) result =
  match compile_plugin modules with
  | Error diagnostic -> Error diagnostic
  | Ok plugin ->
      let result =
        match load_plugin plugin with
        | Error diagnostic -> Error diagnostic
        | Ok installers -> Ok (installers, plugin.cmxs_bytes)
      in
      cleanup_directory plugin.directory;
      result

(* -------------------------------------------------------------------------- *)
(* Applying installers                                                        *)
(* -------------------------------------------------------------------------- *)

let apply_installers world installers =
  try
    List.iter (fun install -> install world) installers;
    Ok ()
  with
  | Eval.Runtime_error (span, message) ->
      Error (Diagnostic.make Diagnostic.Runtime span message)
  | Value.Error message -> Error (runtime_error message)
  | Sys_error message -> Error (runtime_error message)

(* -------------------------------------------------------------------------- *)
(* World upgrades                                                             *)
(* -------------------------------------------------------------------------- *)

let upgrade_world t ~source_world_id modules : (upgrade_status, Diagnostic.t) result =
  let current () = Atomic.get t.active_world in
  let same_world () = (current ()).World.id = source_world_id in
  if not (same_world ()) then Ok Stale_discarded
  else
    match compile_plugin modules with
    | Error diagnostic -> Error diagnostic
    | Ok plugin -> (
        if not (same_world ()) then (
          cleanup_directory plugin.directory;
          Ok Stale_discarded
        )
        else if Atomic.get t.loaded_bytes + plugin.cmxs_bytes > t.max_cmxs_bytes then (
          cleanup_directory plugin.directory;
          Ok Budget_exceeded
        )
        else
          match load_plugin plugin with
          | Error diagnostic ->
              cleanup_directory plugin.directory;
              Error diagnostic
          | Ok installers -> (
              cleanup_directory plugin.directory;
              if not (same_world ()) then Ok Stale_discarded
              else
                match apply_installers (current ()) installers with
                | Error diagnostic -> Error diagnostic
                | Ok () ->
                    Atomic.fetch_and_add t.loaded_bytes plugin.cmxs_bytes |> ignore;
                    Ok (Upgraded { cmxs_bytes = plugin.cmxs_bytes })
            )
      )

(* -------------------------------------------------------------------------- *)
(* Whole-program execution                                                    *)
(* -------------------------------------------------------------------------- *)

let run_native ?print ?entry sources =
  let print = Option.value print ~default:print_string in
  match Driver.compile_lowered ?root:entry sources with
  | Error diagnostic -> Error diagnostic
  | Ok compiled -> (
      Native_host.set_printer print;
      match build_plugin compiled.modules with
      | Error diagnostic -> Error diagnostic
      | Ok (installers, _cmxs_bytes) -> (
          let world = World.create () in
          match apply_installers world installers with
          | Error diagnostic -> Error diagnostic
          | Ok () -> protect_entry (fun () -> Eval.run_world ~entry:compiled.entry world)
        )
    )
