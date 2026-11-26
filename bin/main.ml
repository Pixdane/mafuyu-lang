open Cmdliner
open Mafuyu_lang

let file = Arg.(required & pos 0 (some string) None & info [] ~docv:"FILE")

let unicode =
  Arg.(value & flag & info [ "unicode" ] ~doc:"Use Unicode aliases in the output.")

let print_result print = function
  | Ok result ->
      print result;
      Cmd.Exit.ok
  | Error diagnostic ->
      prerr_endline (Diagnostic.render ~color:(Unix.isatty Unix.stderr) diagnostic);
      Cmd.Exit.some_error

let parse path =
  Frontend.parse_file path
  |> print_result (fun ast -> print_endline (Surface_ast.show_program ast))

let fmt unicode path =
  Frontend.parse_file path
  |> print_result (fun ast -> print_string (Pprint.pp_surface ~unicode ast))

let desugar path =
  Frontend.desugar_file path |> print_result (fun ast -> print_string (Pprint.pp_core ast))

let files = Arg.(non_empty & pos_all string [] & info [] ~docv:"FILE")
let check paths = Driver.check_modules paths |> print_result (fun _ -> ())

let command =
  let parse_cmd =
    Cmd.v (Cmd.info "parse" ~doc:"Print the parsed surface AST.") Term.(const parse $ file)
  in
  let fmt_cmd =
    Cmd.v (Cmd.info "fmt" ~doc:"Format Mafuyu source.") Term.(const fmt $ unicode $ file)
  in
  let desugar_cmd =
    Cmd.v
      (Cmd.info "desugar" ~doc:"Print the lowered core AST.")
      Term.(const desugar $ file)
  in
  let check_cmd =
    Cmd.v
      (Cmd.info "check" ~doc:"Kind- and type-check one or more Mafuyu modules.")
      Term.(const check $ files)
  in
  Cmd.group
    (Cmd.info "mafuyu" ~doc:"Mafuyu language frontend and static checker.")
    [ parse_cmd; fmt_cmd; desugar_cmd; check_cmd ]

let () = exit (Cmd.eval' command)
