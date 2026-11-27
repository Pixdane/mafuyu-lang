(* Phase 4b acceptance suite: Layer 2 native backend across layers.

   Every cross-layer case runs the same sources through the Layer 1 interpreter
   ([Driver.run_sources]) and the Layer 2 native compiler/loader
   ([Native_loader.run_native]) in one process, then compares the rendered value
   and the exact side-effect transcript.  The native backend bakes process-local
   constructor tags and symbol ids, so both layers must share one process. *)

open Mafuyu_lang

(* ------------------------------------------------------------------ *)
(* Cross-layer helpers                                                 *)
(* ------------------------------------------------------------------ *)

let rendered diagnostic = Diagnostic.render ~color:false diagnostic

let phase_name = function
  | Diagnostic.Lex -> "lex"
  | Diagnostic.Parse -> "parse"
  | Diagnostic.Desugar -> "desugar"
  | Diagnostic.Module -> "module"
  | Diagnostic.Kind -> "kind"
  | Diagnostic.Type -> "type"
  | Diagnostic.Pattern -> "pattern"
  | Diagnostic.Runtime -> "runtime"

let layer1 sources =
  let buffer = Buffer.create 64 in
  match Driver.run_sources ~print:(Buffer.add_string buffer) sources with
  | Ok value -> (value, Buffer.contents buffer)
  | Error diagnostic ->
      Alcotest.failf "layer 1 failed with a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let native sources =
  let buffer = Buffer.create 64 in
  match Native_loader.run_native ~print:(Buffer.add_string buffer) sources with
  | Ok value -> (value, Buffer.contents buffer)
  | Error diagnostic ->
      Alcotest.failf "layer 2 failed with a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let fail_expected expected value =
  Alcotest.failf "expected %s, got %s" expected (Value.show value)

let int_value = function Value.VInt n -> n | value -> fail_expected "an Int" value
let bool_value = function Value.VBool b -> b | value -> fail_expected "a Bool" value

let tuple_elems = function
  | Value.VTuple { elems; _ } -> elems
  | value -> fail_expected "a tuple" value

let symbol name = Symbol.intern name

let record_field_names = function
  | Value.VRec { fields; _ } ->
      Array.to_list fields |> List.map (fun (id, _) -> Symbol.name_of_id id)
  | value -> fail_expected "a record" value

(* Run both layers, demand the exact same side-effect transcript and the same
   rendered value, and return the two runtime values for structural checks. *)
let assert_layers ?(label = "layers") ?(output = "") sources =
  let value1, output1 = layer1 sources in
  let value2, output2 = native sources in
  Alcotest.check Alcotest.string (label ^ " layer 1 output") output output1;
  Alcotest.check Alcotest.string (label ^ " layer 2 output") output output2;
  Alcotest.check Alcotest.string (label ^ " rendered value") (Value.show value1)
    (Value.show value2);
  (value1, value2)

let contains needle haystack =
  let needle_length = String.length needle in
  let rec search index =
    index + needle_length <= String.length haystack
    && (String.sub haystack index needle_length = needle || search (index + 1))
  in
  search 0

let find_substring needle haystack start =
  let needle_length = String.length needle in
  let rec search index =
    if index + needle_length > String.length haystack then None
    else if String.sub haystack index needle_length = needle then Some index
    else search (index + 1)
  in
  search start

let check_contains label needle haystack =
  Alcotest.check Alcotest.bool label true (contains needle haystack)

(* ------------------------------------------------------------------ *)
(* T7: left-to-right argument and record-literal side effects          *)
(* ------------------------------------------------------------------ *)

let test_t7_function_arguments_are_left_to_right () =
  let value1, value2 =
    assert_layers ~label:"t7 arguments" ~output:"AB"
      [
        ( "Main.mf",
          {mf|
pub let f (a : Int) (b : Int) : Int = a + b

pub let main () : Int =
  f (print "A"; 1) (print "B"; 2)
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "layer 1 sum" 3 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 sum" 3 (int_value value2)

let test_t7_curried_application_effects_first () =
  let value1, value2 =
    assert_layers ~label:"t7 curried" ~output:"AFB"
      [
        ( "Main.mf",
          {mf|
pub let f (a : Int) : Int -> Int =
  (print "F"; fun (b : Int) -> a + b)

pub let main () : Int =
  f (print "A"; 1) (print "B"; 2)
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "layer 1 sum" 3 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 sum" 3 (int_value value2)

let test_t7_record_literal_order_and_slots () =
  let value1, value2 =
    assert_layers ~label:"t7 record" ~output:"AB"
      [
        ( "Main.mf",
          {mf|
pub let main () : #{ a : Int, b : Int } =
  #{ b = (print "A"; 1), a = (print "B"; 2) }
|mf}
        );
      ]
  in
  let check_record label value =
    Alcotest.check
      (Alcotest.list Alcotest.string)
      (label ^ " field order") [ "a"; "b" ] (record_field_names value);
    Alcotest.check Alcotest.int (label ^ " b payload") 1
      (int_value (Value.field value (symbol "b")));
    Alcotest.check Alcotest.int (label ^ " a payload") 2
      (int_value (Value.field value (symbol "a")))
  in
  check_record "layer 1" value1;
  check_record "layer 2" value2

(* ------------------------------------------------------------------ *)
(* T23 / T43: pattern-view evaluation order and single evaluation      *)
(* ------------------------------------------------------------------ *)

let t23_program scrutinee =
  Printf.sprintf
    {mf|
pub pattern Pos n : Int =
  view? x -> (print "P"; if x > 0 then Some x else None)

pub pattern Neg n : Int =
  view? x -> (print "N"; if x < 0 then Some x else None)

pub let main () : Int =
  match %s with
  | Pos n -> n
  | Neg n -> n
  | _ -> 99
|mf}
    scrutinee

let test_t23_each_branch_evaluated_in_order () =
  let value1, value2 =
    assert_layers ~label:"t23 order" ~output:"PN" [ ("Main.mf", t23_program "0") ]
  in
  Alcotest.check Alcotest.int "layer 1 fallback" 99 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 fallback" 99 (int_value value2)

let test_t23_stops_after_first_success () =
  let value1, value2 =
    assert_layers ~label:"t23 first" ~output:"P" [ ("Main.mf", t23_program "5") ]
  in
  Alcotest.check Alcotest.int "layer 1 first match" 5 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 first match" 5 (int_value value2)

let test_t43_full_view_single_evaluation () =
  let value1, value2 =
    assert_layers ~label:"t43" ~output:""
      [
        ( "Main.mf",
          {mf|
let flip : Ref Bool = ref_new false
let calls : Ref Int = ref_new 0

pub pattern Flip n : Int =
  view x ->
    let before = ref_get flip in
    ref_set flip (if before then false else true);
    ref_set calls (ref_get calls + 1);
    ((if before then `B x else `A x) : [ `A Int | `B Int ])

pub let pick (n : Int) : Int =
  match n with
  | Flip (`B n) -> n
  | Flip (`A n) -> n

pub let main () : (Int, Int) = (pick 7, ref_get calls)
|mf}
        );
      ]
  in
  let check_pair label value =
    let elems = tuple_elems value in
    Alcotest.check Alcotest.int (label ^ " matched value") 7 (int_value elems.(0));
    Alcotest.check Alcotest.int (label ^ " view count") 1 (int_value elems.(1))
  in
  check_pair "layer 1" value1;
  check_pair "layer 2" value2

(* ------------------------------------------------------------------ *)
(* T40: recursive newtype deriving across both layers                  *)
(* ------------------------------------------------------------------ *)

let test_t40_recursive_newtype_once_cell () =
  let value1, value2 =
    assert_layers ~label:"t40" ~output:""
      [
        ( "Main.mf",
          {mf|
pub newtype IntTree = IntTree (List IntTree) deriving (Eq)

pub let build (depth : Int) : IntTree =
  if depth == 0 then IntTree Nil
  else IntTree (Cons (build (depth - 1)) Nil)

pub let main () : Int =
  let left = build 120 in
  let right = build 120 in
  if eq left right then 42 else 0
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "layer 1 recursive eq" 42 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 recursive eq" 42 (int_value value2)

(* ------------------------------------------------------------------ *)
(* Deep tail recursion: direct and mutual at 100_000                   *)
(* ------------------------------------------------------------------ *)

let test_tco_direct_100k () =
  let value1, value2 =
    assert_layers ~label:"tco direct" ~output:""
      [
        ( "Main.mf",
          {mf|
pub let count (n : Int) (acc : Int) : Int =
  if n == 0 then acc else count (n - 1) (acc + 1)

pub let main () : Int = count 100000 0
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "layer 1 direct tail recursion" 100000 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 direct tail recursion" 100000 (int_value value2)

let test_tco_mutual_100k () =
  let value1, value2 =
    assert_layers ~label:"tco mutual" ~output:""
      [
        ( "Main.mf",
          {mf|
pub let even (n : Int) : Bool =
  if n == 0 then true else odd (n - 1)

pub let odd (n : Int) : Bool =
  if n == 0 then false else even (n - 1)

pub let main () : Bool = even 100000
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.bool "layer 1 mutual tail recursion" true (bool_value value1);
  Alcotest.check Alcotest.bool "layer 2 mutual tail recursion" true (bool_value value2)

(* ------------------------------------------------------------------ *)
(* Open dispatch with extend/override, and Any unpacking               *)
(* ------------------------------------------------------------------ *)

let test_open_extend_override () =
  let base =
    {mf|
pub type Shape = Circle

pub val area : forall (a : Type). TypeRep a => a -> Int

pub open area x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0

pub val g : forall (a : Type). TypeRep a => a -> Int

pub open g x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0
|mf}
  in
  let extension =
    {mf|
use Base { area }

pub type Box = MkBox

extend Base.area =
  | (type Box, _) -> 7
|mf}
  in
  let main =
    {mf|
use Base { area, g, Shape(..) }
use Ext { Box(..) }

override Base.g =
  | forall t. (type t, _) -> 9

pub let main () : Int =
  if eq (area (MkBox)) 7 then
    if eq (area Circle) 0 then
      if eq (g 1) 9 then
        if eq (g "x") 9 then 42 else 0
      else 0
    else 0
  else 0
|mf}
  in
  let value1, value2 =
    assert_layers ~label:"dispatch"
      [ ("Base.mf", base); ("Ext.mf", extension); ("Main.mf", main) ]
  in
  Alcotest.check Alcotest.int "layer 1 dispatch" 42 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 dispatch" 42 (int_value value2)

let test_any_pack_unpack () =
  let value1, value2 =
    assert_layers ~label:"any" ~output:""
      [
        ( "Main.mf",
          {mf|
pub newtype UserId = UserId Int

impl Show UserId = { show = fun _ -> "user" }

pub let render (item : Any { Show }) : String =
  match item with
  | forall t. Any (type t, x) -> show x

pub let main () : Int =
  let items : List (Any { Show }) =
    Cons (pack 41) (Cons (pack "hi") (Cons (pack (UserId 7)) Nil))
  in
  match items with
  | Cons first rest ->
      if eq (render first) "41" then
        (match rest with
        | Cons second after_second ->
            if eq (render second) "hi" then
              (match after_second with
              | Cons third _ -> if eq (render third) "user" then 42 else 0
              | Nil -> 0)
            else 0
        | Nil -> 0)
      else 0
  | Nil -> 0
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "layer 1 Any unpack" 42 (int_value value1);
  Alcotest.check Alcotest.int "layer 2 Any unpack" 42 (int_value value2)

(* ------------------------------------------------------------------ *)
(* T10: world CAS — a stale upgrade is discarded without side effects  *)
(* ------------------------------------------------------------------ *)

let t10_source = {mf|
pub let value : Int = 7

pub let main () : Int = value * 6
|mf}

let compile_modules source =
  match Driver.compile_lowered [ ("Main.mf", source) ] with
  | Ok compiled -> compiled.Driver.modules
  | Error diagnostic -> Alcotest.failf "compile_lowered failed:\n%s" (rendered diagnostic)

let test_t10_stale_upgrade_discards () =
  let modules = compile_modules t10_source in
  let world1 = World.create () in
  let loader = Native_loader.create world1 in
  let world2 = World.create () in
  Native_loader.set_active_world loader world2;
  ( match Native_loader.upgrade_world loader ~source_world_id:world1.World.id modules with
  | Ok Native_loader.Stale_discarded -> ()
  | Ok (Native_loader.Upgraded { cmxs_bytes }) ->
      Alcotest.failf "expected Stale_discarded, got an upgrade of %d bytes" cmxs_bytes
  | Ok Native_loader.Budget_exceeded ->
      Alcotest.fail "expected Stale_discarded, got Budget_exceeded"
  | Error diagnostic -> Alcotest.failf "stale upgrade failed:\n%s" (rendered diagnostic)
  );
  List.iter
    (fun name ->
      match World.global world2 ("Main", name) with
      | None -> ()
      | Some value ->
          Alcotest.failf "stale upgrade leaked global Main.%s = %s" name (Value.show value)
    )
    [ "value"; "main" ]

(* ------------------------------------------------------------------ *)
(* Budget rejection and a successful upgrade                           *)
(* ------------------------------------------------------------------ *)

let test_budget_rejection_and_successful_upgrade () =
  let modules = compile_modules t10_source in
  (* A one-byte budget rejects the plugin before it is loaded. *)
  let budget_world = World.create () in
  let budgeted = Native_loader.create ~max_cmxs_bytes:1 budget_world in
  ( match
      Native_loader.upgrade_world budgeted ~source_world_id:budget_world.World.id modules
    with
  | Ok Native_loader.Budget_exceeded -> ()
  | Ok (Native_loader.Upgraded { cmxs_bytes }) ->
      Alcotest.failf "expected Budget_exceeded, got an upgrade of %d bytes" cmxs_bytes
  | Ok Native_loader.Stale_discarded ->
      Alcotest.fail "expected Budget_exceeded, got Stale_discarded"
  | Error diagnostic -> Alcotest.failf "budgeted upgrade failed:\n%s" (rendered diagnostic)
  );
  ( match World.global budget_world ("Main", "main") with
  | None -> ()
  | Some value ->
      Alcotest.failf "budget rejection leaked Main.main = %s" (Value.show value)
  );
  (* Layer 1 on the same source is unaffected by the budget. *)
  let value1, _ = layer1 [ ("Main.mf", t10_source) ] in
  Alcotest.check Alcotest.int "layer 1 unaffected" 42 (int_value value1);
  (* A default budget accepts the same modules. *)
  let world = World.create () in
  let loader = Native_loader.create world in
  let cmxs_bytes =
    match Native_loader.upgrade_world loader ~source_world_id:world.World.id modules with
    | Ok (Native_loader.Upgraded { cmxs_bytes }) -> cmxs_bytes
    | Ok Native_loader.Stale_discarded ->
        Alcotest.fail "expected an upgrade, got Stale_discarded"
    | Ok Native_loader.Budget_exceeded ->
        Alcotest.fail "expected an upgrade, got Budget_exceeded"
    | Error diagnostic -> Alcotest.failf "upgrade failed:\n%s" (rendered diagnostic)
  in
  Alcotest.check Alcotest.bool "plugin has a size" true (cmxs_bytes > 0);
  match Eval.run_world ~entry:"Main" (Native_loader.active_world loader) with
  | value -> Alcotest.check Alcotest.int "upgraded world main" 42 (int_value value)
  | exception Eval.Runtime_error (_, message) ->
      Alcotest.failf "upgraded world raised: %s" message

(* ------------------------------------------------------------------ *)
(* REPL: a scripted, non-interactive session                           *)
(* ------------------------------------------------------------------ *)

let test_repl_session () =
  let lines =
    ref
      [
        "let x = 20"; "x + 22"; ":type x"; "let bad = ("; "x"; ":reset"; "x + 1"; ":quit";
      ]
  in
  let read_line () =
    match !lines with
    | [] -> None
    | line :: rest ->
        lines := rest;
        Some line
  in
  let buffer = Buffer.create 256 in
  Repl.run ~print:(Buffer.add_string buffer) ~read_line ();
  let output = Buffer.contents buffer in
  check_contains "repl evaluation" "42 : Int" output;
  check_contains "repl binds x" "20 : Int" output;
  check_contains "repl :type" "Int" output;
  (* The malformed declaration reports an error but leaves [x] bound. *)
  let error_index =
    match find_substring "error" output 0 with
    | Some index -> index
    | None -> Alcotest.failf "expected an error in REPL output:\n%s" output
  in
  let bound_after_error =
    match find_substring "20 : Int" output error_index with
    | Some index -> index
    | None -> Alcotest.failf "x was not usable after the bad declaration:\n%s" output
  in
  Alcotest.check Alcotest.bool "error precedes the surviving binding" true
    (error_index < bound_after_error);
  (* After :reset the session no longer binds [x]. *)
  let reset_index =
    match find_substring "reset" output 0 with
    | Some index -> index
    | None -> Alcotest.failf "expected a reset marker in REPL output:\n%s" output
  in
  let after_reset = String.sub output reset_index (String.length output - reset_index) in
  check_contains "post-reset evaluation fails" "error" after_reset;
  check_contains "post-reset error mentions x" "x" after_reset

(* ------------------------------------------------------------------ *)
(* CLI: `run --native` and piped `repl`                                *)
(* ------------------------------------------------------------------ *)

let command_output command =
  let channel = Unix.open_process_in command in
  let buffer = Buffer.create 512 in
  ( try
      while true do
        Buffer.add_string buffer (input_line channel);
        Buffer.add_char buffer '\n'
      done
    with End_of_file -> ()
  );
  let status = Unix.close_process_in channel in
  (Buffer.contents buffer, status)

let test_cli_native_run_and_repl () =
  let executable =
    Filename.concat (Filename.dirname Sys.executable_name) "../bin/main.exe"
  in
  if not (Sys.file_exists executable) then
    Alcotest.failf "missing CLI executable at %s" executable;
  let source_file = Filename.temp_file "mafuyu_native_repl" ".mf" in
  Fun.protect
    ~finally:(fun () -> try Sys.remove source_file with Sys_error _ -> ())
    (fun () ->
      Out_channel.with_open_bin source_file (fun channel ->
          Out_channel.output_string channel "pub let main () : Int = 42\n"
      );
      let run_command =
        Filename.quote executable ^ " run --native " ^ Filename.quote source_file
      in
      let run_output, run_status = command_output run_command in
      ( match run_status with
      | Unix.WEXITED 0 -> ()
      | status ->
          Alcotest.failf "CLI native run failed (%s):\n%s"
            ( match status with
            | Unix.WEXITED code -> Printf.sprintf "exit %d" code
            | Unix.WSIGNALED signal -> Printf.sprintf "signal %d" signal
            | Unix.WSTOPPED signal -> Printf.sprintf "stopped %d" signal
            )
            run_output
      );
      check_contains "CLI native run prints 42" "42" run_output;
      let repl_command =
        Printf.sprintf "echo '1 + 41' | %s repl" (Filename.quote executable)
      in
      let repl_output, repl_status = command_output repl_command in
      ( match repl_status with
      | Unix.WEXITED 0 -> ()
      | status ->
          Alcotest.failf "CLI repl failed (%s):\n%s"
            ( match status with
            | Unix.WEXITED code -> Printf.sprintf "exit %d" code
            | Unix.WSIGNALED signal -> Printf.sprintf "signal %d" signal
            | Unix.WSTOPPED signal -> Printf.sprintf "stopped %d" signal
            )
            repl_output
      );
      check_contains "CLI repl prints a typed value" "42 : Int" repl_output
    )

(* ------------------------------------------------------------------ *)
(* Suite                                                               *)
(* ------------------------------------------------------------------ *)

let () =
  Alcotest.run "mafuyu native-repl"
    [
      ( "t7",
        [
          Alcotest.test_case "argument-order" `Quick
            test_t7_function_arguments_are_left_to_right;
          Alcotest.test_case "curried-application" `Quick
            test_t7_curried_application_effects_first;
          Alcotest.test_case "record-literal" `Quick
            test_t7_record_literal_order_and_slots;
        ]
      );
      ( "t23",
        [
          Alcotest.test_case "branch-order" `Quick test_t23_each_branch_evaluated_in_order;
          Alcotest.test_case "stops-after-success" `Quick
            test_t23_stops_after_first_success;
        ]
      );
      ( "t43",
        [
          Alcotest.test_case "full-view-once" `Quick test_t43_full_view_single_evaluation;
        ]
      );
      ( "t40",
        [
          Alcotest.test_case "recursive-newtype" `Quick
            test_t40_recursive_newtype_once_cell;
        ]
      );
      ( "tco",
        [
          Alcotest.test_case "direct-100k" `Quick test_tco_direct_100k;
          Alcotest.test_case "mutual-100k" `Quick test_tco_mutual_100k;
        ]
      );
      ( "dispatch",
        [
          Alcotest.test_case "open-extend-override" `Quick test_open_extend_override;
          Alcotest.test_case "any-pack-unpack" `Quick test_any_pack_unpack;
        ]
      );
      ( "native-upgrade",
        [
          Alcotest.test_case "stale-discard" `Quick test_t10_stale_upgrade_discards;
          Alcotest.test_case "budget-and-upgrade" `Quick
            test_budget_rejection_and_successful_upgrade;
        ]
      );
      ("repl", [ Alcotest.test_case "session" `Quick test_repl_session ]);
      ( "cli",
        [ Alcotest.test_case "native-run-and-repl" `Quick test_cli_native_run_and_repl ]
      );
    ]
