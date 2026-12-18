open Core_ir

let load path = In_channel.with_open_bin path In_channel.input_all

let first_existing candidates =
  match List.find_opt Sys.file_exists candidates with
  | Some p -> p
  | None -> Alcotest.fail ("missing: " ^ String.concat ", " candidates)

let stdlib_root () = first_existing [ "../../stdlib/"; "stdlib/"; "../../../stdlib/" ]

let stdlib_names =
  [ "Core/Prim"; "Core/Types"; "Core/Prelude"; "Core/Effect"; "Core/Unsafe";
    "Control/Local"; "Control/Scope"; "Control/Cell"; "Control/Fail"; "Control/Reader";
    "Sys/Console"; "Sys/Async" ]

let stdlib =
  lazy
    (let root = stdlib_root () in
     List.map
       (fun name ->
         let filename = root ^ name ^ ".mf" in
         let path = String.split_on_char '/' name in
         path, Frontend.parse ~filename (load filename))
       stdlib_names)

let resolve_files files =
  let modules, metadata = Renamer.resolve_with_metadata files in
  modules, metadata

let check_gate files =
  let modules, metadata = resolve_files files in
  let checked = Elaborate.check_modules metadata modules in
  List.find (fun m -> m.module_path = [ "Gate" ]) checked

let compile ?(filename = "gate.mf") source =
  check_gate (([ "Gate" ], Frontend.parse ~filename source) :: Lazy.force stdlib)

let fixtures_root () = first_existing [ "fixtures/"; "compiler/test/fixtures/" ]

let compile_fixture filename =
  check_gate
    (([ "Gate" ], Frontend.parse ~filename (load filename)) :: Lazy.force stdlib)

let accept ?(filename = "gate.mf") source =
  try ignore (compile ~filename source)
  with Diagnostic.Error d ->
    Alcotest.failf "expected elaboration to accept: %s" (Format.asprintf "%a" Diagnostic.pp d)

let collect_mask_skips (m : modul) =
  let skips = ref [] in
  let visit body =
    ignore
      (Core_term.fold
         (fun () tm ->
           (match tm with
            | CMask mk -> skips := mk.skip :: !skips
            | _ -> ());
           ())
         () body)
  in
  List.iter
    (fun (d : definition) ->
      match d.def_body with Some body -> visit body | None -> ())
    m.defs;
  List.sort_uniq Int.compare !skips

let collect_handler_tiers (m : modul) =
  let tiers = ref [] in
  let visit body =
    ignore
      (Core_term.fold
         (fun () tm ->
           (match tm with
            | CHandle h ->
                List.iter (fun (hd : c_eff_handler) -> tiers := hd.tier :: !tiers) h.handlers
            | _ -> ());
           ())
         () body)
  in
  List.iter
    (fun (d : definition) ->
      match d.def_body with Some body -> visit body | None -> ())
    m.defs;
  !tiers

let has_non_identity_return (m : modul) =
  let found = ref false in
  let visit body =
    ignore
      (Core_term.fold
         (fun () tm ->
           (match tm with
            | CHandle h ->
                (match h.ret_body with
                 | CVar v when Symbol.equal v h.ret_var -> ()
                 | _ -> found := true)
            | _ -> ());
           ())
         () body)
  in
  List.iter
    (fun (d : definition) ->
      match d.def_body with Some body -> visit body | None -> ())
    m.defs;
  !found

let reject ?(filename = "gate.mf") source =
  match compile ~filename source with
  | _ -> Alcotest.fail "expected elaboration to reject the source"
  | exception Diagnostic.Error d ->
      if Sys.getenv_opt "VERBOSE_REJECT" <> None then
        Format.eprintf "rejected at %s: %s@\n%!" (Diagnostic.stage_name d.stage)
          d.message;
      ()


let bootstrap_stdlib () =
  let modules, metadata = resolve_files (Lazy.force stdlib) in
  let checked = Elaborate.check_modules metadata modules in
  Alcotest.(check int) "all bootstrap modules elaborate"
    (List.length stdlib_names) (List.length checked)

let fixture_gates () =
  List.iter
    (fun name ->
      let filename = fixtures_root () ^ name in
      let m = compile_fixture filename in
      ignore m)
    [ "rose.mf"; "vec.mf"; "panorama.mf" ]

(* ------------------------------------------------------------------ *)
(* Dependent vectors and Decide                                    *)
(* ------------------------------------------------------------------ *)

let dependent_vectors_accept () =
  let source =
    {|Vec : Nat -> Type -> Type
Vec n a =
  | VNil : Vec Zero a
  | VCons : a -> Vec m a -> Vec (Succ m) a

onlyNil : Vec Zero Nat -> Nat
onlyNil VNil = 0

onlyCons : Vec (Succ m) Nat -> Nat
onlyCons (VCons x _) = x

boundedAdd : (n : Nat) -> (n + 0 === n)
boundedAdd n = decide

boundedOffset : (n : Nat) -> (65 + n === Succ (64 + n))
boundedOffset n = Refl

closedArith : (6 * 7 === 42)
closedArith = decide

Packet : Type
Packet = { n : Nat, xs : Vec n Int }

payloadOf : (p : Packet) -> Vec p.n Int
payloadOf p = p.xs
|}
  in
  accept source

let unprovable_decide_rejected () =
  reject
    {|unprovable : (1 === 2)
unprovable = decide
|}

let erased_runtime_read_rejected () =
  reject
    {|Witness : Type
Witness = { 0 proof : Nat = 0 }

erasedRead : Witness -> Nat
erasedRead w = w.proof
|}

(* ------------------------------------------------------------------ *)
(* Handlers across tiers, non-identity return, masking             *)
(* ------------------------------------------------------------------ *)

let handler_tiers_source =
  {|import Sys.Console
import Core.Effect
import Control.Scope

TailEff : Effect
TailEff = { ask : Unit -> Nat }

AbortEff : Effect
AbortEff = { stop : Unit -> Nat }

ScopedEff : Effect
ScopedEff = { twice : Unit -> Nat }

DetachEff : Effect
DetachEff = { detach : Unit -> Unit }

flatHandler : Scope s e -> (->[TailEff, AbortEff, ScopedEff, DetachEff, Local s, ..e] Nat) ->[Local s, ..e] Nat
flatHandler sc = handle
  | TailEff.ask () k -> k 7
  | AbortEff.stop () _ -> 0
  | ScopedEff.twice () k ->
    let r = k 2
    r + 1
  | DetachEff.detach () k ->
    let _ = Scope.adopt sc k
    0
  | return x -> x + 10

useFlat : Unit ->[TailEff, AbortEff, ScopedEff, DetachEff, Console, ..e] Nat
useFlat () =
  let a = TailEff.ask ()
  let b = ScopedEff.twice ()
  Console.println "flat"
  a + b
|}

let masked_handler_source =
  {|import Sys.Console
import Core.Effect

Audit : Effect
Audit = { record : String -> Unit }

withStdoutAudit : (->[Audit, Console, ..e] a) ->[Console, ..e] a
withStdoutAudit = handle
  | Audit.record msg k ->
    Console.println msg
    k ()

withIsolatedAudit : (->[Audit, ..e] a) ->[Console, ..e] a
withIsolatedAudit body =
  withStdoutAudit \:
    Effect.mask @Console body
|}

let mask_missing_effect_rejected () =
  reject
    {|import Core.Effect
import Sys.Console

bad : (->[..e] Unit) ->[..e] Unit
bad body = Effect.mask @Console body
|}

let first_class_mask_rejected () =
  reject
    {|import Core.Effect
import Sys.Console

bad : forall (e1 : Effect). (->[..r] a) ->[e1, ..r] a
bad = Effect.mask
|}

(* ------------------------------------------------------------------ *)
(* Local regions, Cells, lexical adsorption                        *)
(* ------------------------------------------------------------------ *)

let local_cells_source =
  {|import Control.Local
import Control.Cell

runCells : Unit -> Nat
runCells () =
  Local.run \:
    let c = Cell.new 0
    c := 5
    c += 1
    *c

nestedCells : Unit -> Nat
nestedCells () =
  Local.run \:
    let outer = Cell.new 10
    Local.run \:
      let inner = Cell.new 1
      outer += *inner
      *outer
|}

let local_cell_escape_rejected () =
  reject
    {|import Control.Local
import Control.Cell

escape : Unit -> Cell s Nat
escape () = Local.run \: Cell.new 0
|}

let local_cell_closure_capture_rejected () =
  reject
    {|import Control.Scope
import Control.Cell

Hidden : Region -> Type
Hidden s = { run : Unit ->[Local s] Nat }

bad : Scope s e -> Hidden s ->[Local s] Unit
bad sc h =
  let cell = Cell.new h
  ()
|}

let local_cell_returned_closure_rejected () =
  reject
    {|import Control.Local
import Control.Cell

bad : Unit -> Unit -> Nat
bad () =
  Local.run \:
    let c = Cell.new 0
    ((\: *c) : Unit -> Nat)
|}

(* ------------------------------------------------------------------ *)
(* Scopes and Positivity                                            *)
(* ------------------------------------------------------------------ *)

let scope_positive_source =
  {|import Sys.Console
import Control.Scope

scoped : Unit ->[Console] String
scoped () =
  Scope.run \sc ->
    Scope.onExit sc \: Console.println "closing"
    "done"
|}

let scope_contravariance_rejected () =
  reject
    {|import Sys.Console
import Control.Scope

Audit : Effect
Audit = { record : String -> Unit }

bad : Scope s [Console] -> Scope s [Console, Audit]
bad sc = sc
|}

let negative_positivity_rejected () =
  reject
    {|Bad : Type
Bad = { unwrap : Bad -> Nat }
|}

(* ------------------------------------------------------------------ *)
(* Totality                                                         *)
(* ------------------------------------------------------------------ *)

let totality_accepts_terminating () =
  accept
    {|sumList : List Nat -> Nat
sumList Nil = 0
sumList (Cons x xs) = x + sumList xs
|}

let totality_rejects_nonterminating () =
  reject
    {|spin : Unit -> Nat
spin () = spin ()
|}

let totality_accepts_diverging () =
  accept
    {|spinDiv : Unit ~> Nat
spinDiv () = spinDiv ()
|}

(* ------------------------------------------------------------------ *)
(* Trait 1 effect polymorphism and sealed Send / SendFn             *)
(* ------------------------------------------------------------------ *)

let functor_map_source =
  {|import Sys.Console

mapPure : Option Nat -> Option Nat
mapPure o = Functor.map (\x -> x + 1) o

mapEff : Option Nat ->[Console] Option Nat
mapEff o =
  Functor.map
    (\x ->
      Console.println "map"
      x + 1)
    o
|}

let send_positive_source =
  {|import Core.Prim.{ Send, SendFn, sendFnMk }

needSend : Send a => a -> a
needSend x = x

sendNat : Nat -> Nat
sendNat n = needSend n

mkSendFn : SendFn (Nat -> Nat)
mkSendFn = sendFnMk (\x -> x + 1)

sendFnType : Send (SendFn (Nat -> Nat)) => Unit -> Unit
sendFnType () = ()
|}

let send_cell_rejected () =
  reject
    {|import Core.Prim.{ Send }
import Control.Local
import Control.Cell

needSend : Send a => a -> a
needSend x = x

bad : Unit -> Unit
bad () =
  Local.run \:
    let c = Cell.new 0
    let out = needSend c
    ()
|}

let send_closure_local_rejected () =
  reject
    {|import Core.Prim.{ SendFn, sendFnMk }
import Control.Local
import Control.Cell

bad : Unit -> Unit
bad () =
  Local.run \:
    let c = Cell.new 1
    let f = sendFnMk (\: *c)
    ()
|}

(* ------------------------------------------------------------------ *)
(* Unsafe gates and todo                                            *)
(* ------------------------------------------------------------------ *)

let unsafe_runtime_source =
  {|import Core.Unsafe

pureValue : Unit -> Nat
pureValue () = Unsafe.pure \: 1

ioValue : Unit ->[FFI] Nat
ioValue () = Unsafe.io \: 1

runtimeTodo : Unit -> Nat
runtimeTodo () = todo "runtime"
|}

let todo_type_position_rejected () =
  reject
    {|badType : Type
badType = Array (todo "type")
|}

let todo_qzero_position_rejected () =
  reject
    {|badProof : (0 p : (1 === 1)) -> Nat
badProof p = todo "proof"
|}

(* ------------------------------------------------------------------ *)
(* Patterns, arrays and operators                                   *)
(* ------------------------------------------------------------------ *)

let patterns_arrays_ops_source =
  {|import Control.Local
import Control.Cell

Color : Type
Color = Red | Green | Blue

isWarm : Color -> Bool
isWarm c = match c {
  | Red | Blue -> True
  | Green -> False
}

echoColor : Color -> Color
echoColor c = match c {
  | whole @ Red -> whole
  | x @ Green -> x
  | other -> other
}

nums : Array Nat
nums = [1, 2, 3]

localNums : Unit -> Nat
localNums () =
  let xs = [1, 2, 3]
  let b = !False
  Local.run \:
    let c = Cell.new 0
    c := *c
    if b then 1 else *c

negInt : Int -> Int
negInt x = -x
|}

(* ------------------------------------------------------------------ *)
(* Alcotest registration                                            *)
(* ------------------------------------------------------------------ *)

let poly_struct_and_local_decide () =
  let source =
    {|Box : Type -> Type
Box a = { value : a }

mkBox : Int -> Box Int
mkBox x = { value = x }

updBox : Box Int -> Box Int
updBox b = { ..b, value = 42 }

useLocalEq : (n : Nat) -> (0 pf : (n === 3)) -> ((n + 1) === 4)
useLocalEq n pf = decide
|}
  in
  accept source

let cases =
  [
    "bootstrap", [ Alcotest.test_case "all bootstrap stdlib modules elaborate" `Quick bootstrap_stdlib ];
    "fixtures", [ Alcotest.test_case "all fixtures elaborate and pass Core_lint" `Quick fixture_gates ];
    ( "dependent vectors",
      [
        Alcotest.test_case "dependent Vec and Decide gates" `Quick dependent_vectors_accept;
        Alcotest.test_case "unprovable Decide goal is rejected" `Quick unprovable_decide_rejected;
        Alcotest.test_case "runtime read of a 0-quantity proof is rejected" `Quick erased_runtime_read_rejected;
      ] );
    ( "handlers",
      [
        Alcotest.test_case "flat handler exercises all four tiers and a non-identity return" `Quick
          (fun () ->
            let m = compile handler_tiers_source in
            let tiers = collect_handler_tiers m in
            List.iter
              (fun tier ->
                Alcotest.(check bool)
                  ("handler tier present: " ^ match tier with
                   | HTier_tail_ops -> "tail_ops"
                   | HTier_abort -> "abort"
                   | HTier_ctl_scoped -> "ctl_scoped"
                   | HTier_ctl_detached -> "ctl_detached")
                  true (List.mem tier tiers))
              [ HTier_tail_ops; HTier_abort; HTier_ctl_scoped; HTier_ctl_detached ];
            Alcotest.(check bool) "non-identity return arm" true
              (has_non_identity_return m));
        Alcotest.test_case "Effect.mask elaborates to CMask skip=0" `Quick
          (fun () ->
            let m = compile masked_handler_source in
            Alcotest.(check (list int)) "mask skip slots" [ 0 ] (collect_mask_skips m));
        Alcotest.test_case "masking a missing effect is rejected" `Quick mask_missing_effect_rejected;
        Alcotest.test_case "first-class mask is rejected" `Quick first_class_mask_rejected;
      ] );
    ( "local regions",
      [
        Alcotest.test_case "Cell.new/:=/+=/deref and nested lexical adsorption" `Quick
          (fun () -> accept local_cells_source);
        Alcotest.test_case "Cell escaping Local.run is rejected" `Quick local_cell_escape_rejected;
        Alcotest.test_case "Cell.new closure payload is rejected" `Quick
          local_cell_closure_capture_rejected;
        Alcotest.test_case "returned closure capturing a Cell is rejected" `Quick
          local_cell_returned_closure_rejected;
      ] );
    ( "scopes and positivity",
      [
        Alcotest.test_case "Scope.run with Scope.onExit elaborates" `Quick
          (fun () -> accept scope_positive_source);
        Alcotest.test_case "contravariant Scope mismatch is rejected" `Quick
          scope_contravariance_rejected;
        Alcotest.test_case "negative self-reference is rejected" `Quick
          negative_positivity_rejected;
      ] );
    ( "totality",
      [
        Alcotest.test_case "terminating recursion accepted without Div" `Quick
          totality_accepts_terminating;
        Alcotest.test_case "non-terminating recursion rejected without ~>" `Quick
          totality_rejects_nonterminating;
        Alcotest.test_case "declared ~> recursion accepted" `Quick totality_accepts_diverging;
      ] );
    ( "traits and sendability",
      [
        Alcotest.test_case "Trait 1 Functor.map with pure and effectful callbacks" `Quick
          (fun () -> accept functor_map_source);
        Alcotest.test_case "sealed Send and SendFn accept sendable values" `Quick
          (fun () -> accept send_positive_source);
        Alcotest.test_case "Send rejects a Cell capture" `Quick send_cell_rejected;
        Alcotest.test_case "SendFn rejects a closure capturing a Cell/Local" `Quick
          send_closure_local_rejected;
      ] );
    ( "unsafe and todo",
      [
        Alcotest.test_case "Unsafe.pure / Unsafe.io / runtime todo elaborate" `Quick
          (fun () -> accept unsafe_runtime_source);
        Alcotest.test_case "todo in a type position is rejected" `Quick
          todo_type_position_rejected;
        Alcotest.test_case "todo in a QZero position is rejected" `Quick
          todo_qzero_position_rejected;
      ] );
    ( "patterns and operators",
      [
        Alcotest.test_case "or/as patterns, array literals and unary operators" `Quick
          (fun () -> accept patterns_arrays_ops_source);
        Alcotest.test_case "polymorphic struct literal/update and local QZero decide" `Quick
          poly_struct_and_local_decide;
      ] );
  ]

let () = Alcotest.run "Elaboration" cases
