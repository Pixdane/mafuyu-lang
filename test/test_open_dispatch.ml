(* Phase 3b acceptance suite (IMPLEMENTATION_SPEC.md §4.2).

   Everything here is end-to-end through [Driver.check_sources] / [Driver.run_sources],
   so it exercises the static open-dispatch guards, the World-wide Robinson closure, the
   lowering of node handlers and the two-stage runtime dispatcher together. *)

open Mafuyu_lang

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

let check_error ?(phases = []) sources =
  match Driver.check_sources sources with
  | Ok modules ->
      let names =
        modules
        |> List.map (fun (module_ : Driver.checked_module) -> module_.name)
        |> String.concat ", "
      in
      Alcotest.failf "expected a diagnostic, but [%s] checked successfully" names
  | Error diagnostic ->
      ( match phases with
      | [] -> ()
      | expected ->
          if not (List.exists (fun phase -> phase = diagnostic.Diagnostic.phase) expected)
          then
            Alcotest.failf "unexpected diagnostic phase %s:\n%s"
              (phase_name diagnostic.Diagnostic.phase)
              (rendered diagnostic)
      );
      diagnostic

let contains text fragment =
  let contains =
    let length = String.length fragment in
    let rec search index =
      index + length <= String.length text
      && (String.sub text index length = fragment || search (index + 1))
    in
    length = 0 || search 0
  in
  contains

let check_error_contains ?phases sources fragment =
  let diagnostic = check_error ?phases sources in
  let message = rendered diagnostic in
  if not (contains message fragment) then
    Alcotest.failf "expected diagnostic containing %S, got:\n%s" fragment message

let run_sources sources =
  match Driver.run_sources sources with
  | Ok value -> value
  | Error diagnostic ->
      Alcotest.failf "expected a value, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let run_source source = run_sources [ ("main.mf", source) ]

let check_int expected value =
  match value with
  | Value.VInt number -> Alcotest.check Alcotest.int "runtime result" expected number
  | value -> Alcotest.failf "expected an Int, got %s" (Value.show value)

(* ------------------------------------------------------------------ *)
(* Two-stage dispatch semantics                                        *)
(* ------------------------------------------------------------------ *)

let test_two_dimensional_order_independence () =
  check_int 42
    (run_source
       {mf|
pub type Asteroid = MkAsteroid
pub type Spaceship = MkSpaceship
pub type Station = MkStation

pub val collide : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open collide x y : Int =
  match (type a, x, type b, y) with
  | (type Asteroid, _, type Spaceship, _) -> 1
  | (type Asteroid, _, type Asteroid, _) -> 2
  | (type Station, _, type Station, _) -> 3
  | forall t. (type Asteroid, _, type t, _) -> 4
  | forall t. (type t, _, type Asteroid, _) -> 5
  | forall t u. (type t, _, type u, _) -> 6

pub let main () : Int =
  let asteroid = MkAsteroid in
  let ship = MkSpaceship in
  let station = MkStation in
  if eq (collide asteroid ship) 1 then
    if eq (collide ship asteroid) 5 then
      if eq (collide asteroid asteroid) 2 then
        if eq (collide station station) 3 then
          if eq (collide ship ship) 6 then
            if eq (collide asteroid station) 4 then 42 else 0
          else 0
        else 0
      else 0
    else 0
  else 0
|mf}
    )

let test_diagonal_node () =
  check_int 42
    (run_source
       {mf|
pub type Box = MkBox
pub type Ship = MkShip

pub val collide : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open collide x y : Int =
  match (type a, x, type b, y) with
  | forall t. (type t, _, type t, _) -> 1
  | forall t u. (type t, _, type u, _) -> 2

pub let main () : Int =
  if eq (collide MkBox MkBox) 1 then
    if eq (collide MkBox MkShip) 2 then
      if eq (collide MkShip MkShip) 1 then 42 else 0
    else 0
  else 0
|mf}
    )

let test_newtype_and_compound_types () =
  check_int 42
    (run_source
       {mf|
pub newtype UserId = UserId Int

pub val tag : forall (a : Type). TypeRep a => a -> Int

pub open tag x : Int =
  match (type a, x) with
  | (type (List Int), _) -> 1
  | forall t. (type (List t), _) -> 2
  | (type #{ x : Int }, _) -> 3
  | (type UserId, _) -> 4
  | (type Int, _) -> 5
  | forall t. (type t, _) -> 0

pub let main () : Int =
  let numbers : List Int = Cons 1 (Cons 2 Nil) in
  let names : List String = Cons "a" Nil in
  if eq (tag numbers) 1 then
    if eq (tag names) 2 then
      if eq (tag (#{ x = 1 })) 3 then
        if eq (tag (UserId 7)) 4 then
          if eq (tag 7) 5 then
            if eq (tag "seven") 0 then 42 else 0
          else 0
        else 0
      else 0
    else 0
  else 0
|mf}
    )

let test_wildcard_root_node () =
  check_int 42
    (run_source
       {mf|
pub val f : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open f x y : Int =
  match (type a, x, type b, y) with
  | (_, _, _, _) -> 5

pub let main () : Int = if eq (f 1 2) 5 then 42 else 0
|mf}
    )

let test_group_local_value_clauses () =
  check_int 42
    (run_source
       {mf|
pub type Asteroid = MkAsteroid Int
pub type Spaceship = MkSpaceship Bool

pub val collide : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open collide x y : Int =
  match (type a, x, type b, y) with
  | (type Asteroid, MkAsteroid 0, type Spaceship, _) -> 1
  | (type Asteroid, _, type Spaceship, _) -> 2
  | forall t u. (type t, _, type u, _) -> 0

pub let main () : Int =
  if eq (collide (MkAsteroid 0) (MkSpaceship true)) 1 then
    if eq (collide (MkAsteroid 9) (MkSpaceship false)) 2 then 42 else 0
  else 0
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Static completeness guards                                          *)
(* ------------------------------------------------------------------ *)

let test_missing_root_node () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | (type Int, _) -> 1
|mf}
      );
    ]
    "all-wildcard root node"

let test_missing_intersection () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub type A = MkA
pub type B = MkB

pub val f : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open f x y : Int =
  match (type a, x, type b, y) with
  | forall t. (type A, _, type t, _) -> 1
  | forall t. (type t, _, type B, _) -> 2
  | forall t u. (type t, _, type u, _) -> 0
|mf}
      );
    ]
    "not closed under intersection"

let test_group_coverage_is_independent () =
  check_error_contains ~phases:[ Diagnostic.Pattern ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 1
  | forall t. (type t, _) -> 2
|mf}
      );
    ]
    "unreachable"

let test_missing_typerep_premise () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). a -> Int

pub open f x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0
|mf}
      );
    ]
    "TypeRep"

let test_free_pattern_variable_is_rejected () =
  check_error_contains ~phases:[ Diagnostic.Kind ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | (type t, _) -> 0
|mf}
      );
    ]
    "unbound type variable"

let test_root_needs_distinct_wildcards () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub val f : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open f x y : Int =
  match (type a, x, type b, y) with
  | forall t. (type t, _, type t, _) -> 1
|mf}
      );
    ]
    "root node"

(* ------------------------------------------------------------------ *)
(* Cross-module extend and override                                    *)
(* ------------------------------------------------------------------ *)

let base_module =
  {mf|
pub type Shape = Circle

pub val area : forall (a : Type). TypeRep a => a -> Int

pub open area x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0
|mf}

let test_cross_module_extend_registers () =
  check_int 42
    (run_sources
       [
         ("Base.mf", base_module);
         ( "Ext.mf",
           {mf|
use Base { area }

pub type Box = MkBox

extend Base.area =
  | (type Box, _) -> 7
|mf}
         );
         ( "Main.mf",
           {mf|
use Base { area, Shape(..) }
use Ext { Box(..) }

pub let main () : Int =
  if eq (area (MkBox)) 7 then
    if eq (area Circle) 0 then 42 else 0
  else 0
|mf}
         );
       ]
    )

let test_root_cross_disambiguation_node () =
  check_int 42
    (run_sources
       [
         ( "Base.mf",
           {mf|
pub type A = MkA
pub type B = MkB

pub val f : forall a b. (TypeRep a, TypeRep b) => a -> b -> Int

pub open f x y : Int =
  match (type a, x, type b, y) with
  | forall t. (type A, _, type t, _) -> 1
  | forall t. (type t, _, type B, _) -> 2
  | forall t u. (type t, _, type u, _) -> 0
|mf}
         );
         ( "Main.mf",
           {mf|
use Base { f, A(..), B(..) }

extend Base.f =
  | (type A, _, type B, _) -> 3

pub let main () : Int =
  if eq (f MkA MkB) 3 then
    if eq (f MkA MkA) 1 then
      if eq (f MkB MkB) 2 then 42 else 0
    else 0
  else 0
|mf}
         );
       ]
    )

let test_override_replaces_node_clauses () =
  check_int 42
    (run_source
       {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | (type Int, _) -> 1
  | forall t. (type t, _) -> 0

override f =
  | forall t. (type t, _) -> 9

pub let main () : Int =
  if eq (f 1) 1 then
    if eq (f "x") 9 then 42 else 0
  else 0
|mf}
    )

let test_extend_rejects_existing_node () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0

extend f =
  | forall t. (type t, _) -> 1
|mf}
      );
    ]
    "already exists"

let test_library_extend_needs_owned_type () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ("Base.mf", base_module);
      ( "Mid.mf",
        {mf|
use Base { area, Shape }

pub type Other = MkOther

extend Base.area =
  | (type Shape, _) -> 5
|mf}
      );
      ( "Main.mf",
        {mf|
use Base { area, Shape(..) }
use Mid { Other(..) }

pub let main () : Int = if eq (area Circle) 5 then 42 else 0
|mf}
      );
    ]
    "own a nominal constructor"

let test_public_open_rejects_private_type () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ("Base.mf", base_module);
      ( "Hidden.mf",
        {mf|
use Base { area }

type Hidden = MkHidden

extend Base.area =
  | (type Hidden, _) -> 1
|mf}
      );
      ( "Main.mf",
        {mf|
use Base { area, Shape(..) }
use Hidden { }

pub let main () : Int = if eq (area Circle) 0 then 42 else 0
|mf}
      );
    ]
    "private"

let test_override_requires_root () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ("Base.mf", base_module);
      ( "Mid.mf",
        {mf|
use Base { area }

override Base.area =
  | forall t. (type t, _) -> 1
|mf}
      );
      ( "Main.mf",
        {mf|
use Base { area, Shape(..) }
use Mid { }

pub let main () : Int = if eq (area Circle) 1 then 42 else 0
|mf}
      );
    ]
    "root entry module"

let test_override_requires_existing_node () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0

override f =
  | (type Int, _) -> 1
|mf}
      );
    ]
    "does not exist"

let test_override_twice_is_rejected () =
  check_error_contains ~phases:[ Diagnostic.Type ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0

override f =
  | forall t. (type t, _) -> 1

override f =
  | forall t. (type t, _) -> 2
|mf}
      );
    ]
    "already overridden"

let test_override_group_still_checked () =
  check_error_contains ~phases:[ Diagnostic.Pattern ]
    [
      ( "main.mf",
        {mf|
pub val f : forall (a : Type). TypeRep a => a -> Int

pub open f x : Int =
  match (type a, x) with
  | forall t. (type t, _) -> 0

override f =
  | forall t. (type t, _) -> 1
  | forall t. (type t, _) -> 2
|mf}
      );
    ]
    "unreachable"

(* ------------------------------------------------------------------ *)
(* Suite                                                               *)
(* ------------------------------------------------------------------ *)

let cases =
  [
    ( "dispatch",
      [
        Alcotest.test_case "two-dimensional-order" `Quick
          test_two_dimensional_order_independence;
        Alcotest.test_case "diagonal-node" `Quick test_diagonal_node;
        Alcotest.test_case "newtype-and-compound" `Quick test_newtype_and_compound_types;
        Alcotest.test_case "wildcard-root" `Quick test_wildcard_root_node;
        Alcotest.test_case "group-local-clauses" `Quick test_group_local_value_clauses;
      ]
    );
    ( "guards",
      [
        Alcotest.test_case "missing-root" `Quick test_missing_root_node;
        Alcotest.test_case "missing-intersection" `Quick test_missing_intersection;
        Alcotest.test_case "group-coverage" `Quick test_group_coverage_is_independent;
        Alcotest.test_case "missing-typerep" `Quick test_missing_typerep_premise;
        Alcotest.test_case "root-distinct-wildcards" `Quick
          test_root_needs_distinct_wildcards;
        Alcotest.test_case "free-capture" `Quick test_free_pattern_variable_is_rejected;
      ]
    );
    ( "modules",
      [
        Alcotest.test_case "extend-registers" `Quick test_cross_module_extend_registers;
        Alcotest.test_case "root-cross-node" `Quick test_root_cross_disambiguation_node;
        Alcotest.test_case "override" `Quick test_override_replaces_node_clauses;
        Alcotest.test_case "extend-existing" `Quick test_extend_rejects_existing_node;
        Alcotest.test_case "library-ownership" `Quick test_library_extend_needs_owned_type;
        Alcotest.test_case "private-leak" `Quick test_public_open_rejects_private_type;
        Alcotest.test_case "override-root-only" `Quick test_override_requires_root;
        Alcotest.test_case "override-missing-node" `Quick
          test_override_requires_existing_node;
        Alcotest.test_case "override-twice" `Quick test_override_twice_is_rejected;
        Alcotest.test_case "override-coverage" `Quick test_override_group_still_checked;
      ]
    );
  ]

let () = Alcotest.run "mafuyu open-dispatch" cases
