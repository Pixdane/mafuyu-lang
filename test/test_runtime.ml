(* Phase 1b acceptance suite (IMPLEMENTATION_SPEC.md §4).

   Exercises the shared pattern decision tree / LYG checks through
   [Driver.check_sources], the layered interpreter through
   [Driver.run_sources], and the runtime [Value] representation directly for
   the [uid = 0] and UTF-8 row invariants.

   Source snippets use only the Phase 1a surface syntax (single-declaration
   [type]/[let], SCC-recovered recursion, [pattern] / [view] / [view?]). *)

open Mafuyu_lang

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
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

let check_sources sources =
  match Driver.check_sources sources with
  | Ok modules -> modules
  | Error diagnostic ->
      Alcotest.failf "expected success, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let check_error ?(phases = []) sources =
  match Driver.check_sources sources with
  | Ok _ -> Alcotest.fail "expected a diagnostic, but the sources checked successfully"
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

let check_source source = check_sources [ ("main.mf", source) ]
let check_source_error ?phases source = check_error ?phases [ ("main.mf", source) ]

let run_sources ?print ?entry sources =
  match Driver.run_sources ?print ?entry sources with
  | Ok value -> value
  | Error diagnostic ->
      Alcotest.failf "expected a value, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let run_source source = run_sources [ ("main.mf", source) ]

let run_error ?entry sources =
  match Driver.run_sources ?entry sources with
  | Ok value ->
      Alcotest.failf "expected a runtime diagnostic, got value %s" (Value.show value)
  | Error diagnostic -> diagnostic

let capture ?entry sources =
  let buffer = Buffer.create 16 in
  let value = run_sources ~print:(Buffer.add_string buffer) ?entry sources in
  (value, Buffer.contents buffer)

let capture_source source = capture [ ("main.mf", source) ]

let fail_expected expected value =
  Alcotest.failf "expected %s, got %s" expected (Value.show value)

let int_value = function Value.VInt n -> n | value -> fail_expected "an Int" value

let string_value = function
  | Value.VString s -> s
  | value -> fail_expected "a String" value

let bool_value = function Value.VBool b -> b | value -> fail_expected "a Bool" value

let record_fields = function
  | Value.VRec { fields; _ } -> fields
  | value -> fail_expected "a record" value

let field_names fields =
  Array.to_list fields |> List.map (fun (id, _) -> Symbol.name_of_id id)

let value_name value = field_names (record_fields value)

let check_names expected value =
  Alcotest.check (Alcotest.list Alcotest.string) "field order" expected (value_name value)

let symbol name = Symbol.intern name
let value_int n = Value.literal (Core_ast.L_int (string_of_int n))
let value_string s = Value.literal (Core_ast.L_string s)

let check_uid expected value =
  Alcotest.check Alcotest.int "fresh uid" expected (Value.uid value)

let poly_parts = function
  | Value.VPolyVar { sym; depth; payload; _ } -> (sym, depth, payload)
  | value -> fail_expected "a polymorphic variant" value

(* ------------------------------------------------------------------ *)
(* T6: polymorphic recursion and scoped variables execute exactly      *)
(* ------------------------------------------------------------------ *)

let test_t6_runtime_eval () =
  let value =
    run_source
      {mf|
pub type Expr a =
  | LitInt : Int -> Expr Int
  | LitBool : Bool -> Expr Bool
  | If : Expr Bool -> Expr a -> Expr a -> Expr a

pub let eval (e : Expr a) : a =
  match e with
  | LitInt n -> n
  | LitBool b -> b
  | If cond yes no -> if eval cond then eval yes else eval no

pub let main () : Int =
  eval (If (LitBool true) (LitInt 42) (LitInt 0))
|mf}
  in
  Alcotest.check Alcotest.int "polymorphic eval" 42 (int_value value)

let test_t6_runtime_nested_loop () =
  let value =
    run_source
      {mf|
pub let outer (init : a) : Int =
  let rec loop (acc : List a) (n : Int) : List a =
    if n == 0 then acc else loop (Cons init acc) (n - 1)
  in
  let rec size (xs : List a) : Int =
    match xs with
    | Nil -> 0
    | Cons _ rest -> 1 + size rest
  in
  size (loop Nil 3)

pub let main () : Int = outer 7
|mf}
  in
  Alcotest.check Alcotest.int "nested loop length" 3 (int_value value)

(* ------------------------------------------------------------------ *)
(* T7: strict left-to-right ANF order and UTF-8 record slots           *)
(* ------------------------------------------------------------------ *)

let test_t7_function_arguments_are_left_to_right () =
  let value, output =
    capture_source
      {mf|
pub let f (a : Int) (b : Int) : Int = a + b

pub let main () : Int =
  f (print "A"; 1) (print "B"; 2)
|mf}
  in
  Alcotest.check Alcotest.string "print order" "AB" output;
  Alcotest.check Alcotest.int "sum" 3 (int_value value)

let test_t7_curried_application_effects_first_application () =
  let value, output =
    capture_source
      {mf|
pub let f (a : Int) : Int -> Int =
  (print "F"; fun (b : Int) -> a + b)

pub let main () : Int =
  f (print "A"; 1) (print "B"; 2)
|mf}
  in
  Alcotest.check Alcotest.string "first application before second argument" "AFB" output;
  Alcotest.check Alcotest.int "sum" 3 (int_value value)

let test_t7_record_literal_order_and_slots () =
  let value, output =
    capture_source
      {mf|
pub let main () : #{ a : Int, b : Int } =
  #{ b = (print "A"; 1), a = (print "B"; 2) }
|mf}
  in
  Alcotest.check Alcotest.string "record fields evaluate left to right" "AB" output;
  check_names [ "a"; "b" ] value;
  Alcotest.check Alcotest.int "b payload" 1 (int_value (Value.field value (symbol "b")));
  Alcotest.check Alcotest.int "a payload" 2 (int_value (Value.field value (symbol "a")))

let test_t7_row_extension_fields_before_base () =
  let value, output =
    capture_source
      {mf|
pub let main () : #{ a : Int, b : Int } =
  #{ b = (print "A"; 1) | (print "B"; #{ a = 2 }) }
|mf}
  in
  Alcotest.check Alcotest.string "extension fields before base" "AB" output;
  check_names [ "a"; "b" ] value;
  Alcotest.check Alcotest.int "base field a" 2 (int_value (Value.field value (symbol "a")));
  Alcotest.check Alcotest.int "extended field b" 1
    (int_value (Value.field value (symbol "b")))

let test_t7_anf_array_elements_are_left_to_right () =
  let module D = Decision_ir in
  let span = Span.initial "array.mf" in
  let at = D.at span in
  let elt mark n =
    at
      (D.Seq
         ( at
             (D.Apply
                (at (D.Var (D.Global ("Core", "print"))), at (D.Literal (L_string mark)))
             ),
           at (D.Literal (L_int n))
         )
      )
  in
  let core : D.modul =
    { name = "Core"; declarations = [ Builtin (("Core", "print"), "%print", span) ] }
  in
  let main : D.modul =
    {
      name = "Array";
      declarations =
        [
          Bindings
            (false, [ (("Array", "main"), at (Array [ elt "A" "1"; elt "B" "2" ])) ]);
        ];
    }
  in
  let output = Buffer.create 2 in
  match
    Eval.run ~print:(Buffer.add_string output) ~entry:"Array"
      (List.map Anf.lower [ core; main ])
  with
  | Ok (Value.VArray items) ->
      Alcotest.check Alcotest.string "array element effects" "AB" (Buffer.contents output);
      Alcotest.check (Alcotest.array Alcotest.int) "array elements" [| 1; 2 |]
        (Array.map int_value items)
  | Ok value -> fail_expected "an array" value
  | Error diagnostic -> Alcotest.fail (rendered diagnostic)

(* ------------------------------------------------------------------ *)
(* T12: polymorphic variant shadowing and explicit peel                *)
(* ------------------------------------------------------------------ *)

let test_t12_runtime_peel () =
  let value =
    run_source
      {mf|
pub let convert (v : [ `B Bool | r ]) : [ `A Int | r ] =
  match v with
  | `B b -> `A 1
  | -`B rest -> +`A rest

pub let main () : String =
  match convert (`A "hello") with
  | `A (n : Int) -> "int"
  | -`A (`A (s : String)) -> s
  | _ -> "other"
|mf}
  in
  Alcotest.check Alcotest.string "inner string after one peel" "hello" (string_value value)

let test_t12_variable_fallback_has_no_occurs_check () =
  ignore
    (check_source
       {mf|
pub let identity (v : [ `A String | r ]) : [ `A String | r ] =
  match v with
  | `A _ -> v
  | other -> other
|mf}
    )

let test_t12_depth_representation () =
  let label = symbol "A" in
  let payload = value_string "hello" in
  let inner = Value.poly label payload in
  check_uid 0 inner;
  let sym, depth, inner_payload = poly_parts inner in
  Alcotest.check Alcotest.int "poly symbol" (Symbol.id label) sym;
  Alcotest.check Alcotest.int "fresh depth" 0 depth;
  Alcotest.check Alcotest.bool "payload preserved" true (inner_payload == payload);
  Alcotest.check Alcotest.bool "matches at depth 0" true (Value.poly_matches label inner);
  let outer = Value.inject label inner in
  check_uid 0 outer;
  let sym, depth, _ = poly_parts outer in
  Alcotest.check Alcotest.int "injected symbol" (Symbol.id label) sym;
  Alcotest.check Alcotest.int "injected depth" 1 depth;
  Alcotest.check Alcotest.bool "does not match at depth 1" false
    (Value.poly_matches label outer);
  let peeled = Value.peel label outer in
  check_uid 0 peeled;
  let sym, depth, peeled_payload = poly_parts peeled in
  Alcotest.check Alcotest.int "peeled symbol" (Symbol.id label) sym;
  Alcotest.check Alcotest.int "peeled depth" 0 depth;
  Alcotest.check Alcotest.bool "peel keeps the payload" true (peeled_payload == payload)

(* ------------------------------------------------------------------ *)
(* T23: view? evaluates once per branch, top to bottom                 *)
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
  let value, output = capture_source (t23_program "0") in
  Alcotest.check Alcotest.string "both failing view? patterns run in order" "PN" output;
  Alcotest.check Alcotest.int "fallback" 99 (int_value value)

let test_t23_stops_after_first_success () =
  let value, output = capture_source (t23_program "5") in
  Alcotest.check Alcotest.string "later branches are not evaluated" "P" output;
  Alcotest.check Alcotest.int "first match" 5 (int_value value)

let test_t23_same_partial_view_is_retried () =
  let value, output =
    capture_source
      {mf|
pattern Probe n : Int = view? x -> (print "P"; Some x)
let main () : Int =
  match 2 with
  | Probe 1 -> 0
  | Probe 2 -> 42
  | _ -> 1
|mf}
  in
  Alcotest.check Alcotest.string "no cross-branch memoization" "PP" output;
  Alcotest.check Alcotest.int "second probe succeeds" 42 (int_value value)

let test_t23_partial_view_needs_fallback () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub pattern Pos n : Int = view? x -> if x > 0 then Some x else None

pub let bad (n : Int) : Int = match n with | Pos x -> x
|mf}
    )

(* ------------------------------------------------------------------ *)
(* T43: a full view is evaluated exactly once                          *)
(* ------------------------------------------------------------------ *)

let test_t43_full_view_single_evaluation () =
  let value =
    run_source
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
  in
  match value with
  | Value.VTuple { elems; _ } ->
      Alcotest.check Alcotest.int "matched value" 7 (int_value elems.(0));
      Alcotest.check Alcotest.int "view evaluated once" 1 (int_value elems.(1))
  | value -> fail_expected "a (Int, Int) tuple" value

let test_t43_full_view_any_result_type () =
  let value =
    run_source
      {mf|
pub pattern Double n : Int = view x -> x + x

pub let main () : Int = match 21 with | Double n -> n
|mf}
  in
  Alcotest.check Alcotest.int "full view result" 42 (int_value value)

let test_full_view_is_not_shared_between_tuple_items () =
  let value, output =
    capture_source
      {mf|
pattern Observe n : Int = view x -> (print "X"; x)
let main () : Int =
  match (2, 3) with
  | (Observe x, Observe y) -> x * 10 + y
|mf}
  in
  Alcotest.check Alcotest.string "one call per tested value" "XX" output;
  Alcotest.check Alcotest.int "distinct results" 23 (int_value value)

let test_full_view_specializes_polymorphic_result () =
  let value =
    run_source
      {mf|
pattern Identity n = view x -> x
let classify (b : Bool) : Int =
  match b with
  | Identity true -> 42
  | Identity false -> 0
let main () : Int = classify true
|mf}
  in
  Alcotest.check Alcotest.int "view result specializes to Bool" 42 (int_value value)

let test_full_view_shares_row_slot_through_rest () =
  let value, output =
    capture_source
      {mf|
pattern Observe n : Int = view x -> (print "X"; x)
let main () : Int =
  match #{ skip = 9, x = 42 } with
  | #{ skip = _, x = Observe 0 } -> 0
  | #{ skip = _ | #{ x = Observe n } } -> n
|mf}
  in
  Alcotest.check Alcotest.string "the same projected slot shares its view" "X" output;
  Alcotest.check Alcotest.int "the second branch sees the view result" 42 (int_value value)

(* ------------------------------------------------------------------ *)
(* LYG: GADT emptiness and unreachable branches                        *)
(* ------------------------------------------------------------------ *)

let test_gadt_empty_match () =
  ignore
    (check_source
       {mf|
pub type Empty a = | MkEmpty : Empty Int

pub let absurd (e : Empty Bool) : Int = match e with {}

pub let only_int (e : Empty Int) : Int = match e with | MkEmpty -> 1
|mf}
    )

let test_gadt_empty_match_is_not_exhaustive_for_inhabited_index () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub type Empty a = | MkEmpty : Empty Int

pub let missing (e : Empty Int) : Int = match e with {}
|mf}
    )

let test_gadt_omits_unreachable_constructor () =
  ignore
    (check_source
       {mf|
pub type Witness a =
  | WInt : Witness Int
  | WBool : Witness Bool

pub let only_int (w : Witness Int) : Int = match w with | WInt -> 1
|mf}
    )

(* ------------------------------------------------------------------ *)
(* LYG: opaque bidirectional patterns are refutable across modules     *)
(* ------------------------------------------------------------------ *)

let opaque_pattern_sources leak =
  [
    ( "a.mf",
      {mf|
pub opaque type Hidden = | MkHidden Int

pub pattern Unwrap n : Hidden = MkHidden n

pub let inside (h : Hidden) : Int = match h with | Unwrap n -> n
|mf}
    );
    ("b.mf", leak);
  ]

let test_opaque_pattern_owner_is_exhaustive () =
  ignore (check_sources [ List.nth (opaque_pattern_sources "") 0 ])

let test_opaque_pattern_is_refutable_outside_owner () =
  ignore
    (check_error ~phases:[ Diagnostic.Pattern ]
       (opaque_pattern_sources
          {mf|
use A { Hidden, Unwrap }

pub let leak (h : Hidden) : Int = match h with | Unwrap n -> n
|mf}
       )
    )

let test_opaque_pattern_with_fallback_is_accepted () =
  let value =
    run_sources
      (opaque_pattern_sources
         {mf|
use A { Hidden, Unwrap }

pub let safe (h : Hidden) : Int = match h with | Unwrap n -> n | _ -> 0
let main () : Int = safe (Unwrap 42)
|mf}
      )
  in
  Alcotest.check Alcotest.int "opaque construction and matching" 42 (int_value value)

(* ------------------------------------------------------------------ *)
(* LYG consumer coverage: tuples, records, variants, redundancy        *)
(* ------------------------------------------------------------------ *)

let test_exhaustive_tuple () =
  ignore
    (check_source
       {mf|
pub let classify (p : (Bool, Bool)) : Int =
  match p with
  | (true, _) -> 1
  | (false, true) -> 2
  | (false, false) -> 3
|mf}
    );
  let diagnostic =
    check_source_error ~phases:[ Diagnostic.Pattern ]
      {mf|
pub let classify (p : (Bool, Bool)) : Int =
  match p with
  | (true, _) -> 1
  | (false, true) -> 2
|mf}
  in
  Alcotest.check Alcotest.bool "diagnostic shows the uncovered tuple" true
    (String.ends_with ~suffix:"(false, false)" (Diagnostic.message diagnostic))

let test_exhaustive_record () =
  ignore
    (check_source
       {mf|
pub let classify (r : #{ x : Bool }) : Int =
  match r with
  | #{ x = true } -> 1
  | #{ x = false } -> 0
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub let classify (r : #{ x : Bool }) : Int =
  match r with | #{ x = true } -> 1
|mf}
    )

let test_structural_record_shadow_pattern () =
  let value =
    run_source
      {mf|
let main () : Int =
  match #{ x = 42 | #{ x = true } } with
  | #{ x = number, x = flag } -> if flag then number else 0
|mf}
  in
  Alcotest.check Alcotest.int "patterns read distinct shadow slots" 42 (int_value value)

let test_nominal_record_pattern () =
  let value, output =
    capture_source
      {mf|
type Flag a = { detail : Int, enabled : a }
let main () : Int =
  let flag : Flag Bool = { enabled = (print "A"; true), detail = (print "B"; 42) } in
  match flag with
  | { enabled = false } -> 0
  | { enabled = true } -> flag.detail
|mf}
  in
  Alcotest.check Alcotest.string "nominal fields evaluate in source order" "AB" output;
  Alcotest.check Alcotest.int "omitted fields do not constrain the pattern" 42
    (int_value value)

let test_empty_nominal_record_crosses_modules () =
  let value =
    run_sources
      [
        ("types.mf", "pub type Token = {}");
        ( "main.mf",
          {mf|
use Types {}
let main () : Int =
  let token : Types.Token = {} in
  match token with | {} -> 42
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "empty public record is constructible" 42 (int_value value)

let test_exhaustive_variant () =
  ignore
    (check_source
       {mf|
pub let classify (v : [ `A Int | `B Bool ]) : Int =
  match v with
  | `A n -> n
  | `B _ -> 0

pub let peel (v : [ `A Int | r ]) : Int =
  match v with
  | `A n -> n
  | -`A _ -> 0
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub let classify (v : [ `A Int | `B Bool ]) : Int =
  match v with | `A n -> n
|mf}
    )

let test_shadowed_variant_requires_peel () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
let head (v : Variant { A : Int, A : Bool }) : Int =
  match v with | `A n -> n
|mf}
    );
  ignore
    (check_source
       {mf|
let head (v : Variant { A : Int, A : Bool }) : Int =
  match v with
  | `A n -> n
  | -`A (`A _) -> 0
|mf}
    );
  let prefix =
    {mf|
let classify (v : Variant { A : Int, B : Bool, A : String }) : Int =
  match v with
  | -`A (`B _) -> 1
  | -`B (`A _) -> 2
|mf}
  in
  ignore (check_source_error ~phases:[ Diagnostic.Pattern ] prefix);
  ignore (check_source (prefix ^ "  | -`A (`A _) -> 3"))

let test_redundant_branch_rejected () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub let redundant (b : Bool) : Int =
  match b with
  | true -> 1
  | false -> 0
  | _ -> -1
|mf}
    )

let test_redundancy_from_combined_branches () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
type Tag = | Flag Bool | Other
let classify (v : Tag) : Int =
  match v with
  | Flag true -> 1
  | Flag false -> 2
  | Flag _ -> 3
  | Other -> 4
|mf}
    )

let test_literal_needs_fallback () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       "pub let incomplete (n : Int) : Int = match n with | 0 -> 1"
    )

(* ------------------------------------------------------------------ *)
(* TCO: constant-stack tail calls                                      *)
(* ------------------------------------------------------------------ *)

let test_tco_direct_100k () =
  let value =
    run_source
      {mf|
pub let count (n : Int) (acc : Int) : Int =
  if n == 0 then acc else count (n - 1) (acc + 1)

pub let main () : Int = count 100000 0
|mf}
  in
  Alcotest.check Alcotest.int "direct tail recursion" 100000 (int_value value)

let test_tco_mutual_100k () =
  let value =
    run_source
      {mf|
pub let even (n : Int) : Bool =
  if n == 0 then true else odd (n - 1)

pub let odd (n : Int) : Bool =
  if n == 0 then false else even (n - 1)

pub let main () : Bool = even 100000
|mf}
  in
  Alcotest.check Alcotest.bool "mutual tail recursion" true (bool_value value)

(* ------------------------------------------------------------------ *)
(* uid = 0 freshness for all row / variant smart constructors          *)
(* ------------------------------------------------------------------ *)

let test_uid_record_operations () =
  let a = symbol "a" and b = symbol "b" in
  let base = Value.record [| (b, value_int 2); (a, value_int 1) |] in
  check_uid 0 base;
  check_names [ "a"; "b" ] base;
  (* Any old non-zero uid must never leak into a newly allocated node. *)
  Value.set_uid base 77;
  let extended = Value.extend base [| (a, value_int 9) |] in
  check_uid 0 extended;
  check_names [ "a"; "a"; "b" ] extended;
  Alcotest.check Alcotest.int "newer shadow slot wins" 9
    (int_value (Value.field extended a));
  Alcotest.check Alcotest.int "base remains untouched" 77 (Value.uid base);
  let updated = Value.update base [| (a, value_int 5) |] in
  check_uid 0 updated;
  check_names [ "a"; "b" ] updated;
  Alcotest.check Alcotest.int "updated slot" 5 (int_value (Value.field updated a));
  Alcotest.check Alcotest.int "base a unchanged" 1 (int_value (Value.field base a));
  let removed = Value.remove base a in
  check_uid 0 removed;
  check_names [ "b" ] removed;
  check_names [ "a"; "b" ] base

let test_utf8_slot_order_is_independent_of_interning () =
  let z = symbol "ζslot" in
  let e = symbol "éslot" in
  let a = symbol "aslot" in
  let value = Value.record [| (z, value_int 3); (e, value_int 2); (a, value_int 1) |] in
  check_names [ "aslot"; "éslot"; "ζslot" ] value;
  Alcotest.check Alcotest.int "lookup follows slot order" 2
    (int_value (Value.field value e))

let test_uid_variant_operations () =
  let l = symbol "L" and m = symbol "M" in
  let payload = value_int 1 in
  let base = Value.poly l payload in
  check_uid 0 base;
  let _, depth, _ = poly_parts base in
  Alcotest.check Alcotest.int "fresh depth" 0 depth;
  Value.set_uid base 41;
  let injected = Value.inject l base in
  check_uid 0 injected;
  let sym, depth, _ = poly_parts injected in
  Alcotest.check Alcotest.int "injected symbol" (Symbol.id l) sym;
  Alcotest.check Alcotest.int "injected depth" 1 depth;
  let twice = Value.inject l injected in
  check_uid 0 twice;
  let _, depth, _ = poly_parts twice in
  Alcotest.check Alcotest.int "second injection depth" 2 depth;
  let peeled = Value.peel l twice in
  check_uid 0 peeled;
  let _, depth, peeled_payload = poly_parts peeled in
  Alcotest.check Alcotest.int "peeled depth" 1 depth;
  Alcotest.check Alcotest.bool "payload preserved across peel" true
    (peeled_payload == payload);
  let other = Value.poly m (value_int 2) in
  Value.set_uid other 55;
  let peeled_other = Value.peel l other in
  Alcotest.check Alcotest.bool "peel passthrough" true (peeled_other == other);
  let injected_other = Value.inject l other in
  Alcotest.check Alcotest.bool "inject passthrough" true (injected_other == other);
  Alcotest.check Alcotest.int "passthrough uid preserved" 55 (Value.uid injected_other);
  check_uid 0 (Value.tuple [| value_int 1 |]);
  check_uid 0 (Value.variant 7 (value_int 1))

(* ------------------------------------------------------------------ *)
(* Module evaluation and entry-point edges                             *)
(* ------------------------------------------------------------------ *)

let test_entry_defaults_to_last_file_argument () =
  let sources =
    [
      ("b.mf", {mf|
use A { a }

pub let main () : Int = a + 21
|mf});
      ("a.mf", {mf|
pub let a : Int = 1

pub let main () : Int = 11
|mf});
    ]
  in
  Alcotest.check Alcotest.int "last file argument wins" 11
    (int_value (run_sources sources));
  Alcotest.check Alcotest.int "explicit entry" 22
    (int_value (run_sources ~entry:"B" sources))

let test_main_as_value () =
  Alcotest.check Alcotest.int "main is a plain value" 42
    (int_value (run_source "pub let main : Int = 42"))

let test_missing_main_is_a_runtime_error () =
  let diagnostic = run_error [ ("main.mf", "pub let helper : Int = 1") ] in
  Alcotest.check Alcotest.bool "runtime diagnostic" true
    (diagnostic.Diagnostic.phase = Diagnostic.Runtime)

let test_module_top_level_effects_follow_dependencies () =
  let value, output =
    capture
      [
        ("a.mf", {mf|
pub let a : Int = (print "A"; 1)
|mf});
        ("b.mf", {mf|
use A { a }

pub let main () : Int = (print "B"; a)
|mf});
      ]
  in
  Alcotest.check Alcotest.string "dependency initialization order" "AB" output;
  Alcotest.check Alcotest.int "module value" 1 (int_value value)

let test_globals_are_per_run () =
  let print message =
    Alcotest.check Alcotest.string "called once" "reenter" message;
    let inner = run_source "let n : Int = 7\nlet main : Int = n" in
    Alcotest.check Alcotest.int "inner globals" 7 (int_value inner)
  in
  let value =
    run_sources ~print
      [ ("main.mf", "let n : Int = 21\nlet main () : Int = (print \"reenter\"; n + n)") ]
  in
  Alcotest.check Alcotest.int "outer globals" 42 (int_value value)

(* ------------------------------------------------------------------ *)
(* Suites                                                              *)
(* ------------------------------------------------------------------ *)

let case name fn = Alcotest.test_case name `Quick fn

let t6_cases =
  [
    case "polymorphic-recursion" test_t6_runtime_eval;
    case "nested-loop" test_t6_runtime_nested_loop;
  ]

let t7_cases =
  [
    case "function-arguments-left-to-right" test_t7_function_arguments_are_left_to_right;
    case "curried-first-application-effects"
      test_t7_curried_application_effects_first_application;
    case "record-literal-order-and-slots" test_t7_record_literal_order_and_slots;
    case "row-extension-fields-before-base" test_t7_row_extension_fields_before_base;
    case "anf-array-elements-left-to-right" test_t7_anf_array_elements_are_left_to_right;
  ]

let t12_cases =
  [
    case "runtime-peel" test_t12_runtime_peel;
    case "variable-fallback" test_t12_variable_fallback_has_no_occurs_check;
    case "depth-representation" test_t12_depth_representation;
  ]

let t23_cases =
  [
    case "branch-order" test_t23_each_branch_evaluated_in_order;
    case "stops-after-success" test_t23_stops_after_first_success;
    case "same-partial-view-is-retried" test_t23_same_partial_view_is_retried;
    case "needs-fallback" test_t23_partial_view_needs_fallback;
  ]

let t43_cases =
  [
    case "single-evaluation" test_t43_full_view_single_evaluation;
    case "any-result-type" test_t43_full_view_any_result_type;
    case "separate-tested-values" test_full_view_is_not_shared_between_tuple_items;
    case "polymorphic-result-specializes" test_full_view_specializes_polymorphic_result;
    case "same-row-slot-shares-view" test_full_view_shares_row_slot_through_rest;
  ]

let gadt_cases =
  [
    case "empty-match" test_gadt_empty_match;
    case "empty-match-inhabited-index"
      test_gadt_empty_match_is_not_exhaustive_for_inhabited_index;
    case "unreachable-branch-omitted" test_gadt_omits_unreachable_constructor;
  ]

let opaque_cases =
  [
    case "owner-exhaustive" test_opaque_pattern_owner_is_exhaustive;
    case "refutable-outside-owner" test_opaque_pattern_is_refutable_outside_owner;
    case "fallback-accepted" test_opaque_pattern_with_fallback_is_accepted;
  ]

let exhaustiveness_cases =
  [
    case "tuple" test_exhaustive_tuple;
    case "record" test_exhaustive_record;
    case "record-shadow-slots" test_structural_record_shadow_pattern;
    case "nominal-record" test_nominal_record_pattern;
    case "empty-nominal-record-across-modules" test_empty_nominal_record_crosses_modules;
    case "variant" test_exhaustive_variant;
    case "shadowed-variant-requires-peel" test_shadowed_variant_requires_peel;
    case "redundant-branch" test_redundant_branch_rejected;
    case "combined-branch-redundancy" test_redundancy_from_combined_branches;
    case "literal-fallback" test_literal_needs_fallback;
  ]

let test_pattern_binders_are_linear () =
  List.iter
    (fun source -> ignore (check_source_error ~phases:[ Diagnostic.Pattern ] source))
    [
      "let f () : Int = match (1, true) with | (x, x) -> x";
      "pattern Dup x = (x, x)";
      "pattern Identity n = view x -> x\npattern Constructor n = Identity n";
      "type R = { x : Int, y : Bool }\npattern Incomplete x : R = { x = x }";
    ]

let pattern_cases =
  [ case "linear-binders-and-constructible-synonyms" test_pattern_binders_are_linear ]

let tco_cases =
  [ case "direct-100k" test_tco_direct_100k; case "mutual-100k" test_tco_mutual_100k ]

let uid_cases =
  [
    case "record-operations" test_uid_record_operations;
    case "utf8-slot-order" test_utf8_slot_order_is_independent_of_interning;
    case "variant-operations" test_uid_variant_operations;
  ]

let module_cases =
  [
    case "entry-default" test_entry_defaults_to_last_file_argument;
    case "main-value" test_main_as_value;
    case "missing-main" test_missing_main_is_a_runtime_error;
    case "top-level-effects" test_module_top_level_effects_follow_dependencies;
    case "per-run-globals" test_globals_are_per_run;
  ]

let () =
  Alcotest.run "mafuyu runtime"
    [
      ("T6", t6_cases);
      ("T7", t7_cases);
      ("T12", t12_cases);
      ("T23", t23_cases);
      ("T43", t43_cases);
      ("gadt", gadt_cases);
      ("opaque", opaque_cases);
      ("exhaustiveness", exhaustiveness_cases);
      ("pattern-synonyms", pattern_cases);
      ("tco", tco_cases);
      ("uid", uid_cases);
      ("modules", module_cases);
    ]
