(* Phase 2b acceptance suite (IMPLEMENTATION_SPEC.md §4.2).

   The suite is deliberately end-to-end: most cases go through
   [Driver.check_sources] / [Driver.run_sources] and therefore exercise the
   driver-owned method exposure, evidence elaboration, dictionary lowering and
   the layer-1 runtime together.  A small kernel group pins the solver and
   evidence APIs directly ([Solver.match_types], four-level priority, the
   [max_solver_depth] quota) and the zero-slot classification used by GADT
   payloads.

   Surface syntax follows the accepted Phase 1a/2a sources: bare Core methods
   ([eq], [neq], [compare], [lt], [max], [show]), bare [Ordering] constructors,
   `#{ ... }` records and backtick variants. *)

open Mafuyu_lang

(* ------------------------------------------------------------------ *)
(* Driver helpers                                                      *)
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

let check_source source =
  match Driver.check_sources [ ("main.mf", source) ] with
  | Ok modules -> modules
  | Error diagnostic ->
      Alcotest.failf "expected success, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let check_source_error ?phases source = check_error ?phases [ ("main.mf", source) ]

let run_sources ?print ?entry sources =
  match Driver.run_sources ?print ?entry sources with
  | Ok value -> value
  | Error diagnostic ->
      Alcotest.failf "expected a value, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let run_source source = run_sources [ ("main.mf", source) ]

let int_value = function
  | Value.VInt n -> n
  | value -> Alcotest.failf "expected an Int, got %s" (Value.show value)

let check_int expected value =
  Alcotest.check Alcotest.int "runtime result" expected (int_value value)

(* ------------------------------------------------------------------ *)
(* Kernel fixtures for the direct solver tests                         *)
(* ------------------------------------------------------------------ *)

let kernel_span = Span.initial "contracts-kernel.mf"

let con ?(origin = "Test") ?(roles = []) name kind =
  let variances = List.map (fun _ -> Types.Invariant) roles in
  Types.make_con ~origin_module:origin ~visibility:Core_ast.Public ~name ~kind ~variances
    ~roles

let type_con ?roles name = Types.TCon (con ?roles name Types.KType)
let unary_con ?roles name = con ?roles name (Types.KArrow (Types.KType, Types.KType))

let constraint_con ?roles name =
  con ?roles name (Types.KArrow (Types.KType, Types.KConstraint))

let predicate info argument = Types.TApp (Types.TCon info, argument)
let pred constraint_ = Types.CPred constraint_

let trait_info name head params supers : Trait_check.trait_info =
  {
    Trait_check.name;
    head;
    params;
    supers;
    fundeps = [];
    members = [];
    span = kernel_span;
    visibility = Core_ast.Public;
    origin_module = "Test";
  }

let instance_info ?(binders = []) ?(premises = []) head trait_name :
    Trait_check.instance_info =
  {
    Trait_check.head;
    binders;
    premises;
    span = kernel_span;
    origin_module = "Test";
    trait_name;
    member_names = [];
    visibility = Core_ast.Public;
  }

let solver_env traits instances : Solver.env =
  {
    Solver.traits;
    instances;
    lookup_newtype = (fun _ -> None);
    lookup_nominal = (fun _ -> None);
    current_module = "Test";
    builtins = (fun _ -> None);
  }

let solve_once env constraint_ givens =
  let state = Solver.create env in
  let equations = ref [] in
  let wanted =
    Solver.make_wanted ~span:kernel_span ~gadt_level:0 ~equations ~givens constraint_
  in
  ignore (Solver.solve state ~final:true [ wanted ]);
  wanted

(* ------------------------------------------------------------------ *)
(* §4.2.1 Dispatch, defaults and superclasses                          *)
(* ------------------------------------------------------------------ *)

let test_cross_module_methods_and_defaults () =
  let value =
    run_sources
      [
        ( "a.mf",
          {mf|
pub type Color = Red | Green | Blue

impl Eq Color = {
  eq = fun left right ->
    match left with
    | Red -> (match right with | Red -> true | _ -> false)
    | Green -> (match right with | Green -> true | _ -> false)
    | Blue -> (match right with | Blue -> true | _ -> false)
}

impl Ord Color = {
  compare = fun left right ->
    match left with
    | Red -> (match right with | Red -> EQ | _ -> LT)
    | Green -> (match right with | Red -> GT | Green -> EQ | Blue -> LT)
    | Blue -> (match right with | Blue -> EQ | _ -> GT)
}

impl Show Color = {
  show = fun color ->
    match color with
    | Red -> "red"
    | Green -> "green"
    | Blue -> "blue"
}

pub val same : forall a. Ord a => a -> a -> Bool
pub let same left right = eq left right

pub val larger : forall a. Ord a => a -> a -> a
pub let larger left right = max left right

pub val render : forall a. Show a => a -> String
pub let render value = show value
|mf}
        );
        ( "b.mf",
          {mf|
use A { Color(..), same, larger, render }

pub let main () : Int =
  if A.same Red Red then
    if neq Red Blue then
      if Eq.eq (A.render Blue) "blue" then
        if eq (larger Red Green) Green then 42 else 0
      else 0
    else 0
  else 0
|mf}
        );
      ]
  in
  check_int 42 value

let test_superclass_slots_skip_zero_evidence () =
  check_int 42
    (run_source
       {mf|
trait Counted a = { count : a -> Int }
trait (Coercible a b, Counted b) => Tagged a b = {}

impl Counted Int = { count = fun x -> x }
impl Tagged Int Int = {}

val through_tag : forall a b. Tagged a b => a -> b -> Int
let through_tag _ value = count value

val need_row : forall (r : Row). RowFields Counted r => Rec r -> Int
let need_row _ = 41
val tagged_row : forall (r : Row). RowFields (Tagged Int) r => Rec r -> Int
let tagged_row record = need_row record

pub let main () : Int = through_tag 0 1 + tagged_row (#{ x = 1 })
|mf}
    )

let test_superclass_projection_from_ord () =
  let value =
    run_source
      {mf|
pub val same_with_ord : forall a. Ord a => a -> a -> Bool
pub let same_with_ord left right = eq left right

pub let main () : Int =
  if same_with_ord 1 1 then
    if same_with_ord 1 2 then 0 else 42
  else 0
|mf}
  in
  check_int 42 value

let test_parent_resolution_forbids_self () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Type; Diagnostic.Module ]
       {mf|
pub type Tick = Tick Int
pub trait Base a = { base_value : a -> Int }
pub trait (Base a) => Derived a = { derived_value : a -> Int }

impl Derived Tick = { derived_value = fun value -> base_value value }
|mf}
    )

let test_parameter_permuted_superclass_two_step_init () =
  let value =
    run_source
      {mf|
pub trait Pair a b = { pair : a -> b -> Int }
pub trait (Pair b a) => Flip a b = { flip : a -> b -> Int }

impl Pair Int Bool = {
  pair = fun left right -> if right then left + 1 else left
}

impl Flip Bool Int = {
  flip = fun left right -> pair right left
}

pub let main () : Int = flip true 3
|mf}
  in
  check_int 4 value

let test_imported_default_calls_own_method () =
  let value =
    run_sources
      [
        ( "a.mf",
          {mf|
let decorate (text : String) : String = text

pub trait Render a = {
  render : a -> String,
  label : a -> String = fun value -> decorate (render value)
}

pub type Mark = Dot | Dash

impl Render Mark = {
  render = fun mark -> match mark with | Dot -> "dot" | Dash -> "dash"
}
|mf}
        );
        ( "b.mf",
          {mf|
use A { Mark(..), label }

pub let run (mark : Mark) : String = label mark
|mf}
        );
        ( "main.mf",
          {mf|
use A { Mark(..) }
use B { run }

pub let main () : Int =
  if eq (run Dot) "dot" then
    if eq (run Dash) "dash" then 42 else 0
  else 0
|mf}
        );
      ]
  in
  check_int 42 value

(* ------------------------------------------------------------------ *)
(* §4.2.2 Permutation-independent four-stage solver                    *)
(* ------------------------------------------------------------------ *)

let test_constraint_order_permutations () =
  let value =
    run_source
      {mf|
pub trait Alpha a = { alpha : a -> Int }
pub trait Beta a = { beta : a -> Int }
pub trait Gamma a = { gamma : a -> Int }

impl Alpha Int = { alpha = fun value -> value + 1 }
impl Beta Int = { beta = fun value -> value * 2 }
impl Gamma Int = { gamma = fun value -> value - 1 }

pub val forward : forall a. (Alpha a, Beta a, Gamma a) => a -> Int
pub let forward value = alpha value + beta value + gamma value

pub val backward : forall a. (Gamma a, Beta a, Alpha a) => a -> Int
pub let backward value = gamma value + beta value + alpha value

pub let main () : Int = forward 5 + backward 5
|mf}
  in
  check_int 40 value

let test_fd_batch_improvement_and_exact_local_resolution () =
  let value =
    run_source
      {mf|
pub trait Convert a b | a -> b = { convert : a -> b }
impl Convert Int Bool = { convert = fun value -> if value == 0 then false else true }

pub val from_fd : forall b. Convert Int b => Unit -> b
pub let from_fd unit = convert 1

pub val pair_fd : forall b. Convert Int b => Unit -> (b, b)
pub let pair_fd unit = (convert 1, convert 2)

pub val exact : forall a b. Convert a b => a -> b
pub let exact value = convert value

pub let main () : Int =
  match pair_fd () with
  | (first, second) ->
      if from_fd () then
        if eq first second then
          if exact 0 then 0 else 42
        else 0
      else 0
|mf}
  in
  check_int 42 value

let test_stage3_snapshot_isolation () =
  (* Both quantified givens have the same head [Eq (f a)].  Only [Good Int] is
     solvable, so a snapshot probe of [Bad Int] must fail and roll back without
     blocking the successful [Good] candidate (and without becoming ambiguous). *)
  ignore
    (check_source
       {mf|
pub trait Bad a = { bad : a -> Int }
pub trait Good a = { good : a -> Int }
impl Good Int = { good = fun value -> value }

pub val isolated :
  forall (f : Type -> Type). (forall a. (Bad a) => Eq (f a), forall a. (Good a) => Eq (f a)) =>
  f Int -> Bool
pub let isolated value = eq value value
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
pub trait Bad a = { bad : a -> Int }

pub val missing : forall (f : Type -> Type). (forall a. (Bad a) => Eq (f a)) => f Int -> Bool
pub let missing value = eq value value
|mf}
    )

let test_stage4_diamond_dedup_and_two_b_projection () =
  ignore
    (check_source
       {mf|
pub trait A a = { a_value : a -> Int }
pub trait (A a) => B a = { b_value : a -> Int }
pub trait (A a) => C a = { c_value : a -> Int }
pub trait (B a, C a) => D a = { d_value : a -> Int }

pub val diamond : forall (f : Type -> Type). (forall a. D (f a)) => f Int -> Int
pub let diamond value = a_value value
|mf}
    );
  let ambiguous_source =
    {mf|
pub trait A a = { a_value : a -> Int }
pub trait (A a) => B a = { b_value : a -> Int }
pub trait (A a) => C a = { c_value : a -> Int }

pub val two_rules :
  forall (f : Type -> Type). (forall a. B (f a), forall a. C (f a)) => f Int -> Int
pub let two_rules value = a_value value
|mf}
  in
  (* Distinct 2b rule ids project to the same parent: this must be a
     deterministic ambiguity diagnostic, not a silent pick. *)
  let diagnostic = check_error [ ("main.mf", ambiguous_source) ] in
  if diagnostic.Diagnostic.phase <> Diagnostic.Type then
    Alcotest.failf "expected a Type ambiguity, got %s:\n%s"
      (phase_name diagnostic.Diagnostic.phase)
      (rendered diagnostic)

let test_recursive_fix_and_bush () =
  let value =
    run_source
      {mf|
pub type Bush a = | Leaf a | Fork (Bush a) (Bush a)

impl (Eq a) => Eq (Bush a) = {
  eq = fun left right ->
    match left with
    | Leaf left_value ->
        (match right with
         | Leaf right_value -> eq left_value right_value
         | Fork _ _ -> false)
    | Fork left_a left_b ->
        (match right with
         | Leaf _ -> false
         | Fork right_a right_b ->
             if eq left_a right_a then eq left_b right_b else false)
}

pub type NatF a = | ZF | SF a

impl (Eq a) => Eq (NatF a) = {
  eq = fun left right ->
    match left with
    | ZF -> (match right with | ZF -> true | SF _ -> false)
    | SF left_value ->
        (match right with | ZF -> false | SF right_value -> eq left_value right_value)
}

pub type Fix (f : Type -> Type) = | MkFix (f (Fix f))

impl (forall a. (Eq a) => Eq (f a)) => Eq (Fix f) = {
  eq = fun left right ->
    match left with
    | MkFix left_value ->
        (match right with | MkFix right_value -> eq left_value right_value)
}

let build (depth : Int) : Fix NatF =
  if depth == 0 then MkFix ZF else MkFix (SF (build (depth - 1)))

pub let main () : Int =
  let bush = Fork (Leaf 1) (Fork (Leaf 2) (Leaf 3)) in
  let left = build 80 in
  let right = build 80 in
  if eq bush bush then
    if eq left right then 42 else 0
  else 0
|mf}
  in
  check_int 42 value

let test_solver_priority_two_a_over_global () =
  let binder = Types.fresh_binder ~name:"a" Types.KType in
  let sub_binder = Types.fresh_binder ~name:"a" Types.KType in
  let p_info = constraint_con ~roles:[ Types.Nominal ] "P" in
  let sub_info = constraint_con ~roles:[ Types.Nominal ] "Sub" in
  let int_info = type_con "Int" in
  let p_trait = trait_info "P" p_info [ binder ] [] in
  let sub_trait =
    trait_info "Sub" sub_info [ sub_binder ]
      [ pred (predicate p_info (Types.TBound sub_binder)) ]
  in
  let instance = instance_info (predicate p_info int_info) "P" in
  let env = solver_env [ p_trait; sub_trait ] [ instance ] in
  let named = Types.fresh_binder ~name:"a" Types.KType in
  let givens =
    [
      ( Types.CForall ([ binder ], [], predicate p_info (Types.TBound binder)),
        Evidence.Ev_var 7
      );
      ( Types.CForall ([ named ], [], predicate sub_info (Types.TBound named)),
        Evidence.Ev_var 8
      );
    ]
  in
  let wanted = solve_once env (pred (predicate p_info int_info)) givens in
  match !(Solver.slot wanted) with
  | Some
      ( Evidence.Ev_qapply (Evidence.Ev_var 7, _)
      | Evidence.Ev_force (Evidence.Ev_qapply (Evidence.Ev_var 7, _)) ) ->
      ()
  | Some _ ->
      Alcotest.fail
        "stage 4 chose the global/2b rule instead of the explicit 2a quantified rule"
  | None -> Alcotest.fail "the 2a priority goal produced no evidence"

let test_solver_priority_level_one_over_others () =
  let binder = Types.fresh_binder ~name:"a" Types.KType in
  let p_info = constraint_con ~roles:[ Types.Nominal ] "P" in
  let int_info = type_con "Int" in
  let trait = trait_info "P" p_info [ binder ] [] in
  let instance = instance_info (predicate p_info int_info) "P" in
  let env = solver_env [ trait ] [ instance ] in
  let givens =
    [
      (pred (predicate p_info int_info), Evidence.Ev_var 5);
      ( Types.CForall ([ binder ], [], predicate p_info (Types.TBound binder)),
        Evidence.Ev_var 7
      );
    ]
  in
  let wanted = solve_once env (pred (predicate p_info int_info)) givens in
  match !(Solver.slot wanted) with
  | Some (Evidence.Ev_var 5 | Evidence.Ev_force (Evidence.Ev_var 5)) -> ()
  | Some _ ->
      Alcotest.fail
        "stage 4 chose a quantified rule or global instance over the level-1 local atom"
  | None -> Alcotest.fail "the level-1 priority goal produced no evidence"

let test_solver_priority_two_b_over_global () =
  let super_binder = Types.fresh_binder ~name:"a" Types.KType in
  let sub_binder = Types.fresh_binder ~name:"a" Types.KType in
  let super_info = constraint_con ~roles:[ Types.Nominal ] "Super" in
  let sub_info = constraint_con ~roles:[ Types.Nominal ] "Sub" in
  let int_info = type_con "Int" in
  let super_trait = trait_info "Super" super_info [ super_binder ] [] in
  let sub_trait =
    trait_info "Sub" sub_info [ sub_binder ]
      [ pred (predicate super_info (Types.TBound sub_binder)) ]
  in
  let instance = instance_info (predicate super_info int_info) "Super" in
  let env = solver_env [ super_trait; sub_trait ] [ instance ] in
  let named = Types.fresh_binder ~name:"a" Types.KType in
  let given =
    ( Types.CForall ([ named ], [], predicate sub_info (Types.TBound named)),
      Evidence.Ev_var 9
    )
  in
  let wanted = solve_once env (pred (predicate super_info int_info)) [ given ] in
  match !(Solver.slot wanted) with
  | Some (Evidence.Ev_super _ | Evidence.Ev_force (Evidence.Ev_super _)) -> ()
  | Some _ ->
      Alcotest.fail
        "stage 4 chose the global instance instead of the 2b guarded superclass \
         projection"
  | None -> Alcotest.fail "the 2b priority goal produced no evidence"

let test_solver_depth_quota_is_deterministic () =
  let binder = Types.fresh_binder ~name:"a" Types.KType in
  let p_info = constraint_con ~roles:[ Types.Nominal ] "P" in
  let list_info = unary_con ~roles:[ Types.Representational ] "List" in
  let int_info = type_con "Int" in
  let a = Types.TBound binder in
  let p_a = predicate p_info a in
  let p_list_a = predicate p_info (Types.TApp (Types.TCon list_info, a)) in
  let trait = trait_info "P" p_info [ binder ] [] in
  (* A malformed pumping instance: [P a] reduces to [P (List a)] forever.  The
     specification's [max_solver_depth] guard, not a stack overflow, must stop
     it deterministically. *)
  let instance = instance_info ~binders:[ binder ] ~premises:[ pred p_list_a ] p_a "P" in
  let env = solver_env [ trait ] [ instance ] in
  let state = Solver.create ~max_solver_depth:12 env in
  let equations = ref [] in
  let wanted =
    Solver.make_wanted ~span:kernel_span ~gadt_level:0 ~equations ~givens:[]
      (pred (predicate p_info int_info))
  in
  try
    ignore (Solver.solve state ~final:true [ wanted ]);
    Alcotest.fail "a fresh-variable pumping loop solved successfully"
  with Solver.Error diagnostic ->
    if diagnostic.Diagnostic.phase <> Diagnostic.Type then
      Alcotest.failf "expected a Type depth diagnostic, got %s:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)
    else
      Alcotest.(check bool)
        (Diagnostic.message diagnostic)
        true
        (String.starts_with ~prefix:"constraint solving exceeded max_solver_depth"
           (Diagnostic.message diagnostic)
        )

(* ------------------------------------------------------------------ *)
(* §4.2.3 Constrained GADT sealed dictionaries                         *)
(* ------------------------------------------------------------------ *)

let test_constrained_gadt_showbox () =
  let value =
    run_source
      {mf|
pub type ShowBox = | MkShowBox : forall a. (Show a) => a -> ShowBox

pub let render_box (box : ShowBox) : String =
  match box with
  | MkShowBox payload -> show payload

pub let render_first (boxes : List ShowBox) : String =
  match boxes with
  | Nil -> ""
  | Cons first _ -> render_box first

pub let render_second (boxes : List ShowBox) : String =
  match boxes with
  | Nil -> ""
  | Cons _ rest ->
      (match rest with | Nil -> "" | Cons second _ -> render_box second)

pub let main () : Int =
  let boxes = Cons (MkShowBox 41) (Cons (MkShowBox "hello") Nil) in
  if eq (render_first boxes) (show 41) then
    if eq (render_second boxes) (show "hello") then
      if eq (render_box (MkShowBox true)) (show true) then 42 else 0
    else 0
  else 0
|mf}
  in
  check_int 42 value

let test_gadt_zero_slot_and_dictionary_order () =
  let value =
    run_source
      {mf|
pub newtype Ticket = Ticket Int

impl Eq Ticket = {
  eq = fun left right -> (coerce left : Int) == (coerce right : Int)
}
impl Show Ticket = { show = fun _ -> "ticket" }

pub type Sealed =
  | MkShowFirst : forall a. (Show a, Coercible a Int, Eq a) => a -> Sealed
  | MkEqFirst : forall a. (Eq a, Coercible a Int, Show a) => a -> Sealed

pub let describe (value : Sealed) : String =
  match value with
  | MkShowFirst payload -> show payload
  | MkEqFirst payload -> show payload

pub let numeric (value : Sealed) : Int =
  match value with
  | MkShowFirst payload -> coerce payload
  | MkEqFirst payload -> coerce payload

pub let same (value : Sealed) : Bool =
  match value with
  | MkShowFirst payload -> eq payload payload
  | MkEqFirst payload -> eq payload payload

pub let main () : Int =
  let first = MkShowFirst (Ticket 7) in
  let second = MkEqFirst (Ticket 8) in
  if eq (describe first) "ticket" then
    if eq (describe second) "ticket" then
      if same first then
        if same second then
          if numeric first == 7 then
            if numeric second == 8 then 42 else 0
          else 0
        else 0
      else 0
    else 0
  else 0
|mf}
  in
  check_int 42 value

(* ------------------------------------------------------------------ *)
(* §4.2.4 RowFields / VRowDict determinism                             *)
(* ------------------------------------------------------------------ *)

let test_record_reordering_is_canonical () =
  let value =
    run_source
      {mf|
pub let main () : Int =
  let left = #{ a = 1, b = 2 } in
  let right = #{ b = 2, a = 1 } in
  let different = #{ a = 2, b = 1 } in
  if eq left right then
    match compare left right with
    | EQ ->
        (match compare left different with
         | LT -> if eq (show left) (show right) then 42 else 0
         | _ -> 0)
    | _ -> 0
  else 0
|mf}
  in
  check_int 42 value

let test_record_shadowing_all_slots_vs_visible () =
  let value =
    run_source
      {mf|
pub let main () : Int =
  let outer = #{ x = 1 | #{ x = 2 } } in
  let other = #{ x = 1 | #{ x = 3 } } in
  let visible_only = #{ x = 1 } in
  if eq outer other then
    0
  else if eq (show outer) (show visible_only) then
    match compare outer other with
    | LT -> 42
    | _ -> 0
  else 0
|mf}
  in
  check_int 42 value

let test_record_ord_superclass_projection () =
  let value =
    run_source
      {mf|
pub val same_by_ord : forall (r : Row). Ord (Rec r) => Rec r -> Rec r -> Bool
pub let same_by_ord left right = eq left right

pub val same_fields : forall (r : Row). RowFields Ord r => Rec r -> Rec r -> Bool
pub let same_fields left right = eq left right

pub let main () : Int =
  if same_by_ord #{ b = 2, a = 1 } #{ a = 1, b = 2 } then
    if same_fields #{ b = 2, a = 1 } #{ a = 1, b = 2 } then 42 else 0
  else 0
|mf}
  in
  check_int 42 value

let test_variant_canonical_order_and_shadowing () =
  let value =
    run_source
      {mf|
pub let main () : Int =
  let first : Variant { B : Bool, A : Int } = `A 1 in
  let first_again : Variant { A : Int, B : Bool } = `A 1 in
  let second : Variant { B : Bool, A : Int } = `B true in
  let outer : Variant { A : Int, A : Bool } = `A 7 in
  let inner : Variant { A : Int, A : Bool } = +`A (`A true) in
  if eq first first_again then
    if eq outer inner then
      0
    else
      match compare first second with
      | LT ->
          (match compare outer inner with
           | LT -> if eq (show first) (show first_again) then 42 else 0
           | _ -> 0)
      | _ -> 0
  else 0
|mf}
  in
  check_int 42 value

let test_evidence_zero_slot_classification () =
  let int_info = type_con "Int" in
  let coercion_info =
    con ~origin:"Core"
      ~roles:[ Types.Nominal; Types.Nominal ]
      "Coercible"
      (Types.KArrow (Types.KType, Types.KArrow (Types.KType, Types.KConstraint)))
  in
  let rowfields_info =
    con ~origin:"Core"
      ~roles:[ Types.Nominal; Types.Nominal ]
      "RowFields"
      (Types.KArrow
         ( Types.KArrow (Types.KType, Types.KConstraint),
           Types.KArrow (Types.KRow, Types.KConstraint)
         )
      )
  in
  let show_info =
    con ~origin:"Core" ~roles:[ Types.Nominal ] "Show"
      (Types.KArrow (Types.KType, Types.KConstraint))
  in
  let coercion a b = Types.TApp (Types.TApp (Types.TCon coercion_info, a), b) in
  let coercion_predicate = pred (coercion int_info int_info) in
  Alcotest.check Alcotest.bool "Coercible is zero-slot" true
    (Evidence.is_zero_slot_constraint coercion_predicate);
  let rowfields =
    pred
      (Types.TApp
         ( Types.TApp
             (Types.TCon rowfields_info, Types.TApp (Types.TCon coercion_info, int_info)),
           Types.TRow_empty
         )
      )
  in
  Alcotest.check Alcotest.bool "RowFields Coercible is zero-slot" true
    (Evidence.is_zero_slot_constraint rowfields);
  Alcotest.check Alcotest.bool "a user dictionary constraint needs a slot" false
    (Evidence.is_zero_slot_constraint (pred (predicate show_info int_info)));
  Alcotest.check Alcotest.bool "a lacks proof is zero-slot" true
    (Evidence.is_zero_slot_constraint (Types.CLacks (Types.TRow_empty, [])))
(* ------------------------------------------------------------------ *)
(* §4.2.5 Complete newtype deriving                                    *)
(* ------------------------------------------------------------------ *)

let test_deriving_zero_and_parameterized_newtypes () =
  let value =
    run_source
      {mf|
pub newtype UserId = UserId Int deriving (Eq, Ord, Show)
pub newtype Wrap a = Wrap (List a) deriving (Eq, Show)

pub let main () : Int =
  let wrapped = Wrap (Cons 1 (Cons 2 Nil)) in
  if eq (UserId 1) (UserId 1) then
    if neq (UserId 1) (UserId 2) then
      match compare (UserId 1) (UserId 2) with
      | LT ->
          if eq (show (UserId 7)) (show 7) then
            if eq wrapped (Wrap (Cons 1 (Cons 2 Nil))) then
              if eq (show wrapped) (show (Cons 1 (Cons 2 Nil))) then 42 else 0
            else 0
          else 0
      | _ -> 0
    else 0
  else 0
|mf}
  in
  check_int 42 value

let test_deriving_higher_kind_eta_alignment () =
  let value =
    run_source
      {mf|
pub trait Massage (f : Type -> Type) = { massage : f Int -> f Int }
impl Massage List = { massage = fun values -> values }

pub newtype MyList a = MyList (List a) deriving (Eq, Show, Massage)

pub let main () : Int =
  let original = Cons 1 (Cons 2 Nil) in
  if eq (massage (MyList original)) (MyList original) then
    if eq (show (MyList original)) (show original) then 42 else 0
  else 0
|mf}
  in
  check_int 42 value

let test_deriving_recursive_newtype_once_cell () =
  let value =
    run_source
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
  in
  check_int 42 value

let test_deriving_rejections () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       "pub newtype BadRep = BadRep Int deriving (TypeRep)"
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       "pub newtype BadCoerce = BadCoerce Int deriving (Coercible)"
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait (TypeRep a) => NeedsRep a = { needs_rep : a -> Int }
pub newtype BadNeeds = BadNeeds Int deriving (NeedsRep)
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Ranked a = { ranked : (forall b. b -> b) -> a -> Int }
pub newtype BadRank = BadRank Int deriving (Ranked)
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Guarded a = { guarded : Show a => a -> Int }
pub newtype BadGuard = BadGuard Int deriving (Guarded)
|mf}
    );
  (* The specification's nominal-role counterexample.  A nominal parameter under
     the representation cannot be mapped to the newtype parameter by the derived
     forwarding stubs. *)
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub newtype BadSet a = BadSet (Set a) deriving (Eq)
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Kernel: Solver.match_types and evidence-slot invariants             *)
(* ------------------------------------------------------------------ *)

let test_match_types_binds_only_supplied_binders () =
  let binder = Types.fresh_binder ~name:"a" Types.KType in
  let list_info = unary_con ~roles:[ Types.Representational ] "List" in
  let int_info = type_con "Int" in
  let pattern = Types.TApp (Types.TCon list_info, Types.TBound binder) in
  let target = Types.TApp (Types.TCon list_info, int_info) in
  ( match Solver.match_types [ binder ] ~pattern ~target with
  | Some [ (id, value) ] ->
      Alcotest.check Alcotest.int "matched binder" binder.binder_id id;
      Alcotest.check Alcotest.bool "matched argument" true (Types.equal value int_info)
  | Some bindings -> Alcotest.failf "expected one binding, got %d" (List.length bindings)
  | None -> Alcotest.fail "List a did not match List Int"
  );
  let meta = Types.fresh ~level:0 Types.KType in
  let target_meta = Types.TApp (Types.TCon list_info, meta) in
  ( match Solver.match_types [ binder ] ~pattern ~target:target_meta with
  | Some [ (_, value) ] -> (
      Alcotest.check Alcotest.bool "the rigid target meta matched" true
        (Types.equal value meta);
      match Types.repr meta with
      | Types.TVar variable ->
          Alcotest.check Alcotest.bool "the target meta remains unbound" true
            (variable.link = None)
      | _ -> Alcotest.fail "the matched target meta was unexpectedly solved"
    )
  | Some _ -> Alcotest.fail "expected exactly one meta binding"
  | None -> Alcotest.fail "List a did not match List ?m"
  );
  let bool_info = type_con "Bool" in
  Alcotest.check Alcotest.bool "head mismatch fails" true
    (Solver.match_types [ binder ] ~pattern ~target:bool_info = None)

let test_nonpersistable_function_has_no_witness () =
  let declaration =
    "val require : forall a. Persist a => a -> Bool\nlet require _ = true\n"
  in
  ignore (check_source declaration);
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       (declaration ^ "pub let main () = require (fun (x : Int) -> x)")
    )

let test_persist_marker_survives_opaque_export () =
  match check_source "pub opaque newtype Saved = Saved Int deriving (Persist)" with
  | [ module_ ] -> (
      match Module_iface.find_type module_.iface "Saved" with
      | Some (Kind.Nominal nominal) ->
          Alcotest.(check bool) "exported marker" true nominal.persist_marker;
          Alcotest.(check bool)
            "validated persistence exported" true
            (nominal.persistable = Some true);
          Alcotest.(check bool)
            "representation hidden" true
            (Option.is_none nominal.newtype_rhs);
          Alcotest.(check bool)
            "marker does not generate an instance" true
            (Module_iface.instances module_.iface = [])
      | _ -> Alcotest.fail "missing exported newtype"
    )
  | _ -> Alcotest.fail "missing checked module"

(* ------------------------------------------------------------------ *)
(* Registration                                                        *)
(* ------------------------------------------------------------------ *)

let case name fn = Alcotest.test_case name `Quick fn

let () =
  Alcotest.run "mafuyu contracts"
    [
      ( "dispatch-supers",
        [
          case "cross-module-defaults" test_cross_module_methods_and_defaults;
          case "superclass-projection" test_superclass_projection_from_ord;
          case "zero-slot-superclass-index" test_superclass_slots_skip_zero_evidence;
          case "parent-forbids-self" test_parent_resolution_forbids_self;
          case "permuted-superclass-two-step"
            test_parameter_permuted_superclass_two_step_init;
          case "imported-default-own-method" test_imported_default_calls_own_method;
        ]
      );
      ( "solver",
        [
          case "constraint-permutations" test_constraint_order_permutations;
          case "fd-batch-exact" test_fd_batch_improvement_and_exact_local_resolution;
          case "stage3-isolation" test_stage3_snapshot_isolation;
          case "stage4-diamond-ambiguity" test_stage4_diamond_dedup_and_two_b_projection;
          case "recursive-fix-bush" test_recursive_fix_and_bush;
          case "priority-2a" test_solver_priority_two_a_over_global;
          case "priority-1" test_solver_priority_level_one_over_others;
          case "priority-2b" test_solver_priority_two_b_over_global;
          case "depth-quota" test_solver_depth_quota_is_deterministic;
        ]
      );
      ( "gadt",
        [
          case "showbox-heterogeneous" test_constrained_gadt_showbox;
          case "zero-slot-mixed-order" test_gadt_zero_slot_and_dictionary_order;
        ]
      );
      ( "rowfields",
        [
          case "record-reorder" test_record_reordering_is_canonical;
          case "record-shadowing" test_record_shadowing_all_slots_vs_visible;
          case "record-ord-superclass" test_record_ord_superclass_projection;
          case "variant-canonical" test_variant_canonical_order_and_shadowing;
        ]
      );
      ( "deriving",
        [
          case "zero-and-parameterized" test_deriving_zero_and_parameterized_newtypes;
          case "higher-kind-eta" test_deriving_higher_kind_eta_alignment;
          case "recursive-once-cell" test_deriving_recursive_newtype_once_cell;
          case "rejections" test_deriving_rejections;
        ]
      );
      ( "kernel",
        [
          case "evidence-zero-slots" test_evidence_zero_slot_classification;
          case "match-types" test_match_types_binds_only_supplied_binders;
          case "nonpersistable-function" test_nonpersistable_function_has_no_witness;
          case "opaque-persist-marker" test_persist_marker_survives_opaque_export;
        ]
      );
    ]
