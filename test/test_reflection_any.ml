(* Phase 3a acceptance suite (IMPLEMENTATION_SPEC.md §4.2).

   The suite is end-to-end where the specification demands observable type and
   runtime behaviour ([Driver.check_sources], [Driver.run_sources]) and direct
   kernel where a particular kernel invariant cannot be observed from the
   surface language:

   - four-node injective [Value.TypeRep] weak interning, defensive copies and
     canonical row sorting;
   - protocol-row order independence ([Types.trait_row] / [Types.trait_spine]);
   - [tvar.proto_lacks] changes routed through [Types.Trail];
   - the untouchable outer row lock in [Unify.unify];
   - [VRowDict] protocol dictionaries ordered by [TypeRep.id].

   Surface syntax follows the accepted Phase 1a/2a/2b sources: bare Core
   methods ([eq], [neq], [compare], [show]), bare constructors, `#{ ... }`
   records and `#{ ... }` row types, `external`-free [pack] from Core, explicit
   `forall (r : Traits).` where a row variable must be pinned.  Phase 3b
   (`let open` / `extend` / `override`) is deliberately absent. *)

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

let check_sources sources =
  match Driver.check_sources sources with
  | Ok modules -> modules
  | Error diagnostic ->
      Alcotest.failf "expected success, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let check_source source = check_sources [ ("main.mf", source) ]
let check_source_error ?phases source = check_error ?phases [ ("main.mf", source) ]

let run_sources sources =
  match Driver.run_sources sources with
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

let expect_vany = function
  | Value.VAny { uid; rep; dicts; payload } -> (uid, rep, dicts, payload)
  | value -> Alcotest.failf "expected an Any, got %s" (Value.show value)

(* ------------------------------------------------------------------ *)
(* Kernel fixtures                                                     *)
(* ------------------------------------------------------------------ *)

let make_tcon ?(kind = Types.KType) ?(variances = []) ?(roles = []) name =
  Types.make_con ~origin_module:"Test" ~visibility:Core_ast.Public ~name ~kind ~variances
    ~roles

let int_type = Types.TCon (make_tcon "Int")
let string_type = Types.TCon (make_tcon "String")
let conv_info = make_tcon ~kind:(Types.KArrow (Types.KType, Types.KConstraint)) "Conv"
let protocol typ = Types.TApp (Types.TCon conv_info, typ)
let p_int = protocol int_type
let p_string = protocol string_type
let contains types target = List.exists (fun typ -> Types.equal typ target) types

let fresh_traits () =
  match Types.fresh ~level:0 Types.KTraits with
  | Types.TVar variable -> variable
  | _ -> Alcotest.fail "fresh KTraits is not a metavariable"

(* ------------------------------------------------------------------ *)
(* §4.2.1 Four-node injective TypeRep and first-class TypeId           *)
(* ------------------------------------------------------------------ *)

let test_type_id_equality_newtype_and_alias () =
  check_int 42
    (run_source
       {mf|
pub newtype UserId = UserId Int

pub alias MyInt = Int

pub let main () : Int =
  if eq (type Int) (type Int) then
    if neq (type UserId) (type Int) then
      if eq (type MyInt) (type Int) then 42 else 0
    else 0
  else 0
|mf}
    )

let test_type_id_closed_rows_are_order_independent () =
  check_int 42
    (run_source
       {mf|
pub let main () : Int =
  let rec_first = type (Rec { b : Bool, a : Int }) in
  let rec_second = type (Rec { a : Int, b : Bool }) in
  let proto_first = type (Any { Show, Eq }) in
  let proto_second = type (Any { Eq, Show }) in
  if eq rec_first rec_second then
    if eq proto_first proto_second then
      (match compare proto_first proto_second with
      | EQ -> 42
      | _ -> 0)
    else 0
  else 0
|mf}
    )

let test_type_id_raw_empty_braces_are_ambiguous () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub let main () : Int =
  let witness = type {} in
  if eq witness witness then 42 else 0
|mf}
    );
  check_int 42
    (run_source
       {mf|
pub let main () : Int =
  let rec_row = type (Rec {}) in
  let any_row = type (Any {}) in
  if eq rec_row rec_row then if eq any_row any_row then 42 else 0 else 0
|mf}
    )

let test_type_id_empty_row_kind_separation () =
  check_int 42
    (run_source
       {mf|
pub let main () : Int =
  let row_witness = type ({} : Row) in
  let traits_witness = type ({} : Traits) in
  if neq row_witness traits_witness then
    if eq row_witness (type ({} : Row)) then
      if eq traits_witness (type ({} : Traits)) then 42 else 0
    else 0
  else 0
|mf}
    )

let test_match_type_refines_and_injects_binders () =
  check_int 42
    (run_source
       {mf|
pub val describe : forall a. TypeRep a => a -> Int

pub let describe (value : a) : Int =
  match type a with
  | type Int -> value + 1
  | type Bool -> if value then 2 else 0
  | forall x. type (List x) -> if eq (type x) (type x) then 3 else 0
  | _ -> 0

pub let main () : Int =
  if describe 41 == 42 then
    if describe true == 2 then
      if describe (Cons 1 Nil) == 3 then
        if describe () == 0 then 42 else 0
      else 0
    else 0
  else 0
|mf}
    )

let test_typerep_given_reverse_decomposition () =
  check_int 42
    (run_source
       {mf|
pub val element_id : forall a. TypeRep (List a) => List a -> TypeId

pub let element_id _ = type a

pub let main () : Int =
  if eq (element_id (Cons 1 Nil)) (type Int) then 42 else 0
|mf}
    )

let test_match_type_closed_user_kind_is_exhaustive () =
  ignore
    (check_source
       {mf|
pub kind Nat = Zero | Succ Nat

pub val code : forall (n : Nat). TypeRep n => Unit -> Int

pub let code () : Int =
  match type n with
  | type Zero -> 1
  | forall (k : Nat). type (Succ k) -> if eq (type k) (type k) then 2 else 0
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Pattern; Diagnostic.Type ]
       {mf|
pub kind Weird = Stop | More Weird

pub val incomplete : forall (n : Weird). TypeRep n => Unit -> Int

pub let incomplete () : Int =
  match type n with
  | type Stop -> 1
|mf}
    )

let test_type_coverage_keeps_kinds_and_arguments_distinct () =
  List.iter
    (fun source -> ignore (check_source_error ~phases:[ Diagnostic.Pattern ] source))
    [
      {mf|
pub kind Bit = Off | On
pub let incomplete (witness : TypeId) : Int =
  match witness with
  | type Off -> 0
  | type On -> 1
|mf};
      {mf|
pub kind Bit = Off | On
pub kind Product = Both Bit Bit
pub val incomplete : forall (p : Product). TypeRep p => Unit -> Int
pub let incomplete () =
  match type p with
  | forall y. type (Both Off y) -> 0
  | forall x. type (Both x Off) -> 1
|mf};
    ]

let test_type_coverage_rejects_jointly_covered_rows () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub kind Bit = Off | On

pub val redundant : forall (b : Bit). TypeRep b => Unit -> Int

pub let redundant () : Int =
  match type b with
  | type Off -> 0
  | type On -> 1
  | _ -> 2
|mf}
    );
  (* Reachability is a property of the whole matrix: neither prior row alone
     subsumes [Both _ On], but together they cover every instance. *)
  ignore
    (check_source_error ~phases:[ Diagnostic.Pattern ]
       {mf|
pub kind Bit = Off | On
pub kind Product = Both Bit Bit

pub val redundant : forall (p : Product). TypeRep p => Unit -> Int

pub let redundant () : Int =
  match type p with
  | forall y. type (Both Off y) -> 0
  | type (Both On On) -> 1
  | forall x. type (Both x On) -> 2
|mf}
    )

let test_match_type_rejects_non_first_order_patterns () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type; Diagnostic.Pattern ]
       {mf|
pub let high_order (witness : TypeId) : Int =
  match witness with
  | forall (f : Type -> Type) x. type (f x) -> 1
  | _ -> 0
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type; Diagnostic.Pattern ]
       {mf|
pub val captured : forall a. a -> TypeId -> Int

pub let captured _ witness =
  match witness with
  | type (List a) -> 1
  | _ -> 0
|mf}
    );
  (* An arbitrary TypeId has no static subject kind, so coverage is open and a
     wildcard fallback is mandatory. *)
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Type; Diagnostic.Pattern ]
       {mf|
pub let no_default (witness : TypeId) : Int =
  match witness with
  | type Int -> 1
|mf}
    )

(* ------------------------------------------------------------------ *)
(* §4.2.2 Persist static classification                                *)
(* ------------------------------------------------------------------ *)

let test_persist_builtins_structures_and_public_types () =
  check_int 42
    (run_source
       {mf|
pub type Point = Point Int

pub newtype Counted = Counted Int

pub type Boxed = | MkBoxed : forall a. (TypeRep a, Persist a) => a -> Boxed

pub opaque type Token = Token Int deriving (Persist)

pub let main () : Int =
  let unit_any : Any {} = pack () in
  let int_any : Any {} = pack 1 in
  let string_any : Any {} = pack "s" in
  let type_any : Any {} = pack (type Int) in
  let record_any : Any {} = pack (#{ x = 1 } : Rec { x : Int }) in
  let point_any : Any {} = pack (Point 7) in
  let newtype_any : Any {} = pack (Counted 5) in
  let gadt_any : Any {} = pack (MkBoxed 3) in
  let token_any : Any {} = pack (Token 9) in
  let nested_any : Any {} = pack int_any in
  if eq (show (type Int)) (show (type Int)) then 42 else 0
|mf}
    )

let test_persist_opaque_deriving_cross_module () =
  check_int 42
    (run_sources
       [
         ( "a.mf",
           {mf|
pub opaque type Token = Token Int deriving (Persist)

pub val make : Int -> Token
pub let make value = Token value
|mf}
         );
         ( "b.mf",
           {mf|
use A { make }

pub let main () : Int =
  let wrapped : Any {} = pack (make 5) in
  if eq (show (type Int)) (show (type Int)) then 42 else 0
|mf}
         );
       ]
    )

let test_persist_rejects_closure_and_ref () =
  List.iter
    (fun source -> ignore (check_source_error ~phases:[ Diagnostic.Type ] source))
    [
      "pub let main () : Any {} = pack (fun (x : Int) -> x)";
      "pub let main () : Any {} = pack (ref_new 1)";
      "pub let main () : Any {} = pack (ref_new \"text\")";
    ]

let test_persist_rejects_unmarked_opaque_cross_module () =
  ignore
    (check_error ~phases:[ Diagnostic.Type ]
       [
         ( "a.mf",
           {mf|
pub opaque type Hidden = Hidden Int

pub val make : Int -> Hidden
pub let make value = Hidden value
|mf}
         );
         ("b.mf", {mf|
use A { make }

pub let main () : Any {} = pack (make 1)
|mf});
       ]
    )

let test_persist_rejects_gadt_existential_without_evidence () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub type Leaky = | MkLeaky : forall a. a -> Leaky

pub let main () : Any {} = pack (MkLeaky 1)
|mf}
    )

let test_persist_rejects_possible_gadt_constructors () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
pub kind Index = AtRef | AtInt
pub type Indexed (i : Index) =
  | WithRef : Ref Int -> Indexed AtRef
  | WithInt : Int -> Indexed AtInt

pub val erase : forall (i : Index). TypeRep i => Indexed i -> Any {}
pub let erase x = Core.pack x
|mf}
    )

let test_persist_rejects_opaque_lying_about_representation () =
  List.iter
    (fun source -> ignore (check_source_error ~phases:[ Diagnostic.Type ] source))
    [
      "pub opaque type Bad = Bad (Ref Int) deriving (Persist)";
      "pub opaque newtype BadNew = BadNew (Ref Int) deriving (Persist)";
      "pub opaque type BadFun = BadFun (Int -> Int) deriving (Persist)";
    ]

(* ------------------------------------------------------------------ *)
(* §4.2.3 Gaster–Jones Lacks protocol rows (Row RProto)                *)
(* ------------------------------------------------------------------ *)

let test_protocol_elements_must_be_ground_user_contracts () =
  (* Non-ground protocol element (the row quantifier is still in scope). *)
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Conv a = { conv : a -> Int }

pub val bad : forall a. Any { Conv a } -> Int
pub let bad _ = 0
|mf}
    );
  (* Built-in closed predicate used as a protocol head. *)
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub val bad : Any { TypeRep } -> Int
pub let bad _ = 0
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub val bad : Any { Persist } -> Int
pub let bad _ = 0
|mf}
    );
  (* Duplicate protocol members in one flattened prefix. *)
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub val bad : Any { Eq, Eq } -> Int
pub let bad _ = 0
|mf}
    )

let test_protocol_rows_reorder_and_persist () =
  ignore
    (check_source
       {mf|
pub val reorder :
  forall (r : Traits). Any { Eq, Show | r } -> Any { Show, Eq | r }

pub let reorder item = item
|mf}
    );
  check_int 42
    (run_source
       {mf|
pub let main () : Int =
  let nested = type (Any { Show | { Eq } }) in
  let flattened = type (Any { Show, Eq }) in
  if eq nested flattened then 42 else 0
|mf}
    )

let test_protocol_duplicates_across_nested_prefixes_and_aliases () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub val bad : Any { Eq | { Eq } } -> Int
pub let bad _ = 0
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub alias EqRow = { Eq }

pub val bad : Any { Eq | EqRow } -> Int
pub let bad _ = 0
|mf}
    )

let test_lacks_given_cross_module_and_call_site () =
  let module_a =
    {mf|
pub val promote : forall (r : Traits). r \ { Show } => Any r -> Any r

pub let promote item = item
|mf}
  in
  check_int 42
    (run_sources
       [
         ("a.mf", module_a);
         ( "b.mf",
           {mf|
use A { promote }

pub let main () : Int =
  let value : Any {} = promote (pack 1) in
  42
|mf}
         );
       ]
    );
  ignore
    (check_error ~phases:[ Diagnostic.Type ]
       [
         ("a.mf", module_a);
         ( "b.mf",
           {mf|
use A { promote }

pub let bad () : Any { Show } = promote (pack (1 : Int))
|mf}
         );
       ]
    )

let test_rigid_row_lacks_guard () =
  (* A rigid row variable without Show in its lacks_given set cannot grow the
     Show protocol in a signature row. *)
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub val rigid_missing : forall (r : Traits). Any r -> Any { Show | r }

pub let rigid_missing item = item
|mf}
    );
  (* With Show in lacks_given the same closed row is well formed. *)
  ignore
    (check_source
       {mf|
pub val rigid_ok :
  forall (r : Traits). r \ { Show } => Any { Show | r } -> Any { Show | r }

pub let rigid_ok item = item
|mf}
    )

(* ------------------------------------------------------------------ *)
(* §4.2.4 Any packing, complete unpacking and pure repacking           *)
(* ------------------------------------------------------------------ *)

let test_pack_closes_the_isolated_row () =
  (* No annotation: the otherwise unconstrained [Impls Int ?r] tail must be
     closed to [{}], yielding [Any {}]. *)
  let uid, rep, dicts, payload = expect_vany (run_source "pub let main () = pack 42") in
  Alcotest.(check int) "fresh uid" 0 uid;
  Alcotest.(check int) "closed row carries no protocol dictionaries" 0 (Array.length dicts);
  Alcotest.(check int) "payload Int" 42 (int_value payload);
  match Value.TypeRep.desc rep with
  | Value.TypeRep.RCon { name = "Int"; _ } -> ()
  | _ -> Alcotest.fail "Any does not contain the payload's TypeRep"

let test_any_list_unpack_and_show () =
  check_int 42
    (run_source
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
    )

let test_any_pure_repack_leaves_uid_zero () =
  match
    run_source
      {mf|
pub val step_one : forall (r : Traits). Any { Show | r } -> Any { Show | r }

pub let step_one item =
  match item with
  | forall t. Any (type t, x) -> pack x

pub let main () : (Any { Show }, Any { Show }) =
  let original : Any { Show } = pack 7 in
  (original, step_one original)
|mf}
  with
  | Value.VTuple { elems; _ } ->
      let original_uid, _, original_dicts, original_payload = expect_vany elems.(0) in
      let repacked_uid, _, repacked_dicts, repacked_payload = expect_vany elems.(1) in
      Alcotest.(check int) "original VAny uid" 0 original_uid;
      Alcotest.(check int) "repacked VAny starts with uid 0" 0 repacked_uid;
      Alcotest.(check bool) "repack allocates a fresh node" true (elems.(0) != elems.(1));
      Alcotest.(check int) "original payload" 7 (int_value original_payload);
      Alcotest.(check int) "repacked payload" 7 (int_value repacked_payload);
      Alcotest.(check int) "Show dictionary is retained" 1 (Array.length repacked_dicts);
      Alcotest.(check bool)
        "same-row repack shares the dicts array" true
        (original_dicts == repacked_dicts)
  | value -> Alcotest.failf "expected a pair of Anys, got %s" (Value.show value)

let test_any_residual_row_repack () =
  match
    run_source
      {mf|
pub val narrow : forall (r : Traits). Any { Show | r } -> Any r

pub let narrow item =
  match item with
  | forall t. Any (type t, x) ->
      if eq (show x) "7" then pack x else pack x

pub let main () : (Any {}, Any { Show }) =
  let original : Any { Show } = pack 7 in
  (narrow original, original)
|mf}
  with
  | Value.VTuple { elems; _ } ->
      let narrowed_uid, _, narrowed_dicts, narrowed_payload = expect_vany elems.(0) in
      let _, _, original_dicts, original_payload = expect_vany elems.(1) in
      Alcotest.(check int) "narrowed uid" 0 narrowed_uid;
      Alcotest.(check int) "narrowed payload" 7 (int_value narrowed_payload);
      Alcotest.(check int) "residual row is empty" 0 (Array.length narrowed_dicts);
      Alcotest.(check int) "original payload" 7 (int_value original_payload);
      Alcotest.(check int) "original keeps Show" 1 (Array.length original_dicts)
  | value -> Alcotest.failf "expected a pair of Anys, got %s" (Value.show value)

let test_any_unpack_skolem_cannot_escape () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Type; Diagnostic.Pattern ]
       {mf|
pub let escape (item : Any {}) : Any {} =
  match item with
  | forall t. Any (type t, x) -> x
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Direct kernel: Value.TypeRep weak interning and defensive copies    *)
(* ------------------------------------------------------------------ *)

let test_typerep_weak_interning () =
  let module R = Value.TypeRep in
  let int_rep = R.con ~stamp:9001 ~name:"Int" in
  let int_again = R.con ~stamp:9001 ~name:"Int" in
  Alcotest.(check bool) "same id" true (R.equal int_rep int_again);
  Alcotest.(check bool) "physical intern" true (int_again == int_rep);
  Alcotest.(check bool) "id is positive" true (R.id int_rep > 0);
  Alcotest.(check int) "compare is by id" 0 (R.compare int_rep int_again);
  (* The nominal stamp, not the pretty name, is the RCon identity. *)
  let renamed = R.con ~stamp:9001 ~name:"Renamed" in
  Alcotest.(check bool)
    "RCon name is excluded from identity" true (R.equal int_rep renamed);
  Alcotest.(check int) "RCon renamed shares the id" (R.id int_rep) (R.id renamed);
  (* RApp is structural and injective. *)
  let bool_rep = R.con ~stamp:9002 ~name:"Bool" in
  let app_int_bool = R.app int_rep bool_rep in
  Alcotest.(check bool)
    "RApp re-interns structurally" true
    (R.equal app_int_bool (R.app int_rep bool_rep));
  Alcotest.(check bool)
    "RApp is injective" false
    (R.equal app_int_bool (R.app int_rep int_rep));
  match R.desc app_int_bool with
  | R.RApp (fun_rep, arg_rep) ->
      Alcotest.(check bool) "RApp function child" true (R.equal fun_rep int_rep);
      Alcotest.(check bool) "RApp argument child" true (R.equal arg_rep bool_rep)
  | _ -> Alcotest.fail "RApp desc mismatch"

let test_typerep_rows_are_canonical_and_copy () =
  let module R = Value.TypeRep in
  let int_rep = R.con ~stamp:9101 ~name:"Int" in
  let bool_rep = R.con ~stamp:9102 ~name:"Bool" in
  let input = [| ("b", bool_rep); ("a", int_rep) |] in
  let row = R.row_type input in
  let reordered = R.row_type [| ("a", int_rep); ("b", bool_rep) |] in
  Alcotest.(check bool) "row_type sorts by UTF-8 label" true (R.equal row reordered);
  ( match R.desc row with
  | R.RRowType fields ->
      Alcotest.(check string) "first canonical label" "a" (fst fields.(0));
      Alcotest.(check string) "second canonical label" "b" (fst fields.(1))
  | _ -> Alcotest.fail "RRowType desc mismatch"
  );
  (* Mutating the input array after interning cannot corrupt the key. *)
  input.(0) <- ("z", bool_rep);
  ( match R.desc row with
  | R.RRowType fields ->
      Alcotest.(check string) "constructor copied its input" "a" (fst fields.(0))
  | _ -> Alcotest.fail "RRowType desc mismatch after input mutation"
  );
  (* Mutating the array returned by [desc] cannot corrupt the interned node. *)
  let exposed =
    match R.desc row with
    | R.RRowType fields -> fields
    | _ -> Alcotest.fail "RRowType desc mismatch"
  in
  exposed.(0) <- ("z", bool_rep);
  ( match R.desc row with
  | R.RRowType fields ->
      Alcotest.(check string) "desc returns a defensive copy" "a" (fst fields.(0))
  | _ -> Alcotest.fail "RRowType desc mismatch after accessor mutation"
  );
  (* RRowProto sorts by id, deduplicates, and copies its input. *)
  let proto_input = [| bool_rep; int_rep; bool_rep |] in
  let proto = R.row_proto proto_input in
  let proto_again = R.row_proto [| int_rep; bool_rep |] in
  Alcotest.(check bool) "row_proto sorts and dedups" true (R.equal proto proto_again);
  proto_input.(0) <- int_rep;
  ( match R.desc proto with
  | R.RRowProto items ->
      Alcotest.(check int) "deduplicated arity" 2 (Array.length items);
      Alcotest.(check bool) "ids strictly ascend" true (R.id items.(0) < R.id items.(1));
      Alcotest.(check bool) "smallest id first" true (R.equal items.(0) int_rep)
  | _ -> Alcotest.fail "RRowProto desc mismatch"
  );
  let proto_exposed =
    match R.desc proto with
    | R.RRowProto items -> items
    | _ -> Alcotest.fail "RRowProto desc mismatch"
  in
  proto_exposed.(0) <- bool_rep;
  match R.desc proto with
  | R.RRowProto items ->
      Alcotest.(check bool)
        "RRowProto desc returns a defensive copy" true
        (R.equal items.(0) int_rep)
  | _ -> Alcotest.fail "RRowProto desc mismatch after accessor mutation"

(* ------------------------------------------------------------------ *)
(* Direct kernel: protocol rows, Trail and the untouchable row lock    *)
(* ------------------------------------------------------------------ *)

let test_trait_row_order_independence_and_spine () =
  let left = Types.trait_row [ p_int; p_string ] Types.TTraits_empty in
  let right = Types.trait_row [ p_string; p_int ] Types.TTraits_empty in
  Alcotest.(check bool) "set rows are order independent" true (Types.equal left right);
  let prefixed =
    Types.trait_row [ p_int ] (Types.trait_row [ p_string ] Types.TTraits_empty)
  in
  let prefix, tail = Types.trait_spine prefixed in
  Alcotest.(check int) "flattened prefix arity" 2 (List.length prefix);
  Alcotest.(check bool) "prefix contains Conv Int" true (contains prefix p_int);
  Alcotest.(check bool) "prefix contains Conv String" true (contains prefix p_string);
  Alcotest.(check bool) "tail stays empty" true (Types.equal tail Types.TTraits_empty)

let test_proto_lacks_changes_are_trail_recorded () =
  let variable = fresh_traits () in
  let snapshot = Types.Trail.snapshot () in
  Types.set_proto_lacks variable [ p_int ];
  Alcotest.(check bool)
    "proto_lacks was written" true
    (contains variable.Types.proto_lacks p_int);
  Types.Trail.rollback snapshot;
  Alcotest.(check int)
    "rollback restores the empty lacks set" 0
    (List.length variable.Types.proto_lacks);
  let committed = fresh_traits () in
  let snapshot = Types.Trail.snapshot () in
  Types.set_proto_lacks committed [ p_string ];
  Types.Trail.commit snapshot;
  Alcotest.(check bool)
    "commit keeps proto_lacks" true
    (contains committed.Types.proto_lacks p_string)

let test_proto_row_binding_propagates_lacks () =
  let r1 = fresh_traits () in
  let r2 = fresh_traits () in
  let snapshot = Types.Trail.snapshot () in
  Types.set_proto_lacks r1 [ p_int ];
  ( match Unify.unify (Types.TVar r1) (Types.trait_row [ p_string ] (Types.TVar r2)) with
  | Ok () -> ()
  | Error error ->
      Alcotest.failf "expected a touchable row binding, got %s" (Unify.show_error error)
  );
  Alcotest.(check bool) "the touchable variable is bound" true (r1.Types.link <> None);
  Alcotest.(check bool)
    "lacks propagate to the merged tail" true
    (contains r2.Types.proto_lacks p_int);
  Types.Trail.rollback snapshot

let test_proto_row_lacks_intersection_clashes () =
  let variable = fresh_traits () in
  let snapshot = Types.Trail.snapshot () in
  Types.set_proto_lacks variable [ p_int ];
  ( match
      Unify.unify (Types.TVar variable) (Types.trait_row [ p_int ] Types.TTraits_empty)
    with
  | Error (Unify.Clash _) -> ()
  | Error Unify.Blocked -> Alcotest.fail "a forbidden protocol must hard-clash"
  | Ok () -> Alcotest.fail "a row bound a protocol in its own lacks set"
  );
  Types.Trail.rollback snapshot

let test_untouchable_outer_row_is_locked () =
  let outer = fresh_traits () in
  let row = Types.trait_row [ p_int ] (Types.TVar outer) in
  ( match Unify.unify ~gadt_level:1 row Types.TTraits_empty with
  | Error Unify.Blocked -> ()
  | Error (Unify.Clash message) ->
      Alcotest.failf "an untouchable open row must block, not clash: %s" message
  | Ok () -> Alcotest.fail "an untouchable outer row was modified"
  );
  Alcotest.(check int)
    "the outer row keeps an empty lacks set" 0
    (List.length outer.Types.proto_lacks);
  Alcotest.(check bool) "the outer row stays unbound" true (outer.Types.link = None)

let test_binder_lacks_materialize_on_instantiation () =
  let binder = Types.fresh_binder ~name:"r" Types.KTraits in
  binder.Types.proto_lacks <- [ p_int ];
  ( match Types.skolem_from_binder ~level:1 binder with
  | Types.TSkolem (carried, _) ->
      Alcotest.(check bool)
        "skolem keeps its binder lacks" true
        (contains carried.Types.proto_lacks p_int)
  | _ -> Alcotest.fail "skolem_from_binder did not produce a skolem"
  );
  match Types.fresh_from_binder ~level:2 binder with
  | Types.TVar variable ->
      Alcotest.(check bool)
        "instantiation emits the binder lacks" true
        (contains variable.Types.proto_lacks p_int)
  | _ -> Alcotest.fail "fresh_from_binder did not produce a metavariable"

(* ------------------------------------------------------------------ *)
(* Direct kernel: protocol dictionaries ordered by TypeRep.id          *)
(* ------------------------------------------------------------------ *)

let test_packed_protocol_key_survives_gc () =
  let module R = Value.TypeRep in
  let boxed = run_source "pub let main () : Any { Show } = pack 7" in
  let stamp, name, protocol_id =
    match Value.row_dict_entries (Value.any_dicts boxed) with
    | [| (id, Value.VProtoEntry (rep, _)) |] -> (
        match R.desc rep with
        | R.RCon con -> (con.stamp, con.name, id)
        | _ -> Alcotest.fail "protocol witness is not an RCon"
      )
    | _ -> Alcotest.fail "packed Any has no single anchored protocol entry"
  in
  (* Drop every standalone reference to the protocol witness and force a full
     collection: the packed Any must keep its protocol key findable. *)
  Gc.full_major ();
  let rebuilt = R.con ~stamp ~name in
  Alcotest.(check int) "rebuilt protocol keeps its interned id" protocol_id (R.id rebuilt);
  try ignore (Value.proto_dict_find rebuilt (Value.any_dicts boxed))
  with Value.Error message ->
    Alcotest.failf "the packed protocol key was forgotten: %s" message

let test_protocol_dictionary_anchors_weak_witness () =
  let module R = Value.TypeRep in
  let make_dict () =
    let witness = R.con ~stamp:9401 ~name:"Anchored" in
    (Value.proto_dict_extend witness (Value.VInt 7) Value.proto_dict_empty, R.id witness)
  in
  let dict, witness_id = make_dict () in
  (* The only remaining reference to the witness is the protocol dictionary
     entry itself; a full collection must not recycle its interned id. *)
  Gc.full_major ();
  let rebuilt = R.con ~stamp:9401 ~name:"Anchored" in
  Alcotest.(check int) "dictionary anchors the interned witness" witness_id (R.id rebuilt);
  Alcotest.(check int)
    "anchored entry stays findable" 7
    (int_value (Value.proto_dict_find rebuilt dict))

let test_proto_dictionaries_are_id_ordered () =
  let module R = Value.TypeRep in
  let first = R.con ~stamp:9201 ~name:"P1" in
  let second = R.con ~stamp:9202 ~name:"P2" in
  let dict =
    Value.proto_dict_extend second (Value.VInt 2)
      (Value.proto_dict_extend first (Value.VInt 1) Value.proto_dict_empty)
  in
  let entries = Value.row_dict_entries dict in
  Alcotest.(check int) "dictionary arity" 2 (Array.length entries);
  Alcotest.(check bool) "TypeRep.id ascending" true (fst entries.(0) < fst entries.(1));
  Alcotest.(check int) "find first" 1 (int_value (Value.proto_dict_find first dict));
  Alcotest.(check int) "find second" 2 (int_value (Value.proto_dict_find second dict));
  let remaining = Value.proto_dict_remove first dict in
  ( match Value.row_dict_entries remaining with
  | [| (id, _anchor) |] ->
      Alcotest.(check int) "remove keeps the surviving id" (R.id second) id
  | _ -> Alcotest.fail "proto_dict_remove left the wrong arity"
  );
  Alcotest.(check int)
    "remove keeps the surviving value" 2
    (int_value (Value.proto_dict_find second remaining));
  ( match
      try Some (Value.proto_dict_find first remaining) with Value.Error _ -> None
    with
  | None -> ()
  | Some _ -> Alcotest.fail "removed protocol is still findable"
  );
  (* Value.any normalizes and sorts the dictionary array, uid stays zero. *)
  let any_rep = R.app (R.con ~stamp:9301 ~name:"Any") (R.row_proto [| first; second |]) in
  let boxed =
    Value.any any_rep
      [| (R.id second, Value.VInt 2); (R.id first, Value.VInt 1) |]
      (Value.VInt 7)
  in
  ( match boxed with
  | Value.VAny { uid; dicts; payload; _ } ->
      Alcotest.(check int) "Value.any uid" 0 uid;
      Alcotest.(check int) "Value.any payload" 7 (int_value payload);
      Alcotest.(check bool) "Value.any sorts ids" true (fst dicts.(0) < fst dicts.(1))
  | _ -> Alcotest.fail "Value.any did not build a VAny"
  );
  (* A canonical ascending array is stored verbatim, and any_dicts shares it. *)
  let canonical = [| (R.id first, Value.VInt 1); (R.id second, Value.VInt 2) |] in
  let canonical_any = Value.any any_rep canonical (Value.VInt 8) in
  ( match canonical_any with
  | Value.VAny { dicts; _ } ->
      Alcotest.(check bool) "canonical dicts stored verbatim" true (dicts == canonical)
  | _ -> Alcotest.fail "Value.any did not build a VAny"
  );
  match Value.any_dicts canonical_any with
  | Value.VRowDict entries ->
      Alcotest.(check bool)
        "any_dicts shares the canonical array" true (entries == canonical)
  | _ -> Alcotest.fail "any_dicts did not build a VRowDict"

(* ------------------------------------------------------------------ *)
(* Registration                                                        *)
(* ------------------------------------------------------------------ *)

let case name fn = Alcotest.test_case name `Quick fn

let () =
  Alcotest.run "mafuyu reflection-any"
    [
      ( "typerep",
        [
          case "type-id-eq-newtype-alias" test_type_id_equality_newtype_and_alias;
          case "row-type-id-order" test_type_id_closed_rows_are_order_independent;
          case "raw-empty-braces" test_type_id_raw_empty_braces_are_ambiguous;
          case "empty-row-kind-separation" test_type_id_empty_row_kind_separation;
          case "match-refine-inject" test_match_type_refines_and_injects_binders;
          case "given-reverse-decomposition" test_typerep_given_reverse_decomposition;
          case "closed-kind-exhaustive" test_match_type_closed_user_kind_is_exhaustive;
          case "coverage-keeps-kind-and-correlation"
            test_type_coverage_keeps_kinds_and_arguments_distinct;
          case "coverage-jointly-covered" test_type_coverage_rejects_jointly_covered_rows;
          case "match-rejections" test_match_type_rejects_non_first_order_patterns;
        ]
      );
      ( "persist",
        [
          case "builtins-and-public" test_persist_builtins_structures_and_public_types;
          case "opaque-cross-module" test_persist_opaque_deriving_cross_module;
          case "reject-closure-ref" test_persist_rejects_closure_and_ref;
          case "reject-unmarked-opaque" test_persist_rejects_unmarked_opaque_cross_module;
          case "reject-gadt-existential"
            test_persist_rejects_gadt_existential_without_evidence;
          case "reject-possible-gadt-constructor"
            test_persist_rejects_possible_gadt_constructors;
          case "reject-opaque-lie" test_persist_rejects_opaque_lying_about_representation;
        ]
      );
      ( "protocol-rows",
        [
          case "ground-user-contracts"
            test_protocol_elements_must_be_ground_user_contracts;
          case "reorder-persist" test_protocol_rows_reorder_and_persist;
          case "nested-duplicates"
            test_protocol_duplicates_across_nested_prefixes_and_aliases;
          case "lacks-cross-module" test_lacks_given_cross_module_and_call_site;
          case "rigid-lacks-guard" test_rigid_row_lacks_guard;
        ]
      );
      ( "any",
        [
          case "isolated-row-closes" test_pack_closes_the_isolated_row;
          case "unpack-show" test_any_list_unpack_and_show;
          case "repack-uid-zero" test_any_pure_repack_leaves_uid_zero;
          case "residual-repack" test_any_residual_row_repack;
          case "skolem-escape" test_any_unpack_skolem_cannot_escape;
        ]
      );
      ( "kernel",
        [
          case "typerep-interning" test_typerep_weak_interning;
          case "typerep-rows-copy" test_typerep_rows_are_canonical_and_copy;
          case "trait-row-order-spine" test_trait_row_order_independence_and_spine;
          case "proto-lacks-trail" test_proto_lacks_changes_are_trail_recorded;
          case "proto-lacks-propagate" test_proto_row_binding_propagates_lacks;
          case "proto-lacks-clash" test_proto_row_lacks_intersection_clashes;
          case "outer-row-lock" test_untouchable_outer_row_is_locked;
          case "binder-lacks-instantiate" test_binder_lacks_materialize_on_instantiation;
          case "packed-protocol-gc" test_packed_protocol_key_survives_gc;
          case "dict-anchors-witness" test_protocol_dictionary_anchors_weak_witness;
          case "proto-dict-id-order" test_proto_dictionaries_are_id_ordered;
        ]
      );
    ]
