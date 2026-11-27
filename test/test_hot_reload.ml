open Mafuyu_lang

let compile sources =
  match Hot_reload.compile sources with
  | Ok snapshot -> snapshot
  | Error diagnostic -> Alcotest.failf "compile failed: %s" (Diagnostic.render diagnostic)

let run snapshot =
  match Eval.run_world ~entry:"Main" snapshot.Hot_reload.world with
  | value -> Value.show value
  | exception Eval.Runtime_error (_, message) -> Alcotest.failf "runtime: %s" message

let reload ?migrators snapshot sources =
  match Hot_reload.reload ?migrators snapshot sources with
  | Ok snapshot -> snapshot
  | Error diagnostic -> Alcotest.failf "reload failed: %s" (Diagnostic.render diagnostic)

let test_pure_helper_patch () =
  let old_source =
    "pub let helper (x : Int) : Int = x + 1\npub let main () : Int = helper 41\n"
  in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  Alcotest.(check string) "initial" "42" (run old_snapshot);
  let new_source =
    "pub let helper (x : Int) : Int = x + 2\npub let main () : Int = helper 41\n"
  in
  let next = reload old_snapshot [ ("Main.mf", new_source) ] in
  Alcotest.(check string) "patched" "43" (run next)

let contains needle haystack =
  let needle_length = String.length needle in
  let rec search index =
    index + needle_length <= String.length haystack
    && (String.sub haystack index needle_length = needle || search (index + 1))
  in
  search 0

let test_ref_root_is_rejected () =
  let source = "pub let state = ref_new 1\npub let main () : Int = ref_get state\n" in
  match Hot_reload.compile [ ("Main.mf", source) ] with
  | Ok _ -> Alcotest.fail "expected a non-Persist state-root rejection"
  | Error diagnostic ->
      let rendered = Diagnostic.render diagnostic in
      Alcotest.(check bool) "mentions Persist" true (contains "persistable" rendered)

let test_changed_type_is_rejected () =
  let old_source =
    "pub type Counter = { value : Int }\n\
     pub let state : Counter = { value = 1 }\n\
     pub let main () : Int = state.value\n"
  in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  ignore (run old_snapshot);
  let new_source =
    "pub type Counter = { value : Int, extra : Int }\n\
     pub let state : Counter = { value = 1, extra = 2 }\n\
     pub let main () : Int = state.value\n"
  in
  match Hot_reload.reload old_snapshot [ ("Main.mf", new_source) ] with
  | Ok _ -> Alcotest.fail "expected a changed-type rejection"
  | Error diagnostic ->
      let rendered = Diagnostic.render diagnostic in
      Alcotest.(check bool) "mentions changed" true (contains "changed" rendered)

let test_set_root_migration () =
  let old_source =
    "pub let items = set_insert 2 (set_insert 1 (set_empty ()))\n\
     pub let main () : Bool = set_mem 9 items\n"
  in
  let new_source =
    "pub let items = set_insert 9 (set_empty ())\n\
     pub let main () : Bool = set_mem 9 items\n"
  in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  Alcotest.(check string) "before" "false" (run old_snapshot);
  let next = reload old_snapshot [ ("Main.mf", new_source) ] in
  Alcotest.(check string) "migrated set" "false" (run next)

let test_transitive_change_is_rejected () =
  let old_source =
    "pub type Inner = { value : Int }\n\
     pub type Outer = { inner : Inner }\n\
     pub let state : Outer = { inner = { value = 1 } }\n\
     pub let main () : Int = state.inner.value\n"
  in
  let new_source =
    "pub type Inner = { value : Int, extra : Int }\n\
     pub type Outer = { inner : Inner }\n\
     pub let state : Outer = { inner = { value = 1, extra = 2 } }\n\
     pub let main () : Int = state.inner.value\n"
  in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  ignore (run old_snapshot);
  match Hot_reload.reload old_snapshot [ ("Main.mf", new_source) ] with
  | Ok _ -> Alcotest.fail "expected a transitive changed-type rejection"
  | Error _ -> ()

let test_method_slot_patch_on_retained_set () =
  let source helper =
    Printf.sprintf
      {|pub type Key = A | B | C
pub let helper (x : Int) : Int = %s
pub let rank (key : Key) : Int =
  match key with | A -> 1 | B -> 2 | C -> 3
impl Eq Key = {
  eq = fun a b ->
    match a with
    | A -> (match b with | A -> true | _ -> false)
    | B -> (match b with | B -> true | _ -> false)
    | C -> (match b with | C -> true | _ -> false)
}
impl Ord Key = {
  compare = fun a b ->
    if helper (rank a) < helper (rank b) then LT
    else if helper (rank a) == helper (rank b) then EQ
    else GT
}
pub let items = set_insert B (set_empty ())
pub let main () : Bool = set_mem A items
|}
      helper
  in
  let old_snapshot = compile [ ("Main.mf", source "0") ] in
  Alcotest.(check string) "old compare collapses" "true" (run old_snapshot);
  let next = reload old_snapshot [ ("Main.mf", source "x") ] in
  Alcotest.(check string) "new compare runs on retained set" "false" (run next)

let test_removed_type_is_rejected () =
  let old_source =
    "pub type Gone = { value : Int }\n\
     pub let state : Gone = { value = 1 }\n\
     pub let main () : Int = state.value\n"
  in
  let new_source = "pub let main () : Int = 0\n" in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  ignore (run old_snapshot);
  match Hot_reload.reload old_snapshot [ ("Main.mf", new_source) ] with
  | Ok _ -> Alcotest.fail "expected a removed-type rejection"
  | Error diagnostic ->
      let rendered = Diagnostic.render diagnostic in
      Alcotest.(check bool)
        "mentions removed" true
        (let needle = "removed" in
         let length = String.length needle in
         let rec search index =
           index + length <= String.length rendered
           && (String.sub rendered index length = needle || search (index + 1))
         in
         search 0
        )

let test_persist_constructor_condition_guard () =
  let source =
    "pub type OrdBox = | OrdBox : forall a. Ord a => a -> OrdBox deriving (Persist)\n"
  in
  match Driver.check_sources [ ("Main.mf", source) ] with
  | Ok _ -> Alcotest.fail "expected a constructor-condition rejection"
  | Error diagnostic ->
      let rendered = Diagnostic.render diagnostic in
      Alcotest.(check bool)
        "mentions constructor conditions" true
        (contains "constructor conditions" rendered)

let test_root_migrator_bypasses_structural_rejection () =
  let old_source =
    "pub type Counter = { value : Int }\n\
     pub let state : Counter = { value = 1 }\n\
     pub let main () : Int = state.value\n"
  in
  let new_source =
    "pub type Counter = { value : Int, extra : Int }\n\
     pub let state : Counter = { value = 1, extra = 2 }\n\
     pub let main () : Int = state.extra\n"
  in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  ignore (run old_snapshot);
  let migrated =
    Value.record
      [| (Symbol.intern "value", Value.VInt 1); (Symbol.intern "extra", Value.VInt 2) |]
  in
  let migrators =
    [ Hot_reload.Root_migrator { root_name = "Main.state"; fn = (fun _ -> migrated) } ]
  in
  let next = reload ~migrators old_snapshot [ ("Main.mf", new_source) ] in
  Alcotest.(check string) "root migrator result" "2" (run next)

let test_type_migrator_guards () =
  let old_source = "pub let main () : Int = 0\n" in
  let old_snapshot = compile [ ("Main.mf", old_source) ] in
  let reject migrator contains_text =
    match
      Hot_reload.reload ~migrators:[ migrator ] old_snapshot [ ("Main.mf", old_source) ]
    with
    | Ok _ -> Alcotest.fail "expected migrator registration to be rejected"
    | Error diagnostic ->
        Alcotest.(check bool)
          contains_text true
          (contains contains_text (Diagnostic.render diagnostic))
  in
  reject
    (Hot_reload.Type_migrator { module_name = "Main"; type_name = "Missing"; fn = Fun.id })
    "does not exist";
  let with_type source = compile [ ("Main.mf", old_source ^ source) ] in
  ignore (with_type "pub opaque type Saved = Saved Int deriving (Persist)\n");
  let snapshot = with_type "pub opaque type Saved = Saved Int deriving (Persist)\n" in
  ( match
      Hot_reload.reload
        ~migrators:
          [
            Hot_reload.Type_migrator
              { module_name = "Main"; type_name = "Saved"; fn = Fun.id };
          ]
        old_snapshot
        [ ("Main.mf", old_source) ]
    with
  | Ok _ -> Alcotest.fail "expected missing candidate type rejection"
  | Error diagnostic ->
      Alcotest.(check bool)
        "missing type" true
        (contains "does not exist" (Diagnostic.render diagnostic))
  );
  ignore snapshot

let test_migration_preserves_sharing () =
  let source =
    "pub type Node = { value : Int }\n\
     pub let shared : Node = { value = 7 }\n\
     pub let left = shared\n\
     pub let right = shared\n\
     pub let main () : Int = left.value\n"
  in
  let old_snapshot = compile [ ("Main.mf", source) ] in
  let next = reload old_snapshot [ ("Main.mf", source) ] in
  let find name =
    List.find_opt (fun (root, _, _) -> String.equal root name) next.Hot_reload.roots
  in
  match (find "Main.left", find "Main.right") with
  | Some (_, _, left), Some (_, _, right) ->
      Alcotest.(check bool) "shared node stays shared" true (left == right)
  | _ -> Alcotest.fail "missing migrated roots"

let test_key_collision_is_rejected () =
  let source helper =
    Printf.sprintf
      {|pub type Key = A | B | C
pub let helper (x : Int) : Int = %s
pub let rank (key : Key) : Int =
  match key with | A -> 1 | B -> 2 | C -> 3
impl Eq Key = {
  eq = fun a b ->
    match a with
    | A -> (match b with | A -> true | _ -> false)
    | B -> (match b with | B -> true | _ -> false)
    | C -> (match b with | C -> true | _ -> false)
}
impl Ord Key = {
  compare = fun a b ->
    if helper (rank a) < helper (rank b) then LT
    else if helper (rank a) == helper (rank b) then EQ
    else GT
}
pub let items = set_insert C (set_insert A (set_empty ()))
pub let main () : Bool = set_mem A items
|}
      helper
  in
  let old_snapshot = compile [ ("Main.mf", source "x") ] in
  Alcotest.(check string) "distinct" "true" (run old_snapshot);
  match Hot_reload.reload old_snapshot [ ("Main.mf", source "0") ] with
  | Ok _ -> Alcotest.fail "expected a key-collision rejection"
  | Error diagnostic ->
      Alcotest.(check bool)
        "mentions collision" true
        (contains "collides" (Diagnostic.render diagnostic))

let test_safepoint_id_is_positive () =
  let id1 = World.fresh_safepoint_id () in
  let id2 = World.fresh_safepoint_id () in
  Alcotest.(check bool) "first id > 0" true (id1 > 0);
  Alcotest.(check bool) "monotonic" true (id2 > id1)

let test_set_resorted_and_nonadjacent_collision () =
  let source helper =
    Printf.sprintf
      {|pub type Key = A | B | C
pub let helper (x : Int) : Int = %s
pub let rank (key : Key) : Int =
  match key with | A -> 1 | B -> 2 | C -> 3
impl Eq Key = {
  eq = fun a b ->
    match a with
    | A -> (match b with | A -> true | _ -> false)
    | B -> (match b with | B -> true | _ -> false)
    | C -> (match b with | C -> true | _ -> false)
}
impl Ord Key = {
  compare = fun a b ->
    if helper (rank a) < helper (rank b) then LT
    else if helper (rank a) == helper (rank b) then EQ
    else GT
}
pub let items = set_insert C (set_insert B (set_insert A (set_empty ())))
pub let main () : Bool = set_mem C items
|}
      helper
  in
  let old_snapshot = compile [ ("Main.mf", source "x") ] in
  Alcotest.(check string) "initial mem" "true" (run old_snapshot);
  (* Flip order: 0 - x; set must be re-sorted so set_mem still finds C. *)
  let flipped = reload old_snapshot [ ("Main.mf", source "0 - x") ] in
  Alcotest.(check string) "flipped order still finds C" "true" (run flipped);
  (* Non-adjacent collision: A (1) and C (3) both map to 1, while B (2) maps to 0. *)
  let colliding_helper = "if x == 2 then 0 else 1" in
  match Hot_reload.reload old_snapshot [ ("Main.mf", source colliding_helper) ] with
  | Ok _ -> Alcotest.fail "expected non-adjacent key-collision rejection"
  | Error diagnostic ->
      Alcotest.(check bool)
        "mentions collision" true
        (contains "collides" (Diagnostic.render diagnostic))

let () =
  Alcotest.run "mafuyu hot-reload"
    [
      ( "hot-reload",
        [
          Alcotest.test_case "pure-helper-patch" `Quick test_pure_helper_patch;
          Alcotest.test_case "ref-root-rejected" `Quick test_ref_root_is_rejected;
          Alcotest.test_case "changed-type-rejected" `Quick test_changed_type_is_rejected;
          Alcotest.test_case "set-root-migration" `Quick test_set_root_migration;
          Alcotest.test_case "transitive-change-rejected" `Quick
            test_transitive_change_is_rejected;
          Alcotest.test_case "method-slot-patch" `Quick
            test_method_slot_patch_on_retained_set;
          Alcotest.test_case "removed-type-rejected" `Quick test_removed_type_is_rejected;
          Alcotest.test_case "persist-constructor-guard" `Quick
            test_persist_constructor_condition_guard;
          Alcotest.test_case "root-migrator" `Quick
            test_root_migrator_bypasses_structural_rejection;
          Alcotest.test_case "type-migrator-guards" `Quick test_type_migrator_guards;
          Alcotest.test_case "sharing-preserved" `Quick test_migration_preserves_sharing;
          Alcotest.test_case "key-collision-rejected" `Quick
            test_key_collision_is_rejected;
          Alcotest.test_case "safepoint-id-positive" `Quick test_safepoint_id_is_positive;
          Alcotest.test_case "set-resorted-and-nonadjacent-collision" `Quick
            test_set_resorted_and_nonadjacent_collision;
        ]
      );
    ]
