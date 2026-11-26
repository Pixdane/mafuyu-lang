(* Phase 1a acceptance suite (IMPLEMENTATION_SPEC.md §4).

   The suite drives the in-memory type checker ([Driver.typecheck_sources])
   and a small number of kernel-level invariants that are easier to state
   directly ([Types] / [Unify]).  Source snippets use only Phase 1a syntax: no
   top-level [rec]/[and]; recursive groups are recovered by the driver's SCC
   pass.  Each rejection also pins the diagnostic phase where the spec assigns
   the failure to a specific layer. *)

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
  match Driver.typecheck_sources sources with
  | Ok modules -> modules
  | Error diagnostic ->
      Alcotest.failf "expected success, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

let check_error ?(phases = []) sources =
  match Driver.typecheck_sources sources with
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

let check_source source = check_sources [ ("main.mf", source) ]
let check_source_error ?phases source = check_error ?phases [ ("main.mf", source) ]

let module_named modules name =
  match
    List.find_opt
      (fun (module_ : Driver.checked_module) -> String.equal module_.name name)
      modules
  with
  | Some module_ -> module_
  | None ->
      let names =
        modules
        |> List.map (fun (module_ : Driver.checked_module) -> module_.name)
        |> String.concat ", "
      in
      Alcotest.failf "module %s not found in [%s]" name names

let check_module_names modules names =
  List.iter (fun name -> ignore (module_named modules name)) names

let check_typed_nonempty modules =
  List.iter
    (fun (module_ : Driver.checked_module) ->
      Alcotest.check Alcotest.bool
        (Printf.sprintf "module %s has typed declarations" module_.name)
        true (module_.typed <> [])
    )
    modules

(* ------------------------------------------------------------------ *)
(* T5: GADT branch may not bind an outer unannotated meta-variable      *)
(* ------------------------------------------------------------------ *)

let t5_program ~r_annotation =
  let parameter = if r_annotation then "(r : Ref Int)" else "r" in
  Printf.sprintf
    {mf|
pub type Expr a = | LitInt : Int -> Expr Int

pub let g (x : Expr a) %s : Unit =
  match x with
  | LitInt _ -> ref_set r 1
  | _ -> ()
|mf}
    parameter

let test_t5_untouchable_rejects_outer_parameter () =
  ignore (check_source_error ~phases:[ Diagnostic.Type ] (t5_program ~r_annotation:false))

let test_t5_annotated_parameter_is_accepted () =
  ignore (check_source (t5_program ~r_annotation:true))

let test_gadt_result_and_existential_scope () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
type Witness a = | ReflInt : Witness Int
let no_result (w : Witness a) = match w with | ReflInt -> 1
|mf}
    );
  let prefix = "type Box = | Pack : forall a. a -> Box\n" in
  ignore
    (check_source (prefix ^ "let discard (b : Box) : Unit = match b with | Pack _ -> ()"));
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       (prefix ^ "let leak (b : Box) = match b with | Pack x -> x")
    )

let test_existential_constructor_with_universal_index () =
  let prefix = "type PairBox a = | MkPair : forall b. a -> b -> PairBox a\n" in
  ignore
    (check_source
       (prefix
      ^ {mf|
let first (p : PairBox Int) = match p with | MkPair x _ -> x
let check_first () : Int = first (MkPair 1 true) + first (MkPair 2 "text")
|mf}
       )
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       (prefix ^ "let leak (p : PairBox Int) = match p with | MkPair _ x -> x")
    )

(* ------------------------------------------------------------------ *)
(* T6: fully annotated polymorphic recursion + scoped type variables   *)
(* ------------------------------------------------------------------ *)

let test_t6_polymorphic_recursion_and_scoped_variables () =
  let modules =
    check_source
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

pub let outer (init : a) : List a =
  let rec loop (acc : List a) (n : Int) : List a =
    if n == 0 then acc else loop (Cons init acc) (n - 1)
  in loop Nil 3
|mf}
  in
  check_module_names modules [ "Main" ];
  check_typed_nonempty modules

let test_t6_matrix () =
  (* The same GADT at two instantiations, driven only through [eval]'s
     polymorphic signature. *)
  ignore
    (check_source
       {mf|
pub type Expr a =
  | LitInt : Int -> Expr Int
  | LitBool : Bool -> Expr Bool

pub val eval : forall a. Expr a -> a

pub let as_int (e : Expr Int) : Int = eval e
pub let as_bool (e : Expr Bool) : Bool = eval e
|mf}
    )

(* ------------------------------------------------------------------ *)
(* T12: row-polymorphic variants, peel/inject and label shadowing      *)
(* ------------------------------------------------------------------ *)

let test_t12_row_variant_conversion () =
  ignore
    (check_source
       {mf|
pub let convert (v : [ `B Bool | r ]) : [ `A Int | r ] =
  match v with
  | `B b -> `A 1
  | -`B rest -> +`A rest
|mf}
    )

let test_t12_same_label_shadowing () =
  ignore
    (check_source
       {mf|
pub let shadow (v : Variant { A : Int, A : String | r }) : String =
  match v with
  | -`A (`A (s : String)) -> s
  | _ -> ""
|mf}
    )

(* ------------------------------------------------------------------ *)
(* T16 / T58: non-expansive value restriction on every entry point      *)
(* ------------------------------------------------------------------ *)

let test_t58_covariant_and_variable_passing_pass () =
  ignore
    (check_source
       {mf|
pub val exploit : (forall a. Ref (Option a)) -> Int
pub val relay : (forall a. Ref (Option a)) -> Int
pub let relay r = exploit r
pub let relay_alias = relay

pub val make_option : forall a. Unit -> Option a
pub val make_list : forall a. Unit -> List a
pub let good_option : forall a. Option a = make_option ()
pub let good_list = make_list ()
|mf}
    )

let test_t58_signature_with_expansive_binding_rejected () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
pub val bad : forall a. Ref (Option a)

pub let bad = ref_new None
|mf}
    )

let test_t58_expansive_public_binding_rejected () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Type; Diagnostic.Module ]
       {mf|
pub let bad = ref_new None
|mf}
    )

let test_t16_promotion_is_not_expansive () =
  ignore (check_source {mf|
pub let promoted_int : Option Int = Some 0
|mf})

let test_t58_rank_n_argument_rejected () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
val exploit : (forall a. Ref (Option a)) -> Int
let bad = exploit (Ref.new None)
|mf}
    )

let test_t16_expansive_local_binding_stays_weak () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
let bad () =
  let cell = Ref.new None in
  let first = Ref.set cell (Some 1) in
  Ref.set cell (Some true)
|mf}
    )

(* ------------------------------------------------------------------ *)
(* T28: recursive bindings need a syntactic function right-hand side   *)
(* ------------------------------------------------------------------ *)

let test_t28_non_function_self_recursion_rejected () =
  ignore (check_source_error ~phases:[ Diagnostic.Type ] {mf|
pub let x : Int = x + 1
|mf})

let test_t28_applied_self_recursion_rejected () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
pub let identity (v : a) : a = v

pub let f : a -> b = identity f
|mf}
    )

let test_t28_explicit_function_is_accepted () =
  ignore
    (check_source
       {mf|
pub let f : Int -> Int = fun (x : Int) -> x

pub let g : Int -> Int = (fun (x : Int) -> x)

(* Recursive but syntactically a function: T28 accepts the group. *)
pub let countdown : Int -> Int =
  (fun (x : Int) -> if x == 0 then 0 else countdown (x - 1))
|mf}
    )

(* ------------------------------------------------------------------ *)
(* T70: variant fallback identity and non-saturated aliases            *)
(* ------------------------------------------------------------------ *)

let test_t70_fallback_preserves_type () =
  ignore
    (check_source
       {mf|
pub let keep (v : [ `A Int | r ]) : [ `A Int | r ] =
  match v with
  | `A (x : Int) -> v
  | other -> other
|mf}
    )

let test_t70_bare_alias_in_higher_order_position_rejected () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind ]
       {mf|
alias Id a = a

pub type Higher (f : Type -> Type) = | H (f Int)
pub val bad : Higher Id
|mf}
    )

let test_t70_bare_alias_as_value_type_rejected () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind ]
       {mf|
alias Id a = a

pub val bad : Id
|mf}
    )

let test_t70_alias_cycle_rejected () =
  ignore (check_source_error ~phases:[ Diagnostic.Kind ] {mf|
alias A = B
alias B = A
|mf})

let test_saturated_alias_expands_across_modules () =
  ignore
    (check_sources
       [
         ("a.mf", "pub alias RowBox a = Rec { value : a }");
         ("b.mf", "use A { RowBox }\npub let read (x : RowBox Int) : Int = x.value");
       ]
    )

(* ------------------------------------------------------------------ *)
(* T72: W_branch tuple-order independence and inductive Kind bases     *)
(* ------------------------------------------------------------------ *)

let test_t72_tuple_order_independence () =
  ignore
    (check_source
       {mf|
pub type Witness a = | ReflInt : Witness Int

pub let pair_fwd (w : Witness a) rec_x : (Int, Int) =
  ((match w with | ReflInt -> rec_x.b) : Int, rec_x.b + 1)

pub let pair_rev (w : Witness a) rec_x : (Int, Int) =
  (rec_x.b + 1, (match w with | ReflInt -> rec_x.b) : Int)
|mf}
    )

let test_t72_kind_with_base_is_accepted () =
  ignore
    (check_source
       {mf|
pub kind Nat = Zero | Succ Nat

pub type Vec (n : Nat) = { tag : Int }
|mf}
    )

let test_t72_unbased_recursive_kind_rejected () =
  ignore (check_source_error ~phases:[ Diagnostic.Kind ] {mf|
pub kind Inf = Step Inf
|mf})

let test_t72_kind_constructor_arguments_reject_arrow () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind ]
       {mf|
pub kind Bad = Wrap (Type -> Type)
|mf}
    )

let test_t72_empty_kind_rejected () =
  ignore (check_source_error ~phases:[ Diagnostic.Kind ] "pub kind VoidKind = {}")

let test_constraint_kind_cannot_be_quantified () =
  List.iter
    (fun source -> ignore (check_source_error ~phases:[ Diagnostic.Kind ] source))
    [ "val bad : forall (a : Constraint). Int"; "type Bad (f : Type -> Constraint) = C" ]

(* ------------------------------------------------------------------ *)
(* SCC / lexical scope                                                 *)
(* ------------------------------------------------------------------ *)

let test_scc_forward_types_both_orders () =
  let forward =
    check_sources
      [
        ( "a.mf",
          {mf|
pub type First = | MkFirst Second
pub type Second = | MkSecond Int
|mf}
        );
      ]
  in
  check_module_names forward [ "A" ];
  let reversed =
    check_sources
      [
        ( "a.mf",
          {mf|
pub type Second = | MkSecond Int
pub type First = | MkFirst Second
|mf}
        );
      ]
  in
  check_module_names reversed [ "A" ];
  (* Truly mutual type definitions without a declaration-order base. *)
  ignore
    (check_sources
       [
         ( "a.mf",
           {mf|
pub type Ping = { pong : Pong }
pub type Pong = { ping : Ping }
|mf}
         );
       ]
    )

let test_scc_mutual_lets_both_orders () =
  let forward =
    {mf|
pub let even (n : Int) : Bool = if n == 0 then true else odd (n - 1)
pub let odd (n : Int) : Bool = if n == 0 then false else even (n - 1)
|mf}
  in
  let reversed =
    {mf|
pub let odd (n : Int) : Bool = if n == 0 then false else even (n - 1)
pub let even (n : Int) : Bool = if n == 0 then true else odd (n - 1)
|mf}
  in
  ignore (check_source forward);
  ignore (check_source reversed)

let test_local_scope_shadowing_and_local_recursion () =
  ignore
    (check_source
       {mf|
pub let shadow (x : Int) : Int = let x = x + 1 in x

pub let local_rec (n : Int) : Int =
  let rec f (x : Int) : Int = if x == 0 then 0 else g (x - 1)
  and g (x : Int) : Int = f x
  in f n
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Module interfaces, use declarations and opaque isolation            *)
(* ------------------------------------------------------------------ *)

let secret_sources =
  [
    ( "a.mf",
      {mf|
pub opaque type Secret = { hidden : Int }

pub let make (n : Int) : Secret = { hidden = n }
|mf}
    );
    ("b.mf", {mf|
use A { Secret }

pub let break (s : Secret) : Int = s.hidden
|mf});
  ]

let test_opaque_field_hidden () =
  ignore (check_sources [ List.nth secret_sources 0 ]);
  ignore (check_error ~phases:[ Diagnostic.Module; Diagnostic.Type ] secret_sources)

let hidden_constructor_sources =
  [
    ( "a.mf",
      {mf|
pub opaque type Hidden = | MkHidden Int

pub let wrap (n : Int) : Hidden = MkHidden n
|mf}
    );
    ( "b.mf",
      {mf|
use A { Hidden (..) }

pub let bad (h : Hidden) : Int =
  match h with | MkHidden n -> n
|mf}
    );
  ]

let test_opaque_constructor_hidden () =
  ignore (check_sources [ List.nth hidden_constructor_sources 0 ]);
  ignore
    (check_error ~phases:[ Diagnostic.Module; Diagnostic.Type ] hidden_constructor_sources)

let test_constructor_import_requires_wildcard () =
  ignore
    (check_error ~phases:[ Diagnostic.Module ]
       [
         ("a.mf", {mf|
pub type Color = | Red | Green
|mf});
         ("b.mf", {mf|
use A { Color, Red }

pub let c : Color = Red
|mf});
       ]
    )

let test_type_only_import_does_not_expose_constructors () =
  ignore
    (check_error
       ~phases:[ Diagnostic.Module; Diagnostic.Type ]
       [
         ("a.mf", {mf|
pub type Color = | Red | Green
|mf});
         ("b.mf", {mf|
use A { Color }

pub let c : Color = Red
|mf});
       ]
    )

let test_constructor_import_with_wildcard_is_accepted () =
  ignore
    (check_sources
       [
         ("a.mf", {mf|
pub type Color = | Red | Green
|mf});
         ("b.mf", {mf|
use A { Color (..) }

pub let c : Color = Red
|mf});
       ]
    )

let private_sources =
  [ ("a.mf", {mf|
type Private = { p : Int }
let private_value (n : Int) : Int = n
|mf}) ]

let test_private_type_import_rejected () =
  ignore
    (check_error ~phases:[ Diagnostic.Module ]
       (private_sources
       @ [ ("b.mf", {mf|
use A { Private }

pub let touch (p : Private) : Int = 1
|mf}) ]
       )
    )

let test_private_value_import_rejected () =
  ignore
    (check_error ~phases:[ Diagnostic.Module ]
       (private_sources
       @ [
           ( "b.mf",
             {mf|
use A { private_value }

pub let use_it (n : Int) : Int = private_value n
|mf}
           );
         ]
       )
    )

let test_public_interface_filters_private_names () =
  let modules =
    check_sources
      [
        ( "a.mf",
          {mf|
pub type Color = | Red | Green

pub let make_red (n : Int) : Color = Red

let private_helper (n : Int) : Int = n
pub let use_private_helper (n : Int) : Int = private_helper n
|mf}
        );
      ]
  in
  let iface = (module_named modules "A").iface in
  Alcotest.check Alcotest.bool "public type is exported" true
    (Option.is_some (Module_iface.find_type iface "Color"));
  Alcotest.check Alcotest.bool "public constructor is exported" true
    (Option.is_some (Module_iface.find_constructor iface "Red"));
  Alcotest.check Alcotest.bool "public value is exported" true
    (Option.is_some (Module_iface.find_value iface "make_red"));
  Alcotest.check Alcotest.bool "private value is not exported" true
    (Option.is_none (Module_iface.find_value iface "private_helper"))

let test_opaque_interface_erases_layout () =
  let modules =
    check_sources
      [
        ( "a.mf",
          {mf|
pub opaque type Secret = { hidden : Int }

pub let make (n : Int) : Secret = { hidden = n }
|mf}
        );
      ]
  in
  let iface = (module_named modules "A").iface in
  match Module_iface.find_type iface "Secret" with
  | Some (Kind.Nominal nominal) ->
      Alcotest.check Alcotest.bool "opaque constructors are erased" true
        (nominal.constructors = []);
      Alcotest.check Alcotest.bool "opaque fields are erased" true (nominal.fields = []);
      Alcotest.check Alcotest.bool "opaque layout is abstract" true
        (nominal.layout = Kind.Abstract)
  | Some (Kind.Alias _) -> Alcotest.fail "opaque type exported as an alias"
  | None -> Alcotest.fail "opaque type name must stay exported"

let test_opaque_variance_checked () =
  let checked =
    check_source "pub opaque type Default a = D a\npub opaque type Positive +a = P a"
  in
  let iface = (module_named checked "Main").iface in
  let parameter name =
    match Module_iface.find_type iface name with
    | Some (Kind.Nominal { info = { variances = [ variance ]; roles = [ role ]; _ }; _ })
      ->
        (variance, role)
    | _ -> Alcotest.failf "expected one opaque parameter for %s" name
  in
  let check name variance =
    Alcotest.check Alcotest.bool name true (parameter name = (variance, Types.Nominal))
  in
  check "Default" Types.Invariant;
  check "Positive" Types.Covariant;
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind ]
       "pub opaque type Misdeclared +a = M (Ref a)"
    )

let test_module_dependency_order () =
  let modules =
    check_sources
      [
        ("b.mf", {mf|
use A { a }

pub let b : Int = a
|mf});
        ("a.mf", {mf|
pub let a : Int = 1
|mf});
      ]
  in
  let names = List.map (fun (module_ : Driver.checked_module) -> module_.name) modules in
  Alcotest.check (Alcotest.list Alcotest.string) "dependency order" [ "A"; "B" ] names

let test_cyclic_use_rejected () =
  ignore
    (check_error ~phases:[ Diagnostic.Module ]
       [
         ("a.mf", {mf|
use B { b }

pub let a : Int = b
|mf});
         ("b.mf", {mf|
use A { a }

pub let b : Int = a
|mf});
       ]
    )

let test_core_is_implicitly_preloaded () =
  let modules =
    check_source
      {mf|
pub let arithmetic (x : Int) (y : Int) : Int = x + y * 2
pub let comparison (x : Int) (y : Int) : Bool = x == y

pub let option_value : Option Int = Some 1
pub let list_value : List Int = Cons 1 Nil

pub let ref_value : Ref Int = ref_new 1
pub let ref_get_value (r : Ref Int) : Int = ref_get r
pub let ref_set_value (r : Ref Int) (v : Int) : Unit = ref_set r v
|mf}
  in
  check_module_names modules [ "Main" ];
  check_typed_nonempty modules

let test_check_modules_reads_files () =
  let source = "pub let identity (x : Int) : Int = x\n" in
  let path = Filename.temp_file "mafuyu_phase1a" ".mf" in
  Fun.protect
    ~finally:(fun () -> try Sys.remove path with Sys_error _ -> ())
    (fun () ->
      let channel = open_out_bin path in
      output_string channel source;
      close_out channel;
      match Driver.check_modules [ path ] with
      | Ok modules ->
          Alcotest.check Alcotest.bool "file check produced a module" true (modules <> []);
          Alcotest.check Alcotest.bool "file module has typed declarations" true
            (List.exists
               (fun (module_ : Driver.checked_module) -> module_.typed <> [])
               modules
            )
      | Error diagnostic -> Alcotest.failf "file check failed:\n%s" (rendered diagnostic)
    )

(* ------------------------------------------------------------------ *)
(* Kernel: Undo Trail, row equality and the GADT touchable guard       *)
(* ------------------------------------------------------------------ *)

let int_type =
  Types.TCon
    (Types.make_con ~origin_module:"Test" ~visibility:Core_ast.Public ~name:"Int"
       ~kind:Types.KType ~variances:[] ~roles:[]
    )

let string_type =
  Types.TCon
    (Types.make_con ~origin_module:"Test" ~visibility:Core_ast.Public ~name:"String"
       ~kind:Types.KType ~variances:[] ~roles:[]
    )

let bool_type =
  Types.TCon
    (Types.make_con ~origin_module:"Test" ~visibility:Core_ast.Public ~name:"Bool"
       ~kind:Types.KType ~variances:[] ~roles:[]
    )

let arrow left right = Types.TArrow (left, right)
let tuple elements = Types.TTuple elements
let row_field label typ rest = Types.TRow_extend (Symbol.intern label, typ, rest)

let row fields rest =
  List.fold_right (fun (label, typ) acc -> row_field label typ acc) fields rest

let is_unlinked typ = match Types.repr typ with Types.TVar _ -> true | _ -> false

let test_unify_rollback_on_failure () =
  let meta = Types.fresh ~level:0 Types.KType in
  ( match
      Unify.unify (tuple [ meta; int_type ]) (tuple [ int_type; arrow int_type int_type ])
    with
  | Ok () -> Alcotest.fail "expected the tuple unification to fail"
  | Error _ -> ()
  );
  Alcotest.check Alcotest.bool "failed unification rolled back the meta" true
    (is_unlinked meta)

let test_trail_rollback_undoes_successful_binding () =
  let meta = Types.fresh ~level:0 Types.KType in
  let snapshot = Types.Trail.snapshot () in
  ( match Unify.unify meta int_type with
  | Ok () -> ()
  | Error _ -> Alcotest.fail "expected the meta to bind to Int"
  );
  Types.Trail.rollback snapshot;
  Alcotest.check Alcotest.bool "Trail.rollback undid the binding" true (is_unlinked meta)

let test_unify_occurs_check () =
  let meta = Types.fresh ~level:0 Types.KType in
  ( match Unify.unify meta (tuple [ meta ]) with
  | Ok () -> Alcotest.fail "expected an occurs-check failure"
  | Error _ -> ()
  );
  Alcotest.check Alcotest.bool "occurs-check left the meta unlinked" true
    (is_unlinked meta)

let test_unify_rows_commute_distinct_labels () =
  let left = row [ ("x", int_type); ("y", bool_type) ] Types.TRow_empty in
  let right = row [ ("y", bool_type); ("x", int_type) ] Types.TRow_empty in
  match Unify.unify left right with
  | Ok () -> ()
  | Error _ -> Alcotest.fail "distinct row labels should commute"

let test_unify_rows_with_shared_tail () =
  let tail = Types.fresh ~level:0 Types.KRow in
  let linked = Types.fresh ~level:1 Types.KRow in
  ( match Unify.unify linked tail with
  | Ok () -> ()
  | Error err -> Alcotest.fail (Unify.show_error err)
  );
  let left = row [ ("x", int_type); ("y", bool_type) ] linked in
  let right = row [ ("y", bool_type); ("x", int_type) ] tail in
  ( match Unify.unify left right with
  | Ok () -> ()
  | Error err -> Alcotest.fail (Unify.show_error err)
  );
  Alcotest.check Alcotest.bool "the common suffix remains open" true (is_unlinked tail);
  let different = row [ ("z", string_type) ] tail in
  List.iter
    (fun (left, right) ->
      match Unify.unify left right with
      | Error (Unify.Clash _) -> ()
      | Error Unify.Blocked -> Alcotest.fail "a shared suffix cannot make progress"
      | Ok () -> Alcotest.fail "rows with mismatched labels and the same tail unified"
    )
    [ (left, different); (different, left) ];
  Alcotest.check Alcotest.bool "neither failure extended the common suffix" true
    (is_unlinked tail)

let test_unify_rows_same_label_keep_order () =
  let left = row [ ("x", int_type) ] Types.TRow_empty in
  let right = row [ ("x", string_type) ] Types.TRow_empty in
  match Unify.unify left right with
  | Error (Unify.Clash _) -> ()
  | Error Unify.Blocked -> Alcotest.fail "same-label mismatch should be a hard clash"
  | Ok () -> Alcotest.fail "same-label mismatch should not unify"

let test_unify_touchable_guard_blocks_outer_meta () =
  let outer = Types.fresh ~level:0 Types.KType in
  ( match Unify.unify ~gadt_level:1 outer int_type with
  | Error Unify.Blocked -> ()
  | Error (Unify.Clash message) -> Alcotest.failf "expected Blocked, got Clash %s" message
  | Ok () -> Alcotest.fail "touchable guard failed to block the outer meta"
  );
  Alcotest.check Alcotest.bool "blocked unification left the meta unlinked" true
    (is_unlinked outer)

let test_unify_prefers_hard_clash () =
  let outer = Types.fresh ~level:0 Types.KType in
  match
    Unify.unify ~gadt_level:1 (tuple [ outer; int_type ]) (tuple [ int_type; string_type ])
  with
  | Error (Unify.Clash _) -> ()
  | Error Unify.Blocked ->
      Alcotest.fail "a hard clash elsewhere must take precedence over Blocked"
  | Ok () -> Alcotest.fail "expected a hard clash"

let test_unify_blocked_tail_does_not_hide_clash () =
  let outer = Types.fresh ~level:0 Types.KRow in
  let local = Types.fresh ~level:1 Types.KRow in
  let left = row [ ("a", int_type); ("b", int_type) ] local in
  let right = row [ ("b", bool_type) ] outer in
  match Unify.unify ~gadt_level:1 left right with
  | Error (Unify.Clash _) -> ()
  | Error Unify.Blocked -> Alcotest.fail "locked tail hid a known field mismatch"
  | Ok () -> Alcotest.fail "incompatible field types unified"

let test_qualified_unification_preserves_premises () =
  let head =
    Types.TCon
      (Types.make_con ~origin_module:"Test" ~visibility:Core_ast.Public ~name:"Guard"
         ~kind:(Types.KArrow (Types.KType, Types.KConstraint))
         ~variances:[ Types.Invariant ] ~roles:[ Types.Nominal ]
      )
  in
  let predicate ty = Types.CPred (Types.TApp (head, ty)) in
  let scheme name =
    let binder = Types.fresh_binder ~name Types.KType in
    let bound = Types.TBound binder in
    Types.TForall ([ binder ], Types.TQual ([ predicate bound ], arrow bound int_type))
  in
  ( match Unify.unify (scheme "a") (scheme "b") with
  | Ok () -> ()
  | Error diagnostic -> Alcotest.fail (Unify.show_error diagnostic)
  );
  let a = Types.TQual ([ predicate int_type ], int_type) in
  let b = Types.TQual ([ predicate bool_type ], int_type) in
  match Unify.unify a b with
  | Error (Unify.Clash _) -> ()
  | Error Unify.Blocked -> Alcotest.fail "rigid premise mismatch was deferred"
  | Ok () -> Alcotest.fail "different premises unified"

let test_shared_tail_record_extensions () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
pub let bad r =
  let a = #{ x = 1, y = true | r } in
  let b = #{ z = "s" | r } in
  if true then a else b
|mf}
    )

let test_structural_record_pattern_tail () =
  ignore
    (check_source
       {mf|
let exact () : Int = match #{ x = 1 } with | #{ x = a } -> a
let rest () : Bool = match #{ x = 1, y = true } with | #{ x = _ | r } -> r.y
let wildcard () : Int = match #{ x = 1, y = true } with | #{ x = a | _ } -> a
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
let bad () : Int = match #{ x = 1, y = true } with | #{ x = a } -> a
|mf}
    )

let test_qualified_same_module_recursion () =
  ignore
    (check_source
       {mf|
pub let even n = if n == 0 then true else Main.odd (n - 1)
let odd n = if n == 0 then false else Main.even (n - 1)
|mf}
    )

let test_typed_pattern_declarations () =
  let main =
    module_named
      (check_source
         {mf|
pub pattern Wrapped x = Some x
pub pattern Positive n : Int = view? x -> if x > 0 then Some x else None
pub let inspect (n : Int) : Int = match n with | Positive x -> x | _ -> 0
|mf}
      )
      "Main"
  in
  match main.typed with
  | Typed_ast.Pattern (_, _, Typed_ast.Synonym { node = Typed_ast.P_con _; _ })
    :: Typed_ast.Pattern (_, _, Typed_ast.View (true, { node = Typed_ast.E_fun _; _ }))
    :: _ ->
      Alcotest.check Alcotest.bool "public view exports a scheme" true
        (Option.is_some (Module_iface.find_pattern main.iface "Positive"))
  | _ -> Alcotest.fail "typed pattern and view declarations were not retained"

(* ------------------------------------------------------------------ *)
(* Suites                                                              *)
(* ------------------------------------------------------------------ *)

let case name fn = Alcotest.test_case name `Quick fn

let t5_cases =
  [
    case "gadt-branch-rejects-outer-unannotated-parameter"
      test_t5_untouchable_rejects_outer_parameter;
    case "annotated-outer-parameter-is-accepted" test_t5_annotated_parameter_is_accepted;
    case "known-result-and-existential-scope" test_gadt_result_and_existential_scope;
    case "existential-constructor-with-universal-index"
      test_existential_constructor_with_universal_index;
  ]

let t6_cases =
  [
    case "polymorphic-recursion-and-scoped-type-variables"
      test_t6_polymorphic_recursion_and_scoped_variables;
    case "gadt-signature-instantiations" test_t6_matrix;
  ]

let t12_cases =
  [
    case "row-variant-peel-and-inject" test_t12_row_variant_conversion;
    case "same-label-shadowing" test_t12_same_label_shadowing;
    case "shared-tail-record-extensions-are-rejected" test_shared_tail_record_extensions;
    case "structural-record-pattern-tail" test_structural_record_pattern_tail;
  ]

let value_restriction_cases =
  [
    case "covariant-promotion-and-variable-passing-pass"
      test_t58_covariant_and_variable_passing_pass;
    case "signature-with-expansive-binding-rejected"
      test_t58_signature_with_expansive_binding_rejected;
    case "expansive-public-binding-rejected" test_t58_expansive_public_binding_rejected;
    case "rank-n-expansive-argument-rejected" test_t58_rank_n_argument_rejected;
    case "expansive-local-binding-stays-weak" test_t16_expansive_local_binding_stays_weak;
    case "constructor-promotion-is-nonexpansive" test_t16_promotion_is_not_expansive;
  ]

let t28_cases =
  [
    case "non-function-self-recursion-rejected"
      test_t28_non_function_self_recursion_rejected;
    case "applied-self-recursion-rejected" test_t28_applied_self_recursion_rejected;
    case "explicit-function-right-hand-side-accepted"
      test_t28_explicit_function_is_accepted;
  ]

let t70_cases =
  [
    case "variant-fallback-preserves-type" test_t70_fallback_preserves_type;
    case "bare-alias-in-higher-order-position-rejected"
      test_t70_bare_alias_in_higher_order_position_rejected;
    case "bare-alias-as-value-type-rejected" test_t70_bare_alias_as_value_type_rejected;
    case "alias-cycle-rejected" test_t70_alias_cycle_rejected;
    case "saturated-alias-expands-across-modules"
      test_saturated_alias_expands_across_modules;
  ]

let t72_cases =
  [
    case "tuple-order-independence" test_t72_tuple_order_independence;
    case "kind-with-base-accepted" test_t72_kind_with_base_is_accepted;
    case "unbased-recursive-kind-rejected" test_t72_unbased_recursive_kind_rejected;
    case "kind-constructor-arrow-argument-rejected"
      test_t72_kind_constructor_arguments_reject_arrow;
    case "empty-kind-rejected" test_t72_empty_kind_rejected;
    case "constraint-kind-cannot-be-quantified" test_constraint_kind_cannot_be_quantified;
  ]

let module_cases =
  [
    case "scc-forward-types-both-orders" test_scc_forward_types_both_orders;
    case "scc-mutual-lets-both-orders" test_scc_mutual_lets_both_orders;
    case "qualified-same-module-recursion" test_qualified_same_module_recursion;
    case "typed-pattern-declarations" test_typed_pattern_declarations;
    case "local-shadowing-and-local-recursion"
      test_local_scope_shadowing_and_local_recursion;
    case "opaque-field-hidden" test_opaque_field_hidden;
    case "opaque-constructor-hidden" test_opaque_constructor_hidden;
    case "constructor-import-requires-wildcard" test_constructor_import_requires_wildcard;
    case "type-only-import-hides-constructors"
      test_type_only_import_does_not_expose_constructors;
    case "constructor-import-with-wildcard"
      test_constructor_import_with_wildcard_is_accepted;
    case "private-type-import-rejected" test_private_type_import_rejected;
    case "private-value-import-rejected" test_private_value_import_rejected;
    case "interface-filters-private-names" test_public_interface_filters_private_names;
    case "opaque-interface-erases-layout" test_opaque_interface_erases_layout;
    case "opaque-variance-checked" test_opaque_variance_checked;
    case "dependency-order" test_module_dependency_order;
    case "cyclic-use-rejected" test_cyclic_use_rejected;
    case "core-implicitly-preloaded" test_core_is_implicitly_preloaded;
    case "check-modules-reads-files" test_check_modules_reads_files;
  ]

let unify_cases =
  [
    case "failed-unification-rolls-back" test_unify_rollback_on_failure;
    case "trail-rollback-undoes-binding" test_trail_rollback_undoes_successful_binding;
    case "occurs-check" test_unify_occurs_check;
    case "distinct-row-labels-commute" test_unify_rows_commute_distinct_labels;
    case "shared-tail-commutes-or-clashes" test_unify_rows_with_shared_tail;
    case "same-label-keeps-order" test_unify_rows_same_label_keep_order;
    case "gadt-touchable-guard" test_unify_touchable_guard_blocks_outer_meta;
    case "hard-clash-takes-precedence" test_unify_prefers_hard_clash;
    case "blocked-tail-does-not-hide-clash" test_unify_blocked_tail_does_not_hide_clash;
    case "qualified-unification-preserves-premises"
      test_qualified_unification_preserves_premises;
  ]

let () =
  Alcotest.run "mafuyu phase1a"
    [
      ("t5", t5_cases);
      ("t6", t6_cases);
      ("t12", t12_cases);
      ("value_restriction", value_restriction_cases);
      ("t28", t28_cases);
      ("t70", t70_cases);
      ("t72", t72_cases);
      ("modules", module_cases);
      ("unify", unify_cases);
    ]
