(* Phase 2a acceptance suite (IMPLEMENTATION_SPEC.md §4).

   Three layers are exercised:

   - the surface checker ([Driver.check_sources]) for variance/role inference,
     newtype guards, Coercible-based inference and trait/impl declarations;
   - the interpreter ([Driver.run_sources]) for the zero-cost [coerce]
     identity primitive and exact numeric results;
   - the type kernel ([Types]) and the standalone solver ([Coercible.solve])
     for qualified-type preservation and the finite proof search, including
     local GADT/signature evidence and cross-module axiom visibility. *)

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

let check_sources sources =
  match Driver.check_sources sources with
  | Ok modules -> modules
  | Error diagnostic ->
      Alcotest.failf "expected success, got a %s diagnostic:\n%s"
        (phase_name diagnostic.Diagnostic.phase)
        (rendered diagnostic)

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

(* ------------------------------------------------------------------ *)
(* Testable metadata                                                   *)
(* ------------------------------------------------------------------ *)

let role_testable =
  Alcotest.testable
    (fun formatter role ->
      Format.pp_print_string formatter
        ( match role with
        | Types.Representational -> "representational"
        | Types.Nominal -> "nominal"
        )
    )
    ( = )

let variance_testable =
  Alcotest.testable
    (fun formatter variance ->
      Format.pp_print_string formatter
        ( match variance with
        | Types.Covariant -> "covariant"
        | Types.Contravariant -> "contravariant"
        | Types.Invariant -> "invariant"
        | Types.Bivariant -> "bivariant"
        )
    )
    ( = )

let has_role expected roles =
  Alcotest.check (Alcotest.list role_testable) "roles" expected roles

let has_variances expected variances =
  Alcotest.check (Alcotest.list variance_testable) "variances" expected variances

let nominal_of iface name =
  match Module_iface.find_type iface name with
  | Some (Kind.Nominal nominal) -> nominal
  | Some (Kind.Alias _) ->
      Alcotest.failf "%s was exported as an alias, not a nominal type" name
  | None -> Alcotest.failf "type %s is not exported" name

(* ------------------------------------------------------------------ *)
(* Variance / role inference                                           *)
(* ------------------------------------------------------------------ *)

let variance_fixture =
  {mf|
pub type Quantity u = { raw : Float }
pub type AnyBox (u : Traits) = { raw : Any u }
pub type Expr a = | LitInt : Int -> Expr Int
pub type Equal a b = | Refl : forall c. Equal c c
pub type RefOpt (f : Type -> Type) = | MkRefOpt (Ref (f Int))
pub type SetApp (f : Type -> Type) = | MkSetApp (Set (f Int))
pub type App (f : Type -> Type) a = | MkApp (f a)
pub type Contra a = | MkContra (a -> Int)
pub type Box +a = { value : a }
pub type Nom (nominal a) = { value : a }
|mf}

let test_variance_and_role_inference () =
  let modules = check_source variance_fixture in
  let iface = (module_named modules "Main").iface in
  let quantity = nominal_of iface "Quantity" in
  has_role [ Types.Representational ] quantity.info.roles;
  has_variances [ Types.Bivariant ] quantity.info.variances;
  let any_box = nominal_of iface "AnyBox" in
  has_role [ Types.Nominal ] any_box.info.roles;
  let expr = nominal_of iface "Expr" in
  has_role [ Types.Nominal ] expr.info.roles;
  has_variances [ Types.Invariant ] expr.info.variances;
  let equal = nominal_of iface "Equal" in
  has_role [ Types.Nominal; Types.Nominal ] equal.info.roles;
  has_variances [ Types.Invariant; Types.Invariant ] equal.info.variances;
  let ref_opt = nominal_of iface "RefOpt" in
  has_role [ Types.Representational ] ref_opt.info.roles;
  has_variances [ Types.Invariant ] ref_opt.info.variances;
  let set_app = nominal_of iface "SetApp" in
  has_role [ Types.Nominal ] set_app.info.roles;
  let app = nominal_of iface "App" in
  has_role [ Types.Representational; Types.Nominal ] app.info.roles;
  has_variances [ Types.Covariant; Types.Invariant ] app.info.variances;
  let contra = nominal_of iface "Contra" in
  has_role [ Types.Representational ] contra.info.roles;
  has_variances [ Types.Contravariant ] contra.info.variances;
  let box = nominal_of iface "Box" in
  has_variances [ Types.Covariant ] box.info.variances;
  let nom = nominal_of iface "Nom" in
  has_role [ Types.Nominal ] nom.info.roles

let test_mutually_recursive_variance () =
  let modules =
    check_source
      {mf|
pub type Even a = | EvenNil | EvenNext a (Odd a)
pub type Odd a = | OddNext a (Even a)
|mf}
  in
  let iface = (module_named modules "Main").iface in
  let even = nominal_of iface "Even" in
  has_role [ Types.Representational ] even.info.roles;
  has_variances [ Types.Covariant ] even.info.variances;
  let odd = nominal_of iface "Odd" in
  has_role [ Types.Representational ] odd.info.roles;
  has_variances [ Types.Covariant ] odd.info.variances

let test_explicit_variance_agrees_and_conflicts () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind ]
       {mf|
pub type BadCov +a = | MkBad (a -> Int)
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind ]
       {mf|
pub type BadInv +a = | MkBad (Ref a)
|mf}
    );
  ignore (check_source {mf|
pub type GoodContra -a = | MkGood (a -> Int)
|mf})

let test_constructor_constraint_forces_nominal () =
  let modules =
    check_source {mf|
pub type Tag a = | MkTag : Coercible a Int => a -> Tag a
|mf}
  in
  let tag = nominal_of (module_named modules "Main").iface "Tag" in
  has_role [ Types.Nominal ] tag.info.roles;
  has_variances [ Types.Invariant ] tag.info.variances

let test_constructor_constraint_where_qualified () =
  (* An embedded polymorphic field constraint must also tighten the parameter. *)
  ignore
    (check_source
       {mf|
pub type Inline a =
  | MkInline : (forall b. (Coercible a b) => b -> a) -> Inline a
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Opaque export metadata                                              *)
(* ------------------------------------------------------------------ *)

let test_opaque_export_roles_and_variances () =
  let modules =
    check_source
      {mf|
pub opaque type Default a = | D a
pub opaque type Positive +a = | P a
pub opaque newtype Secret = Secret Int
pub newtype Open = Open Int
|mf}
  in
  let iface = (module_named modules "Main").iface in
  let default = nominal_of iface "Default" in
  has_role [ Types.Nominal ] default.info.roles;
  has_variances [ Types.Invariant ] default.info.variances;
  has_variances [ Types.Invariant ] default.export_variances;
  Alcotest.check Alcotest.bool "opaque layout" true (default.layout = Kind.Abstract);
  let positive = nominal_of iface "Positive" in
  has_role [ Types.Nominal ] positive.info.roles;
  has_variances [ Types.Covariant ] positive.info.variances;
  has_variances [ Types.Covariant ] positive.export_variances;
  let secret = nominal_of iface "Secret" in
  has_role [] secret.info.roles;
  Alcotest.check Alcotest.bool "opaque newtype has no exported axiom" true
    (secret.newtype_rhs = None);
  Alcotest.check Alcotest.bool "opaque newtype stays abstract" true
    (secret.layout = Kind.Abstract);
  let open_newtype = nominal_of iface "Open" in
  Alcotest.check Alcotest.bool "transparent newtype keeps its axiom" true
    (Option.is_some open_newtype.newtype_rhs)

(* ------------------------------------------------------------------ *)
(* newtype declaration guard                                           *)
(* ------------------------------------------------------------------ *)

let test_newtype_cycles_are_rejected () =
  List.iter
    (fun source -> ignore (check_source_error ~phases:[ Diagnostic.Kind ] source))
    [
      "newtype Loop = Loop Loop";
      "newtype A = A B\nnewtype B = B A";
      "newtype Bad a = Bad (Bad (List a))";
      "newtype FixNT f = InNT (f (FixNT f))";
    ]

let test_guarded_newtype_recursion_is_accepted () =
  List.iter
    (fun source -> ignore (check_source source))
    [
      "newtype IntTree = IntTree (List IntTree)";
      "newtype Moo a = Moo (List (Moo (List a)))";
    ]

(* ------------------------------------------------------------------ *)
(* Coercible at the source level                                       *)
(* ------------------------------------------------------------------ *)

let coercible_positive_fixture =
  {mf|
newtype UserId = UserId Int
newtype IntTree = IntTree (List IntTree)
newtype Moo a = Moo (List (Moo (List a)))

pub let user_to_int (u : UserId) : Int = coerce u
pub let int_to_user (i : Int) : UserId = coerce i
pub let list_to_ints (us : List UserId) : List Int = coerce us
pub let ints_to_list (is : List Int) : List UserId = coerce is
pub let tree_to_list (t : IntTree) : List IntTree = coerce t
pub let list_to_tree (xs : List IntTree) : IntTree = coerce xs
pub let unroll_moo (m : Moo Int) : List (Moo (List Int)) = coerce m
pub let reorder (r : #{ x : Int, y : UserId }) : #{ y : Int, x : Int } = coerce r
|mf}

let test_coercible_positive_matrix () = ignore (check_source coercible_positive_fixture)

let test_coercible_negative_matrix () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
newtype UserId = UserId Int
pub let bad (s : Set Int) : Set UserId = coerce s
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
type Meter = | Meter Int
type Second = | Second Int
type Quantity u = { raw : Float }
pub let bad (q : Quantity Meter) : Quantity Second = coerce q
|mf}
    );
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
newtype Moo a = Moo (List (Moo (List a)))
pub let bad (m : Moo Int) : Moo Bool = coerce m
|mf}
    )

let test_signature_local_coercible_assumption () =
  ignore
    (check_source
       {mf|
newtype UserId = UserId Int

pub val cast : forall a b. Coercible a b => a -> b
pub let cast x = coerce x

pub let use_it () : Int = cast (UserId 7)
|mf}
    )

let test_gadt_equation_supplies_coercible_evidence () =
  ignore
    (check_source
       {mf|
pub type Equal a b = | Refl : Equal a a

pub let cast (x : a) (proof : Equal a b) : b =
  match proof with
  | Refl -> coerce x
|mf}
    )

let test_gadt_constructor_constraint_supplies_evidence () =
  ignore
    (check_source
       {mf|
pub type Proof a b = | MkProof : Coercible a b => Proof a b

pub let cast_via_proof (x : a) (proof : Proof a b) : b =
  match proof with
  | MkProof -> coerce x
|mf}
    )

let test_constrained_synonym_cannot_forge_evidence () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
type Proof a b = | MkProof : Coercible a b => Proof a b
pattern Forged = MkProof
|mf}
    )

let test_qualified_result_annotation_checks_call () =
  let value =
    run_source
      {mf|
newtype UserId = UserId Int
let cast (x : a) : (Coercible a b => b) = Core.coerce x
let main () : Int = cast (UserId 42)
|mf}
  in
  Alcotest.check Alcotest.int "call proves the lifted premise" 42 (int_value value);
  ignore
    (check_source_error ~phases:[ Diagnostic.Type ]
       {mf|
val delayed : forall a b. Ref b -> a -> (Coercible a b => Unit)
let delayed target x = ref_set target (Core.coerce x)
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Runtime zero-cost coerce                                            *)
(* ------------------------------------------------------------------ *)

let test_runtime_coerce_is_identity () =
  let value =
    run_source
      {mf|
newtype UserId = UserId Int
pub let main () : Int = coerce (UserId 41) + 1
|mf}
  in
  Alcotest.check Alcotest.int "coerce is the identity" 42 (int_value value)

let test_runtime_coerce_through_list () =
  let value =
    run_source
      {mf|
newtype UserId = UserId Int

pub let sum (xs : List Int) : Int =
  match xs with
  | Nil -> 0
  | Cons x rest -> x + sum rest

pub let main () : Int =
  sum (coerce (Cons (UserId 1) (Cons (UserId 2) Nil)))
|mf}
  in
  Alcotest.check Alcotest.int "list payloads survive coercion" 3 (int_value value)

let test_runtime_gadt_constructor_coercible_evidence () =
  let value =
    run_source
      {mf|
newtype UserId = UserId Int

pub type Proof a b = | MkProof : Coercible a b => Proof a b

pub let cast (x : a) (proof : Proof a b) : b =
  match proof with
  | MkProof -> coerce x

pub let main () : Int = cast (UserId 41) MkProof + 1
|mf}
  in
  Alcotest.check Alcotest.int "constructor evidence erases to the identity" 42
    (int_value value)

(* ------------------------------------------------------------------ *)
(* Cross-module newtype visibility                                     *)
(* ------------------------------------------------------------------ *)

let opaque_secret_sources =
  [
    ("a.mf", "pub opaque newtype Secret = Secret Int");
    ("b.mf", {mf|
use A { Secret }

pub let leak (s : Secret) : Int = coerce s
|mf});
  ]

let test_opaque_newtype_is_coercible_inside_its_module () =
  ignore
    (check_source
       {mf|
pub opaque newtype Secret = Secret Int
pub let unwrap (s : Secret) : Int = coerce s
|mf}
    )

let test_opaque_newtype_is_not_coercible_outside () =
  ignore (check_error ~phases:[ Diagnostic.Type; Diagnostic.Module ] opaque_secret_sources)

let test_transparent_newtype_is_coercible_across_modules () =
  let modules =
    check_sources
      [
        ("a.mf", "pub newtype UserId = UserId Int");
        ( "b.mf",
          {mf|
use A { UserId (..) }

pub let widen (u : UserId) : Int = coerce u
pub let narrow (i : Int) : UserId = coerce i
|mf}
        );
      ]
  in
  Alcotest.check
    (Alcotest.list Alcotest.string)
    "module order" [ "A"; "B" ]
    (List.map (fun (module_ : Driver.checked_module) -> module_.name) modules)

let test_cross_module_runtime_coerce () =
  let value =
    run_sources
      [
        ("a.mf", "pub newtype UserId = UserId Int");
        ( "b.mf",
          {mf|
use A { UserId (..) }

pub let main () : Int = coerce (UserId 41) + 1
|mf}
        );
      ]
  in
  Alcotest.check Alcotest.int "cross-module coerce is still the identity" 42
    (int_value value)

(* ------------------------------------------------------------------ *)
(* Trait and impl static validation                                    *)
(* ------------------------------------------------------------------ *)

let test_trait_positive_matrix () =
  let modules =
    check_source
      {mf|
pub kind Nat = Zero | Succ Nat

pub trait Eq a = { eq : a -> a -> Bool }

pub trait (Eq a) => Ord a = {
  compare : a -> a -> Int,
  min : a -> a -> a = fun x y -> x
}

pub trait NatAdd (m : Nat) (n : Nat) (s : Nat) | m n -> s = { }
|mf}
  in
  let iface = (module_named modules "Main").iface in
  let names =
    List.map (fun (info : Trait_check.trait_info) -> info.name) (Module_iface.traits iface)
  in
  Alcotest.check
    (Alcotest.list Alcotest.string)
    "registered traits" [ "Eq"; "NatAdd"; "Ord" ]
    (List.sort String.compare names)

let test_trait_negative_matrix () =
  ignore
    (check_source_error ~phases:[ Diagnostic.Kind; Diagnostic.Type ] "trait Bad = { }");
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       "pub trait Coercible a b = { }"
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
trait (B a) => A a = { }
trait (A a) => B a = { }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
trait Pair a b = { }
trait (Pair a a) => Tiny a = { }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
trait Bad a = { empty : a }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
trait Fd a | a -> b = { }
|mf}
    )

let test_impl_positive_matrix () =
  let modules =
    check_source
      {mf|
pub trait Show a = { show : a -> String }
pub trait Container f a | f -> a = { get : f -> a }

impl Show Int = { show = fun x -> "int" }
impl (Show a) => Show (List a) = { show = fun xs -> "list" }
impl Container (List Int) Int = { get = fun xs -> 0 }
|mf}
  in
  let iface = (module_named modules "Main").iface in
  Alcotest.check Alcotest.int "three instances registered" 3
    (List.length (Module_iface.instances iface));
  Alcotest.check Alcotest.int "two traits registered" 2
    (List.length (Module_iface.traits iface))

let test_paterson_fix_and_rowfields_positive () =
  ignore
    (check_source
       {mf|
pub trait Eq a = { eq : a -> a -> Bool }
pub trait EqF (f : Type -> Type) = { eqf : f Int -> f Int -> Bool }
pub type Fix (f : Type -> Type) = | MkFix (f (Fix f))

impl (EqF f) => Eq (Fix f) = { eq = fun x y -> true }

pub trait Conv (ctx : Type) (a : Type) = { conv : ctx -> a -> a }
impl (RowFields (Conv ctx) r) => Conv ctx (Rec r) = {
  conv = fun c x -> x
}
|mf}
    )

let test_liberal_coverage_positive_and_negative () =
  ignore
    (check_source
       {mf|
pub trait Ctx a b | a -> b = { }
pub trait Target a b | a -> b = { }

impl (Ctx a b) => Target (List a) b = { }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Plain a = { }
pub trait Target a b | a -> b = { }

impl (Plain a) => Target (List a) b = { }
|mf}
    )

let test_trait_and_instances_are_not_re_exported () =
  let modules =
    check_sources
      [
        ( "a.mf",
          {mf|
pub trait Render a = { render : a -> String }
impl Render Int = { render = fun x -> "int" }
|mf}
        );
        ("b.mf", {mf|
use A { Render }

pub let keep (n : Int) : Int = n
|mf});
      ]
  in
  let a = (module_named modules "A").iface in
  let b = (module_named modules "B").iface in
  Alcotest.check Alcotest.int "A owns one trait" 1 (List.length (Module_iface.traits a));
  Alcotest.check Alcotest.int "A owns one instance" 1
    (List.length (Module_iface.instances a));
  ( match Module_iface.instances a with
  | [ info ] -> Alcotest.check Alcotest.string "instance owner" "A" info.origin_module
  | _ -> Alcotest.fail "expected exactly one instance"
  );
  Alcotest.check Alcotest.int "B re-exports no traits" 0
    (List.length (Module_iface.traits b));
  Alcotest.check Alcotest.int "B re-exports no instances" 0
    (List.length (Module_iface.instances b))

let test_root_module_may_bridge_traits () =
  ignore
    (check_sources
       [
         ("a.mf", "pub trait Render a = { render : a -> String }");
         ( "main.mf",
           {mf|
use A { Render }

impl Render Int = { render = fun x -> "int" }
|mf}
         );
       ]
    )

let test_library_module_orphan_instance_rejected () =
  ignore
    (check_error
       ~phases:[ Diagnostic.Type; Diagnostic.Module ]
       [
         ("a.mf", "pub trait Render a = { render : a -> String }");
         ( "b.mf",
           {mf|
use A { Render }

impl Render Int = { render = fun x -> "int" }
|mf}
         );
         ("main.mf", {mf|
use A { Render }

pub let keep (n : Int) : Int = n
|mf});
       ]
    )

let test_instance_overlap_is_rejected () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Type; Diagnostic.Module ]
       {mf|
pub trait Tag a = { }
impl Tag Int = { }
impl Tag Int = { }
|mf}
    );
  ignore
    (check_error
       ~phases:[ Diagnostic.Type; Diagnostic.Module ]
       [
         ("a.mf", {mf|
pub trait Tag a = { }
impl Tag Int = { }
|mf});
         ("main.mf", {mf|
use A { Tag }

impl Tag Int = { }
|mf});
       ]
    )

let test_public_trait_instance_cannot_leak_private_type () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait PublicTrait a = { }
type Hidden = | MkHidden Int
impl PublicTrait Hidden = { }
|mf}
    )

let test_instance_premise_purity_and_paterson () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Show a = { show : a -> String }
impl (Persist Bool) => Show Int = { show = fun x -> "x" }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Show a = { show : a -> String }
impl (Show (List a)) => Show a = { show = fun x -> "x" }
|mf}
    )

let test_builtin_closed_trait_impl_and_quantified_head_rejected () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
impl Coercible Int Int = { }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Show a = { show : a -> String }
impl (forall a. (Show a) => Coercible a a) => Show Int = {
  show = fun x -> "x"
}
|mf}
    )

let test_quantified_premises_and_functional_dependencies () =
  let declarations =
    {mf|
trait Determines a b | a -> b = {}
trait Plain a b = {}
trait Lift c a b | c a -> b = {}
|mf}
  in
  let signature binders premises =
    Printf.sprintf
      "%s\n\
       val wrap : forall %s. (forall a b. (%s) => Lift c (List a) (List b)) => c -> c\n"
      declarations binders premises
  in
  ignore (check_source (signature "c" "Determines a b"));
  let reject binders premises expected =
    let diagnostic =
      check_source_error ~phases:[ Diagnostic.Type ] (signature binders premises)
    in
    Alcotest.(check bool)
      (Diagnostic.message diagnostic)
      true
      (String.starts_with ~prefix:expected (Diagnostic.message diagnostic))
  in
  reject "c" "Plain a b" "the quantified constraint does not cover";
  reject "c d" "Determines a b, Plain d a" "a premise of a quantified constraint uses"

let test_fundep_deciding_arguments_must_not_overlap () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Container f a | f -> a = { get : f -> a }
impl Container (List Int) Int = { get = fun xs -> 0 }
impl Container (List Int) Bool = { get = fun xs -> true }
|mf}
    )

let test_open_rows_overlap_in_instances_and_deciding_positions () =
  let check_conflict declarations first second expected =
    ignore (check_source (declarations ^ first));
    ignore (check_source (declarations ^ second));
    let diagnostic =
      check_source_error ~phases:[ Diagnostic.Type ] (declarations ^ first ^ second)
    in
    Alcotest.(check bool)
      "coherence failure" true
      (String.starts_with ~prefix:expected (Diagnostic.message diagnostic))
  in
  check_conflict "trait Layout (r : Row) = {}\n" "impl Layout ({ x : Int | r }) = {}\n"
    "impl Layout ({ y : Bool | s }) = {}\n" "instance overlaps";
  check_conflict "trait Label (r : Row) a | r -> a = {}\n"
    "impl Label ({ x : Int | r }) Int = {}\n" "impl Label ({ y : Bool | s }) Bool = {}\n"
    "instance determining arguments overlap"

let test_instance_member_coverage () =
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Show a = { show : a -> String }
impl Show Int = { }
|mf}
    );
  ignore
    (check_source_error
       ~phases:[ Diagnostic.Kind; Diagnostic.Type ]
       {mf|
pub trait Loop a = {
  left : a -> Int = fun x -> right x,
  right : a -> Int = fun x -> left x
}
impl Loop Int = { }
|mf}
    )

(* ------------------------------------------------------------------ *)
(* Qualified signatures survive resolution and export                  *)
(* ------------------------------------------------------------------ *)

let test_signature_preserves_qualified_constraints () =
  let modules =
    check_source
      {mf|
pub trait Eq a = { eq : a -> a -> Bool }

pub val convert : forall a. (Eq a, Coercible a Int) => a -> Int
|mf}
  in
  let iface = (module_named modules "Main").iface in
  let scheme =
    match Module_iface.find_value iface "convert" with
    | Some scheme -> scheme
    | None -> Alcotest.fail "convert was not exported"
  in
  let binders, constraints, body = Types.peel scheme in
  match binders with
  | [ binder ] -> (
      Alcotest.check Alcotest.int "one surviving quantifier" 1 (List.length binders);
      ( match constraints with
      | [ Types.CPred first; Types.CPred second ] -> (
          (* [Eq a] is [TApp (TCon Eq, a)] and [Coercible a Int] is
             [TApp (TApp (TCon Coercible, a), Int)]. *)
          let first_arguments =
            match Types.spine first with _, arguments -> arguments
          in
          let second_arguments =
            match Types.spine second with _, arguments -> arguments
          in
          ( match first_arguments with
          | [ Types.TBound first_binder ] ->
              Alcotest.check Alcotest.int "first constraint binds a" binder.binder_id
                first_binder.binder_id
          | _ -> Alcotest.fail "Eq a lost its argument"
          );
          match second_arguments with
          | Types.TBound second_binder :: _ ->
              Alcotest.check Alcotest.int "second constraint binds a" binder.binder_id
                second_binder.binder_id
          | _ -> Alcotest.fail "Coercible a Int lost its first argument"
        )
      | _ ->
          Alcotest.failf "expected two preserved constraints, got %d"
            (List.length constraints)
      );
      match body with
      | Types.TArrow (Types.TBound argument, result) -> (
          Alcotest.check Alcotest.int "body uses the same binder" binder.binder_id
            argument.binder_id;
          match Types.repr result with
          | Types.TCon info ->
              Alcotest.check Alcotest.string "result is Int" "Int" info.name
          | _ -> Alcotest.fail "qualified signature lost its Int result"
        )
      | _ -> Alcotest.fail "qualified signature lost its arrow shape"
    )
  | _ -> Alcotest.fail "qualified signature lost its quantifier"

(* ------------------------------------------------------------------ *)
(* Kernel types and helpers for the standalone Coercible solver        *)
(* ------------------------------------------------------------------ *)

let make_tcon ?(kind = Types.KType) ?(variances = []) ?(roles = [])
    ?(visibility = Core_ast.Public) ?(origin_module = "Test") name =
  Types.make_con ~origin_module ~visibility ~name ~kind ~variances ~roles

let con info = Types.TCon info
let int_info = make_tcon "Int"
let bool_info = make_tcon "Bool"
let int_t = con int_info
let bool_t = con bool_info

let list_info =
  make_tcon
    ~kind:(Types.KArrow (Types.KType, Types.KType))
    ~variances:[ Types.Covariant ] ~roles:[ Types.Representational ] "List"

let set_info =
  make_tcon
    ~kind:(Types.KArrow (Types.KType, Types.KType))
    ~variances:[ Types.Covariant ] ~roles:[ Types.Nominal ] "Set"

let rec_info =
  make_tcon
    ~kind:(Types.KArrow (Types.KRow, Types.KType))
    ~variances:[ Types.Covariant ] ~roles:[ Types.Representational ] "Rec"

let row_field label typ rest = Types.TRow_extend (Symbol.intern label, typ, rest)

let row fields rest =
  List.fold_right (fun (label, typ) acc -> row_field label typ acc) fields rest

let binder name = Types.fresh_binder ~name Types.KType

let empty_env ?(newtypes = []) ?(assumptions = []) ?(max_depth = 64) () =
  {
    Coercible.lookup_newtype = (fun stamp -> List.assoc_opt stamp newtypes);
    local_assumptions = assumptions;
    max_depth;
  }

let expect_proved = function
  | Coercible.Proved -> ()
  | Coercible.Blocked -> Alcotest.fail "expected Proved, got Blocked"
  | Coercible.Refuted message ->
      Alcotest.failf "expected Proved, got Refuted (%s)" message

let expect_blocked = function
  | Coercible.Blocked -> ()
  | Coercible.Proved -> Alcotest.fail "expected Blocked, got Proved"
  | Coercible.Refuted message ->
      Alcotest.failf "expected Blocked, got Refuted (%s)" message

let expect_refuted = function
  | Coercible.Refuted _ -> ()
  | Coercible.Proved -> Alcotest.fail "expected Refuted, got Proved"
  | Coercible.Blocked -> Alcotest.fail "expected Refuted, got Blocked"

(* ------------------------------------------------------------------ *)
(* Coercible: newtypes, roles, rows                                    *)
(* ------------------------------------------------------------------ *)

let user_id_info = make_tcon "UserId"
let user_id_t = con user_id_info
let user_env = empty_env ~newtypes:[ (user_id_info.stamp, ([], int_t)) ] ()

let test_coercible_reflexive_and_newtype_step () =
  let env = user_env in
  expect_proved (Coercible.solve env int_t int_t);
  expect_proved (Coercible.solve env user_id_t user_id_t);
  expect_proved (Coercible.solve env user_id_t int_t);
  expect_proved (Coercible.solve env int_t user_id_t);
  expect_proved
    (Coercible.solve env
       (Types.TApp (con list_info, user_id_t))
       (Types.TApp (con list_info, int_t))
    )

let test_coercible_one_sided_leaf_at_depth_one () =
  let a = make_tcon "Outer" and b = make_tcon "Inner" in
  let env =
    empty_env ~max_depth:1 ~newtypes:[ (a.stamp, ([], con b)); (b.stamp, ([], int_t)) ] ()
  in
  expect_proved (Coercible.solve env (con a) (con b));
  expect_proved (Coercible.solve env (con b) (con a))

let test_coercible_nominal_roles_are_strict () =
  let left = Types.TApp (con set_info, int_t) in
  let right = Types.TApp (con set_info, user_id_t) in
  expect_refuted (Coercible.solve user_env left right);
  let internal_view = { set_info with roles = [ Types.Representational ] } in
  let exported_view = set_info in
  expect_proved
    (Coercible.solve user_env
       (Types.TApp (con internal_view, int_t))
       (Types.TApp (con internal_view, user_id_t))
    );
  expect_refuted
    (Coercible.solve user_env
       (Types.TApp (con internal_view, int_t))
       (Types.TApp (con exported_view, user_id_t))
    )

let test_coercible_ghost_parameter_requires_argument_equivalence () =
  let quantity_info =
    make_tcon
      ~kind:(Types.KArrow (Types.KType, Types.KType))
      ~variances:[ Types.Bivariant ] ~roles:[ Types.Representational ] "Quantity"
  in
  let meter = make_tcon "Meter" and second = make_tcon "Second" in
  let quantity x = Types.TApp (con quantity_info, x) in
  expect_proved
    (Coercible.solve (empty_env ()) (quantity (con meter)) (quantity (con meter)));
  expect_refuted
    (Coercible.solve (empty_env ()) (quantity (con meter)) (quantity (con second)))

let test_coercible_rows_reorder_and_duplicate_order () =
  let rec_of fields = Types.TApp (con rec_info, row fields Types.TRow_empty) in
  let left = rec_of [ ("x", int_t); ("y", user_id_t) ] in
  let right = rec_of [ ("y", user_id_t); ("x", int_t) ] in
  expect_proved (Coercible.solve user_env left right);
  let duplicate first second = rec_of [ ("x", first); ("x", second) ] in
  expect_proved
    (Coercible.solve user_env (duplicate int_t user_id_t) (duplicate int_t user_id_t));
  expect_refuted
    (Coercible.solve user_env (duplicate int_t bool_t) (duplicate bool_t int_t))

let test_coercible_open_rows_block_on_distinct_tails () =
  let tail_a = Types.fresh ~level:0 Types.KRow in
  let tail_b = Types.fresh ~level:0 Types.KRow in
  let open_row tail = row [ ("x", int_t) ] tail in
  expect_blocked (Coercible.solve (empty_env ()) (open_row tail_a) (open_row tail_b));
  expect_proved (Coercible.solve (empty_env ()) (open_row tail_a) (open_row tail_a));
  let nominal = { rec_info with roles = [ Types.Nominal ] } in
  let record fields tail = Types.TApp (con nominal, row fields tail) in
  expect_blocked
    (Coercible.solve (empty_env ())
       (record [ ("x", int_t) ] tail_a)
       (record [ ("x", int_t); ("y", bool_t) ] Types.TRow_empty)
    )

let test_coercible_moo_single_step_and_guard () =
  let param = binder "a" in
  let moo_info =
    make_tcon
      ~kind:(Types.KArrow (Types.KType, Types.KType))
      ~variances:[ Types.Covariant ] ~roles:[ Types.Representational ] "Moo"
  in
  let moo = con moo_info in
  let moo_of arg = Types.TApp (moo, arg) in
  let rhs =
    Types.TApp
      (con list_info, Types.TApp (moo, Types.TApp (con list_info, Types.TBound param)))
  in
  let env = empty_env ~newtypes:[ (moo_info.stamp, ([ param ], rhs)) ] () in
  expect_proved
    (Coercible.solve env (moo_of int_t)
       (Types.TApp (con list_info, moo_of (Types.TApp (con list_info, int_t))))
    );
  expect_proved (Coercible.solve env (moo_of int_t) (moo_of int_t));
  expect_refuted (Coercible.solve env (moo_of int_t) (moo_of bool_t));
  let a = Types.TBound (binder "a") and b = Types.TBound (binder "b") in
  let env = { env with local_assumptions = [ (a, b) ] } in
  expect_refuted (Coercible.solve env (moo_of int_t) (moo_of bool_t))

(* ------------------------------------------------------------------ *)
(* Coercible: local assumptions, eta and blocking                      *)
(* ------------------------------------------------------------------ *)

let opaque_con name =
  let info = make_tcon name in
  (info, con info)

let test_coercible_local_assumptions () =
  let _, a = opaque_con "LocalA" in
  let _, b = opaque_con "LocalB" in
  let _, c = opaque_con "LocalC" in
  let env = empty_env ~assumptions:[ (a, b); (b, c) ] () in
  expect_proved (Coercible.solve env a b);
  expect_proved (Coercible.solve env b a);
  expect_proved (Coercible.solve env a c);
  expect_proved (Coercible.solve env c a);
  expect_refuted (Coercible.solve (empty_env ()) a c)

let test_coercible_higher_kinded_eta_and_congruence () =
  let arrow_kind = Types.KArrow (Types.KType, Types.KType) in
  let f_info = make_tcon ~kind:arrow_kind "F" in
  let g_info = make_tcon ~kind:arrow_kind "G" in
  let f = con f_info and g = con g_info in
  let env = empty_env ~assumptions:[ (f, g) ] () in
  (* KArrow: eta-reduce to a fresh skolem, then use the higher-kinded given. *)
  expect_proved (Coercible.solve env f g);
  expect_proved (Coercible.solve env (Types.TApp (f, int_t)) (Types.TApp (g, int_t)));
  expect_refuted (Coercible.solve env (Types.TApp (f, int_t)) (Types.TApp (g, bool_t)));
  expect_refuted (Coercible.solve (empty_env ()) f g);
  let param = binder "a" in
  let wrap =
    { f_info with variances = [ Types.Covariant ]; roles = [ Types.Representational ] }
  in
  let env =
    empty_env
      ~newtypes:
        [ (wrap.stamp, ([ param ], Types.TApp (con list_info, Types.TBound param))) ]
      ()
  in
  expect_proved (Coercible.solve env (con wrap) (con list_info))

let test_coercible_depth_domain_and_metas () =
  expect_refuted (Coercible.solve (empty_env ~max_depth:0 ()) user_id_t int_t);
  expect_proved (Coercible.solve (empty_env ~max_depth:0 ()) user_id_t user_id_t);
  let constraint_info = make_tcon ~kind:Types.KConstraint "ConstraintC" in
  let constraint_t = con constraint_info in
  expect_refuted (Coercible.solve (empty_env ()) constraint_t constraint_t);
  let var = binder "a" in
  let qualified = Types.TQual ([ Types.CPred int_t ], int_t) in
  expect_refuted (Coercible.solve (empty_env ()) qualified qualified);
  expect_refuted
    (Coercible.solve (empty_env ())
       (Types.TForall ([ var ], int_t))
       (Types.TForall ([ var ], int_t))
    );
  expect_refuted
    (Coercible.solve (empty_env ()) int_t (row [ ("x", int_t) ] Types.TRow_empty));
  let meta = Types.fresh ~level:0 Types.KType in
  expect_blocked (Coercible.solve (empty_env ()) meta int_t);
  match Types.repr meta with
  | Types.TVar { link = None; _ } -> ()
  | _ -> Alcotest.fail "Coercible.solve mutated an unbound metavariable"

(* ------------------------------------------------------------------ *)
(* Types: qualified structure preservation                             *)
(* ------------------------------------------------------------------ *)

let test_peel_preserves_forall_qualification_order () =
  let a = binder "a" and b = binder "b" in
  let f_info = make_tcon "PeelF" in
  let g_info = make_tcon "PeelG" in
  let lacks = Types.CLacks (row [ ("x", int_t) ] Types.TRow_empty, [ bool_t ]) in
  let nested = Types.CPred (Types.TApp (con f_info, Types.TBound b)) in
  let body = Types.TApp (con g_info, Types.TBound b) in
  let inner = Types.TForall ([ b ], Types.TQual ([ nested ], body)) in
  let whole = Types.TForall ([ a ], Types.TQual ([ lacks ], inner)) in
  let binders, constraints, peeled = Types.peel whole in
  Alcotest.check (Alcotest.list Alcotest.int) "binders in order"
    [ a.binder_id; b.binder_id ]
    (List.map (fun binder -> binder.Types.binder_id) binders);
  Alcotest.check Alcotest.int "constraints in order" 2 (List.length constraints);
  ( match constraints with
  | [
   Types.CLacks (_, [ lacks_bool ]);
   Types.CPred (Types.TApp (_, Types.TBound nested_binder));
  ] ->
      Alcotest.check Alcotest.bool "lacks keeps its type" true
        (Types.equal lacks_bool bool_t);
      Alcotest.check Alcotest.int "nested constraint uses b" b.binder_id
        nested_binder.binder_id
  | _ -> Alcotest.fail "qualified constraint order was not preserved"
  );
  Alcotest.check Alcotest.bool "body preserved" true (Types.equal body peeled)

let test_strip_qualification_and_qualify () =
  let first = Types.CPred int_t in
  let second = Types.CPred bool_t in
  let stacked =
    Types.TQual ([ first ], Types.TQual ([ second ], Types.TApp (con list_info, int_t)))
  in
  let stripped = Types.strip_qualification stacked in
  ( match Types.peel stripped with
  | [], [], body ->
      Alcotest.check Alcotest.bool "strip removes all leading qualification" true
        (Types.equal body (Types.TApp (con list_info, int_t)))
  | _ -> Alcotest.fail "strip_qualification did not strip the leading TQual chain"
  );
  ( match Types.peel (Types.qualify [] int_t) with
  | [], [], body ->
      Alcotest.check Alcotest.bool "empty qualify collapses" true (Types.equal body int_t)
  | _ -> Alcotest.fail "qualify [] did not collapse"
  );
  match Types.peel (Types.qualify [ first; second ] int_t) with
  | [], [ Types.CPred _; Types.CPred _ ], body ->
      Alcotest.check Alcotest.bool "qualify keeps the body" true (Types.equal body int_t)
  | _ -> Alcotest.fail "qualify did not preserve both constraints"

let test_instantiate_keeps_qualification () =
  let a = binder "a" in
  let g_info = make_tcon "InstG" in
  let constraint_ = Types.CPred int_t in
  let quantified =
    Types.TForall
      ([ a ], Types.TQual ([ constraint_ ], Types.TApp (con g_info, Types.TBound a)))
  in
  let instantiated = Types.instantiate ~level:0 quantified in
  ( match Types.peel instantiated with
  | [], [ Types.CPred _ ], Types.TApp (head, argument) -> (
      Alcotest.check Alcotest.bool "constraint survives instantiation" true
        (Types.equal head (con g_info));
      match Types.repr argument with
      | Types.TVar { link = None; _ } -> ()
      | _ -> Alcotest.fail "instantiate did not replace the bound variable with a meta"
    )
  | _ -> Alcotest.fail "instantiate dropped the qualification"
  );
  let unquantified = Types.TQual ([ constraint_ ], int_t) in
  match Types.peel (Types.instantiate ~level:0 unquantified) with
  | [], [ Types.CPred _ ], body ->
      Alcotest.check Alcotest.bool "unquantified qualification untouched" true
        (Types.equal body int_t)
  | _ -> Alcotest.fail "instantiate dropped a leading TQual"

let test_constraint_maps_are_shallow_and_deep () =
  let a = binder "a" in
  let f_info = make_tcon "MapF" in
  let g_info = make_tcon "MapG" in
  let immediate =
    Types.CForall
      ( [ a ],
        [
          Types.CPred (Types.TApp (con f_info, bool_t));
          Types.CLacks (row [ ("x", int_t) ] Types.TRow_empty, [ bool_t ]);
        ],
        con g_info
      )
  in
  let mapped =
    Types.map_constraint_types
      (fun typ ->
        if Types.equal typ bool_t then int_t
        else if Types.equal typ (con g_info) then con f_info
        else typ
      )
      immediate
  in
  match mapped with
  | Types.CForall (_, [ Types.CPred predicate; Types.CLacks (_, [ forbidden ]) ], head) ->
      Alcotest.(check bool)
        "predicate arguments unchanged by shallow map" true
        (Types.equal predicate (Types.TApp (con f_info, bool_t)));
      Alcotest.(check bool)
        "mapper reaches premise and head" true
        (Types.equal forbidden int_t && Types.equal head (con f_info))
  | _ -> Alcotest.fail "map_constraint_types changed the constraint shape"

let test_subst_constraint_is_capture_avoiding () =
  let a = binder "a" in
  let shadowed =
    Types.CForall ([ a ], [ Types.CPred (Types.TBound a) ], Types.TBound a)
  in
  let substituted = Types.subst_constraint [ (a.binder_id, int_t) ] shadowed in
  ( match substituted with
  | Types.CForall
      ([ inner ], [ Types.CPred (Types.TBound constrained) ], Types.TBound body) ->
      Alcotest.check Alcotest.int "shadowing binder kept" a.binder_id inner.binder_id;
      Alcotest.check Alcotest.int "constraint binder kept" a.binder_id
        constrained.binder_id;
      Alcotest.check Alcotest.int "body binder kept" a.binder_id body.binder_id
  | _ -> Alcotest.fail "subst_constraint changed a shadowed forall"
  );
  let free = Types.CPred (Types.TBound a) in
  match Types.subst_constraint [ (a.binder_id, int_t) ] free with
  | Types.CPred replaced ->
      Alcotest.check Alcotest.bool "free binder substituted" true
        (Types.equal replaced int_t)
  | _ -> Alcotest.fail "subst_constraint did not substitute a free binder"

let test_equal_is_alpha_and_row_canonical () =
  let a = binder "a" and b = binder "b" in
  let f_info = make_tcon "EqF" in
  let left = Types.TForall ([ a ], Types.TApp (con f_info, Types.TBound a)) in
  let right = Types.TForall ([ b ], Types.TApp (con f_info, Types.TBound b)) in
  Alcotest.check Alcotest.bool "alpha-equivalent foralls" true (Types.equal left right);
  let rows_left = row [ ("x", int_t); ("y", bool_t) ] Types.TRow_empty in
  let rows_right = row [ ("y", bool_t); ("x", int_t) ] Types.TRow_empty in
  Alcotest.check Alcotest.bool "rows compare canonically" true
    (Types.equal rows_left rows_right);
  let exported = { set_info with roles = [ Types.Nominal ] } in
  Alcotest.check Alcotest.bool "same stamp views are equal" true
    (Types.equal (con set_info) (con exported))

let test_map_constructors_reaches_constraints () =
  let f_info = make_tcon "ConsF" in
  let g_info = make_tcon "ConsG" in
  let c_info = make_tcon "ConsC" in
  let value =
    Types.TQual ([ Types.CPred (con f_info) ], Types.TApp (con g_info, con c_info))
  in
  let count = ref 0 in
  let mapped =
    Types.map_constructors
      (fun info ->
        incr count;
        info
      )
      value
  in
  Alcotest.check Alcotest.int "map_constructors visits constraints" 3 !count;
  Alcotest.check Alcotest.bool "identity map preserves the type" true
    (Types.equal mapped value)

(* ------------------------------------------------------------------ *)
(* Registration                                                        *)
(* ------------------------------------------------------------------ *)

let case name fn = Alcotest.test_case name `Quick fn

let () =
  Alcotest.run "mafuyu coercible-traits"
    [
      ( "variance-roles",
        [
          case "inference-matrix" test_variance_and_role_inference;
          case "mutually-recursive" test_mutually_recursive_variance;
          case "explicit-variance" test_explicit_variance_agrees_and_conflicts;
          case "constructor-constraint" test_constructor_constraint_forces_nominal;
          case "constructor-where-qualified" test_constructor_constraint_where_qualified;
          case "opaque-export-metadata" test_opaque_export_roles_and_variances;
        ]
      );
      ( "newtype-guard",
        [
          case "cycles-rejected" test_newtype_cycles_are_rejected;
          case "guarded-accepted" test_guarded_newtype_recursion_is_accepted;
        ]
      );
      ( "coercible-static",
        [
          case "positive-matrix" test_coercible_positive_matrix;
          case "negative-matrix" test_coercible_negative_matrix;
          case "signature-local-assumption" test_signature_local_coercible_assumption;
          case "gadt-equation-evidence" test_gadt_equation_supplies_coercible_evidence;
          case "gadt-constructor-constraint"
            test_gadt_constructor_constraint_supplies_evidence;
          case "synonym-cannot-forge-evidence"
            test_constrained_synonym_cannot_forge_evidence;
          case "qualified-result-checks-call" test_qualified_result_annotation_checks_call;
        ]
      );
      ( "coercible-runtime",
        [
          case "identity" test_runtime_coerce_is_identity;
          case "list-payloads" test_runtime_coerce_through_list;
          case "gadt-constructor-evidence"
            test_runtime_gadt_constructor_coercible_evidence;
        ]
      );
      ( "cross-module",
        [
          case "opaque-inside" test_opaque_newtype_is_coercible_inside_its_module;
          case "opaque-outside" test_opaque_newtype_is_not_coercible_outside;
          case "transparent-across" test_transparent_newtype_is_coercible_across_modules;
          case "runtime-across" test_cross_module_runtime_coerce;
        ]
      );
      ( "traits-impls",
        [
          case "trait-positive" test_trait_positive_matrix;
          case "trait-negative" test_trait_negative_matrix;
          case "impl-positive" test_impl_positive_matrix;
          case "paterson-fix-rowfields" test_paterson_fix_and_rowfields_positive;
          case "liberal-coverage" test_liberal_coverage_positive_and_negative;
          case "interface-ownership" test_trait_and_instances_are_not_re_exported;
          case "root-bridge" test_root_module_may_bridge_traits;
          case "library-orphan" test_library_module_orphan_instance_rejected;
          case "overlap" test_instance_overlap_is_rejected;
          case "open-row-overlap"
            test_open_rows_overlap_in_instances_and_deciding_positions;
          case "visibility-leak" test_public_trait_instance_cannot_leak_private_type;
          case "premise-purity-paterson" test_instance_premise_purity_and_paterson;
          case "builtin-quantified"
            test_builtin_closed_trait_impl_and_quantified_head_rejected;
          case "quantified-premises-and-fds"
            test_quantified_premises_and_functional_dependencies;
          case "fundep-conflict" test_fundep_deciding_arguments_must_not_overlap;
          case "member-coverage" test_instance_member_coverage;
        ]
      );
      ( "qualified-structure",
        [
          case "signature-preserved" test_signature_preserves_qualified_constraints;
          case "peel-order" test_peel_preserves_forall_qualification_order;
          case "strip-qualify" test_strip_qualification_and_qualify;
          case "instantiate" test_instantiate_keeps_qualification;
          case "constraint-maps" test_constraint_maps_are_shallow_and_deep;
          case "subst-capture" test_subst_constraint_is_capture_avoiding;
          case "equal-alpha-rows" test_equal_is_alpha_and_row_canonical;
          case "map-constructors" test_map_constructors_reaches_constraints;
        ]
      );
      ( "coercible-kernel",
        [
          case "reflexive-newtype" test_coercible_reflexive_and_newtype_step;
          case "one-sided-depth-one" test_coercible_one_sided_leaf_at_depth_one;
          case "nominal-strictness" test_coercible_nominal_roles_are_strict;
          case "ghost-parameter"
            test_coercible_ghost_parameter_requires_argument_equivalence;
          case "rows" test_coercible_rows_reorder_and_duplicate_order;
          case "open-rows" test_coercible_open_rows_block_on_distinct_tails;
          case "moo-guard" test_coercible_moo_single_step_and_guard;
          case "local-assumptions" test_coercible_local_assumptions;
          case "eta-congruence" test_coercible_higher_kinded_eta_and_congruence;
          case "depth-domain-metas" test_coercible_depth_domain_and_metas;
        ]
      );
    ]
