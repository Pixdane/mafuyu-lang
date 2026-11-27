(* Phase 0 front-end acceptance suite, kept in sync with the Phase 1a
   single-declaration cutover.

   Covers the required syntax surface from IMPLEMENTATION_SPEC.md and
   SYNTAX_DRAFT.md: every declaration form (top-level [type]/[newtype]/[let]
   are single, local [let rec ... and ... in] remains), both printer modes, the
   six desugaring rules, builtin permission gating, stdlib bootstrap, lexical
   and syntactic diagnostic spans, plus deterministic QCheck properties over
   generated type and expression trees. Structural comparisons use
   [Surface_ast.equal_program] / [Core_ast.equal_program], which ignore spans
   by construction. *)

open Mafuyu_lang
module S = Surface_ast
module C = Core_ast

let test_filename = "test.mf"

(* ------------------------------------------------------------------ *)
(* Positions, spans and diagnostics                                    *)
(* ------------------------------------------------------------------ *)

let pos ?(fname = test_filename) ?(line = 1) ?(bol = 0) offset : Lexing.position =
  { pos_fname = fname; pos_lnum = line; pos_bol = bol; pos_cnum = offset }

let span0 = Span.of_positions (pos 0) (pos 0)
let cloc node = C.at span0 node

let phase_text = function
  | Diagnostic.Lex -> "lex"
  | Diagnostic.Parse -> "parse"
  | Diagnostic.Desugar -> "desugar"
  | Diagnostic.Module -> "module"
  | Diagnostic.Kind -> "kind"
  | Diagnostic.Type -> "type"
  | Diagnostic.Pattern -> "pattern"
  | Diagnostic.Runtime -> "runtime"

let check_phase expected diagnostic =
  Alcotest.check Alcotest.string "diagnostic phase" (phase_text expected)
    (phase_text diagnostic.Diagnostic.phase)

let check_span_start ~line ~column ~offset diagnostic =
  let span = diagnostic.Diagnostic.span in
  Alcotest.check Alcotest.int "span start line" line (Span.start_line span);
  Alcotest.check Alcotest.int "span start column" column (Span.start_column span);
  Alcotest.check Alcotest.int "span start offset" offset (Span.start_offset span)

let contains haystack needle =
  let haystack_len = String.length haystack and needle_len = String.length needle in
  let rec loop i =
    if i + needle_len > haystack_len then false
    else if String.sub haystack i needle_len = needle then true
    else loop (i + 1)
  in
  needle_len = 0 || loop 0

let rendered diagnostic = Diagnostic.render ~color:false diagnostic

let parse_ok ?(filename = test_filename) source =
  match Frontend.parse_string ~filename source with
  | Ok program -> program
  | Error diagnostic ->
      Alcotest.failf "parse failed for %S:\n%s" source (rendered diagnostic)

let parse_error ?(filename = test_filename) source =
  match Frontend.parse_string ~filename source with
  | Ok _ -> Alcotest.failf "expected a parse error for %S" source
  | Error diagnostic -> diagnostic

let desugar_ok ?(is_stdlib = false) program =
  match Desugar.desugar ~is_stdlib program with
  | Ok core -> core
  | Error diagnostic -> Alcotest.failf "desugar failed:\n%s" (rendered diagnostic)

let desugar_error ?(is_stdlib = false) program =
  match Desugar.desugar ~is_stdlib program with
  | Ok _ -> Alcotest.fail "expected a desugar error"
  | Error diagnostic -> diagnostic

(* ------------------------------------------------------------------ *)
(* Parse/print round-trip                                              *)
(* ------------------------------------------------------------------ *)

let check_roundtrip_mode ~unicode source =
  let original = parse_ok source in
  let printed = Pprint.pp_surface ~unicode original in
  match Frontend.parse_string ~filename:test_filename printed with
  | Error diagnostic ->
      Alcotest.failf
        "round-trip parse failed (%s)\nsource:\n%s\nprinted:\n%s\ndiagnostic:\n%s"
        (if unicode then "unicode" else "ascii")
        source printed (rendered diagnostic)
  | Ok reparsed ->
      Alcotest.check Alcotest.bool
        (Printf.sprintf "structural round-trip (%s)\nsource:\n%s\nprinted:\n%s"
           (if unicode then "unicode" else "ascii")
           source printed
        )
        true
        (S.equal_program original reparsed)

let check_roundtrip source =
  check_roundtrip_mode ~unicode:false source;
  check_roundtrip_mode ~unicode:true source

let test_deriving_commas () =
  let prefix = "type Color = Red | Green deriving (" in
  List.iter
    (fun suffix ->
      match parse_ok (prefix ^ "Show, Eq" ^ suffix ^ ")") with
      | [ { S.node = S.D_type (_, def); _ } ] ->
          Alcotest.check
            (Alcotest.list Alcotest.string)
            "deriving source order" [ "Show"; "Eq" ] def.S.type_deriving
      | _ -> Alcotest.fail "expected a single type definition"
    )
    [ ""; "," ];
  List.iter
    (fun names -> check_phase Diagnostic.Parse (parse_error (prefix ^ names ^ ")")))
    [ "Show,, Eq"; "Show, Eq,," ]

let test_impl_trailing_comma () =
  let prefix = "impl Show Int = { show = fun x -> x, fallback = fun _ -> 0" in
  let source = prefix ^ ", }" in
  check_roundtrip source;
  Alcotest.check Alcotest.bool "one trailing comma preserves impl members" true
    (S.equal_program (parse_ok (prefix ^ " }")) (parse_ok source));
  check_phase Diagnostic.Parse (parse_error (prefix ^ ",, }"))

let check_unicode_equivalence ~ascii ~unicode =
  let ascii_program = parse_ok ascii in
  let unicode_program = parse_ok unicode in
  Alcotest.check Alcotest.bool
    (Printf.sprintf "Unicode aliases are equivalent to ASCII:\n%s" unicode)
    true
    (S.equal_program ascii_program unicode_program);
  check_roundtrip unicode

(* ------------------------------------------------------------------ *)
(* Core AST helpers and testables                                      *)
(* ------------------------------------------------------------------ *)

let core_typ_testable = Alcotest.testable C.pp_typ C.equal_typ
let core_expr_testable = Alcotest.testable C.pp_expr C.equal_expr
let core_pattern_testable = Alcotest.testable C.pp_pattern C.equal_pattern
let core_param_testable = Alcotest.testable C.pp_ty_param C.equal_ty_param
let cvar name = cloc (C.T_var (Symbol.intern name))
let ccon name = cloc (C.T_con [ Symbol.intern name ])
let capp fn argument = cloc (C.T_app (fn, argument))
let carrow argument result = capp (capp (ccon "->") argument) result
let crow items tail = cloc (C.T_row (items, tail))
let cfield name typ = (Symbol.intern name, typ)
let c_int text = cloc (C.E_literal (C.L_int text))
let c_var name = cloc (C.E_var [ Symbol.intern name ])
let c_con_path path = cloc (C.E_con (List.map Symbol.intern path))

let core_alias_body (core : C.program) name : C.typ =
  match
    List.find_map
      (fun decl ->
        match decl.C.node with
        | C.D_alias (_, alias_name, _, body)
          when String.equal (Symbol.text alias_name) name ->
            Some body
        | _ -> None
      )
      core
  with
  | Some body -> body
  | None -> Alcotest.failf "core alias %s not found" name

let core_type_def (core : C.program) name : C.visibility * C.type_def =
  let found =
    List.find_map
      (fun decl ->
        match decl.C.node with
        | C.D_type (visibility, def) when String.equal (Symbol.text def.C.type_name) name
          ->
            Some (visibility, def)
        | _ -> None
      )
      core
  in
  match found with
  | Some value -> value
  | None -> Alcotest.failf "core type %s not found" name

let core_binding (core : C.program) name : C.binding =
  match
    List.find_map
      (fun decl ->
        match decl.C.node with
        | C.D_let (_, binding) when String.equal (Symbol.text binding.C.bind_name) name ->
            Some binding
        | _ -> None
      )
      core
  with
  | Some binding -> binding
  | None -> Alcotest.failf "core binding %s not found" name

let core_decl_node (core : C.program) predicate =
  match List.find_opt (fun decl -> predicate decl.C.node) core with
  | Some decl -> decl.C.node
  | None -> Alcotest.fail "expected declaration not found"

let test_single_top_declarations () =
  let source =
    "pub type A = X\n\
     type B = { y : B }\n\
     pub newtype N = N Int\n\
     pub let value (x : Int) : Int = x"
  in
  check_roundtrip source;
  ( match parse_ok source with
  | [ first; second; third; fourth ] -> (
      ( match first.S.node with
      | S.D_type (S.Public, def) ->
          Alcotest.check Alcotest.string "first top-level type" "A" def.S.type_name
      | _ -> Alcotest.fail "expected a single public type declaration"
      );
      ( match second.S.node with
      | S.D_type (S.Private, def) ->
          Alcotest.check Alcotest.string "second top-level type" "B" def.S.type_name
      | _ -> Alcotest.fail "expected a single private type declaration"
      );
      ( match third.S.node with
      | S.D_newtype (S.Public, def) ->
          Alcotest.check Alcotest.string "top-level newtype" "N" def.S.newtype_name;
          Alcotest.check Alcotest.string "top-level newtype constructor" "N"
            def.S.newtype_ctor
      | _ -> Alcotest.fail "expected a single public newtype declaration"
      );
      match fourth.S.node with
      | S.D_let (S.Public, binding) ->
          Alcotest.check Alcotest.string "top-level let" "value" binding.S.bind_name;
          Alcotest.check Alcotest.int "top-level let parameters" 1
            (List.length binding.S.bind_params)
      | _ -> Alcotest.fail "expected a single public let declaration"
    )
  | _ -> Alcotest.fail "expected four declarations"
  );
  let core = desugar_ok (parse_ok source) in
  let count predicate =
    List.length (List.filter (fun decl -> predicate decl.C.node) core)
  in
  Alcotest.check Alcotest.int "one core declaration per type" 2
    (count (function C.D_type _ -> true | _ -> false));
  Alcotest.check Alcotest.int "one core declaration per newtype" 1
    (count (function C.D_newtype _ -> true | _ -> false));
  Alcotest.check Alcotest.int "one core declaration per let" 1
    (count (function C.D_let _ -> true | _ -> false));
  let _, type_a = core_type_def core "A" in
  Alcotest.check Alcotest.string "core type A" "A" (Symbol.text type_a.C.type_name);
  let visibility, _ = core_type_def core "B" in
  Alcotest.check Alcotest.bool "core type B stays private" true (visibility = C.Private);
  ignore (core_binding core "value");
  match core_decl_node core (function C.D_newtype _ -> true | _ -> false) with
  | C.D_newtype (C.Public, def) ->
      Alcotest.check Alcotest.string "core newtype" "N" (Symbol.text def.C.newtype_name)
  | _ -> Alcotest.fail "expected a single core newtype declaration"

(* Top-level [rec]/[and] are rejected; local [let rec ... and ... in] keeps
   working through the expression grammar. *)
let test_top_level_rec_and_rejected () =
  List.iter
    (fun source ->
      let diagnostic = parse_error source in
      check_phase Diagnostic.Parse diagnostic;
      Alcotest.check Alcotest.bool
        ("rejection carries a message for " ^ String.escaped source)
        true
        (String.length diagnostic.Diagnostic.message > 0)
    )
    [
      "type A = X and B = Y";
      "pub type A = X and B = Y";
      "newtype A = A Int and B = B A";
      "pub newtype A = A Int and B = B A";
      "type A = X\nand B = Y";
      "let rec f x = f x";
      "let rec x = 1";
      "pub let rec f x = f x";
      "let f x = x\nand g y = y";
      "let rec f (x : Int) : Int = x and g (y : Int) : Int = f y";
      (* Zero-constructor kinds use the explicit [{}] spelling only. *)
      "kind Empty =";
    ]

let test_local_let_groups () =
  let shadow = "let shadow = let x = 1 in let x = 2 in x" in
  check_roundtrip shadow;
  let core = desugar_ok (parse_ok shadow) in
  ( match (core_binding core "shadow").C.bind_value.C.node with
  | C.E_let (group, body) -> (
      Alcotest.check Alcotest.bool "outer local let is non-recursive" false
        group.C.recursive;
      Alcotest.check Alcotest.int "outer local let has one binding" 1
        (List.length group.C.bindings);
      match body.C.node with
      | C.E_let (inner, _) ->
          Alcotest.check Alcotest.bool "inner local let shadows" false inner.C.recursive
      | _ -> Alcotest.fail "expected a nested local let"
    )
  | _ -> Alcotest.fail "expected a local let expression"
  );
  let recursive =
    "let local = let rec f (x : Int) : Int = x and g (y : Int) : Int = f y in f 1"
  in
  check_roundtrip recursive;
  let core = desugar_ok (parse_ok recursive) in
  match (core_binding core "local").C.bind_value.C.node with
  | C.E_let (group, _) ->
      Alcotest.check Alcotest.bool "local group is recursive" true group.C.recursive;
      Alcotest.check
        (Alcotest.list Alcotest.string)
        "local group keeps and-bindings" [ "f"; "g" ]
        (List.map (fun binding -> Symbol.text binding.C.bind_name) group.C.bindings)
  | _ -> Alcotest.fail "expected a recursive local let"

(* Empty kinds parse into zero constructors so the Kind phase, not the
   parser, rejects them. *)
let test_empty_kind () =
  let check source visibility =
    match parse_ok source with
    | [ { S.node = S.D_kind (vis, name, ctors); _ } ] ->
        Alcotest.check Alcotest.bool "kind visibility" true (vis = visibility);
        Alcotest.check Alcotest.string "kind name" "Empty" name;
        Alcotest.check Alcotest.int "zero constructors" 0 (List.length ctors)
    | _ -> Alcotest.failf "expected one kind declaration for %S" source
  in
  check "kind Empty = {}" S.Private;
  check "pub kind Empty = {}" S.Public;
  check_roundtrip "kind Empty = {}";
  match
    core_decl_node
      (desugar_ok (parse_ok "kind Empty = {}"))
      (function C.D_kind _ -> true | _ -> false)
  with
  | C.D_kind (_, name, ctors) ->
      Alcotest.check Alcotest.string "core kind name" "Empty" (Symbol.text name);
      Alcotest.check Alcotest.int "core zero constructors" 0 (List.length ctors)
  | _ -> Alcotest.fail "expected a core kind declaration"

let core_val_type (core : C.program) name : C.typ =
  match
    core_decl_node core (function
      | C.D_val (_, value_name, _) -> String.equal (Symbol.text value_name) name
      | _ -> false
      )
  with
  | C.D_val (_, _, typ) -> typ
  | _ -> assert false

let rec first_qualified (typ : C.typ) =
  match typ.C.node with
  | C.T_qualified (constraints, _) -> Some constraints
  | C.T_forall (_, body) -> first_qualified body
  | _ -> None

let val_constraints core name =
  match first_qualified (core_val_type core name) with
  | Some constraints -> constraints
  | None -> Alcotest.failf "val %s has no constraint prefix" name

let find_row_fields_constraint constraints =
  match
    List.find_map
      (fun constraint_ ->
        match constraint_.C.node with
        | C.C_row_fields (predicate, row) -> Some (predicate, row)
        | _ -> None
      )
      constraints
  with
  | Some value -> value
  | None -> Alcotest.fail "no C_row_fields constraint found"

let find_lacks_constraint constraints =
  match
    List.find_map
      (fun constraint_ ->
        match constraint_.C.node with
        | C.C_lacks (name, lacks) -> Some (name, lacks)
        | _ -> None
      )
      constraints
  with
  | Some value -> value
  | None -> Alcotest.fail "no C_lacks constraint found"

let is_annotation (expr : C.expr) =
  match expr.C.node with C.E_annot _ -> true | _ -> false

let rec function_arity (expr : C.expr) =
  match expr.C.node with C.E_fun (_, body) -> 1 + function_arity body | _ -> 0

let rec function_body (expr : C.expr) =
  match expr.C.node with C.E_fun (_, body) -> function_body body | _ -> expr

(* ------------------------------------------------------------------ *)
(* Fixed syntax samples                                                *)
(* ------------------------------------------------------------------ *)

let syntax_samples : (string * string) list =
  [
    (* use declarations *)
    ("use", "use List { map, Cons (..) }");
    ("use-trailing", "use Mod { TypeA, helper, Other (..), }");
    (* kind declarations *)
    ("kind-public", "pub kind Shape = Circle | Square Type | Wrap (Type -> Type)");
    ("kind-leading-bar", "pub kind Flag = | On | Off");
    ("kind-private", "kind Color = Red | Blue");
    ("kind-empty", "kind Empty = {}");
    ("kind-empty-public", "pub kind Nothing = {}");
    (* nominal records and parameters *)
    ("record-public", "pub type User = { name : String, age : Int }");
    ("record-empty", "type EmptyRecord = { }");
    ("record-two-params", "type Pair a b = { fst : a, snd : b, }");
    ("record-opaque-covariant", "pub opaque type SortedList +a = { items : List a }");
    ("record-contravariant", "pub type Contra -a = { run : a -> Int }");
    ("record-inline-nominal", "pub type Nominal (nominal a) = { value : a }");
    ( "record-mixed-params",
      "type Mixed (nominal b : Type) (+a) = { first : a, second : b }"
    );
    ("record-kind-annotation", "type Kinded (a : Type) = { item : a }");
    ("record-mutual-split", "type Group = { x : Int }\ntype Other = { y : Group }");
    (* ADTs and GADTs *)
    ("adt-basic", "type Maybe a = Nothing | Just a");
    ("adt-deriving", "type Color = | Red | Green | Rgb Int Int Int deriving (Show, Eq, )");
    ("adt-recursive", "type Tree a = Leaf | Node (Tree a) (Tree a)");
    ( "adt-mutual-split",
      "type EvenTree = EvenTree OddTree\ntype OddTree = OddTree EvenTree"
    );
    ( "gadt-expr",
      "type Expr a = | IntLit : Int -> Expr Int | Add : Expr Int -> Expr Int -> Expr Int"
    );
    ("gadt-forall", "pub type Equal a b = | Refl : forall c. Equal c c");
    ( "gadt-mixed",
      "pub type MixedGadt a = | Plain a | Annotated : forall b. b -> MixedGadt b"
    );
    (* aliases and newtypes *)
    ("alias-basic", "pub alias Name = String");
    ("alias-application", "alias ListMaybe a = List (Maybe a)");
    ("alias-tuple", "alias Pair a b = (a, b)");
    ("alias-qualified", "alias Qualified = Mod.TypeA");
    ("newtype-basic", "pub newtype UserId = UserId Int deriving (Show)");
    ("newtype-parameterised", "newtype Wrap a = Wrap (List a)");
    ("newtype-mutual-split", "newtype A = A B\nnewtype B = B A");
    (* traits, fundeps and impls *)
    ("trait-basic", "pub trait Eq a = { eq : a -> a -> Bool }");
    ( "trait-superclass-default",
      "pub trait (Eq a) => Ord a = { compare : a -> a -> Int, eq : a -> a -> Bool = fun \
       x y -> true }"
    );
    ("trait-fundep", "pub trait Container f a | f -> a = { empty : f }");
    ("trait-multi-fundep", "trait Multi a b | a -> b, b -> a = { conv : a -> b }");
    ("trait-composite-fundep", "trait Rel a b c d | a b -> c d, (c, d) -> b a = {}");
    ("impl-basic", "impl Show Int = { show = fun x -> x }");
    ("impl-constrained", "impl (Eq a) => Show (List a) = { show = fun x -> x }");
    ("impl-public", "pub impl Show Int = { show = fun x -> x }");
    ("trait-type-superclass", "trait Mod.Eq (List Int) => Compare a = { }");
    ("impl-type-superclass", "impl Mod.Eq (List a) => Compare a = { }");
    (* signatures and value bindings *)
    ("val-forall", "pub val identity : forall a. a -> a");
    ("val-constrained", "pub val constrained : forall a. (Eq a, Ord a) => a -> a");
    ("val-kinded-var", "pub val kinded : forall (r : Row). r -> r");
    ("val-curried", "val curried : forall a b. a -> b -> a");
    ("val-quantified", "pub val quantified : forall a. (Eq a, Ord a) => a -> a");
    ("val-tuple-arrow", "pub val tuple_arrow : (Int, String) -> Bool");
    ( "val-traits-qvar",
      "pub val nested_q : forall a (r : Traits). (Eq a, Impls a r) => a -> a"
    );
    ("val-nested-forall", "pub val nested_forall : forall a. forall b. Eq b => a -> b");
    ("val-quantified-constraint", "val qc : (forall a. (Eq a, Ord a) => Show a) => Int");
    ("kind-primitive-argument", "kind K = Base | Embed (Type)");
    ("type-token-boundary", "let k = send type T\ntype T = A | B");
    ("let-simple", "let x = 1");
    ("let-annotated", "let id (x : Int) : Int = x");
    ("let-curried", "let add x y = x + y");
    ( "let-mutual-split",
      "let even (n : Int) : Bool = odd n\nlet odd (n : Int) : Bool = even n"
    );
    ("let-unit-param", "pub let run () : Int = 1");
    ("let-fully-annotated", "let annotated (x : Int) (y : String) : Int = x");
    (* open / extend / override *)
    ("open-basic", "open describe (x : Int) : Int = match x with | y -> y");
    ("open-empty-match", "pub open choose (x : Int) : Int = match x with { }");
    ("extend-basic", "extend List.map = | y -> y");
    ("override-basic", "override Show.show = | y -> y");
    (* pattern declarations *)
    ("pattern-synonym", "pattern Zero = 0");
    ("pattern-annotated", "pattern One : Int = 1");
    ("pattern-args", "pattern Pair (a, b) = (a, b)");
    ("pattern-view", "pub pattern Succ = view n -> n + 1");
    ("pattern-view-partial", "pattern Even = view? n -> n == 0");
    ("pattern-poly", "pattern Tagged = `Ok _");
    ("pattern-peel", "pattern Peeled = -`Ok _");
    (* structural rows in types *)
    ("row-type-fields", "alias R = #{ x : Int, y : String | r }");
    ("row-type-empty", "alias EmptyRow = #{}");
    ("row-type-tail", "alias OpenRow = #{ | r }");
    (* structural rows in expressions *)
    ("row-expr-empty", "let r0 = #{}");
    ("row-expr-fields", "let r1 = #{ x = 1.0 }");
    ("row-expr-extend", "let r2 = #{ x = 1.0, y = \"s\" | base }");
    ("row-expr-update", "let r3 = #{ base with x = 2.0 }");
    ("row-expr-remove", "let r4 = #{ base \\ x }");
    ("record-expr", "let r5 = { name = \"a\", age = 1 }");
    ("record-expr-empty", "let r6 = { }");
    (* polymorphic variants *)
    ("variant-open", "alias Opt a = [ | `None | `Some a | r ]");
    ("variant-closed", "alias Closed = [ `Ok Int | `Err String ]");
    ("variant-expr-tag", "let v0 = `None");
    ("variant-expr-payload", "let v1 = `Some 1");
    ("variant-expr-inject", "let v2 = +`Err rest");
    ( "variant-pattern-match",
      "let v3 = match v1 with | `Some x -> x | -`Some rest -> 0 | _ -> 1"
    );
    (* constraints *)
    ("constraint-row-member", "pub val row_member : forall t in r. Eq t => t -> Int");
    ("constraint-lacks", "pub val lacks : forall (r : Row). r \\ Show => r -> r");
    ( "constraint-lacks-set",
      "pub val lacks_set : forall (r : Row). r \\ { Show, Eq } => r -> r"
    );
    (* types, expressions and precedence *)
    ("type-id-expr", "let ty = type Int");
    ("type-id-app-expr", "let tyq = type (List Int)");
    ("type-id-kinded-empty-row", "let reflected = type ({} : Row)");
    ("type-id-pattern", "let pat = match n with | type Zero -> 1 | _ -> 0");
    ("expr-unit", "let u = ()");
    ("expr-tuple", "let t = (1, \"a\", true)");
    ("expr-list", "let l1 = [1, 2, 3, ]");
    ("expr-empty-list", "let l0 = []");
    ("expr-if", "let b = if true then 1 else 2");
    ("expr-sequence", "let s = (1; 2)");
    ("expr-lambda", "let f = fun x y -> x + y");
    ("expr-lambda-annotated", "let g = fun (x : Int) (y : Int) -> x * y");
    ("expr-lambda-unit", "let h = fun _ () -> 0");
    ("expr-negation", "let n = -1");
    ("expr-negation-parens", "let m = -(1 + 2)");
    ("expr-application", "let c = f (g 1) 2");
    ("expr-precedence", "let p = f 1 + g 2 * 3");
    ("expr-precedence-parens", "let q = (1 + 2) * 3");
    ("expr-select", "let sel = user.name");
    ("expr-match-empty", "let mt = match n with { }");
    ("expr-match-arms", "let mf = match n with | 0 -> 1 | _ -> 2");
    ("expr-match-forall-arm", "let ma = match v with | forall a. Some x -> x | _ -> 0");
    ( "expr-record-pattern",
      "let pr = match user with | { name = n, age = a } -> n | _ -> \"\""
    );
    ("expr-row-pattern", "let rr = match row with | #{ x = a | tail } -> a | _ -> 0");
    ("expr-annotated-arm", "let p = match x with p : Int -> p");
    ("expr-annotated-field-pattern", "let p = match x with | { x = x : Int } -> x");
    ("expr-bare-empty-record-pattern", "let p = match x with {} -> 1");
    ("expr-negated-variant", "let p = - `Tag.field");
    ("expr-row-match-tail", "let row = #{ x = (match n with | y -> y) | rest }");
    ( "expr-nested-match",
      "let nested = match x with | A -> (match y with | B -> x) | C -> y"
    );
    ("expr-select-chain", "let select = Mod.value.x.y");
    ("expr-op-chain", "let ops = a == b == c");
    ("expr-let-in", "let letx = let y = 1 in y");
    ( "expr-let-rec-in",
      "let letr = let rec f (x : Int) : Int = x and g (x : Int) : Int = f x in f 1"
    );
    ("ambiguous-constraints", "pub val ambiguous : (Eq a, Ord a) => a -> a");
    ("ambiguous-tuple", "pub val ambiguous_tuple : (Int, String) -> Bool");
    ("comment-nested", "(* outer (* inner *) tail *) let x = 1");
    ("comment-inline", "let x = (* c1 (* c2 *) c3 *) 1");
    ("comment-line", "// a line comment\nlet x = 1");
  ]

(* ------------------------------------------------------------------ *)
(* Unicode alias samples                                               *)
(* ------------------------------------------------------------------ *)

let unicode_samples : (string * string * string) list =
  [
    ( "forall-arrow",
      "pub val poly : forall a. (Eq a, Ord a) => a -> a",
      "pub val poly : ∀ a. (Eq a, Ord a) ⇒ a → a"
    );
    ( "row-member-in",
      "pub val member : forall t in r. Eq t => t -> Int",
      "pub val member : ∀ t ∈ r. Eq t ⇒ t → Int"
    );
    ( "lacks-backslash",
      "pub val lacks : forall (r : Row). r \\ Show => r -> r",
      "pub val lacks : ∀ (r : Row). r ∖ Show ⇒ r → r"
    );
    ("lambda", "let f = fun x -> x", "let f = λ x → x");
    ("row-remove", "let r = #{ base \\ x }", "let r = #{ base ∖ x }");
  ]

(* ------------------------------------------------------------------ *)
(* Desugar semantics                                                   *)
(* ------------------------------------------------------------------ *)

let test_record_type_lowering () =
  let core = desugar_ok (parse_ok "alias R = #{ x : Int, y : String | r }") in
  let expected =
    capp (ccon "Rec")
      (crow
         (C.Row_fields [ cfield "x" (ccon "Int"); cfield "y" (ccon "String") ])
         (Some (cvar "r"))
      )
  in
  Alcotest.check core_typ_testable "row record type lowers to Rec" expected
    (core_alias_body core "R")

let test_empty_record_type_lowering () =
  let core = desugar_ok (parse_ok "alias EmptyRow = #{}") in
  let expected = capp (ccon "Rec") (crow (C.Row_fields []) None) in
  Alcotest.check core_typ_testable "empty row record type lowers to Rec {}" expected
    (core_alias_body core "EmptyRow")

let test_variant_type_lowering () =
  let core = desugar_ok (parse_ok "alias V = [ `Ok Int | `None | r ]") in
  let expected =
    capp (ccon "Variant")
      (crow
         (C.Row_fields [ cfield "Ok" (ccon "Int"); cfield "None" (ccon "Unit") ])
         (Some (cvar "r"))
      )
  in
  Alcotest.check core_typ_testable "variant type lowers to Variant row" expected
    (core_alias_body core "V")

let test_explicit_type_rows () =
  List.iter
    (fun (explicit, sugar) ->
      let source = "alias R = " ^ explicit in
      check_roundtrip source;
      let expected = core_alias_body (desugar_ok (parse_ok ("alias R = " ^ sugar))) "R" in
      let actual = core_alias_body (desugar_ok (parse_ok source)) "R" in
      Alcotest.check core_typ_testable explicit expected actual
    )
    [
      ("Rec { x : Int, y : Float }", "#{ x : Int, y : Float }");
      ("Rec { x : Int | r }", "#{ x : Int | r }");
      ("Variant { Ok : Int | r }", "[ `Ok Int | r ]");
    ]

let test_arrow_and_unit_lowering () =
  let core = desugar_ok (parse_ok "val f : Int -> Bool") in
  Alcotest.check core_typ_testable "arrow normalises to ((->) Int) Bool"
    (carrow (ccon "Int") (ccon "Bool"))
    (core_val_type core "f");
  let core = desugar_ok (parse_ok "val u : ()") in
  Alcotest.check core_typ_testable "unit type lowers to Unit" (ccon "Unit")
    (core_val_type core "u")

let test_row_member_constraint_lowering () =
  let core = desugar_ok (parse_ok "val member : forall t in r. Eq t => t -> Int") in
  let constraints = val_constraints core "member" in
  let predicate, row = find_row_fields_constraint constraints in
  Alcotest.check core_typ_testable "row member predicate drops the member argument"
    (ccon "Eq") predicate;
  Alcotest.check core_typ_testable "row member row" (cvar "r") row

let test_lacks_constraint_lowering () =
  let core = desugar_ok (parse_ok "val lacks : forall (r : Row). r \\ Show => r -> r") in
  let name, lacks = find_lacks_constraint (val_constraints core "lacks") in
  Alcotest.check Alcotest.string "lacks row name" "r" (Symbol.text name);
  Alcotest.check
    (Alcotest.list core_typ_testable)
    "single lacks becomes a singleton set"
    [ ccon "Show" ]
    lacks;
  let core =
    desugar_ok (parse_ok "val lacks_set : forall (r : Row). r \\ { Show, Eq } => r -> r")
  in
  let _, lacks = find_lacks_constraint (val_constraints core "lacks_set") in
  Alcotest.check
    (Alcotest.list core_typ_testable)
    "lacks set is preserved"
    [ ccon "Show"; ccon "Eq" ]
    lacks

let param name kind role variance =
  {
    C.param_name = Symbol.intern name;
    param_kind = kind;
    param_role = role;
    param_variance = variance;
  }

let check_type_params source type_name expected =
  let core = desugar_ok (parse_ok source) in
  let _, def = core_type_def core type_name in
  Alcotest.check
    (Alcotest.list core_param_testable)
    ("parameters of " ^ type_name)
    expected def.C.type_params

let test_parameter_metadata () =
  check_type_params "pub opaque type SortedList +a = { items : List a }" "SortedList"
    [ param "a" None C.Nominal C.Covariant ];
  check_type_params "pub opaque type Secret a = { raw : Int }" "Secret"
    [ param "a" None C.Nominal C.Invariant ];
  check_type_params "pub opaque type ContraOpaque -a = { run : a -> Int }" "ContraOpaque"
    [ param "a" None C.Nominal C.Contravariant ];
  check_type_params "pub type Box +a = { item : a }" "Box"
    [ param "a" None C.Infer_role C.Covariant ];
  check_type_params "pub type Contra -a = { run : a -> Int }" "Contra"
    [ param "a" None C.Infer_role C.Contravariant ];
  check_type_params "pub type Nom (nominal a) = { value : a }" "Nom"
    [ param "a" None C.Nominal C.Infer ];
  check_type_params "type Kinded (a : Type) = { item : a }" "Kinded"
    [ param "a" (Some C.K_type) C.Infer_role C.Infer ]

let test_function_binding_marker () =
  let core = desugar_ok (parse_ok "let f (x : Int) (y : Int) : Int = x + y") in
  let binding = core_binding core "f" in
  Alcotest.check Alcotest.bool "all-annotated binding is marked fully annotated" true
    binding.C.bind_fully_annotated;
  Alcotest.check Alcotest.int "two parameters become two fun nodes" 2
    (function_arity binding.C.bind_value);
  Alcotest.check Alcotest.bool "result annotation wraps the body" true
    (is_annotation (function_body binding.C.bind_value));
  ( match binding.C.bind_value.C.node with
  | C.E_fun (first, _) ->
      Alcotest.check core_pattern_testable "first parameter keeps its annotation"
        (cloc (C.P_annot (cloc (C.P_var (Symbol.intern "x")), ccon "Int")))
        first
  | _ -> Alcotest.fail "expected a fun node"
  );
  let core = desugar_ok (parse_ok "let g x : Int = x") in
  Alcotest.check Alcotest.bool "bare parameter is not fully annotated" false
    (core_binding core "g").C.bind_fully_annotated;
  let core = desugar_ok (parse_ok "let h (x : Int) = x") in
  Alcotest.check Alcotest.bool "missing result annotation is not fully annotated" false
    (core_binding core "h").C.bind_fully_annotated;
  let core =
    desugar_ok (parse_ok "let run () : Int = 1\nlet infer () = 1\nlet wild () _ : Int = 1")
  in
  let check_mark name expected =
    Alcotest.check Alcotest.bool name expected
      (core_binding core name).C.bind_fully_annotated
  in
  check_mark "run" true;
  check_mark "infer" false;
  check_mark "wild" false;
  match (core_binding core "run").C.bind_value.C.node with
  | C.E_fun (pattern, _) ->
      Alcotest.check core_pattern_testable "unit parameter becomes a unit literal pattern"
        (cloc (C.P_literal C.L_unit)) pattern
  | _ -> Alcotest.fail "expected a fun node"

let test_row_expression_lowering () =
  let core = desugar_ok (parse_ok "let r = #{}") in
  Alcotest.check core_expr_testable "empty row literal" (cloc C.E_row_empty)
    (core_binding core "r").C.bind_value;
  let core = desugar_ok (parse_ok "let r = #{ x = 1 | base }") in
  Alcotest.check core_expr_testable "row construction extends its tail"
    (cloc (C.E_row_extend (c_var "base", [ (Symbol.intern "x", c_int "1") ])))
    (core_binding core "r").C.bind_value;
  let core = desugar_ok (parse_ok "let r = #{ base with x = 2 }") in
  Alcotest.check core_expr_testable "row update"
    (cloc (C.E_row_update (c_var "base", [ (Symbol.intern "x", c_int "2") ])))
    (core_binding core "r").C.bind_value;
  let core = desugar_ok (parse_ok "let r = #{ base \\ x }") in
  Alcotest.check core_expr_testable "row remove"
    (cloc (C.E_row_remove (c_var "base", Symbol.intern "x")))
    (core_binding core "r").C.bind_value

let test_expression_lowering () =
  let core = desugar_ok (parse_ok "let l = [1, 2]") in
  let nil = c_con_path [ "List"; "Nil" ] in
  let cons value rest =
    cloc (C.E_apply (cloc (C.E_apply (c_con_path [ "List"; "Cons" ], value)), rest))
  in
  Alcotest.check core_expr_testable "list literal lowers to List.Cons/List.Nil"
    (cons (c_int "1") (cons (c_int "2") nil))
    (core_binding core "l").C.bind_value;
  let core = desugar_ok (parse_ok "let b = 1 + 2") in
  Alcotest.check core_expr_testable "binop lowers to a curried operator application"
    (cloc (C.E_apply (cloc (C.E_apply (c_var "+", c_int "1")), c_int "2")))
    (core_binding core "b").C.bind_value;
  let core = desugar_ok (parse_ok "let v = `Ok 1") in
  Alcotest.check core_expr_testable "variant constructor application"
    (cloc (C.E_apply (cloc (C.E_variant (Symbol.intern "Ok")), c_int "1")))
    (core_binding core "v").C.bind_value;
  let core = desugar_ok (parse_ok "let w = +`Err rest") in
  Alcotest.check core_expr_testable "variant injection"
    (cloc (C.E_variant_inject (Symbol.intern "Err", c_var "rest")))
    (core_binding core "w").C.bind_value

let test_trait_and_impl_lowering () =
  let core =
    desugar_ok (parse_ok "pub trait (Eq a) => Ord a | a -> a = { cmp : a -> a -> Int }")
  in
  ( match core_decl_node core (function C.D_trait _ -> true | _ -> false) with
  | C.D_trait (visibility, supers, name, params, fundeps, members) -> (
      Alcotest.check Alcotest.bool "trait is public" true (visibility = C.Public);
      Alcotest.check Alcotest.int "one superclass constraint" 1 (List.length supers);
      Alcotest.check Alcotest.string "trait name" "Ord" (Symbol.text name);
      Alcotest.check Alcotest.int "one type parameter" 1 (List.length params);
      Alcotest.check Alcotest.int "one member" 1 (List.length members);
      Alcotest.check Alcotest.int "fundep recorded" 1 (List.length fundeps);
      match fundeps with
      | [ (determinants, determined) ] ->
          Alcotest.check
            (Alcotest.list Alcotest.string)
            "fundep determinants" [ "a" ]
            (List.map Symbol.text determinants);
          Alcotest.check
            (Alcotest.list Alcotest.string)
            "fundep determined" [ "a" ]
            (List.map Symbol.text determined)
      | _ -> Alcotest.fail "expected exactly one fundep"
    )
  | _ -> Alcotest.fail "expected a trait declaration"
  );
  let core =
    desugar_ok (parse_ok "impl (Eq a) => Show (List a) = { show = fun x -> x }")
  in
  match core_decl_node core (function C.D_impl _ -> true | _ -> false) with
  | C.D_impl (_, constraints, name, arguments, members) ->
      Alcotest.check Alcotest.int "one impl constraint" 1 (List.length constraints);
      Alcotest.check Alcotest.string "impl head" "Show" (Symbol.text name);
      Alcotest.check Alcotest.int "one impl argument" 1 (List.length arguments);
      Alcotest.check Alcotest.int "one impl member" 1 (List.length members)
  | _ -> Alcotest.fail "expected an impl declaration"

let test_open_desugaring () =
  let core =
    desugar_ok (parse_ok "open describe (x : Int) : Int = match x with | y -> y")
  in
  let node = core_decl_node core (function C.D_open _ -> true | _ -> false) in
  match node with
  | C.D_open (_, name, result, value) ->
      Alcotest.check Alcotest.string "open name" "describe" (Symbol.text name);
      Alcotest.check core_typ_testable "open result type" (ccon "Int") result;
      Alcotest.check Alcotest.int "open parameter becomes a fun node" 1
        (function_arity value);
      Alcotest.check Alcotest.bool "open body carries the result annotation" true
        (is_annotation (function_body value))
  | _ -> Alcotest.fail "expected an open declaration"

let test_pattern_rhs_desugaring () =
  let core = desugar_ok (parse_ok "pattern Succ = view n -> n + 1") in
  ( match core_decl_node core (function C.D_pattern _ -> true | _ -> false) with
  | C.D_pattern (_, name, _, _, C.Pat_view (partial, view_name, _)) ->
      Alcotest.check Alcotest.string "pattern name" "Succ" (Symbol.text name);
      Alcotest.check Alcotest.bool "view is total" false partial;
      Alcotest.check Alcotest.string "view name" "n" (Symbol.text view_name)
  | _ -> Alcotest.fail "expected a view pattern"
  );
  let core = desugar_ok (parse_ok "pattern Even = view? n -> n == 0") in
  match core_decl_node core (function C.D_pattern _ -> true | _ -> false) with
  | C.D_pattern (_, _, _, _, C.Pat_view (partial, _, _)) ->
      Alcotest.check Alcotest.bool "view? is partial" true partial
  | _ -> Alcotest.fail "expected a partial view pattern"

let test_row_member_validation () =
  let bad_member sources =
    List.iter
      (fun source ->
        let diagnostic = desugar_error (parse_ok source) in
        check_phase Diagnostic.Desugar diagnostic;
        Alcotest.check Alcotest.bool
          ("row-member message for " ^ source)
          true
          (contains diagnostic.Diagnostic.message "row member")
      )
      sources
  in
  bad_member
    [
      "val bad : forall t in r. Eq t t => t -> Int";
      "val bad : forall t in r. Eq (List t) t => t -> Int";
      "val bad : forall t in r. Eq => t -> Int";
    ];
  let bad_scope sources =
    List.iter
      (fun source ->
        let diagnostic = desugar_error (parse_ok source) in
        check_phase Diagnostic.Desugar diagnostic;
        Alcotest.check Alcotest.bool
          ("scoped row-member diagnostic for " ^ source)
          true
          (String.length diagnostic.Diagnostic.message > 0)
      )
      sources
  in
  bad_scope
    [
      "val bad : (forall t in r. Pred (t \\ Show => Int) t) => Int";
      "val bad : (forall t in r. Pred ((forall x in t. Eq x) => Int) t) => Int";
    ];
  (* Capture-aware scoping: an inner [forall t] shadows the row member. *)
  let core =
    desugar_ok (parse_ok "val scoped : forall t in r. Eq (forall t. t) t => t -> Int")
  in
  ignore (find_row_fields_constraint (val_constraints core "scoped"));
  ignore
    (desugar_ok
       (parse_ok
          "val scoped : (forall t in r. Pred (forall t. t \\ Show => Int) t) => Int"
       )
    );
  let diagnostic =
    desugar_error (parse_ok "val bad : forall t in r. Eq (forall b. t) t => t -> Int")
  in
  check_phase Diagnostic.Desugar diagnostic

(* ------------------------------------------------------------------ *)
(* Diagnostics: lexical, syntactic, desugaring                         *)
(* ------------------------------------------------------------------ *)

let lex_error source =
  let lexer = Lexer.create ~filename:"lex.mf" source in
  let rec drain () =
    match try Ok (Lexer.next lexer) with Lexer.Error diagnostic -> Error diagnostic with
    | Ok (Parser.EOF, _, _) -> Alcotest.failf "expected a lexer error for %S" source
    | Ok _ -> drain ()
    | Error diagnostic -> diagnostic
  in
  drain ()

let test_lex_error_span () =
  let diagnostic = lex_error "let x = \001" in
  check_phase Diagnostic.Lex diagnostic;
  check_span_start ~line:1 ~column:9 ~offset:8 diagnostic;
  Alcotest.check Alcotest.bool "lexer diagnostic has a message" true
    (String.length diagnostic.Diagnostic.message > 0);
  let diagnostic = lex_error "let x = (* unterminated" in
  check_phase Diagnostic.Lex diagnostic;
  Alcotest.check Alcotest.bool "unterminated comment has a message" true
    (String.length diagnostic.Diagnostic.message > 0)

let test_malformed_utf8_diagnostic () =
  let diagnostic = parse_error "let x = \255" in
  check_phase Diagnostic.Lex diagnostic;
  check_span_start ~line:1 ~column:9 ~offset:8 diagnostic;
  let text = rendered diagnostic in
  Alcotest.check Alcotest.bool "malformed UTF-8 rendering names the source file" true
    (contains text "test.mf");
  Alcotest.check Alcotest.bool "malformed UTF-8 rendering names the lexical diagnostic"
    true
    (contains text "lexical error")

let test_parse_error_span () =
  let diagnostic = parse_error "let x = )" in
  check_phase Diagnostic.Parse diagnostic;
  check_span_start ~line:1 ~column:9 ~offset:8 diagnostic;
  Alcotest.check Alcotest.int "parse error ends at the offending token" 9
    (Span.end_offset diagnostic.Diagnostic.span);
  let diagnostic = parse_error "type T =" in
  check_phase Diagnostic.Parse diagnostic

let test_diagnostic_rendering () =
  let diagnostic = parse_error "let x = )" in
  let text = rendered diagnostic in
  Alcotest.check Alcotest.bool "rendered diagnostic is non-empty" true
    (String.length text > 0);
  Alcotest.check Alcotest.bool "rendered diagnostic names the phase" true
    (contains text "syntax error");
  let colored = Diagnostic.render ~color:true diagnostic in
  Alcotest.check Alcotest.bool "colored rendering is non-empty" true
    (String.length colored > 0);
  let desugared = desugar_error (parse_ok "builtin kind Foo") in
  Alcotest.check Alcotest.bool "desugar rendering names the phase" true
    (contains (rendered desugared) "desugaring error")

(* ------------------------------------------------------------------ *)
(* Lexer token surface                                                 *)
(* ------------------------------------------------------------------ *)

let lex_first source = Lexer.next (Lexer.create ~filename:"lex.mf" source)

let check_lexed source predicate description =
  let token, _, _ = lex_first source in
  Alcotest.check Alcotest.bool description true (predicate token)

let test_compound_tokens () =
  check_lexed "#{ x = 1 }"
    (function Parser.HASH_LBRACE -> true | _ -> false)
    "#{ is one token";
  check_lexed "view? x"
    (function Parser.VIEW_OPT -> true | _ -> false)
    "view? is one token";
  check_lexed "`Ok"
    (function Parser.POLY_TAG "Ok" -> true | _ -> false)
    "`Uident is POLY_TAG";
  check_lexed "-`Ok"
    (function Parser.PEEL_TAG "Ok" -> true | _ -> false)
    "peel tag token";
  check_lexed "+`Ok"
    (function Parser.INJECT_TAG "Ok" -> true | _ -> false)
    "inject tag token";
  check_lexed "forall a. a"
    (function Parser.FORALL -> true | _ -> false)
    "forall keyword";
  check_lexed "in" (function Parser.IN -> true | _ -> false) "in keyword";
  check_lexed "->" (function Parser.ARROW -> true | _ -> false) "arrow token";
  check_lexed "=>" (function Parser.FAT_ARROW -> true | _ -> false) "fat arrow token";
  check_lexed "\\ x" (function Parser.BACKSLASH -> true | _ -> false) "backslash token";
  check_lexed "fun x -> x" (function Parser.FUN -> true | _ -> false) "fun keyword"

let test_unicode_token_spans () =
  let begin_span, end_span =
    match lex_first "∀ a. a" with
    | Parser.FORALL, start_position, stop_position -> (start_position, stop_position)
    | _ -> Alcotest.fail "expected FORALL"
  in
  let span = Span.of_positions begin_span end_span in
  Alcotest.check Alcotest.int "unicode token start byte" 0 (Span.start_offset span);
  Alcotest.check Alcotest.int "unicode token end byte" 3 (Span.end_offset span);
  Alcotest.check Alcotest.int "unicode token start column" 1 (Span.start_column span);
  Alcotest.check Alcotest.int "unicode token end column" 4 (Span.end_column span);
  check_lexed "∈" (function Parser.IN -> true | _ -> false) "∈ maps to IN";
  check_lexed "→" (function Parser.ARROW -> true | _ -> false) "→ maps to ARROW";
  check_lexed "⇒" (function Parser.FAT_ARROW -> true | _ -> false) "⇒ maps to FAT_ARROW";
  check_lexed "∖" (function Parser.BACKSLASH -> true | _ -> false) "∖ maps to BACKSLASH";
  check_lexed "λ x → x" (function Parser.FUN -> true | _ -> false) "λ maps to FUN"

(* ------------------------------------------------------------------ *)
(* Builtin gating and standard-library bootstrap                       *)
(* ------------------------------------------------------------------ *)

let message_mentions_stdlib diagnostic =
  let message = diagnostic.Diagnostic.message in
  contains message "standard library" || contains message "stdlib"

let test_builtin_permission () =
  let program = parse_ok "pub builtin kind Foo" in
  let diagnostic = desugar_error ~is_stdlib:false program in
  check_phase Diagnostic.Desugar diagnostic;
  Alcotest.check Alcotest.bool "builtin rejection mentions the standard library" true
    (message_mentions_stdlib diagnostic);
  ignore (desugar_ok ~is_stdlib:true program);
  let diagnostic =
    desugar_error ~is_stdlib:false
      (parse_ok "builtin val primitive : Int = \"%primitive\"")
  in
  check_phase Diagnostic.Desugar diagnostic;
  ignore
    (desugar_ok ~is_stdlib:true (parse_ok "builtin val primitive : Int = \"%primitive\""))

let has_builtin (core : C.program) predicate =
  List.exists
    (fun decl ->
      match decl.C.node with C.D_builtin (_, builtin) -> predicate builtin | _ -> false
    )
    core

let check_stdlib_program (core : C.program) =
  Alcotest.check Alcotest.bool "stdlib declares the Type kind" true
    (has_builtin core (function C.B_kind name -> Symbol.text name = "Type" | _ -> false));
  Alcotest.check Alcotest.bool "stdlib declares builtin coerce" true
    (has_builtin core (function
      | C.B_val (name, _, _) -> Symbol.text name = "coerce"
      | _ -> false
      ));
  Alcotest.check Alcotest.bool "stdlib declares builtin RowFields trait" true
    (has_builtin core (function
      | C.B_trait (name, _) -> Symbol.text name = "RowFields"
      | _ -> false
      ));
  Alcotest.check Alcotest.bool "pp_core renders the stdlib" true
    (String.length (Pprint.pp_core core) > 0)

let test_stdlib_direct_bootstrap () =
  match Frontend.load_stdlib () with
  | Ok core -> check_stdlib_program core
  | Error diagnostic ->
      Alcotest.failf "embedded stdlib bootstrap failed:\n%s" (rendered diagnostic)

let test_stdlib_file_bootstrap () =
  match Frontend.parse_file "../../stdlib/core.mf" with
  | Error diagnostic ->
      Alcotest.failf "parse_file stdlib failed:\n%s" (rendered diagnostic)
  | Ok surface -> (
      let core = desugar_ok ~is_stdlib:true surface in
      check_stdlib_program core;
      match Frontend.load_stdlib ~path:"../../stdlib/core.mf" () with
      | Error diagnostic ->
          Alcotest.failf "load_stdlib ~path failed:\n%s" (rendered diagnostic)
      | Ok loaded ->
          Alcotest.check Alcotest.bool "embedded and file stdlib bootstrap agree" true
            (C.equal_program core loaded)
    )

(* ------------------------------------------------------------------ *)
(* QCheck property suite                                               *)
(* ------------------------------------------------------------------ *)

let gen_lident = QCheck.Gen.oneof_array [| "x"; "y"; "z"; "f"; "g"; "rest" |]
let gen_uident = QCheck.Gen.oneof_array [| "Foo"; "Bar"; "Baz"; "Cons"; "Nil" |]
let gen_tag = QCheck.Gen.oneof_array [| "Ok"; "Err"; "Some"; "None"; "A"; "B" |]

let gen_binop =
  QCheck.Gen.oneof_array [| "+"; "-"; "*"; "/"; "=="; "!="; "<"; "<="; ">"; ">=" |]

let gen_literal : S.literal QCheck.Gen.t =
  QCheck.Gen.oneof_weighted
    [
      ( 2,
        QCheck.Gen.map
          (fun value -> S.L_bool value)
          (QCheck.Gen.oneof_list [ true; false ])
      );
      ( 3,
        QCheck.Gen.map
          (fun value -> S.L_int (string_of_int (value mod 1000)))
          QCheck.Gen.nat_small
      );
      ( 2,
        QCheck.Gen.map
          (fun (integral, fractional) ->
            S.L_float (Printf.sprintf "%d.%d" (integral mod 100) (fractional mod 100))
          )
          (QCheck.Gen.pair QCheck.Gen.nat_small QCheck.Gen.nat_small)
      );
    ]

let gen_qvar : S.qvar QCheck.Gen.t =
  QCheck.Gen.oneof_weighted
    [
      (3, QCheck.Gen.map (fun name -> (name, None)) gen_lident);
      ( 1,
        QCheck.Gen.map
          (fun name -> (name, Some S.K_row))
          (QCheck.Gen.oneof_array [| "r"; "s" |])
      );
      ( 1,
        QCheck.Gen.map
          (fun name -> (name, Some S.K_type))
          (QCheck.Gen.oneof_array [| "a"; "b" |])
      );
      ( 1,
        QCheck.Gen.map
          (fun name -> (name, Some (S.K_arrow (S.K_type, S.K_type))))
          (QCheck.Gen.oneof_array [| "f"; "g" |])
      );
    ]

let dedupe_labels fields =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun (label, _) ->
      if Hashtbl.mem seen label then false
      else (
        Hashtbl.add seen label ();
        true
      )
    )
    fields

let rec gen_type : int -> S.typ QCheck.Gen.t =
 fun depth ->
  if depth <= 0 then gen_atom_type ()
  else
    QCheck.Gen.oneof_weighted
      [
        (4, gen_atom_type ());
        ( 2,
          QCheck.Gen.map2
            (fun left right -> S.at span0 (S.T_arrow (left, right)))
            (gen_type (depth - 1))
            (gen_type (depth - 1))
        );
        ( 2,
          QCheck.Gen.map2
            (fun fn argument -> S.at span0 (S.T_app (fn, argument)))
            (gen_type (depth - 1))
            (gen_atom_type ())
        );
        ( 1,
          QCheck.Gen.map
            (fun elements -> S.at span0 (S.T_tuple elements))
            (QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 2; 3 ]) (gen_type (depth - 1)))
        );
        ( 1,
          QCheck.Gen.map2
            (fun qvars body -> S.at span0 (S.T_forall (qvars, body)))
            (QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 1; 2 ]) gen_qvar)
            (gen_type (depth - 1))
        );
        ( 1,
          QCheck.Gen.map2
            (fun fields tail -> S.at span0 (S.T_record (fields, tail)))
            (gen_fields (depth - 1))
            (gen_row_tail ())
        );
        ( 1,
          QCheck.Gen.map2
            (fun traits tail -> S.at span0 (S.T_row (S.Row_traits traits, tail)))
            (QCheck.Gen.list_size
               (QCheck.Gen.oneof_list [ 1; 2 ])
               (QCheck.Gen.map
                  (fun name -> S.at span0 (S.T_con [ name ]))
                  (QCheck.Gen.oneof_array [| "Eq"; "Ord"; "Show" |])
               )
            )
            (gen_row_tail ())
        );
        ( 1,
          QCheck.Gen.map2
            (fun branches tail -> S.at span0 (S.T_variant (branches, tail)))
            (QCheck.Gen.map dedupe_labels
               (QCheck.Gen.list_size
                  (QCheck.Gen.oneof_list [ 1; 2; 3 ])
                  (QCheck.Gen.map2
                     (fun tag payload -> (tag, payload))
                     gen_tag
                     (QCheck.Gen.oneof
                        [
                          QCheck.Gen.return None;
                          QCheck.Gen.map (fun typ -> Some typ) (gen_atom_type ());
                        ]
                     )
                  )
               )
            )
            (gen_row_tail ())
        );
      ]

and gen_atom_type () : S.typ QCheck.Gen.t =
  QCheck.Gen.oneof_weighted
    [
      (3, QCheck.Gen.map (fun name -> S.at span0 (S.T_var name)) gen_lident);
      ( 2,
        QCheck.Gen.map
          (fun name -> S.at span0 (S.T_con [ name ]))
          (QCheck.Gen.oneof_array [| "Int"; "Bool"; "String"; "List"; "Maybe"; "Option" |])
      );
      (1, QCheck.Gen.return (S.at span0 S.T_unit));
    ]

and gen_row_tail () : S.typ option QCheck.Gen.t =
  QCheck.Gen.oneof
    [ QCheck.Gen.return None; QCheck.Gen.return (Some (S.at span0 (S.T_var "r"))) ]

and gen_fields depth : (string * S.typ) list QCheck.Gen.t =
  QCheck.Gen.map dedupe_labels
    (QCheck.Gen.list_size
       (QCheck.Gen.oneof_list [ 0; 1; 2; 3 ])
       (QCheck.Gen.map2
          (fun label typ -> (label, typ))
          (QCheck.Gen.oneof_array [| "x"; "y"; "z"; "f"; "g" |])
          (gen_type depth)
       )
    )

let gen_param : S.param QCheck.Gen.t =
  QCheck.Gen.oneof_weighted
    [
      (3, QCheck.Gen.map (fun name -> S.Param_name name) gen_lident);
      (1, QCheck.Gen.return S.Param_wild);
      (1, QCheck.Gen.return S.Param_unit);
      ( 2,
        QCheck.Gen.map
          (fun name ->
            S.Param_annot (S.at span0 (S.P_var name), S.at span0 (S.T_con [ "Int" ]))
          )
          gen_lident
      );
    ]

let gen_params () = QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 0; 1; 2 ]) gen_param

let gen_result_type () =
  QCheck.Gen.oneof
    [ QCheck.Gen.return None; QCheck.Gen.map (fun typ -> Some typ) (gen_atom_type ()) ]

let rec gen_pattern : int -> S.pattern QCheck.Gen.t =
 fun depth ->
  if depth <= 0 then gen_atom_pattern ()
  else
    QCheck.Gen.oneof_weighted
      [
        (4, gen_atom_pattern ());
        ( 1,
          QCheck.Gen.map2
            (fun left right -> S.at span0 (S.P_tuple [ left; right ]))
            (gen_pattern (depth - 1))
            (gen_pattern (depth - 1))
        );
        ( 1,
          QCheck.Gen.map2
            (fun tag payload -> S.at span0 (S.P_poly (tag, Some payload)))
            gen_tag
            (gen_pattern (depth - 1))
        );
        ( 1,
          QCheck.Gen.map
            (fun tag -> S.at span0 (S.P_peel (tag, S.at span0 S.P_wild)))
            gen_tag
        );
        ( 1,
          QCheck.Gen.map
            (fun name -> S.at span0 (S.P_record [ (name, S.at span0 S.P_wild) ]))
            (QCheck.Gen.oneof_array [| "x"; "y" |])
        );
        ( 1,
          QCheck.Gen.map
            (fun name ->
              S.at span0 (S.P_row_record ([ (name, S.at span0 S.P_wild) ], None))
            )
            (QCheck.Gen.oneof_array [| "x"; "y" |])
        );
        ( 1,
          QCheck.Gen.map
            (fun pattern ->
              S.at span0 (S.P_annot (pattern, S.at span0 (S.T_con [ "Int" ])))
            )
            (gen_pattern (depth - 1))
        );
      ]

and gen_atom_pattern () : S.pattern QCheck.Gen.t =
  QCheck.Gen.oneof_weighted
    [
      (3, QCheck.Gen.return (S.at span0 S.P_wild));
      (3, QCheck.Gen.map (fun name -> S.at span0 (S.P_var name)) gen_lident);
      (2, QCheck.Gen.map (fun literal -> S.at span0 (S.P_literal literal)) gen_literal);
      (1, QCheck.Gen.map (fun name -> S.at span0 (S.P_con ([ name ], []))) gen_uident);
      (1, QCheck.Gen.map (fun tag -> S.at span0 (S.P_poly (tag, None))) gen_tag);
      ( 1,
        QCheck.Gen.map
          (fun tag -> S.at span0 (S.P_type (S.at span0 (S.T_con [ tag ]))))
          (QCheck.Gen.oneof_array [| "Zero"; "Succ"; "Int" |])
      );
    ]

let rec gen_arm depth =
  QCheck.Gen.map
    (fun (vars, pattern, body) ->
      { S.arm_vars = vars; S.arm_pattern = pattern; S.arm_body = body }
    )
    (QCheck.Gen.map2
       (fun vars (pattern, body) -> (vars, pattern, body))
       (QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 0; 1 ]) gen_qvar)
       (QCheck.Gen.pair (gen_pattern depth) (gen_expr (depth - 1)))
    )

and gen_expr : int -> S.expr QCheck.Gen.t =
 fun depth ->
  if depth <= 0 then gen_atom_expr ()
  else
    QCheck.Gen.oneof_weighted
      [
        (4, gen_atom_expr ());
        ( 1,
          QCheck.Gen.map
            (fun elements -> S.at span0 (S.E_list elements))
            (QCheck.Gen.list_size
               (QCheck.Gen.oneof_list [ 0; 1; 2; 3 ])
               (gen_expr (depth - 1))
            )
        );
        ( 1,
          QCheck.Gen.map
            (fun elements -> S.at span0 (S.E_tuple elements))
            (QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 2; 3 ]) (gen_expr (depth - 1)))
        );
        ( 1,
          QCheck.Gen.map
            (fun fields -> S.at span0 (S.E_record fields))
            (QCheck.Gen.map dedupe_labels
               (QCheck.Gen.list_size
                  (QCheck.Gen.oneof_list [ 0; 1; 2 ])
                  (QCheck.Gen.map2
                     (fun label value -> (label, value))
                     gen_lident
                     (gen_expr (depth - 1))
                  )
               )
            )
        );
        ( 1,
          QCheck.Gen.map2
            (fun fields tail ->
              let tail = if fields = [] then None else tail in
              S.at span0 (S.E_row_record (fields, tail))
            )
            (QCheck.Gen.map dedupe_labels
               (QCheck.Gen.list_size
                  (QCheck.Gen.oneof_list [ 0; 1; 2 ])
                  (QCheck.Gen.map2
                     (fun label value -> (label, value))
                     gen_lident
                     (gen_expr (depth - 1))
                  )
               )
            )
            (QCheck.Gen.oneof
               [
                 QCheck.Gen.return None;
                 QCheck.Gen.map
                   (fun name -> Some (S.at span0 (S.E_var [ name ])))
                   gen_lident;
               ]
            )
        );
        ( 1,
          QCheck.Gen.map2
            (fun base fields -> S.at span0 (S.E_row_update (base, fields)))
            (gen_expr (depth - 1))
            (QCheck.Gen.map dedupe_labels
               (QCheck.Gen.list_size
                  (QCheck.Gen.oneof_list [ 1; 2 ])
                  (QCheck.Gen.map2
                     (fun label value -> (label, value))
                     gen_lident
                     (gen_expr (depth - 1))
                  )
               )
            )
        );
        ( 1,
          QCheck.Gen.map2
            (fun base field -> S.at span0 (S.E_row_remove (base, field)))
            (gen_expr (depth - 1))
            gen_lident
        );
        ( 1,
          QCheck.Gen.map2
            (fun base field -> S.at span0 (S.E_select (base, field)))
            (QCheck.Gen.map2
               (fun fn argument -> S.at span0 (S.E_apply (fn, argument)))
               (gen_atom_expr ()) (gen_atom_expr ())
            )
            gen_lident
        );
        ( 2,
          QCheck.Gen.map2
            (fun fn argument -> S.at span0 (S.E_apply (fn, argument)))
            (gen_expr (depth - 1))
            (gen_expr (depth - 1))
        );
        ( 1,
          QCheck.Gen.map2
            (fun tag expression -> S.at span0 (S.E_inject (tag, expression)))
            gen_tag
            (gen_expr (depth - 1))
        );
        ( 1,
          QCheck.Gen.map
            (fun expression -> S.at span0 (S.E_neg expression))
            (gen_expr (depth - 1))
        );
        ( 2,
          QCheck.Gen.map
            (fun (operator, left, right) -> S.at span0 (S.E_binop (operator, left, right)))
            (QCheck.Gen.map2
               (fun operator (left, right) -> (operator, left, right))
               gen_binop
               (QCheck.Gen.pair (gen_expr (depth - 1)) (gen_expr (depth - 1)))
            )
        );
        ( 1,
          QCheck.Gen.map2
            (fun first second -> S.at span0 (S.E_seq (first, second)))
            (gen_expr (depth - 1))
            (gen_expr (depth - 1))
        );
        ( 1,
          QCheck.Gen.map
            (fun (condition, then_branch, else_branch) ->
              S.at span0 (S.E_if (condition, then_branch, else_branch))
            )
            (QCheck.Gen.map2
               (fun condition (then_branch, else_branch) ->
                 (condition, then_branch, else_branch)
               )
               (gen_expr (depth - 1))
               (QCheck.Gen.pair (gen_expr (depth - 1)) (gen_expr (depth - 1)))
            )
        );
        ( 1,
          QCheck.Gen.map2
            (fun expression typ -> S.at span0 (S.E_annot (expression, typ)))
            (gen_expr (depth - 1))
            (gen_atom_type ())
        );
        ( 1,
          QCheck.Gen.map2
            (fun params body -> S.at span0 (S.E_fun (params, body)))
            (QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 1; 2 ]) gen_param)
            (gen_expr (depth - 1))
        );
        ( 1,
          QCheck.Gen.map2
            (fun scrutinee arms -> S.at span0 (S.E_match (scrutinee, arms)))
            (gen_expr (depth - 1))
            (QCheck.Gen.list_size (QCheck.Gen.oneof_list [ 1; 2 ]) (gen_arm (depth - 1)))
        );
        ( 1,
          QCheck.Gen.map2
            (fun group body -> S.at span0 (S.E_let (group, body)))
            QCheck.Gen.(
              oneof_list [ true; false ] >>= fun recursive ->
              map
                (fun bindings -> { S.recursive; bindings })
                (list_size
                   (if recursive then oneof_list [ 1; 2 ] else return 1)
                   (QCheck.Gen.map2
                      (fun name (params, (result, body)) ->
                        {
                          S.bind_name = name;
                          S.bind_params = params;
                          S.bind_result = result;
                          S.bind_body = body;
                        }
                      )
                      gen_lident
                      (QCheck.Gen.pair (gen_params ())
                         (QCheck.Gen.pair (gen_result_type ()) (gen_expr (depth - 2)))
                      )
                   )
                )
            )
            (gen_expr (depth - 1))
        );
      ]

and gen_atom_expr () : S.expr QCheck.Gen.t =
  QCheck.Gen.oneof_weighted
    [
      (3, QCheck.Gen.map (fun name -> S.at span0 (S.E_var [ name ])) gen_lident);
      (2, QCheck.Gen.map (fun name -> S.at span0 (S.E_con [ name ])) gen_uident);
      (3, QCheck.Gen.map (fun literal -> S.at span0 (S.E_literal literal)) gen_literal);
      (1, QCheck.Gen.map (fun tag -> S.at span0 (S.E_poly tag)) gen_tag);
      (1, QCheck.Gen.return (S.at span0 (S.E_type (S.at span0 (S.T_con [ "Int" ])))));
    ]

let gen_alias_program : S.program QCheck.Gen.t =
  QCheck.Gen.map
    (fun typ -> [ S.at span0 (S.D_alias (S.Private, "Prop", [], typ)) ])
    (gen_type 3)

let gen_expr_program : S.program QCheck.Gen.t =
  QCheck.Gen.map
    (fun expr ->
      [
        S.at span0
          (S.D_let
             ( S.Private,
               {
                 S.bind_name = "prop";
                 S.bind_params = [];
                 S.bind_result = None;
                 S.bind_body = expr;
               }
             )
          );
      ]
    )
    (gen_expr 3)

let check_stable_roundtrip ~unicode program =
  let printed = Pprint.pp_surface ~unicode program in
  match Frontend.parse_string ~filename:"qcheck.mf" printed with
  | Error _ -> false
  | Ok first -> (
      if not (S.equal_program program first) then false
      else
        let printed_again = Pprint.pp_surface ~unicode first in
        match Frontend.parse_string ~filename:"qcheck.mf" printed_again with
        | Error _ -> false
        | Ok second -> S.equal_program first second
    )

let qcheck_type_test =
  QCheck.Test.make ~count:120 ~name:"type tree print/parse/print round-trip"
    (QCheck.make ~print:(fun program -> Pprint.pp_surface program) gen_alias_program)
    (fun program ->
      check_stable_roundtrip ~unicode:false program
      && check_stable_roundtrip ~unicode:true program
    )

let qcheck_expr_test =
  QCheck.Test.make ~count:120 ~name:"expression tree print/parse/print round-trip"
    (QCheck.make ~print:(fun program -> Pprint.pp_surface program) gen_expr_program)
    (fun program ->
      check_stable_roundtrip ~unicode:false program
      && check_stable_roundtrip ~unicode:true program
    )

let qcheck_case test =
  QCheck_alcotest.to_alcotest ~rand:(Random.State.make [| 0x5EED; 0x2026 |]) test

(* ------------------------------------------------------------------ *)
(* Suites                                                              *)
(* ------------------------------------------------------------------ *)

let case name fn = Alcotest.test_case name `Quick fn

let parse_cases =
  List.map
    (fun (name, source) -> case name (fun () -> check_roundtrip source))
    syntax_samples
  @ [
      case "deriving-commas" test_deriving_commas;
      case "impl-trailing-comma" test_impl_trailing_comma;
      case "single-top-declarations" test_single_top_declarations;
      case "top-level-rec-and-rejected" test_top_level_rec_and_rejected;
      case "local-let-groups" test_local_let_groups;
      case "empty-kind" test_empty_kind;
    ]

let unicode_cases =
  List.map
    (fun (name, ascii, unicode) ->
      case name (fun () -> check_unicode_equivalence ~ascii ~unicode)
    )
    unicode_samples

let desugar_cases =
  [
    case "record-type" test_record_type_lowering;
    case "empty-record-type" test_empty_record_type_lowering;
    case "variant-type" test_variant_type_lowering;
    case "explicit-type-rows" test_explicit_type_rows;
    case "arrow-and-unit" test_arrow_and_unit_lowering;
    case "row-member" test_row_member_constraint_lowering;
    case "lacks" test_lacks_constraint_lowering;
    case "parameter-metadata" test_parameter_metadata;
    case "function-binding-marker" test_function_binding_marker;
    case "row-expressions" test_row_expression_lowering;
    case "expressions" test_expression_lowering;
    case "trait-and-impl" test_trait_and_impl_lowering;
    case "open" test_open_desugaring;
    case "pattern-rhs" test_pattern_rhs_desugaring;
    case "row-member-validation" test_row_member_validation;
  ]

let diagnostic_cases =
  [
    case "lex-error-span" test_lex_error_span;
    case "malformed-utf8" test_malformed_utf8_diagnostic;
    case "parse-error-span" test_parse_error_span;
    case "parenthesized-constraints-require-context" (fun () ->
        check_phase Diagnostic.Parse (parse_error "val bad : (r \\ Show)");
        check_phase Diagnostic.Parse (parse_error "val bad : () => Int")
    );
    case "rendering" test_diagnostic_rendering;
    case "compound-tokens" test_compound_tokens;
    case "unicode-token-spans" test_unicode_token_spans;
  ]

let stdlib_cases =
  [
    case "builtin-permission" test_builtin_permission;
    case "direct-bootstrap" test_stdlib_direct_bootstrap;
    case "file-bootstrap" test_stdlib_file_bootstrap;
  ]

let qcheck_cases = [ qcheck_case qcheck_type_test; qcheck_case qcheck_expr_test ]

let () =
  Alcotest.run "mafuyu syntax"
    [
      ("parse", parse_cases);
      ("unicode", unicode_cases);
      ("desugar", desugar_cases);
      ("diagnostics", diagnostic_cases);
      ("stdlib", stdlib_cases);
      ("qcheck", qcheck_cases);
    ]
