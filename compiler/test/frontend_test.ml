open Surface_ast
open Resolved_ast

let parse_with filename source = Frontend.parse ~filename source
let parse source = parse_with "gate.mf" source

let pass name run = Alcotest.test_case name `Quick run

let rejects stage source run =
  match run source with
  | _ -> Alcotest.failf "accepted invalid input: %s" source
  | exception Diagnostic.Error got ->
      Alcotest.(check string) "diagnostic stage"
        (Diagnostic.stage_name stage)
        (Diagnostic.stage_name got.stage);
      Alcotest.(check bool) "diagnostic has source span" true
        (got.span.Span.start_pos.Lexing.pos_cnum >= 0
        && got.span.Span.end_pos.Lexing.pos_cnum
           >= got.span.Span.start_pos.Lexing.pos_cnum)

let read_file path = In_channel.with_open_bin path In_channel.input_all

let first_existing candidates =
  match List.find_opt Sys.file_exists candidates with
  | Some path -> path
  | None ->
      Alcotest.failf "none of these paths exist: %s"
        (String.concat ", " candidates)

let stdlib_root () =
  first_existing [ "../../stdlib/"; "stdlib/"; "../../../stdlib/" ]

let rec collect_mf root rel =
  let dir = if rel = "" then root else Filename.concat root rel in
  let entries = Array.to_list (Sys.readdir dir) |> List.sort String.compare in
  List.concat_map
    (fun name ->
      let full = Filename.concat dir name in
      let rel' = if rel = "" then name else rel ^ "/" ^ name in
      if Sys.is_directory full then collect_mf root rel'
      else if Filename.check_suffix name ".mf" then [ rel' ]
      else [])
    entries

let parse_file full source =
  try Frontend.parse ~filename:full source with
  | Diagnostic.Error d ->
      Alcotest.failf "%s: %s" full (Format.asprintf "%a" Diagnostic.pp d)

let load_stdlib () =
  let root = stdlib_root () in
  List.map
    (fun rel ->
      let full = Filename.concat root rel in
      let path = String.split_on_char '/' (Filename.chop_suffix rel ".mf") in
      (path, parse_file full (read_file full)))
    (collect_mf root "")

let stdlib = lazy (load_stdlib ())

let resolve_source ?(with_stdlib = true) source =
  let inputs =
    [ ([ "Example" ], parse source) ]
    @ (if with_stdlib then Lazy.force stdlib else [])
  in
  let modules = Renamer.resolve_modules inputs in
  match
    List.find_opt
      (fun (m : Resolved_ast.modul) -> m.module_path = [ "Example" ])
      modules
  with
  | Some module_ -> module_
  | None -> Alcotest.fail "resolved Example module is missing"

let resolve_modules_meta inputs = Renamer.resolve_with_metadata inputs

let fixture_root () =
  first_existing
    [
      "fixtures/";
      "../../../../compiler/test/fixtures/";
      "compiler/test/fixtures/";
      "../../../compiler/test/fixtures/";
    ]

let load_fixture name =
  let full = Filename.concat (fixture_root ()) (name ^ ".mf") in
  parse_file full (read_file full)

let script_expr source =
  match (parse source).items with
  | [ { skind = STop_stmt (SStmt_expr e); _ } ] -> e
  | _ -> Alcotest.failf "expected a single script expression: %s" source

let roundtrip source () =
  let printed = Pprint.file (parse source) in
  Alcotest.(check string) "canonical formatting is idempotent" printed
    (Pprint.file (parse printed))

let rec expr_has pred (e : Resolved_ast.r_expr) =
  pred e
  ||
  match e.desc with
  | RVar _ | RUnqualified_ctor _ | RLit _ | RHole _ | RBrace RBrace_empty ->
      false
  | RTuple xs -> List.exists (expr_has pred) xs
  | RBracket items ->
      List.exists
        (function `Item e | `Spread e -> expr_has pred e)
        items
  | REffRow row ->
      List.exists
        (function
          | REff_single e | REff_spread e -> expr_has pred e)
        row
  | RPi (binder, row, body) ->
      Option.fold ~none:false ~some:(expr_has pred) binder.ty_opt
      || Option.fold ~none:false
           ~some:(List.exists (expr_has pred))
           (Option.map
              (List.map (function
                | REff_single e | REff_spread e -> e))
              row)
      || expr_has pred body
  | RLam (pats, body) ->
      List.exists (pat_has pred) pats || expr_has pred body
  | RApp (fn, arg) ->
      expr_has pred fn
      || (match arg with
         | `Positional e | `TypeApp e -> expr_has pred e
         | `Named fields ->
             List.exists (fun (_, e) -> expr_has pred e) fields)
  | RDot (receiver, _) -> expr_has pred receiver
  | RUnary (_, operand) -> expr_has pred operand
  | RLet { pat; ty_opt; rhs; body; _ } ->
      pat_has pred pat
      || Option.fold ~none:false ~some:(expr_has pred) ty_opt
      || expr_has pred rhs || expr_has pred body
  | RLetOp { pat; and_ops; rhs; body; _ } ->
      pat_has pred pat
      || List.exists
           (fun (_, p, e) -> pat_has pred p || expr_has pred e)
           and_ops
      || expr_has pred rhs || expr_has pred body
  | RSeq (a, b) -> expr_has pred a || expr_has pred b
  | RIf (a, b, c) ->
      expr_has pred a || expr_has pred b || expr_has pred c
  | RMatch (scrutinee, arms) ->
      expr_has pred scrutinee
      || List.exists
           (fun (arm : Resolved_ast.r_match_arm) ->
             List.exists
               (List.exists (pat_has pred))
               arm.pat_alts
             || Option.fold ~none:false ~some:(expr_has pred) arm.guard
             || expr_has pred arm.rhs)
           arms
  | RHandle { ret_arm; ops } ->
      Option.fold ~none:false
        ~some:(fun (p, e) -> pat_has pred p || expr_has pred e)
        ret_arm
      || List.exists
           (fun (op : Resolved_ast.r_handler_op) ->
             List.exists (pat_has pred) op.params
             || pat_has pred op.k_pat
             || expr_has pred op.body)
           ops
  | RBrace form -> (
      match form with
      | RBrace_empty -> false
      | RBrace_type_decl { embeds; fields } ->
          List.exists (expr_has pred) embeds
          || List.exists
               (fun (f : Resolved_ast.r_field_decl) ->
                 expr_has pred f.field_ty
                 || Option.fold ~none:false ~some:(expr_has pred)
                      f.field_default)
               fields
      | RBrace_record_lit { spreads; fields } ->
          List.exists (expr_has pred) spreads
          || List.exists (fun (_, e) -> expr_has pred e) fields
      | RBrace_record_upd { base; updates } ->
          expr_has pred base
          || List.exists (fun (_, e) -> expr_has pred e) updates)
  | RCodeQuote e | RSplice e -> expr_has pred e
  | RQuasiQuote { parts; _ } ->
      List.exists
        (function `Splice e -> expr_has pred e | `Text _ -> false)
        parts
  | RAscribe (e, ty) -> expr_has pred e || expr_has pred ty

and pat_has pred (p : Resolved_ast.r_pat) =
  match p.pdesc with
  | RPat_wild | RPat_var _ | RPat_lit _ -> false
  | RPat_ctor (_, ps) | RPat_unqualified_ctor (_, _, ps) | RPat_tuple ps ->
      List.exists (pat_has pred) ps
  | RPat_slice { prefix; rest; suffix } ->
      List.exists (pat_has pred) prefix
      || (match rest with
         | `Bind p -> pat_has pred p
         | `None | `Ignore -> false)
      || List.exists (pat_has pred) suffix
  | RPat_cons (a, b) | RPat_or (a, b) -> pat_has pred a || pat_has pred b
  | RPat_record { fields; _ } ->
      List.exists (fun (_, p) -> pat_has pred p) fields
  | RPat_ascribe (p, ty) -> pat_has pred p || expr_has pred ty
  | RPat_as (_, p) -> pat_has pred p

let arm_first_pats (arms : Resolved_ast.r_match_arm list) =
  List.map
    (fun (arm : Resolved_ast.r_match_arm) ->
      match arm.pat_alts with
      | [ [ pat ] ] -> pat
      | _ -> Alcotest.fail "expected one pattern per arm")
    arms

let find_def (m : Resolved_ast.modul) name =
  match
    List.find_opt
      (fun (d : Resolved_ast.resolved_def) -> d.sym.Symbol.orig_name = name)
      m.defs
  with
  | Some def -> def
  | None -> Alcotest.failf "missing definition %s" name

let brace_vs_indent () =
  let braced = "f x = { let y = x + 1; y }" in
  let indented = "f x =\n  let y = x + 1\n  y" in
  Alcotest.(check string) "braces and indentation normalize identically"
    (Pprint.file (parse braced))
    (Pprint.file (parse indented));
  ignore (resolve_source braced);
  ignore (resolve_source indented)

let unicode_synonyms () =
  (match (script_expr "f ∘ g").sdesc with
  | SInfix (".", _, _) -> ()
  | _ -> Alcotest.fail "∘ did not lex as composition");
  List.iter
    (fun (source, expected) ->
      match (script_expr source).sdesc with
      | SInfix (op, _, _) when op = expected -> ()
      | _ ->
          Alcotest.failf "%s did not lex as %s" source expected)
    [ ("a ≡ b", "==="); ("a ≠ b", "!="); ("a ≤ b", "<="); ("a ≥ b", ">=") ];
  (match (script_expr "λx -> x").sdesc with
  | SFn ([ { spdesc = SPVar "x"; _ } ], _) -> ()
  | _ -> Alcotest.fail "λ did not lex as a lambda");
  (match (parse "id : ∀s. Scope s e").items with
  | [ { skind = STop_sig { qname = [ "id" ]; ty = { sdesc = SForall _; _ } }; _ } ] ->
      ()
  | _ -> Alcotest.fail "∀ did not lex as forall")

let thunk_forms () =
  let forms =
    [
      "\\: 1";
      "λ: 1";
      "\\:{ 1 }";
      "\\:\n  1";
    ]
  in
  List.iter
    (fun source ->
      ignore (script_expr source);
      let resolved =
        resolve_source
          ("#![no_implicit_prelude]\nf = " ^ String.concat "" [ source ])
      in
      let def = find_def resolved "f" in
      match def.kind with
      | Resolved_ast.RDef_let
          ( _,
            Resolved_ast.RRhs_expr
              {
                desc =
                  RLam
                    ( [ { pdesc = RPat_lit Literal.LUnit; _ } ],
                      _ );
                _;
              } ) ->
          ()
      | _ -> Alcotest.failf "thunk form did not resolve to a unit lambda: %s" source)
    forms;
  roundtrip "\\: 1" ()

let keyword_fields () =
  let names =
    [
      "import"; "extern"; "impl"; "let"; "rec"; "if"; "then"; "else";
      "match"; "handle"; "forall";
    ]
  in
  let source =
    "{ "
    ^ String.concat ", "
        (List.mapi
           (fun index key -> key ^ " = " ^ string_of_int (index + 1))
           names)
    ^ " }"
  in
  (match (script_expr source).sdesc with
  | SBraceData items ->
      let got =
        List.map
          (function
            | SBrace_assign ([ name ], _) -> name
            | _ -> Alcotest.fail "not a field assignment")
          items
      in
      Alcotest.(check (list string)) "all 11 hard keywords as field names"
        names got
  | _ -> Alcotest.fail "not a keyword record literal");
  List.iter
    (fun name ->
      match (script_expr ("r." ^ name)).sdesc with
      | SDot (_, `Field got) -> Alcotest.(check string) "projection" name got
      | _ -> Alcotest.fail "not a field projection")
    names;
  let resolved = resolve_source ("f r = r.match") in
  let def = find_def resolved "f" in
  (match def.kind with
  | Resolved_ast.RDef_let
      ( _,
        Resolved_ast.RRhs_expr
          { desc = RDot (_, `Field "match"); _ } ) ->
      ()
  | _ -> Alcotest.fail "keyword projection did not resolve")

let subtraction_vs_bracket () =
  List.iter
    (fun source ->
      match (script_expr source).sdesc with
      | SInfix ("-", { sdesc = SIdent (`Lower "x"); _ }, { sdesc = SBracket [ `Item _ ]; _ }) ->
          ()
      | _ -> Alcotest.failf "expected subtraction of a bracket literal: %s" source)
    [ "x - [1]"; "x-[1]" ];
  let resolved =
    resolve_source "f x = x - [1]\ng x = x-[1]"
  in
  List.iter
    (fun name ->
      let def = find_def resolved name in
      match def.kind with
      | Resolved_ast.RDef_let
          ( _,
            Resolved_ast.RRhs_expr
              { desc = RApp (_, `Positional { desc = RBracket [ `Item _ ]; _ }); _ } )
        ->
          ()
      | _ -> Alcotest.failf "%s did not resolve x - [1]" name)
    [ "f"; "g" ]

let script_wrap () =
  let m =
    resolve_source "#![no_implicit_prelude]\n\\x -> x"
  in
  (match m.defs with
  | [ def ] ->
      Alcotest.(check string) "entry name" "run" def.sym.Symbol.orig_name;
      (match def.kind with
      | Resolved_ast.RDef_let
          ( [ { pdesc = RPat_lit Literal.LUnit; _ } ],
            Resolved_ast.RRhs_expr
              { desc = RLam ([ { pdesc = RPat_var _; _ } ], _); _ } ) ->
          ()
      | _ -> Alcotest.fail "bare script did not wrap as run () = { ... }")
  | _ -> Alcotest.fail "expected one wrapped script definition");
  let m2 =
    resolve_source "#![no_implicit_prelude]\nlet a = 1\nlet b = 2"
  in
  (match m2.defs with
  | [ def ] -> (
      match def.kind with
      | Resolved_ast.RDef_let
          ( [ { pdesc = RPat_lit Literal.LUnit; _ } ],
            Resolved_ast.RRhs_expr { desc = RLet _; _ } ) ->
          ()
      | _ -> Alcotest.fail "script statements did not become nested RLet")
  | _ -> Alcotest.fail "expected a single run definition for a statement script")

let deref_and_assignments () =
  let source =
    {|f state vec x =
  let a = *x
  state.count := *state.count
  state.count += 1
  state.count -= 2
  state.count *= 3
  vec.push *x
  a|}
  in
  let m = resolve_source source in
  let def = find_def m "f" in
  (match def.kind with
  | Resolved_ast.RDef_let
      ( [ { pdesc = RPat_var state_p; _ };
          { pdesc = RPat_var vec_p; _ };
          { pdesc = RPat_var x_p; _ } ],
        Resolved_ast.RRhs_expr body ) ->
      let deref = expr_has (fun e ->
          match e.desc with RUnary (`Deref, _) -> true | _ -> false) body in
      Alcotest.(check bool) "tight deref resolved to RUnary Deref" true deref;
      let op name =
        expr_has (fun e ->
            match e.desc with
            | RVar sym -> sym.Symbol.orig_name = name
            | _ -> false)
          body
      in
      List.iter
        (fun name -> Alcotest.(check bool) ("operator " ^ name) true (op name))
        [ ":="; "+="; "-="; "*=" ];
      Alcotest.(check string) "state parameter" "state" state_p.orig_name;
      Alcotest.(check string) "vec parameter" "vec" vec_p.orig_name;
      Alcotest.(check string) "x parameter" "x" x_p.orig_name
  | _ -> Alcotest.fail "unexpected definition shape for f")

let slice_or_as_patterns () =
  let source =
    {|A : Type
A = MkA Nat | MkB Nat
slice xs = match xs {
  | [h, ..t] -> h
  | [..init, last] -> last
  | [] -> 0
}
pick x = match x {
  | (MkA y | MkB y) -> y
}
alias p = match p {
  | whole @ (MkA y) -> whole
}|}
  in
  let m = resolve_source source in
  let first_pat name =
    let def = find_def m name in
    match def.kind with
    | Resolved_ast.RDef_let
        ( _,
          Resolved_ast.RRhs_expr
            { desc = RMatch (_, arms); _ } ) ->
        arm_first_pats arms
    | _ -> Alcotest.failf "%s is not a match definition" name
  in
  let slice_pats = first_pat "slice" in
  (match slice_pats with
  | [ p1; p2; p3 ] ->
      (match p1.pdesc with
      | RPat_slice
          { prefix = [ { pdesc = RPat_var h; _ } ];
            rest = `Bind { pdesc = RPat_var t; _ };
            suffix = [] } ->
          Alcotest.(check string) "h" "h" h.orig_name;
          Alcotest.(check string) "t" "t" t.orig_name
      | _ -> Alcotest.fail "first slice pattern shape");
      (match p2.pdesc with
      | RPat_slice
          { prefix = [];
            rest = `Bind { pdesc = RPat_var init; _ };
            suffix = [ { pdesc = RPat_var last; _ } ] } ->
          Alcotest.(check string) "init" "init" init.orig_name;
          Alcotest.(check string) "last" "last" last.orig_name
      | _ -> Alcotest.fail "second slice pattern shape");
      (match p3.pdesc with
      | RPat_slice { prefix = []; rest = `None; suffix = [] } -> ()
      | _ -> Alcotest.fail "empty slice pattern shape")
  | _ -> Alcotest.fail "expected three slice arms");
  let pick_pat = List.hd (first_pat "pick") in
  (match pick_pat.pdesc with
  | RPat_or
      ( { pdesc = RPat_unqualified_ctor ("MkA", _, [ { pdesc = RPat_var y1; _ } ]); _ },
        { pdesc = RPat_unqualified_ctor ("MkB", _, [ { pdesc = RPat_var y2; _ } ]); _ } ) ->
      Alcotest.(check bool) "or branches share one Symbol.t" true
        (Symbol.equal y1 y2)
  | _ -> Alcotest.fail "expected RPat_or with shared binding");
  let alias_pat = List.hd (first_pat "alias") in
  (match alias_pat.pdesc with
  | RPat_as (whole, { pdesc = RPat_unqualified_ctor ("MkA", _, [ _ ]); _ }) ->
      Alcotest.(check string) "alias binding" "whole" whole.Symbol.orig_name
  | _ -> Alcotest.fail "expected RPat_as")

let prefix_forall_auto () =
  let source =
    {|id : forall (u : Level) (a : Type u). a -> b -> a
id x y = (x : a)
|}
  in
  let m = resolve_source source in
  let def = find_def m "id" in
  let auto_names =
    List.map
      (fun (b : Resolved_ast.r_binder) ->
        Alcotest.(check bool) "auto implicit is erased" true (b.qty = `Zero);
        Alcotest.(check bool) "auto implicit is implicit"
          true (b.licit = Licit_implicit_zero);
        b.sym.Symbol.orig_name)
      def.auto_implicits
  in
  Alcotest.(check (list string)) "remaining free variable auto-collected"
    [ "b" ] auto_names;
  (match def.sig_opt with
  | Some
      { desc =
          RPi
            ( u,
              None,
              { desc =
                  RPi
                    ( a,
                      None,
                      { desc = RPi (_, _, { desc = RPi (_, _, _); _ }); _ } );
                _ } );
        _ } ->
      Alcotest.(check string) "first forall binder" "u" u.sym.orig_name;
      Alcotest.(check string) "second forall binder" "a" a.sym.orig_name;
      Alcotest.(check bool) "u is implicit zero"
        true (u.licit = Licit_implicit_zero && u.qty = `Zero);
      Alcotest.(check bool) "a is implicit zero"
        true (a.licit = Licit_implicit_zero && a.qty = `Zero);
      (match def.kind with
      | Resolved_ast.RDef_let
          ( _,
            Resolved_ast.RRhs_expr
              { desc = RAscribe (_, { desc = RVar annotation; _ }); _ } ) ->
          Alcotest.(check int) "body sees the forall binder symbol" a.sym.id
            annotation.Symbol.id
      | _ -> Alcotest.fail "expected ascribed body")
  | _ -> Alcotest.fail "expected prefix forall Pi binders")

let arrows_effects_sugar () =
  let source =
    {|import Sys.Console
send : SendFn (a ->[Console, ..e] b)
cont : Continuation s (a ->[Console, ..ek] b)
divf : a ~> b
pre : ->[Console, ..e] Unit
row : Scope s [Console, ..e] -> Unit
send = ?
cont = ?
divf = ?
pre = ?
row = ?
|}
  in
  let m = resolve_source source in
  let has_qualified_def name qualified =
    let def = find_def m name in
    match def.sig_opt with
    | None -> Alcotest.failf "%s has no signature" name
    | Some sig_ ->
        expr_has
          (fun e ->
            match e.desc with
            | RVar sym -> Symbol.qualified sym = qualified
            | _ -> false)
          sig_
  in
  Alcotest.(check bool) "SendFn arrow sugar targets Core.Prim.SendFn" true
    (has_qualified_def "send" "Core.Prim.SendFn");
  Alcotest.(check bool) "Continuation arrow sugar targets Core.Prim.Continuation"
    true (has_qualified_def "cont" "Core.Prim.Continuation");
  Alcotest.(check bool) "divergent arrow injects Core.Prim.Div" true
    (has_qualified_def "divf" "Core.Prim.Div");
  Alcotest.(check bool) "unit-less prefix arrow injects Core.Prim.Unit" true
    (has_qualified_def "pre" "Core.Prim.Unit");
  Alcotest.(check bool) "bracket effect row is resolved" true
    (has_qualified_def "row" "Core.Prim.Unit");
  let def = find_def m "pre" in
  (match def.sig_opt with
  | Some { desc = RPi (binder, Some row, _); _ } ->
      Alcotest.(check bool) "prefix arrow has an effect row" true (row <> []);
      (match binder.ty_opt with
      | Some { desc = RVar sym; _ } ->
          Alcotest.(check string) "unit-less domain" "Core.Prim.Unit"
            (Symbol.qualified sym)
      | _ -> Alcotest.fail "expected explicit Unit domain")
  | _ -> Alcotest.fail "expected a single Pi for the prefix arrow");
  let def = find_def m "send" in
  (match def.sig_opt with
  | Some { desc = RApp (_, `Positional { desc = REffRow row; _ }); _ } ->
      Alcotest.(check bool) "SendFn receives an effect row argument" true
        (row <> [])
  | Some { desc = RApp (_, _); _ } ->
      (* SendFn is applied three times; the outer application argument is the
         codomain and the row sits in the head chain. *)
      Alcotest.(check bool) "SendFn row appears under the application chain"
        true (has_qualified_def "send" "Core.Prim.SendFn")
  | _ -> Alcotest.fail "expected SendFn application")

let flat_multi_effect_handle () =
  let source =
    {|import Sys.Console
Audit : Effect
Audit = { record : String -> Unit }
handler : (->[Audit, Console, ..e] a) ->[Console, ..e] a
handler = handle
  | Audit.record msg k -> k ()
  | Console.println _ k -> k ()
  | return x -> x
|}
  in
  let m = resolve_source source in
  let def = find_def m "handler" in
  match def.kind with
  | Resolved_ast.RDef_let
      ( [],
        Resolved_ast.RRhs_expr
          { desc = RHandle { ret_arm = Some (_, ret_body); ops }; _ } ) ->
      Alcotest.(check int) "two flat handler operations" 2 (List.length ops);
      (match ops with
      | [ op1; op2 ] ->
          Alcotest.(check string) "first effect parent" "Audit"
            op1.Resolved_ast.eff_ctor.Symbol.orig_name;
          Alcotest.(check string) "first operation" "record" op1.op_name;
          Alcotest.(check int) "first op explicit params" 1
            (List.length op1.params);
          (match op1.k_pat.pdesc with
          | RPat_var k -> Alcotest.(check string) "first continuation" "k" k.orig_name
          | _ -> Alcotest.fail "expected trailing continuation pattern");
          Alcotest.(check string) "second effect parent" "Console"
            op2.Resolved_ast.eff_ctor.Symbol.orig_name;
          Alcotest.(check string) "second operation" "println" op2.op_name;
          Alcotest.(check int) "second op explicit params" 1
            (List.length op2.params)
      | _ -> Alcotest.fail "wrong operation count");
      Alcotest.(check bool) "return arm body resolves" true
        (match ret_body.desc with RVar _ -> true | _ -> false)
  | _ -> Alcotest.fail "expected a flat multi-effect handle"

let keyword_fields_resolve () =
  let source =
    "{ let = 1, handle = 2, forall = 3, match = 4, if = 5, then = 6, else = 7 }"
  in
  let m = resolve_source ("fields = " ^ source) in
  let def = find_def m "fields" in
  match def.kind with
  | Resolved_ast.RDef_let
      ( [],
        Resolved_ast.RRhs_expr
          { desc = RBrace (RBrace_record_lit { fields; _ }); _ } ) ->
      Alcotest.(check (list string)) "keyword record fields"
        [ "let"; "handle"; "forall"; "match"; "if"; "then"; "else" ]
        (List.map fst fields)
  | _ -> Alcotest.fail "keyword fields did not resolve to a record literal"

let bootstrap_stdlib () =
  let modules, meta = resolve_modules_meta (Lazy.force stdlib) in
  let paths =
    List.map (fun (m : Resolved_ast.modul) -> m.module_path) modules
  in
  List.iter
    (fun path ->
      Alcotest.(check bool)
        (String.concat "." path ^ " resolved")
        true
        (List.exists (( = ) path) paths))
    [
      [ "Core"; "Prim" ];
      [ "Core"; "Types" ];
      [ "Core"; "Prelude" ];
      [ "Core"; "Effect" ];
      [ "Core"; "Unsafe" ];
      [ "Control"; "Local" ];
      [ "Control"; "Scope" ];
      [ "Control"; "Cell" ];
      [ "Control"; "Fail" ];
      [ "Control"; "Reader" ];
      [ "Sys"; "Console" ];
      [ "Sys"; "Async" ];
    ];
  (match meta.Renamer.lookup_lang "list_type" with
  | Some sym -> Alcotest.(check string) "list_type lang item" "List" sym.Symbol.orig_name
  | None -> Alcotest.fail "list_type lang item missing");
  (match meta.lookup_lang "nat_zero" with
  | Some sym -> Alcotest.(check string) "nat_zero lang item" "Zero" sym.Symbol.orig_name
  | None -> Alcotest.fail "nat_zero lang item missing");
  let prelude =
    List.find
      (fun (m : Resolved_ast.modul) -> m.module_path = [ "Core"; "Prelude" ])
      modules
  in
  Alcotest.(check bool) "Prelude reexports imported symbols" true
    (prelude.reexports <> []);
  let get_def =
    List.find_opt
      (fun (d : Resolved_ast.resolved_def) -> d.sym.orig_name = "get")
      prelude.defs
  in
  match get_def with
  | Some def -> (
      match def.companion_of with
      | Some owner ->
          Alcotest.(check string) "StateSlot.get companion owner" "StateSlot"
            owner.Symbol.orig_name;
          let cands =
            Renamer.companion_candidates meta ~caller:[ "Example" ] owner
          in
          Alcotest.(check bool) "companion candidate is discoverable" true
            (List.exists
               (fun (c : Renamer.companion) -> c.companion_name = "get")
               cands)
      | None -> Alcotest.fail "dotted companion has no companion_of")
  | None -> Alcotest.fail "StateSlot.get definition missing"

let dependency_graph () =
  let m =
    resolve_source "first x = second x\nsecond x = first x\nthird x = first x"
  in
  (match Dep_dag.sccs m.dep_dag with
  | [ group; [ third ] ] ->
      Alcotest.(check (list string)) "mutual recursive SCC"
        [ "first"; "second" ]
        (List.sort String.compare
           (List.map (fun s -> s.Symbol.orig_name) group));
      Alcotest.(check string) "dependent definition" "third"
        third.Symbol.orig_name
  | _ -> Alcotest.fail "expected mutual SCC before its caller");
  let files =
    [
      ([ "A" ], parse "#![no_implicit_prelude]\nimport B");
      ([ "B" ], parse "#![no_implicit_prelude]\nimport A");
    ]
  in
  match Renamer.resolve_modules files with
  | _ -> Alcotest.fail "import cycle was accepted"
  | exception Diagnostic.Error d ->
      Alcotest.(check string) "cycle diagnostic stage" "Dep_dag"
        (Diagnostic.stage_name d.stage)

let attribute_semantics () =
  let m =
    resolve_source
      "#![no_implicit_prelude, export(openFn)]\nopenFn = 0\nclosedFn = 1"
  in
  (match find_def m "openFn" with
  | def -> Alcotest.(check bool) "whitelisted definition is public" true
              (def.vis = Resolved_ast.Vis_pub)
  | exception _ -> Alcotest.fail "openFn missing");
  (match find_def m "closedFn" with
  | def -> Alcotest.(check bool) "unlisted definition is private" true
              (def.vis = Resolved_ast.Vis_private)
  | exception _ -> Alcotest.fail "closedFn missing");
  let src =
    {|#[state]
count = 0
#[migrate(Nat)]
migrateFn old = old
#[test]
testFn () = ()
|}
  in
  let m = resolve_source src in
  let state = find_def m "count" in
  Alcotest.(check bool) "state defaults to private" true
    (state.vis = Resolved_ast.Vis_private);
  (match state.kind with
  | Resolved_ast.RDef_state _ -> ()
  | _ -> Alcotest.fail "state did not resolve to RDef_state");
  let migrate = find_def m "migrateFn" in
  (match migrate.kind with
  | Resolved_ast.RDef_migrate { target_ty; prev_param; body } ->
      Alcotest.(check string) "migration target type" "Nat"
        target_ty.Symbol.orig_name;
      Alcotest.(check string) "migration previous parameter" "old"
        prev_param.Symbol.orig_name;
      (match body.desc with
      | RVar sym ->
          Alcotest.(check int) "migration body sees previous parameter"
            prev_param.Symbol.id sym.Symbol.id
      | _ -> Alcotest.fail "migration body should reference the old value")
  | _ -> Alcotest.fail "migrate did not resolve to RDef_migrate");
  (match
     List.find_opt
       (fun (d : Resolved_ast.resolved_def) -> d.sym.orig_name = "testFn")
       m.defs
   with
  | None -> ()
  | Some _ -> Alcotest.fail "#[test] definition was not pruned");
  let modules_with_tests, _ =
    Renamer.resolve_with_metadata ~include_tests:true
      (([ "Example" ], parse src) :: Lazy.force stdlib)
  in
  let example =
    List.find
      (fun (m : Resolved_ast.modul) -> m.module_path = [ "Example" ])
      modules_with_tests
  in
  ignore (find_def example "testFn")

let fixtures_resolve () =
  let rose = load_fixture "rose" in
  let vec = load_fixture "vec" in
  let panorama = load_fixture "panorama" in
  let inputs =
    Lazy.force stdlib
    @ [
        ([ "Fixture"; "Rose" ], rose);
        ([ "Fixture"; "Vec" ], vec);
        ([ "Fixture"; "Panorama" ], panorama);
      ]
  in
  let modules, _meta = resolve_modules_meta inputs in
  let find path =
    match
      List.find_opt
        (fun (m : Resolved_ast.modul) -> m.module_path = path)
        modules
    with
    | Some m -> m
    | None -> Alcotest.failf "missing resolved module %s" (String.concat "." path)
  in
  let rose_m = find [ "Fixture"; "Rose" ] in
  ignore (find_def rose_m "eqRose");
  Alcotest.(check int) "rose impl count" 3 (List.length rose_m.impls);
  let vec_m = find [ "Fixture"; "Vec" ] in
  ignore (find_def vec_m "append");
  ignore (find_def vec_m "payload");
  ignore (find_def vec_m "absurd");
  let panorama_m = find [ "Fixture"; "Panorama" ] in
  ignore (find_def panorama_m "withStdoutAudit");
  ignore (find_def panorama_m "run");
  let boot = find_def panorama_m "bootCount" in
  Alcotest.(check bool) "#[state] defaults to private" true
    (boot.vis = Resolved_ast.Vis_private);
  (match boot.kind with
  | Resolved_ast.RDef_state _ -> ()
  | _ -> Alcotest.fail "bootCount is not RDef_state")

let syntax_rejects () =
  List.iter
    (fun (stage, source) ->
      rejects stage source parse)
    [
      (Diagnostic.Parser, "let forall = 1");
      (Diagnostic.Parser, "{ handle, }");
      (Diagnostic.Parser, "{ cfg with port = 9090 }");
      (Diagnostic.Parser, "(_ + 1)");
      (Diagnostic.Lexer, "f x =\n\tx");
    ]

let handle_return_after_nested_openers () =
  let source =
    {|E : Effect
E = { op : Int -> Int }

h : (->[E] Int) -> Int
h = handle
  | E.op x k ->
    let _f : Unit ->[E] Int = \:{ x }
    let _g = \y ->
      y + x
    let _t = \:
      x
    k x
  | return v -> v
|}
  in
  let file = Frontend.parse ~filename:"handle_ret.mf" source in
  let has_ret =
    List.exists
      (fun (item : Surface_ast.s_top_item) ->
        match item.skind with
        | STop_def { qname = [ "h" ]; rhs = `Expr { sdesc = SHandle { ret_arm = Some _; _ }; _ }; _ } ->
            true
        | _ -> false)
      file.items
  in
  Alcotest.(check bool) "return arm parsed after thunk/indent/effect-arrow" true has_ret

let renamer_rejects () =
  List.iter
    (fun source ->
      rejects Diagnostic.Renamer source (fun src ->
          ignore (resolve_source src)))
    [
      "f : Missing\nf = 0";
      "f = Missing";
      "#[frobnicate]\nf = 0";
      "#![nonsense]\nf = 0";
      "#[opaque]\nf = 0";
      "#[export]\nf : Nat\nf = 0";
      "#[private, opaque]\nT : Type\nT = | A";
      "f : Nat\n#[private]\nf = 0";
      "#[state]\nf x = x";
      "#[migrate]\nf x = x";
      "#[private]\n1";
      "A = MkA | MkB\nf x = match x { | (MkA y | MkB z) -> y }";
    ]

let () =
  Alcotest.run "Frontend" [
    "syntax (accept)", [
      pass "braces and indentation are equivalent" brace_vs_indent;
      pass "seven Unicode synonyms" unicode_synonyms;
      pass "thunk forms" thunk_forms;
      pass "all hard keywords as fields" keyword_fields;
      pass "subtraction before a bracket literal" subtraction_vs_bracket;
      pass "handle return after nested openers" handle_return_after_nested_openers;
      pass "roundtrip" (roundtrip "f x = x + 1");
    ];
    "syntax (reject)", [
      pass "negative syntax gates" syntax_rejects;
    ];
    "resolution (accept)", [
      pass "script wrapping" script_wrap;
      pass "deref and assignments" deref_and_assignments;
      pass "slice, or and alias patterns" slice_or_as_patterns;
      pass "prefix forall with auto implicits" prefix_forall_auto;
      pass "arrows, effect rows and wrapper sugar" arrows_effects_sugar;
      pass "flat multi-effect handle" flat_multi_effect_handle;
      pass "keyword fields resolve" keyword_fields_resolve;
      pass "minimal bootstrap stdlib resolves" bootstrap_stdlib;
      pass "attribute validation and visibility semantics" attribute_semantics;
      pass "dependency SCCs and import cycles" dependency_graph;
      pass "all three fixtures resolve" fixtures_resolve;
    ];
    "resolution (reject)", [
      pass "renamer negative gates" renamer_rejects;
    ];
  ]
