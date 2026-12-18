%{
open Surface_ast

let expr desc span = { sdesc = desc; sspan = span }
let pat desc span = { spdesc = desc; spspan = span }

let attr name args span = { attr_name = name; attr_args = args; attr_span = span }

let nat text = Literal.LNat (Z.of_string text)
let float_literal text = Literal.LFloat (float_of_string text)

let inferred_named_name e =
  match e.sdesc with
  | SIdent (`Lower n) | SIdent (`Upper n) -> n
  | SDot (_, `Field n) | SDot (_, `Upper n) -> n
  | SProjChain fields -> (
      match List.rev fields with
      | `Field n :: _ -> n
      | `Idx i :: _ -> string_of_int i
      | [] -> "")
  | _ -> ""

let rec field_path e =
  match e.sdesc with
  | SIdent (`Lower n) | SIdent (`Upper n) -> [ n ]
  | SDot (base, `Field n) | SDot (base, `Upper n) -> field_path base @ [ n ]
  | SDot (base, `Idx i) -> field_path base @ [ string_of_int i ]
  | SProjChain fields ->
      List.map (function `Field n -> n | `Idx i -> string_of_int i) fields
  | _ ->
      Diagnostic.raise_error Diagnostic.Parser e.sspan
        "expected a field path on the left of '='"

let qname_of_dotted head tail last =
  let rest = match last with None -> [] | Some name -> [ name ] in
  (head :: tail) @ rest

type pat_field =
  | Pfield of string * s_pat option
  | Prest
%}

%token <string> LIDENT UIDENT HOLE INT FLOAT STRING
%token <Uchar.t> CHAR
%token <string> LET_OP AND_OP
%token <string * string> QUASI_RAW
%token <string> DOT_LIDENT DOT_UIDENT
%token <int> DOT_INT

/* 11 Global Hard Reserved Keywords (`∀` lexes as `FORALL`) */
%token IMPORT EXTERN IMPL LET REC IF THEN ELSE MATCH HANDLE FORALL

/* 2 Contextual Soft Keywords (emitted by lexical post-pass only in local context) */
%token KW_AS
%token KW_RETURN

/* Top-Level & Layout Virtual Tokens */
%token TOP_SEP DECL_SIG DECL_DEF
%token INDENT_LBRACE INDENT_PIPE_OPEN INDENT_SEMI INDENT_RBRACE
%token BRACE_PIPE ARROW_INDENT THUNK_INDENT FORALL_DOT

/* Punctuation & Special Delimiters */
%token HASH_LBRACK HASH_BANG_LBRACK AT AT_LBRACE DOT_LBRACE
%token ARROW_LBRACK TILDE_LBRACK
%token BACKSLASH THUNK_LBRACE THUNK_OPEN
%token CODE_QUOTE_OPEN CODE_QUOTE_CLOSE SPLICE_OPEN
%token <string> QQ_OPEN_INTERP
%token QQ_CLOSE
%token LPAREN RPAREN LBRACE RBRACE LBRACK RBRACK
%token COLON COMMA SEMI EQ ARROW TILDE_ARROW FAT_ARROW PIPE DOTDOT UNDERSCORE ZERO_KW

/* Tight unary prefix dereference */
%token PREFIX_STAR

/* Non-associative assignment & compound assignment operators */
%token OP_ASSIGN OP_ADD_ASSIGN OP_SUB_ASSIGN OP_MUL_ASSIGN OP_CONCAT_ASSIGN

/* Predefined & Reserved Operator Table by Precedence Tier */
%token OP_DOLLAR OP_PIPE_L
%token OP_BIND_L OP_KLEISLI_L
%token OP_PIPE OP_BIND_R OP_KLEISLI_R
%token OP_IMPLIES OP_LENS_SET OP_LENS_OVER
%token OP_IFF
%token OP_OR
%token OP_AND
%token OP_EQ OP_NE OP_LT OP_LE OP_GT OP_GE OP_PROP_EQ
%token OP_DOT_EQ OP_DOT_NE OP_DOT_LT OP_DOT_LE OP_DOT_GT OP_DOT_GE
%token OP_COALESCE
%token OP_ALT
%token OP_FMAP OP_FMAP_FLIP OP_AP OP_AP_L OP_AP_R OP_FMAP_L OP_FMAP_R
%token OP_CONS OP_CONCAT OP_DIAMOND OP_SPACE_CONCAT
%token OP_RANGE_LT OP_RANGE_EQ
%token OP_BIT_OR
%token OP_BIT_XOR
%token OP_BIT_AND
%token OP_SHL OP_ASR OP_LSR
%token OP_ADD OP_SUB OP_DOT_ADD OP_DOT_SUB
%token OP_MUL OP_DIV OP_REM OP_DOT_MUL OP_DOT_DIV OP_DOT_REM
%token OP_MATMUL OP_SCALE_L OP_SCALE_R OP_DIV_SCALE OP_CROSS
%token OP_NOT OP_BIT_NOT
%token OP_POW OP_DOT_POW
%token OP_LENS_GET OP_PRISM_GET
%token OP_COMPOSE

%start <Surface_ast.file> file
%token EOF

%%

/* ========================================================================= */
/* Module & Script Top-Level Items                                           */
/* ========================================================================= */

file:
  | list(TOP_SEP) list(terminated(file_attr, list(TOP_SEP))) top_items EOF
      {
        {
          module_path_hint = [];
          file_attrs = List.concat $2;
          items = $3;
        }
      }
;

file_attr:
  | HASH_BANG_LBRACK separated_nonempty_list(COMMA, attr_item) RBRACK { $2 }
;

top_items:
  | /* empty */ { [] }
  | top_item { [ $1 ] }
  | top_item nonempty_list(TOP_SEP) top_items { $1 :: $3 }
;

top_item:
  | list(terminated(attr, list(TOP_SEP))) top_item_core
      {
        {
          sattrs = List.concat $1;
          skind = $2;
          sspan = Span.make $startpos $endpos;
        }
      }
;

top_item_core:
  | plain_import
      {
        let path, alias, items = $1 in
        STop_import { path; alias; items }
      }
  | EXTERN extern_body
      {
        let name, params, ty, target = $2 in
        STop_extern { name; params; ty; target }
      }
  | IMPL arrow_expr EQ impl_body { STop_impl ($2, $4) }
  | DECL_SIG sig_head COLON expr { STop_sig { qname = $2; ty = $4 } }
  | DECL_DEF def_body { $2 }
  | stmt_item { STop_stmt $1 }
;

plain_import:
  | IMPORT mod_path option(preceded(KW_AS, UIDENT)) option(delimited(DOT_LBRACE, import_items, RBRACE))
      { ($2, $3, $4) }
;

attr:
  | HASH_LBRACK separated_nonempty_list(COMMA, attr_item) RBRACK { $2 }
;

attr_item:
  | LIDENT option(delimited(LPAREN, separated_list(COMMA, expr), RPAREN))
      {
        attr $1 (Option.value ~default:[] $2) (Span.make $startpos $endpos)
      }
  | UIDENT option(delimited(LPAREN, separated_list(COMMA, expr), RPAREN))
      {
        attr $1 (Option.value ~default:[] $2) (Span.make $startpos $endpos)
      }
;

mod_path:
  | UIDENT list(DOT_UIDENT) { $1 :: $2 }
;

import_items:
  | separated_trailing_comma(import_item) { $1 }
;

import_item:
  | LIDENT { $1 }
  | UIDENT { $1 }
  | LPAREN op_name RPAREN { $2 }
;

op_name:
  | OP_ASSIGN { ":=" }
  | OP_ADD_ASSIGN { "+=" }
  | OP_SUB_ASSIGN { "-=" }
  | OP_MUL_ASSIGN { "*=" }
  | OP_CONCAT_ASSIGN { "++=" }
  | OP_DOLLAR { "$" }
  | OP_PIPE_L { "<|" }
  | OP_BIND_L { "=<<" }
  | OP_KLEISLI_L { "<=<" }
  | OP_IMPLIES { "==>" }
  | OP_LENS_SET { ".~" }
  | OP_LENS_OVER { "%~" }
  | OP_PIPE { "|>" }
  | OP_BIND_R { ">>=" }
  | OP_KLEISLI_R { ">=>" }
  | OP_ALT { "<|>" }
  | OP_COALESCE { "??" }
  | OP_IFF { "<->" }
  | OP_OR { "||" }
  | OP_AND { "&&" }
  | OP_EQ { "==" }
  | OP_NE { "!=" }
  | OP_LT { "<" }
  | OP_LE { "<=" }
  | OP_GT { ">" }
  | OP_GE { ">=" }
  | OP_PROP_EQ { "===" }
  | OP_DOT_EQ { ".==" }
  | OP_DOT_NE { ".!=" }
  | OP_DOT_LT { ".<" }
  | OP_DOT_LE { ".<=" }
  | OP_DOT_GT { ".>" }
  | OP_DOT_GE { ".>=" }
  | OP_CONS { "::" }
  | OP_CONCAT { "++" }
  | OP_DIAMOND { "<>" }
  | OP_SPACE_CONCAT { "<+>" }
  | OP_FMAP { "<$>" }
  | OP_FMAP_FLIP { "<&>" }
  | OP_AP { "<*>" }
  | OP_AP_L { "<*" }
  | OP_AP_R { "*>" }
  | OP_FMAP_L { "<$" }
  | OP_FMAP_R { "$>" }
  | OP_RANGE_LT { "..<" }
  | OP_RANGE_EQ { "..=" }
  | OP_BIT_OR { ".|." }
  | OP_BIT_XOR { ".^." }
  | OP_BIT_AND { ".&." }
  | OP_SHL { "<<" }
  | OP_ASR { ">>" }
  | OP_LSR { ">>>" }
  | OP_ADD { "+" }
  | OP_SUB { "-" }
  | OP_DOT_ADD { ".+" }
  | OP_DOT_SUB { ".-" }
  | OP_MUL { "*" }
  | OP_DIV { "/" }
  | OP_REM { "%" }
  | OP_DOT_MUL { ".*" }
  | OP_DOT_DIV { "./" }
  | OP_DOT_REM { ".%" }
  | OP_MATMUL { "*@" }
  | OP_SCALE_L { "*^" }
  | OP_SCALE_R { "^*" }
  | OP_DIV_SCALE { "/^" }
  | OP_CROSS { "><" }
  | OP_NOT { "!" }
  | OP_BIT_NOT { "~" }
  | OP_POW { "**" }
  | OP_DOT_POW { ".**" }
  | OP_LENS_GET { "^." }
  | OP_PRISM_GET { "^?" }
  | OP_COMPOSE { "." }
  | LET_OP { $1 }
  | AND_OP { $1 }
;

val_name_lower:
  | LIDENT { $1 }
  | LPAREN op_name RPAREN { $2 }
;

sig_head:
  | val_name_lower { [ $1 ] }
  | UIDENT list(DOT_UIDENT) option(DOT_LIDENT)
      { qname_of_dotted $1 $2 $3 }
;

extern_body:
  | val_name_lower option(preceded(COLON, arrow_expr)) EQ QUASI_RAW
      { ($1, [], $2, snd $4) }
  | UIDENT list(LIDENT) option(preceded(COLON, arrow_expr)) EQ QUASI_RAW
      { ($1, $2, $3, snd $5) }
;

def_body:
  | val_name_lower COLON arrow_expr EQ expr
      {
        STop_def
          {
            qname = [ $1 ];
            params = [];
            guard = None;
            ty = Some $3;
            rhs = `Expr $5;
          }
      }
  | val_name_lower EQ expr
      {
        STop_def
          { qname = [ $1 ]; params = []; guard = None; ty = None; rhs = `Expr $3 }
      }
  | val_name_lower nonempty_list(fn_param) option(preceded(IF, bin_tier1)) EQ expr
      {
        STop_def
          {
            qname = [ $1 ];
            params = $2;
            guard = $3;
            ty = None;
            rhs = `Expr $5;
          }
      }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT COLON arrow_expr EQ expr
      {
        STop_def
          {
            qname = qname_of_dotted $1 $2 (Some $3);
            params = [];
            guard = None;
            ty = Some $5;
            rhs = `Expr $7;
          }
      }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT EQ expr
      {
        STop_def
          {
            qname = qname_of_dotted $1 $2 (Some $3);
            params = [];
            guard = None;
            ty = None;
            rhs = `Expr $5;
          }
      }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT nonempty_list(fn_param) option(preceded(IF, bin_tier1)) EQ expr
      {
        STop_def
          {
            qname = qname_of_dotted $1 $2 (Some $3);
            params = $4;
            guard = $5;
            ty = None;
            rhs = `Expr $7;
          }
      }
  | UIDENT list(DOT_UIDENT) list(LIDENT) option(preceded(COLON, arrow_expr)) EQ upper_rhs
      {
        let param_span = Span.make $startpos($3) $endpos($3) in
        let params = List.map (fun name -> pat (SPVar name) param_span) $3 in
        STop_def
          {
            qname = $1 :: $2;
            params;
            guard = None;
            ty = $4;
            rhs = $6;
          }
      }
;

upper_rhs:
  | enum_only_rhs { `Enum $1 }
  | INDENT_PIPE_OPEN PIPE separated_nonempty_list(PIPE, enum_ctor) INDENT_RBRACE
      { `Enum $3 }
  | INDENT_LBRACE enum_only_rhs INDENT_RBRACE { `Enum $2 }
  | expr { `Expr $1 }
;

enum_only_rhs:
  | PIPE separated_nonempty_list(PIPE, enum_ctor) { $2 }
  | enum_ctor PIPE separated_nonempty_list(PIPE, enum_ctor) { $1 :: $3 }
;

enum_ctor:
  | nonempty_list(attr) app_expr option(preceded(COLON, arrow_expr))
      {
        {
          sctor_attrs = List.concat $1;
          shead = $2;
          sret = $3;
          sctor_span = Span.make $startpos $endpos;
        }
      }
  | app_expr option(preceded(COLON, arrow_expr))
      {
        {
          sctor_attrs = [];
          shead = $1;
          sret = $2;
          sctor_span = Span.make $startpos $endpos;
        }
      }
;

impl_body:
  | LBRACE separated_trailing_any_sep(member_impl) RBRACE { $2 }
  | INDENT_LBRACE separated_trailing_any_sep(member_impl) INDENT_RBRACE { $2 }
;

member_impl:
  | val_name_lower list(fn_param) option(preceded(IF, bin_tier1)) EQ expr
      { ($1, $2, $3, $5, Span.make $startpos $endpos) }
;

/* ========================================================================= */
/* Block Statements & Expressions                                            */
/* ========================================================================= */

block_seq:
  | stmt_item { [ $1 ] }
  | stmt_item block_sep block_seq { $1 :: $3 }
;

block_sep:
  | SEMI { () }
  | INDENT_SEMI { () }
;

stmt_item:
  | non_expr_stmt { $1 }
  | expr { SStmt_expr $1 }
;

non_expr_stmt:
  | LET REC val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr
      {
        SStmt_let
          {
            is_rec = true;
            lhs = SLhs_fun ($3, $4);
            ty = $5;
            rhs = $7;
            span = Span.make $startpos $endpos;
          }
      }
  | LET val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr
      {
        SStmt_let
          {
            is_rec = false;
            lhs = SLhs_fun ($2, $3);
            ty = $4;
            rhs = $6;
            span = Span.make $startpos $endpos;
          }
      }
  | LET pat option(preceded(COLON, arrow_expr)) EQ expr
      {
        SStmt_let
          {
            is_rec = false;
            lhs = SLhs_pat $2;
            ty = $3;
            rhs = $5;
            span = Span.make $startpos $endpos;
          }
      }
  | LET_OP pat EQ expr list(and_binding)
      {
        SStmt_let_op
          {
            op = $1;
            pat = $2;
            rhs = $4;
            ands = $5;
            span = Span.make $startpos $endpos;
          }
      }
;

and_binding:
  | AND_OP pat EQ expr { ($1, $2, $4) }
;

expr:
  | matched_expr { $1 }
  | unmatched_expr { $1 }
;

assign_op:
  | OP_ASSIGN { ":=" }
  | OP_ADD_ASSIGN { "+=" }
  | OP_SUB_ASSIGN { "-=" }
  | OP_MUL_ASSIGN { "*=" }
  | OP_CONCAT_ASSIGN { "++=" }
;

matched_expr:
  | pipe_expr assign_op non_assign_matched
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | non_assign_matched { $1 }
;

non_assign_matched:
  | IF expr THEN matched_expr ELSE matched_expr
      { expr (SIf ($2, $4, Some $6)) (Span.make $startpos $endpos) }
  | open_fn_expr(matched_expr) { $1 }
  | arrow_expr { $1 }
;

unmatched_expr:
  | pipe_expr assign_op non_assign_unmatched
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | non_assign_unmatched { $1 }
;

non_assign_unmatched:
  | IF expr THEN expr
      { expr (SIf ($2, $4, None)) (Span.make $startpos $endpos) }
  | IF expr THEN matched_expr ELSE unmatched_expr
      { expr (SIf ($2, $4, Some $6)) (Span.make $startpos $endpos) }
  | open_fn_expr(unmatched_expr) { $1 }
;

open_fn_expr(E):
  | open_fn(E) { $1 }
  | app_expr open_fn(E)
      { expr (SApp ($1, `Pos $2)) (Span.make $startpos $endpos) }
  | pipe_expr pipe_l_op open_fn(E)
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | pipe_expr pipe_l_op app_expr open_fn(E)
      {
        let app = expr (SApp ($3, `Pos $4)) (Span.make $startpos($3) $endpos($4)) in
        expr (SInfix ($2, $1, app)) (Span.make $startpos $endpos)
      }
  | pipe_expr low_r_op open_fn_expr(E)
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
;

open_fn(E):
  | BACKSLASH nonempty_list(fn_param) ARROW E
      { expr (SFn ($2, $4)) (Span.make $startpos $endpos) }
  | THUNK_OPEN E
      { expr (SThunk $2) (Span.make $startpos $endpos) }
;

closed_indent_fn:
  | BACKSLASH nonempty_list(fn_param) ARROW_INDENT block_seq INDENT_RBRACE
      {
        let body = expr (SBlock $4) (Span.make $startpos($4) $endpos($4)) in
        expr (SFn ($2, body)) (Span.make $startpos $endpos)
      }
;

arrow_expr:
  | FORALL nonempty_list(forall_binder) FORALL_DOT arrow_expr
      { expr (SForall ($2, $4)) (Span.make $startpos $endpos) }
  | bin_tier1 ARROW arrow_expr
      { expr (SArrow (SArr_pure, Some $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier1 TILDE_ARROW arrow_expr
      { expr (SArrow (SArr_div, Some $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier1 FAT_ARROW arrow_expr
      { expr (SArrow (SArr_constraint, Some $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier1 ARROW_LBRACK eff_row RBRACK arrow_expr
      { expr (SArrow (SArr_eff $3, Some $1, $5)) (Span.make $startpos $endpos) }
  | bin_tier1 TILDE_LBRACK eff_row RBRACK arrow_expr
      { expr (SArrow (SArr_eff_div $3, Some $1, $5)) (Span.make $startpos $endpos) }
  | ARROW arrow_expr
      { expr (SArrow (SArr_pure, None, $2)) (Span.make $startpos $endpos) }
  | TILDE_ARROW arrow_expr
      { expr (SArrow (SArr_div, None, $2)) (Span.make $startpos $endpos) }
  | ARROW_LBRACK eff_row RBRACK arrow_expr
      { expr (SArrow (SArr_eff $2, None, $4)) (Span.make $startpos $endpos) }
  | TILDE_LBRACK eff_row RBRACK arrow_expr
      { expr (SArrow (SArr_eff_div $2, None, $4)) (Span.make $startpos $endpos) }
  | bin_tier1 { $1 }
;

forall_binder:
  | LIDENT { ([ $1 ], None, Span.make $startpos $endpos) }
  | LPAREN nonempty_list(LIDENT) COLON expr RPAREN
      { ($2, Some $4, Span.make $startpos $endpos) }
;

eff_row:
  | separated_trailing_comma(eff_row_item) { $1 }
;

eff_row_item:
  | DOTDOT bin_tier1 { SEff_spread $2 }
  | bin_tier1 { SEff_item $1 }
;

low_r_op:
  | OP_DOLLAR { "$" }
  | OP_PIPE_L { "<|" }
  | OP_BIND_L { "=<<" }
  | OP_KLEISLI_L { "<=<" }
;

bin_tier1:
  | pipe_expr low_r_op bin_tier1
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | pipe_expr { $1 }
;

pipe_l_op:
  | OP_PIPE { "|>" }
  | OP_BIND_R { ">>=" }
  | OP_KLEISLI_R { ">=>" }
;

pipe_expr:
  | pipe_expr pipe_l_op lens_upd_expr
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | lens_upd_expr { $1 }
;

lens_upd_op:
  | OP_IMPLIES { "==>" }
  | OP_LENS_SET { ".~" }
  | OP_LENS_OVER { "%~" }
;

lens_upd_expr:
  | iff_expr lens_upd_op lens_upd_expr
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | iff_expr { $1 }
;

iff_expr:
  | bin_tier3 OP_IFF iff_expr
      { expr (SInfix ("<->", $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier3 { $1 }
;

bin_tier3:
  | and_expr OP_OR bin_tier3
      { expr (SInfix ("||", $1, $3)) (Span.make $startpos $endpos) }
  | and_expr { $1 }
;

and_expr:
  | bin_tier4 OP_AND and_expr
      { expr (SInfix ("&&", $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier4 { $1 }
;

bin_tier4:
  | coalesce_expr cmp_op coalesce_expr
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | coalesce_expr { $1 }
;

cmp_op:
  | OP_EQ { "==" }
  | OP_NE { "!=" }
  | OP_LT { "<" }
  | OP_LE { "<=" }
  | OP_GT { ">" }
  | OP_GE { ">=" }
  | OP_PROP_EQ { "===" }
  | OP_DOT_EQ { ".==" }
  | OP_DOT_NE { ".!=" }
  | OP_DOT_LT { ".<" }
  | OP_DOT_LE { ".<=" }
  | OP_DOT_GT { ".>" }
  | OP_DOT_GE { ".>=" }
;

coalesce_expr:
  | alt_expr OP_COALESCE coalesce_expr
      { expr (SInfix ("??", $1, $3)) (Span.make $startpos $endpos) }
  | alt_expr { $1 }
;

alt_expr:
  | fapp_expr OP_ALT alt_expr
      { expr (SInfix ("<|>", $1, $3)) (Span.make $startpos $endpos) }
  | fapp_expr { $1 }
;

fapp_expr:
  | fapp_expr fapp_op bin_tier5
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier5 { $1 }
;

fapp_op:
  | OP_FMAP { "<$>" }
  | OP_FMAP_FLIP { "<&>" }
  | OP_AP { "<*>" }
  | OP_AP_L { "<*" }
  | OP_AP_R { "*>" }
  | OP_FMAP_L { "<$" }
  | OP_FMAP_R { "$>" }
;

concat_op:
  | OP_CONS { "::" }
  | OP_CONCAT { "++" }
  | OP_DIAMOND { "<>" }
  | OP_SPACE_CONCAT { "<+>" }
;

bin_tier5:
  | range_expr concat_op bin_tier5
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | range_expr { $1 }
;

range_op:
  | OP_RANGE_LT { "..<" }
  | OP_RANGE_EQ { "..=" }
;

range_expr:
  | bitor_expr range_op bitor_expr
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | bitor_expr { $1 }
;

bitor_expr:
  | bitor_expr OP_BIT_OR bitxor_expr
      { expr (SInfix (".|.", $1, $3)) (Span.make $startpos $endpos) }
  | bitxor_expr { $1 }
;

bitxor_expr:
  | bitxor_expr OP_BIT_XOR bitand_expr
      { expr (SInfix (".^.", $1, $3)) (Span.make $startpos $endpos) }
  | bitand_expr { $1 }
;

bitand_expr:
  | bitand_expr OP_BIT_AND shift_expr
      { expr (SInfix (".&.", $1, $3)) (Span.make $startpos $endpos) }
  | shift_expr { $1 }
;

shift_op:
  | OP_SHL { "<<" }
  | OP_ASR { ">>" }
  | OP_LSR { ">>>" }
;

shift_expr:
  | shift_expr shift_op bin_tier6
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier6 { $1 }
;

add_op:
  | OP_ADD { "+" }
  | OP_SUB { "-" }
  | OP_DOT_ADD { ".+" }
  | OP_DOT_SUB { ".-" }
;

bin_tier6:
  | bin_tier6 add_op bin_tier7
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | bin_tier7 { $1 }
;

mul_op:
  | OP_MUL { "*" }
  | OP_DIV { "/" }
  | OP_REM { "%" }
  | OP_DOT_MUL { ".*" }
  | OP_DOT_DIV { "./" }
  | OP_DOT_REM { ".%" }
  | OP_MATMUL { "*@" }
  | OP_SCALE_L { "*^" }
  | OP_SCALE_R { "^*" }
  | OP_DIV_SCALE { "/^" }
  | OP_CROSS { "><" }
;

bin_tier7:
  | bin_tier7 mul_op unary_expr
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | unary_expr { $1 }
;

unary_expr:
  | OP_SUB unary_expr
      { expr (SUnaryNeg $2) (Span.make $startpos $endpos) }
  | OP_NOT unary_expr
      { expr (SUnaryNot $2) (Span.make $startpos $endpos) }
  | OP_BIT_NOT unary_expr
      { expr (SUnaryBitNot $2) (Span.make $startpos $endpos) }
  | pow_expr { $1 }
;

pow_expr:
  | optic_expr OP_POW unary_expr
      { expr (SInfix ("**", $1, $3)) (Span.make $startpos $endpos) }
  | optic_expr OP_DOT_POW unary_expr
      { expr (SInfix (".**", $1, $3)) (Span.make $startpos $endpos) }
  | optic_expr { $1 }
;

optic_op:
  | OP_LENS_GET { "^." }
  | OP_PRISM_GET { "^?" }
;

optic_expr:
  | optic_expr optic_op compose_expr
      { expr (SInfix ($2, $1, $3)) (Span.make $startpos $endpos) }
  | compose_expr { $1 }
;

compose_expr:
  | call_expr OP_COMPOSE compose_expr
      { expr (SInfix (".", $1, $3)) (Span.make $startpos $endpos) }
  | call_expr { $1 }
;

call_expr:
  | app_expr { $1 }
  | app_expr closed_indent_fn
      { expr (SApp ($1, `Pos $2)) (Span.make $startpos $endpos) }
  | closed_indent_fn { $1 }
  | MATCH separated_nonempty_list(COMMA, arrow_expr) match_arms
      { expr (SMatch ($2, $3)) (Span.make $startpos $endpos) }
;

app_expr:
  | app_expr call_arg
      { expr (SApp ($1, $2)) (Span.make $startpos $endpos) }
  | deref_expr { $1 }
;

call_arg:
  | deref_expr { `Pos $1 }
  | AT postfix_expr { `Type $2 }
  | AT_LBRACE separated_trailing_comma(named_inst) RBRACE { `Named $2 }
;

named_inst:
  | field_ident EQ expr { ($1, $3) }
  | expr { (inferred_named_name $1, $1) }
;

deref_expr:
  | PREFIX_STAR deref_expr
      { expr (SUnaryDeref $2) (Span.make $startpos $endpos) }
  | postfix_expr { $1 }
;

postfix_expr:
  | postfix_expr DOT_LIDENT
      {
        match $1.sdesc with
        | SProjChain fields ->
            expr (SProjChain (fields @ [ `Field $2 ])) (Span.make $startpos $endpos)
        | _ -> expr (SDot ($1, `Field $2)) (Span.make $startpos $endpos)
      }
  | postfix_expr DOT_UIDENT
      {
        match $1.sdesc with
        | SProjChain fields ->
            expr (SProjChain (fields @ [ `Field $2 ])) (Span.make $startpos $endpos)
        | _ -> expr (SDot ($1, `Upper $2)) (Span.make $startpos $endpos)
      }
  | postfix_expr DOT_INT
      {
        match $1.sdesc with
        | SProjChain fields ->
            expr (SProjChain (fields @ [ `Idx $2 ])) (Span.make $startpos $endpos)
        | _ -> expr (SDot ($1, `Idx $2)) (Span.make $startpos $endpos)
      }
  | UNDERSCORE DOT_LIDENT
      { expr (SProjChain [ `Field $2 ]) (Span.make $startpos $endpos) }
  | UNDERSCORE DOT_INT
      { expr (SProjChain [ `Idx $2 ]) (Span.make $startpos $endpos) }
  | atom_expr { $1 }
;

atom_expr:
  | LIDENT { expr (SIdent (`Lower $1)) (Span.make $startpos $endpos) }
  | UIDENT { expr (SIdent (`Upper $1)) (Span.make $startpos $endpos) }
  | HOLE
      {
        expr
          (SHole (if $1 = "" then None else Some $1))
          (Span.make $startpos $endpos)
      }
  | INT { expr (SLit (nat $1)) (Span.make $startpos $endpos) }
  | FLOAT { expr (SLit (float_literal $1)) (Span.make $startpos $endpos) }
  | CHAR { expr (SLit (Literal.LChar $1)) (Span.make $startpos $endpos) }
  | STRING { expr (SLit (Literal.LString $1)) (Span.make $startpos $endpos) }
  | QUASI_RAW
      {
        let tag, content = $1 in
        expr (SQuasiRaw (tag, content)) (Span.make $startpos $endpos)
      }
  | LPAREN RPAREN
      { expr (SLit Literal.LUnit) (Span.make $startpos $endpos) }
  | LPAREN op_name RPAREN
      { expr (SIdent (`Lower $2)) (Span.make $startpos $endpos) }
  | LPAREN block_seq RPAREN
      { expr (SBlock $2) (Span.make $startpos $endpos) }
  | LPAREN expr COLON expr RPAREN
      { expr (SAscribe ($2, $4)) (Span.make $startpos $endpos) }
  | LPAREN ZERO_KW LIDENT COLON expr RPAREN
      { expr (SZeroBinder ($3, $5)) (Span.make $startpos $endpos) }
  | LPAREN expr COMMA separated_nonempty_list(COMMA, expr) RPAREN
      { expr (STuple ($2 :: $4)) (Span.make $startpos $endpos) }
  | LBRACK separated_trailing_comma(bracket_item) RBRACK
      { expr (SBracket $2) (Span.make $startpos $endpos) }
  | LBRACE brace_contents RBRACE
      { { $2 with sspan = Span.make $startpos $endpos } }
  | INDENT_LBRACE block_seq INDENT_RBRACE
      { expr (SBlock $2) (Span.make $startpos $endpos) }
  | THUNK_LBRACE brace_contents RBRACE
      {
        let body = { $2 with sspan = Span.make $startpos($2) $endpos($2) } in
        expr (SThunk body) (Span.make $startpos $endpos)
      }
  | THUNK_INDENT block_seq INDENT_RBRACE
      {
        let body = expr (SBlock $2) (Span.make $startpos($2) $endpos($2)) in
        expr (SThunk body) (Span.make $startpos $endpos)
      }
  | BACKSLASH pipe_arms
      { expr (SFnMatch $2) (Span.make $startpos $endpos) }
  | HANDLE handle_arms
      {
        let ret_arm, ops = $2 in
        expr (SHandle { ret_arm; ops }) (Span.make $startpos $endpos)
      }
  | CODE_QUOTE_OPEN expr CODE_QUOTE_CLOSE
      { expr (SCodeQuote $2) (Span.make $startpos $endpos) }
  | SPLICE_OPEN expr RPAREN
      { expr (SSplice $2) (Span.make $startpos $endpos) }
  | QQ_OPEN_INTERP list(qq_part) QQ_CLOSE
      { expr (SQuasiInterp ($1, $2)) (Span.make $startpos $endpos) }
;

bracket_item:
  | DOTDOT expr { `Spread $2 }
  | expr { `Item $1 }
;

qq_part:
  | STRING { `Str $1 }
  | SPLICE_OPEN expr RPAREN { `Splice $2 }
;

match_arms:
  | pipe_arms { $1 }
;

pipe_arms:
  | BRACE_PIPE separated_list(PIPE, match_arm) RBRACE { $2 }
  | INDENT_PIPE_OPEN PIPE separated_nonempty_list(PIPE, match_arm) INDENT_RBRACE { $3 }
;

handle_arms:
  | BRACE_PIPE separated_list(PIPE, handle_arm) RBRACE
      {
        let ret = ref None in
        let ops = ref [] in
        List.iter
          (function
            | `Ret (p, e) ->
                if Option.is_some !ret then
                  Diagnostic.raise_error Diagnostic.Parser
                    (Span.make $startpos $endpos)
                    "a handler may have at most one return arm";
                ret := Some (p, e)
            | `Op op -> ops := op :: !ops)
          $2;
        (!ret, List.rev !ops)
      }
  | INDENT_PIPE_OPEN PIPE separated_nonempty_list(PIPE, handle_arm) INDENT_RBRACE
      {
        let ret = ref None in
        let ops = ref [] in
        List.iter
          (function
            | `Ret (p, e) ->
                if Option.is_some !ret then
                  Diagnostic.raise_error Diagnostic.Parser
                    (Span.make $startpos $endpos)
                    "a handler may have at most one return arm";
                ret := Some (p, e)
            | `Op op -> ops := op :: !ops)
          $3;
        (!ret, List.rev !ops)
      }
;

handle_arm:
  | KW_RETURN pat ARROW expr { `Ret ($2, $4) }
  | op_head nonempty_list(fn_param) ARROW expr
      {
        let qual, name = $1 in
        `Op
          {
            sop_qual = qual;
            sop_name = name;
            sparams = $2;
            sbody = $4;
            sop_span = Span.make $startpos $endpos;
          }
      }
;

op_head:
  | LIDENT { ([], $1) }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT { ($1 :: $2, $3) }
;

/* ========================================================================= */
/* Unified `{ ... }`: Empty / Record / Struct-Trait-Effect / Immediate Block */
/* ========================================================================= */

brace_contents:
  | /* empty `{}` */ { expr SBraceEmpty (Span.make $startpos $endpos) }
  | data_brace_head
      { expr (SBraceData [ $1 ]) (Span.make $startpos $endpos) }
  | data_brace_head data_sep
      { expr (SBraceData [ $1 ]) (Span.make $startpos $endpos) }
  | data_brace_head data_sep separated_trailing_data_sep(data_brace_item)
      { expr (SBraceData ($1 :: $3)) (Span.make $startpos $endpos) }
  | expr COMMA
      { expr (SBraceData [ SBrace_expr $1 ]) (Span.make $startpos $endpos) }
  | expr COMMA separated_trailing_data_sep(data_brace_item)
      {
        expr
          (SBraceData (SBrace_expr $1 :: $3))
          (Span.make $startpos $endpos)
      }
  | block_seq
      { expr (SBlock $1) (Span.make $startpos $endpos) }
;

data_sep:
  | COMMA { () }
  | INDENT_SEMI { () }
;

data_brace_head:
  | nonempty_list(attr) ZERO_KW nonempty_list(LIDENT) COLON expr option(preceded(EQ, expr))
      {
        SBrace_decl
          {
            attrs = List.concat $1;
            is_zero = true;
            names = $3;
            ty = $5;
            default = $6;
          }
      }
  | nonempty_list(attr) field_ident COLON expr option(preceded(EQ, expr))
      {
        SBrace_decl
          {
            attrs = List.concat $1;
            is_zero = false;
            names = [ $2 ];
            ty = $4;
            default = $5;
          }
      }
  | ZERO_KW nonempty_list(LIDENT) COLON expr option(preceded(EQ, expr))
      {
        SBrace_decl
          { attrs = []; is_zero = true; names = $2; ty = $4; default = $5 }
      }
  | LIDENT COLON expr option(preceded(EQ, expr))
      {
        SBrace_decl
          { attrs = []; is_zero = false; names = [ $1 ]; ty = $3; default = $4 }
      }
  | kw_field COLON expr option(preceded(EQ, expr))
      {
        SBrace_decl
          { attrs = []; is_zero = false; names = [ $1 ]; ty = $3; default = $4 }
      }
  | postfix_expr EQ expr
      { SBrace_assign (field_path $1, $3) }
  | kw_field list(DOT_LIDENT) EQ expr
      { SBrace_assign ($1 :: $2, $4) }
  | DOTDOT expr { SBrace_spread $2 }
;

data_brace_item:
  | data_brace_head { $1 }
  | expr { SBrace_expr $1 }
;

fn_param:
  | atom_pat { $1 }
;

match_arm:
  | separated_nonempty_list(PIPE, separated_nonempty_list(COMMA, pat_cons)) option(preceded(IF, bin_tier1)) ARROW expr
      {
        {
          spat_alts = $1;
          sguard = $2;
          srhs = $4;
          sarm_span = Span.make $startpos $endpos;
        }
      }
;

/* ========================================================================= */
/* Patterns (supports Or-patterns `p1 | p2` and `@`-alias `x @ atom_pat`)    */
/* ========================================================================= */

pat:
  | pat_cons PIPE pat
      { pat (SPOr ($1, $3)) (Span.make $startpos $endpos) }
  | pat_cons { $1 }
;

pat_cons:
  | pat_app OP_CONS pat_cons
      { pat (SPCons ($1, $3)) (Span.make $startpos $endpos) }
  | pat_app { $1 }
;

pat_app:
  | ctor_path nonempty_list(atom_pat)
      { pat (SPCtor ($1, $2)) (Span.make $startpos $endpos) }
  | atom_pat { $1 }
;

ctor_path:
  | UIDENT list(DOT_UIDENT) { $1 :: $2 }
;

atom_pat:
  | UNDERSCORE { pat SPWild (Span.make $startpos $endpos) }
  | LIDENT { pat (SPVar $1) (Span.make $startpos $endpos) }
  | INT { pat (SPLit (nat $1)) (Span.make $startpos $endpos) }
  | FLOAT { pat (SPLit (float_literal $1)) (Span.make $startpos $endpos) }
  | CHAR { pat (SPLit (Literal.LChar $1)) (Span.make $startpos $endpos) }
  | STRING { pat (SPLit (Literal.LString $1)) (Span.make $startpos $endpos) }
  | LIDENT AT atom_pat
      { pat (SPAs ($1, $3)) (Span.make $startpos $endpos) }
  | ctor_path
      { pat (SPCtor ($1, [])) (Span.make $startpos $endpos) }
  | LPAREN RPAREN
      { pat (SPLit Literal.LUnit) (Span.make $startpos $endpos) }
  | LPAREN pat RPAREN
      { { $2 with spspan = Span.make $startpos $endpos } }
  | LPAREN pat COLON expr RPAREN
      { pat (SPAscribe ($2, $4)) (Span.make $startpos $endpos) }
  | LPAREN pat COMMA separated_nonempty_list(COMMA, pat) RPAREN
      { pat (SPTuple ($2 :: $4)) (Span.make $startpos $endpos) }
  | LBRACK separated_trailing_comma(bracket_pat_item) RBRACK
      { pat (SPSlice $2) (Span.make $startpos $endpos) }
  | LBRACE separated_trailing_comma(pat_field) RBRACE
      {
        let fields = ref [] in
        let has_rest = ref false in
        List.iter
          (function
            | Pfield (name, value) -> fields := (name, value) :: !fields
            | Prest -> has_rest := true)
          $2;
        pat (SPRecord (List.rev !fields, !has_rest)) (Span.make $startpos $endpos)
      }
;

bracket_pat_item:
  | DOTDOT option(atom_pat) { `Rest $2 }
  | pat { `Pat $1 }
;

pat_field:
  | field_ident EQ pat { Pfield ($1, Some $3) }
  | LIDENT { Pfield ($1, None) }
  | DOTDOT { Prest }
;

/* Trailing-separator helpers */
separated_trailing_comma(X):
  | /* empty */ { [] }
  | separated_trailing_comma_nonempty(X) { $1 }
;

separated_trailing_comma_nonempty(X):
  | X { [ $1 ] }
  | X COMMA { [ $1 ] }
  | X COMMA separated_trailing_comma_nonempty(X) { $1 :: $3 }
;

separated_trailing_data_sep(X):
  | X { [ $1 ] }
  | X data_sep { [ $1 ] }
  | X data_sep separated_trailing_data_sep(X) { $1 :: $3 }
;

separated_trailing_any_sep(X):
  | /* empty */ { [] }
  | separated_trailing_any_sep_nonempty(X) { $1 }
;

separated_trailing_any_sep_nonempty(X):
  | X { [ $1 ] }
  | X any_sep { [ $1 ] }
  | X any_sep separated_trailing_any_sep_nonempty(X) { $1 :: $3 }
;

any_sep:
  | COMMA { () }
  | SEMI { () }
  | INDENT_SEMI { () }
;

kw_field:
  | IMPORT { "import" }
  | EXTERN { "extern" }
  | IMPL { "impl" }
  | LET { "let" }
  | REC { "rec" }
  | IF { "if" }
  | THEN { "then" }
  | ELSE { "else" }
  | MATCH { "match" }
  | HANDLE { "handle" }
  | FORALL { "forall" }
;

field_ident:
  | LIDENT { $1 }
  | kw_field { $1 }
;
