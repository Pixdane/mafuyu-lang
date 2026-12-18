/* Mafuyu v2 Authoritative Strict LR(1) Grammar (11 Hard Keywords + Layout Post-Pass)
   Verified with: menhir 20260209 --table --explain --strict (0 shift/reduce, 0 reduce/reduce) */

%token <string> LIDENT UIDENT HOLE INT FLOAT CHAR STRING
%token <string> LET_OP AND_OP
%token <string * string> QUASI_RAW
%token <string> DOT_LIDENT DOT_UIDENT
%token <int> DOT_INT

/* 11 Global Hard Reserved Keywords (`∀` lexes as `FORALL`) */
%token IMPORT EXTERN IMPL LET REC IF THEN ELSE MATCH HANDLE FORALL

/* 2 Contextual Soft Keywords (emitted by lexical post-pass only in local context) */
%token KW_AS                         /* `as` only inside `import Mod.Path as Alias` */
%token KW_RETURN                     /* `return` only immediately after `|` in `handle` arms */

/* Top-Level & Layout Virtual Tokens (emitted by deterministic lexical layout post-pass) */
%token TOP_SEP                       /* Column-0 top-level declaration/item separator */
%token DECL_SIG                      /* Column-0 standalone signature marker (`name : Sig`) */
%token DECL_DEF                      /* Column-0 equation / type definition marker (`... = ...`) */
%token INDENT_LBRACE                 /* Indented layout block open (after `=`, `then`, `else`, arm `->`) */
%token INDENT_PIPE_OPEN              /* Indented `|` arms open (after `match`, `handle`, `\`, or `T =`) */
%token INDENT_SEMI                   /* Aligned newline separator inside indented block or `{ ... }` */
%token INDENT_RBRACE                 /* Dedent block / arms close */
%token BRACE_PIPE                    /* Explicit `{` immediately followed by `|` (`{ | ... }`) */
%token ARROW_INDENT                  /* Lambda `->` followed by newline + deeper indent */
%token THUNK_INDENT                  /* Thunk `\:` / `λ:` followed by newline + deeper indent */
%token FORALL_DOT                    /* `.` terminating `forall ... .` binder list */

/* Punctuation & Special Delimiters (`λ` lexes identically to `\` family) */
%token HASH_LBRACK HASH_BANG_LBRACK AT AT_LBRACE DOT_LBRACE
%token ARROW_LBRACK                  /* Tight `->[` (closed by ordinary `RBRACK` `]`) */
%token TILDE_LBRACK                  /* Tight `~>[` (closed by ordinary `RBRACK` `]`) */
%token BACKSLASH                     /* `\` or `λ` */
%token THUNK_LBRACE                  /* `\:{` or `λ:{` (closed by ordinary `RBRACE`) */
%token THUNK_OPEN                    /* Inline `\:` or `λ:` (`\: expr`) */
%token CODE_QUOTE_OPEN CODE_QUOTE_CLOSE SPLICE_OPEN
%token <string> QQ_OPEN_INTERP
%token QQ_CLOSE
%token LPAREN RPAREN LBRACE RBRACE LBRACK RBRACK
%token COLON COMMA SEMI EQ ARROW TILDE_ARROW FAT_ARROW PIPE DOTDOT UNDERSCORE ZERO_KW

/* Tight unary prefix dereference `*x` / `*state.count` / `*(e)`
   (emitted when `*` is not immediately preceded by a closing atom token
    and is immediately followed by an expression starter) */
%token PREFIX_STAR

/* Non-associative assignment & compound assignment operators (`:=`, `+=`, `-=`, `*=`, `++=`) */
%token OP_ASSIGN OP_ADD_ASSIGN OP_SUB_ASSIGN OP_MUL_ASSIGN OP_CONCAT_ASSIGN

/* Predefined & Reserved Operator Table by Precedence Tier (lowest to highest;
   Unicode aliases `∘ ≡ ≠ ≤ ≥` share tokens; all resolve lexically to `(op)` except
   built-in `&&`, `||`, `::`, and shared-glyph unary `*x` / `-x`) */
%token OP_DOLLAR OP_PIPE_L           /* $ <| (right-assoc low application / reverse pipe) */
%token OP_BIND_L OP_KLEISLI_L        /* =<< <=< (right-assoc reverse monadic bind / Kleisli) */
%token OP_PIPE OP_BIND_R OP_KLEISLI_R /* |> >>= >=> (left-assoc forward pipe / monadic bind / Kleisli) */
%token OP_IMPLIES OP_LENS_SET OP_LENS_OVER /* ==> .~ %~ (right-assoc rule/pair & optic update, above |>) */
%token OP_IFF                        /* <-> (right-assoc logical equivalence / isomorphism) */
%token OP_OR                         /* || (right-assoc short-circuit disjunction) */
%token OP_AND                        /* && (right-assoc short-circuit conjunction) */
%token OP_EQ OP_NE OP_LT OP_LE OP_GT OP_GE OP_PROP_EQ /* == !=(≠) < <=(≤) > >=(≥) ===(≡) (non-assoc) */
%token OP_DOT_EQ OP_DOT_NE OP_DOT_LT OP_DOT_LE OP_DOT_GT OP_DOT_GE /* .== .!= .< .<= .> .>= (non-assoc broadcast mask) */
%token OP_COALESCE                   /* ?? (right-assoc unwrap fallback, above == and && like Swift/Kotlin) */
%token OP_ALT                        /* <|> (right-assoc alternative choice, above ?? and below <$>) */
%token OP_FMAP OP_FMAP_FLIP OP_AP OP_AP_L OP_AP_R OP_FMAP_L OP_FMAP_R /* <$> <&> <*> <* *> <$ $> (left-assoc, below ++) */
%token OP_CONS OP_CONCAT OP_DIAMOND OP_SPACE_CONCAT /* :: ++ <> <+> (right-assoc cons / semigroup / doc layout) */
%token OP_RANGE_LT OP_RANGE_EQ       /* ..< ..= (non-assoc half-open & closed range) */
%token OP_BIT_OR                     /* .|. (left-assoc bitwise OR) */
%token OP_BIT_XOR                    /* .^. (left-assoc bitwise XOR) */
%token OP_BIT_AND                    /* .&. (left-assoc bitwise AND) */
%token OP_SHL OP_ASR OP_LSR          /* << >> >>> (left-assoc bit shifts) */
%token OP_ADD OP_SUB OP_DOT_ADD OP_DOT_SUB /* + - .+ .- (left-assoc additive & broadcast) */
%token OP_MUL OP_DIV OP_REM OP_DOT_MUL OP_DOT_DIV OP_DOT_REM /* * / % .* ./ .% (left-assoc multiplicative & broadcast) */
%token OP_MATMUL OP_SCALE_L OP_SCALE_R OP_DIV_SCALE OP_CROSS /* *@ *^ ^* /^ >< (left-assoc linear algebra / geometry) */
%token OP_NOT OP_BIT_NOT             /* ! ~ (unary prefix logical & bitwise negation) */
%token OP_POW OP_DOT_POW             /* ** .** (right-assoc exponentiation & broadcast) */
%token OP_LENS_GET OP_PRISM_GET      /* ^. ^? (left-assoc optic lens/prism view) */
%token OP_COMPOSE                    /* . (spaced) or `∘` (right-assoc function/optic composition) */

%start <unit> file
%token EOF

%%

/* ========================================================================= */
/* Module & Script Top-Level Items                                           */
/* ========================================================================= */

file:
  | list(TOP_SEP) list(terminated(file_attr, list(TOP_SEP))) top_items EOF { () }
;

file_attr:
  | HASH_BANG_LBRACK separated_nonempty_list(COMMA, attr_item) RBRACK { () }
;

top_items:
  | /* empty */ { () }
  | top_item { () }
  | top_item nonempty_list(TOP_SEP) top_items { () }
;

top_item:
  | list(terminated(attr, list(TOP_SEP))) top_item_core { () }
;

top_item_core:
  | plain_import { () }
  | EXTERN extern_body { () }
  | IMPL arrow_expr EQ impl_body { () }
  | DECL_SIG sig_head COLON expr { () }
  | DECL_DEF def_body { () }
  | stmt_item { () }                 /* Top-level script statement / expression (`Script_wrap`) */
;

plain_import:
  | IMPORT mod_path option(preceded(KW_AS, UIDENT)) option(delimited(DOT_LBRACE, import_items, RBRACE)) { () }
;

attr:
  | HASH_LBRACK separated_nonempty_list(COMMA, attr_item) RBRACK { () }
;

attr_item:
  | LIDENT option(delimited(LPAREN, separated_list(COMMA, expr), RPAREN)) { () }
  | UIDENT option(delimited(LPAREN, separated_list(COMMA, expr), RPAREN)) { () }
;

mod_path:
  | UIDENT list(DOT_UIDENT) { () }
;

import_items:
  | separated_trailing_comma(import_item) { () }
;

import_item:
  | LIDENT { () }
  | UIDENT { () }
  | LPAREN op_name RPAREN { () }
;

op_name:
  | OP_ASSIGN | OP_ADD_ASSIGN | OP_SUB_ASSIGN | OP_MUL_ASSIGN | OP_CONCAT_ASSIGN
  | OP_DOLLAR | OP_PIPE_L | OP_BIND_L | OP_KLEISLI_L | OP_IMPLIES | OP_LENS_SET | OP_LENS_OVER
  | OP_PIPE | OP_BIND_R | OP_KLEISLI_R
  | OP_ALT | OP_COALESCE | OP_IFF
  | OP_OR | OP_AND
  | OP_EQ | OP_NE | OP_LT | OP_LE | OP_GT | OP_GE | OP_PROP_EQ
  | OP_DOT_EQ | OP_DOT_NE | OP_DOT_LT | OP_DOT_LE | OP_DOT_GT | OP_DOT_GE
  | OP_CONS | OP_CONCAT | OP_DIAMOND | OP_SPACE_CONCAT
  | OP_FMAP | OP_FMAP_FLIP | OP_AP | OP_AP_L | OP_AP_R | OP_FMAP_L | OP_FMAP_R
  | OP_RANGE_LT | OP_RANGE_EQ
  | OP_BIT_OR | OP_BIT_XOR | OP_BIT_AND
  | OP_SHL | OP_ASR | OP_LSR
  | OP_ADD | OP_SUB | OP_DOT_ADD | OP_DOT_SUB
  | OP_MUL | OP_DIV | OP_REM | OP_DOT_MUL | OP_DOT_DIV | OP_DOT_REM
  | OP_MATMUL | OP_SCALE_L | OP_SCALE_R | OP_DIV_SCALE | OP_CROSS
  | OP_NOT | OP_BIT_NOT
  | OP_POW | OP_DOT_POW | OP_LENS_GET | OP_PRISM_GET | OP_COMPOSE
  | LET_OP | AND_OP { () }
;

val_name_lower:
  | LIDENT { () }
  | LPAREN op_name RPAREN { () }
;

sig_head:
  | val_name_lower { () }
  | UIDENT list(DOT_UIDENT) option(DOT_LIDENT) { () }
;

extern_body:
  | val_name_lower option(preceded(COLON, arrow_expr)) EQ QUASI_RAW { () }
  | UIDENT list(LIDENT) option(preceded(COLON, arrow_expr)) EQ QUASI_RAW { () }
;

def_body:
  /* Lowercase or operator value / multi-clause function equation */
  | val_name_lower COLON arrow_expr EQ expr { () }
  | val_name_lower EQ expr { () }
  | val_name_lower nonempty_list(fn_param) option(preceded(IF, bin_tier1)) EQ expr { () }
  /* Dotted companion value / function equation (`Sqlite.openIn sc path = ...`, `Fail.toResult = ...`) */
  | UIDENT list(DOT_UIDENT) DOT_LIDENT COLON arrow_expr EQ expr { () }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT EQ expr { () }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT nonempty_list(fn_param) option(preceded(IF, bin_tier1)) EQ expr { () }
  /* Uppercase nominal struct / trait / effect / enum / GADT / transparent alias */
  | UIDENT list(DOT_UIDENT) list(LIDENT) option(preceded(COLON, arrow_expr)) EQ upper_rhs { () }
;

upper_rhs:
  | enum_only_rhs { () }
  | INDENT_PIPE_OPEN PIPE separated_nonempty_list(PIPE, enum_ctor) INDENT_RBRACE { () }
  | INDENT_LBRACE enum_only_rhs INDENT_RBRACE { () }
  | expr { () }
;

enum_only_rhs:
  | PIPE separated_nonempty_list(PIPE, enum_ctor) { () }
  | enum_ctor PIPE separated_nonempty_list(PIPE, enum_ctor) { () }
;

enum_ctor:
  | nonempty_list(attr) app_expr option(preceded(COLON, arrow_expr)) { () }
  | app_expr option(preceded(COLON, arrow_expr)) { () }
;

impl_body:
  | LBRACE separated_trailing_any_sep(member_impl) RBRACE { () }
  | INDENT_LBRACE separated_trailing_any_sep(member_impl) INDENT_RBRACE { () }
;

member_impl:
  | val_name_lower list(fn_param) option(preceded(IF, bin_tier1)) EQ expr { () }
;

/* ========================================================================= */
/* Block Statements & Expressions                                            */
/* ========================================================================= */

block_seq:
  | stmt_item { () }
  | stmt_item block_sep block_seq { () }
;

block_sep:
  | SEMI { () }
  | INDENT_SEMI { () }
;

stmt_item:
  | non_expr_stmt { () }
  | expr { () }
;

non_expr_stmt:
  | LET REC val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr { () }
  | LET val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr { () }
  | LET pat option(preceded(COLON, arrow_expr)) EQ expr { () }
  | LET_OP pat EQ expr list(and_binding) { () }
;

and_binding:
  | AND_OP pat EQ expr { () }
;

/* Matched / Unmatched `if` eliminates dangling-else conflicts in strict LR(1)
   while allowing `Unit`-typed `if cond then action ()` without mandatory `else ()` */
expr:
  | matched_expr { () }
  | unmatched_expr { () }
;

assign_op:
  | OP_ASSIGN | OP_ADD_ASSIGN | OP_SUB_ASSIGN | OP_MUL_ASSIGN | OP_CONCAT_ASSIGN { () }
;

matched_expr:
  | pipe_expr assign_op non_assign_matched { () }
  | non_assign_matched { () }
;

non_assign_matched:
  | IF expr THEN matched_expr ELSE matched_expr { () }
  | open_fn_expr(matched_expr) { () }
  | arrow_expr { () }
;

unmatched_expr:
  | pipe_expr assign_op non_assign_unmatched { () }
  | non_assign_unmatched { () }
;

non_assign_unmatched:
  | IF expr THEN expr { () }
  | IF expr THEN matched_expr ELSE unmatched_expr { () }
  | open_fn_expr(unmatched_expr) { () }
;

open_fn_expr(E):
  | open_fn(E) { () }
  | app_expr open_fn(E) { () }
  | pipe_expr pipe_l_op open_fn(E) { () }
  | pipe_expr pipe_l_op app_expr open_fn(E) { () }
  | pipe_expr low_r_op open_fn_expr(E) { () }
;

/* Open single-line lambdas & thunks (extend rightward to end of enclosing expression) */
open_fn(E):
  | BACKSLASH nonempty_list(fn_param) ARROW E { () }
  | THUNK_OPEN E { () }
;

/* Closed multi-line indented lambdas (auto-closed on dedent so outer `|>` chains cleanly) */
closed_indent_fn:
  | BACKSLASH nonempty_list(fn_param) ARROW_INDENT block_seq INDENT_RBRACE { () }
;

/* `forall` Quantification + Symmetric 4-Arrow System + Unit-less Thunk Arrows:
   - `forall a (u : Level). T` (always `QZero` erased implicit quantification)
   - `C => T`                  (`QOmega` implicit Trait dictionary constraint)
   - `a -> b`    / `-> b`      (pure & total: `a ->[] b` / `Unit -> b`)
   - `a ~> b`    / `~> b`      (pure & divergent: `a ->[Div] b` / `Unit ~> b`)
   - `a ->[E, ..e] b` / `->[E, ..e] b` (effectful & total)
   - `a ~>[E, ..e] b` / `~>[E, ..e] b` (effectful & divergent: merges `Div`) */
arrow_expr:
  | FORALL nonempty_list(forall_binder) FORALL_DOT arrow_expr { () }
  | bin_tier1 ARROW arrow_expr { () }
  | bin_tier1 TILDE_ARROW arrow_expr { () }
  | bin_tier1 FAT_ARROW arrow_expr { () }
  | bin_tier1 ARROW_LBRACK eff_row RBRACK arrow_expr { () }
  | bin_tier1 TILDE_LBRACK eff_row RBRACK arrow_expr { () }
  | ARROW arrow_expr { () }
  | TILDE_ARROW arrow_expr { () }
  | ARROW_LBRACK eff_row RBRACK arrow_expr { () }
  | TILDE_LBRACK eff_row RBRACK arrow_expr { () }
  | bin_tier1 { () }
;

forall_binder:
  | LIDENT { () }
  | LPAREN nonempty_list(LIDENT) COLON expr RPAREN { () }
;

eff_row:
  | separated_trailing_comma(eff_row_item) { () }
;

eff_row_item:
  | DOTDOT bin_tier1 { () }
  | bin_tier1 { () }
;

low_r_op:
  | OP_DOLLAR | OP_PIPE_L | OP_BIND_L | OP_KLEISLI_L { () }
;

bin_tier1:
  | pipe_expr low_r_op bin_tier1 { () }
  | pipe_expr { () }
;

pipe_l_op:
  | OP_PIPE | OP_BIND_R | OP_KLEISLI_R { () }
;

pipe_expr:
  | pipe_expr pipe_l_op lens_upd_expr { () }
  | lens_upd_expr { () }
;

/* Above `|>` so `world |> player ∘ hp .~ 100 |> player ∘ mp %~ (_ + 10)` chains without parens! */
lens_upd_op:
  | OP_IMPLIES | OP_LENS_SET | OP_LENS_OVER { () }
;

lens_upd_expr:
  | iff_expr lens_upd_op lens_upd_expr { () }
  | iff_expr { () }
;

iff_expr:
  | bin_tier3 OP_IFF iff_expr { () }
  | bin_tier3 { () }
;

bin_tier3:
  | and_expr OP_OR bin_tier3 { () }
  | and_expr { () }
;

and_expr:
  | bin_tier4 OP_AND and_expr { () }
  | bin_tier4 { () }
;

bin_tier4:
  | coalesce_expr cmp_op coalesce_expr { () }
  | coalesce_expr { () }
;

cmp_op:
  | OP_EQ | OP_NE | OP_LT | OP_LE | OP_GT | OP_GE | OP_PROP_EQ
  | OP_DOT_EQ | OP_DOT_NE | OP_DOT_LT | OP_DOT_LE | OP_DOT_GT | OP_DOT_GE { () }
;

/* Above `==` and `&&` (Swift/Kotlin Nil-Coalescing rule):
   `age ?? 0 >= 18` -> `(age ?? 0) >= 18`, `isAdmin ?? False && has2FA` -> `(isAdmin ?? False) && has2FA` */
coalesce_expr:
  | alt_expr OP_COALESCE coalesce_expr { () }
  | alt_expr { () }
;

/* `<|>` between `<$>` and `??`:
   `LitInt <$> pInt <|> LitStr <$> pStr` and `envPort <|> cfgPort ?? 8080` both parse parens-free */
alt_expr:
  | fapp_expr OP_ALT alt_expr { () }
  | fapp_expr { () }
;

fapp_expr:
  | fapp_expr fapp_op bin_tier5 { () }
  | bin_tier5 { () }
;

fapp_op:
  | OP_FMAP | OP_FMAP_FLIP | OP_AP | OP_AP_L | OP_AP_R | OP_FMAP_L | OP_FMAP_R { () }
;

/* `++` / `::` above `<$>` (Haskell `base` rule): `f <$> xs ++ ys` -> `f <$> (xs ++ ys)` */
concat_op:
  | OP_CONS | OP_CONCAT | OP_DIAMOND | OP_SPACE_CONCAT { () }
;

bin_tier5:
  | range_expr concat_op bin_tier5 { () }
  | range_expr { () }
;

range_op:
  | OP_RANGE_LT | OP_RANGE_EQ { () }
;

range_expr:
  | bitor_expr range_op bitor_expr { () }
  | bitor_expr { () }
;

bitor_expr:
  | bitor_expr OP_BIT_OR bitxor_expr { () }
  | bitxor_expr { () }
;

bitxor_expr:
  | bitxor_expr OP_BIT_XOR bitand_expr { () }
  | bitand_expr { () }
;

bitand_expr:
  | bitand_expr OP_BIT_AND shift_expr { () }
  | shift_expr { () }
;

shift_op:
  | OP_SHL | OP_ASR | OP_LSR { () }
;

shift_expr:
  | shift_expr shift_op bin_tier6 { () }
  | bin_tier6 { () }
;

add_op:
  | OP_ADD | OP_SUB | OP_DOT_ADD | OP_DOT_SUB { () }
;

bin_tier6:
  | bin_tier6 add_op bin_tier7 { () }
  | bin_tier7 { () }
;

mul_op:
  | OP_MUL | OP_DIV | OP_REM | OP_DOT_MUL | OP_DOT_DIV | OP_DOT_REM
  | OP_MATMUL | OP_SCALE_L | OP_SCALE_R | OP_DIV_SCALE | OP_CROSS { () }
;

bin_tier7:
  | bin_tier7 mul_op unary_expr { () }
  | unary_expr { () }
;

unary_expr:
  | OP_SUB unary_expr { () }
  | OP_NOT unary_expr { () }
  | OP_BIT_NOT unary_expr { () }
  | pow_expr { () }
;

/* `2 ** -s ^. l1 ∘ l2` parses cleanly as `2 ** (- (s ^. (l1 ∘ l2)))`,
   and `(s ^. l1 ∘ l2) ** 2` parses without extra parens */
pow_expr:
  | optic_expr OP_POW unary_expr { () }
  | optic_expr OP_DOT_POW unary_expr { () }
  | optic_expr { () }
;

optic_op:
  | OP_LENS_GET | OP_PRISM_GET { () }
;

optic_expr:
  | optic_expr optic_op compose_expr { () }
  | compose_expr { () }
;

compose_expr:
  | call_expr OP_COMPOSE compose_expr { () }
  | call_expr { () }
;

call_expr:
  | app_expr { () }
  | app_expr closed_indent_fn { () }
  | closed_indent_fn { () }
  | MATCH separated_nonempty_list(COMMA, arrow_expr) match_arms { () }
;

app_expr:
  | app_expr call_arg { () }
  | deref_expr { () }
;

call_arg:
  | deref_expr { () }
  | AT postfix_expr { () }
  | AT_LBRACE separated_trailing_comma(named_inst) RBRACE { () }
;

named_inst:
  | field_ident EQ expr { () }
  | expr { () }
;

/* Tight dereference `*x` / `*state.count` / `(*u).name` binds looser than `.` projection,
   tighter than curried function application `vec.push *x` */
deref_expr:
  | PREFIX_STAR deref_expr { () }
  | postfix_expr { () }
;

/* Tight dot-chain projection shorthand `_.a.b` / `_.0` directly integrates with `postfix_expr` */
postfix_expr:
  | postfix_expr DOT_LIDENT { () }
  | postfix_expr DOT_UIDENT { () }
  | postfix_expr DOT_INT { () }
  | UNDERSCORE DOT_LIDENT { () }
  | UNDERSCORE DOT_INT { () }
  | atom_expr { () }
;

atom_expr:
  | LIDENT | UIDENT | HOLE | INT | FLOAT | CHAR | STRING | QUASI_RAW { () }
  | LPAREN RPAREN { () }
  | LPAREN op_name RPAREN { () }
  | LPAREN block_seq RPAREN { () }
  | LPAREN expr COLON expr RPAREN { () }
  | LPAREN ZERO_KW LIDENT COLON expr RPAREN { () }
  | LPAREN expr COMMA separated_nonempty_list(COMMA, expr) RPAREN { () }
  | LBRACK separated_trailing_comma(bracket_item) RBRACK { () } /* List literal or first-class `Effects` row `[E1, ..e]` */
  | LBRACE brace_contents RBRACE { () }
  | INDENT_LBRACE block_seq INDENT_RBRACE { () }
  | THUNK_LBRACE brace_contents RBRACE { () }
  | THUNK_INDENT block_seq INDENT_RBRACE { () }
  | BACKSLASH pipe_arms { () }
  | HANDLE handle_arms { () }
  | CODE_QUOTE_OPEN expr CODE_QUOTE_CLOSE { () }
  | SPLICE_OPEN expr RPAREN { () }
  | QQ_OPEN_INTERP list(qq_part) QQ_CLOSE { () }
;

bracket_item:
  | DOTDOT expr { () }
  | expr { () }
;

qq_part:
  | STRING { () }
  | SPLICE_OPEN expr RPAREN { () }
;

match_arms:
  | pipe_arms { () }
;

pipe_arms:
  | BRACE_PIPE separated_list(PIPE, match_arm) RBRACE { () }
  | INDENT_PIPE_OPEN PIPE separated_nonempty_list(PIPE, match_arm) INDENT_RBRACE { () }
;

handle_arms:
  | BRACE_PIPE separated_list(PIPE, handle_arm) RBRACE { () }
  | INDENT_PIPE_OPEN PIPE separated_nonempty_list(PIPE, handle_arm) INDENT_RBRACE { () }
;

handle_arm:
  | KW_RETURN pat ARROW expr { () }
  | op_head nonempty_list(fn_param) ARROW expr { () }
;

op_head:
  | LIDENT { () }
  | UIDENT list(DOT_UIDENT) DOT_LIDENT { () }
;

/* ========================================================================= */
/* Unified `{ ... }`: Empty / Record / Struct-Trait-Effect / Immediate Block */
/* ========================================================================= */

brace_contents:
  | /* empty `{}` */ { () }
  /* Explicit data/type head (starts with `#[`, `0`, `..`, `:`, or `=`) */
  | data_brace_head { () }
  | data_brace_head data_sep { () }
  | data_brace_head data_sep separated_trailing_data_sep(data_brace_item) { () }
  /* Comma-disambiguated punning (`{ user, }`, `{ user, token }`) & multi-constraint (`{ Monad m, Monoid w }`) */
  | expr COMMA { () }
  | expr COMMA separated_trailing_data_sep(data_brace_item) { () }
  /* Immediate code block `{ stmt1; stmt2; res }` or single-expr `{ expr }` / `{ Functor f }` */
  | block_seq { () }
;

data_sep:
  | COMMA { () }
  | INDENT_SEMI { () }
;

/* First item of a non-comma-led data brace: never reduces to bare `expr` */
data_brace_head:
  | nonempty_list(attr) ZERO_KW nonempty_list(LIDENT) COLON expr option(preceded(EQ, expr)) { () }
  | nonempty_list(attr) field_ident COLON expr option(preceded(EQ, expr)) { () }
  | ZERO_KW nonempty_list(LIDENT) COLON expr option(preceded(EQ, expr)) { () }
  | LIDENT COLON expr option(preceded(EQ, expr)) { () }
  | kw_field COLON expr option(preceded(EQ, expr)) { () }
  | postfix_expr EQ expr { () }
  | kw_field list(DOT_LIDENT) EQ expr { () }
  | DOTDOT expr { () }
;

/* Subsequent items of a data/constraint brace (also admits punning `user` & constraints `Monad m`) */
data_brace_item:
  | data_brace_head { () }
  | expr { () }
;

fn_param:
  | atom_pat { () }
;

match_arm:
  | separated_nonempty_list(PIPE, separated_nonempty_list(COMMA, pat_cons)) option(preceded(IF, bin_tier1)) ARROW expr { () }
;

/* ========================================================================= */
/* Patterns (supports Or-patterns `p1 | p2` and `@`-alias `x @ atom_pat`)    */
/* ========================================================================= */

pat:
  | pat_cons PIPE pat { () }
  | pat_cons { () }
;

pat_cons:
  | pat_app OP_CONS pat_cons { () }
  | pat_app { () }
;

pat_app:
  | ctor_path nonempty_list(atom_pat) { () }
  | atom_pat { () }
;

ctor_path:
  | UIDENT list(DOT_UIDENT) { () }
;

atom_pat:
  | UNDERSCORE | LIDENT | INT | FLOAT | CHAR | STRING { () }
  | LIDENT AT atom_pat { () }
  | ctor_path { () }
  | LPAREN RPAREN { () }
  | LPAREN pat RPAREN { () }
  | LPAREN pat COLON expr RPAREN { () }
  | LPAREN pat COMMA separated_nonempty_list(COMMA, pat) RPAREN { () }
  | LBRACK separated_trailing_comma(bracket_pat_item) RBRACK { () }
  | LBRACE separated_trailing_comma(pat_field) RBRACE { () }
;

/* Unified slice/sequence pattern items: `[a, b]`, `[head, ..tail]`, `[..init, last]`, `[first, .., last]` */
bracket_pat_item:
  | DOTDOT option(atom_pat) { () }
  | pat { () }
;

pat_field:
  | field_ident EQ pat { () }
  | LIDENT { () }
  | DOTDOT { () }
;

/* Trailing-separator helpers */
separated_trailing_comma(X):
  | /* empty */ { () }
  | separated_trailing_comma_nonempty(X) { () }
;

separated_trailing_comma_nonempty(X):
  | X { () }
  | X COMMA { () }
  | X COMMA separated_trailing_comma_nonempty(X) { () }
;

separated_trailing_data_sep(X):
  | X { () }
  | X data_sep { () }
  | X data_sep separated_trailing_data_sep(X) { () }
;

separated_trailing_any_sep(X):
  | /* empty */ { () }
  | separated_trailing_any_sep_nonempty(X) { () }
;

separated_trailing_any_sep_nonempty(X):
  | X { () }
  | X any_sep { () }
  | X any_sep separated_trailing_any_sep_nonempty(X) { () }
;

any_sep:
  | COMMA { () }
  | SEMI { () }
  | INDENT_SEMI { () }
;

kw_field:
  | IMPORT | EXTERN | IMPL | LET | REC | IF | THEN | ELSE | MATCH | HANDLE | FORALL { () }
;

field_ident:
  | LIDENT { () }
  | kw_field { () }
;
