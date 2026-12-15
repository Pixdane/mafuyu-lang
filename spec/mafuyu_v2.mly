%token <string> LIDENT UIDENT HOLE INT FLOAT CHAR STRING
%token <string> LET_OP AND_OP
%token <string * string> QUASI_RAW
%token <string> DOT_LIDENT DOT_UIDENT
%token <int> DOT_INT

%token IMPORT AS PUB OPAQUE MOD VAL LET REC IMPL STATE MIGRATE EXTERN
%token IN FN MATCH HANDLE WITH CTL RETURN DEFER IF THEN ELSE
%token HASH_LBRACK HASH_BANG_LBRACK AT AT_LBRACE DOT_LBRACE
%token EFF_ARROW_OPEN
%token CODE_QUOTE_OPEN CODE_QUOTE_CLOSE SPLICE_OPEN
%token <string> QQ_OPEN_INTERP
%token QQ_CLOSE
%token LPAREN RPAREN LBRACE RBRACE LBRACK RBRACK
%token COLON COMMA SEMI EQ ARROW TILDE_ARROW FAT_ARROW PIPE DOTDOT UNDERSCORE ZERO_KW

/* Operator tokens by precedence tier (lowest to highest) */
%token OP_DOLLAR                     /* $ (spaced, right-assoc) */
%token OP_PIPE                       /* |> (left-assoc) */
%token OP_ALT OP_COALESCE            /* <|> ?? (right-assoc) */
%token OP_OR                         /* || (right-assoc) */
%token OP_AND                        /* && (right-assoc) */
%token OP_EQ OP_NE OP_LT OP_LE OP_GT OP_GE OP_PROP_EQ /* == != < <= > >= === (non-assoc) */
%token OP_CONS OP_CONCAT             /* :: ++ (right-assoc) */
%token OP_FMAP OP_AP OP_AP_L OP_AP_R /* <$> <*> <* *> (left-assoc) */
%token OP_ADD OP_SUB                 /* + - (left-assoc) */
%token OP_MUL OP_DIV OP_REM          /* * / % (left-assoc) */
%token OP_COMPOSE OP_POW             /* . (spaced) ** (right-assoc) */

%start <unit> file
%token EOF

%%

file:
  | list(file_attr) file_contents EOF { () }
;

file_attr:
  | HASH_BANG_LBRACK separated_nonempty_list(COMMA, attr_item) RBRACK { () }
;

file_contents:
  | /* empty */ { () }
  | plain_import file_contents { () }
  | non_let_top_decl list(top_decl) { () }
  | non_let_expr { () }
  | LET let_entry { () }
;

/* Column-0 `let`: supports module `let` (val/fn/multi-clause/type/enum)
   AND script `let [rec] f x = e1 in e2` / `let pat = e1 in e2` (never allowing enum `|` before `in`)! */
let_entry:
  | REC val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr let_fn_tail { () }
  | REC val_name_lower PIPE separated_nonempty_list(PIPE, match_arm) list(top_decl) { () }
  | val_name_lower PIPE separated_nonempty_list(PIPE, match_arm) list(top_decl) { () }
  | LPAREN op_name RPAREN nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr let_fn_tail { () }
  | LPAREN op_name RPAREN option(preceded(COLON, arrow_expr)) EQ expr let_fn_tail { () }
  | LIDENT nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr let_fn_tail { () }
  | pat option(preceded(COLON, arrow_expr)) EQ let_rhs_and_tail { () }
;

let_fn_tail:
  | IN expr { () }
  | list(top_decl) { () }
;

let_rhs_and_tail:
  | enum_only_rhs list(top_decl) { () }
  | expr IN expr { () }
  | expr list(top_decl) { () }
;

enum_only_rhs:
  | PIPE separated_nonempty_list(PIPE, enum_ctor) { () }
  | enum_ctor PIPE separated_nonempty_list(PIPE, enum_ctor) { () }
;

plain_import:
  | IMPORT mod_path option(preceded(AS, UIDENT)) option(delimited(DOT_LBRACE, import_items, RBRACE)) { () }
;

attr:
  | HASH_LBRACK separated_nonempty_list(COMMA, attr_item) RBRACK { () }
;

attr_item:
  | LIDENT option(delimited(LPAREN, separated_list(COMMA, expr), RPAREN)) { () }
  | UIDENT option(delimited(LPAREN, separated_list(COMMA, expr), RPAREN)) { () }
;

vis:
  | /* empty */ { () }
  | PUB { () }
  | PUB OPAQUE { () }
;

mod_path:
  | UIDENT list(DOT_UIDENT) { () }
;

import_items:
  | separated_trailing(COMMA, import_item) { () }
;

import_item:
  | LIDENT { () }
  | UIDENT { () }
  | LPAREN op_name RPAREN { () }
;

op_name:
  | OP_ADD | OP_SUB | OP_MUL | OP_DIV | OP_REM | OP_POW | OP_COMPOSE
  | OP_EQ | OP_NE | OP_LT | OP_LE | OP_GT | OP_GE | OP_PROP_EQ
  | OP_AND | OP_OR | OP_COALESCE | OP_ALT | OP_CONS | OP_CONCAT
  | OP_FMAP | OP_AP | OP_AP_L | OP_AP_R | OP_PIPE | OP_DOLLAR
  | LET_OP | AND_OP { () }
;

val_name_lower:
  | LIDENT { () }
  | LPAREN op_name RPAREN { () }
;

non_let_top_decl:
  | nonempty_list(attr) vis top_decl_core { () }
  | PUB top_decl_after_pub { () }
  | unattributed_non_let_core { () }
;

top_decl_after_pub:
  | OPAQUE top_decl_core { () }
  | plain_import { () }
  | top_decl_core { () }
;

top_decl:
  | list(attr) vis top_decl_any { () }
;

top_decl_any:
  | plain_import { () }
  | top_decl_core { () }
;

unattributed_non_let_core:
  | VAL val_name_lower COLON expr { () }
  | VAL UIDENT COLON expr { () }
  | EXTERN val_name_lower EQ QUASI_RAW { () }
  | EXTERN UIDENT list(LIDENT) EQ QUASI_RAW { () }
  | IMPL arrow_expr EQ LBRACE separated_trailing(COMMA, member_impl) RBRACE { () }
  | STATE LIDENT option(preceded(COLON, arrow_expr)) EQ expr { () }
  | MIGRATE UIDENT fn_param option(preceded(COLON, arrow_expr)) EQ expr { () }
  | MOD UIDENT option(preceded(EQ, delimited(LBRACE, list(top_decl), RBRACE))) { () }
;

top_decl_core:
  | unattributed_non_let_core { () }
  | LET option(REC) val_name_lower list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr { () }
  | LET option(REC) val_name_lower PIPE separated_nonempty_list(PIPE, match_arm) { () }
  | LET UIDENT list(LIDENT) option(preceded(COLON, arrow_expr)) EQ upper_rhs { () }
;

upper_rhs:
  | enum_only_rhs { () }
  | expr { () }
;

enum_ctor:
  | nonempty_list(attr) app_expr option(preceded(COLON, arrow_expr)) { () }
  | app_expr option(preceded(COLON, arrow_expr)) { () }
;

member_impl:
  | val_name_lower list(fn_param) EQ expr { () }
;

/* Expressions: `;` has LOWEST precedence (outside `if ... then ... else`, matching OCaml!),
   while `open_if_expr` cleanly admits `else let ...`, `else fn ...`, `else let* ...`, `else defer ...`! */
let_tail_expr:
  | LET REC val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr IN expr { () }
  | LET val_name_lower nonempty_list(fn_param) option(preceded(COLON, arrow_expr)) EQ expr IN expr { () }
  | LET pat option(preceded(COLON, arrow_expr)) EQ expr IN expr { () }
;

expr:
  | let_tail_expr { () }
  | non_let_expr { () }
;

non_let_expr:
  | LET_OP pat EQ expr list(and_binding) IN expr { () }
  | DEFER expr IN expr { () }
  | open_fn_expr { () }
  | open_if_expr { () }
  | step_expr SEMI expr { () }
  | step_expr { () }
;

open_tail:
  | let_tail_expr { () }
  | LET_OP pat EQ expr list(and_binding) IN expr { () }
  | DEFER expr IN expr { () }
  | open_fn_expr { () }
;

open_if_expr:
  | IF expr THEN expr ELSE open_if_expr { () }
  | IF expr THEN expr ELSE open_tail { () }
;

/* `if c then x else y; z` parses as `(if c then x else y); z`! */
step_expr:
  | IF expr THEN expr ELSE step_expr { () }
  | arrow_expr { () }
;

open_fn_expr:
  | fn_expr { () }
  | app_expr fn_expr { () }
  | pipe_expr OP_PIPE fn_expr { () }
  | pipe_expr OP_PIPE app_expr fn_expr { () }
  | pipe_expr OP_DOLLAR open_fn_expr { () }
;

fn_expr:
  | FN nonempty_list(fn_param) ARROW expr { () }
  | FN MATCH LBRACE option(PIPE) separated_nonempty_list(PIPE, match_arm) RBRACE { () }
;

and_binding:
  | AND_OP pat EQ expr { () }
;

/* Arrows: `->` (total), `~>` (`-[Div]->` sugar: `TILDE_ARROW` or `-[...]->`), `=>`, and `-[ ... ]->`
   Notice `RBRACK ARROW` replaces `EFF_ARROW_CLOSE` so `[x]->` in patterns NEVER mis-lexes! */
arrow_expr:
  | bin_tier1 ARROW arrow_expr { () }
  | bin_tier1 TILDE_ARROW arrow_expr { () }
  | bin_tier1 FAT_ARROW arrow_expr { () }
  | bin_tier1 EFF_ARROW_OPEN eff_row RBRACK ARROW arrow_expr { () }
  | bin_tier1 { () }
;

eff_row:
  | separated_list(COMMA, bin_tier1) option(preceded(PIPE, LIDENT)) { () }
;

bin_tier1:
  | pipe_expr OP_DOLLAR bin_tier1 { () }
  | pipe_expr { () }
;

pipe_expr:
  | pipe_expr OP_PIPE bin_tier2 { () }
  | bin_tier2 { () }
;

bin_tier2:
  | bin_tier3 OP_COALESCE bin_tier2 { () }
  | bin_tier3 OP_ALT bin_tier2 { () }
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
  | bin_tier5 cmp_op bin_tier5 { () }
  | bin_tier5 { () }
;

cmp_op:
  | OP_EQ | OP_NE | OP_LT | OP_LE | OP_GT | OP_GE | OP_PROP_EQ { () }
;

bin_tier5:
  | fapp_expr OP_CONS bin_tier5 { () }
  | fapp_expr OP_CONCAT bin_tier5 { () }
  | fapp_expr { () }
;

fapp_expr:
  | fapp_expr fapp_op bin_tier6 { () }
  | bin_tier6 { () }
;

fapp_op:
  | OP_FMAP | OP_AP | OP_AP_L | OP_AP_R { () }
;

bin_tier6:
  | bin_tier6 OP_ADD bin_tier7 { () }
  | bin_tier6 OP_SUB bin_tier7 { () }
  | bin_tier7 { () }
;

bin_tier7:
  | bin_tier7 OP_MUL unary_expr { () }
  | bin_tier7 OP_DIV unary_expr { () }
  | bin_tier7 OP_REM unary_expr { () }
  | unary_expr { () }
;

unary_expr:
  | OP_SUB unary_expr { () }
  | pow_expr { () }
;

/* `2 ** -1` supported cleanly by right-associating into `unary_expr`! */
pow_expr:
  | call_expr OP_COMPOSE pow_expr { () }
  | call_expr OP_POW unary_expr { () }
  | call_expr { () }
;

call_expr:
  | app_expr { () }
  | MATCH expr WITH LBRACE option(PIPE) separated_list(PIPE, match_arm) RBRACE { () }
  | HANDLE expr WITH handler_eff_head LBRACE separated_trailing(COMMA, handler_item) RBRACE { () }
;

/* Unparenthesized or parenthesized parameterized effect head `handle e with State Int { ... }`! */
handler_eff_head:
  | ctor_path list(eff_head_arg) { () }
  | LPAREN handler_eff_head RPAREN { () }
;

eff_head_arg:
  | LIDENT | INT | STRING | CHAR { () }
  | ctor_path { () }
  | LPAREN expr RPAREN { () }
;

app_expr:
  | app_expr call_arg { () }
  | postfix_expr { () }
;

call_arg:
  | postfix_expr { () }
  | AT postfix_expr { () }
  | AT_LBRACE separated_trailing(COMMA, named_inst) RBRACE { () }
;

named_inst:
  | field_ident EQ expr { () }
  | expr { () }
;

postfix_expr:
  | postfix_expr DOT_LIDENT { () }
  | postfix_expr DOT_UIDENT { () }
  | postfix_expr DOT_INT { () }
  | atom_expr { () }
;

atom_expr:
  | LIDENT | UIDENT | HOLE | INT | FLOAT | CHAR | STRING | QUASI_RAW { () }
  | LPAREN RPAREN { () }
  | LPAREN op_name RPAREN { () }                               /* `foldl (+) 0 xs` first-class operator! */
  | LPAREN expr RPAREN { () }
  | LPAREN expr COLON expr RPAREN { () }
  | LPAREN ZERO_KW LIDENT COLON expr RPAREN { () }
  | LPAREN expr COMMA separated_nonempty_list(COMMA, expr) RPAREN { () }
  | LBRACK separated_trailing(COMMA, expr) RBRACK { () }
  | LBRACE brace_contents RBRACE { () }
  | CODE_QUOTE_OPEN expr CODE_QUOTE_CLOSE { () }
  | SPLICE_OPEN expr RPAREN { () }
  | QQ_OPEN_INTERP list(qq_part) QQ_CLOSE { () }
;

qq_part:
  | STRING { () }
  | SPLICE_OPEN expr RPAREN { () }
;

brace_contents:
  | /* empty `{}` */ { () }
  | postfix_expr WITH separated_trailing_nonempty(COMMA, update_field) { () }
  | separated_trailing_nonempty(COMMA, brace_item) { () }
;

update_field:
  | field_ident list(DOT_LIDENT) EQ expr { () }
;

brace_item:
  | nonempty_list(attr) ZERO_KW nonempty_list(LIDENT) COLON expr option(preceded(EQ, expr)) { () }
  | nonempty_list(attr) field_ident list(LIDENT) COLON expr option(preceded(EQ, expr)) { () }
  | ZERO_KW nonempty_list(LIDENT) COLON expr option(preceded(EQ, expr)) { () }
  | field_ident list(LIDENT) COLON expr option(preceded(EQ, expr)) { () }
  | field_ident EQ expr { () }
  | LIDENT { () }
  | DOTDOT expr { () }
;

fn_param:
  | atom_pat { () }
;

match_arm:
  | separated_nonempty_list(COMMA, pat) option(preceded(IF, bin_tier1)) ARROW expr { () }
;

handler_item:
  | RETURN pat EQ expr { () }
  | option(CTL) LIDENT list(fn_param) EQ expr { () }
;

/* Patterns */
pat:
  | pat_app OP_CONS pat { () }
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
  | ctor_path { () }
  | LPAREN RPAREN { () }
  | LPAREN pat RPAREN { () }
  | LPAREN pat COLON expr RPAREN { () }
  | LPAREN pat COMMA separated_nonempty_list(COMMA, pat) RPAREN { () }
  | LBRACK separated_trailing(COMMA, pat) RBRACK { () }
  | LBRACE separated_trailing(COMMA, pat_field) RBRACE { () }
;

pat_field:
  | field_ident EQ pat { () }
  | LIDENT { () }
  | DOTDOT { () }
;

separated_trailing(SEP, X):
  | /* empty */ { () }
  | separated_trailing_nonempty(SEP, X) { () }
;

separated_trailing_nonempty(SEP, X):
  | X { () }
  | X SEP { () }
  | X SEP separated_trailing_nonempty(SEP, X) { () }
;

field_ident:
  | LIDENT { () }
  | IMPORT | AS | PUB | OPAQUE | MOD | VAL | LET | REC | IMPL | STATE | MIGRATE | EXTERN
  | IN | FN | MATCH | HANDLE | WITH | CTL | RETURN | DEFER | IF | THEN | ELSE { () }
;
