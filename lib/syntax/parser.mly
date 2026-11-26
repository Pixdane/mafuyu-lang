/* Mafuyu surface grammar (SYNTAX_DRAFT.md §3).

   Design notes / intentional disambiguations
   -------------------------------------------
   * Operator levels are stratified and left-associative. PIPE binds an
     upcoming arm to the innermost unparenthesized match.
   * The positioned token stream distinguishes `type Name params =` from
     the `type` expression/pattern and a dot before an uppercase name
     segment from a field selection.
   * Parentheses are parsed by one shared nonterminal `paren_group` whose
     items can be types, `r \ ...` lacks constraints, or
     `forall t in r. P t` row-member constraints.  The lookahead after the
     closing `)` (ARROW / FAT_ARROW / other) decides interpretation, so
     `(Eq a, Ord a) => t`, `(Int, String) -> Bool` and `(Int, String)` share
     one parse and do not conflict.
   * Head application accepts grouped and tuple types as atomic terms.
   * `forall qvars. body` is always the type quantifier (T_forall).  A
     quantified *constraint* item must be parenthesised, e.g.
     `(forall a. Eq a) => t`, where a T_forall item is converted to C_forall.
   * `forall t in r. P t` is a row-member constraint, not a type.
   * Trait/impl prefixes use the complete constraint grammar. Their
     keyword is tagged when a context arrow precedes the declaration body.
   * The initial arm bar is optional. An empty match is written `with {}`.
   * A bare arm annotation stops at the arm arrow. To annotate with an
     arrow type, group the type or the annotated pattern.
   * `(p)` in a declaration argument position (`trait Foo (a) = ...`) is
     read as a type parameter; as a type argument it denotes the same type
     variable. */

%{
open Surface_ast

let sp = Span.of_positions

let visibility_rank = function
  | Private -> 0
  | Public -> 1
  | Public_opaque -> 2
;;

let max_visibility a b = if visibility_rank a >= visibility_rank b then a else b

(* Opaque builtin declarations carry Public_opaque in their own visibility and
   `pub` must not weaken it, so combine by maximum. *)
let set_visibility vis span (d : decl) : decl =
  let node =
    match d.node with
    | D_use _ -> d.node
    | D_kind (v, n, cs) -> D_kind (max_visibility v vis, n, cs)
    | D_type (v, ds) -> D_type (max_visibility v vis, ds)
    | D_alias (v, n, ps, t) -> D_alias (max_visibility v vis, n, ps, t)
    | D_newtype (v, ds) -> D_newtype (max_visibility v vis, ds)
    | D_trait (v, cs, n, ps, fd, ms) ->
      D_trait (max_visibility v vis, cs, n, ps, fd, ms)
    | D_impl (v, cs, n, ts, ms) -> D_impl (max_visibility v vis, cs, n, ts, ms)
    | D_val (v, n, t) -> D_val (max_visibility v vis, n, t)
    | D_let (v, g) -> D_let (max_visibility v vis, g)
    | D_open (v, n, ps, t, e) -> D_open (max_visibility v vis, n, ps, t, e)
    | D_extend _ | D_override _ -> d.node
    | D_pattern (v, n, ps, t, r) -> D_pattern (max_visibility v vis, n, ps, t, r)
    | D_builtin (v, b) -> D_builtin (max_visibility v vis, b)
  in
  { node; span }
;;

let mk_kind = function
  | "Type" -> K_type
  | "Constraint" -> K_constraint
  | "Row" -> K_row
  | "Traits" -> K_traits
  | name -> K_user [ name ]
;;

let mk_ty_param ?variance ?kind ?(nominal = false) name =
  { param_name = name; param_kind = kind; param_nominal = nominal; param_variance = variance }
;;

let tapp span f a = at span (T_app (f, a))

let apply_typ span head args =
  List.fold_left (fun f a -> tapp span f a) head args
;;

(* Shared parenthesised group: types, lacks constraints, or row-member
   constraints, interpreted according to the lookahead after `)`. *)
type paren_item =
  | PIt_type of typ
  | PIt_constraint of constraint_

type paren_group =
  { pg_span : Span.t
  ; pg_items : paren_item list
  }

let reject span message =
  raise (Diagnostic.Parse_error (Diagnostic.make Diagnostic.Parse span message))
;;

(* Local [let] groups keep their [rec]/[and] form; top-level [let] is a single
   non-recursive binding.  The grammar must keep sharing [let_group] with local
   [let ... in] (a separate production would be a reduce/reduce conflict), so
   the top-level restriction is enforced here and surfaces as a parse error. *)
let single_top_binding span (group : let_group) : decl =
  match group with
  | { recursive = false; bindings = [ binding ] } -> at span (D_let (Private, binding))
  | { recursive = true; _ } -> reject span "top-level let declarations do not support rec"
  | { recursive = false; bindings = _ } ->
    reject span "top-level let declarations do not support and"
;;

let group_typ g =
  match g.pg_items with
  | [] -> at g.pg_span T_unit
  | [ PIt_type t ] -> t
  | items ->
    let to_typ = function
      | PIt_type typ -> typ
      | PIt_constraint c -> reject c.span "expected a type, not a constraint"
    in
    at g.pg_span (T_tuple (List.map to_typ items))
;;

let group_constraints g =
  if g.pg_items = [] then reject g.pg_span "expected a nonempty constraint list";
  List.map
    (fun item ->
       match item with
       | PIt_type t ->
         (match t.node with
          | T_forall (vars, body) ->
            (match body.node with
             | T_qualified (constraints, inner) ->
               at t.span (C_forall (vars, constraints, inner))
             | _ -> at t.span (C_forall (vars, [], body)))
          | _ -> at t.span (C_pred t))
       | PIt_constraint c -> c)
    g.pg_items
;;

(* Expression identifiers.
   - A lowercase head is a variable with `.field` selections.
   - An uppercase head is a qualified constructor (all segments uppercase) or
     a qualified value (last segment lowercase); once an uppercase head has a
     dot, the dot always belongs to the name, never to field selection. *)
let add_selects span base selectors =
  List.fold_left (fun e name -> at span (E_select (e, name))) base (List.rev selectors)
;;

let build_con_atom span prefix (segments, last) =
  match last with
  | None -> at span (E_con (prefix @ segments))
  | Some (lid, selectors) ->
    add_selects span (at span (E_var (prefix @ segments @ [ lid ]))) selectors
;;
%}

%token <string> LIDENT UIDENT STRING INT FLOAT POLY_TAG PEEL_TAG INJECT_TAG
%token EOF
%token USE PUB OPAQUE BUILTIN KIND TYPE TYPE_DECL ALIAS NEWTYPE TRAIT IMPL OPEN
%token TRAIT_CONTEXT IMPL_CONTEXT
%token EXTEND OVERRIDE PATTERN VAL LET REC AND DERIVING FORALL IN NOMINAL FUN IF
%token THEN ELSE MATCH WITH VIEW VIEW_OPT
%token TRUE FALSE
%token EQUAL EQEQ NEQ LT LE GT GE PLUS MINUS STAR SLASH DOT DOT_UPPER DOTDOT COMMA COLON
%token SEMI PIPE BACKSLASH LPAREN RPAREN LBRACE RBRACE LBRACKET RBRACKET
%token HASH_LBRACE UNDERSCORE ARROW FAT_ARROW

%nonassoc END_ARMS
%nonassoc PIPE

%start <Surface_ast.program> program

%%

program:
  | EOF { [] }
  | top_decls EOF { List.rev $1 }
;

top_decls:
  | top_decl { [ $1 ] }
  | top_decls top_decl { $2 :: $1 }
;

top_decl:
  | use_decl { $1 }
  | extend_decl { $1 }
  | override_decl { $1 }
  | decl { $1 }
  | PUB decl { set_visibility Public (sp $startpos $endpos) $2 }
  | PUB OPAQUE decl { set_visibility Public_opaque (sp $startpos $endpos) $3 }
;

decl:
  | kind_decl { $1 }
  | type_decl { $1 }
  | alias_decl { $1 }
  | newtype_decl { $1 }
  | trait_decl { $1 }
  | impl_decl { $1 }
  | val_decl { $1 }
  | let_decl { $1 }
  | open_decl { $1 }
  | pattern_decl { $1 }
  | builtin_decl { $1 }
;

/* ------------------------------------------------------------------ */
/* Modules and use declarations                                        */
/* ------------------------------------------------------------------ */

use_decl:
  | USE UIDENT LBRACE use_items_opt RBRACE
    { at (sp $startpos $endpos) (D_use ($2, $4)) }
;

use_items_opt:
  | { [] }
  | use_items { $1 }
  | use_items COMMA { $1 }
;

%inline use_items:
  | rev_use_items { List.rev $1 }
;

rev_use_items:
  | use_item { [ $1 ] }
  | rev_use_items COMMA use_item { $3 :: $1 }
;

use_item:
  | LIDENT { Use_value $1 }
  | UIDENT { Use_type ($1, false) }
  | UIDENT LPAREN DOTDOT RPAREN { Use_type ($1, true) }
  | LPAREN op_symbol RPAREN { Use_value $2 }
;

/* ------------------------------------------------------------------ */
/* Kinds and type parameters                                           */
/* ------------------------------------------------------------------ */

kind_decl:
  | KIND UIDENT EQUAL kind_ctors
    { at (sp $startpos $endpos) (D_kind (Private, $2, List.rev $4)) }
  | KIND UIDENT EQUAL LBRACE RBRACE
    (* Empty kinds parse so that Kind reports them as a kinding error rather
       than the parser accepting an unrepresentable declaration. *)
    { at (sp $startpos $endpos) (D_kind (Private, $2, [])) }
;

kind_ctors:
  | kind_ctor_list { $1 }
  | PIPE kind_ctor_list { $2 }
;

kind_ctor_list:
  | kind_ctor { [ $1 ] }
  | kind_ctor_list PIPE kind_ctor { $3 :: $1 }
;

kind_ctor:
  | UIDENT kind_args { $1, List.rev $2 }
;

kind_args:
  | { [] }
  | kind_args kind_arg { $2 :: $1 }
;

kind_arg:
  | UIDENT { mk_kind $1 }
  | LPAREN kind_expr RPAREN { $2 }
;

kind_expr:
  | atom_kind ARROW kind_expr { K_arrow ($1, $3) }
  | atom_kind { $1 }
;

atom_kind:
  | UIDENT { mk_kind $1 }
  | LIDENT { K_user [ $1 ] }
  | LPAREN kind_expr RPAREN { $2 }
;

variance:
  | PLUS { Covariant }
  | MINUS { Contravariant }
;

variance_opt:
  | { None }
  | variance { Some $1 }
;

nominal_opt:
  | { false }
  | NOMINAL { true }
;

kind_annot_opt:
  | { None }
  | COLON kind_expr { Some $2 }
;

ty_param:
  | variance_opt LIDENT { mk_ty_param ?variance:$1 $2 }
  | LPAREN nominal_opt variance_opt LIDENT kind_annot_opt RPAREN
    { mk_ty_param ~nominal:$2 ?variance:$3 ?kind:$5 $4 }
;

ty_params_opt:
  | { [] }
  | ty_params { $1 }
;

%inline ty_params:
  | rev_ty_params { List.rev $1 }
;

rev_ty_params:
  | ty_param { [ $1 ] }
  | rev_ty_params ty_param { $2 :: $1 }
;

/* ------------------------------------------------------------------ */
/* Nominal type declarations                                           */
/* ------------------------------------------------------------------ */

type_decl:
  | TYPE_DECL type_def
    { at (sp $startpos $endpos) (D_type (Private, $2)) }
;

type_def:
  | UIDENT ty_params_opt EQUAL type_rhs deriving_opt
    { { type_name = $1
      ; type_params = $2
      ; type_rhs = $4
      ; type_deriving = $5
      }
    }
;

type_rhs:
  | LBRACE record_fields_opt RBRACE { Record $2 }
  | ctor_variants { Sum $1 }
;

record_fields_opt:
  | { [] }
  | record_fields { $1 }
  | record_fields COMMA { $1 }
;

%inline record_fields:
  | rev_record_fields { List.rev $1 }
;

rev_record_fields:
  | record_field { [ $1 ] }
  | rev_record_fields COMMA record_field { $3 :: $1 }
;

record_field:
  | LIDENT COLON type_expr { $1, $3 }
;

ctor_variants:
  | ctor_decl_list { $1 }
  | PIPE ctor_decl_list { $2 }
;

%inline ctor_decl_list:
  | rev_ctor_decl_list { List.rev $1 }
;

rev_ctor_decl_list:
  | ctor_decl { [ $1 ] }
  | rev_ctor_decl_list PIPE ctor_decl { $3 :: $1 }
;

ctor_decl:
  | UIDENT { Ctor ($1, []) }
  | UIDENT atom_type_list { Ctor ($1, $2) }
  | UIDENT COLON type_expr { Gadt ($1, $3) }
;

deriving_opt:
  | { [] }
  | DERIVING LPAREN uid_list RPAREN { $3 }
  | DERIVING LPAREN uid_list COMMA RPAREN { $3 }
;

%inline uid_list:
  | rev_uid_list { List.rev $1 }
;

rev_uid_list:
  | UIDENT { [ $1 ] }
  | rev_uid_list COMMA UIDENT { $3 :: $1 }
;

alias_decl:
  | ALIAS UIDENT ty_params_opt EQUAL type_expr
    { at (sp $startpos $endpos) (D_alias (Private, $2, $3, $5)) }
;

newtype_decl:
  | NEWTYPE newtype_def
    { at (sp $startpos $endpos) (D_newtype (Private, $2)) }
;

newtype_def:
  | UIDENT ty_params_opt EQUAL UIDENT atom_type deriving_opt
    { { newtype_name = $1
      ; newtype_params = $2
      ; newtype_ctor = $4
      ; newtype_payload = $5
      ; newtype_deriving = $6
      }
    }
;

/* ------------------------------------------------------------------ */
/* Traits, impls and their shared constrained prologue                 */
/* ------------------------------------------------------------------ */

trait_decl:
  | TRAIT trait_header
    { let name, params, deps, members = $2 in
      at (sp $startpos $endpos) (D_trait (Private, [], name, params, deps, members))
    }
  | TRAIT_CONTEXT constraint_prefix FAT_ARROW trait_header
    { let name, params, deps, members = $4 in
      at (sp $startpos $endpos) (D_trait (Private, $2, name, params, deps, members))
    }
;

trait_header:
  | UIDENT ty_params_opt fundeps_opt EQUAL LBRACE trait_members_opt RBRACE
    { $1, $2, $3, $6 }
;

fundeps_opt:
  | { [] }
  | fundeps { $1 }
;

fundeps:
  | PIPE fundep_list { $2 }
;

%inline fundep_list:
  | rev_fundep_list { List.rev $1 }
;

rev_fundep_list:
  | fundep { [ $1 ] }
  | rev_fundep_list COMMA fundep { $3 :: $1 }
;

fundep:
  | fd_vars ARROW fd_vars { $1, $3 }
;

fd_vars:
  | rev_fd_vars { List.rev $1 }
  | LPAREN lident_list RPAREN { $2 }
;

rev_fd_vars:
  | LIDENT { [ $1 ] }
  | rev_fd_vars LIDENT { $2 :: $1 }
;

%inline lident_list:
  | rev_lident_list { List.rev $1 }
;

rev_lident_list:
  | LIDENT { [ $1 ] }
  | rev_lident_list COMMA LIDENT { $3 :: $1 }
;

trait_members_opt:
  | { [] }
  | trait_members { $1 }
  | trait_members COMMA { $1 }
;

%inline trait_members:
  | rev_trait_members { List.rev $1 }
;

rev_trait_members:
  | trait_member { [ $1 ] }
  | rev_trait_members COMMA trait_member { $3 :: $1 }
;

trait_member:
  | LIDENT COLON type_expr { $1, $3, None }
  | LIDENT COLON type_expr EQUAL expr { $1, $3, Some $5 }
;

impl_decl:
  | IMPL impl_header
    { let name, args, members = $2 in
      at (sp $startpos $endpos) (D_impl (Private, [], name, args, members))
    }
  | IMPL_CONTEXT constraint_prefix FAT_ARROW impl_header
    { let name, args, members = $4 in
      at (sp $startpos $endpos) (D_impl (Private, $2, name, args, members))
    }
;

impl_header:
  | UIDENT atom_type_list_opt EQUAL LBRACE impl_members_opt RBRACE
    { $1, $2, $5 }
;

impl_members_opt:
  | { [] }
  | impl_members { $1 }
  | impl_members COMMA { $1 }
;

%inline impl_members:
  | rev_impl_members { List.rev $1 }
;

rev_impl_members:
  | impl_member { [ $1 ] }
  | rev_impl_members COMMA impl_member { $3 :: $1 }
;

impl_member:
  | LIDENT EQUAL expr { $1, $3 }
;

/* ------------------------------------------------------------------ */
/* Value and let declarations                                          */
/* ------------------------------------------------------------------ */

val_name:
  | LIDENT { $1 }
  | LPAREN op_symbol RPAREN { $2 }
;

val_decl:
  | VAL val_name COLON type_expr
    { at (sp $startpos $endpos) (D_val (Private, $2, $4)) }
;

let_decl:
  | LET let_group { single_top_binding (sp $startpos $endpos) $2 }
;

(* Local expression bindings keep the recursive [and] group; the top-level
   declaration rule above rejects [rec]/[and] for its own single binding. *)
let_group:
  | let_binding { { recursive = false; bindings = [ $1 ] } }
  | REC let_binding and_bindings_opt
    { { recursive = true; bindings = $2 :: $3 } }
;

and_bindings_opt:
  | { [] }
  | AND let_binding and_bindings_opt { $2 :: $3 }
;

let_binding:
  | val_name params_opt result_annot_opt EQUAL expr
    { { bind_name = $1
      ; bind_params = $2
      ; bind_result = $3
      ; bind_body = $5
      }
    }
;

params_opt:
  | { [] }
  | params { $1 }
;

%inline params:
  | rev_params { List.rev $1 }
;

rev_params:
  | param { [ $1 ] }
  | rev_params param { $2 :: $1 }
;

param:
  | LIDENT { Param_name $1 }
  | UNDERSCORE { Param_wild }
  | LPAREN RPAREN { Param_unit }
  | LPAREN pattern_core COLON type_expr RPAREN { Param_annot ($2, $4) }
;

result_annot_opt:
  | { None }
  | COLON type_expr { Some $2 }
;

/* ------------------------------------------------------------------ */
/* Open dispatch, extend/override, pattern synonyms                     */
/* ------------------------------------------------------------------ */

open_decl:
  | OPEN LIDENT params_opt COLON type_expr EQUAL match_expr
    { at (sp $startpos $endpos) (D_open (Private, $2, $3, $5, $7)) }
;

extend_decl:
  | EXTEND lident_path EQUAL match_arms
    { at (sp $startpos $endpos) (D_extend ($2, $4)) }
;

override_decl:
  | OVERRIDE lident_path EQUAL match_arms
    { at (sp $startpos $endpos) (D_override ($2, $4)) }
;

lident_path:
  | LIDENT { [ $1 ] }
  | UIDENT DOT LIDENT { [ $1; $3 ] }
  | UIDENT DOT_UPPER lident_path { $1 :: $3 }
;

pattern_decl:
  | PATTERN UIDENT pat_args_opt type_annot_opt EQUAL pattern_rhs
    { at (sp $startpos $endpos) (D_pattern (Private, $2, $3, $4, $6)) }
;

pat_args_opt:
  | { [] }
  | LIDENT { [ $1 ] }
  | LPAREN lident_list RPAREN { $2 }
;

type_annot_opt:
  | { None }
  | COLON type_expr { Some $2 }
;

pattern_rhs:
  | pattern { Pat_synonym $1 }
  | VIEW LIDENT ARROW expr { Pat_view (false, $2, $4) }
  | VIEW_OPT LIDENT ARROW expr { Pat_view (true, $2, $4) }
;

/* ------------------------------------------------------------------ */
/* Standard library builtin declarations                               */
/* ------------------------------------------------------------------ */

builtin_decl:
  | BUILTIN KIND UIDENT
    { at (sp $startpos $endpos) (D_builtin (Private, B_kind $3)) }
  | BUILTIN TYPE builtin_type_spec
    { at (sp $startpos $endpos) (D_builtin (Private, $3)) }
  | BUILTIN OPAQUE TYPE builtin_type_spec
    { at (sp $startpos $endpos) (D_builtin (Public_opaque, $4)) }
  | BUILTIN TRAIT UIDENT ty_params_opt
    { at (sp $startpos $endpos) (D_builtin (Private, B_trait ($3, $4))) }
  | BUILTIN VAL val_name COLON type_expr EQUAL STRING
    { at (sp $startpos $endpos) (D_builtin (Private, B_val ($3, $5, $7))) }
;

builtin_type_spec:
  | builtin_ty_name ty_params_opt COLON kind_expr deriving_opt
    { B_type ($1, $2, $4, $5) }
;

builtin_ty_name:
  | UIDENT { $1 }
  | LPAREN ARROW RPAREN { "->" }
;

%inline dot:
  | DOT { () }
  | DOT_UPPER { () }
;

/* ------------------------------------------------------------------ */
/* Type expressions                                                    */
/* ------------------------------------------------------------------ */

type_expr:
  | FORALL qvar_list dot type_expr
    { at (sp $startpos $endpos) (T_forall ($2, $4)) }
  | paren_group FAT_ARROW type_expr
    { at (sp $startpos $endpos) (T_qualified (group_constraints $1, $3)) }
  | single_constraint FAT_ARROW type_expr
    { at (sp $startpos $endpos) (T_qualified ([ $1 ], $3)) }
  | paren_group ARROW type_expr
    { at (sp $startpos $endpos) (T_arrow (group_typ $1, $3)) }
  | paren_group atom_type_list
    { apply_typ (sp $startpos $endpos) (group_typ $1) $2 }
  | paren_group atom_type_list ARROW type_expr
    { at (sp $startpos $endpos)
        (T_arrow (apply_typ (sp $startpos $endpos) (group_typ $1) $2, $4))
    }
  | paren_group atom_type_list FAT_ARROW type_expr
    { let span = sp $startpos($1) $endpos($2) in
      let pred = at span (C_pred (apply_typ span (group_typ $1) $2)) in
      at (sp $startpos $endpos) (T_qualified ([ pred ], $4))
    }
  | paren_group { group_typ $1 }
  | nonparen_type { $1 }
;

nonparen_type:
  | nonparen_app_type { $1 }
  | nonparen_app_type ARROW type_expr
    { at (sp $startpos $endpos) (T_arrow ($1, $3)) }
;

nonparen_app_type:
  | nonparen_atom_type atom_type_list_opt
    { apply_typ (sp $startpos $endpos) $1 $2 }
;

atom_type_list_opt:
  | { [] }
  | atom_type_list { $1 }
;

%inline atom_type_list:
  | rev_atom_type_list { List.rev $1 }
;

rev_atom_type_list:
  | atom_type { [ $1 ] }
  | rev_atom_type_list atom_type { $2 :: $1 }
;

atom_type:
  | nonparen_atom_type { $1 }
  | paren_group { group_typ $1 }
;

nonparen_atom_type:
  | nonbrace_atom_type { $1 }
  | LBRACE row_type_body RBRACE
    { let items, tail = $2 in
      at (sp $startpos $endpos) (T_row (items, tail))
    }
;

nonbrace_atom_type:
  | LIDENT { at (sp $startpos $endpos) (T_var $1) }
  | con_qname { at (sp $startpos $endpos) (T_con $1) }
  | HASH_LBRACE record_type_fields_opt row_tail_opt RBRACE
    { at (sp $startpos $endpos) (T_record ($2, $3)) }
  | LBRACKET variant_body RBRACKET
    { let branches, tail = $2 in
      at (sp $startpos $endpos) (T_variant (branches, tail))
    }
;

con_qname:
  | UIDENT { [ $1 ] }
  | UIDENT DOT_UPPER con_qname_tail { $1 :: $3 }
;

con_qname_tail:
  | UIDENT { [ $1 ] }
  | UIDENT DOT_UPPER con_qname_tail { $1 :: $3 }
;

%inline qvar_list:
  | rev_qvar_list { List.rev $1 }
;

rev_qvar_list:
  | qvar { [ $1 ] }
  | rev_qvar_list qvar { $2 :: $1 }
;

qvar:
  | LIDENT { $1, None }
  | LPAREN LIDENT COLON kind_expr RPAREN { $2, Some $4 }
;

constraint_prefix:
  | single_constraint { [ $1 ] }
  | paren_group { group_constraints $1 }
  | paren_group atom_type_list
    { let span = sp $startpos $endpos in
      [ at span (C_pred (apply_typ span (group_typ $1) $2)) ]
    }
;

single_constraint:
  | structured_constraint { $1 }
  | nonparen_app_type { at (sp $startpos $endpos) (C_pred $1) }
;

structured_constraint:
  | LIDENT BACKSLASH lacks_set
    { at (sp $startpos $endpos) (C_lacks ($1, $3)) }
  | FORALL LIDENT IN row_expr dot app_type
    { at (sp $startpos $endpos) (C_row_fields ($2, $6, $4)) }
;

lacks_set:
  | lacks_single_app { Lacks_single $1 }
  | LBRACE lacks_set_items RBRACE { Lacks_set $2 }
  | LBRACE lacks_set_items COMMA RBRACE { Lacks_set $2 }
;

%inline lacks_set_items:
  | rev_lacks_set_items { List.rev $1 }
;

rev_lacks_set_items:
  | app_type { [ $1 ] }
  | rev_lacks_set_items COMMA app_type { $3 :: $1 }
;

lacks_single_app:
  | nonbrace_atom_type atom_type_list_opt
    { apply_typ (sp $startpos $endpos) $1 $2 }
  | paren_group atom_type_list_opt
    { apply_typ (sp $startpos $endpos) (group_typ $1) $2 }
;

app_type:
  | atom_type { $1 }
  | app_type atom_type { tapp (sp $startpos $endpos) $1 $2 }
;

row_expr:
  | LIDENT { at (sp $startpos $endpos) (T_var $1) }
  | LBRACE row_fields_opt row_tail_opt RBRACE
    { at (sp $startpos $endpos) (T_row (Row_fields $2, $3)) }
;

row_fields_opt:
  | { [] }
  | row_fields { $1 }
;

%inline row_fields:
  | rev_row_fields { List.rev $1 }
  | rev_row_fields COMMA { List.rev $1 }
;

rev_row_fields:
  | row_field { [ $1 ] }
  | rev_row_fields COMMA row_field { $3 :: $1 }
;

row_field:
  | LIDENT COLON type_expr { $1, $3 }
  | UIDENT COLON type_expr { $1, $3 }
;

record_type_fields_opt:
  | { [] }
  | record_type_fields { $1 }
  | record_type_fields COMMA { $1 }
;

%inline record_type_fields:
  | rev_record_type_fields { List.rev $1 }
;

rev_record_type_fields:
  | record_field { [ $1 ] }
  | rev_record_type_fields COMMA record_field { $3 :: $1 }
;

row_tail_opt:
  | { None }
  | PIPE atom_type { Some $2 }
;

variant_body:
  | poly_branch variant_suffix
    { let branches, tail = $2 in
      $1 :: branches, tail
    }
  | PIPE poly_branch variant_suffix
    { let branches, tail = $3 in
      $2 :: branches, tail
    }
;

variant_suffix:
  | { [], None }
  | PIPE variant_after { $2 }
;

variant_after:
  | poly_branch variant_suffix
    { let branches, tail = $2 in
      $1 :: branches, tail
    }
  | atom_type { [], Some $1 }
;

poly_branch:
  | POLY_TAG { $1, None }
  | POLY_TAG atom_type { $1, Some $2 }
;

row_type_body:
  | row_fields row_tail_opt { Row_fields $1, $2 }
  | traits_items_opt row_tail_opt { Row_traits $1, $2 }
;

traits_items_opt:
  | { [] }
  | app_type_list { $1 }
  | app_type_list COMMA { $1 }
;

%inline app_type_list:
  | rev_app_type_list { List.rev $1 }
;

rev_app_type_list:
  | app_type { [ $1 ] }
  | rev_app_type_list COMMA app_type { $3 :: $1 }
;

/* Shared parentheses: unit, grouped/tuple type, or a constraint prefix. */
paren_group:
  | LPAREN RPAREN
    { { pg_span = sp $startpos $endpos; pg_items = [] } }
  | LPAREN paren_items RPAREN
    { { pg_span = sp $startpos $endpos; pg_items = List.rev $2 } }
  | LPAREN type_expr COLON kind_expr RPAREN
    { let span = sp $startpos $endpos in
      { pg_span = span; pg_items = [ PIt_type (at span (T_kinded ($2, $4))) ] }
    }
;

paren_items:
  | paren_item { [ $1 ] }
  | paren_items COMMA paren_item { $3 :: $1 }
;

paren_item:
  | type_expr { PIt_type $1 }
  | structured_constraint { PIt_constraint $1 }
;

/* ------------------------------------------------------------------ */
/* Patterns                                                           */
/* ------------------------------------------------------------------ */

/* Freestanding annotation; match-arm annotations have their own arrow boundary. */
pattern:
  | pattern_core COLON type_expr
    { at (sp $startpos $endpos) (P_annot ($1, $3)) }
  | pattern_core { $1 }
;

pattern_core:
  | atom_pat { $1 }
  | con_qname atom_pat_list
    { at (sp $startpos $endpos) (P_con ($1, $2)) }
  | POLY_TAG atom_pat
    { at (sp $startpos $endpos) (P_poly ($1, Some $2)) }
  | PEEL_TAG atom_pat
    { at (sp $startpos $endpos) (P_peel ($1, $2)) }
  | TYPE atom_type
    { at (sp $startpos $endpos) (P_type $2) }
;

%inline atom_pat_list:
  | rev_atom_pat_list { List.rev $1 }
;

rev_atom_pat_list:
  | atom_pat { [ $1 ] }
  | rev_atom_pat_list atom_pat { $2 :: $1 }
;

atom_pat:
  | LBRACE RBRACE { at (sp $startpos $endpos) (P_record []) }
  | ordinary_atom_pat { $1 }
;

/* Empty braces are also the whole empty match, which may itself be annotated. */
ordinary_atom_pat:
  | UNDERSCORE { at (sp $startpos $endpos) P_wild }
  | LIDENT { at (sp $startpos $endpos) (P_var $1) }
  | INT { at (sp $startpos $endpos) (P_literal (L_int $1)) }
  | FLOAT { at (sp $startpos $endpos) (P_literal (L_float $1)) }
  | STRING { at (sp $startpos $endpos) (P_literal (L_string $1)) }
  | TRUE { at (sp $startpos $endpos) (P_literal (L_bool true)) }
  | FALSE { at (sp $startpos $endpos) (P_literal (L_bool false)) }
  | LPAREN RPAREN { at (sp $startpos $endpos) (P_literal L_unit) }
  | LPAREN pattern RPAREN { $2 }
  | LPAREN pattern COMMA pattern_list RPAREN
    { at (sp $startpos $endpos) (P_tuple ($2 :: $4)) }
  | con_qname { at (sp $startpos $endpos) (P_con ($1, [])) }
  | POLY_TAG { at (sp $startpos $endpos) (P_poly ($1, None)) }
  | LBRACE pattern_record_fields RBRACE
    { at (sp $startpos $endpos) (P_record $2) }
  | LBRACE pattern_record_fields COMMA RBRACE
    { at (sp $startpos $endpos) (P_record $2) }
  | HASH_LBRACE pattern_record_fields_opt pattern_row_tail_opt RBRACE
    { at (sp $startpos $endpos) (P_row_record ($2, $3)) }
;

%inline pattern_list:
  | rev_pattern_list { List.rev $1 }
;

rev_pattern_list:
  | pattern { [ $1 ] }
  | rev_pattern_list COMMA pattern { $3 :: $1 }
;

pattern_record_fields_opt:
  | { [] }
  | pattern_record_fields { $1 }
  | pattern_record_fields COMMA { $1 }
;

%inline pattern_record_fields:
  | rev_pattern_record_fields { List.rev $1 }
;

rev_pattern_record_fields:
  | pattern_record_field { [ $1 ] }
  | rev_pattern_record_fields COMMA pattern_record_field { $3 :: $1 }
;

pattern_record_field:
  | LIDENT EQUAL pattern { $1, $3 }
;

pattern_row_tail_opt:
  | { None }
  | PIPE pattern { Some $2 }
;

/* ------------------------------------------------------------------ */
/* Expressions                                                        */
/* ------------------------------------------------------------------ */

expr:
  | LET let_group IN expr
    { at (sp $startpos $endpos) (E_let ($2, $4)) }
  | FUN params ARROW expr
    { at (sp $startpos $endpos) (E_fun ($2, $4)) }
  | IF expr THEN expr ELSE expr
    { at (sp $startpos $endpos) (E_if ($2, $4, $6)) }
  | match_expr { $1 }
  | seq_expr { $1 }
;

match_expr:
  | MATCH expr WITH match_arms
    { at (sp $startpos $endpos) (E_match ($2, $4)) }
;

match_arms:
  | LBRACE RBRACE { [] }
  | bar_arm_list { $1 }
;

bar_arm_list:
  | match_arm_list %prec END_ARMS { $1 }
  | PIPE match_arm_list %prec END_ARMS { $2 }
;

%inline match_arm_list:
  | rev_match_arm_list { List.rev $1 }
;

rev_match_arm_list:
  | match_arm { [ $1 ] }
  | rev_match_arm_list PIPE match_arm { $3 :: $1 }
;

match_arm:
  | arm_pattern ARROW expr
    { { arm_vars = []; arm_pattern = $1; arm_body = $3 } }
  | FORALL qvar_list dot arm_pattern ARROW expr
    { { arm_vars = $2; arm_pattern = $4; arm_body = $6 } }
;

arm_pattern:
  | pattern_core { $1 }
  | ordinary_atom_pat COLON app_type
    { at (sp $startpos $endpos) (P_annot ($1, $3)) }
;

seq_expr:
  | bin_expr { $1 }
  | bin_expr SEMI expr
    { at (sp $startpos $endpos) (E_seq ($1, $3)) }
;

bin_expr:
  | cmp_expr { $1 }
;

cmp_expr:
  | add_expr { $1 }
  | cmp_expr cmp_op add_expr
    { at (sp $startpos $endpos) (E_binop ($2, $1, $3)) }
;

cmp_op:
  | EQEQ { "==" }
  | NEQ { "!=" }
  | LT { "<" }
  | LE { "<=" }
  | GT { ">" }
  | GE { ">=" }
;

add_expr:
  | mul_expr { $1 }
  | add_expr add_op mul_expr
    { at (sp $startpos $endpos) (E_binop ($2, $1, $3)) }
;

add_op:
  | PLUS { "+" }
  | MINUS { "-" }
;

mul_expr:
  | app_expr { $1 }
  | mul_expr mul_op app_expr
    { at (sp $startpos $endpos) (E_binop ($2, $1, $3)) }
;

mul_op:
  | STAR { "*" }
  | SLASH { "/" }
;

app_expr:
  | unary_expr { $1 }
  | app_expr atom_expr
    { at (sp $startpos $endpos) (E_apply ($1, $2)) }
;

unary_expr:
  | INJECT_TAG atom_expr
    { at (sp $startpos $endpos) (E_inject ($1, $2)) }
  | MINUS unary_expr
    { at (sp $startpos $endpos) (E_neg $2) }
  | atom_expr { $1 }
;

atom_expr:
  | var_atom { $1 }
  | con_atom { $1 }
  | nonident_atom { $1 }
;

var_atom:
  | LIDENT selectors
    { add_selects (sp $startpos $endpos)
        (at (sp $startpos($1) $endpos($1)) (E_var [ $1 ]))
        $2
    }
;

selectors:
  | { [] }
  | selectors DOT LIDENT { $3 :: $1 }
;

con_atom:
  | UIDENT { at (sp $startpos $endpos) (E_con [ $1 ]) }
  | UIDENT dot uid_path
    { build_con_atom (sp $startpos $endpos) [ $1 ] $3 }
;

/* `uid_path` returns (uppercase segments after the first, last lowercase
   segment and its selectors).  A dot after an uppercase segment always
   continues the qualified name. */
uid_path:
  | UIDENT { [ $1 ], None }
  | LIDENT selectors { [], Some ($1, $2) }
  | UIDENT dot uid_path
    { let segments, last = $3 in
      $1 :: segments, last
    }
;

nonident_atom:
  | nonident_base selectors
    { add_selects (sp $startpos $endpos) $1 $2 }
;

nonident_base:
  | INT { at (sp $startpos $endpos) (E_literal (L_int $1)) }
  | FLOAT { at (sp $startpos $endpos) (E_literal (L_float $1)) }
  | STRING { at (sp $startpos $endpos) (E_literal (L_string $1)) }
  | TRUE { at (sp $startpos $endpos) (E_literal (L_bool true)) }
  | FALSE { at (sp $startpos $endpos) (E_literal (L_bool false)) }
  | POLY_TAG { at (sp $startpos $endpos) (E_poly $1) }
  | TYPE atom_type { at (sp $startpos $endpos) (E_type $2) }
  | LPAREN RPAREN { at (sp $startpos $endpos) (E_literal L_unit) }
  | LPAREN expr RPAREN { $2 }
  | LPAREN expr COLON type_expr RPAREN
    { at (sp $startpos $endpos) (E_annot ($2, $4)) }
  | LPAREN tuple_exprs RPAREN
    { at (sp $startpos $endpos) (E_tuple $2) }
  | LBRACKET RBRACKET { at (sp $startpos $endpos) (E_list []) }
  | LBRACKET expr_list RBRACKET { at (sp $startpos $endpos) (E_list $2) }
  | LBRACKET expr_list COMMA RBRACKET { at (sp $startpos $endpos) (E_list $2) }
  | LBRACE RBRACE { at (sp $startpos $endpos) (E_record []) }
  | LBRACE rec_init_list RBRACE
    { at (sp $startpos $endpos) (E_record $2) }
  | LBRACE rec_init_list COMMA RBRACE
    { at (sp $startpos $endpos) (E_record $2) }
  | HASH_LBRACE RBRACE
    { at (sp $startpos $endpos) (E_row_record ([], None)) }
  | HASH_LBRACE row_body RBRACE { at (sp $startpos $endpos) $2 }
;

%inline tuple_exprs:
  | rev_tuple_exprs { List.rev $1 }
;

tuple_item:
  | expr { $1 }
  | expr COLON type_expr { at (sp $startpos $endpos) (E_annot ($1, $3)) }
;

rev_tuple_exprs:
  | tuple_item COMMA tuple_item { [ $3; $1 ] }
  | rev_tuple_exprs COMMA tuple_item { $3 :: $1 }
;

%inline expr_list:
  | rev_expr_list { List.rev $1 }
;

rev_expr_list:
  | expr { [ $1 ] }
  | rev_expr_list COMMA expr { $3 :: $1 }
;

%inline rec_init_list:
  | rev_rec_init_list { List.rev $1 }
;

rev_rec_init_list:
  | rec_init { [ $1 ] }
  | rev_rec_init_list COMMA rec_init { $3 :: $1 }
;

rec_init:
  | LIDENT EQUAL expr { $1, $3 }
;

row_body:
  | rec_init_list row_body_tail
    { E_row_record ($1, $2) }
  | expr WITH rec_init_list
    { E_row_update ($1, $3) }
  | expr BACKSLASH LIDENT
    { E_row_remove ($1, $3) }
;

row_body_tail:
  | { None }
  | PIPE expr { Some $2 }
;

/* ------------------------------------------------------------------ */
/* Operator symbols usable as value names / use items                  */
/* ------------------------------------------------------------------ */

op_symbol:
  | PLUS { "+" }
  | MINUS { "-" }
  | STAR { "*" }
  | SLASH { "/" }
  | EQEQ { "==" }
  | NEQ { "!=" }
  | LT { "<" }
  | LE { "<=" }
  | GT { ">" }
  | GE { ">=" }
;
