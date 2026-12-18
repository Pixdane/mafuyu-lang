(* Layer 1 output contract: spec 01 section 3.3. *)

type literal = Literal.t

type visibility = Vis_private | Vis_pub | Vis_pub_opaque
type binder_licit = Licit_explicit | Licit_implicit_zero | Licit_dict

type r_attr = {
  r_attr_name : string;
  r_attr_args : r_expr list;
  r_attr_span : Span.t;
}

and r_binder = {
  sym : Symbol.t;
  qty : [ `Zero | `Omega ];
  licit : binder_licit;
  ty_opt : r_expr option;
  span : Span.t;
}

and r_eff_item =
  | REff_single of r_expr
  | REff_spread of r_expr

and r_eff_row = r_eff_item list

and r_field_decl = {
  field_attrs : r_attr list;
  field_name : string;
  field_qty : [ `Zero | `Omega ];
  field_implicits : r_binder list;
  field_ty : r_expr;
  field_default : r_expr option;
  field_span : Span.t;
}

and r_brace_form =
  | RBrace_empty
  | RBrace_type_decl of { embeds : r_expr list; fields : r_field_decl list }
  | RBrace_record_lit of { spreads : r_expr list; fields : (string * r_expr) list }
  | RBrace_record_upd of { base : r_expr; updates : (string list * r_expr) list }

and r_expr = { desc : r_expr_desc; span : Span.t }

and r_expr_desc =
  | RVar of Symbol.t
  | RUnqualified_ctor of string * Symbol.t list
  | RLit of literal
  | RHole of string option
  | RTuple of r_expr list
  | RBracket of [ `Item of r_expr | `Spread of r_expr ] list
  | REffRow of r_eff_row
  | RPi of r_binder * r_eff_row option * r_expr
  | RLam of r_pat list * r_expr
  | RApp of r_expr * [ `Positional of r_expr | `TypeApp of r_expr | `Named of (string * r_expr) list ]
  | RDot of r_expr * [ `Field of string | `TupleIdx of int ]
  | RUnary of [ `Deref | `Neg ] * r_expr
  | RLet of { is_rec : bool; pat : r_pat; ty_opt : r_expr option; rhs : r_expr; body : r_expr }
  | RLetOp of { let_op : Symbol.t; and_ops : (Symbol.t * r_pat * r_expr) list;
                pat : r_pat; rhs : r_expr; body : r_expr }
  | RSeq of r_expr * r_expr
  | RIf of r_expr * r_expr * r_expr
  | RMatch of r_expr * r_match_arm list
  | RHandle of { ret_arm : (r_pat * r_expr) option; ops : r_handler_op list }
  | RBrace of r_brace_form
  | RCodeQuote of r_expr
  | RSplice of r_expr
  | RQuasiQuote of { quoter_tag : string; parts : [ `Text of string | `Splice of r_expr ] list }
  | RAscribe of r_expr * r_expr

and r_pat = { pdesc : r_pat_desc; pspan : Span.t }

and r_pat_desc =
  | RPat_wild
  | RPat_var of Symbol.t
  | RPat_lit of literal
  | RPat_ctor of Symbol.t * r_pat list
  | RPat_unqualified_ctor of string * Symbol.t list * r_pat list
  | RPat_tuple of r_pat list
  | RPat_slice of { prefix : r_pat list; rest : [ `None | `Ignore | `Bind of r_pat ]; suffix : r_pat list }
  | RPat_cons of r_pat * r_pat
  | RPat_record of { fields : (string * r_pat) list; has_rest : bool }
  | RPat_ascribe of r_pat * r_expr
  | RPat_or of r_pat * r_pat
  | RPat_as of Symbol.t * r_pat

and r_match_arm = {
  pat_alts : r_pat list list;
  guard : r_expr option;
  rhs : r_expr;
  arm_span : Span.t;
}

and r_handler_op = {
  eff_ctor : Symbol.t;
  op_name : string;
  params : r_pat list;
  k_pat : r_pat;
  body : r_expr;
  op_span : Span.t;
}

and r_rhs =
  | RRhs_expr of r_expr
  | RRhs_clauses of r_match_arm list
  | RRhs_enum of r_enum_ctor list

and r_enum_ctor = {
  ctor_sym : Symbol.t;
  ctor_attrs : r_attr list;
  payload : [ `Positional of r_expr list | `InlineRecord of r_field_decl list ];
  ret_ty_opt : r_expr option;
  ctor_span : Span.t;
}

type resolved_def_kind =
  | RDef_let of r_pat list * r_rhs
  | RDef_extern of string
  | RDef_intrinsic of string
  | RDef_state of r_expr
  | RDef_migrate of { target_ty : Symbol.t; prev_param : Symbol.t; body : r_expr }

type resolved_def = {
  sym : Symbol.t;
  companion_of : Symbol.t option;
  vis : visibility;
  attrs : r_attr list;
  auto_implicits : r_binder list;
  sig_opt : r_expr option;
  kind : resolved_def_kind;
  span : Span.t;
}

type resolved_impl = {
  impl_attrs : r_attr list;
  impl_implicits : r_binder list;
  impl_head : r_expr;
  impl_members : (string * r_pat list * r_expr option * r_expr * Span.t) list;
  impl_span : Span.t;
}

type modul = {
  module_path : string list;
  file_attrs : r_attr list;
  imports : Symbol.t list;
  reexports : Symbol.t list;
  defs : resolved_def list;
  impls : resolved_impl list;
  dep_dag : Dep_dag.t;
}
