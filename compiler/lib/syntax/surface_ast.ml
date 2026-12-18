type s_attr_item = { attr_name : string; attr_args : s_expr list; attr_span : Span.t }

and s_eff_item =
  | SEff_item of s_expr
  | SEff_spread of s_expr

and s_arrow_flavor =
  | SArr_pure
  | SArr_div
  | SArr_constraint
  | SArr_eff of s_eff_item list
  | SArr_eff_div of s_eff_item list

and s_forall_binder = string list * s_expr option * Span.t

and s_brace_item =
  | SBrace_decl of {
      attrs : s_attr_item list;
      is_zero : bool;
      names : string list;
      ty : s_expr;
      default : s_expr option;
    }
  | SBrace_assign of string list * s_expr
  | SBrace_spread of s_expr
  | SBrace_expr of s_expr

and s_stmt =
  | SStmt_let of {
      is_rec : bool;
      lhs : s_let_lhs;
      ty : s_expr option;
      rhs : s_expr;
      span : Span.t;
    }
  | SStmt_let_op of {
      op : string;
      pat : s_pat;
      rhs : s_expr;
      ands : (string * s_pat * s_expr) list;
      span : Span.t;
    }
  | SStmt_expr of s_expr

and s_expr = { sdesc : s_expr_desc; sspan : Span.t }

and s_expr_desc =
  | SIdent of [ `Lower of string | `Upper of string ]
  | SLit of Literal.t
  | SHole of string option
  | STuple of s_expr list
  | SBracket of [ `Item of s_expr | `Spread of s_expr ] list
  | SForall of s_forall_binder list * s_expr
  | SArrow of s_arrow_flavor * s_expr option * s_expr
  | SApp of s_expr * [ `Pos of s_expr | `Type of s_expr | `Named of (string * s_expr) list ]
  | SDot of s_expr * [ `Field of string | `Upper of string | `Idx of int ]
  | SProjChain of [ `Field of string | `Idx of int ] list
  | SInfix of string * s_expr * s_expr
  | SUnaryDeref of s_expr
  | SUnaryNeg of s_expr
  | SUnaryNot of s_expr
  | SUnaryBitNot of s_expr
  | SBlock of s_stmt list
  | SIf of s_expr * s_expr * s_expr option
  | SFn of s_pat list * s_expr
  | SFnMatch of s_match_arm list
  | SThunk of s_expr
  | SMatch of s_expr list * s_match_arm list
  | SHandle of { ret_arm : (s_pat * s_expr) option; ops : s_handler_op list }
  | SBraceEmpty
  | SBraceData of s_brace_item list
  | SAscribe of s_expr * s_expr
  | SZeroBinder of string * s_expr
  | SCodeQuote of s_expr
  | SSplice of s_expr
  | SQuasiRaw of string * string
  | SQuasiInterp of string * [ `Str of string | `Splice of s_expr ] list

and s_let_lhs = SLhs_fun of string * s_pat list | SLhs_pat of s_pat

and s_pat = { spdesc : s_pat_desc; spspan : Span.t }

and s_pat_desc =
  | SPWild
  | SPVar of string
  | SPLit of Literal.t
  | SPCtor of string list * s_pat list
  | SPTuple of s_pat list
  | SPSlice of [ `Pat of s_pat | `Rest of s_pat option ] list
  | SPCons of s_pat * s_pat
  | SPRecord of (string * s_pat option) list * bool
  | SPAscribe of s_pat * s_expr
  | SPOr of s_pat * s_pat
  | SPAs of string * s_pat

and s_match_arm = {
  spat_alts : s_pat list list;
  sguard : s_expr option;
  srhs : s_expr;
  sarm_span : Span.t;
}

and s_handler_op = {
  sop_qual : string list;
  sop_name : string;
  sparams : s_pat list;
  sbody : s_expr;
  sop_span : Span.t;
}

type s_enum_ctor = {
  sctor_attrs : s_attr_item list;
  shead : s_expr;
  sret : s_expr option;
  sctor_span : Span.t;
}

type s_top_item_kind =
  | STop_import of { path : string list; alias : string option; items : string list option }
  | STop_sig of { qname : string list; ty : s_expr }
  | STop_def of {
      qname : string list;
      params : s_pat list;
      guard : s_expr option;
      ty : s_expr option;
      rhs : [ `Expr of s_expr | `Enum of s_enum_ctor list ];
    }
  | STop_extern of {
      name : string;
      params : string list;
      ty : s_expr option;
      target : string;
    }
  | STop_impl of s_expr * (string * s_pat list * s_expr option * s_expr * Span.t) list
  | STop_stmt of s_stmt

type s_top_item = { sattrs : s_attr_item list; skind : s_top_item_kind; sspan : Span.t }

type file = {
  module_path_hint : string list;
  file_attrs : s_attr_item list;
  items : s_top_item list;
}
