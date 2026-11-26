type 'a located = { node : 'a; span : (Span.t[@equal fun _ _ -> true]) }
[@@deriving show, eq]

let at span node = { node; span }

type name = Symbol.t [@@deriving show, eq]
type qname = name list [@@deriving show, eq]
type visibility = Private | Public | Public_opaque [@@deriving show, eq]
type variance = Infer | Invariant | Covariant | Contravariant [@@deriving show, eq]
type role = Infer_role | Nominal [@@deriving show, eq]

type literal =
  | L_unit
  | L_bool of bool
  | L_int of string
  | L_float of string
  | L_string of string
[@@deriving show, eq]

type kind =
  | K_type
  | K_constraint
  | K_row
  | K_traits
  | K_user of qname
  | K_arrow of kind * kind
[@@deriving show, eq]

type qvar = name * kind option [@@deriving show, eq]

type ty_param = {
  param_name : name;
  param_kind : kind option;
  param_role : role;
  param_variance : variance;
}
[@@deriving show, eq]

type typ = type_node located

and type_node =
  | T_var of name
  | T_con of qname
  | T_tuple of typ list
  | T_app of typ * typ
  | T_forall of qvar list * typ
  | T_qualified of constraint_ list * typ
  | T_row of row_items * typ option
  | T_kinded of typ * kind

and row_items = Row_fields of (name * typ) list | Row_traits of typ list
and constraint_ = constraint_node located

and constraint_node =
  | C_pred of typ
  | C_lacks of name * typ list
  | C_forall of qvar list * constraint_ list * typ
  | C_row_fields of typ * typ (* Partial predicate, row. *)
[@@deriving show, eq]

type pattern = pattern_node located

and pattern_node =
  | P_wild
  | P_var of name
  | P_literal of literal
  | P_con of qname * pattern list
  | P_variant of name * pattern option
  | P_variant_peel of name * pattern
  | P_type of typ
  | P_annot of pattern * typ
  | P_tuple of pattern list
  | P_record of (name * pattern) list
  | P_row_record of (name * pattern) list * pattern option
[@@deriving show, eq]

type expr = expr_node located

and expr_node =
  | E_var of qname
  | E_con of qname
  | E_literal of literal
  | E_variant of name
  | E_type of typ
  | E_annot of expr * typ
  | E_tuple of expr list
  | E_record of (name * expr) list
  | E_row_empty
  | E_row_extend of expr * (name * expr) list
  | E_row_update of expr * (name * expr) list
  | E_row_remove of expr * name
  | E_select of expr * name
  | E_apply of expr * expr
  | E_variant_inject of name * expr
  | E_neg of expr
  | E_seq of expr * expr
  | E_if of expr * expr * expr
  | E_fun of pattern * expr
  | E_match of expr * arm list
  | E_let of let_group * expr

and arm = { arm_vars : qvar list; arm_pattern : pattern; arm_body : expr }
and let_group = { recursive : bool; bindings : binding list }

and binding = { bind_name : name; bind_value : expr; bind_fully_annotated : bool }
[@@deriving show, eq]

type use_item = Use_value of name | Use_type of name * bool [@@deriving show, eq]
type constructor = Ctor of name * typ list | Gadt of name * typ [@@deriving show, eq]

type type_rhs = Record of (name * typ) list | Sum of constructor list
[@@deriving show, eq]

type type_def = {
  type_name : name;
  type_params : ty_param list;
  type_rhs : type_rhs;
  type_deriving : name list;
}
[@@deriving show, eq]

type newtype_def = {
  newtype_name : name;
  newtype_params : ty_param list;
  newtype_ctor : name;
  newtype_payload : typ;
  newtype_deriving : name list;
}
[@@deriving show, eq]

type pattern_rhs = Pat_synonym of pattern | Pat_view of bool * name * expr
[@@deriving show, eq]

type builtin =
  | B_kind of name
  | B_type of name * ty_param list * kind * name list
  | B_trait of name * ty_param list
  | B_val of name * typ * string
[@@deriving show, eq]

type decl = decl_node located

and decl_node =
  | D_use of name * use_item list
  | D_kind of visibility * name * (name * kind list) list
  | D_type of visibility * type_def
  | D_alias of visibility * name * ty_param list * typ
  | D_newtype of visibility * newtype_def
  | D_trait of
      visibility
      * constraint_ list
      * name
      * ty_param list
      * (name list * name list) list
      * (name * typ * expr option) list
  | D_impl of visibility * constraint_ list * name * typ list * (name * expr) list
  | D_val of visibility * name * typ
  | D_let of visibility * binding
  | D_open of visibility * name * typ * expr
  | D_extend of qname * arm list
  | D_override of qname * arm list
  | D_pattern of visibility * name * name list * typ option * pattern_rhs
  | D_builtin of visibility * builtin
[@@deriving show, eq]

type program = decl list [@@deriving show, eq]
