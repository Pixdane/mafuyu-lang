type 'a located = { node : 'a; span : (Span.t[@equal fun _ _ -> true]) }
[@@deriving show, eq]

let at span node = { node; span }

type name = string [@@deriving show, eq]
type qname = name list [@@deriving show, eq]
type visibility = Private | Public | Public_opaque [@@deriving show, eq]
type variance = Covariant | Contravariant [@@deriving show, eq]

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
  param_nominal : bool;
  param_variance : variance option;
}
[@@deriving show, eq]

type typ = type_node located

and type_node =
  | T_var of name
  | T_con of qname
  | T_unit
  | T_tuple of typ list
  | T_app of typ * typ
  | T_arrow of typ * typ
  | T_forall of qvar list * typ
  | T_qualified of constraint_ list * typ
  | T_record of (name * typ) list * typ option
  | T_variant of (name * typ option) list * typ option
  | T_row of row_items * typ option
  | T_kinded of typ * kind

and row_items = Row_fields of (name * typ) list | Row_traits of typ list
and constraint_ = constraint_node located

and constraint_node =
  | C_pred of typ
  | C_lacks of name * lacks
  | C_forall of qvar list * constraint_ list * typ
  | C_row_fields of name * typ * typ
(* Bound member, full predicate applied to the member, row. *)

and lacks = Lacks_single of typ | Lacks_set of typ list [@@deriving show, eq]

type pattern = pattern_node located

and pattern_node =
  | P_wild
  | P_var of name
  | P_literal of literal
  | P_con of qname * pattern list
  | P_poly of name * pattern option
  | P_peel of name * pattern
  | P_type of typ
  | P_annot of pattern * typ
  | P_tuple of pattern list
  | P_record of (name * pattern) list
  | P_row_record of (name * pattern) list * pattern option
[@@deriving show, eq]

type param = Param_name of name | Param_wild | Param_unit | Param_annot of pattern * typ
[@@deriving show, eq]

type expr = expr_node located

and expr_node =
  | E_var of qname
  | E_con of qname
  | E_literal of literal
  | E_poly of name
  | E_type of typ
  | E_annot of expr * typ
  | E_tuple of expr list
  | E_list of expr list
  | E_record of (name * expr) list
  | E_row_record of (name * expr) list * expr option
  | E_row_update of expr * (name * expr) list
  | E_row_remove of expr * name
  | E_select of expr * name
  | E_apply of expr * expr
  | E_inject of name * expr
  | E_neg of expr
  | E_binop of name * expr * expr
  | E_seq of expr * expr
  | E_if of expr * expr * expr
  | E_fun of param list * expr
  | E_match of expr * arm list
  | E_let of let_group * expr

and arm = { arm_vars : qvar list; arm_pattern : pattern; arm_body : expr }
and let_group = { recursive : bool; bindings : binding list }

and binding = {
  bind_name : name;
  bind_params : param list;
  bind_result : typ option;
  bind_body : expr;
}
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
  | D_open of visibility * name * param list * typ * expr
  | D_extend of qname * arm list
  | D_override of qname * arm list
  | D_pattern of visibility * name * name list * typ option * pattern_rhs
  | D_builtin of visibility * builtin
[@@deriving show, eq]

(* Structural equality intentionally ignores source positions. *)
type program = decl list [@@deriving show, eq]
