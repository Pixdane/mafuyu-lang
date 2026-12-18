(* Layer 2 §1: the explicit, fully typed QTT kernel syntax.

   Terms carry no holes and no metavariables: everything below is a checked
   surface for the trusted base. Handlers are flat multi-effect bundles with
   per-effect tiers and per-op continuation modes. *)

type qty = QZero | QOmega

(** Prenex universe levels: `Type` = `LConst 0`, `Type k` = `LConst k`,
    `{0 u : Level}` binds an `LVar`. *)
type level =
  | LConst of int
  | LVar of Symbol.t
  | LSucc of level
  | LMax of level * level

type sort =
  | SType of level
  | STrait of level
  | SEffect
  | SEffects
  | SLevel

type binder_info = BExplicit | BImplicit | BDict

type impossibility_witness =
  | WDisjoint_ctor
  | WDecide_contra

type binder = { var : Symbol.t; qty : qty; info : binder_info; ty : tm }

and eff_row = {
  eff_items : tm list;
  eff_tail : Symbol.t option;
}

(** `handle` fast-path tiers, determined independently per eliminated Effect. *)
and handler_tier =
  | HTier_tail_ops
  | HTier_abort
  | HTier_ctl_scoped
  | HTier_ctl_detached

(** Static usage shape of the continuation parameter inside one op branch. *)
and op_cont_mode =
  | KUnused
  | KTail of Symbol.t * tm
  | KScoped of Symbol.t * tm
  | KDetached of Symbol.t * tm

and tm =
  | CVar of Symbol.t
  | CGlobal of Symbol.t * level list
  | CSort of sort
  | CEffRow of eff_row
  | CLit of Literal.t
  | CPi of binder * eff_row * tm
  | CLam of binder * tm
  | CApp of tm * qty * tm
  | CLet of { var : Symbol.t; qty : qty; ty : tm; rhs : tm; body : tm }
  | CLetRec of (Symbol.t * tm * tm) list * tm
  | CJoin of {
      label : Symbol.t;
      params : (Symbol.t * qty * tm) list;
      join_ty : tm;
      join_eff : eff_row;
      join_body : tm;
      rest : tm;
    }
  | CJump of Symbol.t * tm list
  | CTupleTy of tm list
  | CTuple of tm list
  | CTupleProj of tm * int
  | CTyCon of Symbol.t * level list * tm list
  | CDataCon of Symbol.t * tm list * tm list
  | CStruct of Symbol.t * tm list * tm list
  | CProj of { target : tm; struct_sym : Symbol.t; field_idx : int }
  | CMatch of {
      scrut : tm;
      scrut_ty : tm;
      motive : tm;
      branches : c_branch list;
      impossible_ctors : (Symbol.t * impossibility_witness) list;
    }
  | CMatchLit of { scrut : tm; ty : tm; cases : (Literal.t * tm) list; default : tm }
  | CPerform of { eff_sym : Symbol.t; eff_args : tm list; op_idx : int; args : tm list }
  | CHandle of {
      handlers : c_eff_handler list;
      body : tm;
      body_ty : tm;
      ans_ty : tm;
      ret_var : Symbol.t;
      ret_body : tm;
    }
  | CMask of { skip : int; eff_sym : Symbol.t; eff_args : tm list; body : tm }
  | CIntrinsic of Intrinsic_id.t * level list * tm list

and c_branch = { ctor_sym : Symbol.t; bound_vars : (Symbol.t * qty * tm) list; rhs : tm }

and c_eff_handler = {
  tier : handler_tier;
  eff_sym : Symbol.t;
  eff_args : tm list;
  ops : c_handler_op list;
}

and c_handler_op = {
  op_idx : int;
  params : (Symbol.t * tm) list;
  k_mode : op_cont_mode;
  body : tm;
}

type operation = { op_sym : Symbol.t; op_ty : tm }

type field = {
  field_name : string;
  field_sym : Symbol.t option;
  field_binder : binder;
  field_default : tm option;
}

type constructor = {
  ctor_sym : Symbol.t;
  ctor_implicits : binder list;
  ctor_args : binder list;
  ctor_record : field list option;
  ctor_ret : tm;
}

type nominal_kind =
  | Abstract
  | Enum of constructor list
  | Struct of field list
  | Trait of field list
  | Effect of operation list

type nominal = {
  nominal_sym : Symbol.t;
  nominal_params : binder list;
  nominal_sort : sort;
  nominal_kind : nominal_kind;
  nominal_opaque : bool;
  nominal_span : Span.t;
}

type definition = {
  def_sym : Symbol.t;
  def_ty : tm;
  def_body : tm option;
  def_eff : eff_row;
  def_transparent : bool;
  def_is_value : bool;
  def_intrinsic : Intrinsic_id.t option;
  def_span : Span.t;
}

type modul = { module_path : string list; defs : definition list; nominals : nominal list }

let empty_row : eff_row = { eff_items = []; eff_tail = None }

let is_empty_row (r : eff_row) = r.eff_items = [] && r.eff_tail = None
let qty_equal (a : qty) b = a = b
let sort_equal (a : sort) b = a = b
