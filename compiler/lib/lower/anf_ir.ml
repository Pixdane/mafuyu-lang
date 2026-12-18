(* Layer 3 §3: strict left-to-right effectful ANF.

   This is the shared lowering target for both backends:
   - the live register bytecode VM (`compiler/lib/vm/`);
   - the native OCaml 5 code generator (`compiler/lib/ocaml_backend/`).

   All `Handle` handlers are flat multi-effect bundles with one tier and one
   continuation mode per operation branch.  `Erase` has already removed every
   `QZero` value and every type-level subterm, so `Anf_ir` contains only
   runtime data and runtime control flow. *)

type anf_atom =
  | AVar    of Symbol.t
  | ALit    of Literal.t
  | AGlobal of Symbol.t * Digest.t
      (** Reference to a top-level function or value.  The digest is the
          deterministic ABI hash of the referenced definition's type
          signature (for a state, its declared slot type). *)

type anf_handler_tier =
  | Anf_tier_tail_ops
  | Anf_tier_abort
  | Anf_tier_ctl_scoped
  | Anf_tier_ctl_detached

type anf_k_kind =
  | Anf_k_unused
  | Anf_k_tail     of Symbol.t
  | Anf_k_scoped   of Symbol.t
  | Anf_k_detached of Symbol.t

(** Expressions are in ANF: every effectful operation is a [comp] bound by an
    [ALet] (or performed in tail position); operands of every [comp] are
    atoms, and evaluation order is strictly left-to-right. *)
type anf_expr =
  | AReturn of anf_atom
  | ALet    of Symbol.t * anf_comp * anf_expr
  | AJoin   of {
      label : Symbol.t;
      params : Symbol.t list;
      join_body : anf_expr;   (** tail position: reached only via [AJump] *)
      rest : anf_expr;        (** tail position of the join installation *)
    }
  | AJump   of Symbol.t * anf_atom list
  | ASwitch of {
      scrut : anf_atom;
      cases : (int * anf_expr) list;   (** constructor tag -> branch *)
      default : anf_expr option;
    }
  | ASwitchNat of {
      scrut : anf_atom;
      zero_case : anf_expr;
      succ_var : Symbol.t;   (** predecessor bound in [succ_case] *)
      succ_case : anf_expr;
    }
  | ASwitchLit of {
      scrut : anf_atom;
      cases : (Literal.t * anf_expr) list;
      default : anf_expr option;
    }

(** Primitive computations.  Their result is produced as a value; every
    [ALet] binds it to a symbol. *)
and anf_comp =
  | CAtom        of anf_atom
  | CCall        of {
      fn : anf_atom;
      args : anf_atom list;
      is_tail : bool;
        (** true exactly in tail position of an [anf_fun_decl] body and of
            both [AJoin] bodies. *)
    }
  | CMakeClosure of {
      fn : Symbol.t;
      captures : anf_atom list;
        (** Closure allocation.  [fn] is a lifted top-level [anf_fun_decl]
            whose parameter list starts with the capture parameters (one per
            element of [captures]), followed by the lambda's own parameters.
            Calling the closure supplies only the lambda's own arguments; the
            runtime prepends the captured values. *)
    }
  | CMakeTuple of anf_atom list
  | CTupleProj of { target : anf_atom; idx : int }
  | CMakeStruct of Symbol.t * anf_atom list
      (** Nominal struct (or trait dictionary) construction.  Arguments are
          the retained nominal index arguments followed by the retained
          [QOmega] fields, in declaration order.  When the nominal is marked
          [Unboxed_single], the single argument is the value itself. *)
  | CMakeCtor of {
      ctor : Symbol.t;
      tag : int;        (** constructor tag within its enum declaration *)
      unboxed : bool;   (** true iff the enum nominal is [Unboxed_single] *)
      args : anf_atom list;
        (** retained constructor implicit indices followed by retained
            [QOmega] payload arguments *)
    }
  | CField of {
      target : anf_atom;
      idx : int;        (** runtime field index (retained indices included) *)
      unboxed : bool;   (** true iff the nominal struct is [Unboxed_single] *)
    }
  | CCtorField of {
      target : anf_atom;
      ctor_tag : int;
      idx : int;        (** runtime constructor argument index *)
      unboxed : bool;
    }
      (** Projection of a constructor argument inside an [ASwitch] branch.
          For an unboxed single-constructor enum, [idx] is 0 and the value is
          the target itself. *)
  | CPerform of { eff_sym : Symbol.t; op_idx : int; args : anf_atom list }
  | CHandle of anf_handler_bundle
  | CMask of {
      skip : int;
      eff_sym : Symbol.t;
      body_fn : Symbol.t;
      captures : anf_atom list;
        (** [body_fn] is a lifted thunk with parameters
            [captures] followed by the unit parameter; the runtime invokes it
            with the captured values and unit. *)
    }
  | CIntrinsic of Intrinsic_id.t * anf_atom list
  | CExtOcaml of { raw_code : string; args : anf_atom list }
  | CNatSucc of anf_atom
      (** Runtime [Z.succ] on the [`Nat] representation. *)

and anf_handler_bundle = {
  handlers : anf_eff_handler list;
  body_expr : anf_expr;
  ret_var : Symbol.t;
  ret_expr : anf_expr;
}

and anf_eff_handler = {
  tier : anf_handler_tier;
  eff_sym : Symbol.t;
  ops : anf_handler_op list;
}

and anf_handler_op = {
  op_idx : int;
  k_kind : anf_k_kind;
  params : Symbol.t list;
  op_body : anf_expr;
}

(** Runtime representation metadata for one nominal type.

    [Unboxed_single] is used for non-recursive, non-GADT-narrowed nominal
    structs/enums whose erased representation is exactly one [QOmega] field
    (or one constructor with exactly one runtime argument): the runtime value
    is that field itself with zero wrapper header.  [Boxed_struct] records the
    number of retained nominal index arguments and retained fields;
    [Boxed_enum] records constructor tags and runtime arities. *)
type constructor_layout = {
  ctor_sym : Symbol.t;
  ctor_tag : int;
  ctor_arity : int;
}

type type_layout =
  | Unboxed_single
  | Boxed_struct of { runtime_indices : int; runtime_fields : int }
  | Boxed_enum of { ctors : constructor_layout list; gadt_narrowed : bool }
  | Abstract_layout

type anf_fun_decl = {
  sym : Symbol.t;
  abi_hash : Digest.t;
  params : Symbol.t list;
  body : anf_expr;
}

(** `(state_symbol, abi_hash, initialiser_expression)`; the initialiser is a
    value expression evaluated once at module initialisation. *)
type anf_state_decl = Symbol.t * Digest.t * anf_expr

type modul = {
  module_path : string list;
  funs : anf_fun_decl list;
  states : anf_state_decl list;
  layouts : (Symbol.t * type_layout) list;
}

let layout_of (m : modul) sym =
  List.assoc_opt sym m.layouts

let is_unboxed_single = function
  | Unboxed_single -> true
  | Boxed_struct _ | Boxed_enum _ | Abstract_layout -> false
