(** Deterministic core decision IR shared by the pattern compiler and every backend.

    All surface patterns are lowered upstream into explicit tag/literal/poly-variant
    tests, projections, view applications and join-based branching. A compiled expression
    therefore contains no residual pattern matching: ANF lowering and the layer-1
    interpreter only need the constructors defined here.

    Identifiers have two provenances:

    - locals, join labels and memo slots allocated while compiling a single expression use
      a monotonic nonnegative counter (owned by the producer, {!Pattern});
    - temporaries invented by ANF lowering use negative identifiers, so they can never
      collide with a source-level identifier.

    Every expression carries the source span it was derived from so later stages can
    report runtime diagnostics without consulting the surface AST. *)

type local = int
type global = string * string
(* [global] is [(module name, binding name)]. *)

type variable = Local of local | Global of global

type constructor = {
  tag : int;
  arity : int;
      (* Physical runtime arity: the payload tuple passed to the value constructor. *)
  source_arity : int;
      (* Surface constructor arity. Dictionary evidence packed in front of the payload
         does not count here, so coverage and pattern matching can keep using it. *)
  name : string;
  erased : bool;
}

type test =
  | Literal_is of Core_ast.literal
  | Tag_is of int
  | Poly_is of Symbol.t
  | Typerep_is_con of int
    (* Zero-argument leaf type by stamp; the printed name is irrelevant to identity. *)
  | Typerep_is_app
  | Typerep_is_row_type of Symbol.t list
(* Exact canonical field-label sequence of a closed [Row RType]. *)

(** First-order type pattern used by open-dispatch node selection. Variables are canonical
    de Bruijn indices assigned by first occurrence in the node tuple. *)
type type_pattern =
  | TP_var of int
  | TP_con of int * string
  | TP_app of type_pattern * type_pattern
  | TP_row_type of (string * type_pattern) list
  | TP_row_proto of type_pattern list

type dispatch_entry = {
  node : type_pattern list;
  handler : global;
  override : bool;
      (* At most one override per node; it replaces the base/extension handler. *)
}

type projection =
  | Tuple_item of int
  | Field of Symbol.t * int (* zero-based shadow depth *)
  | Constructor_arg of int * int (* arity, index; index is 0-based *)
  | Payload
  | Row_rest of Symbol.t list
  | Peel of Symbol.t
  | Typerep_app_fun
  | Typerep_app_arg
  | Typerep_row_item of int
    (* [RRowType]: the field's type rep; [RRowProto]: the protocol rep, both by the
         canonical row index. *)
  | Typerep_row_type_field of Symbol.t
  | Typerep_row_type_rest of Symbol.t
  | Any_rep
  | Any_dicts
  | Any_payload
  | Typerep_row_proto_remove of expr
(* Protocol witness. Used as [Project (Typerep_row_proto_remove witness, row)]:
         the witness is evaluated first, then the row it is removed from. *)

and expr = { node : node; span : Span.t }

and node =
  | Var of variable
  | Literal of Core_ast.literal
  | Constructor of constructor
  | Tuple of expr list
  | Array of expr list
  | Record of (Symbol.t * expr) list
  | Row_extend of (Symbol.t * expr) list * expr
  | Row_update of expr * (Symbol.t * expr) list
  | Row_remove of expr * Symbol.t
  | Make_dict of expr list * expr list
    (* Superclass thunks then method values. Supers are wrapped in a [once_cell] by the
       runtime and are never forced while the dictionary is being built. *)
  | Make_rec_dict of local * (local * expr) list * expr list * expr list
    (* A dictionary whose members may capture [local], the dictionary currently under
       construction. The second list binds lazily cached subdictionaries: each
       [(slot, expr)] allocates an internal [once_cell] initialized by [expr] in the
       same recursive scope. The final two lists contain lambdas for supers and
       methods. No body is evaluated while the dictionary is built, and the finished
       dictionary is published to the self slot before the node returns. *)
  | Method_stub of global * local list
    (* A stateless method reference: the runtime resolves [global] in the *current* world
       and applies the captured evidence values, so a hot-patched implementation takes
       effect for dictionaries retained from an older world. *)
  | Dict_super of expr * int
  | Dict_method of expr * int
  | Make_once of expr
  | Force_once of expr
  | Row_dict_empty
  | Row_dict_extend of Symbol.t * expr * expr
    (* Field dictionary, then the tail row dictionary. *)
  | Row_dict_super of expr * int
  | Row_dict_field of Symbol.t * expr
  | Row_dict_rest of Symbol.t * expr
  | Typerep_con of int * string
    (* Nominal constructor: [TypeRep.id] identity is the stamp; the name is display only. *)
  | Typerep_app of expr * expr
  | Typerep_row_type of (Symbol.t * expr) list
    (* Closed [Row RType]; the runtime stable-sorts by UTF-8 label. *)
  | Typerep_row_proto of expr list
    (* Closed [Row RProto]; the runtime sorts by [id] and removes duplicates. *)
  | Typerep_row_type_extend of Symbol.t * expr * expr
    (* Label, field rep, tail row rep. *)
  | Typerep_row_proto_extend of expr * expr (* Protocol rep, tail protocol row rep. *)
  | Typerep_same of expr * expr (* Bool: identity of two closed type representations. *)
  | Proto_dict_empty
  | Proto_dict_extend of expr * expr * expr
    (* Protocol rep, entry dictionary, tail protocol dictionary. *)
  | Proto_dict_find of expr * expr
    (* Protocol rep, protocol dictionary; the row is keyed by [TypeRep.id]. *)
  | Proto_dict_remove of expr * expr
  | Poly of Symbol.t * expr
  | Inject of Symbol.t * expr
  | Project of projection * expr
  | Neg of expr
  | Apply of expr * expr
  | Seq of expr * expr
  | If of expr * expr * expr
  | Test of test * expr * expr * expr
  | Fun of local * expr
  | Let of local * expr * expr
  | Let_group of bool * (local * expr) list * expr
  | Join of local * expr * expr
    (* label, target evaluated in the incoming lexical scope, main term *)
  | Jump of local
  | Memo_scope of local * expr
  | Memo_apply of local * int * global * expr
    (* memo slot, match-local view slot, view binding, argument *)
  | Dispatch of int * expr list * expr list * expr list
    (* dispatch id, dispatched type representations, original evidence arguments, value
       arguments. Stage one selects the unique minimal node; stage two runs its handler. *)
  | Fail of string

type top =
  | Builtin of global * string * Span.t
  | Bindings of bool * (global * expr) list
  | Dictionaries of (global * expr) list
  | Dispatch_table of int * dispatch_entry list
(* Two-step module initialization. Every slot is allocated before any body runs;
       the bodies are then evaluated and published strictly in declaration order.
       Dispatch tables from every module are aggregated before any body runs. *)

type modul = { name : string; declarations : top list }

let at span node = { node; span }
