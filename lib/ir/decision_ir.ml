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
type constructor = { tag : int; arity : int; name : string; erased : bool }
type test = Literal_is of Core_ast.literal | Tag_is of int | Poly_is of Symbol.t

type projection =
  | Tuple_item of int
  | Field of Symbol.t * int (* zero-based shadow depth *)
  | Constructor_arg of int * int (* arity, index; index is 0-based *)
  | Payload
  | Row_rest of Symbol.t list
  | Peel of Symbol.t

type expr = { node : node; span : Span.t }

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
  | Fail of string

type top = Builtin of global * string * Span.t | Bindings of bool * (global * expr) list
type modul = { name : string; declarations : top list }

let at span node = { node; span }
