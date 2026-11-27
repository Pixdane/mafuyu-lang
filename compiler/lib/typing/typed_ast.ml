(** Typed surface AST produced by {!Infer}.

    Every expression and pattern node keeps its source span, the resolved {!Types.t}
    assigned to it and the full tree of typed sub-nodes. Nothing is erased: literals,
    qualified names, labels, annotations and pattern shapes are all preserved so later
    phases can lower the tree without looking at the untyped AST again. *)

type typ = Types.t
type 'a located = { node : 'a; span : Span.t; typ : typ }

type expr = expr_node located

and expr_node =
  | E_var of Core_ast.qname
  | E_con of Core_ast.qname
  | E_literal of Core_ast.literal
  | E_variant of Core_ast.name
  | E_type of Core_ast.typ * typ * Evidence.slot
      (** [type tau] evaluates to the runtime [VTypeRep] for [tau]. The slot is the
          [TypeRep tau] proof (always a runtime slot); lowering reads it after the solver
          has resolved it. The resolved [typ] is kept for static subject tracking. *)
  | E_annot of expr * Core_ast.typ
  | E_tuple of expr list
  | E_record of (Core_ast.name * expr) list
  | E_row_empty
  | E_row_extend of expr * (Core_ast.name * expr) list
  | E_row_update of expr * (Core_ast.name * expr) list
  | E_row_remove of expr * Core_ast.name
  | E_select of expr * Core_ast.name
  | E_apply of expr * expr
  | E_variant_inject of Core_ast.name * expr
  | E_neg of expr
  | E_seq of expr * expr
  | E_if of expr * expr * expr
  | E_fun of pattern * expr
  | E_match of expr * arm list
  | E_let of let_group * expr
  | E_evidence_apply of expr * Evidence.slot list
      (** Apply the still-pending dictionaries of an instantiated scheme. Every slot is
          non-zero; zero runtime-slot proofs are erased during inference. *)
  | E_evidence_fun of int list * expr
      (** Abstract the given evidence ids as leading dictionary parameters. *)
  | E_evidence of Evidence.slot
      (** A resolved evidence value, read from a slot after solving. *)

and arm = { arm_vars : Core_ast.qvar list; arm_pattern : pattern; arm_body : expr }
and let_group = { recursive : bool; bindings : binding list }

and binding = {
  name : Core_ast.name;
  scheme : typ;
  value : expr;
  span : Span.t;
  core : Core_ast.binding;
}

and pattern = pattern_node located

and pattern_node =
  | P_wild
  | P_var of Core_ast.name
  | P_literal of Core_ast.literal
  | P_con of Core_ast.qname * pattern list
  | P_variant of Core_ast.name * pattern option
  | P_variant_peel of Core_ast.name * pattern
  | P_type of Core_ast.typ
      (** A [type] pattern outside a reflection match (rejected by inference). *)
  | P_reflect of reflect
      (** A branch of [match type ...]: a first-order reflected type shape. Each
          existential binder of the branch receives a local [TypeRep] dictionary whose
          evidence id is listed in [reflect_evidence]. *)
  | P_any of any_pattern
      (** The unique complete [Any] unpacking pattern [Any (type t, payload)]. *)
  | P_annot of pattern * Core_ast.typ
  | P_tuple of pattern list
  | P_record of (Core_ast.name * pattern) list
  | P_row_record of (Core_ast.name * pattern) list * pattern option
  | P_evidence of int list * pattern
      (** Sealed GADT dictionary payload: [P_evidence (ids, P_con ...)] extracts one
          dictionary per id from the leading payload slots, in declaration order. *)

and reflect = {
  reflect_typ : typ;
      (** Resolved reflected type shape. Any [TSkolem] it contains was introduced by the
          branch's own quantifiers; outer type variables are rejected upstream. *)
  reflect_kind : Types.kind;  (** Kind of the reflected type. *)
  reflect_subject : Types.kind option;
      (** Kind of the known static subject when the scrutinee is a direct [type tau];
          [None] means an arbitrary [TypeId] value, which always needs a fallback. *)
  reflect_evidence : (int * typ) list;
      (** [(evidence id, binder type)] in deterministic pre-order; lowering projects the
          corresponding [VTypeRep] subterm for each id. *)
}

and any_pattern = {
  any_rep : int;  (** Evidence id of the injected [TypeRep t] proof (from [VAny.rep]). *)
  any_dicts : int;
      (** Evidence id of [Impls t row], bound to the original protocol dictionary. *)
  any_payload : pattern;  (** Payload pattern; its type is the existential skolem [t]. *)
}

type pattern_rhs = Synonym of pattern | View of bool * expr

type declaration =
  | Value of Core_ast.visibility * binding
  | Pattern of Core_ast.decl * typ * pattern_rhs
  | Static of Core_ast.decl

type program = declaration list

let at span typ node = { node; span; typ }
let expr_type (e : expr) = e.typ
let pattern_type (p : pattern) = p.typ

(** Visit every evidence use slot reachable from an expression, including slots inside
    nested bindings, match arms and function bodies. Instance-level dictionary caches and
    the lowering pass use this to find all sites that still need a runtime dictionary. *)
let rec iter_evidence_slots f (expression : expr) =
  let visit = iter_evidence_slots f in
  match expression.node with
  | E_var _ | E_con _ | E_literal _ | E_variant _ | E_row_empty -> ()
  | E_type (_, _, slot) -> f slot
  | E_annot (inner, _) -> visit inner
  | E_tuple elements -> List.iter visit elements
  | E_record fields -> List.iter (fun (_, value) -> visit value) fields
  | E_row_extend (base, fields) | E_row_update (base, fields) ->
      visit base;
      List.iter (fun (_, value) -> visit value) fields
  | E_row_remove (base, _) | E_select (base, _) -> visit base
  | E_apply (function_, argument) ->
      visit function_;
      visit argument
  | E_variant_inject (_, payload) -> visit payload
  | E_neg inner -> visit inner
  | E_seq (first, second) ->
      visit first;
      visit second
  | E_if (condition, then_, else_) ->
      visit condition;
      visit then_;
      visit else_
  | E_fun (_, body) -> visit body
  | E_match (scrutinee, arms) ->
      visit scrutinee;
      List.iter (fun (arm : arm) -> visit arm.arm_body) arms
  | E_let (group, body) ->
      List.iter (fun (binding : binding) -> visit binding.value) group.bindings;
      visit body
  | E_evidence_apply (function_, slots) ->
      visit function_;
      List.iter f slots
  | E_evidence slot -> f slot
  | E_evidence_fun (_, body) -> visit body

(** Every variable bound by a pattern, in left-to-right order. The type of a binding is
    the node type of its [P_var]. *)
let rec pattern_bindings (pattern : pattern) : (Core_ast.name * typ) list =
  let of_option = function None -> [] | Some p -> pattern_bindings p in
  match pattern.node with
  | P_wild | P_literal _ | P_type _ | P_reflect _ -> []
  | P_var name -> [ (name, pattern.typ) ]
  | P_con (_, patterns) | P_tuple patterns -> List.concat_map pattern_bindings patterns
  | P_variant (_, payload) -> of_option payload
  | P_variant_peel (_, inner) -> pattern_bindings inner
  | P_annot (inner, _) -> pattern_bindings inner
  | P_record fields -> List.concat_map (fun (_, p) -> pattern_bindings p) fields
  | P_evidence (_, inner) -> pattern_bindings inner
  | P_any any -> pattern_bindings any.any_payload
  | P_row_record (fields, tail) ->
      List.concat_map (fun (_, p) -> pattern_bindings p) fields @ of_option tail
