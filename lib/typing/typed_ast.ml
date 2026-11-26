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
  | E_type of Core_ast.typ * typ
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
  | P_annot of pattern * Core_ast.typ
  | P_tuple of pattern list
  | P_record of (Core_ast.name * pattern) list
  | P_row_record of (Core_ast.name * pattern) list * pattern option

type pattern_rhs = Synonym of pattern | View of bool * expr

type declaration =
  | Value of Core_ast.visibility * binding
  | Pattern of Core_ast.decl * typ * pattern_rhs
  | Static of Core_ast.decl

type program = declaration list

let at span typ node = { node; span; typ }
let expr_type (e : expr) = e.typ
let pattern_type (p : pattern) = p.typ

(** Every variable bound by a pattern, in left-to-right order. The type of a binding is
    the node type of its [P_var]. *)
let rec pattern_bindings (pattern : pattern) : (Core_ast.name * typ) list =
  let of_option = function None -> [] | Some p -> pattern_bindings p in
  match pattern.node with
  | P_wild | P_literal _ | P_type _ -> []
  | P_var name -> [ (name, pattern.typ) ]
  | P_con (_, patterns) | P_tuple patterns -> List.concat_map pattern_bindings patterns
  | P_variant (_, payload) -> of_option payload
  | P_variant_peel (_, inner) -> pattern_bindings inner
  | P_annot (inner, _) -> pattern_bindings inner
  | P_record fields -> List.concat_map (fun (_, p) -> pattern_bindings p) fields
  | P_row_record (fields, tail) ->
      List.concat_map (fun (_, p) -> pattern_bindings p) fields @ of_option tail
