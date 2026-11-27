(* Surface_ast -> Core_ast lowering.

   The transformations implemented here are exactly the six rules from
   SYNTAX_DRAFT.md §4; everything else is a structure-preserving conversion.
   Builtin declarations are gated here rather than in the parser so that the
   desugarer remains the single authority for standard-library bootstrapping. *)

open Surface_ast
module C = Core_ast

let ( let* ) (r : ('a, Diagnostic.t) result) (f : 'a -> ('b, Diagnostic.t) result) :
    ('b, Diagnostic.t) result =
  match r with Ok value -> f value | Error diagnostic -> Error diagnostic

let map_result (f : 'a -> ('b, Diagnostic.t) result) (values : 'a list) :
    ('b list, Diagnostic.t) result =
  let rec loop acc = function
    | [] -> Ok (List.rev acc)
    | value :: rest -> (
        match f value with Ok value -> loop (value :: acc) rest | Error _ as e -> e
      )
  in
  loop [] values

let intern = Symbol.intern
let conv_qname (q : qname) : C.qname = List.map intern q

let conv_visibility (v : visibility) : C.visibility =
  match v with
  | Private -> C.Private
  | Public -> C.Public
  | Public_opaque -> C.Public_opaque

(* Numeric literals keep their exact surface lexeme; only the core form drops
   the visual grouping underscores. *)
let normalize_number (text : string) : string =
  if not (String.contains text '_') then text
  else
    let buffer = Buffer.create (String.length text) in
    String.iter (fun c -> if c <> '_' then Buffer.add_char buffer c) text;
    Buffer.contents buffer

let conv_literal (l : literal) : C.literal =
  match l with
  | L_unit -> C.L_unit
  | L_bool b -> C.L_bool b
  | L_int text -> C.L_int (normalize_number text)
  | L_float text -> C.L_float (normalize_number text)
  | L_string text -> C.L_string text

let rec conv_kind (k : kind) : C.kind =
  match k with
  | K_type -> C.K_type
  | K_constraint -> C.K_constraint
  | K_row -> C.K_row
  | K_traits -> C.K_traits
  | K_user q -> C.K_user (conv_qname q)
  | K_arrow (a, b) -> C.K_arrow (conv_kind a, conv_kind b)

let conv_qvar ((name, kind) : qvar) : C.qvar = (intern name, Option.map conv_kind kind)

(* Rule 5: inline [nominal] and [+/-] metadata.  Parameters of an opaque
   declaration default to nominal/invariant; explicit variance still wins. *)
let conv_ty_param ~opaque (p : ty_param) : C.ty_param =
  let param_role = if p.param_nominal || opaque then C.Nominal else C.Infer_role in
  let param_variance =
    match p.param_variance with
    | Some Covariant -> C.Covariant
    | Some Contravariant -> C.Contravariant
    | None -> if opaque then C.Invariant else C.Infer
  in
  {
    C.param_name = intern p.param_name;
    C.param_kind = Option.map conv_kind p.param_kind;
    C.param_role;
    C.param_variance;
  }

let option_exists f = function None -> false | Some x -> f x
let binds name = List.exists (fun (binder, _) -> String.equal name binder)

(* The membership binder scopes over its predicate, not the row it ranges over. *)
let rec occurs_free_typ name (t : typ) =
  match t.node with
  | T_var n -> String.equal n name
  | T_con _ | T_unit -> false
  | T_tuple ts -> List.exists (occurs_free_typ name) ts
  | T_app (f, a) | T_arrow (f, a) -> occurs_free_typ name f || occurs_free_typ name a
  | T_forall (qvars, body) -> (not (binds name qvars)) && occurs_free_typ name body
  | T_qualified (constraints, body) ->
      List.exists (occurs_free_constraint name) constraints || occurs_free_typ name body
  | T_record (fields, tail) ->
      List.exists (fun (_, t) -> occurs_free_typ name t) fields
      || option_exists (occurs_free_typ name) tail
  | T_variant (branches, tail) ->
      List.exists
        (fun (_, payload) -> option_exists (occurs_free_typ name) payload)
        branches
      || option_exists (occurs_free_typ name) tail
  | T_row (items, tail) ->
      occurs_free_row_items name items || option_exists (occurs_free_typ name) tail
  | T_kinded (typ, _) -> occurs_free_typ name typ

and occurs_free_row_items name = function
  | Row_fields fields -> List.exists (fun (_, t) -> occurs_free_typ name t) fields
  | Row_traits ts -> List.exists (occurs_free_typ name) ts

and occurs_free_constraint name (c : constraint_) =
  match c.node with
  | C_pred t -> occurs_free_typ name t
  | C_lacks (row, lacks) -> String.equal name row || occurs_free_lacks name lacks
  | C_forall (qvars, constraints, body) ->
      (not (binds name qvars))
      && (List.exists (occurs_free_constraint name) constraints
         || occurs_free_typ name body
         )
  | C_row_fields (member, pred, row) ->
      occurs_free_typ name row
      || ((not (String.equal name member)) && occurs_free_typ name pred)

and occurs_free_lacks name = function
  | Lacks_single t -> occurs_free_typ name t
  | Lacks_set ts -> List.exists (occurs_free_typ name) ts

(* Rule 3: [forall t in r. C t1..tk t] becomes [C_row_fields (C t1..tk) r].
   The final argument must be the bare member variable, and that variable must
   not be free in the head or in any earlier argument. *)
let strip_row_member (member : name) (predicate : typ) : (typ, Diagnostic.t) result =
  let wrong_final span =
    Error
      (Diagnostic.make Diagnostic.Desugar span
         (Printf.sprintf "row member constraint must end with the bare type variable '%s'"
            member
         )
      )
  in
  match predicate.node with
  | T_app (prefix, { node = T_var final; _ }) when String.equal final member ->
      if occurs_free_typ member prefix then
        Error
          (Diagnostic.make Diagnostic.Desugar prefix.span
             (Printf.sprintf
                "type variable '%s' must not occur in the head or earlier arguments of a \
                 row member constraint"
                member
             )
          )
      else Ok prefix
  | T_app (_, final) -> wrong_final final.span
  | _ -> wrong_final predicate.span

let rec conv_typ (t : typ) : (C.typ, Diagnostic.t) result =
  let at = C.at t.span in
  match t.node with
  | T_var n -> Ok (at (C.T_var (intern n)))
  | T_con q -> Ok (at (C.T_con (conv_qname q)))
  | T_unit -> Ok (at (C.T_con [ intern "Unit" ]))
  | T_tuple ts ->
      let* ts = map_result conv_typ ts in
      Ok (at (C.T_tuple ts))
  | T_app (f, a) ->
      let* f = conv_typ f in
      let* a = conv_typ a in
      Ok (at (C.T_app (f, a)))
  | T_arrow (a, b) ->
      (* Rule: arrows normalize to ((->) a) b. *)
      let* a = conv_typ a in
      let* b = conv_typ b in
      let con = at (C.T_con [ intern "->" ]) in
      Ok (at (C.T_app (at (C.T_app (con, a)), b)))
  | T_forall (qvars, body) ->
      let* body = conv_typ body in
      Ok (at (C.T_forall (List.map conv_qvar qvars, body)))
  | T_qualified (constraints, body) ->
      let* constraints = map_result conv_constraint constraints in
      let* body = conv_typ body in
      Ok (at (C.T_qualified (constraints, body)))
  | T_record (fields, tail) ->
      (* Rule 1: #{ x : Int | r } -> Rec { x : Int | r }. *)
      let* fields = conv_fields fields in
      let* tail = conv_opt_typ tail in
      let row = at (C.T_row (C.Row_fields fields, tail)) in
      Ok (at (C.T_app (at (C.T_con [ intern "Rec" ]), row)))
  | T_variant (branches, tail) ->
      (* Rule 2: [ `Ok a | r ] -> Variant { Ok : a | r }.  A payload-less
         branch is represented by Unit. *)
      let unit_type = at (C.T_con [ intern "Unit" ]) in
      let* fields =
        map_result
          (fun (name, payload) ->
            match payload with
            | None -> Ok (intern name, unit_type)
            | Some payload ->
                let* payload = conv_typ payload in
                Ok (intern name, payload)
          )
          branches
      in
      let* tail = conv_opt_typ tail in
      let row = at (C.T_row (C.Row_fields fields, tail)) in
      Ok (at (C.T_app (at (C.T_con [ intern "Variant" ]), row)))
  | T_row (items, tail) ->
      let* items = conv_row_items items in
      let* tail = conv_opt_typ tail in
      Ok (at (C.T_row (items, tail)))
  | T_kinded (typ, kind) ->
      let* typ = conv_typ typ in
      Ok (at (C.T_kinded (typ, conv_kind kind)))

and conv_opt_typ (t : typ option) : (C.typ option, Diagnostic.t) result =
  match t with
  | None -> Ok None
  | Some t ->
      let* t = conv_typ t in
      Ok (Some t)

and conv_fields (fields : (name * typ) list) :
    ((C.name * C.typ) list, Diagnostic.t) result =
  map_result
    (fun (name, t) ->
      let* t = conv_typ t in
      Ok (intern name, t)
    )
    fields

and conv_row_items (items : row_items) : (C.row_items, Diagnostic.t) result =
  match items with
  | Row_fields fields ->
      let* fields = conv_fields fields in
      Ok (C.Row_fields fields)
  | Row_traits ts ->
      let* ts = map_result conv_typ ts in
      Ok (C.Row_traits ts)

and conv_constraint (c : constraint_) : (C.constraint_, Diagnostic.t) result =
  let at = C.at c.span in
  match c.node with
  | C_pred t ->
      let* t = conv_typ t in
      Ok (at (C.C_pred t))
  | C_lacks (name, lacks) ->
      let* lacks = conv_lacks lacks in
      Ok (at (C.C_lacks (intern name, lacks)))
  | C_forall (qvars, constraints, body) ->
      let* constraints = map_result conv_constraint constraints in
      let* body = conv_typ body in
      Ok (at (C.C_forall (List.map conv_qvar qvars, constraints, body)))
  | C_row_fields (member, predicate, row) ->
      let* predicate = strip_row_member member predicate in
      let* predicate = conv_typ predicate in
      let* row = conv_typ row in
      Ok (at (C.C_row_fields (predicate, row)))

and conv_lacks (lacks : lacks) : (C.typ list, Diagnostic.t) result =
  match lacks with
  | Lacks_single t ->
      let* t = conv_typ t in
      Ok [ t ]
  | Lacks_set ts -> map_result conv_typ ts

let rec conv_pattern (p : pattern) : (C.pattern, Diagnostic.t) result =
  let at = C.at p.span in
  match p.node with
  | P_wild -> Ok (at C.P_wild)
  | P_var n -> Ok (at (C.P_var (intern n)))
  | P_literal l -> Ok (at (C.P_literal (conv_literal l)))
  | P_con (q, patterns) ->
      let* patterns = map_result conv_pattern patterns in
      Ok (at (C.P_con (conv_qname q, patterns)))
  | P_poly (name, pattern) ->
      let* pattern = conv_opt_pattern pattern in
      Ok (at (C.P_variant (intern name, pattern)))
  | P_peel (name, pattern) ->
      let* pattern = conv_pattern pattern in
      Ok (at (C.P_variant_peel (intern name, pattern)))
  | P_type t ->
      let* t = conv_typ t in
      Ok (at (C.P_type t))
  | P_annot (pattern, t) ->
      let* pattern = conv_pattern pattern in
      let* t = conv_typ t in
      Ok (at (C.P_annot (pattern, t)))
  | P_tuple patterns ->
      let* patterns = map_result conv_pattern patterns in
      Ok (at (C.P_tuple patterns))
  | P_record fields ->
      let* fields = conv_pattern_fields fields in
      Ok (at (C.P_record fields))
  | P_row_record (fields, tail) ->
      let* fields = conv_pattern_fields fields in
      let* tail = conv_opt_pattern tail in
      Ok (at (C.P_row_record (fields, tail)))

and conv_opt_pattern (p : pattern option) : (C.pattern option, Diagnostic.t) result =
  match p with
  | None -> Ok None
  | Some p ->
      let* p = conv_pattern p in
      Ok (Some p)

and conv_pattern_fields (fields : (name * pattern) list) :
    ((C.name * C.pattern) list, Diagnostic.t) result =
  map_result
    (fun (name, pattern) ->
      let* pattern = conv_pattern pattern in
      Ok (intern name, pattern)
    )
    fields

(* A surface parameter is a pattern with an optional type annotation. *)
let conv_param (span : Span.t) (param : param) : (C.pattern, Diagnostic.t) result =
  match param with
  | Param_name n -> Ok (C.at span (C.P_var (intern n)))
  | Param_wild -> Ok (C.at span C.P_wild)
  | Param_unit -> Ok (C.at span (C.P_literal C.L_unit))
  | Param_annot (pattern, t) ->
      let span = pattern.span in
      let* pattern = conv_pattern pattern in
      let* t = conv_typ t in
      Ok (C.at span (C.P_annot (pattern, t)))

let rec conv_expr (e : expr) : (C.expr, Diagnostic.t) result =
  let at = C.at e.span in
  match e.node with
  | E_var q -> Ok (at (C.E_var (conv_qname q)))
  | E_con q -> Ok (at (C.E_con (conv_qname q)))
  | E_literal l -> Ok (at (C.E_literal (conv_literal l)))
  | E_poly name -> Ok (at (C.E_variant (intern name)))
  | E_type t ->
      let* t = conv_typ t in
      Ok (at (C.E_type t))
  | E_annot (expr, t) ->
      let* expr = conv_expr expr in
      let* t = conv_typ t in
      Ok (at (C.E_annot (expr, t)))
  | E_tuple exprs ->
      let* exprs = map_result conv_expr exprs in
      Ok (at (C.E_tuple exprs))
  | E_list exprs ->
      (* List literals lower to qualified List.Nil / List.Cons applications,
         preserving source order.  No backend meaning is attached here. *)
      let* exprs = map_result conv_expr exprs in
      let nil = at (C.E_con [ intern "List"; intern "Nil" ]) in
      let cons = at (C.E_con [ intern "List"; intern "Cons" ]) in
      let rec build = function
        | [] -> nil
        | expr :: rest -> at (C.E_apply (at (C.E_apply (cons, expr)), build rest))
      in
      Ok (build exprs)
  | E_record fields ->
      let* fields = conv_expr_fields fields in
      Ok (at (C.E_record fields))
  | E_row_record (fields, tail) -> (
      (* #{ ... } construction: E_row_empty extended with the fields. *)
      let* fields = conv_expr_fields fields in
      let* tail = conv_opt_expr tail in
      match (fields, tail) with
      | [], None -> Ok (at C.E_row_empty)
      | _ ->
          let base = match tail with None -> at C.E_row_empty | Some tail -> tail in
          Ok (at (C.E_row_extend (base, fields)))
    )
  | E_row_update (record, fields) ->
      let* record = conv_expr record in
      let* fields = conv_expr_fields fields in
      Ok (at (C.E_row_update (record, fields)))
  | E_row_remove (record, name) ->
      let* record = conv_expr record in
      Ok (at (C.E_row_remove (record, intern name)))
  | E_select (record, name) ->
      let* record = conv_expr record in
      Ok (at (C.E_select (record, intern name)))
  | E_apply (f, arg) ->
      let* f = conv_expr f in
      let* arg = conv_expr arg in
      Ok (at (C.E_apply (f, arg)))
  | E_inject (name, expr) ->
      let* expr = conv_expr expr in
      Ok (at (C.E_variant_inject (intern name, expr)))
  | E_neg expr ->
      let* expr = conv_expr expr in
      Ok (at (C.E_neg expr))
  | E_binop (op, lhs, rhs) ->
      let* lhs = conv_expr lhs in
      let* rhs = conv_expr rhs in
      let op = at (C.E_var [ intern op ]) in
      Ok (at (C.E_apply (at (C.E_apply (op, lhs)), rhs)))
  | E_seq (first, second) ->
      let* first = conv_expr first in
      let* second = conv_expr second in
      Ok (at (C.E_seq (first, second)))
  | E_if (condition, then_, else_) ->
      let* condition = conv_expr condition in
      let* then_ = conv_expr then_ in
      let* else_ = conv_expr else_ in
      Ok (at (C.E_if (condition, then_, else_)))
  | E_fun (params, body) ->
      let* body = conv_expr body in
      conv_params ~span:e.span params body
  | E_match (scrutinee, arms) ->
      let* scrutinee = conv_expr scrutinee in
      let* arms = map_result conv_arm arms in
      Ok (at (C.E_match (scrutinee, arms)))
  | E_let (group, body) ->
      let* group = conv_let_group group in
      let* body = conv_expr body in
      Ok (at (C.E_let (group, body)))

and conv_opt_expr (e : expr option) : (C.expr option, Diagnostic.t) result =
  match e with
  | None -> Ok None
  | Some e ->
      let* e = conv_expr e in
      Ok (Some e)

and conv_expr_fields (fields : (name * expr) list) :
    ((C.name * C.expr) list, Diagnostic.t) result =
  map_result
    (fun (name, expr) ->
      let* expr = conv_expr expr in
      Ok (intern name, expr)
    )
    fields

(* Rule 6: surface parameters become nested unary E_fun nodes. *)
and conv_params ~span (params : param list) (body : C.expr) :
    (C.expr, Diagnostic.t) result =
  match params with
  | [] -> Ok body
  | param :: rest ->
      let* pattern = conv_param span param in
      let* body = conv_params ~span rest body in
      Ok (C.at span (C.E_fun (pattern, body)))

and conv_arm (arm : arm) : (C.arm, Diagnostic.t) result =
  let* pattern = conv_pattern arm.arm_pattern in
  let* body = conv_expr arm.arm_body in
  Ok
    {
      C.arm_vars = List.map conv_qvar arm.arm_vars;
      C.arm_pattern = pattern;
      C.arm_body = body;
    }

and conv_let_group (group : let_group) : (C.let_group, Diagnostic.t) result =
  let* bindings = map_result conv_binding group.bindings in
  Ok { C.recursive = group.recursive; C.bindings }

and conv_binding (binding : binding) : (C.binding, Diagnostic.t) result =
  let span = binding.bind_body.span in
  let* body = conv_expr binding.bind_body in
  let* body =
    match binding.bind_result with
    | None -> Ok body
    | Some result ->
        let* result = conv_typ result in
        Ok (C.at span (C.E_annot (body, result)))
  in
  let* value = conv_params ~span binding.bind_params body in
  let bind_fully_annotated =
    Option.is_some binding.bind_result
    && List.for_all
         (function
           | Param_annot _ | Param_unit -> true | Param_name _ | Param_wild -> false
           )
         binding.bind_params
  in
  Ok
    {
      C.bind_name = intern binding.bind_name;
      C.bind_value = value;
      C.bind_fully_annotated;
    }

let conv_use_item (item : use_item) : C.use_item =
  match item with
  | Use_value name -> C.Use_value (intern name)
  | Use_type (name, value) -> C.Use_type (intern name, value)

let conv_constructor (constructor : constructor) : (C.constructor, Diagnostic.t) result =
  match constructor with
  | Ctor (name, arguments) ->
      let* arguments = map_result conv_typ arguments in
      Ok (C.Ctor (intern name, arguments))
  | Gadt (name, t) ->
      let* t = conv_typ t in
      Ok (C.Gadt (intern name, t))

let conv_type_def ~opaque (def : type_def) : (C.type_def, Diagnostic.t) result =
  let* rhs =
    match def.type_rhs with
    | Record fields ->
        let* fields = conv_fields fields in
        Ok (C.Record fields)
    | Sum constructors ->
        let* constructors = map_result conv_constructor constructors in
        Ok (C.Sum constructors)
  in
  Ok
    {
      C.type_name = intern def.type_name;
      C.type_params = List.map (conv_ty_param ~opaque) def.type_params;
      C.type_rhs = rhs;
      C.type_deriving = List.map intern def.type_deriving;
    }

let conv_newtype_def ~opaque (def : newtype_def) : (C.newtype_def, Diagnostic.t) result =
  let* payload = conv_typ def.newtype_payload in
  Ok
    {
      C.newtype_name = intern def.newtype_name;
      C.newtype_params = List.map (conv_ty_param ~opaque) def.newtype_params;
      C.newtype_ctor = intern def.newtype_ctor;
      C.newtype_payload = payload;
      C.newtype_deriving = List.map intern def.newtype_deriving;
    }

let conv_pattern_rhs (rhs : pattern_rhs) : (C.pattern_rhs, Diagnostic.t) result =
  match rhs with
  | Pat_synonym pattern ->
      let* pattern = conv_pattern pattern in
      Ok (C.Pat_synonym pattern)
  | Pat_view (partial, name, expr) ->
      let* expr = conv_expr expr in
      Ok (C.Pat_view (partial, intern name, expr))

let conv_builtin ~opaque (builtin : builtin) : (C.builtin, Diagnostic.t) result =
  match builtin with
  | B_kind name -> Ok (C.B_kind (intern name))
  | B_type (name, params, kind, deriving) ->
      Ok
        (C.B_type
           ( intern name,
             List.map (conv_ty_param ~opaque) params,
             conv_kind kind,
             List.map intern deriving
           )
        )
  | B_trait (name, params) ->
      Ok (C.B_trait (intern name, List.map (conv_ty_param ~opaque) params))
  | B_val (name, t, primitive) ->
      let* t = conv_typ t in
      Ok (C.B_val (intern name, t, primitive))

let conv_decl ~is_stdlib (decl : decl) : (C.decl, Diagnostic.t) result =
  let at = C.at decl.span in
  match decl.node with
  | D_use (module_name, items) ->
      Ok (at (C.D_use (intern module_name, List.map conv_use_item items)))
  | D_kind (visibility, name, constructors) ->
      let constructors =
        List.map
          (fun (name, kinds) -> (intern name, List.map conv_kind kinds))
          constructors
      in
      Ok (at (C.D_kind (conv_visibility visibility, intern name, constructors)))
  | D_type (visibility, def) ->
      let* def = conv_type_def ~opaque:(visibility = Public_opaque) def in
      Ok (at (C.D_type (conv_visibility visibility, def)))
  | D_alias (visibility, name, params, body) ->
      let* body = conv_typ body in
      Ok
        (at
           (C.D_alias
              ( conv_visibility visibility,
                intern name,
                List.map (conv_ty_param ~opaque:(visibility = Public_opaque)) params,
                body
              )
           )
        )
  | D_newtype (visibility, def) ->
      let* def = conv_newtype_def ~opaque:(visibility = Public_opaque) def in
      Ok (at (C.D_newtype (conv_visibility visibility, def)))
  | D_trait (visibility, supers, name, params, fundeps, members) ->
      let opaque = visibility = Public_opaque in
      let* supers = map_result conv_constraint supers in
      let* members =
        map_result
          (fun (member_name, t, default) ->
            let* t = conv_typ t in
            let* default = conv_opt_expr default in
            Ok (intern member_name, t, default)
          )
          members
      in
      let fundeps =
        List.map
          (fun (determinants, determined) ->
            (List.map intern determinants, List.map intern determined)
          )
          fundeps
      in
      Ok
        (at
           (C.D_trait
              ( conv_visibility visibility,
                supers,
                intern name,
                List.map (conv_ty_param ~opaque) params,
                fundeps,
                members
              )
           )
        )
  | D_impl (visibility, constraints, name, arguments, members) ->
      let* constraints = map_result conv_constraint constraints in
      let* arguments = map_result conv_typ arguments in
      let* members =
        map_result
          (fun (member_name, expr) ->
            let* expr = conv_expr expr in
            Ok (intern member_name, expr)
          )
          members
      in
      Ok
        (at
           (C.D_impl
              (conv_visibility visibility, constraints, intern name, arguments, members)
           )
        )
  | D_val (visibility, name, t) ->
      let* t = conv_typ t in
      Ok (at (C.D_val (conv_visibility visibility, intern name, t)))
  | D_let (visibility, binding) ->
      let* binding = conv_binding binding in
      Ok (at (C.D_let (conv_visibility visibility, binding)))
  | D_open (visibility, name, params, result, body) ->
      let span = body.span in
      let* result = conv_typ result in
      let* body = conv_expr body in
      let body = C.at span (C.E_annot (body, result)) in
      let* value = conv_params ~span params body in
      Ok (at (C.D_open (conv_visibility visibility, intern name, result, value)))
  | D_extend (qname, arms) ->
      let* arms = map_result conv_arm arms in
      Ok (at (C.D_extend (conv_qname qname, arms)))
  | D_override (qname, arms) ->
      let* arms = map_result conv_arm arms in
      Ok (at (C.D_override (conv_qname qname, arms)))
  | D_pattern (visibility, name, arguments, t, rhs) ->
      let* t = conv_opt_typ t in
      let* rhs = conv_pattern_rhs rhs in
      Ok
        (at
           (C.D_pattern
              (conv_visibility visibility, intern name, List.map intern arguments, t, rhs)
           )
        )
  | D_builtin (visibility, builtin) ->
      if not is_stdlib then
        Error
          (Diagnostic.make Diagnostic.Desugar decl.span
             "builtin declarations are only allowed in the standard library"
          )
      else
        let* builtin = conv_builtin ~opaque:(visibility = Public_opaque) builtin in
        Ok (at (C.D_builtin (conv_visibility visibility, builtin)))

let desugar ~is_stdlib (program : program) : (C.program, Diagnostic.t) result =
  map_result (conv_decl ~is_stdlib) program
