(* Pretty-printers for the surface and core ASTs.

   [pp_surface] renders valid Mafuyu source.  It re-inserts parentheses only
   where the AST shape differs from the default parse of the surrounding
   construct, so reparsing reproduces the same tree (spans aside).
   [pp_core] renders the lowered AST as readable structural debug text: no
   surface-only sugar ([#{ ... }], [\[ ... \]], [forall t in r.]), explicit
   constructor names for row operations and [RowFields] constraints. *)

module S = Surface_ast
module C = Core_ast

let ( ^^ ) = PPrint.( ^^ )
let txt = PPrint.utf8string
let sp = PPrint.space
let br = PPrint.break 1
let hard = PPrint.hardline
let empty = PPrint.empty
let grp = PPrint.group
let nest = PPrint.nest
let parens = PPrint.parens

let render_doc doc =
  let buf = Buffer.create 1024 in
  PPrint.ToBuffer.pretty 0.9 80 buf doc;
  Buffer.contents buf

(* A delimiter pair whose interior is laid out on one line when it fits. *)
let delimited l r body =
  if PPrint.is_empty body then txt (l ^ r)
  else grp (txt l ^^ nest 2 (br ^^ body) ^^ br ^^ txt r)

let comma_list docs = grp (PPrint.separate (txt "," ^^ br) docs)
let qname (q : S.qname) = String.concat "." q
let quote = Printf.sprintf "%S"

let is_operator_name n =
  String.length n > 0
  && match n.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' -> false | _ -> true

let val_name n = if is_operator_name n then txt ("(" ^ n ^ ")") else txt n

(* ------------------------------------------------------------------ *)
(* Surface printing                                                    *)
(* ------------------------------------------------------------------ *)

type surface_tokens = {
  forall_kw : string;
  fun_kw : string;
  in_kw : string;
  arrow : string;
  fat_arrow : string;
  backslash : string;
}

let ascii_tokens =
  {
    forall_kw = "forall";
    fun_kw = "fun";
    in_kw = "in";
    arrow = "->";
    fat_arrow = "=>";
    backslash = "\\";
  }

let unicode_tokens =
  {
    forall_kw = "∀";
    fun_kw = "λ";
    in_kw = "∈";
    arrow = "→";
    fat_arrow = "⇒";
    backslash = "∖";
  }

let arrow_doc tk = txt (" " ^ tk.arrow ^ " ")
let fat_arrow_doc tk = txt (" " ^ tk.fat_arrow ^ " ")
let backslash_doc tk = txt (" " ^ tk.backslash ^ " ")
let forall_doc tk = txt (tk.forall_kw ^ " ")

let s_literal (l : S.literal) =
  match l with
  | S.L_unit -> txt "()"
  | S.L_bool true -> txt "true"
  | S.L_bool false -> txt "false"
  | S.L_int s -> txt s
  | S.L_float s -> txt s
  | S.L_string s -> txt (quote s)

type pat_ctx = P_top | P_atom | P_arm
type expr_ctx = E_top | E_app | E_unary | E_atom | E_seq_left

(* Binary operators associate to the left at every precedence level. *)
let binop_prec = function
  | "==" | "!=" | "<" | "<=" | ">" | ">=" -> 0
  | "+" | "-" -> 1
  | "*" | "/" -> 2
  | _ -> 0

(* Does the right frontier of this expression end in a greedy [match]?
   When such an expression is an arm body and another [|] follows, the
   separator would otherwise be captured by the inner match. *)
let rec right_edge_greedy (e : S.expr) =
  match e.node with
  | S.E_match (_, arms) -> arms <> []
  | S.E_if (_, _, f) -> right_edge_greedy f
  | S.E_fun (_, body) -> right_edge_greedy body
  | S.E_let (_, body) -> right_edge_greedy body
  | S.E_seq (_, rhs) -> right_edge_greedy rhs
  | _ -> false

let rec begins_with_poly (e : S.expr) =
  match e.node with
  | S.E_poly _ -> true
  | S.E_select (base, _) -> begins_with_poly base
  | _ -> false

(* Precedence/layout of expressions. *)
let rec s_expr tk ctx (e : S.expr) =
  match e.node with
  | S.E_var q -> txt (qname q)
  | S.E_con q -> txt (qname q)
  | S.E_literal l -> s_literal l
  | S.E_poly n -> txt ("`" ^ n)
  | S.E_type t -> txt "type " ^^ s_atom_type tk t
  | S.E_annot (e', t) -> parens (s_expr tk E_top e' ^^ txt " : " ^^ s_typ tk t)
  | S.E_tuple es -> (
      match es with
      | [] -> txt "()"
      | [ e' ] -> parens (s_expr tk E_top e')
      | _ -> parens (comma_list (List.map (s_expr tk E_top) es))
    )
  | S.E_list es -> delimited "[" "]" (comma_list (List.map (s_expr tk E_top) es))
  | S.E_record fs ->
      delimited "{" "}"
        (comma_list
           (List.map (fun (n, e') -> txt n ^^ txt " = " ^^ s_expr tk E_top e') fs)
        )
  | S.E_row_record (fs, tail) ->
      delimited "#{" "}"
        (s_fields tk ~before_pipe:(Option.is_some tail) fs
        ^^ match tail with None -> empty | Some e' -> txt " | " ^^ s_expr tk E_top e'
        )
  | S.E_row_update (e', fs) ->
      delimited "#{" "}" (s_expr tk E_top e' ^^ txt " with " ^^ s_fields tk fs)
  | S.E_row_remove (e', n) ->
      delimited "#{" "}" (s_expr tk E_top e' ^^ backslash_doc tk ^^ txt n)
  | S.E_select (e', n) -> s_select_base tk e' ^^ txt "." ^^ txt n
  | S.E_apply (f, a) -> (
      let d = s_expr tk E_app f ^^ sp ^^ s_expr tk E_atom a in
      match ctx with E_atom | E_unary -> parens d | _ -> d
    )
  | S.E_inject (n, e') ->
      let d = txt ("+`" ^ n) ^^ sp ^^ s_expr tk E_atom e' in
      if ctx = E_atom then parens d else d
  | S.E_neg e' ->
      let sep =
        match e'.node with
        | S.E_neg _ -> sp
        | _ when begins_with_poly e' -> sp
        | _ -> empty
      in
      let d = txt "-" ^^ sep ^^ s_expr tk E_unary e' in
      if ctx = E_atom then parens d else d
  | S.E_binop (op, l, r) -> (
      let d = s_binop tk op l r in
      match ctx with E_atom | E_unary | E_app -> parens d | _ -> d
    )
  | S.E_seq (a, b) ->
      let d = s_expr tk E_seq_left a ^^ txt ";" ^^ br ^^ s_expr tk E_top b in
      if ctx = E_top then grp d else parens d
  | S.E_if (c, t, f) ->
      let d =
        grp
          (txt "if " ^^ s_expr tk E_top c ^^ txt " then " ^^ s_expr tk E_top t
         ^^ txt " else " ^^ s_expr tk E_top f
          )
      in
      if ctx = E_top then d else parens d
  | S.E_fun (ps, body) ->
      let d =
        grp
          (txt (tk.fun_kw ^ " ")
          ^^ PPrint.separate sp (List.map (s_param tk) ps)
          ^^ arrow_doc tk ^^ s_expr tk E_top body
          )
      in
      if ctx = E_top then d else parens d
  | S.E_match (scrutinee, arms) ->
      let d =
        grp (txt "match " ^^ s_expr tk E_top scrutinee ^^ txt " with " ^^ s_arms tk arms)
      in
      if ctx = E_top then d else parens d
  | S.E_let (group, body) ->
      let d =
        grp (txt "let " ^^ s_let_bindings tk group ^^ txt " in " ^^ s_expr tk E_top body)
      in
      if ctx = E_top then d else parens d

and s_fields tk ?(before_pipe = false) fs =
  let rec fields = function
    | [] -> []
    | (n, e) :: rest ->
        let value = s_expr tk E_top e in
        let value =
          if before_pipe && rest = [] && right_edge_greedy e then parens value else value
        in
        (txt n ^^ txt " = " ^^ value) :: fields rest
  in
  comma_list (fields fs)

(* A constructor followed by [.field] would be read as a qualified name. *)
and s_select_base tk (e : S.expr) =
  match e.node with
  | S.E_var q -> txt (qname q)
  | S.E_poly n -> txt ("`" ^ n)
  | S.E_literal l -> s_literal l
  | S.E_tuple _ | S.E_list _ | S.E_record _ | S.E_row_record _ | S.E_row_update _
  | S.E_row_remove _ | S.E_annot _ ->
      s_expr tk E_atom e
  | S.E_select _ -> s_expr tk E_unary e
  | _ -> parens (s_expr tk E_top e)

and s_binop tk op l r =
  let p = binop_prec op in
  grp (s_binop_operand tk p false l ^^ txt (" " ^ op ^ " ") ^^ s_binop_operand tk p true r)

and s_binop_operand tk parent right (e : S.expr) =
  match e.node with
  | S.E_binop (op, l, r) ->
      let p = binop_prec op in
      let need_parens = p < parent || (p = parent && right) in
      if need_parens then parens (s_binop tk op l r) else s_binop tk op l r
  | _ -> s_expr tk E_app e

and s_let_bindings tk (group : S.let_group) =
  let rec_kw = if group.recursive then txt "rec " else empty in
  rec_kw ^^ PPrint.separate (txt " and ") (List.map (s_binding tk) group.bindings)

and s_binding tk (b : S.binding) =
  let params =
    match b.bind_params with
    | [] -> empty
    | ps -> sp ^^ PPrint.separate sp (List.map (s_param tk) ps)
  in
  let result =
    match b.bind_result with None -> empty | Some t -> txt " : " ^^ s_typ tk t
  in
  grp
    (val_name b.bind_name ^^ params ^^ result ^^ txt " = " ^^ s_expr tk E_top b.bind_body)

and s_param tk (p : S.param) =
  match p with
  | S.Param_name n -> txt n
  | S.Param_wild -> txt "_"
  | S.Param_unit -> txt "()"
  | S.Param_annot (p', t) -> parens (s_pattern tk P_arm p' ^^ txt " : " ^^ s_typ tk t)

and s_arm tk ~last (a : S.arm) =
  let vars =
    match a.arm_vars with
    | [] -> empty
    | vs -> forall_doc tk ^^ PPrint.separate sp (List.map (s_qvar tk) vs) ^^ txt "." ^^ sp
  in
  let body =
    if (not last) && right_edge_greedy a.arm_body then parens (s_expr tk E_top a.arm_body)
    else s_expr tk E_top a.arm_body
  in
  vars ^^ s_pattern tk P_arm a.arm_pattern ^^ arrow_doc tk ^^ body

and s_arms tk arms =
  match arms with
  | [] -> txt "{}"
  | _ ->
      let last = List.length arms - 1 in
      let docs = List.mapi (fun i a -> s_arm tk ~last:(i = last) a) arms in
      grp (txt "| " ^^ nest 2 (PPrint.separate (br ^^ txt "| ") docs))

and s_qvar tk ((n, k) : S.qvar) =
  match k with None -> txt n | Some kind -> parens (txt n ^^ txt " : " ^^ s_kind tk kind)

and s_kind tk (k : S.kind) =
  match k with
  | S.K_arrow (a, b) -> grp (s_atom_kind tk a ^^ arrow_doc tk ^^ s_kind tk b)
  | _ -> s_atom_kind tk k

and s_atom_kind tk (k : S.kind) =
  match k with
  | S.K_type -> txt "Type"
  | S.K_constraint -> txt "Constraint"
  | S.K_row -> txt "Row"
  | S.K_traits -> txt "Traits"
  | S.K_user q -> txt (qname q)
  | S.K_arrow _ -> parens (s_kind tk k)

and s_kind_arg tk (k : S.kind) =
  match k with S.K_user q -> txt (qname q) | _ -> parens (s_kind tk k)

and s_ty_param tk (p : S.ty_param) =
  if (not p.param_nominal) && p.param_variance = None && p.param_kind = None then
    txt p.param_name
  else
    let nominal = if p.param_nominal then "nominal " else "" in
    let variance =
      match p.param_variance with
      | None -> ""
      | Some S.Covariant -> "+"
      | Some S.Contravariant -> "-"
    in
    let kind =
      match p.param_kind with None -> empty | Some k -> txt " : " ^^ s_kind tk k
    in
    parens (txt (nominal ^ variance ^ p.param_name) ^^ kind)

and s_ty_params tk ps =
  match ps with [] -> empty | _ -> sp ^^ PPrint.separate sp (List.map (s_ty_param tk) ps)

(* Types. *)
and s_typ tk (t : S.typ) =
  match t.node with
  | S.T_forall (qs, body) ->
      grp
        (forall_doc tk
        ^^ PPrint.separate sp (List.map (s_qvar tk) qs)
        ^^ txt "." ^^ br ^^ s_typ tk body
        )
  | S.T_qualified (cs, body) -> s_constraint_prefix tk cs ^^ s_typ tk body
  | _ -> s_arrow_type tk t

and s_arrow_type tk (t : S.typ) =
  match t.node with
  | S.T_arrow (a, b) -> grp (s_arrow_lhs tk a ^^ arrow_doc tk ^^ s_arrow_rhs tk b)
  | S.T_forall _ | S.T_qualified _ -> parens (s_typ tk t)
  | _ -> s_app_type tk t

and s_arrow_lhs tk (t : S.typ) =
  match t.node with
  | S.T_arrow _ | S.T_forall _ | S.T_qualified _ -> parens (s_typ tk t)
  | _ -> s_app_type tk t

and s_arrow_rhs tk (t : S.typ) =
  match t.node with
  | S.T_forall _ | S.T_qualified _ -> parens (s_typ tk t)
  | _ -> s_arrow_type tk t

and s_app_type tk (t : S.typ) =
  match t.node with
  | S.T_app (f, a) -> s_app_fun tk f ^^ sp ^^ s_atom_type tk a
  | _ -> s_atom_type tk t

and s_app_fun tk (t : S.typ) =
  match t.node with
  | S.T_app (f, a) -> s_app_fun tk f ^^ sp ^^ s_atom_type tk a
  | _ -> s_atom_type tk t

and s_atom_type tk (t : S.typ) =
  match t.node with
  | S.T_var n -> txt n
  | S.T_con q -> txt (qname q)
  | S.T_unit -> txt "()"
  | S.T_tuple ts -> (
      match ts with
      | [] -> txt "()"
      | [ t' ] -> parens (s_typ tk t')
      | _ -> parens (comma_list (List.map (s_typ tk) ts))
    )
  | S.T_record (fs, tail) ->
      let fields =
        comma_list (List.map (fun (n, t') -> txt n ^^ txt " : " ^^ s_typ tk t') fs)
      in
      let tail_doc =
        match tail with None -> empty | Some t' -> s_typed_tail tk fields t'
      in
      delimited "#{" "}" (fields ^^ tail_doc)
  | S.T_variant (branches, tail) -> s_variant_type tk branches tail
  | S.T_row (items, tail) -> s_row_type_items tk items tail
  | S.T_app _ | S.T_arrow _ | S.T_forall _ | S.T_qualified _ -> parens (s_typ tk t)

and s_variant_type tk branches tail =
  let branch (n, payload) =
    txt ("`" ^ n) ^^ match payload with None -> empty | Some t -> sp ^^ s_atom_type tk t
  in
  match (branches, tail) with
  | [], None -> txt "[]"
  | _ ->
      let body = PPrint.separate (txt " | ") (List.map branch branches) in
      let tail_doc =
        match tail with None -> empty | Some t -> txt " | " ^^ s_row_type tk t
      in
      grp (txt "[" ^^ nest 2 (br ^^ body ^^ tail_doc) ^^ br ^^ txt "]")

and s_row_type_items tk items tail =
  let body =
    match items with
    | S.Row_fields fs ->
        comma_list (List.map (fun (n, t') -> txt n ^^ txt " : " ^^ s_typ tk t') fs)
    | S.Row_traits ts -> comma_list (List.map (s_app_type tk) ts)
  in
  let tail_doc = match tail with None -> empty | Some t -> s_typed_tail tk body t in
  delimited "{" "}" (body ^^ tail_doc)

and s_typed_tail tk body (t : S.typ) =
  let sep = if PPrint.is_empty body then "| " else " | " in
  txt sep ^^ s_row_type tk t

and s_row_type tk (t : S.typ) =
  match t.node with S.T_var n -> txt n | _ -> s_atom_type tk t

and s_row_expr tk (t : S.typ) =
  match t.node with
  | S.T_var n -> txt n
  | S.T_row (items, tail) -> s_row_type_items tk items tail
  | _ -> s_atom_type tk t

and s_constraint_prefix tk cs =
  match cs with
  | [] -> empty
  | [ c ] ->
      let d =
        match c.node with
        | S.C_forall _ -> parens (s_constraint tk c)
        | _ -> s_constraint tk c
      in
      d ^^ fat_arrow_doc tk
  | _ -> s_constraints tk cs ^^ fat_arrow_doc tk

and s_constraints tk cs =
  match cs with
  | [] -> empty
  | [ c ] -> s_constraint tk c
  | _ -> parens (comma_list (List.map (s_constraint tk) cs))

and s_constraint tk (c : S.constraint_) =
  match c.node with
  | S.C_pred t -> s_app_type tk t
  | S.C_lacks (n, lacks) -> txt n ^^ backslash_doc tk ^^ s_lacks tk lacks
  | S.C_forall (qs, cs, body) ->
      grp
        (forall_doc tk
        ^^ PPrint.separate sp (List.map (s_qvar tk) qs)
        ^^ txt "." ^^ br ^^ s_constraint_prefix tk cs ^^ s_app_type tk body
        )
  | S.C_row_fields (n, pred, row) ->
      grp
        (forall_doc tk ^^ txt n
        ^^ txt (" " ^ tk.in_kw ^ " ")
        ^^ s_row_expr tk row ^^ txt "." ^^ br ^^ s_app_type tk pred
        )

and s_lacks tk (l : S.lacks) =
  match l with
  | S.Lacks_single t -> s_app_type tk t
  | S.Lacks_set ts -> delimited "{" "}" (comma_list (List.map (s_app_type tk) ts))

(* Patterns. *)
and s_pattern tk ctx (p : S.pattern) =
  match p.node with
  | S.P_wild -> txt "_"
  | S.P_var n -> txt n
  | S.P_literal l -> s_literal l
  | S.P_con (q, ps) ->
      let base =
        txt (qname q)
        ^^
        match ps with
        | [] -> empty
        | _ -> sp ^^ PPrint.separate sp (List.map (s_pattern tk P_atom) ps)
      in
      if ps <> [] && ctx = P_atom then parens base else base
  | S.P_poly (n, None) -> txt ("`" ^ n)
  | S.P_poly (n, Some p') ->
      let d = txt ("`" ^ n) ^^ sp ^^ s_pattern tk P_atom p' in
      if ctx = P_atom then parens d else d
  | S.P_peel (n, p') ->
      let d = txt ("-`" ^ n) ^^ sp ^^ s_pattern tk P_atom p' in
      if ctx = P_atom then parens d else d
  | S.P_type t ->
      let d = txt "type " ^^ s_atom_type tk t in
      if ctx = P_atom then parens d else d
  | S.P_annot (p', t) -> (
      let d = s_pattern tk P_atom p' ^^ txt " : " ^^ s_typ tk t in
      match ctx with P_top -> d | P_atom | P_arm -> parens d
    )
  | S.P_tuple ps -> (
      match ps with
      | [] -> txt "()"
      | [ p' ] -> parens (s_pattern tk P_top p')
      | _ -> parens (comma_list (List.map (s_pattern tk P_top) ps))
    )
  | S.P_record fs ->
      delimited "{" "}"
        (comma_list
           (List.map (fun (n, p') -> txt n ^^ txt " = " ^^ s_pattern tk P_top p') fs)
        )
  | S.P_row_record (fs, tail) ->
      delimited "#{" "}"
        (s_pattern_fields tk fs
        ^^ match tail with None -> empty | Some p' -> txt " | " ^^ s_pattern tk P_top p'
        )

and s_pattern_fields tk fs =
  comma_list (List.map (fun (n, p') -> txt n ^^ txt " = " ^^ s_pattern tk P_top p') fs)

(* Declarations. *)
and s_decl tk (d : S.decl) =
  match d.node with
  | S.D_use (m, items) ->
      grp
        (txt "use " ^^ txt m ^^ txt " "
        ^^ delimited "{" "}" (comma_list (List.map s_use_item items))
        )
  | S.D_kind (vis, n, ctors) ->
      let ctor (cn, args) =
        txt cn
        ^^
        match args with
        | [] -> empty
        | _ -> sp ^^ PPrint.separate sp (List.map (s_kind_arg tk) args)
      in
      grp
        (txt (s_vis vis ^ "kind " ^ n ^ " =")
        ^^
        match ctors with
        | [] -> empty
        | _ -> txt " | " ^^ PPrint.separate (txt " | ") (List.map ctor ctors)
        )
  | S.D_type (vis, defs) ->
      grp
        (txt (s_vis vis ^ "type ")
        ^^ PPrint.separate (txt " and ") (List.map (s_type_def tk) defs)
        )
  | S.D_alias (vis, n, params, t) ->
      grp
        (txt (s_vis vis ^ "alias " ^ n)
        ^^ s_ty_params tk params ^^ txt " = " ^^ s_typ tk t
        )
  | S.D_newtype (vis, defs) ->
      grp
        (txt (s_vis vis ^ "newtype ")
        ^^ PPrint.separate (txt " and ") (List.map (s_newtype_def tk) defs)
        )
  | S.D_trait (vis, cs, n, params, fundeps, members) ->
      let deps =
        match fundeps with
        | [] -> empty
        | _ -> txt " | " ^^ comma_list (List.map (s_fundep tk) fundeps)
      in
      grp
        (txt (s_vis vis ^ "trait ")
        ^^ s_constraint_prefix tk cs ^^ txt n ^^ s_ty_params tk params ^^ deps
        ^^ txt " = "
        ^^ delimited "{" "}" (comma_list (List.map (s_trait_member tk) members))
        )
  | S.D_impl (vis, cs, n, ts, members) ->
      let types =
        match ts with
        | [] -> empty
        | _ -> sp ^^ PPrint.separate sp (List.map (s_atom_type tk) ts)
      in
      grp
        (txt (s_vis vis ^ "impl ")
        ^^ s_constraint_prefix tk cs ^^ txt n ^^ types ^^ txt " = "
        ^^ delimited "{" "}"
             (comma_list
                (List.map
                   (fun (mn, e') -> txt mn ^^ txt " = " ^^ s_expr tk E_top e')
                   members
                )
             )
        )
  | S.D_val (vis, n, t) ->
      grp (txt (s_vis vis ^ "val ") ^^ val_name n ^^ txt " : " ^^ s_typ tk t)
  | S.D_let (vis, group) -> grp (txt (s_vis vis ^ "let ") ^^ s_let_bindings tk group)
  | S.D_open (vis, n, params, t, e) ->
      let params_doc =
        match params with
        | [] -> empty
        | _ -> sp ^^ PPrint.separate sp (List.map (s_param tk) params)
      in
      grp
        (txt (s_vis vis ^ "open " ^ n)
        ^^ params_doc ^^ txt " : " ^^ s_typ tk t ^^ txt " = " ^^ s_expr tk E_top e
        )
  | S.D_extend (q, arms) ->
      grp (txt "extend " ^^ txt (qname q) ^^ txt " = " ^^ s_arms tk arms)
  | S.D_override (q, arms) ->
      grp (txt "override " ^^ txt (qname q) ^^ txt " = " ^^ s_arms tk arms)
  | S.D_pattern (vis, n, args, annot, rhs) ->
      let args_doc =
        match args with
        | [] -> empty
        | [ a ] -> sp ^^ txt a
        | _ -> sp ^^ parens (comma_list (List.map txt args))
      in
      let annot_doc =
        match annot with None -> empty | Some t -> txt " : " ^^ s_typ tk t
      in
      grp
        (txt (s_vis vis ^ "pattern " ^ n)
        ^^ args_doc ^^ annot_doc ^^ txt " = " ^^ s_pattern_rhs tk rhs
        )
  | S.D_builtin (vis, b) -> s_builtin tk vis b

and s_vis = function
  | S.Private -> ""
  | S.Public -> "pub "
  | S.Public_opaque -> "pub opaque "

and s_use_item (item : S.use_item) =
  match item with
  | S.Use_value n -> if is_operator_name n then txt ("(" ^ n ^ ")") else txt n
  | S.Use_type (n, open_) -> txt n ^^ if open_ then txt "(..)" else empty

and s_type_def tk (td : S.type_def) =
  let params = s_ty_params tk td.type_params in
  let rhs =
    match td.type_rhs with
    | S.Record fs ->
        delimited "{" "}"
          (comma_list (List.map (fun (n, t) -> txt n ^^ txt " : " ^^ s_typ tk t) fs))
    | S.Sum ctors -> (
        match ctors with
        | [] -> txt "|"
        | _ -> txt "| " ^^ PPrint.separate (txt " | ") (List.map (s_ctor tk) ctors)
      )
  in
  let deriving = s_deriving td.type_deriving in
  grp (txt td.type_name ^^ params ^^ txt " = " ^^ rhs ^^ deriving)

and s_ctor tk (c : S.constructor) =
  match c with
  | S.Ctor (n, []) -> txt n
  | S.Ctor (n, ts) -> txt n ^^ sp ^^ PPrint.separate sp (List.map (s_atom_type tk) ts)
  | S.Gadt (n, t) -> txt n ^^ txt " : " ^^ s_typ tk t

and s_newtype_def tk (nd : S.newtype_def) =
  let params = s_ty_params tk nd.newtype_params in
  let deriving = s_deriving nd.newtype_deriving in
  grp
    (txt nd.newtype_name ^^ params ^^ txt " = " ^^ txt nd.newtype_ctor ^^ sp
    ^^ s_atom_type tk nd.newtype_payload
    ^^ deriving
    )

and s_deriving names =
  match names with
  | [] -> empty
  | _ -> txt " deriving (" ^^ comma_list (List.map txt names) ^^ txt ")"

and s_fundep tk (lhs, rhs) =
  let vars xs =
    match xs with
    | [] -> txt "()"
    | [ x ] -> txt x
    | _ -> parens (comma_list (List.map txt xs))
  in
  vars lhs ^^ arrow_doc tk ^^ vars rhs

and s_trait_member tk ((n, t, default) : string * S.typ * S.expr option) =
  let body =
    match default with None -> empty | Some e -> txt " = " ^^ s_expr tk E_top e
  in
  txt n ^^ txt " : " ^^ s_typ tk t ^^ body

and s_pattern_rhs tk (rhs : S.pattern_rhs) =
  match rhs with
  | S.Pat_synonym p -> s_pattern tk P_top p
  | S.Pat_view (partial, n, e) ->
      txt ((if partial then "view? " else "view ") ^ n)
      ^^ arrow_doc tk ^^ s_expr tk E_top e

and s_builtin tk vis (b : S.builtin) =
  match b with
  | S.B_kind n -> txt (s_vis vis ^ "builtin kind " ^ n)
  | S.B_type (n, params, kind, deriving) ->
      let name = if is_operator_name n then "(" ^ n ^ ")" else n in
      let prefix =
        match vis with
        | S.Public_opaque -> "pub builtin opaque type "
        | S.Public -> "pub builtin type "
        | S.Private -> "builtin type "
      in
      grp
        (txt (prefix ^ name)
        ^^ s_ty_params tk params ^^ txt " : " ^^ s_kind tk kind ^^ s_deriving deriving
        )
  | S.B_trait (n, params) ->
      grp (txt (s_vis vis ^ "builtin trait " ^ n) ^^ s_ty_params tk params)
  | S.B_val (n, t, primitive) ->
      grp
        (txt (s_vis vis ^ "builtin val ")
        ^^ val_name n ^^ txt " : " ^^ s_typ tk t ^^ txt " = "
        ^^ txt (quote primitive)
        )

let surface_program_doc tk program = PPrint.separate hard (List.map (s_decl tk) program)

let pp_surface ?(unicode = false) program =
  let tk = if unicode then unicode_tokens else ascii_tokens in
  let out = render_doc (surface_program_doc tk program) in
  if out = "" then "" else out ^ "\n"

(* ------------------------------------------------------------------ *)
(* Core printing (lowered, sugar-free debug text)                      *)
(* ------------------------------------------------------------------ *)

let cname = Symbol.text
let cqname (q : C.qname) = String.concat "." (List.map Symbol.text q)

let c_val_name n =
  let s = cname n in
  if is_operator_name s then txt ("(" ^ s ^ ")") else txt s

let c_literal (l : C.literal) =
  match l with
  | C.L_unit -> txt "()"
  | C.L_bool true -> txt "true"
  | C.L_bool false -> txt "false"
  | C.L_int s -> txt s
  | C.L_float s -> txt s
  | C.L_string s -> txt (quote s)

type cpat_ctx = CP_top | CP_atom | CP_arm
type cexpr_ctx = CE_top | CE_app | CE_unary | CE_atom | CE_seq_left

let c_call name args = txt (name ^ "(") ^^ PPrint.separate (txt ", ") args ^^ txt ")"

let rec c_expr ctx (e : C.expr) =
  match e.node with
  | C.E_var q -> txt (cqname q)
  | C.E_con q -> txt (cqname q)
  | C.E_literal l -> c_literal l
  | C.E_variant n -> txt ("`" ^ cname n)
  | C.E_type t -> txt "type " ^^ c_atom_type t
  | C.E_annot (e', t) -> parens (c_expr CE_top e' ^^ txt " : " ^^ c_typ t)
  | C.E_tuple es -> (
      match es with
      | [] -> txt "()"
      | [ e' ] -> parens (c_expr CE_top e')
      | _ -> parens (comma_list (List.map (c_expr CE_top) es))
    )
  | C.E_record fs -> c_fields fs
  | C.E_row_empty -> txt "RowEmpty"
  | C.E_row_extend (e', fs) -> c_call "RowExtend" [ c_expr CE_top e'; c_fields fs ]
  | C.E_row_update (e', fs) -> c_call "RowUpdate" [ c_expr CE_top e'; c_fields fs ]
  | C.E_row_remove (e', n) -> c_call "RowRemove" [ c_expr CE_top e'; txt (cname n) ]
  | C.E_select (e', n) ->
      let d = c_expr CE_atom e' ^^ txt "." ^^ txt (cname n) in
      if ctx = CE_atom then parens d else d
  | C.E_apply (f, a) -> (
      let d = c_expr CE_app f ^^ sp ^^ c_expr CE_atom a in
      match ctx with CE_atom | CE_unary -> parens d | _ -> d
    )
  | C.E_variant_inject (n, e') ->
      c_call "VariantInject" [ txt (cname n); c_expr CE_top e' ]
  | C.E_neg e' ->
      let sep = match e'.node with C.E_neg _ -> sp | _ -> empty in
      let d = txt "-" ^^ sep ^^ c_expr CE_unary e' in
      if ctx = CE_atom then parens d else d
  | C.E_seq (a, b) ->
      let d = c_expr CE_seq_left a ^^ txt ";" ^^ br ^^ c_expr CE_top b in
      if ctx = CE_top then grp d else parens d
  | C.E_if (c, t, f) ->
      let d =
        grp
          (txt "if " ^^ c_expr CE_top c ^^ txt " then " ^^ c_expr CE_top t ^^ txt " else "
         ^^ c_expr CE_top f
          )
      in
      if ctx = CE_top then d else parens d
  | C.E_fun (p, body) ->
      let d =
        grp (txt "fun " ^^ c_pattern CP_arm p ^^ txt " -> " ^^ c_expr CE_top body)
      in
      if ctx = CE_top then d else parens d
  | C.E_match (scrutinee, arms) ->
      let d =
        grp (txt "match " ^^ c_expr CE_top scrutinee ^^ txt " with " ^^ c_arms arms)
      in
      if ctx = CE_top then d else parens d
  | C.E_let (group, body) ->
      let d =
        grp (txt "let " ^^ c_let_bindings group ^^ txt " in " ^^ c_expr CE_top body)
      in
      if ctx = CE_top then d else parens d

and c_fields fs =
  delimited "{" "}"
    (comma_list
       (List.map (fun (n, e') -> txt (cname n) ^^ txt " = " ^^ c_expr CE_top e') fs)
    )

and c_let_bindings (group : C.let_group) =
  let rec_kw = if group.recursive then txt "rec " else empty in
  rec_kw
  ^^ PPrint.separate (txt " and ")
       (List.map
          (fun (b : C.binding) ->
            c_val_name b.bind_name ^^ txt " = " ^^ c_expr CE_top b.bind_value
          )
          group.bindings
       )

and c_arm (a : C.arm) =
  let vars =
    match a.arm_vars with
    | [] -> empty
    | vs -> txt "forall " ^^ PPrint.separate sp (List.map c_qvar vs) ^^ txt "." ^^ sp
  in
  vars ^^ c_pattern CP_arm a.arm_pattern ^^ txt " -> " ^^ c_expr CE_top a.arm_body

and c_arms arms =
  match arms with
  | [] -> txt "{}"
  | _ ->
      let docs = List.map c_arm arms in
      grp
        (txt "{"
        ^^ nest 2 (br ^^ txt "| " ^^ PPrint.separate (br ^^ txt "| ") docs)
        ^^ br ^^ txt "}"
        )

and c_qvar ((n, k) : C.qvar) =
  match k with
  | None -> txt (cname n)
  | Some kind -> parens (txt (cname n) ^^ txt " : " ^^ c_kind kind)

and c_kind (k : C.kind) =
  match k with
  | C.K_arrow (a, b) -> grp (c_atom_kind a ^^ txt " -> " ^^ c_kind b)
  | _ -> c_atom_kind k

and c_atom_kind (k : C.kind) =
  match k with
  | C.K_type -> txt "Type"
  | C.K_constraint -> txt "Constraint"
  | C.K_row -> txt "Row"
  | C.K_traits -> txt "Traits"
  | C.K_user q -> txt (cqname q)
  | C.K_arrow _ -> parens (c_kind k)

and c_ty_param (p : C.ty_param) =
  let plain =
    p.param_role = C.Infer_role && p.param_variance = C.Infer && p.param_kind = None
  in
  if plain then txt (cname p.param_name)
  else
    let role = match p.param_role with C.Infer_role -> "" | C.Nominal -> "nominal " in
    let variance =
      match p.param_variance with
      | C.Infer -> ""
      | C.Invariant -> "inv "
      | C.Covariant -> "+"
      | C.Contravariant -> "-"
    in
    let kind =
      match p.param_kind with None -> empty | Some k -> txt " : " ^^ c_kind k
    in
    parens (txt (role ^ variance ^ cname p.param_name) ^^ kind)

and c_ty_params ps =
  match ps with [] -> empty | _ -> sp ^^ PPrint.separate sp (List.map c_ty_param ps)

and c_typ (t : C.typ) =
  match t.node with
  | C.T_forall (qs, body) ->
      grp
        (txt "forall "
        ^^ PPrint.separate sp (List.map c_qvar qs)
        ^^ txt "." ^^ br ^^ c_typ body
        )
  | C.T_qualified (cs, body) -> c_constraint_prefix cs ^^ c_typ body
  | _ -> c_app_type t

and c_app_type (t : C.typ) =
  match t.node with
  | C.T_app (f, a) -> c_app_fun f ^^ sp ^^ c_atom_type a
  | _ -> c_atom_type t

and c_app_fun (t : C.typ) =
  match t.node with
  | C.T_app (f, a) -> c_app_fun f ^^ sp ^^ c_atom_type a
  | _ -> c_atom_type t

and c_atom_type (t : C.typ) =
  match t.node with
  | C.T_var n -> txt (cname n)
  | C.T_con q -> txt (cqname q)
  | C.T_tuple ts -> (
      match ts with
      | [] -> txt "()"
      | [ t' ] -> parens (c_typ t')
      | _ -> parens (comma_list (List.map c_typ ts))
    )
  | C.T_row (items, tail) ->
      let body =
        match items with
        | C.Row_fields fs ->
            comma_list
              (List.map (fun (n, t') -> txt (cname n) ^^ txt " : " ^^ c_typ t') fs)
        | C.Row_traits ts -> comma_list (List.map c_app_type ts)
      in
      let tail_doc =
        match tail with None -> empty | Some t' -> txt " | " ^^ c_atom_type t'
      in
      delimited "{" "}" (body ^^ tail_doc)
  | C.T_app _ | C.T_forall _ | C.T_qualified _ -> parens (c_typ t)

and c_constraint_prefix cs =
  match cs with [] -> empty | _ -> c_constraints cs ^^ txt " => "

and c_constraints cs =
  match cs with
  | [] -> empty
  | [ c ] -> c_constraint c
  | _ -> parens (comma_list (List.map c_constraint cs))

and c_constraint (c : C.constraint_) =
  match c.node with
  | C.C_pred t -> c_app_type t
  | C.C_lacks (n, ts) ->
      let set = delimited "{" "}" (comma_list (List.map c_app_type ts)) in
      c_call "Lacks" [ txt (cname n); set ]
  | C.C_forall (qs, cs, body) ->
      grp
        (txt "forall "
        ^^ PPrint.separate sp (List.map c_qvar qs)
        ^^ txt "." ^^ br ^^ c_constraint_prefix cs ^^ c_app_type body
        )
  | C.C_row_fields (pred, row) -> c_call "RowFields" [ c_typ pred; c_typ row ]

and c_pattern ctx (p : C.pattern) =
  match p.node with
  | C.P_wild -> txt "_"
  | C.P_var n -> txt (cname n)
  | C.P_literal l -> c_literal l
  | C.P_con (q, ps) ->
      let base =
        txt (cqname q)
        ^^
        match ps with
        | [] -> empty
        | _ -> sp ^^ PPrint.separate sp (List.map (c_pattern CP_atom) ps)
      in
      if ps <> [] && ctx = CP_atom then parens base else base
  | C.P_variant (n, None) -> txt ("`" ^ cname n)
  | C.P_variant (n, Some p') ->
      let d = txt ("`" ^ cname n) ^^ sp ^^ c_pattern CP_atom p' in
      if ctx = CP_atom then parens d else d
  | C.P_variant_peel (n, p') ->
      c_call "VariantPeel" [ txt (cname n); c_pattern CP_top p' ]
  | C.P_type t ->
      let d = txt "type " ^^ c_atom_type t in
      if ctx = CP_atom then parens d else d
  | C.P_annot (p', t) -> (
      let d = c_pattern CP_atom p' ^^ txt " : " ^^ c_typ t in
      match ctx with CP_top -> d | CP_atom | CP_arm -> parens d
    )
  | C.P_tuple ps -> (
      match ps with
      | [] -> txt "()"
      | [ p' ] -> parens (c_pattern CP_top p')
      | _ -> parens (comma_list (List.map (c_pattern CP_top) ps))
    )
  | C.P_record fs ->
      delimited "{" "}"
        (comma_list
           (List.map (fun (n, p') -> txt (cname n) ^^ txt " = " ^^ c_pattern CP_top p') fs)
        )
  | C.P_row_record (fs, tail) ->
      let fields =
        comma_list
          (List.map (fun (n, p') -> txt (cname n) ^^ txt " = " ^^ c_pattern CP_top p') fs)
      in
      let tail_doc =
        match tail with None -> empty | Some p' -> txt " | " ^^ c_pattern CP_top p'
      in
      txt "RowRecord " ^^ delimited "{" "}" (fields ^^ tail_doc)

let c_vis = function
  | C.Private -> ""
  | C.Public -> "pub "
  | C.Public_opaque -> "pub opaque "

let c_use_item (item : C.use_item) =
  match item with
  | C.Use_value n ->
      let s = cname n in
      if is_operator_name s then txt ("(" ^ s ^ ")") else txt s
  | C.Use_type (n, open_) -> txt (cname n) ^^ if open_ then txt "(..)" else empty

let c_deriving names =
  match names with
  | [] -> empty
  | _ ->
      txt " deriving ("
      ^^ comma_list (List.map (fun name -> txt (cname name)) names)
      ^^ txt ")"

let c_ctor (c : C.constructor) =
  match c with
  | C.Ctor (n, []) -> txt (cname n)
  | C.Ctor (n, ts) -> txt (cname n) ^^ sp ^^ PPrint.separate sp (List.map c_atom_type ts)
  | C.Gadt (n, t) -> txt (cname n) ^^ txt " : " ^^ c_typ t

let c_type_rhs (rhs : C.type_rhs) =
  match rhs with
  | C.Record fs ->
      delimited "{" "}"
        (comma_list (List.map (fun (n, t) -> txt (cname n) ^^ txt " : " ^^ c_typ t) fs))
  | C.Sum ctors -> (
      match ctors with
      | [] -> txt "|"
      | _ -> txt "| " ^^ PPrint.separate (txt " | ") (List.map c_ctor ctors)
    )

let c_type_def (td : C.type_def) =
  grp
    (txt (cname td.type_name)
    ^^ c_ty_params td.type_params ^^ txt " = " ^^ c_type_rhs td.type_rhs
    ^^ c_deriving td.type_deriving
    )

let c_newtype_def (nd : C.newtype_def) =
  grp
    (txt (cname nd.newtype_name)
    ^^ c_ty_params nd.newtype_params ^^ txt " = "
    ^^ txt (cname nd.newtype_ctor)
    ^^ sp
    ^^ c_atom_type nd.newtype_payload
    ^^ c_deriving nd.newtype_deriving
    )

let c_fundep (lhs, rhs) =
  let vars xs =
    match xs with
    | [] -> txt "()"
    | [ x ] -> txt (cname x)
    | _ -> parens (comma_list (List.map (fun name -> txt (cname name)) xs))
  in
  vars lhs ^^ txt " -> " ^^ vars rhs

let c_pattern_rhs (rhs : C.pattern_rhs) =
  match rhs with
  | C.Pat_synonym p -> c_pattern CP_top p
  | C.Pat_view (partial, n, e) ->
      txt ((if partial then "view? " else "view ") ^ cname n)
      ^^ txt " -> " ^^ c_expr CE_top e

let c_builtin vis (b : C.builtin) =
  match b with
  | C.B_kind n -> txt (c_vis vis ^ "builtin kind " ^ cname n)
  | C.B_type (n, params, kind, deriving) ->
      let name =
        let s = cname n in
        if is_operator_name s then "(" ^ s ^ ")" else s
      in
      let prefix =
        match vis with
        | C.Public_opaque -> "pub builtin opaque type "
        | C.Public -> "pub builtin type "
        | C.Private -> "builtin type "
      in
      grp
        (txt (prefix ^ name)
        ^^ c_ty_params params ^^ txt " : " ^^ c_kind kind ^^ c_deriving deriving
        )
  | C.B_trait (n, params) ->
      grp (txt (c_vis vis ^ "builtin trait " ^ cname n) ^^ c_ty_params params)
  | C.B_val (n, t, primitive) ->
      grp
        (txt (c_vis vis ^ "builtin val ")
        ^^ c_val_name n ^^ txt " : " ^^ c_typ t ^^ txt " = "
        ^^ txt (quote primitive)
        )

let c_decl (d : C.decl) =
  match d.node with
  | C.D_use (m, items) ->
      grp
        (txt "use "
        ^^ txt (cname m)
        ^^ txt " "
        ^^ delimited "{" "}" (comma_list (List.map c_use_item items))
        )
  | C.D_kind (vis, n, ctors) ->
      let ctor (cn, args) =
        txt (cname cn)
        ^^
        match args with
        | [] -> empty
        | _ ->
            sp
            ^^ PPrint.separate sp
                 (List.map
                    (fun k ->
                      match k with C.K_user q -> txt (cqname q) | _ -> parens (c_kind k)
                    )
                    args
                 )
      in
      grp
        (txt (c_vis vis ^ "kind " ^ cname n ^ " =")
        ^^
        match ctors with
        | [] -> empty
        | _ -> txt " | " ^^ PPrint.separate (txt " | ") (List.map ctor ctors)
        )
  | C.D_type (vis, defs) ->
      grp
        (txt (c_vis vis ^ "type ")
        ^^ PPrint.separate (txt " and ") (List.map c_type_def defs)
        )
  | C.D_alias (vis, n, params, t) ->
      grp
        (txt (c_vis vis ^ "alias " ^ cname n)
        ^^ c_ty_params params ^^ txt " = " ^^ c_typ t
        )
  | C.D_newtype (vis, defs) ->
      grp
        (txt (c_vis vis ^ "newtype ")
        ^^ PPrint.separate (txt " and ") (List.map c_newtype_def defs)
        )
  | C.D_trait (vis, cs, n, params, fundeps, members) ->
      let deps =
        match fundeps with
        | [] -> empty
        | _ -> txt " | " ^^ comma_list (List.map c_fundep fundeps)
      in
      let members_doc =
        delimited "{" "}"
          (comma_list
             (List.map
                (fun (mn, t, default) ->
                  let body =
                    match default with
                    | None -> empty
                    | Some e -> txt " = " ^^ c_expr CE_top e
                  in
                  txt (cname mn) ^^ txt " : " ^^ c_typ t ^^ body
                )
                members
             )
          )
      in
      grp
        (txt (c_vis vis ^ "trait ")
        ^^ c_constraint_prefix cs
        ^^ txt (cname n)
        ^^ c_ty_params params ^^ deps ^^ txt " = " ^^ members_doc
        )
  | C.D_impl (vis, cs, n, ts, members) ->
      let types =
        match ts with
        | [] -> empty
        | _ -> sp ^^ PPrint.separate sp (List.map c_atom_type ts)
      in
      grp
        (txt (c_vis vis ^ "impl ")
        ^^ c_constraint_prefix cs
        ^^ txt (cname n)
        ^^ types ^^ txt " = "
        ^^ delimited "{" "}"
             (comma_list
                (List.map
                   (fun (mn, e') -> txt (cname mn) ^^ txt " = " ^^ c_expr CE_top e')
                   members
                )
             )
        )
  | C.D_val (vis, n, t) ->
      grp (txt (c_vis vis ^ "val ") ^^ c_val_name n ^^ txt " : " ^^ c_typ t)
  | C.D_let (vis, group) -> grp (txt (c_vis vis ^ "let ") ^^ c_let_bindings group)
  | C.D_open (vis, n, t, e) ->
      grp
        (txt (c_vis vis ^ "open " ^ cname n)
        ^^ txt " : " ^^ c_typ t ^^ txt " = " ^^ c_expr CE_top e
        )
  | C.D_extend (q, arms) ->
      grp (txt "extend " ^^ txt (cqname q) ^^ txt " = " ^^ c_arms arms)
  | C.D_override (q, arms) ->
      grp (txt "override " ^^ txt (cqname q) ^^ txt " = " ^^ c_arms arms)
  | C.D_pattern (vis, n, args, annot, rhs) ->
      let args_doc =
        match args with
        | [] -> empty
        | [ a ] -> sp ^^ txt (cname a)
        | _ -> sp ^^ parens (comma_list (List.map (fun name -> txt (cname name)) args))
      in
      let annot_doc = match annot with None -> empty | Some t -> txt " : " ^^ c_typ t in
      grp
        (txt (c_vis vis ^ "pattern " ^ cname n)
        ^^ args_doc ^^ annot_doc ^^ txt " = " ^^ c_pattern_rhs rhs
        )
  | C.D_builtin (vis, b) -> c_builtin vis b

let core_program_doc program = PPrint.separate hard (List.map c_decl program)

let pp_core program =
  let out = render_doc (core_program_doc program) in
  if out = "" then "" else out ^ "\n"
