open Surface_ast

let is_ident_name s =
  let n = String.length s in
  if n = 0 then false
  else
    let is_start c =
      (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
    in
    let is_continue c =
      is_start c || (c >= '0' && c <= '9') || c = '\''
    in
    if not (is_start s.[0]) then false
    else begin
      let ok = ref true in
      for i = 1 to n - 1 do
        if not (is_continue s.[i]) then ok := false
      done;
      !ok
    end

let spelling s = if is_ident_name s then s else "(" ^ s ^ ")"

let join separator items = String.concat separator items

let escape_uchar u =
  match Uchar.to_int u with
  | 0x27 -> "\\'"
  | 0x5c -> "\\\\"
  | 0x0a -> "\\n"
  | 0x09 -> "\\t"
  | 0x0d -> "\\r"
  | 0x08 -> "\\b"
  | 0x0c -> "\\012"
  | 0x00 -> "\\0"
  | c when c < 0x20 || c = 0x7f -> Printf.sprintf "\\x%02X" c
  | _ ->
      let buffer = Buffer.create 4 in
      Buffer.add_utf_8_uchar buffer u;
      Buffer.contents buffer

let escape_string s =
  let buffer = Buffer.create (String.length s + 8) in
  String.iter
    (fun c ->
      match Char.code c with
      | 0x22 -> Buffer.add_string buffer "\\\""
      | 0x5c -> Buffer.add_string buffer "\\\\"
      | 0x0a -> Buffer.add_string buffer "\\n"
      | 0x09 -> Buffer.add_string buffer "\\t"
      | 0x0d -> Buffer.add_string buffer "\\r"
      | 0x08 -> Buffer.add_string buffer "\\b"
      | 0x0c -> Buffer.add_string buffer "\\012"
      | 0x00 -> Buffer.add_string buffer "\\0"
      | n when n < 0x20 || n = 0x7f ->
          Buffer.add_string buffer (Printf.sprintf "\\x%02X" n)
      | _ -> Buffer.add_char buffer c)
    s;
  Buffer.contents buffer

let pp_float f =
  let text = Printf.sprintf "%.17g" f in
  if String.contains text '.' || String.contains text 'e' || String.contains text 'E'
  then text
  else text ^ ".0"

let pp_literal = function
  | Literal.LUnit -> "()"
  | Literal.LBool true -> "True"
  | Literal.LBool false -> "False"
  | Literal.LNat n -> Z.to_string n
  | Literal.LInt n -> Int64.to_string n
  | Literal.LFloat f -> pp_float f
  | Literal.LChar u -> "'" ^ escape_uchar u ^ "'"
  | Literal.LString s -> "\"" ^ escape_string s ^ "\""

let quasiquote_pipes tag content =
  let best = ref 0 in
  let run = ref 0 in
  String.iter
    (fun c ->
      if c = '|' then incr run
      else begin
        if c = ']' && !run > !best then best := !run;
        run := 0
      end)
    content;
  let needed = !best + 1 in
  let minimum = if tag = "r" || tag = "ocaml" then 1 else 2 in
  if needed < minimum then minimum else needed

let rec pp_expr e = pp_expr_raw e

and pp_postfix e =
  match e.sdesc with
  | SIdent _ | SLit _ | SHole _ | STuple _ | SBracket _ | SDot _
  | SProjChain _ | SBraceEmpty | SBraceData _ | SCodeQuote _ | SSplice _
  | SQuasiRaw _ | SQuasiInterp _ | SBlock _ | SApp _ ->
      pp_expr_raw e
  | _ -> "(" ^ pp_expr_raw e ^ ")"

and pp_operand e =
  match e.sdesc with
  | SIdent _ | SLit _ | SHole _ | STuple _ | SBracket _ | SDot _
  | SProjChain _ | SBraceEmpty | SBraceData _ | SCodeQuote _ | SSplice _
  | SQuasiRaw _ | SQuasiInterp _ | SBlock _ | SApp _ ->
      pp_expr_raw e
  | _ -> "(" ^ pp_expr_raw e ^ ")"

and pp_eff_item = function
  | SEff_item e -> pp_expr e
  | SEff_spread e -> ".." ^ pp_expr e

and pp_expr_raw e =
  match e.sdesc with
  | SIdent (`Lower name) -> spelling name
  | SIdent (`Upper name) -> name
  | SLit literal -> pp_literal literal
  | SHole None -> "?"
  | SHole (Some name) -> "?" ^ name
  | STuple items -> "(" ^ join ", " (List.map pp_expr items) ^ ")"
  | SBracket items ->
      let items =
        List.map
          (function
            | `Item value -> pp_expr value
            | `Spread value -> ".." ^ pp_expr value)
          items
      in
      "[" ^ join ", " items ^ "]"
  | SForall (binders, body) ->
      let binders =
        List.map
          (fun (names, ty, _span) ->
            match (names, ty) with
            | [ name ], None -> name
            | _ -> (
                match ty with
                | None -> join " " names
                | Some ty ->
                    "(" ^ join " " names ^ " : " ^ pp_expr ty ^ ")"))
          binders
      in
      "forall " ^ join " " binders ^ ". " ^ pp_expr body
  | SArrow (flavor, domain, codomain) ->
      let arrow =
        match flavor with
        | SArr_pure -> " -> "
        | SArr_div -> " ~> "
        | SArr_constraint -> " => "
        | SArr_eff items ->
            " ->[" ^ join ", " (List.map pp_eff_item items) ^ "] "
        | SArr_eff_div items ->
            " ~>[" ^ join ", " (List.map pp_eff_item items) ^ "] "
      in
      (match domain with
      | None -> String.trim arrow ^ " " ^ pp_expr codomain
      | Some domain -> pp_expr domain ^ arrow ^ pp_expr codomain)
  | SApp (fn, argument) ->
      let head = pp_expr fn in
      (match argument with
      | `Pos value -> head ^ " " ^ pp_postfix value
      | `Type value -> head ^ " @" ^ pp_postfix value
      | `Named fields ->
          let fields =
            List.map
              (fun (name, value) ->
                if name = "" then pp_expr value
                else name ^ " = " ^ pp_expr value)
              fields
          in
          head ^ " @{" ^ join ", " fields ^ "}")
  | SDot (base, field) ->
      let suffix =
        match field with
        | `Field name -> name
        | `Upper name -> name
        | `Idx index -> string_of_int index
      in
      pp_postfix base ^ "." ^ suffix
  | SProjChain fields ->
      let suffix =
        List.map
          (function
            | `Field name -> "." ^ name
            | `Idx index -> "." ^ string_of_int index)
          fields
      in
      "_" ^ join "" suffix
  | SInfix (operator, left, right) ->
      pp_operand left ^ " " ^ operator ^ " " ^ pp_operand right
  | SUnaryDeref value -> "*" ^ pp_postfix value
  | SUnaryNeg value -> "-" ^ pp_postfix value
  | SUnaryNot value -> "!" ^ pp_postfix value
  | SUnaryBitNot value -> "~" ^ pp_postfix value
  | SBlock stmts ->
      if stmts = [] then "{}"
      else "{ " ^ join "; " (List.map pp_stmt stmts) ^ " }"
  | SIf (condition, yes, no) ->
      "if " ^ pp_operand condition ^ " then " ^ pp_expr yes
      ^ (match no with None -> "" | Some no -> " else " ^ pp_expr no)
  | SFn (parameters, body) ->
      let parameters =
        if parameters = [] then "()"
        else join " " (List.map pp_atom_pat parameters)
      in
      "\\" ^ parameters ^ " -> " ^ pp_expr body
  | SFnMatch arms ->
      "\\ { | " ^ join " | " (List.map pp_match_arm arms) ^ " }"
  | SThunk body -> "\\: " ^ pp_expr body
  | SMatch (scrutinees, arms) ->
      "match " ^ join ", " (List.map pp_operand scrutinees) ^ " { | "
      ^ join " | " (List.map pp_match_arm arms) ^ " }"
  | SHandle { ret_arm; ops } ->
      let ret_items =
        match ret_arm with
        | None -> []
        | Some (pattern, body) ->
            [ "return " ^ pp_pat pattern ^ " -> " ^ pp_expr body ]
      in
      let op_items =
        List.map
          (fun operation ->
            let head =
              match operation.sop_qual with
              | [] -> operation.sop_name
              | qual -> join "." qual ^ "." ^ operation.sop_name
            in
            head
            ^ String.concat ""
                (List.map (fun p -> " " ^ pp_atom_pat p) operation.sparams)
            ^ " -> " ^ pp_expr operation.sbody)
          ops
      in
      "handle { | " ^ join " | " (ret_items @ op_items) ^ " }"
  | SBraceEmpty -> "{}"
  | SBraceData items ->
      let items = List.map pp_brace_item items in
      (match items with
      | [] -> "{}"
      | [ single ] -> "{ " ^ single ^ ", }"
      | _ -> "{ " ^ join ", " items ^ " }")
  | SAscribe (value, ty) ->
      "(" ^ pp_expr value ^ " : " ^ pp_expr ty ^ ")"
  | SZeroBinder (name, ty) ->
      "(0 " ^ name ^ " : " ^ pp_expr ty ^ ")"
  | SCodeQuote value -> "[| " ^ pp_expr value ^ " |]"
  | SSplice value -> "$(" ^ pp_expr value ^ ")"
  | SQuasiRaw (tag, content) ->
      let pipes = String.make (quasiquote_pipes tag content) '|' in
      "[" ^ tag ^ pipes ^ content ^ pipes ^ "]"
  | SQuasiInterp (tag, parts) ->
      let parts =
        List.map
          (function
            | `Str text -> text
            | `Splice value -> "$(" ^ pp_expr value ^ ")")
          parts
      in
      "[" ^ tag ^ "|" ^ join "" parts ^ "|]"

and pp_stmt = function
  | SStmt_let { is_rec; lhs; ty; rhs; _ } ->
      let header =
        match lhs with
        | SLhs_fun (name, parameters) ->
            "let " ^ (if is_rec then "rec " else "") ^ spelling name
            ^ String.concat "" (List.map (fun p -> " " ^ pp_atom_pat p) parameters)
        | SLhs_pat pattern ->
            "let " ^ (if is_rec then "rec " else "") ^ pp_pat pattern
      in
      let annotation = match ty with None -> "" | Some ty -> " : " ^ pp_expr ty in
      header ^ annotation ^ " = " ^ pp_expr rhs
  | SStmt_let_op { op; pat; rhs; ands; _ } ->
      let first = op ^ " " ^ pp_pat pat ^ " = " ^ pp_expr rhs in
      let rest =
        List.map
          (fun (and_op, pat, rhs) -> and_op ^ " " ^ pp_pat pat ^ " = " ^ pp_expr rhs)
          ands
      in
      join " " (first :: rest)
  | SStmt_expr value -> pp_expr value

and pp_pat p =
  match p.spdesc with
  | SPOr (left, right) -> pp_pat left ^ " | " ^ pp_pat right
  | SPCons (left, right) -> pp_atom_pat left ^ " :: " ^ pp_pat right
  | SPCtor (path, []) -> join "." path
  | SPCtor (path, arguments) ->
      join "." path ^ " " ^ join " " (List.map pp_atom_pat arguments)
  | _ -> pp_atom_pat p

and pp_atom_pat p =
  match p.spdesc with
  | SPOr _ | SPCons _ | SPCtor (_, _ :: _) -> "(" ^ pp_pat p ^ ")"
  | _ -> pp_atom_pat_raw p

and pp_atom_pat_raw p =
  match p.spdesc with
  | SPWild -> "_"
  | SPVar name -> name
  | SPLit literal -> pp_literal literal
  | SPCtor (path, []) -> join "." path
  | SPCtor (_path, _arguments) -> assert false
  | SPTuple items -> "(" ^ join ", " (List.map pp_atom_pat items) ^ ")"
  | SPSlice items ->
      let items =
        List.map
          (function
            | `Pat pat -> pp_pat pat
            | `Rest None -> ".."
            | `Rest (Some pat) -> ".." ^ pp_atom_pat pat)
          items
      in
      "[" ^ join ", " items ^ "]"
  | SPCons _ | SPOr _ -> assert false
  | SPRecord (fields, has_rest) ->
      let fields =
        List.map
          (fun (name, value) ->
            match value with
            | None -> name
            | Some value -> name ^ " = " ^ pp_pat value)
          fields
      in
      let fields = if has_rest then fields @ [ ".." ] else fields in
      "{ " ^ join ", " fields ^ " }"
  | SPAscribe (pattern, ty) ->
      "(" ^ pp_pat pattern ^ " : " ^ pp_expr ty ^ ")"
  | SPAs (name, pattern) -> name ^ " @ " ^ pp_atom_pat pattern

and pp_match_arm arm =
  let alts =
    List.map (fun row -> join ", " (List.map pp_pat row)) arm.spat_alts
  in
  let patterns = join " | " alts in
  let guard =
    match arm.sguard with None -> "" | Some guard -> " if " ^ pp_expr guard
  in
  patterns ^ guard ^ " -> " ^ pp_expr arm.srhs

and pp_attr item =
  let arguments =
    if item.attr_args = [] then ""
    else "(" ^ join ", " (List.map pp_expr item.attr_args) ^ ")"
  in
  item.attr_name ^ arguments

and pp_brace_item item =
  match item with
  | SBrace_decl { attrs; is_zero; names; ty; default } ->
      let attrs =
        match attrs with
        | [] -> ""
        | items ->
            String.concat ""
              (List.map (fun a -> "#[" ^ pp_attr a ^ "] ") items)
      in
      attrs
      ^ (if is_zero then "0 " else "")
      ^ join " " names
      ^ " : " ^ pp_expr ty
      ^ (match default with None -> "" | Some value -> " = " ^ pp_expr value)
  | SBrace_assign (path, value) -> join "." path ^ " = " ^ pp_expr value
  | SBrace_spread value -> ".." ^ pp_expr value
  | SBrace_expr value -> pp_expr value

let pp_enum_ctor ctor =
  let attrs =
    String.concat ""
      (List.map (fun a -> "#[" ^ pp_attr a ^ "]\n") ctor.sctor_attrs)
  in
  attrs ^ pp_expr ctor.shead
  ^ (match ctor.sret with None -> "" | Some ty -> " : " ^ pp_expr ty)

let pp_import_item item =
  if is_ident_name item then item else "(" ^ item ^ ")"

let pp_qname = function
  | [] -> ""
  | [ name ] -> spelling name
  | head :: rest -> join "." (head :: rest)

let pp_top_item item =
  let attrs =
    String.concat ""
      (List.map (fun a -> "#[" ^ pp_attr a ^ "]\n" ^ "") item.sattrs)
  in
  let body =
    match item.skind with
    | STop_import { path; alias; items } ->
        let alias = match alias with None -> "" | Some name -> " as " ^ name in
        let items =
          match items with
          | None -> ""
          | Some items ->
              ".{" ^ join ", " (List.map pp_import_item items) ^ "}"
        in
        "import " ^ join "." path ^ alias ^ items
    | STop_sig { qname; ty } -> pp_qname qname ^ " : " ^ pp_expr ty
    | STop_def { qname; params; guard; ty; rhs } ->
        let name = pp_qname qname in
        let params =
          String.concat "" (List.map (fun p -> " " ^ pp_atom_pat p) params)
        in
        let guard =
          match guard with None -> "" | Some guard -> " if " ^ pp_expr guard
        in
        let annotation = match ty with None -> "" | Some ty -> " : " ^ pp_expr ty in
        let rhs =
          match rhs with
          | `Expr value -> pp_expr value
          | `Enum ctors -> "| " ^ join " | " (List.map pp_enum_ctor ctors)
        in
        name ^ params ^ guard ^ annotation ^ " = " ^ rhs
    | STop_extern { name; params; ty; target } ->
        let pipes = String.make (quasiquote_pipes "ocaml" target) '|' in
        "extern " ^ spelling name
        ^ String.concat "" (List.map (fun arg -> " " ^ arg) params)
        ^ (match ty with None -> "" | Some ty -> " : " ^ pp_expr ty)
        ^ " = [ocaml" ^ pipes ^ target ^ pipes ^ "]"
    | STop_impl (head, members) ->
        let members =
          List.map
            (fun (name, params, guard, body, _) ->
              spelling name
              ^ String.concat ""
                  (List.map (fun p -> " " ^ pp_atom_pat p) params)
              ^ (match guard with
                | None -> ""
                | Some guard -> " if " ^ pp_expr guard)
              ^ " = " ^ pp_expr body)
            members
        in
        "impl " ^ pp_expr head ^ " = { " ^ join ", " members ^ " }"
    | STop_stmt stmt -> pp_stmt stmt
  in
  attrs ^ body

let file file =
  let buffer = Buffer.create 4096 in
  List.iter
    (fun attr ->
      Buffer.add_string buffer "#![";
      Buffer.add_string buffer (pp_attr attr);
      Buffer.add_string buffer "]\n")
    file.file_attrs;
  List.iter
    (fun item ->
      Buffer.add_string buffer (pp_top_item item);
      Buffer.add_char buffer '\n')
    file.items;
  Buffer.contents buffer
