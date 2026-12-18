(* Script wrapping: spec 01 section 1.4.3 and 2.3.
   Top-level script statements are collected into one `run ()` definition
   whose body is an immediate block.  Imports and declarations are kept. *)

let is_stmt_item (item : Surface_ast.s_top_item) =
  match item.Surface_ast.skind with
  | Surface_ast.STop_stmt _ -> true
  | _ -> false

let is_script (file : Surface_ast.file) =
  List.exists is_stmt_item file.Surface_ast.items

let wrap (file : Surface_ast.file) : Surface_ast.file =
  if not (is_script file) then file
  else
    let stmts = ref [] in
    let kept = ref [] in
    List.iter
      (fun (item : Surface_ast.s_top_item) ->
        match item.Surface_ast.skind with
        | Surface_ast.STop_stmt stmt -> stmts := stmt :: !stmts
        | _ -> kept := item :: !kept)
      file.Surface_ast.items;
    let stmts = List.rev !stmts in
    let kept = List.rev !kept in
    let span =
      match stmts with
      | [] -> Span.dummy
      | first :: _ ->
          let first_span =
            match first with
            | Surface_ast.SStmt_let { span; _ } -> span
            | Surface_ast.SStmt_let_op { span; _ } -> span
            | Surface_ast.SStmt_expr e -> e.Surface_ast.sspan
          in
          first_span
    in
    let body =
      { Surface_ast.sdesc = Surface_ast.SBlock stmts; sspan = span }
    in
    let unit_pat =
      { Surface_ast.spdesc = Surface_ast.SPLit Literal.LUnit; spspan = span }
    in
    let run =
      {
        Surface_ast.sattrs = [];
        skind =
          Surface_ast.STop_def
            {
              qname = [ "run" ];
              params = [ unit_pat ];
              guard = None;
              ty = None;
              rhs = `Expr body;
            };
        sspan = span;
      }
    in
    { file with Surface_ast.items = kept @ [ run ] }
