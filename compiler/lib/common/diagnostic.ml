type stage = Lexer | Parser | Renamer | Dep_dag | Elaborate | Positivity | Totality | Decide | Core_lint

type t = { stage : stage; span : Span.t; message : string }

exception Error of t

let raise_error stage span message = raise (Error { stage; span; message })

let stage_name = function
  | Lexer -> "Lexer"
  | Parser -> "Parser"
  | Renamer -> "Renamer"
  | Dep_dag -> "Dep_dag"
  | Elaborate -> "Elaborate"
  | Positivity -> "Positivity"
  | Totality -> "Totality"
  | Decide -> "Decide"
  | Core_lint -> "Core_lint"

let pp formatter { stage; span; message } =
  Format.fprintf formatter "%a: %s: %s" Span.pp span (stage_name stage) message
