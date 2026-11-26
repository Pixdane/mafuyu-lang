type checked_module = { name : string; iface : Module_iface.t; typed : Typed_ast.program }

val typecheck_sources :
  (string * string) list -> (checked_module list, Diagnostic.t) result
(** Run through type inference only, without compiling/checking patterns. *)

val check_sources : (string * string) list -> (checked_module list, Diagnostic.t) result
(** Check user modules in dependency order, including pattern coverage. Source names
    determine module names by capitalizing the file stem. Core is implicit and is not in
    the result. *)

val check_modules : string list -> (checked_module list, Diagnostic.t) result
(** Read and check a collection of Mafuyu source files. *)

val compile_sources : (string * string) list -> (Anf.modul list, Diagnostic.t) result
(** Lower Core and all user modules to shared, dependency-ordered ANF. *)

val run_sources :
  ?print:(string -> unit) ->
  ?entry:string ->
  (string * string) list ->
  (Value.value, Diagnostic.t) result
(** Check and run the entry module's [main]. The default entry is the last source. *)

val run_modules :
  ?print:(string -> unit) ->
  ?entry:string ->
  string list ->
  (Value.value, Diagnostic.t) result
(** Read files and run them in dependency order. *)
