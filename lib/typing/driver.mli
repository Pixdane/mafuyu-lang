type checked_module = { name : string; iface : Module_iface.t; typed : Typed_ast.program }

val check_sources : (string * string) list -> (checked_module list, Diagnostic.t) result
(** Check user modules in dependency order. Source names determine module names by
    capitalizing the file stem. Core is implicit and is not in the result. *)

val check_modules : string list -> (checked_module list, Diagnostic.t) result
(** Read and check a collection of Mafuyu source files. *)
