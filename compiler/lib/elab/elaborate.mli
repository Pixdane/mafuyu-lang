(** Elaborate modules in dependency order. Every returned module has passed
    Positivity, Totality and the independent Core_lint checker. *)
val check_modules : Renamer.lookup_meta -> Resolved_ast.modul list -> Core_ir.modul list
