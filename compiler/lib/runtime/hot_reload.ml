(** Hot reload: compile a candidate world, classify the type delta, remap unchanged
    nominal stamps, migrate persistent roots and atomically publish the new world. *)

module Names = Map.Make (String)

type error =
  | Changed_type of string
  | Removed_type of string
  | Unsupported_constructor of string
  | Missing_instance of string
  | Invalid_migrator of string
  | Key_collision of string
  | Invalid_stamp of int

exception Reload_error of error

let pp_error = function
  | Changed_type name ->
      Printf.sprintf "type %s changed structurally; its stamp cannot be reused" name
  | Removed_type name ->
      Printf.sprintf "type %s was removed; a retained root still mentions it" name
  | Unsupported_constructor name ->
      Printf.sprintf "migration cannot build a default for constructor %s" name
  | Missing_instance key -> Printf.sprintf "no instance dictionary for %s" key
  | Invalid_migrator message -> Printf.sprintf "invalid migrator registration: %s" message
  | Key_collision name ->
      Printf.sprintf
        "migrated container '%s' collides under the new Ord instance; the value cannot \
         be          represented without loss"
        name
  | Invalid_stamp stamp -> Printf.sprintf "unknown type stamp %d" stamp

let stamps_of_type typ =
  let found = Hashtbl.create 8 in
  let rec go typ =
    match Types.repr typ with
    | Types.TCon info -> Hashtbl.replace found info.stamp ()
    | Types.TApp (function_, argument) ->
        go function_;
        go argument
    | Types.TArrow (domain, codomain) ->
        go domain;
        go codomain
    | Types.TTuple elements -> List.iter go elements
    | Types.TForall (_, body) | Types.TQual (_, body) -> go body
    | Types.TRow_empty | Types.TTraits_empty -> ()
    | Types.TRow_extend (_, field, rest) ->
        go field;
        go rest
    | Types.TTraits_extend (field, rest) ->
        go field;
        go rest
    | Types.TVar _ | Types.TBound _ | Types.TSkolem _ -> ()
  in
  go (Types.repr typ);
  found

let stamps_of_meta (meta : World.type_meta) =
  let found = Hashtbl.create 8 in
  let add typ =
    Hashtbl.iter (fun stamp () -> Hashtbl.replace found stamp ()) (stamps_of_type typ)
  in
  List.iter (fun (_, typ) -> add typ) meta.type_fields;
  List.iter (fun (_, typ) -> add typ) meta.type_constructors;
  Option.iter add meta.type_newtype_rhs;
  found

type snapshot = {
  compiled : Driver.lowered;
  world : World.t;
  types : (string, World.type_meta) Hashtbl.t;
  roots : (string * Value.TypeRep.t * Value.value) list;
}

type migrator =
  | Root_migrator of { root_name : string; fn : Value.value -> Value.value }
  | Type_migrator of {
      module_name : string;
      type_name : string;
      fn : Value.value -> Value.value;
    }

type migrators = migrator list

let empty_migrators : migrators = []
let key (meta : World.type_meta) = meta.type_origin ^ "." ^ meta.type_name

let fingerprint (meta : World.type_meta) =
  let field (name, typ) = name ^ ":" ^ Types.show typ in
  let constructor (name, typ) = name ^ ":" ^ Types.show typ in
  String.concat "|"
    [
      Types.show_kind meta.type_kind;
      ( match meta.type_layout with
      | Kind.Abstract -> "abstract"
      | Kind.Record -> "record"
      | Kind.Sum -> "sum"
      | Kind.Newtype -> "newtype"
      );
      ( match meta.type_visibility with
      | Core_ast.Private -> "private"
      | Core_ast.Public -> "public"
      | Core_ast.Public_opaque -> "public_opaque"
      );
      string_of_bool meta.type_persistable;
      String.concat "," (List.map field meta.type_fields);
      String.concat "," (List.map constructor meta.type_constructors);
      (match meta.type_newtype_rhs with Some typ -> Types.show typ | None -> "-");
    ]

let snapshot_of_compiled compiled world =
  let types = Hashtbl.create 64 in
  Hashtbl.iter
    (fun _ (meta : World.type_meta) -> Hashtbl.replace types (key meta) meta)
    world.World.types;
  let roots = World.root_list world in
  Ok { compiled; world; types; roots }

let compile ?root sources =
  match Driver.compile_lowered ?root sources with
  | Result.Error diagnostic -> Error diagnostic
  | Ok compiled ->
      let world = Driver.build_world compiled in
      snapshot_of_compiled compiled world

let compile_files ?root filenames =
  match Driver.read_sources filenames with
  | Result.Error diagnostic -> Error diagnostic
  | Ok sources -> compile ?root sources

let fresh_stamp_ref = ref 0

let next_stamp above =
  let candidate = max !fresh_stamp_ref (above + 1) in
  fresh_stamp_ref := candidate + 1;
  candidate

let rewrite_stamp mapping stamp =
  match Hashtbl.find_opt mapping stamp with
  | Some replacement -> replacement
  | None -> stamp

let rewrite_test mapping (test : Decision_ir.test) =
  match test with
  | Decision_ir.Typerep_is_con stamp ->
      Decision_ir.Typerep_is_con (rewrite_stamp mapping stamp)
  | ( Decision_ir.Literal_is _ | Decision_ir.Tag_is _ | Decision_ir.Poly_is _
    | Decision_ir.Typerep_is_app | Decision_ir.Typerep_is_row_type _ ) as unchanged ->
      unchanged

let rec rewrite_type_pattern mapping (pattern : Decision_ir.type_pattern) =
  match pattern with
  | Decision_ir.TP_var index -> Decision_ir.TP_var index
  | Decision_ir.TP_con (stamp, name) ->
      Decision_ir.TP_con (rewrite_stamp mapping stamp, name)
  | Decision_ir.TP_app (function_, argument) ->
      Decision_ir.TP_app
        (rewrite_type_pattern mapping function_, rewrite_type_pattern mapping argument)
  | Decision_ir.TP_row_type fields ->
      Decision_ir.TP_row_type
        (List.map
           (fun (label, field) -> (label, rewrite_type_pattern mapping field))
           fields
        )
  | Decision_ir.TP_row_proto elements ->
      Decision_ir.TP_row_proto (List.map (rewrite_type_pattern mapping) elements)

let rewrite_dispatch_entry mapping (entry : Decision_ir.dispatch_entry) =
  { entry with Decision_ir.node = List.map (rewrite_type_pattern mapping) entry.node }

let rec rewrite_atom mapping = function
  | Anf.Var _ as atom -> atom
  | Anf.Literal _ as atom -> atom
  | Anf.Constructor _ as atom -> atom
  | Anf.Method_stub (slot, captures) -> Anf.Method_stub (slot, captures)
  | Anf.Fun (parameter, body) -> Anf.Fun (parameter, rewrite_term mapping body)

and rewrite_atoms mapping atoms = List.map (rewrite_atom mapping) atoms

and rewrite_rhs mapping = function
  | Anf.Atom atom -> Anf.Atom (rewrite_atom mapping atom)
  | Anf.Tuple atoms -> Anf.Tuple (Array.map (rewrite_atom mapping) atoms)
  | Anf.Array atoms -> Anf.Array (Array.map (rewrite_atom mapping) atoms)
  | Anf.Record fields ->
      Anf.Record (Array.map (fun (name, atom) -> (name, rewrite_atom mapping atom)) fields)
  | Anf.Row_extend (fields, tail) ->
      Anf.Row_extend
        ( Array.map (fun (name, atom) -> (name, rewrite_atom mapping atom)) fields,
          rewrite_atom mapping tail
        )
  | Anf.Row_update (base, fields) ->
      Anf.Row_update
        ( rewrite_atom mapping base,
          Array.map (fun (name, atom) -> (name, rewrite_atom mapping atom)) fields
        )
  | Anf.Row_remove (base, label) -> Anf.Row_remove (rewrite_atom mapping base, label)
  | Anf.Make_dict (supers, methods) ->
      Anf.Make_dict
        (Array.map (rewrite_atom mapping) supers, Array.map (rewrite_atom mapping) methods)
  | Anf.Make_rec_dict (self, captures, supers, methods) ->
      Anf.Make_rec_dict
        ( self,
          List.map (fun (slot, atom) -> (slot, rewrite_atom mapping atom)) captures,
          rewrite_atoms mapping supers,
          rewrite_atoms mapping methods
        )
  | Anf.Method_stub (slot, captures) -> Anf.Method_stub (slot, captures)
  | Anf.Dict_super (dict, index) -> Anf.Dict_super (rewrite_atom mapping dict, index)
  | Anf.Dict_method (dict, index) -> Anf.Dict_method (rewrite_atom mapping dict, index)
  | Anf.Make_once atom -> Anf.Make_once (rewrite_atom mapping atom)
  | Anf.Force_once atom -> Anf.Force_once (rewrite_atom mapping atom)
  | Anf.Row_dict_empty -> Anf.Row_dict_empty
  | Anf.Row_dict_extend (label, field, tail) ->
      Anf.Row_dict_extend (label, rewrite_atom mapping field, rewrite_atom mapping tail)
  | Anf.Row_dict_super (dict, index) ->
      Anf.Row_dict_super (rewrite_atom mapping dict, index)
  | Anf.Row_dict_field (label, dict) ->
      Anf.Row_dict_field (label, rewrite_atom mapping dict)
  | Anf.Row_dict_rest (label, dict) -> Anf.Row_dict_rest (label, rewrite_atom mapping dict)
  | Anf.Typerep_con (stamp, name) -> Anf.Typerep_con (rewrite_stamp mapping stamp, name)
  | Anf.Typerep_app (function_, argument) ->
      Anf.Typerep_app (rewrite_atom mapping function_, rewrite_atom mapping argument)
  | Anf.Typerep_row_type fields ->
      Anf.Typerep_row_type
        (Array.map (fun (label, atom) -> (label, rewrite_atom mapping atom)) fields)
  | Anf.Typerep_row_proto elements ->
      Anf.Typerep_row_proto (Array.map (rewrite_atom mapping) elements)
  | Anf.Typerep_row_type_extend (label, field, tail) ->
      Anf.Typerep_row_type_extend
        (label, rewrite_atom mapping field, rewrite_atom mapping tail)
  | Anf.Typerep_row_proto_extend (field, tail) ->
      Anf.Typerep_row_proto_extend (rewrite_atom mapping field, rewrite_atom mapping tail)
  | Anf.Typerep_same (left, right) ->
      Anf.Typerep_same (rewrite_atom mapping left, rewrite_atom mapping right)
  | Anf.Proto_dict_empty -> Anf.Proto_dict_empty
  | Anf.Proto_dict_extend (a, b, c) ->
      Anf.Proto_dict_extend
        (rewrite_atom mapping a, rewrite_atom mapping b, rewrite_atom mapping c)
  | Anf.Proto_dict_find (a, b) ->
      Anf.Proto_dict_find (rewrite_atom mapping a, rewrite_atom mapping b)
  | Anf.Proto_dict_remove (a, b) ->
      Anf.Proto_dict_remove (rewrite_atom mapping a, rewrite_atom mapping b)
  | Anf.Typerep_row_proto_remove (a, b) ->
      Anf.Typerep_row_proto_remove (rewrite_atom mapping a, rewrite_atom mapping b)
  | Anf.Poly (symbol, atom) -> Anf.Poly (symbol, rewrite_atom mapping atom)
  | Anf.Inject (symbol, atom) -> Anf.Inject (symbol, rewrite_atom mapping atom)
  | Anf.Project (projection, atom) -> Anf.Project (projection, rewrite_atom mapping atom)
  | Anf.Neg atom -> Anf.Neg (rewrite_atom mapping atom)
  | Anf.Call (function_, argument) ->
      Anf.Call (rewrite_atom mapping function_, rewrite_atom mapping argument)
  | Anf.Memo_apply (slot, view_slot, global, atom) ->
      Anf.Memo_apply (slot, view_slot, global, rewrite_atom mapping atom)
  | Anf.Dispatch (id, reps, evidence, values) ->
      Anf.Dispatch
        ( id,
          rewrite_atoms mapping reps,
          rewrite_atoms mapping evidence,
          rewrite_atoms mapping values
        )

and rewrite_term mapping (term : Anf.term) =
  let node =
    match term.Anf.node with
    | Anf.Return atom -> Anf.Return (rewrite_atom mapping atom)
    | Anf.Let (local, rhs, body) ->
        Anf.Let (local, rewrite_rhs mapping rhs, rewrite_term mapping body)
    | Anf.Let_rec (bindings, body) ->
        Anf.Let_rec
          ( List.map (fun (local, atom) -> (local, rewrite_atom mapping atom)) bindings,
            rewrite_term mapping body
          )
    | Anf.If (condition, then_, else_) ->
        Anf.If
          ( rewrite_atom mapping condition,
            rewrite_term mapping then_,
            rewrite_term mapping else_
          )
    | Anf.Test (test, scrutinee, then_, else_) ->
        Anf.Test
          ( rewrite_test mapping test,
            rewrite_atom mapping scrutinee,
            rewrite_term mapping then_,
            rewrite_term mapping else_
          )
    | Anf.Tail_call (function_, argument) ->
        Anf.Tail_call (rewrite_atom mapping function_, rewrite_atom mapping argument)
    | Anf.Join (label, parameter, left, right) ->
        Anf.Join (label, parameter, rewrite_term mapping left, rewrite_term mapping right)
    | Anf.Jump (label, argument) ->
        Anf.Jump (label, Option.map (rewrite_atom mapping) argument)
    | Anf.Memo_scope (slot, body) -> Anf.Memo_scope (slot, rewrite_term mapping body)
    | Anf.Fail message -> Anf.Fail message
  in
  { term with Anf.node }

let rewrite_models mapping modules =
  List.map
    (fun (module_ : Anf.modul) ->
      {
        module_ with
        Anf.declarations =
          List.map
            (fun (top : Anf.top) ->
              match top with
              | Anf.Builtin _ -> top
              | Anf.Dispatch_table (id, entries) ->
                  Anf.Dispatch_table
                    (id, List.map (rewrite_dispatch_entry mapping) entries)
              | Anf.Bindings (recursive, bindings) ->
                  Anf.Bindings
                    ( recursive,
                      List.map
                        (fun (global, term) -> (global, rewrite_term mapping term))
                        bindings
                    )
              | Anf.Dictionaries entries ->
                  Anf.Dictionaries
                    (List.map
                       (fun (global, term) -> (global, rewrite_term mapping term))
                       entries
                    )
            )
            module_.Anf.declarations;
      }
    )
    modules

let rebuild_types world mapping =
  let entries = Hashtbl.fold (fun _ meta acc -> meta :: acc) world.World.types [] in
  Hashtbl.reset world.World.types;
  List.iter
    (fun (meta : World.type_meta) ->
      let stamp = rewrite_stamp mapping meta.type_stamp in
      Hashtbl.replace world.World.types stamp { meta with World.type_stamp = stamp }
    )
    entries

let changed_stamps old_types new_types =
  let changed = Hashtbl.create 8 in
  Hashtbl.iter
    (fun name (new_meta : World.type_meta) ->
      match Hashtbl.find_opt old_types name with
      | Some old_meta when not (String.equal (fingerprint old_meta) (fingerprint new_meta))
        ->
          Hashtbl.replace changed old_meta.type_stamp name
      | Some _ -> ()
      | None -> ()
    )
    new_types;
  changed

let contains_one stamp representation =
  let single = Hashtbl.create 1 in
  Hashtbl.replace single stamp ();
  Migrate.contains_stamp single representation

let parameter_count (meta : World.type_meta) =
  let rec count kind =
    match kind with Types.KArrow (_, rest) -> 1 + count rest | _ -> 0
  in
  count meta.type_kind

let ordering_sign value =
  let lt = Symbol.id (Symbol.intern "Core.LT")
  and eq = Symbol.id (Symbol.intern "Core.EQ") in
  match Value.force_lazy value with
  | Value.VVariant { tag; _ } when tag = lt -> -1
  | Value.VVariant { tag; _ } when tag = eq -> 0
  | Value.VVariant _ -> 1
  | _ -> raise (Reload_error (Missing_instance "Ord.compare did not return Ordering"))

let compare_values ord left right =
  let compare = Value.dict_method ord 0 in
  ordering_sign (Eval.apply_value () (Eval.apply_value () compare left) right)

let check_migrated_container name value =
  let rec check value =
    match Value.force_lazy value with
    | Value.VSet { ord; elems; _ } ->
        let sorted = List.sort (compare_values ord) elems in
        let rec unique = function
          | [] | [ _ ] -> true
          | left :: (right :: _ as rest) ->
              if compare_values ord left right = 0 then false else unique rest
        in
        if not (unique sorted) then raise (Reload_error (Key_collision name))
    | Value.VMap { ord; entries; _ } ->
        let sorted =
          List.sort (fun (left, _) (right, _) -> compare_values ord left right) entries
        in
        let rec unique = function
          | [] | [ _ ] -> true
          | (left, _) :: ((right, _) :: _ as rest) ->
              if compare_values ord left right = 0 then false else unique rest
        in
        if not (unique sorted) then raise (Reload_error (Key_collision name))
    | Value.VTuple { elems; _ } -> Array.iter check elems
    | Value.VRec { fields; _ } -> Array.iter (fun (_, value) -> check value) fields
    | Value.VVariant { payload; _ } | Value.VPolyVar { payload; _ } -> check payload
    | Value.VAny { payload; _ } -> check payload
    | Value.VArray elems -> Array.iter check elems
    | Value.VRef cell -> check !cell
    | Value.VUnit | Value.VBool _ | Value.VInt _ | Value.VFloat _ | Value.VString _
    | Value.VFun1 _ | Value.VFun2 _ | Value.VFun3 _ | Value.VFun4 _ | Value.VFunN _
    | Value.VDict _ | Value.VRowDict _ | Value.VProtoEntry _ | Value.VOnce _
    | Value.VTypeRep _ | Value.VSelf _ | Value.VMethod_stub _ | Value.VNative _ ->
        ()
  in
  check value

let validate_migrators (previous : snapshot) (next : snapshot) migrators =
  List.iter
    (function
      | Root_migrator { root_name; _ } ->
          if
            not
              (List.exists
                 (fun (name, _, _) -> String.equal name root_name)
                 previous.roots
              )
          then
            raise
              (Reload_error
                 (Invalid_migrator
                    (Printf.sprintf "root '%s' does not exist in the retired world"
                       root_name
                    )
                 )
              )
      | Type_migrator { module_name; type_name; _ } -> (
          let name = module_name ^ "." ^ type_name in
          match Hashtbl.find_opt next.types name with
          | None ->
              raise
                (Reload_error
                   (Invalid_migrator
                      (Printf.sprintf "type '%s' does not exist in the candidate world"
                         name
                      )
                   )
                )
          | Some meta ->
              if parameter_count meta <> 0 then
                raise
                  (Reload_error
                     (Invalid_migrator
                        (Printf.sprintf
                           "parameterized type migrator for '%s' requires a \
                            structured                             signature that this \
                            runtime cannot encode"
                           name
                        )
                     )
                  );
              if meta.type_layout <> Kind.Newtype && meta.type_layout <> Kind.Abstract
              then
                raise
                  (Reload_error
                     (Invalid_migrator
                        (Printf.sprintf
                           "type migrator target '%s' must be an opaque or \
                            newtype                             declaration"
                           name
                        )
                     )
                  );
              if not meta.type_persistable then
                raise
                  (Reload_error
                     (Invalid_migrator
                        (Printf.sprintf
                           "type migrator target '%s' is not a validated Persist type"
                           name
                        )
                     )
                  )
        )
      )
    migrators

let find_root_migrator migrators root_name =
  List.find_map
    (function
      | Root_migrator { root_name = name; fn } when String.equal name root_name -> Some fn
      | _ -> None
      )
    migrators

let find_type_migrator migrators (representation : Value.TypeRep.t) =
  match Value.TypeRep.desc representation with
  | Value.TypeRep.RCon { name; _ } ->
      List.find_map
        (function
          | Type_migrator { type_name; fn; _ } when String.equal type_name name -> Some fn
          | _ -> None
          )
        migrators
  | _ -> None

let reload ?(migrators = empty_migrators) (previous : snapshot) sources =
  match Driver.compile_lowered sources with
  | Result.Error diagnostic -> Error diagnostic
  | Ok compiled -> (
      let types = Hashtbl.create 64 in
      List.iter
        (fun (name, meta) -> Hashtbl.replace types name meta)
        (Driver.lowered_types compiled);
      let next = { compiled; world = previous.world; types; roots = previous.roots } in
      let old_above =
        Hashtbl.fold
          (fun _ (meta : World.type_meta) acc -> max acc meta.type_stamp)
          previous.types 0
      in
      let new_above =
        Hashtbl.fold
          (fun _ (meta : World.type_meta) acc -> max acc meta.type_stamp)
          next.types 0
      in
      let above = max old_above new_above in
      try
        let new_key_of_stamp = Hashtbl.create 64 in
        Hashtbl.iter
          (fun name (meta : World.type_meta) ->
            Hashtbl.replace new_key_of_stamp meta.type_stamp name
          )
          next.types;
        let old_key_of_stamp = Hashtbl.create 64 in
        Hashtbl.iter
          (fun name (meta : World.type_meta) ->
            Hashtbl.replace old_key_of_stamp meta.type_stamp name
          )
          previous.types;
        let physical = Hashtbl.create 8 in
        let removed = Hashtbl.create 8 in
        Hashtbl.iter
          (fun name (old_meta : World.type_meta) ->
            match Hashtbl.find_opt next.types name with
            | None -> Hashtbl.replace removed old_meta.type_stamp name
            | Some meta ->
                if not (String.equal (fingerprint old_meta) (fingerprint meta)) then
                  Hashtbl.replace physical name meta
          )
          previous.types;
        (* A surviving type whose static fields or constructors mention a physically
            changed type must receive a fresh stamp too; it may not be opaque, so the
            migration step can descend structurally. *)
        let rec propagate () =
          let changed_any = ref false in
          Hashtbl.iter
            (fun name (meta : World.type_meta) ->
              if not (Hashtbl.mem physical name) then (
                let stamps = stamps_of_meta meta in
                let dependent = ref false in
                Hashtbl.iter
                  (fun stamp () ->
                    match Hashtbl.find_opt new_key_of_stamp stamp with
                    | Some key when Hashtbl.mem physical key -> dependent := true
                    | _ -> ()
                  )
                  stamps;
                if !dependent then begin
                  Hashtbl.replace physical name meta;
                  changed_any := true
                end
              )
            )
            next.types;
          if !changed_any then propagate ()
        in
        propagate ();
        let mapping = Hashtbl.create 64 in
        let changed = Hashtbl.create 8 in
        Hashtbl.iter
          (fun name (meta : World.type_meta) ->
            match Hashtbl.find_opt previous.types name with
            | Some old_meta when not (Hashtbl.mem physical name) ->
                Hashtbl.replace mapping meta.type_stamp old_meta.type_stamp
            | Some old_meta ->
                Hashtbl.replace mapping meta.type_stamp (next_stamp above);
                Hashtbl.replace changed old_meta.type_stamp name
            | None -> Hashtbl.replace mapping meta.type_stamp (next_stamp above)
          )
          next.types;
        List.iter
          (fun (name, representation, _) ->
            let explicit =
              Option.is_some (find_root_migrator migrators name)
              || Option.is_some (find_type_migrator migrators representation)
            in
            if not explicit then begin
              Hashtbl.iter
                (fun stamp changed_name ->
                  if contains_one stamp representation then
                    raise (Reload_error (Changed_type changed_name))
                )
                changed;
              Hashtbl.iter
                (fun stamp removed_name ->
                  if contains_one stamp representation then
                    raise (Reload_error (Removed_type removed_name))
                )
                removed
            end
          )
          previous.roots;

        let modules = rewrite_models mapping next.compiled.modules in
        let compiled = { next.compiled with Driver.modules } in
        let world = Driver.build_world compiled in
        rebuild_types world mapping;
        let validated = { next with world; compiled } in
        validate_migrators previous validated migrators;
        let memo : (int, Value.value) Hashtbl.t = Hashtbl.create 32 in
        let roots =
          List.map
            (fun (name, representation, value) ->
              let migration =
                match find_root_migrator migrators name with
                | Some fn -> fn
                | None -> (
                    match find_type_migrator migrators representation with
                    | Some fn -> fn
                    | None ->
                        Migrate.value ~memo ~compare_values
                          ~on_collision:(fun () ->
                            raise (Reload_error (Key_collision name))
                          )
                          mapping world
                  )
              in
              let representation = Migrate.typerep mapping representation in
              let value = migration value in
              check_migrated_container name value;
              World.register_root world ~name ~typ:representation value;
              ( match String.index_opt name '.' with
              | Some index ->
                  let module_name = String.sub name 0 index in
                  let value_name =
                    String.sub name (index + 1) (String.length name - index - 1)
                  in
                  World.bind_global world (module_name, value_name) value
              | None -> ()
              );
              (name, representation, value)
            )
            previous.roots
        in
        Ok { next with world; compiled; roots }
      with
      | Reload_error error ->
          Error (Diagnostic.make Diagnostic.Runtime (Span.initial "") (pp_error error))
      | Value.Error message ->
          Error (Diagnostic.make Diagnostic.Runtime (Span.initial "") message)
      | Stack_overflow ->
          Error
            (Diagnostic.make Diagnostic.Runtime (Span.initial "")
               "migration exceeded the stack; the world was not published"
            )
    )
