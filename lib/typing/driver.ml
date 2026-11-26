module C = Core_ast
module D = Decision_ir
module Names = Map.Make (String)
module Name_set = Set.Make (String)

type checked_module = { name : string; iface : Module_iface.t; typed : Typed_ast.program }
type input = { name : string; filename : string; program : C.program }

type lowering = {
  scopes : (string, Pattern.scope) Hashtbl.t;
  nominals : (int, Pattern.nominal) Hashtbl.t;
  constructors : (int * string, Pattern.constructor) Hashtbl.t;
  definitions : (D.global, Pattern.definition) Hashtbl.t;
  mutable modules : D.modul list;
}

let make_lowering () =
  {
    scopes = Hashtbl.create 8;
    nominals = Hashtbl.create 32;
    constructors = Hashtbl.create 32;
    definitions = Hashtbl.create 16;
    modules = [];
  }

exception Module_error of Diagnostic.t

let text = Symbol.text

let fail phase span format =
  Printf.ksprintf
    (fun message -> raise (Module_error (Diagnostic.make phase span message)))
    format

let module_fail span format = fail Diagnostic.Module span format
let type_fail span format = fail Diagnostic.Type span format
let ( let* ) = Result.bind
let find table name = Hashtbl.find_opt table name

let unique table span category name value =
  if Hashtbl.mem table name then module_fail span "duplicate %s %s" category name;
  Hashtbl.add table name value

let module_name filename =
  let base = Filename.basename filename in
  String.capitalize_ascii
    (try Filename.chop_extension base with Invalid_argument _ -> base)

let uses program =
  List.filter_map
    (fun (decl : C.decl) ->
      match decl.node with
      | C.D_use (name, items) -> Some (text name, decl.span, items)
      | _ -> None
    )
    program

let indexed_sources sources =
  let rec loop acc = function
    | [] -> Ok (List.rev acc)
    | (filename, source) :: rest ->
        let* program = Frontend.desugar_string ~filename source in
        let input = { name = module_name filename; filename; program } in
        loop (input :: acc) rest
  in
  loop [] sources

let rec bound_names acc (pat : C.pattern) =
  match pat.node with
  | C.P_var name -> Name_set.add (text name) acc
  | C.P_con (_, pats) | C.P_tuple pats -> List.fold_left bound_names acc pats
  | C.P_variant (_, pat) -> Option.fold ~none:acc ~some:(bound_names acc) pat
  | C.P_variant_peel (_, pat) | C.P_annot (pat, _) -> bound_names acc pat
  | C.P_record fields ->
      List.fold_left (fun acc (_, pat) -> bound_names acc pat) acc fields
  | C.P_row_record (fields, tail) ->
      let acc = List.fold_left (fun acc (_, pat) -> bound_names acc pat) acc fields in
      Option.fold ~none:acc ~some:(bound_names acc) tail
  | C.P_wild | C.P_literal _ | C.P_type _ -> acc

let dependencies module_name declared decl =
  let add bound acc names =
    let candidate =
      match names with
      | [ name ] ->
          let name = text name in
          if Name_set.mem name bound then None else Some name
      | [ modul; name ] when String.equal (text modul) module_name -> Some (text name)
      | _ -> None
    in
    match candidate with
    | Some name when Name_set.mem name declared -> Name_set.add name acc
    | _ -> acc
  in
  let rec pattern acc (pat : C.pattern) =
    match pat.node with
    | C.P_con (name, pats) -> List.fold_left pattern (add Name_set.empty acc name) pats
    | C.P_tuple pats -> List.fold_left pattern acc pats
    | C.P_variant (_, pat) -> Option.fold ~none:acc ~some:(pattern acc) pat
    | C.P_variant_peel (_, pat) | C.P_annot (pat, _) -> pattern acc pat
    | C.P_record fields -> List.fold_left (fun acc (_, pat) -> pattern acc pat) acc fields
    | C.P_row_record (fields, tail) ->
        let acc = List.fold_left (fun acc (_, pat) -> pattern acc pat) acc fields in
        Option.fold ~none:acc ~some:(pattern acc) tail
    | C.P_wild | C.P_var _ | C.P_literal _ | C.P_type _ -> acc
  in
  let rec expression bound acc (expr : C.expr) =
    let exprs = List.fold_left (expression bound) in
    let fields acc =
      List.fold_left (fun acc (_, value) -> expression bound acc value) acc
    in
    match expr.node with
    | C.E_var name -> add bound acc name
    | C.E_con name -> add Name_set.empty acc name
    | C.E_literal _ | C.E_variant _ | C.E_type _ | C.E_row_empty -> acc
    | C.E_neg x
    | C.E_annot (x, _)
    | C.E_select (x, _)
    | C.E_row_remove (x, _)
    | C.E_variant_inject (_, x) ->
        expression bound acc x
    | C.E_tuple xs -> exprs acc xs
    | C.E_record xs -> fields acc xs
    | C.E_row_extend (base, xs) | C.E_row_update (base, xs) ->
        fields (expression bound acc base) xs
    | C.E_apply (f, x) | C.E_seq (f, x) -> expression bound (expression bound acc f) x
    | C.E_if (cond, yes, no) ->
        expression bound (expression bound (expression bound acc cond) yes) no
    | C.E_fun (pat, body) -> expression (bound_names bound pat) (pattern acc pat) body
    | C.E_match (scrutinee, arms) ->
        List.fold_left
          (fun acc (arm : C.arm) ->
            expression
              (bound_names bound arm.arm_pattern)
              (pattern acc arm.arm_pattern) arm.arm_body
          )
          (expression bound acc scrutinee)
          arms
    | C.E_let (group, body) ->
        let bound_body =
          List.fold_left
            (fun acc (binding : C.binding) -> Name_set.add (text binding.bind_name) acc)
            bound group.bindings
        in
        let bound_rhs = if group.recursive then bound_body else bound in
        let acc =
          List.fold_left
            (fun acc (binding : C.binding) -> expression bound_rhs acc binding.bind_value)
            acc group.bindings
        in
        expression bound_body acc body
  in
  let acc =
    match decl.C.node with
    | C.D_let (_, binding) -> expression Name_set.empty Name_set.empty binding.bind_value
    | C.D_pattern (_, _, _, _, C.Pat_synonym pat) -> pattern Name_set.empty pat
    | C.D_pattern (_, _, _, _, C.Pat_view (_, binding, body)) ->
        expression (Name_set.singleton (text binding)) Name_set.empty body
    | _ -> Name_set.empty
  in
  Name_set.elements acc

type imports = {
  qualified : Module_iface.t Names.t;
  values : string Names.t;
  types : string Names.t;
  kinds : string Names.t;
  constructors : string Names.t;
  patterns : string Names.t;
}

let empty_imports qualified =
  {
    qualified;
    values = Names.empty;
    types = Names.empty;
    kinds = Names.empty;
    constructors = Names.empty;
    patterns = Names.empty;
  }

let add_import span module_name name scope =
  match Names.find_opt name scope with
  | Some other when not (String.equal other module_name) ->
      module_fail span "ambiguous import %s from %s and %s" name other module_name
  | Some _ -> scope
  | None -> Names.add name module_name scope

let import_items iface module_name span acc = function
  | C.Use_value name ->
      let name = text name in
      if Option.is_none (Module_iface.find_value iface name) then
        module_fail span "module %s has no public value %s" module_name name;
      { acc with values = add_import span module_name name acc.values }
  | C.Use_type (name, all) ->
      let name = text name in
      let typ = Module_iface.find_type iface name in
      let kind = Module_iface.find_kind iface name in
      let pat = Module_iface.find_pattern iface name in
      if Option.is_none typ && Option.is_none kind && (all || Option.is_none pat) then
        module_fail span "module %s has no public type, kind or pattern %s" module_name
          name;
      let present item scope =
        if Option.is_some item then add_import span module_name name scope else scope
      in
      let constructors =
        match (all, typ) with
        | true, Some (Kind.Nominal nominal) ->
            List.fold_left
              (fun scope (ctor, _) -> add_import span module_name ctor scope)
              acc.constructors nominal.constructors
        | _ -> acc.constructors
      in
      {
        acc with
        types = present typ acc.types;
        kinds = present kind acc.kinds;
        patterns = present pat acc.patterns;
        constructors;
      }

let imports ~interfaces program =
  let core = Names.find_opt "Core" interfaces in
  uses program
  |> List.fold_left
       (fun acc (module_name, span, items) ->
         match Names.find_opt module_name interfaces with
         | None -> module_fail span "unknown module %s" module_name
         | Some iface ->
             let acc =
               { acc with qualified = Names.add module_name iface acc.qualified }
             in
             List.fold_left (import_items iface module_name span) acc items
       )
       (empty_imports
          ( match core with
          | Some iface -> Names.singleton "Core" iface
          | None -> Names.empty
          )
       )

let lookup_import_with imports selected get =
  let find module_name name =
    match Names.find_opt module_name imports.qualified with
    | Some iface -> get module_name name iface
    | None -> None
  in
  function
  | [ name ] ->
      let module_name = Option.value (Names.find_opt name selected) ~default:"Core" in
      find module_name name
  | [ module_name; name ] -> find module_name name
  | _ -> None

let lookup_import imports selected get =
  lookup_import_with imports selected (fun _ name iface -> get iface name)

let local_or ~current local fallback = function
  | [ name ] as path -> (
      match local name with Some _ as x -> x | None -> fallback path
    )
  | [ module_name; name ] when String.equal current module_name -> local name
  | path -> fallback path

let freeze_export span name typ =
  if Types.free_vars typ <> [] then
    type_fail span "public value %s has an unresolved weak type: %s" name (Types.show typ);
  Types.freeze typ

let register_nominals (lowering : lowering) name (headers : Kind.checked_headers) =
  let rec arity n typ =
    match Types.repr typ with
    | Types.TForall (_, body) | Types.TQual (_, body) -> arity n body
    | Types.TArrow (_, result) -> arity (n + 1) result
    | _ -> n
  in
  List.iter
    (fun (decl : Kind.declaration) ->
      match decl.entry with
      | Alias _ -> ()
      | Nominal nominal ->
          let layout = nominal.layout in
          let constructors =
            List.map
              (fun (ctor, signature) ->
                let qualified = name ^ "." ^ ctor in
                let runtime : D.constructor =
                  {
                    tag = Symbol.id (Symbol.intern qualified);
                    arity = arity 0 signature.Kind.scheme;
                    name = qualified;
                    erased = layout = Kind.Newtype;
                  }
                in
                let entry : Pattern.constructor = { runtime; signature } in
                Hashtbl.add lowering.constructors (nominal.info.stamp, ctor) entry;
                entry
              )
              nominal.constructors
          in
          let entry : Pattern.nominal =
            {
              constructors;
              fields = nominal.fields;
              visibility = decl.visibility;
              owner = name;
              layout;
            }
          in
          Hashtbl.add lowering.nominals nominal.info.stamp entry
    )
    headers.types

let import_global imports selected get =
  lookup_import_with imports selected (fun owner key iface ->
      match get iface key with Some _ -> Some (owner, key) | None -> None
  )

let lower_program (lowering : lowering) ~name ~headers ~program ~imports ~env
    ~lookup_local_value ~typed_patterns ~groups ~recursive ~typed_values ~skipped_builtin
    =
  register_nominals lowering name headers;
  let resolve_value =
    local_or ~current:name
      (fun key -> Option.map (fun _ -> (name, key)) (lookup_local_value key))
      (import_global imports imports.values Module_iface.find_value)
  in
  let scope : Pattern.scope =
    {
      resolve_value =
        (function
        | [ "Ref"; (("new" | "get" | "set") as op) ] as path -> (
            match resolve_value path with
            | Some _ as found -> found
            | None -> Some ("Core", "ref_" ^ op)
          )
        | path -> resolve_value path
        );
      resolve_constructor =
        (function
        | ([ ctor ] | [ _; ctor ]) as path -> (
            match env.Infer.lookup_constructor path with
            | None -> None
            | Some entry -> find lowering.constructors (entry.Kind.owner.stamp, ctor)
          )
        | _ -> None
        );
      resolve_pattern =
        local_or ~current:name
          (fun key -> Option.map (fun _ -> (name, key)) (find typed_patterns key))
          (import_global imports imports.patterns Module_iface.find_pattern);
    }
  in
  Hashtbl.add lowering.scopes name scope;
  let builtins =
    List.filter_map
      (fun (decl : C.decl) ->
        match decl.node with
        | C.D_pattern (_, symbol, params, _, _) ->
            let key = text symbol in
            let entry = Option.get (env.Infer.lookup_pattern [ key ]) in
            let definition : Pattern.definition =
              {
                params;
                scheme = entry.pattern_scheme;
                rhs = Hashtbl.find typed_patterns key;
              }
            in
            Hashtbl.add lowering.definitions (name, key) definition;
            None
        | C.D_builtin (_, C.B_val (symbol, _, primitive)) ->
            let key = text symbol in
            if skipped_builtin key then None
            else Some (D.Builtin ((name, key), primitive, decl.span))
        | _ -> None
      )
      program
  in
  let context : Pattern.env =
    {
      current = name;
      scope = Hashtbl.find lowering.scopes;
      nominal = find lowering.nominals;
      definition = Hashtbl.find lowering.definitions;
    }
  in
  let lower key =
    match find typed_values key with
    | Some binding -> Pattern.lower context binding.Typed_ast.value
    | None -> (
        let definition = context.definition (name, key) in
        match definition.rhs with
        | Typed_ast.View (_, value) -> Pattern.lower context value
        | Typed_ast.Synonym _ -> Pattern.lower_synonym context definition
      )
  in
  let declarations =
    builtins
    @ List.map
        (fun group ->
          D.Bindings
            (recursive group, List.map (fun key -> ((name, key), lower key)) group)
        )
        groups
  in
  lowering.modules <- { D.name; declarations } :: lowering.modules

let check_program ~lowering ~name ~is_stdlib ~is_root ~interfaces ~prior_traits
    ~prior_instances program =
  let imports = imports ~interfaces program in
  let import_kind = lookup_import imports imports.kinds Module_iface.find_kind in
  let import_type = lookup_import imports imports.types Module_iface.find_type in
  let import_value = lookup_import imports imports.values Module_iface.find_value in
  let import_constructor =
    lookup_import imports imports.constructors Module_iface.find_constructor
  in
  let import_pattern = lookup_import imports imports.patterns Module_iface.find_pattern in
  let headers =
    Kind.headers ~module_name:name ~is_stdlib
      ~imports:{ Kind.lookup_kind = import_kind; lookup_type = import_type }
      program
  in
  let traits, instances =
    Trait_check.check ~module_name:name ~env:headers.env ~types:headers.types ~is_root
      ~prior_traits ~prior_instances program
  in
  let all_traits = List.rev_append traits prior_traits in
  let validate_signature span typ =
    Trait_check.validate_signature ~traits:all_traits span typ
  in
  List.iter
    (fun (decl : C.decl) ->
      let type_name =
        match decl.node with
        | C.D_type (_, def) -> Some def.type_name
        | C.D_newtype (_, def) -> Some def.newtype_name
        | C.D_alias (_, name, _, _) -> Some name
        | _ -> None
      in
      Option.iter
        (fun name ->
          match headers.env.lookup_type [ text name ] with
          | Some (Kind.Nominal nominal) ->
              List.iter
                (fun (_, scheme) -> validate_signature decl.span scheme)
                nominal.fields;
              List.iter
                (fun (_, (ctor : Kind.constructor)) ->
                  Trait_check.validate_signature ~purity:(not ctor.gadt)
                    ~traits:all_traits decl.span ctor.scheme
                )
                nominal.constructors
          | Some (Kind.Alias { params; body; _ }) ->
              validate_signature decl.span (Types.TForall (params, body))
          | None -> assert false
        )
        type_name
    )
    program;
  let newtypes = Hashtbl.create 8 in
  let add_newtype = function
    | Kind.Nominal nominal ->
        Option.iter
          (fun repr -> Hashtbl.add newtypes nominal.info.stamp repr)
          nominal.newtype_rhs
    | Kind.Alias _ -> ()
  in
  List.iter (fun (decl : Kind.declaration) -> add_newtype decl.entry) headers.types;
  Names.iter
    (fun _ iface ->
      List.iter (fun (_, entry) -> add_newtype entry) (Module_iface.types iface)
    )
    imports.qualified;
  let constructors = Hashtbl.create 16 in
  let records =
    List.filter_map
      (fun (decl : Kind.declaration) ->
        match decl.entry with
        | Kind.Nominal nominal ->
            List.iter
              (fun (ctor, entry) -> Hashtbl.add constructors ctor entry)
              nominal.constructors;
            if nominal.layout = Kind.Record then Some nominal else None
        | Kind.Alias _ -> None
      )
      headers.types
  in
  let imported_records =
    Names.fold
      (fun _ iface acc ->
        List.fold_left
          (fun acc (_, entry) ->
            match entry with
            | Kind.Nominal nominal when nominal.layout = Kind.Record -> nominal :: acc
            | _ -> acc
          )
          acc (Module_iface.types iface)
      )
      imports.qualified []
  in
  let values = Hashtbl.create 16 and patterns = Hashtbl.create 8 in
  let signatures = Hashtbl.create 16 and definitions = Hashtbl.create 16 in
  let typed_values = Hashtbl.create 16 in
  let typed_patterns = Hashtbl.create 8 in
  let lookup_local_value key =
    match find values key with
    | Some _ as value -> value
    | None -> Option.map (fun (_, _, scheme) -> scheme) (find signatures key)
  in
  let default_local_constructor =
    local_or ~current:name (find constructors) import_constructor
  in
  let env : Infer.env =
    let lookup_value = local_or ~current:name lookup_local_value import_value in
    let lookup_constructor = function
      | [ "List"; (("Nil" | "Cons") as ctor) ] as path -> (
          match default_local_constructor path with
          | Some _ as result -> result
          | None ->
              if is_stdlib then find constructors ctor
              else import_constructor [ "Core"; ctor ]
        )
      | path -> default_local_constructor path
    in
    let lookup_value = function
      | [ "Ref"; (("new" | "get" | "set") as primitive) ] as path -> (
          match lookup_value path with
          | Some _ as result -> result
          | None ->
              let key = "ref_" ^ primitive in
              if is_stdlib then lookup_local_value key else import_value [ "Core"; key ]
        )
      | path -> lookup_value path
    in
    {
      current_module = name;
      kinds = headers.env;
      lookup_value;
      lookup_constructor;
      lookup_pattern = local_or ~current:name (find patterns) import_pattern;
      records = records @ imported_records;
      lookup_newtype = find newtypes;
      validate_signature;
    }
  in
  let skipped_builtin key = is_stdlib && String.equal key "pack" in
  let register_signature (decl : C.decl) visibility symbol typ =
    let key = text symbol in
    if not (skipped_builtin key) then (
      let scheme = Kind.signature headers.env typ in
      validate_signature typ.span scheme;
      unique signatures decl.span "value signature" key (visibility, decl.span, scheme)
    )
  in
  let definitions_order =
    List.filter_map
      (fun (decl : C.decl) ->
        match decl.node with
        | C.D_val (visibility, symbol, typ)
        | C.D_builtin (visibility, C.B_val (symbol, typ, _)) ->
            register_signature decl visibility symbol typ;
            None
        | C.D_let (_, binding) ->
            let key = text binding.bind_name in
            unique definitions decl.span "definition" key decl;
            Some key
        | C.D_pattern (_, symbol, _, _, _) ->
            let key = text symbol in
            if Hashtbl.mem constructors key then
              module_fail decl.span "pattern %s duplicates a constructor" key;
            unique definitions decl.span "definition" key decl;
            Some key
        | C.D_trait _ | C.D_impl _ -> None
        | C.D_open _ | C.D_extend _ | C.D_override _ ->
            type_fail decl.span "open dispatch checking is not part of Phase 1a"
        | _ -> None
      )
      program
  in
  let declared = Name_set.of_list definitions_order in
  let edges = Hashtbl.create (List.length definitions_order) in
  List.iter
    (fun key ->
      Hashtbl.add edges key (dependencies name declared (Hashtbl.find definitions key))
    )
    definitions_order;
  let adjacent key = Hashtbl.find edges key in
  let recursive = function [ key ] -> List.mem key (adjacent key) | _ -> true in
  let check_group group =
    let recursive = recursive group in
    let declarations = List.map (Hashtbl.find definitions) group in
    match declarations with
    | [ { C.node = C.D_pattern (_, symbol, params, annot, rhs); span } ]
      when not recursive ->
        let entry, typed = Infer.check_pattern env span params annot rhs in
        let key = text symbol in
        Hashtbl.add patterns key entry;
        Hashtbl.add typed_patterns key typed
    | _ ->
        let bindings =
          List.map
            (fun (decl : C.decl) ->
              match decl.node with
              | C.D_let (_, binding) ->
                  let signature =
                    Option.map
                      (fun (_, _, scheme) -> scheme)
                      (find signatures (text binding.bind_name))
                  in
                  { Infer.binding; span = decl.span; signature }
              | _ -> type_fail decl.span "cyclic pattern synonym"
            )
            declarations
        in
        Infer.check_group env ~recursive bindings
        |> List.iter (fun (binding : Typed_ast.binding) ->
            Hashtbl.add values (text binding.name) binding.scheme;
            Hashtbl.add typed_values (text binding.name) binding
        )
  in
  let groups = Scc.groups adjacent definitions_order in
  List.iter check_group groups;
  let exported_values = ref Names.empty in
  let export name span scheme =
    exported_values := Names.add name (freeze_export span name scheme) !exported_values
  in
  let exported_patterns = ref [] in
  let typed =
    List.map
      (fun (decl : C.decl) ->
        match decl.node with
        | C.D_let (visibility, binding) ->
            let key = text binding.bind_name in
            let typed = Hashtbl.find typed_values key in
            if visibility <> C.Private then export key decl.span typed.Typed_ast.scheme;
            Typed_ast.Value (visibility, typed)
        | C.D_pattern (visibility, symbol, _, _, _) ->
            let key = text symbol in
            let entry = Hashtbl.find patterns key in
            let scheme = entry.Infer.pattern_scheme in
            if visibility <> C.Private then
              exported_patterns :=
                (key, { entry with pattern_scheme = freeze_export decl.span key scheme })
                :: !exported_patterns;
            Typed_ast.Pattern (decl, scheme, Hashtbl.find typed_patterns key)
        | _ -> Typed_ast.Static decl
      )
      program
  in
  Hashtbl.iter
    (fun key (visibility, span, signature) ->
      if visibility <> C.Private && not (Names.mem key !exported_values) then
        export key span signature
    )
    signatures;
  let iface =
    Module_iface.create ~kinds:headers.kinds ~types:headers.types
      ~values:(Names.bindings !exported_values)
      ~patterns:!exported_patterns ~traits ~instances
  in
  Option.iter
    (fun lowering ->
      lower_program lowering ~name ~headers ~program ~imports ~env ~lookup_local_value
        ~typed_patterns ~groups ~recursive ~typed_values ~skipped_builtin
    )
    lowering;
  { name; iface; typed }

let with_source by_file (error : Diagnostic.t) =
  match Names.find_opt (Span.file error.span) by_file with
  | Some source -> Diagnostic.with_source source error
  | None when String.equal (Span.file error.span) "stdlib/core.mf" ->
      Diagnostic.with_source Stdlib_source.source error
  | None -> error

let check_sources_with ?root ~lowering sources =
  let* inputs = indexed_sources sources in
  let root =
    match root with
    | Some _ as root -> root
    | None -> List.fold_left (fun _ (input : input) -> Some input.name) None inputs
  in
  let by_file = Names.of_list sources in
  try
    let by_name = Hashtbl.create (List.length inputs) in
    List.iter
      (fun (input : input) ->
        if String.equal input.name "Core" then
          module_fail (Span.initial input.filename) "Core is a reserved module name";
        unique by_name (Span.initial input.filename) "module" input.name input
      )
      inputs;
    let dependency_map = Hashtbl.create (List.length inputs) in
    List.iter
      (fun (input : input) ->
        let edges =
          uses input.program
          |> List.filter_map (fun (dependency, span, _) ->
              if String.equal dependency "Core" then None
              else if Hashtbl.mem by_name dependency then Some (dependency, span)
              else module_fail span "unknown module %s" dependency
          )
        in
        Hashtbl.add dependency_map input.name edges
      )
      inputs;
    let adjacent name = List.map fst (Hashtbl.find dependency_map name) in
    let order =
      Scc.groups adjacent (List.map (fun (input : input) -> input.name) inputs)
    in
    let ordered =
      List.map
        (function
          | [ name ] when not (List.mem name (adjacent name)) -> Hashtbl.find by_name name
          | name :: _ as group ->
              let _, span =
                List.find
                  (fun (dep, _) -> List.mem dep group)
                  (Hashtbl.find dependency_map name)
              in
              module_fail span "cyclic use dependency among modules: %s"
                (String.concat ", " group)
          | [] -> assert false
          )
        order
    in
    let* core = Frontend.load_stdlib () in
    let core =
      check_program ~lowering ~name:"Core" ~is_stdlib:true ~is_root:false
        ~interfaces:Names.empty ~prior_traits:[] ~prior_instances:[] core
    in
    let _, _, _, checked =
      List.fold_left
        (fun (interfaces, prior_traits, prior_instances, acc) (input : input) ->
          let checked =
            check_program ~lowering ~name:input.name ~is_stdlib:false
              ~is_root:(root = Some input.name) ~interfaces ~prior_traits ~prior_instances
              input.program
          in
          ( Names.add input.name checked.iface interfaces,
            List.rev_append (Module_iface.traits checked.iface) prior_traits,
            List.rev_append (Module_iface.instances checked.iface) prior_instances,
            checked :: acc
          )
        )
        ( Names.singleton "Core" core.iface,
          Module_iface.traits core.iface,
          Module_iface.instances core.iface,
          []
        )
        ordered
    in
    Ok (List.rev checked)
  with
  | Module_error error
  | Kind.Error error
  | Infer.Error error
  | Pattern.Error error
  | Trait_check.Error error
  ->
    Error (with_source by_file error)

let typecheck_sources sources = check_sources_with ~lowering:None sources
let check_sources sources = check_sources_with ~lowering:(Some (make_lowering ())) sources

let compile_sources_with_root ?root sources =
  let lowering = make_lowering () in
  let* _ = check_sources_with ?root ~lowering:(Some lowering) sources in
  Ok (List.rev_map Anf.lower lowering.modules)

let compile_sources sources = compile_sources_with_root sources

let run_sources ?print ?entry sources =
  match (entry, List.fold_left (fun _ (file, _) -> Some file) None sources) with
  | _, None ->
      Error (Diagnostic.make Diagnostic.Module (Span.initial "") "no source modules")
  | entry, Some path ->
      let entry = Option.value entry ~default:(module_name path) in
      let* modules = compile_sources_with_root ~root:entry sources in
      Eval.run ?print ~entry modules
      |> Result.map_error (with_source (Names.of_list sources))

let read_sources filenames =
  let rec loop acc = function
    | [] -> Ok (List.rev acc)
    | filename :: rest -> (
        match Frontend.read_file filename with
        | source -> loop ((filename, source) :: acc) rest
        | exception Sys_error message ->
            Error (Diagnostic.make Diagnostic.Module (Span.initial filename) message)
      )
  in
  loop [] filenames

let check_modules filenames =
  let* sources = read_sources filenames in
  check_sources sources

let run_modules ?print ?entry filenames =
  let* sources = read_sources filenames in
  run_sources ?print ?entry sources
