module Names = Map.Make (String)

type t = {
  kinds : Types.kind Names.t;
  types : Kind.type_entry Names.t;
  values : Types.t Names.t;
  patterns : Infer.pattern_entry Names.t;
  constructors : Kind.constructor Names.t;
  traits : Trait_check.trait_info list;
  instances : Trait_check.instance_info list;
}

let create ~kinds ~types ~values ~patterns ~traits ~instances =
  (* The stamp is identity; variance and role are scope-specific facts. Substitute
     the export view everywhere, including aliases, field schemes and predicates. *)
  let views = Hashtbl.create 8 in
  List.iter
    (fun (declaration : Kind.declaration) ->
      match declaration.entry with
      | Kind.Nominal nominal when declaration.visibility <> Core_ast.Public ->
          let info = nominal.info in
          let variances =
            if declaration.visibility = Core_ast.Public_opaque then
              nominal.export_variances
            else List.map (fun _ -> Types.Invariant) info.variances
          in
          let roles = List.map (fun _ -> Types.Nominal) info.roles in
          Hashtbl.add views info.stamp { info with variances; roles }
      | _ -> ()
    )
    types;
  let export_info (info : Types.tcon_info) =
    match Hashtbl.find_opt views info.stamp with Some view -> view | None -> info
  in
  let export =
    if Hashtbl.length views = 0 then Fun.id else Types.map_constructors export_info
  in
  let export_nominal (nominal : Kind.nominal) =
    {
      nominal with
      info = export_info nominal.info;
      constructors =
        List.map
          (fun (name, (ctor : Kind.constructor)) ->
            ( name,
              { ctor with owner = export_info ctor.owner; scheme = export ctor.scheme }
            )
          )
          nominal.constructors;
      fields = List.map (fun (name, scheme) -> (name, export scheme)) nominal.fields;
      newtype_rhs =
        Option.map (fun (params, rhs) -> (params, export rhs)) nominal.newtype_rhs;
    }
  in
  let kinds =
    List.fold_left
      (fun map (name, visibility, kind) ->
        if visibility = Core_ast.Private then map else Names.add name kind map
      )
      Names.empty kinds
  in
  let types, constructors =
    List.fold_left
      (fun (entries, constructors) (declaration : Kind.declaration) ->
        match declaration.visibility with
        | Core_ast.Private -> (entries, constructors)
        | Core_ast.Public | Core_ast.Public_opaque ->
            let entry, constructors =
              match declaration.entry with
              | Kind.Nominal nominal when declaration.visibility = Core_ast.Public_opaque
                ->
                  ( Kind.Nominal
                      {
                        nominal with
                        info = export_info nominal.info;
                        layout = Kind.Abstract;
                        constructors = [];
                        fields = [];
                        newtype_rhs = None;
                      },
                    constructors
                  )
              | Kind.Nominal nominal ->
                  let nominal = export_nominal nominal in
                  ( Kind.Nominal nominal,
                    List.fold_left
                      (fun map (name, item) -> Names.add name item map)
                      constructors nominal.constructors
                  )
              | Kind.Alias alias ->
                  (Kind.Alias { alias with body = export alias.body }, constructors)
            in
            (Names.add declaration.name entry entries, constructors)
      )
      (Names.empty, Names.empty) types
  in
  {
    kinds;
    types;
    constructors;
    values = Names.of_list (List.map (fun (name, typ) -> (name, export typ)) values);
    patterns =
      Names.of_list
        (List.map
           (fun (name, (entry : Infer.pattern_entry)) ->
             (name, { entry with pattern_scheme = export entry.pattern_scheme })
           )
           patterns
        );
    traits = List.map (Trait_check.map_trait_types export) traits;
    instances = List.map (Trait_check.map_instance_types export) instances;
  }

let find_kind t name = Names.find_opt name t.kinds
let find_type t name = Names.find_opt name t.types
let find_value t name = Names.find_opt name t.values
let find_pattern t name = Names.find_opt name t.patterns
let find_constructor t name = Names.find_opt name t.constructors
let values t = Names.bindings t.values
let types t = Names.bindings t.types
let traits t = t.traits
let instances t = t.instances
