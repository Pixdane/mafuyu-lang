module Names = Map.Make (String)

type t = {
  kinds : Types.kind Names.t;
  types : Kind.type_entry Names.t;
  values : Types.t Names.t;
  patterns : Infer.pattern_entry Names.t;
  constructors : Kind.constructor Names.t;
}

let create ~kinds ~types ~values ~patterns =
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
                        layout = Kind.Abstract;
                        constructors = [];
                        fields = [];
                      },
                    constructors
                  )
              | Kind.Nominal nominal ->
                  ( declaration.entry,
                    List.fold_left
                      (fun map (name, item) -> Names.add name item map)
                      constructors nominal.constructors
                  )
              | Kind.Alias _ -> (declaration.entry, constructors)
            in
            (Names.add declaration.name entry entries, constructors)
      )
      (Names.empty, Names.empty) types
  in
  {
    kinds;
    types;
    constructors;
    values = Names.of_list values;
    patterns = Names.of_list patterns;
  }

let find_kind t name = Names.find_opt name t.kinds
let find_type t name = Names.find_opt name t.types
let find_value t name = Names.find_opt name t.values
let find_pattern t name = Names.find_opt name t.patterns
let find_constructor t name = Names.find_opt name t.constructors
let values t = Names.bindings t.values
let types t = Names.bindings t.types
