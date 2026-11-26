module Names = Map.Make (String)

type t = {
  kinds : Types.kind Names.t;
  types : Kind.type_entry Names.t;
  persistence_nominals : Kind.nominal list;
  values : Types.t Names.t;
  methods : (Types.t * string) Names.t;
  patterns : Infer.pattern_entry Names.t;
  constructors : Kind.constructor Names.t;
  traits : Trait_check.trait_info list;
  instances : Trait_check.instance_info list;
  open_fns : open_decl list;
  open_patches : open_patch list;
}

and open_decl = {
  open_decl_name : string;
  open_decl_span : Span.t;
  open_decl_visibility : Core_ast.visibility;
  open_decl_scheme : Types.t;
  open_decl_layout : Infer.open_layout;
  open_decl_nodes : Open_dispatch.type_pat list list;
}

and open_patch_kind = Extend | Override

and open_patch = {
  patch_owner : string;
  patch_name : string;
  patch_kind : open_patch_kind;
  patch_nodes : Open_dispatch.type_pat list list;
}

let method_key (trait : Trait_check.trait_info) index =
  Printf.sprintf "@method:%s:%d" trait.name index

let method_target (trait : Trait_check.trait_info) index (member : Trait_check.member) =
  let arguments = List.map (fun binder -> Types.TBound binder) trait.params in
  let predicate = Types.application (Types.TCon trait.head) arguments in
  ( Types.TForall
      (trait.params, Types.qualify [ Types.CPred predicate ] member.member_signature),
    method_key trait index
  )

let find_trait_method (trait : Trait_check.trait_info) name =
  let rec find index = function
    | [] -> None
    | (member : Trait_check.member) :: rest ->
        if String.equal member.member_name name then
          Some (method_target trait index member)
        else find (index + 1) rest
  in
  find 0 trait.members

let unqualified_methods traits =
  List.fold_left
    (fun all (trait : Trait_check.trait_info) ->
      List.fold_left
        (fun all (name, target) ->
          Names.update name
            (function None -> Some (Some target) | Some _ -> Some None)
            all
        )
        all
        (List.mapi
           (fun index (member : Trait_check.member) ->
             (member.member_name, method_target trait index member)
           )
           trait.members
        )
    )
    Names.empty traits
  |> Names.filter_map (fun _ candidate -> candidate)

let create ~kinds ~types ~values ~patterns ~traits ~instances ~open_fns ~open_patches =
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
  let export_params =
    List.map (fun (binder : Types.binder) ->
        { binder with proto_lacks = List.map export binder.proto_lacks }
    )
  in
  let export_nominal (nominal : Kind.nominal) =
    {
      nominal with
      info = export_info nominal.info;
      parameters = export_params nominal.parameters;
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
        Option.map
          (fun (params, rhs) -> (export_params params, export rhs))
          nominal.newtype_rhs;
    }
  in
  let kinds =
    List.fold_left
      (fun map (name, visibility, kind) ->
        if visibility = Core_ast.Private then map else Names.add name kind map
      )
      Names.empty kinds
  in
  let types, constructors, persistence_nominals =
    List.fold_left
      (fun (entries, constructors, persistence_nominals) (declaration : Kind.declaration)
         ->
        match (declaration.visibility, declaration.entry) with
        | Core_ast.Private, Kind.Nominal nominal ->
            (* Private types may occur inside a public type's persisted payload. Keep
               proof metadata by stamp, without creating any public name for it. *)
            (entries, constructors, export_nominal nominal :: persistence_nominals)
        | Core_ast.Private, Kind.Alias _ -> (entries, constructors, persistence_nominals)
        | Core_ast.Public_opaque, Kind.Nominal nominal ->
            let nominal =
              {
                nominal with
                info = export_info nominal.info;
                parameters = export_params nominal.parameters;
                layout = Kind.Abstract;
                constructors = [];
                fields = [];
                newtype_rhs = None;
              }
            in
            ( Names.add declaration.name (Kind.Nominal nominal) entries,
              constructors,
              nominal :: persistence_nominals
            )
        | _, Kind.Nominal nominal ->
            let nominal = export_nominal nominal in
            let constructors =
              List.fold_left
                (fun map (name, item) -> Names.add name item map)
                constructors nominal.constructors
            in
            ( Names.add declaration.name (Kind.Nominal nominal) entries,
              constructors,
              nominal :: persistence_nominals
            )
        | _, Kind.Alias alias ->
            let entry =
              Kind.Alias
                {
                  alias with
                  params = export_params alias.params;
                  body = export alias.body;
                }
            in
            (Names.add declaration.name entry entries, constructors, persistence_nominals)
      )
      (Names.empty, Names.empty, [])
      types
  in
  let traits = List.map (Trait_check.map_trait_types export) traits in
  let methods =
    unqualified_methods
      (List.filter
         (fun (trait : Trait_check.trait_info) -> trait.visibility <> Core_ast.Private)
         traits
      )
  in
  {
    kinds;
    types;
    persistence_nominals;
    constructors;
    methods;
    values = Names.of_list (List.map (fun (name, typ) -> (name, export typ)) values);
    patterns =
      Names.of_list
        (List.map
           (fun (name, (entry : Infer.pattern_entry)) ->
             (name, { entry with pattern_scheme = export entry.pattern_scheme })
           )
           patterns
        );
    traits;
    instances = List.map (Trait_check.map_instance_types export) instances;
    open_fns =
      List.map
        (fun (decl : open_decl) ->
          { decl with open_decl_scheme = export decl.open_decl_scheme }
        )
        open_fns;
    open_patches;
  }

let find_kind t name = Names.find_opt name t.kinds
let find_type t name = Names.find_opt name t.types
let persistence_nominals t = t.persistence_nominals

let find_value_target t name =
  match Names.find_opt name t.values with
  | Some scheme -> Some (scheme, name)
  | None -> Names.find_opt name t.methods

let find_value t name = Option.map fst (find_value_target t name)
let find_pattern t name = Names.find_opt name t.patterns
let open_fns t = t.open_fns
let open_patches t = t.open_patches

let find_open t name =
  List.find_opt
    (fun (decl : open_decl) -> String.equal decl.open_decl_name name)
    t.open_fns

let find_constructor t name = Names.find_opt name t.constructors

let values t =
  Names.union (fun _ value _ -> Some value) t.values (Names.map fst t.methods)
  |> Names.bindings

let types t = Names.bindings t.types
let traits t = t.traits
let instances t = t.instances
