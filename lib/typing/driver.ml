module C = Core_ast
module D = Decision_ir
module Names = Map.Make (String)
module Name_set = Set.Make (String)

type checked_module = { name : string; iface : Module_iface.t; typed : Typed_ast.program }
type input = { name : string; filename : string; program : C.program }

type lowering = {
  scopes : (string, Pattern.scope) Hashtbl.t;
  nominals : (int, Pattern.nominal) Hashtbl.t;
  promoted : (int, Types.tcon_info list) Hashtbl.t;
  constructors : (int * string, Pattern.constructor) Hashtbl.t;
  definitions : (D.global, Pattern.definition) Hashtbl.t;
  mutable modules : D.modul list;
  mutable type_descriptors : (string * Kind.declaration) list;
  kind_nominals : (int, Kind.nominal) Hashtbl.t;
  mutable world_instances : World.instance_meta list;
}

type open_node_state = {
  open_node : Open_dispatch.type_pat list;
  mutable open_node_override : bool;
}

type open_state = {
  open_info : Module_iface.open_decl;
  mutable open_nodes : open_node_state list;
  mutable open_dispatch_id : int option;
}

type open_world = {
  opens : (string * string, open_state) Hashtbl.t;
  mutable next_dispatch_id : int;
}

let make_open_world () = { opens = Hashtbl.create 8; next_dispatch_id = 0 }

let open_state_of (world : open_world) owner name =
  Hashtbl.find_opt world.opens (owner, name)

let open_node_exists (state : open_state) node =
  List.exists
    (fun (entry : open_node_state) -> Open_dispatch.equal_node entry.open_node node)
    state.open_nodes

let dispatch_id_of (world : open_world) (state : open_state) =
  match state.open_dispatch_id with
  | Some id -> id
  | None ->
      let id = world.next_dispatch_id in
      world.next_dispatch_id <- id + 1;
      state.open_dispatch_id <- Some id;
      id

type checked_method = { body : Typed_ast.expr; resolve : string list -> D.global option }
type method_code = Explicit of checked_method | Default of D.global | Derived of int

type checked_dictionary = {
  global : D.global;
  span : Span.t;
  parameters : int list;
  self : int;
  supers : Evidence.t list;
  methods : method_code list;
  representation : Evidence.t option;
  instance_head : Types.t option;
  instance_trait : string option;
}

let make_lowering () =
  {
    scopes = Hashtbl.create 8;
    nominals = Hashtbl.create 32;
    promoted = Hashtbl.create 8;
    constructors = Hashtbl.create 32;
    definitions = Hashtbl.create 16;
    modules = [];
    type_descriptors = [];
    kind_nominals = Hashtbl.create 32;
    world_instances = [];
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

let rec result_kind = function
  | Types.KArrow (_, result) -> result_kind result
  | kind -> kind

let register_nominals (lowering : lowering) name (headers : Kind.checked_headers) =
  List.iter
    (fun (decl : Kind.declaration) ->
      match decl.entry with
      | Alias _ -> ()
      | Nominal nominal ->
          ( match result_kind nominal.info.kind with
          | Types.KUser (stamp, _) ->
              let existing = Option.value (find lowering.promoted stamp) ~default:[] in
              Hashtbl.replace lowering.promoted stamp (nominal.info :: existing)
          | _ -> ()
          );
          let layout = nominal.layout in
          let constructors =
            List.map
              (fun (ctor, (signature : Kind.constructor)) ->
                let qualified = name ^ "." ^ ctor in
                let arity, source_arity = Infer.constructor_arities signature.scheme in
                let runtime : D.constructor =
                  {
                    tag = Symbol.id (Symbol.intern qualified);
                    source_arity;
                    arity;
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

let default_key (trait : Trait_check.trait_info) index =
  (trait.origin_module, Printf.sprintf "@default:%s:%d" trait.name index)

let type_scope binders =
  List.map
    (fun (binder : Types.binder) -> (binder.binder_name, Types.TBound binder))
    binders

let prove_constraints solver ~span ~givens constraints =
  let state = Solver.create solver in
  let equations = ref [] in
  let goals =
    List.map (Solver.make_wanted ~span ~gadt_level:0 ~equations ~givens) constraints
  in
  ignore (Solver.solve state ~final:true goals);
  List.map
    (fun goal ->
      match !(Solver.slot goal) with
      | Some evidence -> evidence
      | None -> type_fail span "constraint solver did not produce a required dictionary"
    )
    goals

let dictionary_arguments premises =
  let rec collect ids givens = function
    | [] -> (List.rev ids, List.rev givens)
    | premise :: rest ->
        if Evidence.is_zero_slot_constraint premise then
          collect ids ((premise, Evidence.Ev_zero) :: givens) rest
        else
          let id = Evidence.fresh_var () in
          collect (id :: ids)
            ((premise, Evidence.Ev_force (Evidence.Ev_var id)) :: givens)
            rest
  in
  collect [] [] premises

let check_dictionaries ~(env : Infer.env) ~value_target ~traits ~explicit ~derived program
    =
  let source_traits = Hashtbl.create (List.length traits) in
  let source_instances = Hashtbl.create (List.length explicit) in
  List.iter
    (fun (decl : C.decl) ->
      match decl.node with
      | C.D_trait (_, _, name, _, _, members) ->
          Hashtbl.add source_traits (text name) members
      | C.D_impl (_, _, _, _, members) ->
          Hashtbl.add source_instances (Span.start_offset decl.span) members
      | _ -> ()
    )
    program;
  let check_body trait ~scope ~givens ~scheme expr =
    let lexical_target path =
      match path with
      | [ member ] -> (
          match Module_iface.find_trait_method trait member with
          | Some (scheme, key) -> Some (scheme, (trait.Trait_check.origin_module, key))
          | None -> value_target path
        )
      | _ -> value_target path
    in
    let lookup_value path = Option.map fst (lexical_target path) in
    let body =
      Infer.check_method { env with lookup_value } ~type_scope:scope ~givens ~scheme expr
    in
    { body; resolve = (fun path -> Option.map snd (lexical_target path)) }
  in
  let defaults =
    List.concat_map
      (fun (trait : Trait_check.trait_info) ->
        let scope = type_scope trait.params in
        let predicate = Types.application (Types.TCon trait.head) (List.map snd scope) in
        let body_of name =
          List.find_map
            (fun (symbol, _, body) ->
              if String.equal name (text symbol) then body else None
            )
            (Hashtbl.find source_traits trait.name)
        in
        List.mapi
          (fun index (member : Trait_check.member) ->
            Option.map
              (fun expr ->
                let self = Evidence.fresh_var () in
                let givens = [ (Types.CPred predicate, Evidence.Ev_var self) ] in
                let implementation =
                  check_body trait ~scope ~givens ~scheme:member.member_signature expr
                in
                (default_key trait index, self, implementation)
              )
              (body_of member.member_name)
          )
          trait.members
        |> List.filter_map Fun.id
      )
      traits
  in
  let dictionary (instance : Trait_check.instance_info) representation =
    let global = Evidence.instance_key instance in
    let span = instance.span in
    let trait, arguments =
      match Types.spine instance.head with
      | Types.TCon head, arguments ->
          ( Option.get (Trait_check.find_trait_by_stamp env.solver.traits head.stamp),
            arguments
          )
      | _ -> assert false
    in
    let mapping =
      List.map2
        (fun (binder : Types.binder) argument -> (binder.binder_id, argument))
        trait.params arguments
    in
    let parameters, givens = dictionary_arguments instance.premises in
    let super_constraints = List.map (Types.subst_constraint mapping) trait.supers in
    let without_self : Solver.env =
      {
        env.solver with
        instances =
          List.filter
            (fun candidate -> Evidence.instance_key candidate <> global)
            env.solver.instances;
      }
    in
    let supers =
      List.combine super_constraints
        (prove_constraints without_self ~span ~givens super_constraints)
      |> List.filter_map (fun (constraint_, evidence) ->
          if Evidence.is_zero_slot_constraint constraint_ then None else Some evidence
      )
    in
    let self = Evidence.fresh_var () in
    let representation, methods =
      match representation with
      | Some constraint_ ->
          let proof =
            match prove_constraints env.solver ~span ~givens [ constraint_ ] with
            | [ proof ] -> proof
            | _ -> assert false
          in
          (Some proof, List.mapi (fun index _ -> Derived index) trait.members)
      | None ->
          let scope = type_scope instance.binders in
          let givens = (Types.CPred instance.head, Evidence.Ev_var self) :: givens in
          let bodies = Hashtbl.find source_instances (Span.start_offset span) in
          let methods =
            List.mapi
              (fun index (member : Trait_check.member) ->
                match
                  List.find_opt
                    (fun (symbol, _) -> String.equal member.member_name (text symbol))
                    bodies
                with
                | Some (_, expr) ->
                    let scheme = Types.subst mapping member.member_signature in
                    Explicit (check_body trait ~scope ~givens ~scheme expr)
                | None -> Default (default_key trait index)
              )
              trait.members
          in
          (None, methods)
    in
    {
      global;
      span;
      parameters;
      self;
      supers;
      methods;
      representation;
      instance_head = Some instance.head;
      instance_trait = Some trait.name;
    }
  in
  ( defaults,
    List.map (fun instance -> dictionary instance None) explicit
    @ List.map (fun (instance, goal) -> dictionary instance (Some goal)) derived
  )

let hoist_method_proofs available methods =
  let captures = Hashtbl.create 8 in
  let ordered = ref [] in
  let capture proof =
    match find captures proof with
    | Some id -> id
    | None ->
        let id = Evidence.fresh_var () in
        Hashtbl.add captures proof id;
        ordered := (id, proof) :: !ordered;
        id
  in
  let rewrite =
    Evidence.hoist_calls ~available:(fun id -> List.mem_assoc id available) ~capture
  in
  List.iter
    (fun method_ ->
      Typed_ast.iter_evidence_slots
        (fun slot -> slot := Option.map rewrite !slot)
        method_.body
    )
    methods;
  List.rev !ordered

let assign_proof_captures first_local available proofs =
  ( List.mapi (fun i (id, _) -> (id, first_local + i)) proofs @ available,
    List.mapi (fun i (_, proof) -> (first_local + i, proof)) proofs
  )

let lower_dictionaries (context : Pattern.env) traits defaults dictionaries =
  let lower_method ~min_local locals (method_ : checked_method) =
    let scope module_ =
      let scope = context.scope module_ in
      if String.equal module_ context.current then
        { scope with resolve_value = method_.resolve }
      else scope
    in
    Pattern.lower_with_evidence ~min_local { context with scope } locals method_.body
  in
  let selectors =
    List.concat_map
      (fun (trait : Trait_check.trait_info) ->
        List.mapi
          (fun index (member : Trait_check.member) ->
            let at = D.at member.member_span in
            let value = at (D.Var (D.Local 0)) in
            ( (trait.origin_module, Module_iface.method_key trait index),
              at (D.Fun (0, at (D.Dict_method (value, index))))
            )
          )
          trait.members
      )
      traits
  in
  let defaults =
    List.map
      (fun (global, self, implementation) ->
        let span = implementation.body.span in
        let at = D.at span in
        let available = [ (self, 0) ] in
        let proofs = hoist_method_proofs available [ implementation ] in
        let locals, captures = assign_proof_captures 2 available proofs in
        let min_local = 2 + List.length captures in
        let lower_evidence = Pattern.lower_evidence ~min_local span available in
        let body = lower_method ~min_local locals implementation in
        let invoke = at (D.Apply (body, at (D.Var (D.Local 1)))) in
        let forward = at (D.Fun (1, invoke)) in
        let factory =
          List.fold_right
            (fun (local, proof) body ->
              at (D.Let (local, at (D.Make_once (lower_evidence proof)), body))
            )
            captures forward
        in
        (global, at (D.Fun (0, factory)))
      )
      defaults
  in
  let slot_bindings = ref [] in
  let dictionaries =
    List.map
      (fun dictionary ->
        let at = D.at dictionary.span in
        let local n = at (D.Var (D.Local n)) in
        let global key = at (D.Var (D.Global key)) in
        let parameters = List.mapi (fun i id -> (id, i)) dictionary.parameters in
        let self_slot = List.length parameters in
        let self = local self_slot in
        let available = (dictionary.self, self_slot) :: parameters in
        let explicit =
          List.filter_map
            (function Explicit method_ -> Some method_ | _ -> None)
            dictionary.methods
        in
        let proofs = hoist_method_proofs available explicit in
        let locals, proof_captures =
          assign_proof_captures (self_slot + 1) available proofs
        in
        let next = ref (self_slot + 1 + List.length proof_captures) in
        let reserve () =
          let slot = !next in
          incr next;
          slot
        in
        let planned_methods =
          List.map
            (function
              | Explicit method_ -> `Explicit method_
              | Default key -> `Default (reserve (), key)
              | Derived index -> `Derived index
              )
            dictionary.methods
        in
        let representation =
          Option.map (fun proof -> (reserve (), proof)) dictionary.representation
        in
        let argument_slot = reserve () in
        let min_local = !next in
        let force slot = at (D.Force_once (local slot)) in
        let lower_premise =
          Pattern.lower_evidence ~min_local dictionary.span parameters
        in
        let lower_capture = Pattern.lower_evidence ~min_local dictionary.span available in
        let stable_head =
          match dictionary.instance_head with Some head -> Types.show head | None -> "?"
        in
        let stable_trait = Option.value dictionary.instance_trait ~default:"?" in
        let explicit_build = ref None in
        let methods =
          List.mapi
            (fun index implementation ->
              let fn, roster =
                match implementation with
                | `Explicit method_ ->
                    let body = lower_method ~min_local locals method_ in
                    let slot_name =
                      Printf.sprintf "@slot:%s:%s:%d" stable_trait stable_head index
                    in
                    let slot_global = (context.current, slot_name) in
                    let capture_slots = List.init argument_slot Fun.id in
                    let slot_body =
                      List.fold_right
                        (fun slot body -> at (D.Fun (slot, body)))
                        capture_slots body
                    in
                    slot_bindings := (slot_global, slot_body) :: !slot_bindings;
                    explicit_build := Some ();
                    (at (D.Method_stub (slot_global, capture_slots)), true)
                | `Default (slot, _) -> (force slot, false)
                | `Derived index ->
                    ( at (D.Dict_method (force (fst (Option.get representation)), index)),
                      false
                    )
              in
              if roster then fn
              else at (D.Fun (argument_slot, at (D.Apply (fn, local argument_slot))))
            )
            planned_methods
        in
        let supers = List.map lower_premise dictionary.supers in
        let captures =
          List.map (fun (slot, proof) -> (slot, lower_capture proof)) proof_captures
          @ List.filter_map
              (function
                | `Default (slot, key) -> Some (slot, at (D.Apply (global key, self)))
                | _ -> None
                )
              planned_methods
          @
          match representation with
          | None -> []
          | Some (slot, proof) -> [ (slot, lower_premise proof) ]
        in
        let make = at (D.Make_rec_dict (self_slot, captures, supers, methods)) in
        let factory =
          List.fold_right
            (fun (_, parameter) body -> at (D.Fun (parameter, body)))
            parameters make
        in
        (dictionary.global, factory)
      )
      dictionaries
  in
  ( match selectors @ defaults with
    | [] -> []
    | wrappers -> [ D.Bindings (false, wrappers) ]
    )
  @ ( match !slot_bindings with
    | [] -> []
    | bindings -> [ D.Bindings (false, List.rev bindings) ]
    )
  @ match dictionaries with [] -> [] | _ -> [ D.Dictionaries dictionaries ]

let lower_program (lowering : lowering) ~world ~open_checks ~patch_checks ~name ~headers
    ~program ~imports ~env ~value_target ~typed_patterns ~groups ~recursive ~typed_values
    ~traits ~defaults ~dictionaries =
  register_nominals lowering name headers;
  let scope : Pattern.scope =
    {
      resolve_value = (fun path -> Option.map snd (value_target path));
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
            Some (D.Builtin ((name, text symbol), primitive, decl.span))
        | _ -> None
      )
      program
  in
  let context : Pattern.env =
    {
      current = name;
      scope = Hashtbl.find lowering.scopes;
      nominal = find lowering.nominals;
      promoted =
        (function
        | Types.KUser (stamp, _) ->
            Option.value (find lowering.promoted stamp) ~default:[]
        | _ -> []
        );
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
  let rec ir_pattern (pattern : Open_dispatch.type_pat) : D.type_pattern =
    match pattern with
    | Open_dispatch.TP_var index -> D.TP_var index
    | Open_dispatch.TP_con (stamp, name) -> D.TP_con (stamp, name)
    | Open_dispatch.TP_app (head, argument) ->
        D.TP_app (ir_pattern head, ir_pattern argument)
    | Open_dispatch.TP_row_type fields ->
        D.TP_row_type (List.map (fun (label, field) -> (label, ir_pattern field)) fields)
    | Open_dispatch.TP_row_proto elements -> D.TP_row_proto (List.map ir_pattern elements)
  in
  let ir_node node = List.map ir_pattern node in
  let handler_serial = ref 0 in
  let fresh_handler key =
    let serial = !handler_serial in
    incr handler_serial;
    (name, Printf.sprintf "@open:%s:%d" key serial)
  in
  let build_handler (checked : Infer.open_checked) (group : Infer.open_group)
      (span : Span.t) =
    let value_names =
      List.mapi (fun index _ -> Printf.sprintf "$open_arg%d" index) group.open_value_types
    in
    let body =
      if group.open_value_types = [] then
        match group.open_arms with
        | [ arm ] -> arm.Typed_ast.arm_body
        | _ -> type_fail span "a dispatch node without value arguments takes one clause"
      else
        let scrutinee =
          Typed_ast.at span (Types.TTuple group.open_value_types)
            (Typed_ast.E_tuple
               (List.mapi
                  (fun index typ ->
                    Typed_ast.at span typ
                      (Typed_ast.E_var [ Symbol.of_string (List.nth value_names index) ])
                  )
                  group.open_value_types
               )
            )
        in
        Typed_ast.at span group.open_result
          (Typed_ast.E_match (scrutinee, group.open_arms))
    in
    let with_values =
      List.fold_right
        (fun (value_name, typ) body ->
          Typed_ast.at span
            (Types.TArrow (typ, body.Typed_ast.typ))
            (Typed_ast.E_fun
               ( Typed_ast.at span typ (Typed_ast.P_var (Symbol.of_string value_name)),
                 body
               )
            )
        )
        (List.combine value_names group.open_value_types)
        body
    in
    let evidence = group.open_rep_ids @ checked.Infer.open_premise_ids in
    Pattern.lower context
      (Typed_ast.at span with_values.Typed_ast.typ
         (Typed_ast.E_evidence_fun (evidence, with_values))
      )
  in
  let build_wrapper (checked : Infer.open_checked) dispatch_id (span : Span.t) =
    let next_local = ref 0 in
    let allocate () =
      let local = !next_local in
      incr next_local;
      local
    in
    let premise_locals =
      List.map (fun id -> (id, allocate ())) checked.Infer.open_premise_ids
    in
    let parameter_count = List.length checked.Infer.open_value_param_index in
    let value_locals = List.init parameter_count (fun _ -> allocate ()) in
    let local_of_premise id =
      match List.assoc_opt id premise_locals with
      | Some local -> local
      | None ->
          type_fail span
            "internal error: dispatched TypeRep premise has no wrapper parameter"
    in
    let reps =
      List.map
        (fun id -> D.at span (D.Var (D.Local (local_of_premise id))))
        checked.Infer.open_dispatch_rep_ids
    in
    let evidence =
      List.map (fun (_, local) -> D.at span (D.Var (D.Local local))) premise_locals
    in
    let values =
      List.map
        (fun parameter_index ->
          D.at span (D.Var (D.Local (List.nth value_locals parameter_index)))
        )
        checked.Infer.open_value_param_index
    in
    let body = D.at span (D.Dispatch (dispatch_id, reps, evidence, values)) in
    let locals = List.map snd premise_locals @ value_locals in
    List.fold_right (fun local body -> D.at span (D.Fun (local, body))) locals body
  in
  let mark_override (state : open_state) node =
    List.iter
      (fun (entry : open_node_state) ->
        if Open_dispatch.equal_node entry.open_node node then
          entry.open_node_override <- true
      )
      state.open_nodes
  in
  let base_declarations =
    let bases =
      Hashtbl.fold (fun key checked acc -> (key, checked) :: acc) open_checks []
      |> List.sort (fun (left, _) (right, _) -> String.compare left right)
    in
    List.concat_map
      (fun (key, (checked : Infer.open_checked)) ->
        match open_state_of world name key with
        | None -> []
        | Some state ->
            let span = state.open_info.open_decl_span in
            let dispatch_id = dispatch_id_of world state in
            let handlers =
              List.map
                (fun (group : Infer.open_group) ->
                  let handler = fresh_handler key in
                  (handler, build_handler checked group span)
                )
                checked.open_groups
            in
            let entries =
              List.map2
                (fun (group : Infer.open_group) (handler, _) ->
                  { D.node = ir_node group.open_node; handler; override = false }
                )
                checked.open_groups handlers
            in
            let wrapper = build_wrapper checked dispatch_id span in
            [
              D.Bindings (false, ((name, key), wrapper) :: handlers);
              D.Dispatch_table (dispatch_id, entries);
            ]
      )
      bases
  in
  let patch_declarations =
    List.concat_map
      (fun ((checked : Infer.open_checked), owner, target, kind, span) ->
        match open_state_of world owner target with
        | None -> []
        | Some state ->
            let dispatch_id = dispatch_id_of world state in
            let override = kind = Module_iface.Override in
            let handlers =
              List.map
                (fun (group : Infer.open_group) ->
                  let handler = fresh_handler (owner ^ "." ^ target) in
                  if override then mark_override state group.open_node;
                  (handler, build_handler checked group span)
                )
                checked.open_groups
            in
            let entries =
              List.map2
                (fun (group : Infer.open_group) (handler, _) ->
                  { D.node = ir_node group.open_node; handler; override }
                )
                checked.open_groups handlers
            in
            [ D.Bindings (false, handlers); D.Dispatch_table (dispatch_id, entries) ]
      )
      patch_checks
  in
  let declarations =
    builtins
    @ lower_dictionaries context traits defaults dictionaries
    @ base_declarations @ patch_declarations
    @ List.map
        (fun group ->
          D.Bindings
            (recursive group, List.map (fun key -> ((name, key), lower key)) group)
        )
        groups
  in
  lowering.modules <- { D.name; declarations } :: lowering.modules

let persistence_lookup ~module_name ~is_stdlib ~interfaces
    (headers : Kind.checked_headers) program =
  let nominals = Hashtbl.create 32 in
  let remember (nominal : Kind.nominal) =
    Hashtbl.replace nominals nominal.info.stamp nominal
  in
  Names.iter
    (fun _ iface -> List.iter remember (Module_iface.persistence_nominals iface))
    interfaces;
  List.iter
    (fun (declaration : Kind.declaration) ->
      match declaration.entry with
      | Kind.Nominal nominal ->
          if is_stdlib && nominal.persist_marker && nominal.layout = Kind.Abstract then
            nominal.persistable <- Some true;
          remember nominal
      | Kind.Alias _ -> ()
    )
    headers.types;
  let lookup_nominal = find nominals in
  let validate span symbol =
    match headers.env.lookup_type [ text symbol ] with
    | Some (Kind.Nominal header) -> (
        let nominal = Hashtbl.find nominals header.info.stamp in
        if nominal.persist_marker then
          match
            Persist.validate_opaque ~current_module:module_name ~lookup_nominal nominal
          with
          | Persist.Proved -> nominal.persistable <- Some true
          | Persist.Blocked ->
              type_fail span "cannot establish Persist for opaque type '%s'"
                nominal.info.name
          | Persist.Refuted reason ->
              type_fail span "opaque type '%s' cannot derive Persist: %s"
                nominal.info.name reason
      )
    | _ -> assert false
  in
  List.iter
    (fun (declaration : C.decl) ->
      match declaration.node with
      | C.D_type (C.Public_opaque, def) -> validate declaration.span def.type_name
      | C.D_newtype (C.Public_opaque, def) -> validate declaration.span def.newtype_name
      | _ -> ()
    )
    program;
  lookup_nominal

let check_program ~lowering ~world ~name ~is_stdlib ~is_root ~interfaces ~prior_traits
    ~prior_instances program =
  let imports = imports ~interfaces program in
  let import_kind = lookup_import imports imports.kinds Module_iface.find_kind in
  let import_type = lookup_import imports imports.types Module_iface.find_type in
  let import_value =
    lookup_import_with imports imports.values (fun owner key iface ->
        Option.map
          (fun (scheme, runtime) -> (scheme, (owner, runtime)))
          (Module_iface.find_value_target iface key)
    )
  in
  let import_constructor =
    lookup_import imports imports.constructors Module_iface.find_constructor
  in
  let import_pattern = lookup_import imports imports.patterns Module_iface.find_pattern in
  let headers =
    Kind.headers ~module_name:name ~is_stdlib
      ~imports:{ Kind.lookup_kind = import_kind; lookup_type = import_type }
      program
  in
  let traits, explicit =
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
  let lookup_newtype = find newtypes in
  let derived =
    Deriving.generate ~module_name:name ~is_root ~env:headers.env ~types:headers.types
      ~traits:all_traits
      ~instances:(List.rev_append explicit prior_instances)
      ~lookup_newtype program
  in
  let instances = explicit @ List.map fst derived in
  let lookup_nominal =
    persistence_lookup ~module_name:name ~is_stdlib ~interfaces headers program
  in
  let builtins key =
    match headers.env.lookup_type [ "Core"; key ] with
    | Some (Kind.Nominal nominal) -> Some nominal.info
    | _ -> None
  in
  let solver : Solver.env =
    {
      traits = all_traits;
      instances = instances @ prior_instances;
      lookup_newtype;
      lookup_nominal;
      current_module = name;
      builtins;
    }
  in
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
  let methods = Module_iface.unqualified_methods traits in
  let local_value_target key =
    match lookup_local_value key with
    | Some scheme -> Some (scheme, (name, key))
    | None ->
        Option.map
          (fun (scheme, runtime) -> (scheme, (name, runtime)))
          (Names.find_opt key methods)
  in
  let ordinary_value_target = local_or ~current:name local_value_target import_value in
  let qualified_method path =
    match List.rev path with
    | member :: (_ :: _ as qualifier) -> (
        match headers.env.lookup_type (List.rev qualifier) with
        | Some (Kind.Nominal nominal) -> (
            match Trait_check.find_trait_by_stamp all_traits nominal.info.stamp with
            | Some trait ->
                Option.map
                  (fun (scheme, key) -> (scheme, (trait.origin_module, key)))
                  (Module_iface.find_trait_method trait member)
            | None -> None
          )
        | _ -> None
      )
    | _ -> None
  in
  let value_target path =
    match ordinary_value_target path with
    | Some _ as found -> found
    | None -> (
        match qualified_method path with
        | Some _ as found -> found
        | None -> (
            match path with
            | [ "Ref"; (("new" | "get" | "set") as primitive) ] ->
                let key = "ref_" ^ primitive in
                if is_stdlib then local_value_target key else import_value [ "Core"; key ]
            | _ -> None
          )
      )
  in
  let env : Infer.env =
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
    let lookup_value path = Option.map fst (value_target path) in
    {
      current_module = name;
      kinds = headers.env;
      lookup_value;
      lookup_constructor;
      lookup_pattern = local_or ~current:name (find patterns) import_pattern;
      records = records @ imported_records;
      lookup_newtype;
      solver;
      validate_signature;
    }
  in
  let register_signature (decl : C.decl) visibility symbol typ =
    let key = text symbol in
    let scheme = Kind.signature headers.env typ in
    validate_signature typ.span scheme;
    unique signatures decl.span "value signature" key (visibility, decl.span, scheme)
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
        | C.D_open _ | C.D_extend _ | C.D_override _ -> None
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
  let open_checks = Hashtbl.create 4 in
  let patch_checks = ref [] in
  let open_decls = ref [] in
  let open_patches = ref [] in
  let resolve_open_path path =
    match path with
    | [ symbol ] -> (
        let key = text symbol in
        match open_state_of world name key with
        | Some state -> Some (name, key, state)
        | None -> (
            match Names.find_opt key imports.values with
            | Some owner -> (
                match open_state_of world owner key with
                | Some state -> Some (owner, key, state)
                | None -> None
              )
            | None -> None
          )
      )
    | [ owner; name ] ->
        let owner = text owner and name = text name in
        Option.map (fun state -> (owner, name, state)) (open_state_of world owner name)
    | _ -> None
  in
  List.iter
    (fun (decl : C.decl) ->
      match decl.node with
      | C.D_open (visibility, symbol, _, value) ->
          let key = text symbol in
          if Hashtbl.mem definitions key then
            module_fail decl.span "open function %s conflicts with a value definition" key;
          let scheme =
            match find signatures key with
            | Some (_, _, scheme) -> scheme
            | None ->
                type_fail decl.span
                  "open function %s requires a matching `val %s : ...` signature" key key
          in
          let checked = Infer.check_open env ~span:decl.span ~scheme ~value in
          if open_state_of world name key <> None then
            module_fail decl.span "duplicate open function %s" key;
          let info : Module_iface.open_decl =
            {
              open_decl_name = key;
              open_decl_span = decl.span;
              open_decl_visibility = visibility;
              open_decl_scheme = scheme;
              open_decl_layout = checked.Infer.open_layout;
              open_decl_nodes =
                List.map
                  (fun (group : Infer.open_group) -> group.open_node)
                  checked.open_groups;
            }
          in
          let state : open_state =
            {
              open_info = info;
              open_nodes =
                List.map
                  (fun (group : Infer.open_group) ->
                    { open_node = group.open_node; open_node_override = false }
                  )
                  checked.open_groups;
              open_dispatch_id = None;
            }
          in
          Hashtbl.add world.opens (name, key) state;
          Hashtbl.add open_checks key checked;
          open_decls := info :: !open_decls
      | C.D_extend (qname, arms) -> (
          let path = qname in
          match resolve_open_path path with
          | None ->
              module_fail decl.span "unknown open function %s"
                (String.concat "." (List.map text path))
          | Some (owner, target, state) ->
              let info = state.open_info in
              let value_count = List.length info.open_decl_layout.value_positions in
              let layout =
                Infer.patch_layout ~dispatch_vars:info.open_decl_layout.dispatch_vars
                  ~dispatch_positions:info.open_decl_layout.dispatch_positions
                  ~value_count
              in
              let checked =
                Infer.check_open_patch env ~span:decl.span ~scheme:info.open_decl_scheme
                  ~layout ~arms
              in
              List.iter
                (fun (group : Infer.open_group) ->
                  let node = group.open_node in
                  if open_node_exists state node then
                    type_fail decl.span
                      "dispatch node %s already exists for %s.%s; use `override` to \
                       replace its clauses"
                      (Open_dispatch.render_node node)
                      owner target;
                  ( if not is_root then
                      let owned =
                        String.equal owner name
                        || List.exists
                             (fun (_, con) -> String.equal con.Types.origin_module name)
                             group.open_con_infos
                      in
                      if not owned then
                        type_fail decl.span
                          "library `extend` for %s.%s must be in the defining module or \
                           own a nominal constructor of the node"
                          owner target
                  );
                  if info.open_decl_visibility = C.Public then
                    List.iter
                      (fun (_, con) ->
                        if con.Types.visibility = C.Private then
                          type_fail decl.span
                            "a public open function cannot expose private type '%s' in a \
                             dispatch node"
                            con.Types.name
                      )
                      group.open_con_infos;
                  state.open_nodes <-
                    state.open_nodes
                    @ [ { open_node = node; open_node_override = false } ]
                )
                checked.open_groups;
              patch_checks :=
                (checked, owner, target, Module_iface.Extend, decl.span) :: !patch_checks;
              open_patches :=
                {
                  Module_iface.patch_owner = owner;
                  patch_name = target;
                  patch_kind = Module_iface.Extend;
                  patch_nodes =
                    List.map
                      (fun (group : Infer.open_group) -> group.open_node)
                      checked.open_groups;
                }
                :: !open_patches
        )
      | C.D_override (qname, arms) -> (
          let path = qname in
          if not is_root then
            type_fail decl.span
              "`override` is only allowed in the root entry module, not in library \
               module %s"
              name;
          match resolve_open_path path with
          | None ->
              module_fail decl.span "unknown open function %s"
                (String.concat "." (List.map text path))
          | Some (owner, target, state) ->
              let info = state.open_info in
              let value_count = List.length info.open_decl_layout.value_positions in
              let layout =
                Infer.patch_layout ~dispatch_vars:info.open_decl_layout.dispatch_vars
                  ~dispatch_positions:info.open_decl_layout.dispatch_positions
                  ~value_count
              in
              let checked =
                Infer.check_open_patch env ~span:decl.span ~scheme:info.open_decl_scheme
                  ~layout ~arms
              in
              List.iter
                (fun (group : Infer.open_group) ->
                  let node = group.open_node in
                  match
                    List.find_opt
                      (fun (entry : open_node_state) ->
                        Open_dispatch.equal_node entry.open_node node
                      )
                      state.open_nodes
                  with
                  | None ->
                      type_fail decl.span
                        "override target node %s does not exist for %s.%s"
                        (Open_dispatch.render_node node)
                        owner target
                  | Some entry ->
                      if entry.open_node_override then
                        type_fail decl.span
                          "dispatch node %s of %s.%s is already overridden in this World"
                          (Open_dispatch.render_node node)
                          owner target;
                      entry.open_node_override <- true
                )
                checked.open_groups;
              patch_checks :=
                (checked, owner, target, Module_iface.Override, decl.span)
                :: !patch_checks;
              open_patches :=
                {
                  Module_iface.patch_owner = owner;
                  patch_name = target;
                  patch_kind = Module_iface.Override;
                  patch_nodes =
                    List.map
                      (fun (group : Infer.open_group) -> group.open_node)
                      checked.open_groups;
                }
                :: !open_patches
        )
      | _ -> ()
    )
    program;
  let defaults, dictionaries =
    check_dictionaries ~env ~value_target ~traits ~explicit ~derived program
  in
  Option.iter
    (fun (lowering : lowering) ->
      List.iter
        (fun (declaration : Kind.declaration) ->
          lowering.type_descriptors <- (name, declaration) :: lowering.type_descriptors;
          match declaration.entry with
          | Kind.Nominal nominal ->
              Hashtbl.replace lowering.kind_nominals nominal.info.stamp nominal
          | Kind.Alias _ -> ()
        )
        headers.types;
      let instances = explicit @ List.map fst derived in
      List.iter2
        (fun (instance : Trait_check.instance_info) (dictionary : checked_dictionary) ->
          let premises =
            List.filter
              (fun premise -> not (Evidence.is_zero_slot_constraint premise))
              instance.premises
          in
          lowering.world_instances <-
            {
              World.instance_head = instance.head;
              instance_premises = premises;
              instance_factory = dictionary.global;
              instance_trait = instance.trait_name;
              instance_arity = List.length dictionary.parameters;
            }
            :: lowering.world_instances
        )
        instances dictionaries
    )
    lowering;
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
      ~patterns:!exported_patterns ~traits ~instances ~open_fns:(List.rev !open_decls)
      ~open_patches:(List.rev !open_patches)
  in
  Option.iter
    (fun lowering ->
      lower_program lowering ~world ~open_checks ~patch_checks:(List.rev !patch_checks)
        ~name ~headers ~program ~imports ~env ~value_target ~typed_patterns ~groups
        ~recursive ~typed_values ~traits ~defaults ~dictionaries
    )
    lowering;
  { name; iface; typed }

let with_source by_file (error : Diagnostic.t) =
  match Names.find_opt (Span.file error.span) by_file with
  | Some source -> Diagnostic.with_source source error
  | None when String.equal (Span.file error.span) "stdlib/core.mf" ->
      Diagnostic.with_source Stdlib_source.source error
  | None -> error

let check_sources_with_lowering ?root ~lowering sources =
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
    let world = make_open_world () in
    let* core = Frontend.load_stdlib () in
    let core =
      check_program ~lowering ~world ~name:"Core" ~is_stdlib:true ~is_root:false
        ~interfaces:Names.empty ~prior_traits:[] ~prior_instances:[] core
    in
    let _, _, _, checked =
      List.fold_left
        (fun (interfaces, prior_traits, prior_instances, acc) (input : input) ->
          let checked =
            check_program ~lowering ~world ~name:input.name ~is_stdlib:false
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
    Hashtbl.iter
      (fun _ (state : open_state) ->
        let nodes =
          List.map (fun (entry : open_node_state) -> entry.open_node) state.open_nodes
        in
        Open_dispatch.missing_intersections nodes
        |> List.iter (fun (left, right, merged) ->
            type_fail state.open_info.open_decl_span
              "open function %s is not closed under intersection: %s and %s intersect at \
               %s; add the missing node with `extend`"
              state.open_info.open_decl_name
              (Open_dispatch.render_node left)
              (Open_dispatch.render_node right)
              (Open_dispatch.render_node merged)
        )
      )
      world.opens;
    Ok (lowering, List.rev checked)
  with
  | Module_error error
  | Kind.Error error
  | Infer.Error error
  | Pattern.Error error
  | Trait_check.Error error
  | Solver.Error error
  ->
    Error (with_source by_file error)

let check_sources_with ?root ~lowering sources =
  let* _, checked = check_sources_with_lowering ?root ~lowering sources in
  Ok checked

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

(* -------------------------------------------------------------------------- *)
(* Runtime world construction (layer 1)                                        *)
(* -------------------------------------------------------------------------- *)

let rec type_rep_of_type typ =
  match Types.repr typ with
  | Types.TCon info -> Some (Value.TypeRep.con ~stamp:info.stamp ~name:info.name)
  | Types.TApp (function_, argument) -> (
      match (type_rep_of_type function_, type_rep_of_type argument) with
      | Some function_, Some argument -> Some (Value.TypeRep.app function_ argument)
      | _ -> None
    )
  | Types.TRow_empty -> Some (Value.TypeRep.row_type [||])
  | Types.TRow_extend _ as row -> (
      let rec fields acc row =
        match row with
        | Types.TRow_empty -> Some acc
        | Types.TRow_extend (label, field, rest) -> (
            match type_rep_of_type (Types.repr field) with
            | Some representation ->
                fields ((Symbol.text label, representation) :: acc) (Types.repr rest)
            | None -> None
          )
        | _ -> None
      in
      match fields [] (Types.repr row) with
      | Some fields ->
          let fields =
            List.sort (fun (left, _) (right, _) -> String.compare left right) fields
          in
          Some (Value.TypeRep.row_type (Array.of_list fields))
      | None -> None
    )
  | Types.TVar _ | Types.TBound _ | Types.TSkolem _ | Types.TArrow _ | Types.TTuple _
  | Types.TForall _ | Types.TQual _ | Types.TTraits_empty | Types.TTraits_extend _ ->
      None

let rec type_rep_of_scheme typ =
  match Types.repr typ with
  | Types.TQual (_, body) -> type_rep_of_scheme body
  | Types.TForall _ | Types.TArrow _ -> None
  | body -> type_rep_of_type body

let type_meta_of_declaration (declaration : Kind.declaration) =
  match declaration.entry with
  | Kind.Alias _ -> None
  | Kind.Nominal nominal ->
      let info = nominal.info in
      Some
        {
          World.type_stamp = info.stamp;
          type_name = info.name;
          type_origin = info.origin_module;
          type_visibility = info.visibility;
          type_kind = info.kind;
          type_layout = nominal.layout;
          type_fields = nominal.fields;
          type_constructors =
            List.map
              (fun (name, (constructor : Kind.constructor)) -> (name, constructor.scheme))
              nominal.constructors;
          type_newtype_rhs = Option.map snd nominal.newtype_rhs;
          type_persistable = Option.value nominal.persistable ~default:false;
          type_auto_structural =
            (match nominal.layout with Kind.Record | Kind.Sum -> true | _ -> false);
        }

type lowered = {
  lower : lowering;
  checked : checked_module list;
  modules : Anf.modul list;
  entry : string;
}

let lowered_types (compiled : lowered) =
  List.filter_map
    (fun (_, declaration) ->
      match type_meta_of_declaration declaration with
      | Some meta -> Some (meta.World.type_origin ^ "." ^ meta.type_name, meta)
      | None -> None
    )
    compiled.lower.type_descriptors

let validate_state_roots (lowering : lowering) checked =
  let lookup_nominal stamp = Hashtbl.find_opt lowering.kind_nominals stamp in
  let diagnostic span message = Diagnostic.make Diagnostic.Type span message in
  List.find_map
    (fun (module_ : checked_module) ->
      if String.equal module_.name "Core" then None
      else
        List.find_map
          (function
            | Typed_ast.Value (Core_ast.Private, _) -> None
            | Typed_ast.Value (_, binding) -> (
                let rec body_of typ =
                  match Types.repr typ with
                  | Types.TQual ([], inner) -> body_of inner
                  | Types.TQual (_ :: _, _) ->
                      Some
                        (Error
                           (diagnostic binding.span
                              "a state root may not carry a constraint context"
                           )
                        )
                  | Types.TForall _ -> None
                  | typ -> Some (Ok typ)
                in
                match body_of binding.scheme with
                | None -> None
                | Some (Error diagnostic) -> Some diagnostic
                | Some (Ok typ) -> (
                    match Types.repr typ with
                    | Types.TArrow _ -> None
                    | _ -> (
                        match
                          Persist.prove ~current_module:module_.name ~lookup_nominal
                            ~givens:[] typ
                        with
                        | Persist.Proved -> None
                        | Persist.Blocked ->
                            Some
                              (diagnostic binding.span
                                 (Printf.sprintf
                                    "state root '%s' has an undecided Persist obligation"
                                    (Symbol.text binding.name)
                                 )
                              )
                        | Persist.Refuted message ->
                            Some
                              (diagnostic binding.span
                                 (Printf.sprintf "state root '%s' is not persistable: %s"
                                    (Symbol.text binding.name) message
                                 )
                              )
                      )
                  )
              )
            | Typed_ast.Pattern _ | Typed_ast.Static _ -> None
            )
          module_.typed
    )
    checked

let compile_lowered ?root sources =
  try
    let lowering = make_lowering () in
    let* lowering, checked =
      check_sources_with_lowering ?root ~lowering:(Some lowering) sources
    in
    let lowering = Option.get lowering in
    ( match validate_state_roots lowering checked with
    | Some diagnostic -> raise (Module_error diagnostic)
    | None -> ()
    );
    let modules = List.rev_map Anf.lower lowering.modules in
    let entry =
      match root with
      | Some entry -> entry
      | None -> (
          match List.rev checked with module_ :: _ -> module_.name | [] -> "main"
        )
    in
    Ok { lower = lowering; checked; modules; entry }
  with Module_error diagnostic -> Error diagnostic

let build_world (compiled : lowered) =
  let lowering = compiled.lower in
  let checked = compiled.checked in
  let modules = compiled.modules in
  let entry = compiled.entry in
  let world = Eval.build_world ~entry modules in
  List.iter
    (fun (_, declaration) ->
      match type_meta_of_declaration declaration with
      | Some meta -> World.add_type world meta
      | None -> ()
    )
    lowering.type_descriptors;
  world.World.instances <- lowering.world_instances;
  List.iter
    (fun (module_ : checked_module) ->
      if not (String.equal module_.name "Core") then
        List.iter
          (function
            | Typed_ast.Value (_, binding) -> (
                let name = Symbol.text binding.name in
                match type_rep_of_scheme binding.scheme with
                | None -> ()
                | Some representation -> (
                    match World.global world (module_.name, name) with
                    | Some value ->
                        World.register_root world
                          ~name:(module_.name ^ "." ^ name)
                          ~typ:representation value
                    | None -> ()
                  )
              )
            | Typed_ast.Pattern _ | Typed_ast.Static _ -> ()
            )
          module_.typed
    )
    checked;
  world
