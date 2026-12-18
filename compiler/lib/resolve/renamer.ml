(* Layer 1: two-pass module scan, name resolution, auto implicits, companion
   lookup metadata and dependency SCCs.  Spec 01 sections 2.2, 3.2 and 3.3. *)

open Surface_ast
open Resolved_ast

module SMap = Map.Make (String)
module SSet = Set.Make (String)

module Path = struct
  type t = string list

  let compare = compare
end

module PMap = Map.Make (Path)
module PSet = Set.Make (Path)

let path_to_string path = String.concat "." path

let norm_name name =
  let n = String.length name in
  if n >= 3 && name.[0] = '(' && name.[n - 1] = ')' then
    String.sub name 1 (n - 2)
  else name

let is_public = function
  | Resolved_ast.Vis_private -> false
  | Resolved_ast.Vis_pub | Resolved_ast.Vis_pub_opaque -> true

(* ------------------------------------------------------------------ *)
(* Surface attribute helpers and strict validation                    *)
(* ------------------------------------------------------------------ *)

let attr_named name (attrs : s_attr_item list) =
  List.find_opt (fun a -> a.Surface_ast.attr_name = name) attrs

let has_attr name attrs = Option.is_some (attr_named name attrs)

let is_ident_expr (e : s_expr) =
  match e.Surface_ast.sdesc with
  | SIdent (`Lower _ | `Upper _) -> true
  | _ -> false

let is_string_lit (e : s_expr) =
  match e.Surface_ast.sdesc with
  | SLit (Literal.LString _) -> true
  | _ -> false

type attr_target =
  | AFile
  | AImport
  | AValue
  | ACompanion
  | AType
  | AExtern
  | AExternType
  | AField
  | ACtor
  | AImpl
  | AStmt

let known_attr_names =
  [
    "private";
    "opaque";
    "export";
    "state";
    "migrate";
    "derive";
    "fundep";
    "test";
    "ocaml_dep";
    "no_implicit_prelude";
    "intrinsic";
    "lang";
    "cli_help";
  ]

let validate_attrs ~target (attrs : s_attr_item list) =
  List.iter
    (fun (attr : s_attr_item) ->
      let name = attr.Surface_ast.attr_name in
      let args = attr.Surface_ast.attr_args in
      let span = attr.Surface_ast.attr_span in
      let error msg = Diagnostic.raise_error Diagnostic.Renamer span msg in
      let require_zero () =
        if args <> [] then
          error (Printf.sprintf "Attribute '#[%s]' takes no arguments" name)
      in
      let require_one_string () =
        match args with
        | [ arg ] when is_string_lit arg -> ()
        | [ _ ] ->
            error
              (Printf.sprintf "Attribute '#[%s]' expects one string literal argument" name)
        | _ ->
            error
              (Printf.sprintf "Attribute '#[%s]' expects exactly one argument" name)
      in
      let require_ident_args () =
        if args = [] then
          error (Printf.sprintf "Attribute '#[%s]' expects at least one name" name);
        List.iter
          (fun arg ->
            if not (is_ident_expr arg) then
              error
                (Printf.sprintf "Attribute '#[%s]' expects identifier arguments" name))
          args
      in
      if not (List.mem name known_attr_names) then
        error (Printf.sprintf "Unknown attribute '#[%s]'" name);
      let illegal () =
        error (Printf.sprintf "Attribute '#[%s]' is not allowed on this target" name)
      in
      match (target, name) with
      | AFile, "export" -> require_ident_args ()
      | AFile, "ocaml_dep" -> require_one_string ()
      | AFile, "no_implicit_prelude" -> require_zero ()
      | AImport, "export" -> require_zero ()
      | (AValue | ACompanion), "private" -> require_zero ()
      | AType, "private" | AType, "opaque" | AExternType, "opaque" | AExternType, "private"
      | AExtern, "private" ->
          require_zero ()
      | AType, "derive" -> require_ident_args ()
      | AType, "fundep" -> require_one_string ()
      | (AValue | ACompanion), "state" | (AValue | ACompanion), "test" -> require_zero ()
      | (AValue | ACompanion), "migrate" ->
          (match args with
          | [ _ ] -> ()
          | _ ->
              error
                "Attribute '#[migrate]' expects exactly one target type argument")
      | (AType | AExtern | AExternType | AValue | ACompanion | AField | ACtor), "intrinsic"
      | (AType | AExtern | AExternType | AValue | ACompanion | AField | ACtor), "lang"
      | (AType | AExtern | AExternType | AValue | ACompanion | AField | ACtor), "cli_help" ->
          require_one_string ()
      | _ -> illegal ())
    attrs

let attr_string (attr : s_attr_item) =
  match attr.Surface_ast.attr_args with
  | [ { sdesc = SLit (Literal.LString s); _ } ] -> s
  | _ ->
      Diagnostic.raise_error Diagnostic.Renamer attr.attr_span
        (Printf.sprintf "Attribute '#[%s]' expects one string literal"
           attr.attr_name)

let lang_attr attrs =
  match attr_named "lang" attrs with
  | Some attr -> Some (attr_string attr, attr.attr_span)
  | None -> None

let intrinsic_attr attrs =
  match attr_named "intrinsic" attrs with
  | Some attr -> Some (attr_string attr, attr.attr_span)
  | None -> None

let is_test attrs = has_attr "test" attrs

let file_export_whitelist file_attrs =
  let names = ref [] in
  let found = ref false in
  List.iter
    (fun (attr : s_attr_item) ->
      if attr.attr_name = "export" then (
        found := true;
        List.iter
          (fun arg ->
            match arg.Surface_ast.sdesc with
            | SIdent (`Lower name) | SIdent (`Upper name) -> names := name :: !names
            | _ ->
                Diagnostic.raise_error Diagnostic.Renamer attr.attr_span
                  "File-level '#![export]' expects identifier names")
          attr.attr_args))
    file_attrs;
  if !found then Some (SSet.of_list !names) else None

let check_visibility_mutex attrs span =
  if has_attr "private" attrs && has_attr "opaque" attrs then
    let attr = Option.get (attr_named "opaque" attrs) in
    Diagnostic.raise_error Diagnostic.Renamer
      (if attr.attr_span.start_pos.pos_cnum > 0 then attr.attr_span else span)
      "Attributes '#[private]' and '#[opaque]' are mutually exclusive"

(* ------------------------------------------------------------------ *)
(* Lexical environments                                               *)
(* ------------------------------------------------------------------ *)

type export_kind =
  | E_value of Symbol.t
  | E_type of Symbol.t
  | E_ctor of Symbol.t
  | E_module of string list

type export = { e_name : string; e_kind : export_kind }

type frame = {
  f_values : Symbol.t list SMap.t;
  f_types : Symbol.t list SMap.t;
  f_type_vars : Symbol.t SMap.t;
}

let empty_frame =
  { f_values = SMap.empty; f_types = SMap.empty; f_type_vars = SMap.empty }

type env = {
  frames : frame list;
  modules : string list SMap.t;
  allowed : PSet.t;
  known : PSet.t;
  current : string list;
  prim : string list option;
  module_entries : string list -> string -> export list;
  lang_item : string -> Symbol.t option;
  intrinsic : string -> Symbol.t option;
  enum_ctors : Symbol.t -> (string * Symbol.t) list;
  field_symbols : Symbol.t -> (string * Symbol.t) list;
}

let builtin_names = [ "Type"; "Level"; "Effect"; "Effects"; "Trait" ]

let builtin_frame =
  let bindings =
    List.map
      (fun name -> (name, Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_def name))
      builtin_names
  in
  let types =
    List.fold_left (fun map (name, sym) -> SMap.add name [ sym ] map) SMap.empty bindings
  in
  let values =
    List.fold_left (fun map (name, sym) -> SMap.add name [ sym ] map) SMap.empty bindings
  in
  { f_values = values; f_types = types; f_type_vars = SMap.empty }

let empty_env ~current ~prim =
  {
    frames = [ builtin_frame ];
    modules = SMap.empty;
    allowed = (match prim with None -> PSet.empty | Some p -> PSet.singleton p);
    known = PSet.empty;
    current;
    prim;
    module_entries = (fun _ _ -> []);
    lang_item = (fun _ -> None);
    intrinsic = (fun _ -> None);
    enum_ctors = (fun _ -> []);
    field_symbols = (fun _ -> []);
  }

let push_frame env frame = { env with frames = frame :: env.frames }
let push_empty env = push_frame env empty_frame

let rec find_map_frame get key = function
  | [] -> None
  | frame :: rest -> (
      match SMap.find_opt key (get frame) with
      | Some v -> Some v
      | None -> find_map_frame get key rest)

let lookup_values env name = find_map_frame (fun f -> f.f_values) (norm_name name) env.frames
let lookup_types env name = find_map_frame (fun f -> f.f_types) (norm_name name) env.frames

let lookup_type_var env name =
  let rec go = function
    | [] -> None
    | frame :: rest -> (
        match SMap.find_opt name frame.f_type_vars with
        | Some v -> Some v
        | None -> go rest)
  in
  go env.frames

let dedup_symbols symbols = List.sort_uniq Symbol.compare symbols

let single_binding stage span what = function
  | [] -> Diagnostic.raise_error stage span ("Unbound " ^ what)
  | [ sym ] -> sym
  | symbols ->
      Diagnostic.raise_error stage span
        (Printf.sprintf "Ambiguous %s: %d candidates" what (List.length symbols))

let value_binding env span name =
  match lookup_values env name with
  | None -> None
  | Some symbols ->
      Some
        (single_binding Diagnostic.Renamer span
           ("identifier '" ^ name ^ "'") (dedup_symbols symbols))

let type_binding env span name =
  match lookup_types env name with
  | None -> None
  | Some symbols ->
      Some
        (single_binding Diagnostic.Renamer span
           ("type '" ^ name ^ "'") (dedup_symbols symbols))

let add_to_map map key value =
  SMap.update key
    (function None -> Some [ value ] | Some old -> Some (value :: old))
    map

let add_binding frame name sym =
  { frame with f_values = add_to_map frame.f_values (norm_name name) sym }

let add_type frame name sym =
  { frame with f_types = add_to_map frame.f_types (norm_name name) sym }

let add_type_var frame name sym =
  { frame with f_type_vars = SMap.add name sym frame.f_type_vars }

let frame_of_bindings bindings =
  List.fold_left (fun frame (name, sym) -> add_binding frame name sym) empty_frame bindings

let extend_types env bindings =
  push_frame env
    (List.fold_left (fun frame (name, sym) -> add_type_var frame name sym) empty_frame bindings)

let is_upper_name name =
  String.length name > 0 && match name.[0] with 'A' .. 'Z' -> true | _ -> false

let rec surface_mentions_upper names (expr : s_expr) =
  match expr.Surface_ast.sdesc with
  | SIdent (`Upper name) -> List.mem name names
  | SIdent (`Lower _) | SLit _ | SHole _ | SQuasiRaw _ | SBraceEmpty -> false
  | STuple exprs -> List.exists (surface_mentions_upper names) exprs
  | SBracket items ->
      List.exists
        (function
          | `Item e | `Spread e -> surface_mentions_upper names e)
        items
  | SForall (binders, body) ->
      List.exists
        (fun (_, ty, _) ->
          Option.fold ~none:false ~some:(surface_mentions_upper names) ty)
        binders
      || surface_mentions_upper names body
  | SArrow (flavor, dom, rhs) ->
      let dom_hit =
        Option.fold ~none:false ~some:(surface_mentions_upper names) dom
      in
      let flavor_hit =
        match flavor with
        | SArr_eff items | SArr_eff_div items ->
            List.exists
              (function
                | SEff_item e | SEff_spread e -> surface_mentions_upper names e)
              items
        | _ -> false
      in
      dom_hit || flavor_hit || surface_mentions_upper names rhs
  | SApp (fn, arg) ->
      surface_mentions_upper names fn
      || (match arg with
         | `Pos e | `Type e -> surface_mentions_upper names e
         | `Named fields ->
             List.exists (fun (_, e) -> surface_mentions_upper names e) fields)
  | SDot (e, `Upper name) -> List.mem name names || surface_mentions_upper names e
  | SDot (e, _) -> surface_mentions_upper names e
  | SProjChain _ -> false
  | SInfix (_, lhs, rhs) ->
      surface_mentions_upper names lhs || surface_mentions_upper names rhs
  | SUnaryDeref e | SUnaryNeg e | SUnaryNot e | SUnaryBitNot e
  | SCodeQuote e | SSplice e ->
      surface_mentions_upper names e
  | SBlock stmts ->
      List.exists
        (function
          | SStmt_let { ty; rhs; _ } ->
              Option.fold ~none:false ~some:(surface_mentions_upper names) ty
              || surface_mentions_upper names rhs
          | SStmt_let_op { rhs; ands; _ } ->
              surface_mentions_upper names rhs
              || List.exists (fun (_, _, e) -> surface_mentions_upper names e) ands
          | SStmt_expr e -> surface_mentions_upper names e)
        stmts
  | SIf (a, b, c) ->
      surface_mentions_upper names a
      || surface_mentions_upper names b
      || Option.fold ~none:false ~some:(surface_mentions_upper names) c
  | SFn (_, body) | SThunk body -> surface_mentions_upper names body
  | SFnMatch arms | SMatch (_, arms) ->
      List.exists
        (fun arm ->
          Option.fold ~none:false ~some:(surface_mentions_upper names) arm.sguard
          || surface_mentions_upper names arm.srhs)
        arms
  | SHandle { ret_arm; ops } ->
      Option.fold ~none:false
        ~some:(fun (_, e) -> surface_mentions_upper names e)
        ret_arm
      || List.exists (fun op -> surface_mentions_upper names op.sbody) ops
  | SBraceData items ->
      List.exists
        (function
          | SBrace_decl { ty; default; _ } ->
              surface_mentions_upper names ty
              || Option.fold ~none:false
                   ~some:(surface_mentions_upper names) default
          | SBrace_assign (_, e) | SBrace_spread e | SBrace_expr e ->
              surface_mentions_upper names e)
        items
  | SAscribe (e, ty) ->
      surface_mentions_upper names e || surface_mentions_upper names ty
  | SZeroBinder (_, ty) -> surface_mentions_upper names ty
  | SQuasiInterp (_, parts) ->
      List.exists
        (function `Splice e -> surface_mentions_upper names e | `Str _ -> false)
        parts

(* ------------------------------------------------------------------ *)
(* Pass 1 data model                                                  *)
(* ------------------------------------------------------------------ *)

type raw_import = {
  ri_path : string list;
  ri_alias : string option;
  ri_items : string list option;
  ri_reexport : bool;
  ri_span : Span.t;
}

type def_surface = {
  ds_item : s_top_item;
  ds_qname : string list;
  ds_params : s_pat list;
  ds_guard : s_expr option;
  ds_ty : s_expr option;
  ds_rhs : [ `Expr of s_expr | `Enum of s_enum_ctor list ];
}

let def_surface (item : s_top_item) =
  match item.Surface_ast.skind with
  | STop_def { qname; params; guard; ty; rhs } ->
      {
        ds_item = item;
        ds_qname = qname;
        ds_params = params;
        ds_guard = guard;
        ds_ty = ty;
        ds_rhs = rhs;
      }
  | _ ->
      Diagnostic.raise_error Diagnostic.Renamer item.sspan
        "expected a top-level definition"

type group = {
  g_key : string;
  g_qname : string list;
  g_name : string;
  mutable g_sig : s_top_item option;
  mutable g_defs : s_top_item list;
  mutable g_extern : s_top_item option;
  g_sym : Symbol.t;
  mutable g_vis : Resolved_ast.visibility;
  mutable g_companion_of : Symbol.t option;
  mutable g_span : Span.t;
}

let group_is_companion grp =
  List.length grp.g_qname > 1 && not (is_upper_name grp.g_name)

type ctor_info = {
  c_sym : Symbol.t;
  c_name : string;
  c_attrs : s_attr_item list;
  c_payload : s_expr list;
  c_ret : s_expr option;
  c_span : Span.t;
}

type field_info = {
  fi_sym : Symbol.t;
  fi_name : string;
  fi_attrs : s_attr_item list;
  fi_zero : bool;
  fi_ty : s_expr;
  fi_default : s_expr option;
  fi_span : Span.t;
}

type impl_surface = {
  is_attrs : s_attr_item list;
  is_head : s_expr;
  is_members : (string * s_pat list * s_expr option * s_expr * Span.t) list;
  is_span : Span.t;
}

type module_info = {
  m_path : string list;
  mutable m_file : Surface_ast.file;
  m_span : Span.t;
  m_is_input : bool;
  mutable m_groups : group list;
  mutable m_group_by_key : group SMap.t;
  mutable m_enums : ctor_info list Symbol.Map.t;
  mutable m_fields : field_info list Symbol.Map.t;
  mutable m_impls : impl_surface list;
  mutable m_imports : raw_import list;
  m_export_whitelist : SSet.t option;
  mutable m_aliases : string list SMap.t;
  mutable m_reexports : Symbol.t list;
  mutable m_opened_values : Symbol.t list SMap.t;
  mutable m_opened_types : Symbol.t list SMap.t;
  mutable m_imports_direct : string list list;
  mutable m_imported_all : string list list;
  mutable m_reexport_paths : string list list;
  mutable m_exports : export list SMap.t;
  mutable m_own_exports : export list;
  mutable m_env : env option;
  mutable m_resolved : Resolved_ast.modul option;
}

type global = {
  include_tests : bool;
  prim_path : string list option;
  prelude_path : string list option;
  g_modules : module_info PMap.t ref;
  g_module_syms : Symbol.t PMap.t ref;
  lang_items : (string, Symbol.t) Hashtbl.t;
  intrinsics : (string, Symbol.t) Hashtbl.t;
  g_fields : field_info list Symbol.Map.t ref;
  g_enums : ctor_info list Symbol.Map.t ref;
  g_companions : (string * Symbol.t) list Symbol.Map.t ref;
  mutable top_level : module_info list;
}

let make_global ~include_tests ~prim_path ~prelude_path =
  {
    include_tests;
    prim_path;
    prelude_path;
    g_modules = ref PMap.empty;
    g_module_syms = ref PMap.empty;
    lang_items = Hashtbl.create 32;
    intrinsics = Hashtbl.create 64;
    g_fields = ref Symbol.Map.empty;
    g_enums = ref Symbol.Map.empty;
    g_companions = ref Symbol.Map.empty;
    top_level = [];
  }

let split_last_path path =
  match List.rev path with
  | [] -> ("Root", [])
  | last :: rest -> (last, List.rev rest)

let module_symbol g path =
  match PMap.find_opt path !(g.g_module_syms) with
  | Some sym -> sym
  | None ->
      let name, parent = split_last_path path in
      let sym = Symbol.fresh ~module_path:parent ~ns:Symbol.Ns_def name in
      g.g_module_syms := PMap.add path sym !(g.g_module_syms);
      sym

let add_export map (entry : export) =
  let key = norm_name entry.e_name in
  let same a b =
    match (a.e_kind, b.e_kind) with
    | E_value x, E_value y | E_type x, E_type y | E_ctor x, E_ctor y ->
        Symbol.equal x y
    | E_module x, E_module y -> x = y
    | _ -> false
  in
  SMap.update key
    (function
      | None -> Some [ entry ]
      | Some old ->
          if List.exists (same entry) old then Some old
          else Some (entry :: old))
    map

let exports_of_module g path =
  match PMap.find_opt path !(g.g_modules) with
  | Some m -> m.m_exports
  | None -> SMap.empty

let module_entries g path name =
  let key = norm_name name in
  match SMap.find_opt key (exports_of_module g path) with
  | None -> []
  | Some entries -> entries

let register_lang g name sym span =
  match Hashtbl.find_opt g.lang_items name with
  | Some previous when Symbol.equal previous sym -> ()
  | Some _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Duplicate Lang_item '%s'" name)
  | None -> Hashtbl.replace g.lang_items name sym

let register_intrinsic g id sym span =
  match Hashtbl.find_opt g.intrinsics id with
  | Some previous when Symbol.equal previous sym -> ()
  | Some _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Duplicate intrinsic '%s'" id)
  | None -> Hashtbl.add g.intrinsics id sym

let rec app_head = function
  | { sdesc = SIdent (`Upper name); _ } -> Some name
  | { sdesc = SApp (fn, _); _ } -> app_head fn
  | _ -> None

let rec app_args acc = function
  | { sdesc = SApp (fn, `Pos arg); _ } -> app_args (arg :: acc) fn
  | { sdesc = SApp (fn, _); _ } -> app_args acc fn
  | _ -> List.rev acc

let type_decl_items = function
  | { sdesc = SBraceData items; _ }
    when List.exists
           (function SBrace_decl _ | SBrace_spread _ -> true | _ -> false)
           items ->
      Some items
  | _ -> None

let add_companion_entry g owner entries =
  let old = Option.value (Symbol.Map.find_opt owner !(g.g_companions)) ~default:[] in
  g.g_companions := Symbol.Map.add owner (old @ entries) !(g.g_companions)

let register_type_fields g m type_sym type_name decl_span items =
  let fields =
    List.concat_map
      (function
        | SBrace_decl { attrs; is_zero; names; ty; default } ->
            validate_attrs ~target:AField attrs;
            List.map
              (fun name ->
                let sym =
                  Symbol.fresh ~module_path:(m.m_path @ [ type_name ])
                    ~ns:Symbol.Ns_def name
                in
                (match lang_attr attrs with
                | Some (lang, attr_span) -> register_lang g lang sym attr_span
                | None -> ());
                (match intrinsic_attr attrs with
                | Some (id, attr_span) -> register_intrinsic g id sym attr_span
                | None -> ());
                {
                  fi_sym = sym;
                  fi_name = name;
                  fi_attrs = attrs;
                  fi_zero = is_zero;
                  fi_ty = ty;
                  fi_default = default;
                  fi_span = decl_span;
                })
              names
        | _ -> [])
      items
  in
  m.m_fields <- Symbol.Map.add type_sym fields m.m_fields;
  g.g_fields := Symbol.Map.add type_sym fields !(g.g_fields);
  if List.exists (function SBrace_spread _ -> true | _ -> false) items then
    let sym =
      Symbol.fresh ~module_path:(m.m_path @ [ type_name ])
        ~ns:Symbol.Ns_def "toBase"
    in
    add_companion_entry g type_sym [ ("toBase", sym) ]

let register_enum g m type_sym ctors =
  let infos =
    List.map
      (fun (ctor : s_enum_ctor) ->
        validate_attrs ~target:ACtor ctor.sctor_attrs;
        match app_head ctor.shead with
        | None ->
            Diagnostic.raise_error Diagnostic.Renamer ctor.sctor_span
              "Enum constructor must start with an upper-case name"
        | Some ctor_name ->
            let sym =
              Symbol.fresh ~module_path:m.m_path
                ~ns:(Symbol.Ns_ctor type_sym) ctor_name
            in
            (match lang_attr ctor.sctor_attrs with
            | Some (lang, attr_span) -> register_lang g lang sym attr_span
            | None -> ());
            (match intrinsic_attr ctor.sctor_attrs with
            | Some (id, attr_span) -> register_intrinsic g id sym attr_span
            | None -> ());
            {
              c_sym = sym;
              c_name = ctor_name;
              c_attrs = ctor.sctor_attrs;
              c_payload = app_args [] ctor.shead;
              c_ret = ctor.sret;
              c_span = ctor.sctor_span;
            })
      ctors
  in
  m.m_enums <- Symbol.Map.add type_sym infos m.m_enums;
  g.g_enums := Symbol.Map.add type_sym infos !(g.g_enums);
  infos

let ensure_group m ~qname ~span =
  let qname = List.map norm_name qname in
  let key = path_to_string qname in
  match SMap.find_opt key m.m_group_by_key with
  | Some grp -> grp
  | None ->
      let name = List.hd (List.rev qname) in
      let sym = Symbol.fresh ~module_path:m.m_path ~ns:Symbol.Ns_def name in
      let grp =
        {
          g_key = key;
          g_qname = qname;
          g_name = name;
          g_sig = None;
          g_defs = [];
          g_extern = None;
          g_sym = sym;
          g_vis = Resolved_ast.Vis_pub;
          g_companion_of = None;
          g_span = span;
        }
      in
      m.m_groups <- m.m_groups @ [ grp ];
      m.m_group_by_key <- SMap.add key grp m.m_group_by_key;
      grp

let target_of_qname qname =
  let name = List.hd (List.rev qname) in
  if List.length qname > 1 && not (is_upper_name name) then ACompanion
  else if is_upper_name name then AType
  else AValue

let group_sig_ty grp =
  match grp.g_sig with
  | Some { skind = STop_sig { ty; _ }; _ } -> Some ty
  | _ -> None

let group_def_surfaces grp = List.map def_surface grp.g_defs

let is_unit_type_expr (e : s_expr) =
  match e.sdesc with
  | SIdent (`Upper "Unit") -> true
  | _ -> false

let rec is_unit_function_type (e : s_expr) =
  match e.sdesc with
  | SForall (_, body) -> is_unit_function_type body
  | SArrow (_, None, _) -> true
  | SArrow (_, Some dom, _) -> is_unit_type_expr dom
  | _ -> false

let is_unit_pat (p : s_pat) =
  match p.spdesc with
  | SPLit Literal.LUnit -> true
  | SPTuple [] -> true
  | _ -> false

let validate_group_structure grp =
  let defs = group_def_surfaces grp in
  (match (grp.g_extern, defs) with
  | Some _, _ :: _ ->
      let def_item = (List.hd defs).ds_item in
      Diagnostic.raise_error Diagnostic.Renamer def_item.sspan
        (Printf.sprintf "Duplicate definition '%s'" grp.g_name)
  | _ -> ());
  (if is_upper_name grp.g_name && List.length defs > 1 then
     let second = (List.nth defs 1).ds_item in
     Diagnostic.raise_error Diagnostic.Renamer second.sspan
       (Printf.sprintf "Duplicate type definition '%s'" grp.g_name));
  if List.length defs > 1 then
    List.iter
      (fun def ->
        (if def.ds_params = [] then
           Diagnostic.raise_error Diagnostic.Renamer def.ds_item.sspan
             (Printf.sprintf "Duplicate definition '%s'" grp.g_name));
        match def.ds_rhs with
        | `Enum _ ->
            Diagnostic.raise_error Diagnostic.Renamer def.ds_item.sspan
              "An enumeration cannot have multiple equations"
        | `Expr _ -> ())
      defs

let validate_group_attrs grp combined_attrs =
  let own_error span msg =
    Diagnostic.raise_error Diagnostic.Renamer span msg
  in
  check_visibility_mutex combined_attrs grp.g_span;
  let defs = group_def_surfaces grp in
  let is_type = is_upper_name grp.g_name && not (group_is_companion grp) in
  let is_companion = group_is_companion grp in
  let is_value = not is_type && not is_companion in
  (match attr_named "state" combined_attrs with
  | Some attr ->
      if not is_value then own_error attr.attr_span "Attribute '#[state]' requires a top-level value definition";
      (match (grp.g_extern, defs) with
      | None, [ def ] when def.ds_params = [] && def.ds_guard = None && (match def.ds_rhs with `Expr _ -> true | `Enum _ -> false) -> ()
      | _ ->
          own_error attr.attr_span
            "Attribute '#[state]' requires a single no-argument value definition 'name [: T] = init'")
  | None -> ());
  (match attr_named "migrate" combined_attrs with
  | Some attr ->
      if not is_value then own_error attr.attr_span "Attribute '#[migrate]' requires a top-level function definition";
      (match (grp.g_extern, defs) with
      | None, [ def ]
        when def.ds_guard = None && (match def.ds_rhs with `Expr _ -> true | `Enum _ -> false) ->
          (match def.ds_params with
          | [ { spdesc = SPVar _; _ } ] -> ()
          | _ ->
              own_error attr.attr_span
                "Attribute '#[migrate]' requires a unary function 'name old = body'")
      | _ ->
          own_error attr.attr_span
            "Attribute '#[migrate]' requires a single unary function definition")
  | None -> ());
  (match attr_named "derive" combined_attrs with
  | Some attr ->
      if not is_type then own_error attr.attr_span "Attribute '#[derive]' requires a nominal type definition";
      let nominal =
        match defs with
        | [ def ] -> (
            match def.ds_rhs with
            | `Enum _ -> true
            | `Expr e -> (
                match e.sdesc with
                | SBraceData items ->
                    List.exists (function SBrace_decl _ | SBrace_spread _ -> true | _ -> false) items
                | _ -> false))
        | _ -> false
      in
      if not nominal then
        own_error attr.attr_span
          "Attribute '#[derive]' requires a nominal struct or enum definition"
  | None -> ());
  (match attr_named "fundep" combined_attrs with
  | Some attr ->
      if not is_type then own_error attr.attr_span "Attribute '#[fundep]' requires a Trait type declaration";
      let trait_like =
        let check = surface_mentions_upper [ "Trait" ] in
        Option.fold ~none:false ~some:check (group_sig_ty grp)
        || List.exists
             (fun d ->
               Option.fold ~none:false ~some:check d.ds_ty
               || (match d.ds_rhs with `Expr e -> check e | `Enum _ -> false))
             defs
      in
      if not trait_like then
        own_error attr.attr_span
          "Attribute '#[fundep]' requires a Trait type declaration"
  | None -> ());
  (match attr_named "test" combined_attrs with
  | Some attr ->
      if not is_value && not is_companion then
        own_error attr.attr_span "Attribute '#[test]' requires a function definition";
      (match defs with
      | [ def ] when (match def.ds_rhs with `Expr _ -> true | `Enum _ -> false) ->
          let ok =
            match group_sig_ty grp with
            | Some ty -> is_unit_function_type ty
            | None -> (
                match def.ds_params with
                | first :: _ -> is_unit_pat first
                | [] -> false)
          in
          if not ok then
            own_error attr.attr_span
              "Attribute '#[test]' requires a Unit -> ... function definition"
      | _ ->
          own_error attr.attr_span
            "Attribute '#[test]' requires a single function definition")
  | None -> ())

let register_group_defs g m grp =
  if is_upper_name grp.g_name && not (group_is_companion grp) then
    match group_def_surfaces grp with
    | [ def ] -> (
        match def.ds_rhs with
        | `Enum ctors -> ignore (register_enum g m grp.g_sym ctors)
        | `Expr e -> (
            match type_decl_items e with
            | Some items ->
                register_type_fields g m grp.g_sym grp.g_name grp.g_span items
            | None -> ()))
    | _ -> ()

let scan_items _g m (file : Surface_ast.file) =
  List.iter
    (fun (item : s_top_item) ->
      let attrs = item.sattrs in
      match item.skind with
      | STop_import { path; alias; items } ->
          validate_attrs ~target:AImport attrs;
          m.m_imports <-
            m.m_imports
            @ [
                {
                  ri_path = path;
                  ri_alias = alias;
                  ri_items = items;
                  ri_reexport = has_attr "export" attrs;
                  ri_span = item.sspan;
                };
              ]
      | STop_sig { qname; _ } ->
          validate_attrs ~target:(target_of_qname qname) attrs;
          let grp = ensure_group m ~qname ~span:item.sspan in
          (match grp.g_sig with
          | Some previous ->
              Diagnostic.raise_error Diagnostic.Renamer item.sspan
                (Printf.sprintf "Duplicate signature for '%s' (previous at %s)"
                   grp.g_name
                   (Format.asprintf "%a" Span.pp previous.sspan))
          | None -> grp.g_sig <- Some item)
      | STop_def { qname; _ } ->
          validate_attrs ~target:(target_of_qname qname) attrs;
          let grp = ensure_group m ~qname ~span:item.sspan in
          grp.g_defs <- grp.g_defs @ [ item ]
      | STop_extern { name; _ } ->
          let target = if is_upper_name name then AExternType else AExtern in
          validate_attrs ~target attrs;
          let grp = ensure_group m ~qname:[ name ] ~span:item.sspan in
          (match grp.g_extern with
          | Some _ ->
              Diagnostic.raise_error Diagnostic.Renamer item.sspan
                (Printf.sprintf "Duplicate extern declaration '%s'" name)
          | None -> grp.g_extern <- Some item)
      | STop_impl (head, members) ->
          validate_attrs ~target:AImpl attrs;
          m.m_impls <-
            m.m_impls
            @ [
                {
                  is_attrs = attrs;
                  is_head = head;
                  is_members = members;
                  is_span = item.sspan;
                };
              ]
      | STop_stmt _ ->
          Diagnostic.raise_error Diagnostic.Renamer item.sspan
            "Script statement was not wrapped before registration")
    file.Surface_ast.items

let file_span (file : Surface_ast.file) =
  match file.Surface_ast.items with
  | first :: _ -> first.sspan
  | [] -> (
      match file.Surface_ast.file_attrs with
      | first :: _ -> first.attr_span
      | [] -> Span.dummy)

let rec prepare_groups g m =
  validate_group_structure_list m;
  let active = ref [] in
  List.iter
    (fun grp ->
      (* reject attributes placed on equations when an independent signature exists *)
      (match grp.g_sig with
      | Some _ ->
          List.iter
            (fun (def_item : s_top_item) ->
              if def_item.sattrs <> [] then
                let attr = List.hd def_item.sattrs in
                Diagnostic.raise_error Diagnostic.Renamer attr.attr_span
                  (Printf.sprintf
                     "Attributes on the definition equation of '%s' must be attached to its signature"
                     grp.g_name))
            grp.g_defs
      | None -> ());
      let sig_attrs =
        match grp.g_sig with Some item -> item.sattrs | None -> []
      in
      let def_attrs = List.concat_map (fun item -> item.sattrs) grp.g_defs in
      let extern_attrs =
        match grp.g_extern with Some item -> item.sattrs | None -> []
      in
      let combined = sig_attrs @ def_attrs @ extern_attrs in
      validate_group_attrs grp combined;
      let has_test = is_test combined in
      if has_test && not g.include_tests then ()
      else (
        let has_state = has_attr "state" combined in
        let vis =
          if has_attr "private" combined then Resolved_ast.Vis_private
          else if has_attr "opaque" combined then Resolved_ast.Vis_pub_opaque
          else if has_state then Resolved_ast.Vis_private
          else Resolved_ast.Vis_pub
        in
        let vis =
          match m.m_export_whitelist with
          | None -> vis
          | Some allowed ->
              if SSet.mem grp.g_name allowed || SSet.mem grp.g_key allowed then vis
              else Resolved_ast.Vis_private
        in
        grp.g_vis <- vis;
        (match intrinsic_attr combined with
        | Some (id, attr_span) -> register_intrinsic g id grp.g_sym attr_span
        | None -> ());
        (match lang_attr combined with
        | Some (lang, attr_span) -> register_lang g lang grp.g_sym attr_span
        | None -> ());
        register_group_defs g m grp;
        active := !active @ [ grp ]))
    m.m_groups;
  m.m_groups <- !active

and validate_group_structure_list m =
  List.iter validate_group_structure m.m_groups

let make_module g ~is_input path (file : Surface_ast.file) span =
  if PMap.mem path !(g.g_modules) then
    Diagnostic.raise_error Diagnostic.Renamer span
      (Printf.sprintf "Duplicate module '%s'" (path_to_string path));
  let module_sym = module_symbol g path in
  ignore module_sym;
  validate_attrs ~target:AFile file.Surface_ast.file_attrs;
  let whitelist = file_export_whitelist file.Surface_ast.file_attrs in
  let m =
    {
      m_path = path;
      m_file = file;
      m_span = span;
      m_is_input = is_input;
      m_groups = [];
      m_group_by_key = SMap.empty;
      m_enums = Symbol.Map.empty;
      m_fields = Symbol.Map.empty;
      m_impls = [];
      m_imports = [];
      m_export_whitelist = whitelist;
      m_aliases = SMap.empty;
      m_reexports = [];
      m_opened_values = SMap.empty;
      m_opened_types = SMap.empty;
      m_imports_direct = [];
      m_imported_all = [];
      m_reexport_paths = [];
      m_exports = SMap.empty;
      m_own_exports = [];
      m_env = None;
      m_resolved = None;
    }
  in
  g.g_modules := PMap.add path m !(g.g_modules);
  List.iter
    (fun (item : s_top_item) ->
      match item.skind with
      | STop_stmt _ -> validate_attrs ~target:AStmt item.sattrs
      | _ -> ())
    file.Surface_ast.items;
  let wrapped = Script_wrap.wrap file in
  m.m_file <- wrapped;
  scan_items g m wrapped;
  prepare_groups g m;
  (if is_input then g.top_level <- g.top_level @ [ m ]);
  m

(* ------------------------------------------------------------------ *)
(* Pass 1b: import graph, reexports and module scopes                  *)
(* ------------------------------------------------------------------ *)

let all_modules g = List.map snd (PMap.bindings !(g.g_modules))

let no_implicit_prelude m =
  has_attr "no_implicit_prelude" m.m_file.Surface_ast.file_attrs

let implicit_imports g m =
  match g.prelude_path with
  | None -> []
  | Some prelude when no_implicit_prelude m || prelude = m.m_path -> []
  | Some prelude ->
      [
        {
          ri_path = prelude;
          ri_alias = None;
          ri_items = None;
          ri_reexport = false;
          ri_span = m.m_span;
        };
      ]

let module_dependencies g m =
  List.map (fun ri -> ri.ri_path) (m.m_imports @ implicit_imports g m)

let dedup_paths paths = List.sort_uniq Path.compare paths

let order_modules g =
  let modules = all_modules g in
  List.iter
    (fun m ->
      List.iter
        (fun ri ->
          if not (PMap.mem ri.ri_path !(g.g_modules)) then
            Diagnostic.raise_error Diagnostic.Renamer ri.ri_span
              (Printf.sprintf "Unknown module '%s'" (path_to_string ri.ri_path)))
        (m.m_imports @ implicit_imports g m))
    modules;
  let bindings =
    List.map
      (fun m -> (m.m_path, dedup_paths (module_dependencies g m)))
      modules
  in
  match Dep_dag.topological ~compare:Path.compare bindings with
  | Ok order -> order
  | Error cycle ->
      let path = match cycle with p :: _ -> p | [] -> [] in
      let span =
        match PMap.find_opt path !(g.g_modules) with
        | Some m -> m.m_span
        | None -> Span.dummy
      in
      Diagnostic.raise_error Diagnostic.Dep_dag span
        (Printf.sprintf "Module import cycle: %s"
           (String.concat " -> " (List.map path_to_string cycle)))

type selected = {
  sel_entries : export list;
  sel_module : (string * string list) option;
}

let process_import g seen_values seen_types seen_aliases ri =
  let target =
    match PMap.find_opt ri.ri_path !(g.g_modules) with
    | Some t -> t
    | None ->
        Diagnostic.raise_error Diagnostic.Renamer ri.ri_span
          (Printf.sprintf "Unknown module '%s'" (path_to_string ri.ri_path))
  in
  let module_name, _ = split_last_path ri.ri_path in
  let selected =
    match ri.ri_items with
    | None -> (
        match ri.ri_alias with
        | Some alias -> { sel_entries = []; sel_module = Some (alias, ri.ri_path) }
        | None ->
            {
              sel_entries =
                List.concat (List.map snd (SMap.bindings target.m_exports));
              sel_module = Some (module_name, ri.ri_path);
            })
    | Some items ->
        let entries =
          List.concat_map
            (fun name ->
              match SMap.find_opt (norm_name name) target.m_exports with
              | Some entries -> entries
              | None ->
                  Diagnostic.raise_error Diagnostic.Renamer ri.ri_span
                    (Printf.sprintf "Module '%s' has no public member '%s'"
                       (path_to_string ri.ri_path) name))
            items
        in
        let module_binding =
          match ri.ri_alias with
          | Some alias -> Some (alias, ri.ri_path)
          | None -> None
        in
        { sel_entries = entries; sel_module = module_binding }
  in
  let open_entry entry =
    match entry.e_kind with
    | E_value sym | E_ctor sym ->
        seen_values := add_to_map !seen_values entry.e_name sym
    | E_type sym -> seen_types := add_to_map !seen_types entry.e_name sym
    | E_module path -> seen_aliases := SMap.add entry.e_name path !seen_aliases
  in
  if ri.ri_items = Some [] then () else List.iter open_entry selected.sel_entries;
  (match selected.sel_module with
  | Some (name, path) -> seen_aliases := SMap.add name path !seen_aliases
  | None -> ());
  (selected, target)

let rec process_module_imports g order =
  List.iter
    (fun path ->
      let m = PMap.find path !(g.g_modules) in
      let own_exports = build_own_exports m in
      let aliases = ref m.m_aliases in
      let opened_values = ref SMap.empty in
      let opened_types = ref SMap.empty in
      let opened_aliases = ref SMap.empty in
      let direct = ref [] in
      let reexport_paths = ref [] in
      let reexport_symbols = ref [] in
      let exports = ref own_exports in
      let imports = m.m_imports @ implicit_imports g m in
      let add_reexport_symbol sym =
        reexport_symbols := sym :: !reexport_symbols
      in
      List.iter
        (fun ri ->
          let selected, target =
            process_import g opened_values opened_types opened_aliases ri
          in
          direct := ri.ri_path :: !direct;
          if ri.ri_reexport then (
            reexport_paths :=
              target.m_path
              :: List.rev_append target.m_reexport_paths !reexport_paths;
            List.iter
              (fun entry ->
                exports := add_export !exports entry;
                match entry.e_kind with
                | E_value sym | E_type sym | E_ctor sym ->
                    add_reexport_symbol sym
                | E_module path -> add_reexport_symbol (module_symbol g path))
              selected.sel_entries;
            match selected.sel_module with
            | Some (name, path) ->
                exports :=
                  add_export !exports { e_name = name; e_kind = E_module path };
                add_reexport_symbol (module_symbol g path)
            | None -> ());
          (match selected.sel_module with
          | Some (name, path) when ri.ri_alias <> None ->
              aliases := SMap.add name path !aliases
          | _ -> ()))
        imports;
      m.m_aliases <-
        SMap.union
          (fun _ a _ -> Some a)
          (SMap.union (fun _ a _ -> Some a) !opened_aliases !aliases)
          m.m_aliases;
      m.m_opened_values <- !opened_values;
      m.m_opened_types <- !opened_types;
      let direct = dedup_paths !direct in
      m.m_imports_direct <- direct;
      m.m_reexport_paths <- dedup_paths !reexport_paths;
      m.m_reexports <- dedup_symbols !reexport_symbols;
      let imported =
        List.concat_map
          (fun p ->
            match PMap.find_opt p !(g.g_modules) with
            | Some target -> target.m_path :: target.m_reexport_paths
            | None -> [ p ])
          direct
      in
      m.m_imported_all <- dedup_paths (direct @ imported);
      m.m_exports <- !exports)
    order

and build_own_exports m =
  let entries = ref [] in
  List.iter
    (fun grp ->
      let kind =
        if is_upper_name grp.g_name then E_type grp.g_sym else E_value grp.g_sym
      in
      if is_public grp.g_vis && not (group_is_companion grp) then
        entries := { e_name = grp.g_name; e_kind = kind } :: !entries;
      if is_upper_name grp.g_name && not (group_is_companion grp) then
        match Symbol.Map.find_opt grp.g_sym m.m_enums with
        | Some ctors when grp.g_vis = Resolved_ast.Vis_pub ->
            List.iter
              (fun c ->
                entries := { e_name = c.c_name; e_kind = E_ctor c.c_sym } :: !entries)
              ctors
        | _ -> ())
    m.m_groups;
  let seen = Hashtbl.create 16 in
  let out =
    List.filter
      (fun e ->
        let key =
          match e.e_kind with
          | E_value s | E_type s | E_ctor s -> "s:" ^ string_of_int s.Symbol.id
          | E_module p -> "m:" ^ path_to_string p
        in
        if Hashtbl.mem seen key then false
        else (
          Hashtbl.add seen key ();
          true))
      (List.rev !entries)
  in
  m.m_own_exports <- out;
  List.fold_left (fun map e -> add_export map e) SMap.empty out

(* ------------------------------------------------------------------ *)
(* Pass 1c: lexical scope construction                                *)
(* ------------------------------------------------------------------ *)

let own_scope m =
  let values = ref SMap.empty and types = ref SMap.empty in
  List.iter
    (fun grp ->
      if not (group_is_companion grp) then (
        if is_upper_name grp.g_name then
          types := add_to_map !types grp.g_name grp.g_sym
        else values := add_to_map !values grp.g_name grp.g_sym;
        match Symbol.Map.find_opt grp.g_sym m.m_enums with
        | Some ctors ->
            List.iter
              (fun c -> values := add_to_map !values c.c_name c.c_sym)
              ctors
        | None -> ()))
    m.m_groups;
  (!values, !types)

let build_base_env g m =
  let base = empty_env ~current:m.m_path ~prim:g.prim_path in
  let own_values, own_types = own_scope m in
  let own_frame =
    { f_values = own_values; f_types = own_types; f_type_vars = SMap.empty }
  in
  let opened_frame =
    {
      f_values = m.m_opened_values;
      f_types = m.m_opened_types;
      f_type_vars = SMap.empty;
    }
  in
  let modules = m.m_aliases in
  let allowed =
    List.fold_left
      (fun set path -> PSet.add path set)
      base.allowed
      (m.m_path :: m.m_imported_all)
  in
  let known =
    PMap.fold (fun path _ set -> PSet.add path set) !(g.g_modules) base.known
  in
  {
    frames = own_frame :: opened_frame :: base.frames;
    modules;
    allowed;
    known;
    current = m.m_path;
    prim = g.prim_path;
    module_entries =
      (fun path name ->
        match SMap.find_opt (norm_name name) (exports_of_module g path) with
        | None -> []
        | Some entries -> entries);
    lang_item = (fun name -> Hashtbl.find_opt g.lang_items name);
    intrinsic = (fun id -> Hashtbl.find_opt g.intrinsics id);
    enum_ctors =
      (fun sym ->
        match Symbol.Map.find_opt sym !(g.g_enums) with
        | None -> []
        | Some ctors -> List.map (fun c -> (c.c_name, c.c_sym)) ctors);
    field_symbols =
      (fun sym ->
        match Symbol.Map.find_opt sym !(g.g_fields) with
        | None -> []
        | Some fields -> List.map (fun f -> (f.fi_name, f.fi_sym)) fields);
  }

(* ------------------------------------------------------------------ *)
(* Free type variables (auto implicits)                               *)
(* ------------------------------------------------------------------ *)

let zero_binder_decls (expr : s_expr) : (string * s_expr) list option =
  match expr.Surface_ast.sdesc with
  | SBraceData items when items <> [] ->
      let is_zero_decl = function
        | SBrace_decl { is_zero = true; _ } -> true
        | _ -> false
      in
      if List.for_all is_zero_decl items then
        Some
          (List.concat_map
             (fun item ->
               match item with
               | SBrace_decl { is_zero = true; names; ty; _ } ->
                   List.map (fun name -> (name, (ty : s_expr))) names
               | _ -> [])
             items)
      else None
  | _ -> None

let free_type_names env bound (expr : s_expr) =
  let bound = ref (SSet.of_list bound) in
  let seen = Hashtbl.create 8 in
  let out = ref [] in
  let note name =
    if
      name <> "_"
      && (not (SSet.mem name !bound))
      && (not (Hashtbl.mem seen name))
      && Option.is_none (lookup_type_var env name)
      && Option.is_none (lookup_types env name)
      && Option.is_none (lookup_values env name)
    then (
      Hashtbl.add seen name ();
      out := name :: !out)
  in
  let rec go (expr : s_expr) =
    match expr.Surface_ast.sdesc with
    | SIdent (`Lower name) -> note name
    | SIdent (`Upper _) | SLit _ | SHole _ | SQuasiRaw _ | SBraceEmpty
    | SProjChain _ ->
        ()
    | STuple exprs -> List.iter go exprs
    | SBracket items ->
        List.iter (function `Item e | `Spread e -> go e) items
    | SForall (binders, body) ->
        let outer = !bound in
        List.iter
          (fun (names, ty_opt, _) ->
            Option.iter go ty_opt;
            List.iter (fun name -> bound := SSet.add name !bound) names)
          binders;
        go body;
        bound := outer
    | SArrow (flavor, dom, rhs) ->
        let outer = !bound in
        (match dom with
        | None -> ()
        | Some lhs -> (
            match flavor with
            | SArr_constraint -> (
                match lhs.Surface_ast.sdesc with
                | SAscribe ({ sdesc = SIdent (`Lower name); _ }, ty) ->
                    go ty;
                    bound := SSet.add name !bound
                | _ -> go lhs)
            | _ -> (
                match zero_binder_decls lhs with
                | Some binders ->
                    List.iter
                      (fun (name, ty) ->
                        go ty;
                        bound := SSet.add name !bound)
                      binders
                | None -> (
                    match lhs.Surface_ast.sdesc with
                    | SZeroBinder (name, ty) ->
                        go ty;
                        bound := SSet.add name !bound
                    | SAscribe ({ sdesc = SIdent (`Lower name); _ }, ty) ->
                        go ty;
                        bound := SSet.add name !bound
                    | _ -> go lhs))));
        (match flavor with
        | SArr_eff items | SArr_eff_div items ->
            List.iter
              (function SEff_item e | SEff_spread e -> go e)
              items
        | _ -> ());
        go rhs;
        bound := outer
    | SApp (fn, arg) ->
        go fn;
        (match arg with
        | `Pos e | `Type e -> go e
        | `Named fields -> List.iter (fun (_, e) -> go e) fields)
    | SDot (_, `Upper _) -> ()
    | SDot (e, _) -> go e
    | SInfix (_, lhs, rhs) ->
        go lhs;
        go rhs
    | SUnaryDeref e | SUnaryNeg e | SUnaryNot e | SUnaryBitNot e
    | SCodeQuote e | SSplice e ->
        go e
    | SBlock stmts ->
        List.iter
          (function
            | SStmt_expr e -> go e
            | SStmt_let { ty; rhs; _ } ->
                Option.iter go ty;
                go rhs
            | SStmt_let_op { rhs; ands; _ } ->
                go rhs;
                List.iter (fun (_, _, e) -> go e) ands)
          stmts
    | SFn _ | SFnMatch _ | SThunk _ | SMatch _ | SHandle _ -> ()
    | SIf (condition, yes, no) ->
        go condition;
        go yes;
        Option.iter go no
    | SBraceData items ->
        List.iter
          (function
            | SBrace_decl { ty; _ } -> go ty
            | SBrace_spread e | SBrace_expr e -> go e
            | SBrace_assign (_, e) -> go e)
          items
    | SAscribe (e, ty) ->
        go e;
        go ty
    | SZeroBinder (_, ty) -> go ty
    | SQuasiInterp (_, parts) ->
        List.iter
          (function `Splice e -> go e | `Str _ -> ())
          parts
  in
  go expr;
  List.rev !out

(* ------------------------------------------------------------------ *)
(* Qualified paths and companion member lookup                        *)
(* ------------------------------------------------------------------ *)

let take n list =
  let rec go n acc = function
    | [] -> List.rev acc
    | _ when n <= 0 -> List.rev acc
    | x :: xs -> go (n - 1) (x :: acc) xs
  in
  go n [] list

let drop n list =
  let rec go n = function
    | [] -> []
    | xs when n <= 0 -> xs
    | _ :: xs -> go (n - 1) xs
  in
  go n list

let module_prefix env segs =
  let n = List.length segs in
  let try_k k =
    if k <= 0 || k > n then None
    else
      let kept = take k segs in
      match segs with
      | [] -> None
      | first :: _ -> (
          match SMap.find_opt first env.modules with
          | Some base -> if k = 1 && PSet.mem base env.known then Some base else None
          | None ->
              if
                PSet.mem kept env.known
                && (PSet.mem kept env.allowed || Some kept = env.prim
                   || kept = env.current)
              then Some kept
              else None)
  in
  let rec find k =
    if k <= 0 then None
    else match try_k k with Some p -> Some (p, k) | None -> find (k - 1)
  in
  find n

let entry_key = function
  | E_value sym | E_type sym | E_ctor sym -> "s:" ^ string_of_int sym.Symbol.id
  | E_module path -> "m:" ^ path_to_string path

let unique_entry span description entries =
  let seen = Hashtbl.create 4 in
  let unique =
    List.filter
      (fun entry ->
        let key = entry_key entry.e_kind in
        if Hashtbl.mem seen key then false
        else (
          Hashtbl.add seen key ();
          true))
      entries
  in
  match unique with
  | [] -> Diagnostic.raise_error Diagnostic.Renamer span ("Unbound member: " ^ description)
  | [ entry ] -> entry
  | _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Ambiguous member '%s'" description)

let find_ctor env type_sym name =
  match List.assoc_opt name (env.enum_ctors type_sym) with
  | None -> None
  | Some ctor ->
      let defining = type_sym.Symbol.module_path in
      let same_subtree =
        defining = env.current
        || (List.length defining < List.length env.current
           && take (List.length defining) env.current = defining)
      in
      if same_subtree then Some ctor
      else
        let exported =
          List.exists
            (function
              | { e_kind = E_ctor sym; _ } -> Symbol.equal sym ctor
              | _ -> false)
            (env.module_entries defining name)
        in
        if exported then Some ctor else None

let fold_fields base fields span =
  List.fold_left
    (fun expr -> function
      | `Field name ->
          { Resolved_ast.desc = RDot (expr, `Field name); span }
      | `Idx index ->
          { Resolved_ast.desc = RDot (expr, `TupleIdx index); span })
    base fields

let rec navigate_member env path upper fields span =
  match (upper, fields) with
  | [], [] ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Module '%s' cannot be used as a value"
           (path_to_string path))
  | [], `Field field :: rest ->
      let entries = env.module_entries path field in
      let projected sym fields =
        fold_fields { Resolved_ast.desc = RVar sym; span } fields span
      in
      let resolve entries =
        let entry = unique_entry span (path_to_string path ^ "." ^ field) entries in
        match entry.e_kind with
        | E_module target -> navigate_member env target [] rest span
        | E_value sym | E_ctor sym | E_type sym -> projected sym rest
      in
      (match entries with
      | _ :: _ -> resolve entries
      | [] ->
          let same_name_types =
            match List.rev path with
            | [] -> []
            | name :: _ ->
                List.filter_map
                  (function
                    | { e_kind = E_type sym; _ } -> Some sym
                    | _ -> None)
                  (env.module_entries path name)
          in
          match dedup_symbols same_name_types with
          | [] -> resolve []
          | [ sym ] -> projected sym fields
          | _ ->
              Diagnostic.raise_error Diagnostic.Renamer span
                (Printf.sprintf "Ambiguous companion type in '%s'"
                   (path_to_string path)))
  | [], `Idx _ :: _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Module '%s' has no tuple projection" (path_to_string path))
  | name :: more, fields -> (
      let entries = env.module_entries path name in
      let entry = unique_entry span (path_to_string path ^ "." ^ name) entries in
      match entry.e_kind with
      | E_module target -> navigate_member env target more fields span
      | E_value sym | E_ctor sym ->
          if more <> [] then
            Diagnostic.raise_error Diagnostic.Renamer span
              (Printf.sprintf "Value '%s.%s' has no module members"
                 (path_to_string path) name)
          else fold_fields { Resolved_ast.desc = RVar sym; span } fields span
      | E_type sym -> (
          match (more, fields) with
          | [], [] -> { Resolved_ast.desc = RVar sym; span }
          | [], _ -> fold_fields { Resolved_ast.desc = RVar sym; span } fields span
          | [ ctor ], [] -> (
              match find_ctor env sym ctor with
              | Some sym -> { Resolved_ast.desc = RVar sym; span }
              | None ->
                  Diagnostic.raise_error Diagnostic.Renamer span
                    (Printf.sprintf "Type '%s' has no constructor '%s'" name ctor))
          | _ ->
              Diagnostic.raise_error Diagnostic.Renamer span
                (Printf.sprintf "Type '%s' has no member '%s'" name
                   (String.concat "." more))))

let resolve_qualified env segs fields span =
  match module_prefix env segs with
  | Some (path, consumed) ->
      Some (navigate_member env path (drop consumed segs) fields span)
  | None -> None

let resolve_chain_base env segs fields span =
  match segs with
  | [] -> Diagnostic.raise_error Diagnostic.Renamer span "Empty qualified path"
  | first :: rest ->
      let base =
        match lookup_types env first with
        | Some symbols ->
            let sym =
              single_binding Diagnostic.Renamer span
                ("type '" ^ first ^ "'") (dedup_symbols symbols)
            in
            (match (rest, fields) with
            | [ ctor ], [] -> (
                match find_ctor env sym ctor with
                | Some ctor_sym -> { Resolved_ast.desc = RVar ctor_sym; span }
                | None ->
                    if Option.is_some (List.assoc_opt ctor (env.enum_ctors sym)) then
                      Diagnostic.raise_error Diagnostic.Renamer span
                        (Printf.sprintf "Constructor '%s.%s' is not visible" first ctor)
                    else { Resolved_ast.desc = RVar sym; span })
            | _ -> { Resolved_ast.desc = RVar sym; span })
        | None -> (
            match lookup_values env first with
            | Some symbols -> (
                match dedup_symbols symbols with
                | [ sym ] -> { Resolved_ast.desc = RVar sym; span }
                | _ ->
                    Diagnostic.raise_error Diagnostic.Renamer span
                      (Printf.sprintf "Ambiguous path root '%s'" first))
            | None ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf "Unbound identifier '%s'" first))
      in
      let is_ctor =
        match lookup_types env first with
        | Some symbols -> (
            let sym =
              single_binding Diagnostic.Renamer span
                ("type '" ^ first ^ "'") (dedup_symbols symbols)
            in
            match (rest, fields) with
            | [ ctor ], [] -> Option.is_some (find_ctor env sym ctor)
            | _ -> false)
        | None -> false
      in
      let base =
        if is_ctor then base
        else
          List.fold_left
            (fun expr name -> { Resolved_ast.desc = RDot (expr, `Field name); span })
            base rest
      in
      fold_fields base fields span

let qualified_ctor_symbol env path span =
  match module_prefix env path with
  | Some (module_path, consumed) -> (
      let rest = drop consumed path in
      let rec go path = function
        | [] ->
            Diagnostic.raise_error Diagnostic.Renamer span
              (Printf.sprintf "Module '%s' is not a constructor" (path_to_string path))
        | [ name ] -> (
            let entries = env.module_entries path name in
            let entry = unique_entry span (path_to_string path ^ "." ^ name) entries in
            match entry.e_kind with
            | E_ctor sym | E_value sym -> sym
            | E_type _ ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf "'%s' is a type, not a constructor" name)
            | E_module _ ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf "'%s' is a module, not a constructor" name))
        | name :: more -> (
            let entries = env.module_entries path name in
            let entry = unique_entry span (path_to_string path ^ "." ^ name) entries in
            match entry.e_kind with
            | E_module target -> go target more
            | E_type type_sym -> (
                match more with
                | [ ctor ] -> (
                    match find_ctor env type_sym ctor with
                    | Some sym -> sym
                    | None ->
                        Diagnostic.raise_error Diagnostic.Renamer span
                          (Printf.sprintf "Constructor '%s' is not visible" ctor))
                | _ ->
                    Diagnostic.raise_error Diagnostic.Renamer span
                      (Printf.sprintf "Type '%s' has no nested constructor path" name))
            | _ ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf "'%s' is not a module or type" name))
      in
      go module_path rest)
  | None -> (
      match path with
      | type_name :: [ ctor ] -> (
          match lookup_types env type_name with
          | Some symbols -> (
              let type_sym =
                single_binding Diagnostic.Renamer span
                  ("type '" ^ type_name ^ "'") (dedup_symbols symbols)
              in
              match find_ctor env type_sym ctor with
              | Some sym -> sym
              | None ->
                  Diagnostic.raise_error Diagnostic.Renamer span
                    (Printf.sprintf "Constructor '%s.%s' is not visible" type_name ctor))
          | None ->
              Diagnostic.raise_error Diagnostic.Renamer span
                (Printf.sprintf "Unknown constructor path '%s'"
                   (String.concat "." path)))
      | _ ->
          Diagnostic.raise_error Diagnostic.Renamer span
            (Printf.sprintf "Unknown constructor path '%s'"
               (String.concat "." path)))

let visible_ctors env name =
  match lookup_values env name with
  | None -> []
  | Some symbols ->
      dedup_symbols
        (List.filter
           (fun sym ->
             match sym.Symbol.ns with Symbol.Ns_ctor _ -> true | _ -> false)
           symbols)

let resolve_type_path_symbol env segs span =
  match segs with
  | [] -> Diagnostic.raise_error Diagnostic.Renamer span "Empty type path"
  | [ name ] -> (
      match type_binding env span name with
      | Some sym -> sym
      | None ->
          Diagnostic.raise_error Diagnostic.Renamer span
            (Printf.sprintf "Unknown type '%s'" name))
  | _ -> (
      match module_prefix env segs with
      | Some (module_path, consumed) ->
          let rest = drop consumed segs in
          let rec go path = function
            | [] ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf "Module '%s' is not a type"
                     (path_to_string path))
            | [ name ] ->
                let entry =
                  unique_entry span (path_to_string path ^ "." ^ name)
                    (env.module_entries path name)
                in
                (match entry.e_kind with
                | E_type sym | E_value sym | E_ctor sym -> sym
                | E_module _ ->
                    Diagnostic.raise_error Diagnostic.Renamer span
                      (Printf.sprintf "'%s' is a module, not a type" name))
            | name :: more ->
                let entry =
                  unique_entry span (path_to_string path ^ "." ^ name)
                    (env.module_entries path name)
                in
                (match entry.e_kind with
                | E_module target -> go target more
                | _ ->
                    Diagnostic.raise_error Diagnostic.Renamer span
                      (Printf.sprintf "'%s' is not a module" name))
          in
          go module_path rest
      | None -> (
          match List.rev segs with
          | name :: _ -> (
              match type_binding env span name with
              | Some sym -> sym
              | None ->
                  Diagnostic.raise_error Diagnostic.Renamer span
                    (Printf.sprintf "Unknown type '%s'" (path_to_string segs)))
          | [] ->
              Diagnostic.raise_error Diagnostic.Renamer span
                (Printf.sprintf "Unknown type '%s'" (path_to_string segs))))

(* ------------------------------------------------------------------ *)
(* Layer 1 resolver                                                   *)
(* ------------------------------------------------------------------ *)

type rctx = RTerm | RType

let mk desc span = { Resolved_ast.desc; span }

let call1 sym arg span =
  mk (RApp (mk (RVar sym) span, `Positional arg)) span

let call2 sym lhs rhs span =
  mk
    (RApp
       ( mk (RApp (mk (RVar sym) span, `Positional lhs)) span,
         `Positional rhs ))
    span

let apply_pos fn arg span =
  mk (RApp (fn, `Positional arg)) span

let unit_pat span = { Resolved_ast.pdesc = RPat_lit Literal.LUnit; pspan = span }

let thunk expr span = mk (RLam ([ unit_pat span ], expr)) span

let operator_symbol_names env span names =
  let rec go = function
    | [] -> None
    | name :: rest -> (
        match lookup_values env name with
        | Some symbols -> (
            match dedup_symbols symbols with
            | [ sym ] -> Some sym
            | [] -> go rest
            | _ ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf "Ambiguous operator '%s'" name))
        | None -> go rest)
  in
  match go names with
  | Some sym -> sym
  | None ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Unbound operator '%s'" (List.hd names))

let operator_symbol env span op = operator_symbol_names env span [ norm_name op ]

let let_op_symbol env span op =
  let name =
    if String.length op >= 3 && String.sub op 0 3 = "let" then op
    else "let" ^ op
  in
  let lang =
    match name with
    | "let*" | "let!" -> Some "monad_bind"
    | "let+" -> Some "functor_map"
    | _ -> None
  in
  match Option.bind lang env.lang_item with
  | Some sym -> sym
  | None -> operator_symbol_names env span [ name; op ]

let and_op_symbol env span op =
  let name =
    if String.length op >= 3 && String.sub op 0 3 = "and" then op
    else "and" ^ op
  in
  match env.lang_item "applicative_both" with
  | Some sym -> sym
  | None -> operator_symbol_names env span [ name; op ]

let prim_symbol env span ~intrinsic_id ~name =
  let from_intrinsic =
    match intrinsic_id with
    | None -> None
    | Some id -> env.intrinsic id
  in
  match from_intrinsic with
  | Some sym -> sym
  | None ->
      let from_prim =
        match env.prim with
        | None -> None
        | Some path -> (
            let syms =
              dedup_symbols
                (List.filter_map
                   (function
                     | { e_kind = E_type s | E_value s | E_ctor s; _ } -> Some s
                     | { e_kind = E_module _; _ } -> None)
                   (env.module_entries path name))
            in
            match syms with [ sym ] -> Some sym | _ -> None)
      in
      (match from_prim with
      | Some sym -> sym
      | None ->
          let lexical =
            match lookup_types env name with
            | Some syms -> dedup_symbols syms
            | None -> (
                match lookup_values env name with
                | Some syms -> dedup_symbols syms
                | None -> [])
          in
          (match lexical with
          | [ sym ] -> sym
          | _ ->
              Diagnostic.raise_error Diagnostic.Renamer span
                (Printf.sprintf "Required primitive '%s' is not defined" name)))

let rec collect_chain expr =
  match expr.Surface_ast.sdesc with
  | SIdent (`Upper name) -> Some ([ name ], [])
  | SDot (inner, `Upper name) -> (
      match collect_chain inner with
      | Some (segs, []) -> Some (segs @ [ name ], [])
      | _ -> None)
  | SDot (inner, `Field field) -> (
      match collect_chain inner with
      | Some (segs, rest) -> Some (segs, rest @ [ `Field field ])
      | None -> None)
  | SDot (inner, `Idx index) -> (
      match collect_chain inner with
      | Some (segs, rest) -> Some (segs, rest @ [ `Idx index ])
      | None -> None)
  | _ -> None

let constraint_exprs (lhs : s_expr) =
  match lhs.Surface_ast.sdesc with
  | SBraceData items
    when items <> [] && List.for_all (function SBrace_expr _ -> true | _ -> false) items ->
      List.map (function SBrace_expr e -> e | _ -> assert false) items
  | SBlock [ SStmt_expr e ] -> [ e ]
  | SBraceEmpty -> []
  | _ -> [ lhs ]

type arrow_param = {
  ap_name : string option;
  ap_qty : [ `Zero | `Omega ];
  ap_licit : binder_licit;
  ap_span : Span.t;
  ap_ty : [ `Surf of s_expr | `Sym of Symbol.t ];
}

let arrow_parameters env flavor (dom : s_expr option) span =
  match flavor with
  | SArr_constraint -> (
      match dom with
      | None -> []
      | Some lhs ->
          List.map
            (fun (c : s_expr) ->
              match c.Surface_ast.sdesc with
              | SAscribe ({ sdesc = SIdent (`Lower name); _ }, (ty : s_expr)) ->
                  {
                    ap_name = Some name;
                    ap_qty = `Omega;
                    ap_licit = Licit_dict;
                    ap_span = ty.Surface_ast.sspan;
                    ap_ty = `Surf ty;
                  }
              | _ ->
                  {
                    ap_name = None;
                    ap_qty = `Omega;
                    ap_licit = Licit_dict;
                    ap_span = c.Surface_ast.sspan;
                    ap_ty = `Surf c;
                  })
            (constraint_exprs lhs))
  | _ -> (
      match dom with
      | None ->
          let unit = prim_symbol env span ~intrinsic_id:(Some "ty.unit") ~name:"Unit" in
          [
            {
              ap_name = None;
              ap_qty = `Omega;
              ap_licit = Licit_explicit;
              ap_span = span;
              ap_ty = `Sym unit;
            };
          ]
      | Some lhs -> (
          match zero_binder_decls lhs with
          | Some binders ->
              List.map
                (fun (name, (ty : s_expr)) ->
                  {
                    ap_name = Some name;
                    ap_qty = `Zero;
                    ap_licit = Licit_implicit_zero;
                    ap_span = ty.Surface_ast.sspan;
                    ap_ty = `Surf ty;
                  })
                binders
          | None -> (
              match lhs.Surface_ast.sdesc with
              | SZeroBinder (name, (ty : s_expr)) ->
                  [
                    {
                      ap_name = Some name;
                      ap_qty = `Zero;
                      ap_licit = Licit_explicit;
                      ap_span = ty.Surface_ast.sspan;
                      ap_ty = `Surf ty;
                    };
                  ]
              | SAscribe ({ sdesc = SIdent (`Lower name); _ }, (ty : s_expr)) ->
                  [
                    {
                      ap_name = Some name;
                      ap_qty = `Omega;
                      ap_licit = Licit_explicit;
                      ap_span = ty.Surface_ast.sspan;
                      ap_ty = `Surf ty;
                    };
                  ]
              | _ ->
                  [
                    {
                      ap_name = None;
                      ap_qty = `Omega;
                      ap_licit = Licit_explicit;
                      ap_span = lhs.Surface_ast.sspan;
                      ap_ty = `Surf lhs;
                    };
                  ])))

let rec resolve_ctx env ctx (expr : s_expr) : Resolved_ast.r_expr =
  let span = expr.Surface_ast.sspan in
  match expr.Surface_ast.sdesc with
  | SIdent (`Lower name) -> resolve_lower env ctx span name
  | SIdent (`Upper name) -> resolve_upper env ctx span name
  | SLit literal -> mk (RLit literal) span
  | SHole name -> mk (RHole name) span
  | STuple exprs -> mk (RTuple (List.map (resolve_ctx env ctx) exprs)) span
  | SBracket items ->
      if ctx = RType then
        mk
          (REffRow
             (List.map
                (function
                  | `Item e -> REff_single (resolve_type env e)
                  | `Spread e -> REff_spread (resolve_type env e))
                items))
          span
      else
        mk
          (RBracket
             (List.map
                (function
                  | `Item e -> `Item (resolve_ctx env RTerm e)
                  | `Spread e -> `Spread (resolve_ctx env RTerm e))
                items))
          span
  | SForall (binders, body) -> resolve_forall env binders body span
  | SArrow (flavor, dom, rhs) -> resolve_arrow env flavor dom rhs span
  | SApp (fn, arg) -> resolve_app env ctx span fn arg
  | SDot (inner, segment) -> resolve_dot env ctx span expr inner segment
  | SProjChain fields -> resolve_proj_chain env span fields
  | SInfix (op, lhs, rhs) ->
      let lhs = resolve_ctx env ctx lhs in
      let rhs = resolve_ctx env ctx rhs in
      resolve_infix env span op lhs rhs
  | SUnaryDeref e -> mk (RUnary (`Deref, resolve_ctx env ctx e)) span
  | SUnaryNeg e -> mk (RUnary (`Neg, resolve_ctx env ctx e)) span
  | SUnaryNot e ->
      call1 (operator_symbol env span "!") (resolve_ctx env ctx e) span
  | SUnaryBitNot e ->
      call1 (operator_symbol env span "~") (resolve_ctx env ctx e) span
  | SBlock stmts -> (
      match (ctx, stmts) with
      | RType, [ SStmt_expr e ] -> resolve_ctx env RType e
      | _ -> resolve_block env span stmts)
  | SIf (condition, yes, no) ->
      mk
        (RIf
           ( resolve_ctx env RTerm condition,
             resolve_ctx env RTerm yes,
             match no with
             | None -> mk (RLit Literal.LUnit) span
             | Some no -> resolve_ctx env RTerm no ))
        span
  | SFn (params, body) ->
      let params, bindings = resolve_pats env params in
      let env = push_frame env (frame_of_bindings bindings) in
      mk (RLam (params, resolve_ctx env RTerm body)) span
  | SFnMatch arms ->
      let scrutinee =
        Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_local "__match"
      in
      let arms = List.map (resolve_match_arm env) arms in
      let body = mk (RMatch (mk (RVar scrutinee) span, arms)) span in
      mk (RLam ([ { pdesc = RPat_var scrutinee; pspan = span } ], body)) span
  | SThunk body -> thunk (resolve_ctx env RTerm body) span
  | SMatch (scrutinees, arms) ->
      let scrutinee =
        match scrutinees with
        | [ single ] -> resolve_ctx env RTerm single
        | many -> mk (RTuple (List.map (resolve_ctx env RTerm) many)) span
      in
      mk (RMatch (scrutinee, List.map (resolve_match_arm env) arms)) span
  | SHandle { ret_arm; ops } -> resolve_handle env span ret_arm ops
  | SBraceEmpty -> mk (RBrace RBrace_empty) span
  | SBraceData items -> resolve_brace_data env ctx span items
  | SAscribe (e, ty) ->
      mk (RAscribe (resolve_ctx env ctx e, resolve_type env ty)) span
  | SZeroBinder _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        "Erased binder is only valid on the left of an arrow"
  | SCodeQuote e -> mk (RCodeQuote (resolve_ctx env ctx e)) span
  | SSplice e -> mk (RSplice (resolve_ctx env ctx e)) span
  | SQuasiRaw (tag, text) ->
      mk (RQuasiQuote { quoter_tag = tag; parts = [ `Text text ] }) span
  | SQuasiInterp (tag, parts) ->
      let parts =
        List.map
          (function
            | `Str text -> `Text text
            | `Splice e -> `Splice (resolve_ctx env RTerm e))
          parts
      in
      mk (RQuasiQuote { quoter_tag = tag; parts }) span

and resolve_type env expr = resolve_ctx env RType expr

and resolve_lower env ctx span name =
  let rec scoped = function
    | [] ->
        Diagnostic.raise_error Diagnostic.Renamer span
          (Printf.sprintf "Unbound %s '%s'"
             (match ctx with RTerm -> "identifier" | RType -> "type variable")
             name)
    | frame :: rest -> (
        match SMap.find_opt name frame.f_type_vars with
        | Some sym -> mk (RVar sym) span
        | None ->
            let symbols =
              match SMap.find_opt (norm_name name) frame.f_values with
              | None when ctx = RType -> SMap.find_opt name frame.f_types
              | other -> other
            in
            match symbols with
            | Some symbols ->
                mk
                  (RVar
                     (single_binding Diagnostic.Renamer span
                        ("identifier '" ^ name ^ "'") (dedup_symbols symbols)))
                  span
            | None -> scoped rest)
  in
  scoped env.frames

and resolve_upper env ctx span name =
  let ctors = visible_ctors env name in
  match (ctx, lookup_types env name, ctors) with
  | RTerm, _, _ :: _ -> mk (RUnqualified_ctor (name, ctors)) span
  | _, Some symbols, _ ->
      let sym =
        single_binding Diagnostic.Renamer span
          ("type '" ^ name ^ "'") (dedup_symbols symbols)
      in
      mk (RVar sym) span
  | RType, None, _ :: _ -> mk (RUnqualified_ctor (name, ctors)) span
  | _, None, [] when SMap.mem name env.modules ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Module '%s' cannot be used as a value or type" name)
  | _, None, [] ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Unbound identifier '%s'" name)

and resolve_forall env binders body span =
  let rec go env = function
    | [] -> resolve_type env body
    | (names, ty_opt, bspan) :: rest ->
        let resolved_ty = Option.map (resolve_type env) ty_opt in
        let binder_infos =
          List.map
            (fun name ->
              let sym =
                Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_type_var name
              in
              let binder =
                {
                  Resolved_ast.sym;
                  qty = `Zero;
                  licit = Licit_implicit_zero;
                  ty_opt = resolved_ty;
                  span = bspan;
                }
              in
              (name, sym, binder))
            names
        in
        let env' =
          extend_types env
            (List.map (fun (name, sym, _) -> (name, sym)) binder_infos)
        in
        let inner = go env' rest in
        List.fold_right
          (fun (_, _, binder) acc -> mk (RPi (binder, None, acc)) span)
          binder_infos inner
  in
  go env binders

and resolve_eff_items env items =
  List.map
    (function
      | SEff_item e -> REff_single (resolve_type env e)
      | SEff_spread e -> REff_spread (resolve_type env e))
    items

and resolve_arrow_row env flavor span =
  match flavor with
  | SArr_pure | SArr_constraint -> None
  | SArr_div ->
      let div = prim_symbol env span ~intrinsic_id:(Some "eff.div") ~name:"Div" in
      Some [ REff_single (mk (RVar div) span) ]
  | SArr_eff items -> Some (resolve_eff_items env items)
  | SArr_eff_div items ->
      let div = prim_symbol env span ~intrinsic_id:(Some "eff.div") ~name:"Div" in
      Some (REff_single (mk (RVar div) span) :: resolve_eff_items env items)

and resolve_arrow env flavor dom rhs span =
  let params = arrow_parameters env flavor dom span in
  let rec finish env = function
    | [] -> resolve_type env rhs
    | p :: rest ->
        let ty_opt =
          Some
            (match p.ap_ty with
            | `Surf ty -> resolve_type env ty
            | `Sym sym -> mk (RVar sym) p.ap_span)
        in
        let ns =
          match p.ap_qty with
          | `Zero -> Symbol.Ns_type_var
          | `Omega -> Symbol.Ns_local
        in
        let sym =
          Symbol.fresh ~module_path:env.current ~ns
            (Option.value p.ap_name ~default:"_")
        in
        let binder =
          { Resolved_ast.sym; qty = p.ap_qty; licit = p.ap_licit; ty_opt; span = p.ap_span }
        in
        let extended =
          match p.ap_name with
          | None -> env
          | Some name -> extend_types env [ (name, sym) ]
        in
        let eff =
          match rest with
          | [] -> resolve_arrow_row extended flavor span
          | _ :: _ -> None
        in
        mk (RPi (binder, eff, finish extended rest)) span
  in
  finish env params

and resolve_app env ctx span fn arg =
  let rec unwrap_single (e : s_expr) =
    match e.Surface_ast.sdesc with
    | SBlock [ SStmt_expr inner ] -> unwrap_single inner
    | _ -> e
  in
  let is_arrow_sugar (e : s_expr) =
    let e = unwrap_single e in
    match e.Surface_ast.sdesc with
    | SArrow (SArr_constraint, _, _) -> None
    | SArrow (flavor, dom, rhs) -> Some (flavor, dom, rhs, e.Surface_ast.sspan)
    | _ -> None
  in
  match (fn.Surface_ast.sdesc, arg) with
  | SIdent (`Upper "SendFn"), `Pos arrow when Option.is_some (is_arrow_sugar arrow) ->
      let flavor, dom, rhs, arrow_span =
        Option.get (is_arrow_sugar arrow)
      in
      let row =
        Option.value ~default:[] (resolve_arrow_row env flavor arrow_span)
      in
      let row_expr = mk (REffRow row) arrow_span in
      let dom_expr =
        match dom with
        | None ->
            let unit =
              prim_symbol env span ~intrinsic_id:(Some "ty.unit") ~name:"Unit"
            in
            mk (RVar unit) arrow_span
        | Some dom -> resolve_type env dom
      in
      let ret_expr = resolve_type env rhs in
      let sendfn =
        prim_symbol env span ~intrinsic_id:(Some "ty.send_fn") ~name:"SendFn"
      in
      apply_pos
        (apply_pos (apply_pos (mk (RVar sendfn) span) row_expr span) dom_expr span)
        ret_expr span
  | SApp ({ sdesc = SIdent (`Upper "Continuation"); _ }, `Pos region), `Pos arrow
    when Option.is_some (is_arrow_sugar arrow) ->
      let flavor, dom, rhs, arrow_span =
        Option.get (is_arrow_sugar arrow)
      in
      let region_r = resolve_type env region in
      let row =
        Option.value ~default:[] (resolve_arrow_row env flavor arrow_span)
      in
      let row_expr = mk (REffRow row) arrow_span in
      let dom_expr =
        match dom with
        | None ->
            let unit =
              prim_symbol env span ~intrinsic_id:(Some "ty.unit") ~name:"Unit"
            in
            mk (RVar unit) arrow_span
        | Some dom -> resolve_type env dom
      in
      let ret_expr = resolve_type env rhs in
      let cont =
        prim_symbol env span ~intrinsic_id:(Some "ty.continuation") ~name:"Continuation"
      in
      apply_pos
        (apply_pos
           (apply_pos
              (apply_pos (mk (RVar cont) span) region_r span)
              row_expr span)
           dom_expr span)
        ret_expr span
  | _ ->
      let fn_r = resolve_ctx env ctx fn in
      let arg_r =
        match arg with
        | `Pos e -> `Positional (resolve_ctx env ctx e)
        | `Type e -> `TypeApp (resolve_ctx env RType e)
        | `Named fields ->
            `Named
              (List.map (fun (name, e) -> (name, resolve_ctx env RType e)) fields)
      in
      mk (RApp (fn_r, arg_r)) span

and resolve_dot env ctx span whole inner segment =
  match collect_chain whole with
  | Some (segs, fields) -> (
      match resolve_qualified env segs fields span with
      | Some resolved -> resolved
      | None -> resolve_chain_base env segs fields span)
  | None -> (
      let receiver = resolve_ctx env ctx inner in
      match segment with
      | `Field name -> mk (RDot (receiver, `Field name)) span
      | `Idx index -> mk (RDot (receiver, `TupleIdx index)) span
      | `Upper name ->
          Diagnostic.raise_error Diagnostic.Renamer span
            (Printf.sprintf "Unknown module or type path '%s'" name))

and resolve_proj_chain env span fields =
  let sym =
    Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_local "_proj"
  in
  let body = fold_fields (mk (RVar sym) span) fields span in
  mk
    (RLam
       ( [ { Resolved_ast.pdesc = RPat_var sym; pspan = span } ],
         body ))
    span

and resolve_infix env span op lhs rhs =
  match norm_name op with
  | "&&" -> mk (RIf (lhs, rhs, mk (RLit (Literal.LBool false)) span)) span
  | "||" -> mk (RIf (lhs, mk (RLit (Literal.LBool true)) span, rhs)) span
  | "??" ->
      let sym = operator_symbol env span "??" in
      call2 sym lhs (thunk rhs span) span
  | "<|>" ->
      let sym = operator_symbol env span "<|>" in
      call2 sym lhs (thunk rhs span) span
  | "::" -> resolve_cons_app env span lhs rhs
  | other ->
      let sym = operator_symbol env span other in
      call2 sym lhs rhs span

and resolve_cons_app env span lhs rhs =
  let from_lang =
    match env.lang_item "list_type" with
    | Some type_sym -> (
        match env.enum_ctors type_sym with
        | [ _; (_, cons) ] -> Some cons
        | _ -> None)
    | None -> None
  in
  match from_lang with
  | Some sym -> call2 sym lhs rhs span
  | None ->
      let ctors = visible_ctors env "Cons" in
      let head = mk (RUnqualified_ctor ("Cons", ctors)) span in
      apply_pos (apply_pos head lhs span) rhs span

and dedup_bindings binds =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun (name, _) ->
      if Hashtbl.mem seen name then false
      else (
        Hashtbl.add seen name ();
        true))
    binds

and resolve_pat env pat = resolve_pat_shared env SMap.empty pat

and resolve_pats env pats = resolve_pats_with_share env SMap.empty pats

and resolve_pats_with_share env share pats =
  let share = ref share in
  let binds = ref [] in
  let out = ref [] in
  List.iter
    (fun pat ->
      let rpat, bs = resolve_pat_shared env !share pat in
      List.iter
        (fun (name, sym) -> share := SMap.add name sym !share)
        bs;
      binds := !binds @ bs;
      out := rpat :: !out)
    pats;
  (List.rev !out, dedup_bindings !binds)

and resolve_pat_shared env share (pat : s_pat) =
  let span = pat.spspan in
  let fresh_local name =
    Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_local name
  in
  let share_sym name =
    match SMap.find_opt name share with
    | Some sym -> sym
    | None -> fresh_local name
  in
  match pat.spdesc with
  | SPWild -> ({ pdesc = RPat_wild; pspan = span }, [])
  | SPVar name ->
      let sym = share_sym name in
      ({ pdesc = RPat_var sym; pspan = span }, [ (name, sym) ])
  | SPLit literal -> ({ pdesc = RPat_lit literal; pspan = span }, [])
  | SPCtor (path, args) ->
      let args_r, binds = resolve_pats_with_share env share args in
      (match path with
      | [ name ] ->
          ( {
              pdesc =
                RPat_unqualified_ctor (name, visible_ctors env name, args_r);
              pspan = span;
            },
            binds )
      | _ ->
          ( {
              pdesc = RPat_ctor (qualified_ctor_symbol env path span, args_r);
              pspan = span;
            },
            binds ))
  | SPTuple pats ->
      let pats_r, binds = resolve_pats_with_share env share pats in
      ({ pdesc = RPat_tuple pats_r; pspan = span }, binds)
  | SPSlice items ->
      let rec split_prefix acc = function
        | [] -> (List.rev acc, `No_rest, [])
        | `Rest rest :: tail -> (List.rev acc, `Rest rest, tail)
        | `Pat p :: tail -> split_prefix (p :: acc) tail
      in
      let prefix_pats, rest_item, suffix_items = split_prefix [] items in
      let suffix_pats =
        List.map
          (function
            | `Pat p -> p
            | `Rest _ ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  "A slice pattern may contain at most one '..' rest pattern")
          suffix_items
      in
      let share_ref = ref share in
      let binds = ref [] in
      let resolve_one p =
        let rp, bs = resolve_pat_shared env !share_ref p in
        List.iter
          (fun (name, sym) -> share_ref := SMap.add name sym !share_ref)
          bs;
        binds := !binds @ bs;
        rp
      in
      let prefix_r = List.map resolve_one prefix_pats in
      let rest_r =
        match rest_item with
        | `No_rest -> `None
        | `Rest None -> `Ignore
        | `Rest (Some p) -> `Bind (resolve_one p)
      in
      let suffix_r = List.map resolve_one suffix_pats in
      ( {
          pdesc = RPat_slice { prefix = prefix_r; rest = rest_r; suffix = suffix_r };
          pspan = span;
        },
        dedup_bindings !binds )
  | SPCons (head, tail) ->
      let head_r, hb = resolve_pat_shared env share head in
      let share' =
        List.fold_left (fun m (n, s) -> SMap.add n s m) share hb
      in
      let tail_r, tb = resolve_pat_shared env share' tail in
      ( { pdesc = RPat_cons (head_r, tail_r); pspan = span },
        dedup_bindings (hb @ tb) )
  | SPRecord (fields, has_rest) ->
      let share_ref = ref share in
      let binds = ref [] in
      let fields_r =
        List.map
          (fun (name, pat_opt) ->
            match pat_opt with
            | Some p ->
                let rp, bs = resolve_pat_shared env !share_ref p in
                List.iter
                  (fun (n, s) -> share_ref := SMap.add n s !share_ref)
                  bs;
                binds := !binds @ bs;
                (name, rp)
            | None ->
                let sym =
                  match SMap.find_opt name !share_ref with
                  | Some sym -> sym
                  | None -> fresh_local name
                in
                share_ref := SMap.add name sym !share_ref;
                binds := !binds @ [ (name, sym) ];
                (name, { pdesc = RPat_var sym; pspan = span }))
          fields
      in
      ( {
          pdesc = RPat_record { fields = fields_r; has_rest };
          pspan = span;
        },
        dedup_bindings !binds )
  | SPAscribe (inner, ty) ->
      let inner_r, binds = resolve_pat_shared env share inner in
      ( {
          pdesc = RPat_ascribe (inner_r, resolve_type env ty);
          pspan = span;
        },
        binds )
  | SPOr (left, right) ->
      let left_r, lb = resolve_pat_shared env share left in
      let share' =
        List.fold_left (fun m (n, s) -> SMap.add n s m) share lb
      in
      let right_r, rb = resolve_pat_shared env share' right in
      let lset = SSet.of_list (List.map fst lb) in
      let rset = SSet.of_list (List.map fst rb) in
      if not (SSet.equal lset rset) then
        Diagnostic.raise_error Diagnostic.Renamer span
          "Or-pattern branches must bind the same variable set";
      List.iter
        (fun (name, sym) ->
          match List.assoc_opt name lb with
          | Some left_sym when Symbol.equal left_sym sym -> ()
          | _ ->
              Diagnostic.raise_error Diagnostic.Renamer span
                "Or-pattern branches must bind the same variable set")
        rb;
      ( {
          pdesc = RPat_or (left_r, right_r);
          pspan = span;
        },
        dedup_bindings lb )
  | SPAs (name, inner) ->
      let sym = share_sym name in
      let inner_r, ib = resolve_pat_shared env share inner in
      ( {
          pdesc = RPat_as (sym, inner_r);
          pspan = span;
        },
        dedup_bindings ((name, sym) :: ib) )

and resolve_match_arm env (arm : s_match_arm) =
  let span = arm.sarm_span in
  let share = ref SMap.empty in
  let first_names = ref None in
  let resolved_rows =
    List.map
      (fun row ->
        let pats, binds = resolve_pats_with_share env !share row in
        let names = SSet.of_list (List.map fst binds) in
        (match !first_names with
        | None ->
            first_names := Some names;
            share :=
              List.fold_left
                (fun m (n, s) -> SMap.add n s m)
                !share binds
        | Some expected ->
            if not (SSet.equal expected names) then
              Diagnostic.raise_error Diagnostic.Renamer span
                "Match alternatives must bind the same variables");
        (pats, binds))
      arm.spat_alts
  in
  let binds =
    match resolved_rows with (_, binds) :: _ -> binds | [] -> []
  in
  let pat_alts = List.map fst resolved_rows in
  let env = push_frame env (frame_of_bindings binds) in
  {
    Resolved_ast.pat_alts;
    guard = Option.map (resolve_ctx env RTerm) arm.sguard;
    rhs = resolve_ctx env RTerm arm.srhs;
    arm_span = span;
  }

and resolve_unqualified_effect env name span =
  let syms = ref [] in
  List.iter
    (fun frame ->
      SMap.iter (fun _ values -> syms := values @ !syms) frame.f_types)
    env.frames;
  let all = dedup_symbols !syms in
  let candidates =
    List.filter
      (fun sym -> List.mem_assoc name (env.field_symbols sym))
      all
  in
  match dedup_symbols candidates with
  | [ sym ] -> sym
  | [] ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Unbound handler operation '%s'" name)
  | _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        (Printf.sprintf "Ambiguous handler operation '%s'" name)

and resolve_handle env span ret_arm ops =
  let return_ops, ops =
    List.partition
      (fun (op : s_handler_op) ->
        op.sop_qual = [] && op.sop_name = "return")
      ops
  in
  let ret_arm =
    match (ret_arm, return_ops) with
    | Some arm, [] -> Some arm
    | Some _, _ :: _ ->
        Diagnostic.raise_error Diagnostic.Renamer span
          "A handler may have at most one return arm"
    | None, [] -> None
    | None, [ op ] -> (
        match op.sparams with
        | [ pat ] -> Some (pat, op.sbody)
        | _ ->
            Diagnostic.raise_error Diagnostic.Renamer op.sop_span
              "A return arm binds exactly one pattern")
    | None, _ :: _ :: _ ->
        Diagnostic.raise_error Diagnostic.Renamer span
          "A handler may have at most one return arm"
  in
  let ret_arm_r =
    Option.map
      (fun (pat, body) ->
        let pat_r, binds = resolve_pat env pat in
        let env = push_frame env (frame_of_bindings binds) in
        (pat_r, resolve_ctx env RTerm body))
      ret_arm
  in
  let ops_r =
    List.map
      (fun (op : s_handler_op) ->
        let eff_ctor =
          match op.sop_qual with
          | [] -> resolve_unqualified_effect env op.sop_name op.sop_span
          | qual -> resolve_type_path_symbol env qual op.sop_span
        in
        if op.sparams = [] then
          Diagnostic.raise_error Diagnostic.Renamer op.sop_span
            (Printf.sprintf
               "Handler operation '%s' must bind a continuation pattern"
               op.sop_name);
        let all_r, binds = resolve_pats env op.sparams in
        let params_r, k_r =
          match List.rev all_r with
          | k :: rev_params -> (List.rev rev_params, k)
          | [] -> assert false
        in
        let op_env = push_frame env (frame_of_bindings binds) in
        {
          Resolved_ast.eff_ctor;
          op_name = op.sop_name;
          params = params_r;
          k_pat = k_r;
          body = resolve_ctx op_env RTerm op.sbody;
          op_span = op.sop_span;
        })
      ops
  in
  mk (RHandle { ret_arm = ret_arm_r; ops = ops_r }) span

and resolve_brace_data env ctx span items =
  let has_decl =
    List.exists (function SBrace_decl _ -> true | _ -> false) items
  in
  if has_decl then
    resolve_type_brace env ~type_sym:None ~trait_like:false span items
  else if ctx = RType then
    resolve_type_brace env ~type_sym:None ~trait_like:false span items
  else
    let spreads =
      List.filter_map
        (function SBrace_spread e -> Some e | _ -> None)
        items
    in
    if spreads <> [] then resolve_record_spread env span items spreads
    else resolve_record_lit env span items

and resolve_record_fields env span items =
  List.concat_map
    (fun item ->
      match item with
      | SBrace_assign (path, value) ->
          if List.length path <> 1 then
            Diagnostic.raise_error Diagnostic.Renamer span
              "Nested record field path requires a record update";
          [ (List.hd path, resolve_ctx env RTerm value) ]
      | SBrace_expr e ->
          [ (infer_field_name span e, resolve_ctx env RTerm e) ]
      | SBrace_spread _ -> []
      | SBrace_decl _ ->
          Diagnostic.raise_error Diagnostic.Renamer span
            "Record literal cannot contain type declarations")
    items

and infer_field_name span (e : s_expr) =
  match e.Surface_ast.sdesc with
  | SIdent (`Lower name) | SIdent (`Upper name) -> name
  | SDot (_, `Field name) | SDot (_, `Upper name) -> name
  | SDot (_, `Idx index) -> string_of_int index
  | SProjChain fields -> (
      match List.rev fields with
      | `Field name :: _ -> name
      | `Idx index :: _ -> string_of_int index
      | [] ->
          Diagnostic.raise_error Diagnostic.Renamer span
            "Record shorthand expects an identifier or field projection")
  | _ ->
      Diagnostic.raise_error Diagnostic.Renamer span
        "Record shorthand expects an identifier or field projection"

and resolve_record_lit env span items =
  let fields = resolve_record_fields env span items in
  mk (RBrace (RBrace_record_lit { spreads = []; fields })) span

and resolve_record_spread env span items spreads =
  match spreads with
  | [ base_surface ] ->
      let base = resolve_ctx env RTerm base_surface in
      let updates =
        List.filter_map
          (fun item ->
            match item with
            | SBrace_spread _ -> None
            | SBrace_assign (path, value) ->
                Some (path, resolve_ctx env RTerm value)
            | SBrace_expr e ->
                Some
                  ( [ infer_field_name span e ],
                    resolve_ctx env RTerm e )
            | SBrace_decl _ ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  "Record update cannot contain type declarations")
          items
      in
      mk (RBrace (RBrace_record_upd { base; updates })) span
  | _ ->
      let resolved_spreads =
        List.map (resolve_ctx env RTerm) spreads
      in
      let fields = resolve_record_fields env span items in
      mk
        (RBrace
           (RBrace_record_lit
              { spreads = resolved_spreads; fields }))
        span

and resolve_type_brace env ~type_sym ~trait_like span items =
  let field_syms =
    match type_sym with Some sym -> env.field_symbols sym | None -> []
  in
  let sibling_frame =
    List.fold_left
      (fun frame (name, sym) -> add_binding frame name sym)
      empty_frame field_syms
  in
  let embeds = ref [] in
  let fields = ref [] in
  let previous_names = ref [] in
  let previous_env = ref env in
  List.iter
    (fun item ->
      match item with
      | SBrace_spread e ->
          embeds := !embeds @ [ resolve_type env e ]
      | SBrace_decl { attrs; is_zero; names; ty; default } ->
          validate_attrs ~target:AField attrs;
          let attrs_r = resolve_attrs env attrs in
          List.iter
            (fun name ->
              let sym =
                match List.assoc_opt name field_syms with
                | Some sym -> sym
                | None ->
                    Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_def name
              in
              let auto_names =
                if trait_like then
                  free_type_names !previous_env !previous_names ty
                else []
              in
              let auto_bindings =
                List.map
                  (fun name ->
                    ( name,
                      Symbol.fresh ~module_path:env.current
                        ~ns:Symbol.Ns_type_var name ))
                  auto_names
              in
              let ty_env =
                push_frame !previous_env
                  {
                    empty_frame with
                    f_type_vars =
                      List.fold_left
                        (fun map (name, sym) -> SMap.add name sym map)
                        SMap.empty auto_bindings;
                  }
              in
              let field_ty = resolve_type ty_env ty in
              let field_implicits =
                List.map
                  (fun (_, sym) ->
                    {
                      Resolved_ast.sym;
                      qty = `Zero;
                      licit = Licit_implicit_zero;
                      ty_opt = None;
                      span = ty.Surface_ast.sspan;
                    })
                  auto_bindings
              in
              let field_default =
                Option.map
                  (resolve_ctx (push_frame !previous_env sibling_frame) RTerm)
                  default
              in
              fields :=
                !fields
                @ [
                    {
                      Resolved_ast.field_attrs = attrs_r;
                      field_name = name;
                      field_qty = (if is_zero then `Zero else `Omega);
                      field_implicits;
                      field_ty;
                      field_default;
                      field_span = ty.Surface_ast.sspan;
                    };
                  ];
              previous_names := !previous_names @ [ name ];
              previous_env :=
                push_frame !previous_env
                  {
                    empty_frame with
                    f_type_vars = SMap.singleton name sym;
                  })
            names
      | SBrace_assign _ | SBrace_expr _ ->
          Diagnostic.raise_error Diagnostic.Renamer span
            "A type declaration cannot contain value fields")
    items;
  mk (RBrace (RBrace_type_decl { embeds = !embeds; fields = !fields })) span

and resolve_attrs env attrs =
  List.map
    (fun (attr : s_attr_item) ->
      {
        Resolved_ast.r_attr_name = attr.attr_name;
        r_attr_args = List.map (resolve_ctx env RTerm) attr.attr_args;
        r_attr_span = attr.attr_span;
      })
    attrs

and resolve_block env block_span stmts =
  let rec go env = function
    | [] -> mk (RLit Literal.LUnit) block_span
    | [ SStmt_expr e ] -> resolve_ctx env RTerm e
    | [ (SStmt_let _ as stmt) ] ->
        resolve_stmt_let env stmt (fun _ ->
            mk (RLit Literal.LUnit) block_span)
    | [ (SStmt_let_op _ as stmt) ] ->
        resolve_stmt_let_op env stmt (fun _ ->
            mk (RLit Literal.LUnit) block_span)
    | SStmt_expr e :: rest ->
        let e_r = resolve_ctx env RTerm e in
        mk (RSeq (e_r, go env rest)) e.sspan
    | (SStmt_let _ as stmt) :: rest ->
        resolve_stmt_let env stmt (fun env' -> go env' rest)
    | (SStmt_let_op _ as stmt) :: rest ->
        resolve_stmt_let_op env stmt (fun env' -> go env' rest)
  in
  go env stmts

and resolve_stmt_let env (stmt : s_stmt) body_fn =
  match stmt with
  | SStmt_let { is_rec; lhs; ty; rhs; span } ->
      let ty_opt = Option.map (resolve_type env) ty in
      (match lhs with
      | SLhs_fun (name, params) ->
          let sym =
            Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_local name
          in
          let params_r, bindings = resolve_pats env params in
          let rhs_env =
            let env =
              if is_rec then
                push_frame env (frame_of_bindings [ (name, sym) ])
              else env
            in
            push_frame env (frame_of_bindings bindings)
          in
          let rhs_r =
            mk (RLam (params_r, resolve_ctx rhs_env RTerm rhs)) span
          in
          let body_env =
            push_frame env (frame_of_bindings [ (name, sym) ])
          in
          mk
            (RLet
               {
                 is_rec;
                 pat = { pdesc = RPat_var sym; pspan = span };
                 ty_opt;
                 rhs = rhs_r;
                 body = body_fn body_env;
               })
            span
      | SLhs_pat pat ->
          let pat_r, bindings = resolve_pat env pat in
          let rhs_env =
            if is_rec then
              push_frame env (frame_of_bindings bindings)
            else env
          in
          let body_env = push_frame env (frame_of_bindings bindings) in
          mk
            (RLet
               {
                 is_rec;
                 pat = pat_r;
                 ty_opt;
                 rhs = resolve_ctx rhs_env RTerm rhs;
                 body = body_fn body_env;
               })
            span)
  | _ -> assert false

and resolve_stmt_let_op env (stmt : s_stmt) body_fn =
  match stmt with
  | SStmt_let_op { op; pat; rhs; ands; span } ->
      let let_op = let_op_symbol env span op in
      let pat_r, pat_bindings = resolve_pat env pat in
      let rhs_r = resolve_ctx env RTerm rhs in
      let all_bindings = ref pat_bindings in
      let and_ops =
        List.map
          (fun (and_op, and_pat, and_rhs) ->
            let op_sym = and_op_symbol env span and_op in
            let and_pat_r, binds = resolve_pat env and_pat in
            all_bindings := !all_bindings @ binds;
            (op_sym, and_pat_r, resolve_ctx env RTerm and_rhs))
          ands
      in
      let body_env =
        push_frame env
          (frame_of_bindings (dedup_bindings !all_bindings))
      in
      mk
        (RLetOp
           {
             let_op;
             and_ops;
             pat = pat_r;
             rhs = rhs_r;
             body = body_fn body_env;
           })
        span
  | _ -> assert false

let dedup_names names =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun name ->
      if Hashtbl.mem seen name then false
      else (
        Hashtbl.add seen name ();
        true))
    names

let type_param_names params =
  List.map
    (fun pat ->
      match pat.Surface_ast.spdesc with
      | SPVar name -> name
      | _ ->
          Diagnostic.raise_error Diagnostic.Renamer pat.Surface_ast.spspan
            "A type parameter must be a lower-case name")
    params

let auto_binders ~env names span =
  List.map
    (fun name ->
      let sym = Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_type_var name in
      ( name,
        sym,
        {
          Resolved_ast.sym;
          qty = `Zero;
          licit = Licit_implicit_zero;
          ty_opt = None;
          span;
        } ))
    names

let env_with_type_vars env bindings =
  push_frame env
    {
      empty_frame with
      f_type_vars =
        List.fold_left
          (fun map (name, sym) -> SMap.add name sym map)
          SMap.empty bindings;
    }

let surface_trait_head (expr : s_expr) =
  let rec go (expr : s_expr) =
    match expr.Surface_ast.sdesc with
    | SIdent (`Upper name) -> Some name
    | SApp (fn, _) -> go fn
    | SArrow (SArr_constraint, _, rhs) -> go rhs
    | SForall (_, body) -> go body
    | _ -> None
  in
  go expr

let resolve_enum_ctor env (ctor : ctor_info) =
  validate_attrs ~target:ACtor ctor.c_attrs;
  let attrs = resolve_attrs env ctor.c_attrs in
  let payload =
    match ctor.c_payload with
    | [ ({ Surface_ast.sdesc = SBraceData items; _ } as record) ]
      when Option.is_some (type_decl_items record) -> (
        match
          resolve_type_brace env ~type_sym:None ~trait_like:false record.sspan items
        with
        | { Resolved_ast.desc = RBrace (RBrace_type_decl { fields; _ }); _ } ->
            `InlineRecord fields
        | _ ->
            Diagnostic.raise_error Diagnostic.Renamer ctor.c_span
              "Invalid inline record in enum constructor")
    | payload -> `Positional (List.map (resolve_type env) payload)
  in
  {
    Resolved_ast.ctor_sym = ctor.c_sym;
    ctor_attrs = attrs;
    payload;
    ret_ty_opt = Option.map (resolve_type env) ctor.c_ret;
    ctor_span = ctor.c_span;
  }

let resolve_impl env (impl : impl_surface) =
  let attrs = resolve_attrs env impl.is_attrs in
  let auto_names = free_type_names env [] impl.is_head in
  let auto = auto_binders ~env auto_names impl.is_span in
  let bindings = List.map (fun (name, sym, _) -> (name, sym)) auto in
  let env = env_with_type_vars env bindings in
  let impl_implicits = List.map (fun (_, _, binder) -> binder) auto in
  let impl_head = resolve_type env impl.is_head in
  let trait_fields =
    match surface_trait_head impl.is_head with
    | None -> []
    | Some name -> (
        match lookup_types env name with
        | Some symbols -> (
            match dedup_symbols symbols with
            | [ sym ] -> env.field_symbols sym
            | _ -> [])
        | None -> [])
  in
  let members =
    List.map
      (fun (name, params, guard, body, span) ->
        let params, bindings = resolve_pats env params in
        let member_env =
          push_frame env
            (List.fold_left
               (fun frame (field_name, sym) -> add_binding frame field_name sym)
               empty_frame trait_fields)
        in
        let member_env = push_frame member_env (frame_of_bindings bindings) in
        let guard = Option.map (resolve_ctx member_env RTerm) guard in
        let body = resolve_ctx member_env RTerm body in
        (name, params, guard, body, span))
      impl.is_members
  in
  {
    Resolved_ast.impl_attrs = attrs;
    impl_implicits;
    impl_head;
    impl_members = members;
    impl_span = impl.is_span;
  }

let resolve_def_group m grp env =
  let span = grp.g_span in
  let defs = group_def_surfaces grp in
  let extern_surface =
    match grp.g_extern with
    | Some { skind = STop_extern { name; params; ty; target }; _ } ->
        Some (name, params, ty, target)
    | _ -> None
  in
  let sig_surface =
    match group_sig_ty grp with
    | Some ty -> Some ty
    | None -> (
        match (extern_surface, defs) with
        | Some (_, _, Some ty, _), _ -> Some ty
        | _, [ def ] -> def.ds_ty
        | _ -> None)
  in
  let enum_surface =
    match defs with
    | [ { ds_rhs = `Enum ctors; _ } ] -> Some ctors
    | _ -> None
  in
  let type_params =
    if is_upper_name grp.g_name && not (group_is_companion grp) then
      match defs with
      | [ def ] -> type_param_names def.ds_params
      | _ -> []
    else []
  in
  let param_bindings =
    List.map
      (fun name ->
        (name, Symbol.fresh ~module_path:env.current ~ns:Symbol.Ns_type_var name))
      type_params
  in
  let env_params = env_with_type_vars env param_bindings in
  let sig_names =
    match sig_surface with
    | None -> []
    | Some signature -> free_type_names env_params type_params signature
  in
  let enum_names =
    match enum_surface with
    | None -> []
    | Some ctors ->
        List.concat_map
          (fun (ctor : s_enum_ctor) ->
            let payload_names =
              List.concat_map
                (fun payload ->
                  free_type_names env_params type_params payload)
                (app_args [] ctor.shead)
            in
            let ret_names =
              match ctor.sret with
              | None -> []
              | Some ret -> free_type_names env_params type_params ret
            in
            payload_names @ ret_names)
          ctors
  in
  let auto_names = dedup_names (sig_names @ enum_names) in
  let auto = auto_binders ~env auto_names span in
  let auto_bindings = List.map (fun (name, sym, _) -> (name, sym)) auto in
  let env_auto = env_with_type_vars env_params auto_bindings in
  let auto_implicits = List.map (fun (_, _, binder) -> binder) auto in
  let sig_opt = Option.map (resolve_type env_auto) sig_surface in
  let rec named_implicits acc = function
    | { desc = RPi (binder, _, rest); _ } ->
        let name = binder.sym.Symbol.orig_name in
        let acc =
          if name <> "_" && binder.licit <> Licit_explicit then
            (name, binder.sym) :: acc
          else acc
        in
        named_implicits acc rest
    | _ -> acc
  in
  let body_env =
    match sig_opt with
    | None -> env_auto
    | Some signature ->
        env_with_type_vars env_auto (List.rev (named_implicits [] signature))
  in
  let trait_like =
    match sig_surface with
    | None -> false
    | Some signature -> surface_mentions_upper [ "Trait"; "Effect" ] signature
  in
  let type_param_pats =
    List.map
      (fun (_, sym) ->
        { Resolved_ast.pdesc = RPat_var sym; pspan = span })
      param_bindings
  in
  let sig_attrs =
    match grp.g_sig with Some item -> item.sattrs | None -> []
  in
  let def_attrs = List.concat_map (fun item -> item.sattrs) grp.g_defs in
  let extern_attrs =
    match grp.g_extern with Some item -> item.sattrs | None -> []
  in
  let combined_attrs = sig_attrs @ def_attrs @ extern_attrs in
  let companion_of =
    if group_is_companion grp then
      let prefix =
        match List.rev grp.g_qname with
        | _ :: rev_prefix -> List.rev rev_prefix
        | [] -> []
      in
      let owner = resolve_type_path_symbol env_auto prefix span in
      grp.g_companion_of <- Some owner;
      Some owner
    else None
  in
  let intrinsic_ids =
    match intrinsic_attr combined_attrs with
    | Some (id, _) -> Some id
    | None -> None
  in
  let kind =
    match extern_surface with
    | Some (_, _, _, target) -> RDef_extern target
    | None -> (
        match defs with
        | [] -> (
            match intrinsic_ids with
            | Some id -> RDef_intrinsic id
            | None ->
                Diagnostic.raise_error Diagnostic.Renamer span
                  (Printf.sprintf
                     "Declaration '%s' must have a defining equation, extern, or intrinsic"
                     grp.g_name))
        | _ when is_upper_name grp.g_name && not (group_is_companion grp) -> (
            let def = List.hd defs in
            match def.ds_rhs with
            | `Enum _ ->
                let ctors =
                  match Symbol.Map.find_opt grp.g_sym m.m_enums with
                  | Some ctors -> ctors
                  | None ->
                      Diagnostic.raise_error Diagnostic.Renamer span
                        "Missing enum constructor metadata"
                in
                RDef_let
                  ( type_param_pats,
                    RRhs_enum (List.map (resolve_enum_ctor env_auto) ctors) )
            | `Expr expr ->
                let rhs =
                  match type_decl_items expr with
                  | Some items ->
                      resolve_type_brace env_auto
                        ~type_sym:(Some grp.g_sym) ~trait_like expr.sspan items
                  | None -> resolve_type env_auto expr
                in
                RDef_let (type_param_pats, RRhs_expr rhs))
        | _ -> (
            match attr_named "state" combined_attrs with
            | Some _ -> (
                match defs with
                | [ def ] -> (
                    match def.ds_rhs with
                    | `Expr init ->
                        RDef_state (resolve_ctx body_env RTerm init)
                    | `Enum _ -> assert false)
                | _ -> assert false)
            | None -> (
                match attr_named "migrate" combined_attrs with
                | Some attr -> (
                    match (defs, attr.attr_args) with
                    | [ def ], [ target_surface ] -> (
                        let target = resolve_type env_auto target_surface in
                        let rec head_type_sym (e : r_expr) =
                          match e.Resolved_ast.desc with
                          | RVar sym -> Some sym
                          | RApp (fn, _) -> head_type_sym fn
                          | _ -> None
                        in
                        let target_ty =
                          match head_type_sym target with
                          | Some sym -> sym
                          | None ->
                              Diagnostic.raise_error Diagnostic.Renamer attr.attr_span
                                "Attribute '#[migrate]' expects a type name"
                        in
                        match def.ds_params with
                        | [ param_pat ] ->
                            let param_r, bindings =
                              resolve_pat body_env param_pat
                            in
                            let prev_param =
                              match param_r.pdesc with
                              | RPat_var sym -> sym
                              | _ ->
                                  Diagnostic.raise_error Diagnostic.Renamer
                                    param_pat.spspan
                                    "A migration parameter must be a variable"
                            in
                            let env =
                              push_frame body_env (frame_of_bindings bindings)
                            in
                            let body =
                              match def.ds_rhs with
                              | `Expr body -> resolve_ctx env RTerm body
                              | `Enum _ -> assert false
                            in
                            RDef_migrate { target_ty; prev_param; body }
                        | _ ->
                            Diagnostic.raise_error Diagnostic.Renamer attr.attr_span
                              "Attribute '#[migrate]' requires a unary function")
                    | _ ->
                        Diagnostic.raise_error Diagnostic.Renamer attr.attr_span
                          "Attribute '#[migrate]' requires a unary function")
                | None -> (
                    match defs with
                    | [ def ] -> (
                        match def.ds_rhs with
                        | `Enum _ -> assert false
                        | `Expr rhs -> (
                            let params_r, bindings =
                              resolve_pats body_env def.ds_params
                            in
                            let rhs_env =
                              push_frame body_env (frame_of_bindings bindings)
                            in
                            match def.ds_guard with
                            | None ->
                                let body = resolve_ctx rhs_env RTerm rhs in
                                RDef_let (params_r, RRhs_expr body)
                            | Some guard ->
                                let guard_r =
                                  resolve_ctx rhs_env RTerm guard
                                in
                                let body = resolve_ctx rhs_env RTerm rhs in
                                let arm =
                                  {
                                    Resolved_ast.pat_alts = [ params_r ];
                                    guard = Some guard_r;
                                    rhs = body;
                                    arm_span = def.ds_item.sspan;
                                  }
                                in
                                RDef_let ([], RRhs_clauses [ arm ])))
                    | many ->
                        let arms =
                          List.map
                            (fun def ->
                              let params_r, bindings =
                                resolve_pats body_env def.ds_params
                              in
                              let rhs_env =
                                push_frame body_env
                                  (frame_of_bindings bindings)
                              in
                              let guard =
                                Option.map (resolve_ctx rhs_env RTerm) def.ds_guard
                              in
                              let rhs =
                                match def.ds_rhs with
                                | `Expr e -> resolve_ctx rhs_env RTerm e
                                | `Enum _ -> assert false
                              in
                              {
                                Resolved_ast.pat_alts = [ params_r ];
                                guard;
                                rhs;
                                arm_span = def.ds_item.sspan;
                              })
                            many
                        in
                        RDef_let ([], RRhs_clauses arms)))))
  in
  {
    Resolved_ast.sym = grp.g_sym;
    companion_of;
    vis = grp.g_vis;
    attrs = resolve_attrs env_auto combined_attrs;
    auto_implicits;
    sig_opt;
    kind;
    span;
  }

(* ------------------------------------------------------------------ *)
(* Definition dependency graph                                        *)
(* ------------------------------------------------------------------ *)

let add_symbol acc sym =
  let acc = Symbol.Set.add sym acc in
  match sym.Symbol.ns with
  | Symbol.Ns_ctor owner -> Symbol.Set.add owner acc
  | _ -> acc

let rec collect_eff_row acc row =
  List.fold_left
    (fun acc -> function
      | REff_single e | REff_spread e -> collect_expr_symbols acc e)
    acc row

and collect_expr_symbols acc expr =
  match expr.Resolved_ast.desc with
  | RVar sym -> add_symbol acc sym
  | RUnqualified_ctor (_, candidates) ->
      List.fold_left add_symbol acc candidates
  | RLit _ | RHole _ | RBrace RBrace_empty -> acc
  | RTuple exprs -> List.fold_left collect_expr_symbols acc exprs
  | RBracket items ->
      List.fold_left
        (fun acc -> function
          | `Item e | `Spread e -> collect_expr_symbols acc e)
        acc items
  | REffRow row -> collect_eff_row acc row
  | RPi (binder, eff, body) ->
      let acc =
        Option.fold ~none:acc ~some:(collect_expr_symbols acc)
          binder.Resolved_ast.ty_opt
      in
      let acc =
        Option.fold ~none:acc ~some:(collect_eff_row acc) eff
      in
      collect_expr_symbols acc body
  | RLam (pats, body) ->
      collect_expr_symbols (List.fold_left collect_pat_symbols acc pats) body
  | RCodeQuote body | RSplice body -> collect_expr_symbols acc body
  | RApp (fn, arg) ->
      let acc = collect_expr_symbols acc fn in
      (match arg with
      | `Positional e | `TypeApp e -> collect_expr_symbols acc e
      | `Named fields ->
          List.fold_left
            (fun acc (_, e) -> collect_expr_symbols acc e)
            acc fields)
  | RDot (receiver, _) -> collect_expr_symbols acc receiver
  | RUnary (_, e) -> collect_expr_symbols acc e
  | RLet { pat; ty_opt; rhs; body; _ } ->
      let acc = collect_pat_symbols acc pat in
      let acc =
        Option.fold ~none:acc ~some:(collect_expr_symbols acc) ty_opt
      in
      collect_expr_symbols (collect_expr_symbols acc rhs) body
  | RLetOp { pat; and_ops; rhs; body; _ } ->
      let acc = collect_pat_symbols acc pat in
      let acc =
        List.fold_left
          (fun acc (_, pat, e) ->
            collect_expr_symbols (collect_pat_symbols acc pat) e)
          acc and_ops
      in
      collect_expr_symbols (collect_expr_symbols acc rhs) body
  | RSeq (a, b) ->
      collect_expr_symbols (collect_expr_symbols acc a) b
  | RIf (a, b, c) ->
      collect_expr_symbols
        (collect_expr_symbols (collect_expr_symbols acc a) b)
        c
  | RMatch (scrutinee, arms) ->
      let acc = collect_expr_symbols acc scrutinee in
      List.fold_left
        (fun acc arm ->
          let acc =
            List.fold_left
              (fun acc row ->
                List.fold_left collect_pat_symbols acc row)
              acc arm.Resolved_ast.pat_alts
          in
          let acc =
            Option.fold ~none:acc ~some:(collect_expr_symbols acc)
              arm.Resolved_ast.guard
          in
          collect_expr_symbols acc arm.rhs)
        acc arms
  | RHandle { ret_arm; ops } ->
      let acc =
        Option.fold ~none:acc
          ~some:(fun (pat, e) ->
            collect_expr_symbols (collect_pat_symbols acc pat) e)
          ret_arm
      in
      List.fold_left
        (fun acc op ->
          let acc = add_symbol acc op.Resolved_ast.eff_ctor in
          let acc =
            List.fold_left collect_pat_symbols acc op.Resolved_ast.params
          in
          let acc =
            collect_pat_symbols acc op.Resolved_ast.k_pat
          in
          collect_expr_symbols acc op.Resolved_ast.body)
        acc ops
  | RBrace (RBrace_type_decl { embeds; fields }) ->
      let acc = List.fold_left collect_expr_symbols acc embeds in
      List.fold_left
        (fun acc field ->
          let acc =
            List.fold_left
              (fun acc binder ->
                Option.fold ~none:acc ~some:(collect_expr_symbols acc)
                  binder.Resolved_ast.ty_opt)
              acc field.Resolved_ast.field_implicits
          in
          let acc =
            collect_expr_symbols acc field.Resolved_ast.field_ty
          in
          Option.fold ~none:acc ~some:(collect_expr_symbols acc)
            field.field_default)
        acc fields
  | RBrace (RBrace_record_lit { spreads; fields }) ->
      let acc = List.fold_left collect_expr_symbols acc spreads in
      List.fold_left
        (fun acc (_, e) -> collect_expr_symbols acc e)
        acc fields
  | RBrace (RBrace_record_upd { base; updates }) ->
      let acc = collect_expr_symbols acc base in
      List.fold_left
        (fun acc (_, e) -> collect_expr_symbols acc e)
        acc updates
  | RQuasiQuote { parts; _ } ->
      List.fold_left
        (fun acc ->
          function
          | `Splice e -> collect_expr_symbols acc e
          | `Text _ -> acc)
        acc parts
  | RAscribe (e, ty) ->
      collect_expr_symbols (collect_expr_symbols acc e) ty

and collect_pat_symbols acc pat =
  match pat.Resolved_ast.pdesc with
  | RPat_wild | RPat_var _ | RPat_lit _ -> acc
  | RPat_ctor (sym, pats) ->
      List.fold_left collect_pat_symbols (add_symbol acc sym) pats
  | RPat_unqualified_ctor (_, candidates, pats) ->
      let acc = List.fold_left add_symbol acc candidates in
      List.fold_left collect_pat_symbols acc pats
  | RPat_tuple pats -> List.fold_left collect_pat_symbols acc pats
  | RPat_slice { prefix; rest; suffix } ->
      let acc = List.fold_left collect_pat_symbols acc prefix in
      let acc =
        match rest with
        | `Bind p -> collect_pat_symbols acc p
        | `None | `Ignore -> acc
      in
      List.fold_left collect_pat_symbols acc suffix
  | RPat_cons (head, tail) ->
      collect_pat_symbols (collect_pat_symbols acc head) tail
  | RPat_record { fields; _ } ->
      List.fold_left
        (fun acc (_, p) -> collect_pat_symbols acc p)
        acc fields
  | RPat_ascribe (pat, ty) ->
      collect_expr_symbols (collect_pat_symbols acc pat) ty
  | RPat_or (left, right) ->
      collect_pat_symbols (collect_pat_symbols acc left) right
  | RPat_as (_, inner) -> collect_pat_symbols acc inner

let collect_def_symbols def =
  let set = Symbol.Set.empty in
  let set =
    Option.fold ~none:set ~some:(collect_expr_symbols set)
      def.Resolved_ast.sig_opt
  in
  let set =
    List.fold_left
      (fun set binder ->
        Option.fold ~none:set ~some:(collect_expr_symbols set)
          binder.Resolved_ast.ty_opt)
      set def.auto_implicits
  in
  let set =
    match def.Resolved_ast.companion_of with
    | Some sym -> add_symbol set sym
    | None -> set
  in
  let set =
    match def.kind with
    | RDef_let (params, _) ->
        List.fold_left collect_pat_symbols set params
    | _ -> set
  in
  match def.kind with
  | RDef_let (_, RRhs_expr e) -> collect_expr_symbols set e
  | RDef_let (_, RRhs_clauses arms) ->
      List.fold_left
        (fun set arm ->
          let set =
            List.fold_left
              (fun set row ->
                List.fold_left collect_pat_symbols set row)
              set arm.Resolved_ast.pat_alts
          in
          let set =
            Option.fold ~none:set ~some:(collect_expr_symbols set)
              arm.Resolved_ast.guard
          in
          collect_expr_symbols set arm.rhs)
        set arms
  | RDef_let (_, RRhs_enum ctors) ->
      List.fold_left
        (fun set ctor ->
          let set =
            match ctor.Resolved_ast.payload with
            | `Positional exprs ->
                List.fold_left collect_expr_symbols set exprs
            | `InlineRecord fields ->
                List.fold_left
                  (fun set field ->
                    let set =
                      collect_expr_symbols set field.Resolved_ast.field_ty
                    in
                    Option.fold ~none:set
                      ~some:(collect_expr_symbols set)
                      field.field_default)
                  set fields
          in
          Option.fold ~none:set
            ~some:(collect_expr_symbols set)
            ctor.ret_ty_opt)
        set ctors
  | RDef_intrinsic _ | RDef_extern _ -> set
  | RDef_state e -> collect_expr_symbols set e
  | RDef_migrate { target_ty; body; _ } ->
      collect_expr_symbols (add_symbol set target_ty) body

let build_dep_dag defs =
  let defined =
    List.fold_left
      (fun set def -> Symbol.Set.add def.Resolved_ast.sym set)
      Symbol.Set.empty defs
  in
  let bindings =
    List.map
      (fun def ->
        let deps = collect_def_symbols def in
        let deps = Symbol.Set.inter deps defined in
        (def.Resolved_ast.sym, deps))
      defs
  in
  Dep_dag.of_dependencies bindings

let resolve_module g m =
  let env = build_base_env g m in
  m.m_env <- Some env;
  let defs = List.map (fun grp -> resolve_def_group m grp env) m.m_groups in
  let impls = List.map (resolve_impl env) m.m_impls in
  let imports = List.map (fun path -> module_symbol g path) m.m_imported_all in
  let file_attrs = resolve_attrs env m.m_file.Surface_ast.file_attrs in
  let module_ =
    {
      Resolved_ast.module_path = m.m_path;
      file_attrs;
      imports;
      reexports = m.m_reexports;
      defs;
      impls;
      dep_dag = build_dep_dag defs;
    }
  in
  m.m_resolved <- Some module_;
  module_

(* ------------------------------------------------------------------ *)
(* Companion lookup metadata                                          *)
(* ------------------------------------------------------------------ *)

type companion = { companion_name : string; companion_sym : Symbol.t }

type lookup_meta = {
  lookup_lang : string -> Symbol.t option;
  lookup_lang_items : unit -> (string * Symbol.t) list;
  lookup_def_companions : Symbol.t -> companion list;
  lookup_imported_companions : caller:string list -> Symbol.t -> companion list;
  lookup_module_exports : string list -> string -> companion list;
}

let companion_of_export (entry : export) =
  match entry.e_kind with
  | E_value sym | E_type sym | E_ctor sym ->
      Some { companion_name = entry.e_name; companion_sym = sym }
  | E_module _ -> None

let export_pairs_of_map map =
  List.concat_map
    (fun (_, entries) -> List.filter_map companion_of_export entries)
    (SMap.bindings map)

let metadata_of_global g =
  let module_entries path name =
    match PMap.find_opt path !(g.g_modules) with
    | None -> []
    | Some m -> (
        match SMap.find_opt (norm_name name) m.m_exports with
        | None -> []
        | Some entries -> List.filter_map companion_of_export entries)
  in
  let module_exports path name = module_entries path name in
  let dotted_companions = Hashtbl.create 16 in
  PMap.iter
    (fun _ m ->
      match m.m_resolved with
      | None -> ()
      | Some modul ->
          List.iter
            (fun (d : Resolved_ast.resolved_def) ->
              match d.companion_of with
              | Some owner ->
                  let old =
                    Option.value
                      (Hashtbl.find_opt dotted_companions owner.Symbol.id)
                      ~default:[]
                  in
                  Hashtbl.replace dotted_companions owner.Symbol.id
                    ((d.sym.orig_name, d.sym) :: old)
              | None -> ())
            modul.defs)
    !(g.g_modules);
  let lookup_def_companions type_sym =
    let name = type_sym.Symbol.orig_name in
    let own_ctors =
      match Symbol.Map.find_opt type_sym !(g.g_enums) with
      | None -> []
      | Some ctors ->
          List.map
            (fun c -> { companion_name = c.c_name; companion_sym = c.c_sym })
            ctors
    in
    let own_fields =
      match Symbol.Map.find_opt type_sym !(g.g_fields) with
      | None -> []
      | Some fields ->
          List.map
            (fun f -> { companion_name = f.fi_name; companion_sym = f.fi_sym })
            fields
    in
    let own_extra =
      match Symbol.Map.find_opt type_sym !(g.g_companions) with
      | None -> []
      | Some entries ->
          List.map
            (fun (name, sym) -> { companion_name = name; companion_sym = sym })
            entries
    in
    let module_self =
      let path = type_sym.Symbol.module_path in
      match (List.rev path, PMap.find_opt path !(g.g_modules)) with
      | last :: _, Some m when last = name ->
          List.filter_map companion_of_export m.m_own_exports
      | _ -> []
    in
    let dotted =
      match Hashtbl.find_opt dotted_companions type_sym.Symbol.id with
      | None -> []
      | Some entries ->
          List.map
            (fun (name, sym) -> { companion_name = name; companion_sym = sym })
            (List.rev entries)
    in
    own_ctors @ own_fields @ own_extra @ module_self @ dotted
  in
  let lookup_imported_companions ~caller type_sym =
    let name = type_sym.Symbol.orig_name in
    match PMap.find_opt caller !(g.g_modules) with
    | None -> []
    | Some m ->
        List.concat_map
          (fun path ->
            match List.rev path with
            | last :: _ when last = name -> (
                match PMap.find_opt path !(g.g_modules) with
                | None -> []
                | Some imported -> export_pairs_of_map imported.m_exports)
            | _ -> [])
          m.m_imported_all
  in
  {
    lookup_lang = (fun name -> Hashtbl.find_opt g.lang_items name);
    lookup_lang_items =
      (fun () ->
        Hashtbl.fold (fun name sym acc -> (name, sym) :: acc) g.lang_items []);
    lookup_def_companions;
    lookup_imported_companions;
    lookup_module_exports = module_exports;
  }

let companion_candidates meta ~caller type_sym =
  meta.lookup_def_companions type_sym
  @ meta.lookup_imported_companions ~caller type_sym

(* ------------------------------------------------------------------ *)
(* Public entry points                                                *)
(* ------------------------------------------------------------------ *)

let scan_roles inputs =
  let prim = ref None and prelude = ref None in
  List.iter
    (fun (path, (_ : Surface_ast.file)) ->
      if path = [ "Core"; "Prim" ] then prim := Some path
      else if path = [ "Core"; "Prelude" ] then prelude := Some path)
    inputs;
  (!prim, !prelude)

let resolve_with_metadata ?(include_tests = false) inputs =
  let prim_path, prelude_path = scan_roles inputs in
  let g = make_global ~include_tests ~prim_path ~prelude_path in
  List.iter
    (fun (path, file) ->
      let span = file_span file in
      ignore (make_module g ~is_input:true path file span))
    inputs;
  let order = order_modules g in
  process_module_imports g order;
  let top_inputs =
    List.filter_map
      (fun path ->
        match PMap.find_opt path !(g.g_modules) with
        | Some m when m.m_is_input -> Some m
        | _ -> None)
      order
  in
  let modules = List.map (resolve_module g) top_inputs in
  (modules, metadata_of_global g)

let resolve ?(include_tests = false) inputs =
  fst (resolve_with_metadata ~include_tests inputs)

let resolve_modules ?(include_tests = false) inputs =
  resolve ~include_tests inputs
