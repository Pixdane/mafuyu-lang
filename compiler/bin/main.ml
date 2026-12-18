(* Mafuyu v2 command-line driver and Live Kernel compiler adapter. *)

module Rt = Mafuyu_runtime
module Cr = Core_ir

(* [Elaborate.check_modules] consults this variable to decide whether to run
   [Core_lint] inline.  This driver turns the built-in hook off and runs
   [Core_lint] itself (with a per-compilation opt-out only for synthetic REPL
   expressions, which intentionally elaborate effectful value bindings). *)
let external_skip_lint = Sys.getenv_opt "MAFUYU_SKIP_LINT" <> None
let () = Unix.putenv "MAFUYU_SKIP_LINT" "1"

(* ------------------------------------------------------------------ *)
(* Small path and string helpers                                       *)
(* ------------------------------------------------------------------ *)

let starts_with ~prefix s =
  let lp = String.length prefix in
  String.length s >= lp && String.sub s 0 lp = prefix

let ends_with ~suffix s =
  let ls = String.length suffix in
  String.length s >= ls
  && String.sub s (String.length s - ls) ls = suffix

let capitalize s =
  if s = "" then s
  else
    String.make 1 (Char.uppercase_ascii s.[0])
    ^ String.sub s 1 (String.length s - 1)

let read_file path = In_channel.with_open_bin path In_channel.input_all

let normalize_path path =
  let abs =
    if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path
    else path
  in
  if Sys.file_exists abs then
    try Unix.realpath abs with Unix.Unix_error _ -> abs
  else abs

let rec ancestors dir =
  let parent = Filename.dirname dir in
  if String.equal parent dir then [ dir ] else ancestors parent @ [ dir ]

let usage_text =
  String.concat "\n"
    [
      "Mafuyu v2 compiler";
      "";
      "Usage: mafuyu <command> [options] [files...]";
      "";
      "Commands:";
      "  fmt <file>                      Parse and pretty-print a source file";
      "  check [--stdlib <dir>] <file>...";
      "                                  Parse, resolve, elaborate and Core_lint";
      "  run [--stdlib <dir>] [--entry <name>] <file>...";
      "                                  Compile and execute on the Live VM";
      "  build [--stdlib <dir>] [--deny-todo] [-o <output>] <file>...";
      "                                  Build an OCaml 5 native executable";
      "  test [--stdlib <dir>] <file>... Elaborate and run all #[test] definitions";
      "  repl [--stdlib <dir>] [file...] Interactive Live Kernel REPL";
      "  live-server [--stdlib <dir>] [file...]";
      "                                  JSON-RPC 2.0 session server on stdio";
      "  help                            Show this help";
      "";
      "Options:";
      "  --stdlib <dir>                  Bootstrap stdlib directory ($MAFUYU_STDLIB)";
      "  --entry <name>                  Entry definition for run/build";
      "  -o, --output <path>             Output path for build";
      "  --deny-todo                     Reject todo placeholders in build";
    ]
  ^ "\n"

let print_usage () =
  print_string usage_text;
  flush stdout

let usage_error message =
  Printf.eprintf "mafuyu: %s\n%!" message;
  prerr_string usage_text;
  flush stderr;
  exit 2

(* ------------------------------------------------------------------ *)
(* Stdlib discovery and source units                                   *)
(* ------------------------------------------------------------------ *)

type source_unit = {
  su_file : string;
  su_path : string list;
  su_source : string;
}

let is_stdlib_dir dir =
  Sys.file_exists (Filename.concat (Filename.concat dir "Core") "Prim.mf")

let absolute_executable () =
  let exe = Sys.executable_name in
  if Filename.is_relative exe then Filename.concat (Sys.getcwd ()) exe else exe

let find_stdlib_dir explicit =
  match explicit with
  | Some dir ->
      if is_stdlib_dir dir then dir
      else failwith ("stdlib directory not found: " ^ dir)
  | None -> (
      let env = Sys.getenv_opt "MAFUYU_STDLIB" in
      match env with
      | Some dir when is_stdlib_dir dir -> dir
      | _ ->
          let roots =
            ancestors (Sys.getcwd ())
            @ ancestors (Filename.dirname (absolute_executable ()))
          in
          let candidates =
            "stdlib" :: List.map (fun root -> Filename.concat root "stdlib") roots
          in
          match List.find_opt is_stdlib_dir candidates with
          | Some dir -> dir
          | None ->
              failwith
                ("cannot locate stdlib (looked in "
                ^ String.concat ", " candidates
                ^ "); pass --stdlib <dir> or set MAFUYU_STDLIB"))

let rec walk_mf rel_parts dir acc =
  let entries =
    try Sys.readdir dir |> Array.to_list |> List.sort String.compare
    with Sys_error _ -> []
  in
  List.fold_left
    (fun acc entry ->
      let full = Filename.concat dir entry in
      if Sys.is_directory full then walk_mf (rel_parts @ [ entry ]) full acc
      else if ends_with ~suffix:".mf" entry then
        let stem = String.sub entry 0 (String.length entry - 3) in
        let parts = rel_parts @ [ stem ] in
        let path =
          List.concat_map (fun p -> String.split_on_char '.' p) parts
          |> List.filter (fun p -> p <> "")
        in
        { su_file = full; su_path = path; su_source = read_file full } :: acc
      else acc)
    acc entries

let load_stdlib_units dir =
  walk_mf [] dir []
  |> List.sort (fun a b -> String.compare (String.concat "." a.su_path) (String.concat "." b.su_path))

let module_path_of_file ~stdlib_root file =
  let abs = normalize_path file in
  let root = normalize_path stdlib_root in
  let cwd = normalize_path (Sys.getcwd ()) in
  let rel, preserve =
    if starts_with ~prefix:(root ^ "/") abs then
      (String.sub abs (String.length root + 1) (String.length abs - String.length root - 1), true)
    else if starts_with ~prefix:(cwd ^ "/") abs then
      (String.sub abs (String.length cwd + 1) (String.length abs - String.length cwd - 1), false)
    else (Filename.basename abs, false)
  in
  let rel =
    if ends_with ~suffix:".mf" rel then
      String.sub rel 0 (String.length rel - 3)
    else rel
  in
  let parts =
    String.split_on_char '/' rel
    |> List.concat_map (fun p -> String.split_on_char '.' p)
    |> List.filter (fun p -> p <> "" && p <> "." && p <> "..")
  in
  let parts = if preserve then parts else List.map capitalize parts in
  match parts with [] -> [ "Main" ] | ps -> ps

(* ------------------------------------------------------------------ *)
(* Symbol canonicalisation across recompilations                       *)
(* ------------------------------------------------------------------ *)

module Canon = struct
  open Cr

  type intern = {
    by_key : (string, Symbol.t) Hashtbl.t;
    occ : (string, int) Hashtbl.t;
    cur_map : (int, Symbol.t) Hashtbl.t;
  }

  let create () =
    {
      by_key = Hashtbl.create 256;
      occ = Hashtbl.create 128;
      cur_map = Hashtbl.create 256;
    }

  let begin_compile it =
    Hashtbl.clear it.occ;
    Hashtbl.clear it.cur_map

  let symbol_base (s : Symbol.t) =
    let ns_tag =
      match s.Symbol.ns with
      | Symbol.Ns_def -> "def"
      | Symbol.Ns_ctor parent ->
          "ctor:"
          ^ String.concat "." (parent.Symbol.module_path @ [ parent.Symbol.orig_name ])
      | Symbol.Ns_local | Symbol.Ns_type_var -> "local"
    in
    String.concat "|"
      [
        ns_tag;
        String.concat "." (s.Symbol.module_path @ [ s.Symbol.orig_name ]);
        string_of_int s.Symbol.hygiene_scope;
      ]

  let rec intern_sym (it : intern) (s : Symbol.t) : Symbol.t =
    match s.Symbol.ns with
    | Symbol.Ns_local | Symbol.Ns_type_var -> s
    | Symbol.Ns_def | Symbol.Ns_ctor _ -> (
        match Hashtbl.find_opt it.cur_map s.Symbol.id with
        | Some canonical -> canonical
        | None ->
            let ns =
              match s.Symbol.ns with
              | Symbol.Ns_ctor parent -> Symbol.Ns_ctor (intern_sym it parent)
              | other -> other
            in
            let base = symbol_base s in
            let occ =
              match Hashtbl.find_opt it.occ base with
              | Some n -> n
              | None -> 0
            in
            Hashtbl.replace it.occ base (occ + 1);
            let key = base ^ "#" ^ string_of_int occ in
            let canonical =
              match Hashtbl.find_opt it.by_key key with
              | Some c -> c
              | None ->
                  let c =
                    Symbol.fresh
                      ~hygiene_scope:s.Symbol.hygiene_scope
                      ~module_path:s.Symbol.module_path ~ns
                      s.Symbol.orig_name
                  in
                  Hashtbl.replace it.by_key key c;
                  c
            in
            Hashtbl.replace it.cur_map s.Symbol.id canonical;
            canonical)

  let rec tm (it : intern) (t : tm) : tm =
    match t with
    | CVar s -> CVar (intern_sym it s)
    | CGlobal (s, lvls) -> CGlobal (intern_sym it s, List.map (level it) lvls)
    | CSort s -> CSort (sort it s)
    | CEffRow r -> CEffRow (row it r)
    | CLit l -> CLit l
    | CPi (b, eff, ret) -> CPi (binder it b, row it eff, tm it ret)
    | CLam (b, body) -> CLam (binder it b, tm it body)
    | CApp (f, q, a) -> CApp (tm it f, q, tm it a)
    | CLet { var; qty; ty; rhs; body } ->
        CLet
          {
            var = intern_sym it var;
            qty;
            ty = tm it ty;
            rhs = tm it rhs;
            body = tm it body;
          }
    | CLetRec (binds, body) ->
        CLetRec
          ( List.map
              (fun (v, ty, rhs) ->
                (intern_sym it v, tm it ty, tm it rhs))
              binds,
            tm it body )
    | CJoin { label; params; join_ty; join_eff; join_body; rest } ->
        CJoin
          {
            label = intern_sym it label;
            params =
              List.map
                (fun (v, q, ty) -> (intern_sym it v, q, tm it ty))
                params;
            join_ty = tm it join_ty;
            join_eff = row it join_eff;
            join_body = tm it join_body;
            rest = tm it rest;
          }
    | CJump (label, args) ->
        CJump (intern_sym it label, List.map (tm it) args)
    | CTupleTy ts -> CTupleTy (List.map (tm it) ts)
    | CTuple ts -> CTuple (List.map (tm it) ts)
    | CTupleProj (t, idx) -> CTupleProj (tm it t, idx)
    | CTyCon (s, lvls, args) ->
        CTyCon
          (intern_sym it s, List.map (level it) lvls, List.map (tm it) args)
    | CDataCon (s, indices, payload) ->
        CDataCon
          (intern_sym it s, List.map (tm it) indices, List.map (tm it) payload)
    | CStruct (s, indices, fields) ->
        CStruct
          (intern_sym it s, List.map (tm it) indices, List.map (tm it) fields)
    | CProj { target; struct_sym; field_idx } ->
        CProj
          {
            target = tm it target;
            struct_sym = intern_sym it struct_sym;
            field_idx;
          }
    | CMatch { scrut; scrut_ty; motive; branches; impossible_ctors } ->
        CMatch
          {
            scrut = tm it scrut;
            scrut_ty = tm it scrut_ty;
            motive = tm it motive;
            branches =
              List.map
                (fun (br : c_branch) ->
                  {
                    ctor_sym = intern_sym it br.ctor_sym;
                    bound_vars =
                      List.map
                        (fun (v, q, ty) -> (intern_sym it v, q, tm it ty))
                        br.bound_vars;
                    rhs = tm it br.rhs;
                  })
                branches;
            impossible_ctors =
              List.map
                (fun (s, w) -> (intern_sym it s, w))
                impossible_ctors;
          }
    | CMatchLit { scrut; ty; cases; default } ->
        CMatchLit
          {
            scrut = tm it scrut;
            ty = tm it ty;
            cases = List.map (fun (l, rhs) -> (l, tm it rhs)) cases;
            default = tm it default;
          }
    | CPerform { eff_sym; eff_args; op_idx; args } ->
        CPerform
          {
            eff_sym = intern_sym it eff_sym;
            eff_args = List.map (tm it) eff_args;
            op_idx;
            args = List.map (tm it) args;
          }
    | CHandle { handlers; body; body_ty; ans_ty; ret_var; ret_body } ->
        CHandle
          {
            handlers = List.map (handler it) handlers;
            body = tm it body;
            body_ty = tm it body_ty;
            ans_ty = tm it ans_ty;
            ret_var = intern_sym it ret_var;
            ret_body = tm it ret_body;
          }
    | CMask { skip; eff_sym; eff_args; body } ->
        CMask
          {
            skip;
            eff_sym = intern_sym it eff_sym;
            eff_args = List.map (tm it) eff_args;
            body = tm it body;
          }
    | CIntrinsic (id, lvls, args) ->
        CIntrinsic (id, List.map (level it) lvls, List.map (tm it) args)

  and handler it (h : c_eff_handler) : c_eff_handler =
    {
      tier = h.tier;
      eff_sym = intern_sym it h.eff_sym;
      eff_args = List.map (tm it) h.eff_args;
      ops =
        List.map
          (fun (op : c_handler_op) ->
            {
              op_idx = op.op_idx;
              params =
                List.map (fun (v, ty) -> (intern_sym it v, tm it ty)) op.params;
              k_mode =
                (match op.k_mode with
                | KUnused -> KUnused
                | KTail (v, ty) -> KTail (intern_sym it v, tm it ty)
                | KScoped (v, ty) -> KScoped (intern_sym it v, tm it ty)
                | KDetached (v, ty) -> KDetached (intern_sym it v, tm it ty));
              body = tm it op.body;
            })
          h.ops;
    }

  and level it = function
    | LConst n -> LConst n
    | LVar s -> LVar (intern_sym it s)
    | LSucc l -> LSucc (level it l)
    | LMax (a, b) -> LMax (level it a, level it b)

  and sort it = function
    | SType l -> SType (level it l)
    | STrait l -> STrait (level it l)
    | SEffect -> SEffect
    | SEffects -> SEffects
    | SLevel -> SLevel

  and row it (r : eff_row) : eff_row =
    {
      eff_items = List.map (tm it) r.eff_items;
      eff_tail = Option.map (intern_sym it) r.eff_tail;
    }

  and binder it (b : binder) : binder =
    {
      var = intern_sym it b.var;
      qty = b.qty;
      info = b.info;
      ty = tm it b.ty;
    }

  and field_decl it (f : field) : field =
    {
      field_name = f.field_name;
      field_sym = Option.map (intern_sym it) f.field_sym;
      field_binder = binder it f.field_binder;
      field_default = Option.map (tm it) f.field_default;
    }

  and constructor it (c : constructor) : constructor =
    {
      ctor_sym = intern_sym it c.ctor_sym;
      ctor_implicits = List.map (binder it) c.ctor_implicits;
      ctor_args = List.map (binder it) c.ctor_args;
      ctor_record = Option.map (List.map (field_decl it)) c.ctor_record;
      ctor_ret = tm it c.ctor_ret;
    }

  let nominal it (n : nominal) : nominal =
    {
      nominal_sym = intern_sym it n.nominal_sym;
      nominal_params = List.map (binder it) n.nominal_params;
      nominal_sort = sort it n.nominal_sort;
      nominal_kind =
        (match n.nominal_kind with
        | Abstract -> Abstract
        | Enum cs -> Enum (List.map (constructor it) cs)
        | Struct fs -> Struct (List.map (field_decl it) fs)
        | Trait fs -> Trait (List.map (field_decl it) fs)
        | Effect ops ->
            Effect
              (List.map
                 (fun (op : operation) ->
                   { op_sym = intern_sym it op.op_sym; op_ty = tm it op.op_ty })
                 ops));
      nominal_opaque = n.nominal_opaque;
      nominal_span = n.nominal_span;
    }

  let definition it (d : definition) : definition =
    {
      def_sym = intern_sym it d.def_sym;
      def_ty = tm it d.def_ty;
      def_body = Option.map (tm it) d.def_body;
      def_eff = row it d.def_eff;
      def_transparent = d.def_transparent;
      def_is_value = d.def_is_value;
      def_intrinsic = d.def_intrinsic;
      def_span = d.def_span;
    }

  let module_ it (m : Cr.modul) : Cr.modul =
    {
      module_path = m.Cr.module_path;
      defs = List.map (definition it) m.Cr.defs;
      nominals = List.map (nominal it) m.Cr.nominals;
    }
end

(* ------------------------------------------------------------------ *)
(* Erasure-quantity normalization for lowering                         *)
(* ------------------------------------------------------------------ *)

(* The elaborator keeps nominal declaration parameters as runtime binders
   (QOmega) because they are elaborated from ordinary arrow signatures such
   as [Eq : Type -> Trait].  In the kernel representation every nominal
   parameter is a compile-time index, and trait/effect method wrappers reuse
   the same binder variables.  Before lowering we normalize those binders
   (and the applications that instantiate them) to [QZero] so [Erase] drops
   all type-level arguments rather than handing them to the runtime. *)

module Normalize = struct
  open Cr

  let rec is_type_level_ty env tm =
    match Nbe.whnf env tm with
    | CSort _ -> true
    | CPi (_, _, ret) -> is_type_level_ty env ret
    | CTyCon (s, _, _) -> (
        match Core_env.intrinsic env Intrinsic_id.Ty_region with
        | Some region -> Symbol.equal s region
        | None -> false)
    | _ -> false

  let qty_of env nominal_syms var qty ty =
    if qty = QZero || Symbol.Set.mem var nominal_syms
       || is_type_level_ty env ty
    then QZero
    else qty

  let rec head_is_type_level zero_vars = function
    | CVar v -> Symbol.Set.mem v zero_vars
    | CApp (f, _, _) -> head_is_type_level zero_vars f
    | _ -> false

  let is_erased_term zero_vars (t : tm) =
    match t with
    | CSort _ | CEffRow _ | CPi _ | CTupleTy _ | CTyCon _ -> true
    | CVar v -> Symbol.Set.mem v zero_vars
    | CApp _ -> head_is_type_level zero_vars t
    | _ -> false

  let rec normalize_binder env nominal_syms zero_vars (b : binder) : binder =
    ignore zero_vars;
    let ty = tm env nominal_syms Symbol.Set.empty b.ty in
    let qty = qty_of env nominal_syms b.var b.qty ty in
    { b with qty; ty }

  and level (l : level) : level = l

  and row env nominal_syms zero_vars (r : eff_row) : eff_row =
    ignore zero_vars;
    {
      eff_items = List.map (tm env nominal_syms Symbol.Set.empty) r.eff_items;
      eff_tail = r.eff_tail;
    }

  and tm env nominal_syms zero_vars (t : tm) : tm =
    match t with
    | CVar _ -> t
    | CGlobal _ -> t
    | CSort _ -> t
    | CLit _ -> t
    | CEffRow r -> CEffRow (row env nominal_syms zero_vars r)
    | CPi (b, eff, ret) ->
        let b = normalize_binder env nominal_syms zero_vars b in
        let zero' =
          if b.qty = QZero then Symbol.Set.add b.var zero_vars else zero_vars
        in
        CPi (b, row env nominal_syms zero_vars eff, tm env nominal_syms zero' ret)
    | CLam (b, body) ->
        let b = normalize_binder env nominal_syms zero_vars b in
        let zero' =
          if b.qty = QZero then Symbol.Set.add b.var zero_vars else zero_vars
        in
        CLam (b, tm env nominal_syms zero' body)
    | CApp (f, q, a) ->
        let f = tm env nominal_syms zero_vars f in
        let a = tm env nominal_syms zero_vars a in
        let q =
          if q = QOmega && is_erased_term zero_vars a then QZero else q
        in
        CApp (f, q, a)
    | CLet { var; qty; ty; rhs; body } ->
        let ty = tm env nominal_syms zero_vars ty in
        let qty = qty_of env nominal_syms var qty ty in
        let rhs = tm env nominal_syms zero_vars rhs in
        let zero' =
          if qty = QZero then Symbol.Set.add var zero_vars else zero_vars
        in
        CLet
          {
            var;
            qty;
            ty;
            rhs;
            body = tm env nominal_syms zero' body;
          }
    | CLetRec (binds, body) ->
        let binds =
          List.map
            (fun (v, ty, rhs) ->
              ( v,
                tm env nominal_syms zero_vars ty,
                tm env nominal_syms zero_vars rhs ))
            binds
        in
        CLetRec (binds, tm env nominal_syms zero_vars body)
    | CJoin { label; params; join_ty; join_eff; join_body; rest } ->
        let params, zero' =
          List.fold_right
            (fun (v, q, ty) (acc, zero) ->
              let ty = tm env nominal_syms zero_vars ty in
              let q = qty_of env nominal_syms v q ty in
              let zero =
                if q = QZero then Symbol.Set.add v zero else zero
              in
              ((v, q, ty) :: acc, zero))
            params ([], zero_vars)
        in
        CJoin
          {
            label;
            params;
            join_ty = tm env nominal_syms zero_vars join_ty;
            join_eff = row env nominal_syms zero_vars join_eff;
            join_body = tm env nominal_syms zero' join_body;
            rest = tm env nominal_syms zero_vars rest;
          }
    | CJump (label, args) ->
        CJump (label, List.map (tm env nominal_syms zero_vars) args)
    | CTupleTy ts -> CTupleTy (List.map (tm env nominal_syms zero_vars) ts)
    | CTuple ts -> CTuple (List.map (tm env nominal_syms zero_vars) ts)
    | CTupleProj (t, idx) -> CTupleProj (tm env nominal_syms zero_vars t, idx)
    | CTyCon (s, lvls, args) ->
        CTyCon
          (s, List.map level lvls, List.map (tm env nominal_syms zero_vars) args)
    | CDataCon (s, indices, payload) ->
        CDataCon
          ( s,
            List.map (tm env nominal_syms zero_vars) indices,
            List.map (tm env nominal_syms zero_vars) payload )
    | CStruct (s, indices, fields) ->
        CStruct
          ( s,
            List.map (tm env nominal_syms zero_vars) indices,
            List.map (tm env nominal_syms zero_vars) fields )
    | CProj { target; struct_sym; field_idx } ->
        CProj
          {
            target = tm env nominal_syms zero_vars target;
            struct_sym;
            field_idx;
          }
    | CMatch { scrut; scrut_ty; motive; branches; impossible_ctors } ->
        let branches =
          List.map
            (fun (br : c_branch) ->
              let bound_vars, zero' =
                List.fold_right
                  (fun (v, q, ty) (acc, zero) ->
                    let ty = tm env nominal_syms zero_vars ty in
                    let q = qty_of env nominal_syms v q ty in
                    let zero =
                      if q = QZero then Symbol.Set.add v zero else zero
                    in
                    ((v, q, ty) :: acc, zero))
                  br.bound_vars ([], zero_vars)
              in
              {
                ctor_sym = br.ctor_sym;
                bound_vars;
                rhs = tm env nominal_syms zero' br.rhs;
              })
            branches
        in
        CMatch
          {
            scrut = tm env nominal_syms zero_vars scrut;
            scrut_ty = tm env nominal_syms zero_vars scrut_ty;
            motive = tm env nominal_syms zero_vars motive;
            branches;
            impossible_ctors;
          }
    | CMatchLit { scrut; ty; cases; default } ->
        CMatchLit
          {
            scrut = tm env nominal_syms zero_vars scrut;
            ty = tm env nominal_syms zero_vars ty;
            cases =
              List.map
                (fun (l, rhs) -> (l, tm env nominal_syms zero_vars rhs))
                cases;
            default = tm env nominal_syms zero_vars default;
          }
    | CPerform { eff_sym; eff_args; op_idx; args } ->
        CPerform
          {
            eff_sym;
            eff_args = List.map (tm env nominal_syms zero_vars) eff_args;
            op_idx;
            args = List.map (tm env nominal_syms zero_vars) args;
          }
    | CHandle { handlers; body; body_ty; ans_ty; ret_var; ret_body } ->
        CHandle
          {
            handlers = List.map (handler env nominal_syms zero_vars) handlers;
            body = tm env nominal_syms zero_vars body;
            body_ty = tm env nominal_syms zero_vars body_ty;
            ans_ty = tm env nominal_syms zero_vars ans_ty;
            ret_var;
            ret_body = tm env nominal_syms zero_vars ret_body;
          }
    | CMask { skip; eff_sym; eff_args; body } ->
        CMask
          {
            skip;
            eff_sym;
            eff_args = List.map (tm env nominal_syms zero_vars) eff_args;
            body = tm env nominal_syms zero_vars body;
          }
    | CIntrinsic (id, lvls, args) ->
        CIntrinsic
          ( id,
            List.map level lvls,
            List.map (tm env nominal_syms zero_vars) args )

  and handler env nominal_syms zero_vars (h : c_eff_handler) : c_eff_handler =
    {
      tier = h.tier;
      eff_sym = h.eff_sym;
      eff_args = List.map (tm env nominal_syms zero_vars) h.eff_args;
      ops =
        List.map
          (fun (op : c_handler_op) ->
            let params =
              List.map
                (fun (v, ty) -> (v, tm env nominal_syms zero_vars ty))
                op.params
            in
            let k_mode =
              match op.k_mode with
              | KUnused -> KUnused
              | KTail (v, ty) ->
                  KTail (v, tm env nominal_syms zero_vars ty)
              | KScoped (v, ty) ->
                  KScoped (v, tm env nominal_syms zero_vars ty)
              | KDetached (v, ty) ->
                  KDetached (v, tm env nominal_syms zero_vars ty)
            in
            {
              op_idx = op.op_idx;
              params;
              k_mode;
              body = tm env nominal_syms zero_vars op.body;
            })
          h.ops;
    }

  let field env nominal_syms zero_vars (f : field) : field =
    {
      field_name = f.field_name;
      field_sym = f.field_sym;
      field_binder = normalize_binder env nominal_syms zero_vars f.field_binder;
      field_default = Option.map (tm env nominal_syms zero_vars) f.field_default;
    }

  let fields_with_zero env nominal_syms zero_vars fs =
    List.map (field env nominal_syms zero_vars) fs

  let constructor env nominal_syms zero_vars (c : constructor) : constructor =
    let implicits =
      List.map (normalize_binder env nominal_syms zero_vars) c.ctor_implicits
    in
    let zero' =
      List.fold_left
        (fun zero (b : binder) ->
          if b.qty = QZero then Symbol.Set.add b.var zero else zero)
        zero_vars implicits
    in
    let args = List.map (normalize_binder env nominal_syms zero') c.ctor_args in
    {
      ctor_sym = c.ctor_sym;
      ctor_implicits = implicits;
      ctor_args = args;
      ctor_record = Option.map (List.map (field env nominal_syms zero')) c.ctor_record;
      ctor_ret = tm env nominal_syms zero' c.ctor_ret;
    }

  let operation env nominal_syms zero_vars (op : operation) : operation =
    { op_sym = op.op_sym; op_ty = tm env nominal_syms zero_vars op.op_ty }

  let nominal env nominal_syms zero_vars (n : nominal) : nominal =
    let nominal_params =
      List.map
        (fun (b : binder) ->
          let ty = tm env nominal_syms zero_vars b.ty in
          { b with qty = QZero; ty })
        n.nominal_params
    in
    let zero' =
      List.fold_left
        (fun zero (b : binder) -> Symbol.Set.add b.var zero)
        zero_vars nominal_params
    in
    {
      nominal_sym = n.nominal_sym;
      nominal_params;
      nominal_sort = n.nominal_sort;
      nominal_kind =
        (match n.nominal_kind with
        | Abstract -> Abstract
        | Enum cs -> Enum (List.map (constructor env nominal_syms zero') cs)
        | Struct fs -> Struct (fields_with_zero env nominal_syms zero' fs)
        | Trait fs -> Trait (fields_with_zero env nominal_syms zero' fs)
        | Effect ops -> Effect (List.map (operation env nominal_syms zero') ops));
      nominal_opaque = n.nominal_opaque;
      nominal_span = n.nominal_span;
    }

  let definition env nominal_syms (d : definition) : definition =
    {
      def_sym = d.def_sym;
      def_ty = tm env nominal_syms Symbol.Set.empty d.def_ty;
      def_body = Option.map (tm env nominal_syms Symbol.Set.empty) d.def_body;
      def_eff = row env nominal_syms Symbol.Set.empty d.def_eff;
      def_transparent = d.def_transparent;
      def_is_value = d.def_is_value;
      def_intrinsic = d.def_intrinsic;
      def_span = d.def_span;
    }

  let module_ env nominal_syms (m : Cr.modul) : Cr.modul =
    {
      module_path = m.module_path;
      defs = List.map (definition env nominal_syms) m.defs;
      nominals = List.map (nominal env nominal_syms Symbol.Set.empty) m.nominals;
    }

  let nominal_param_symbols (modules : Cr.modul list) : Symbol.Set.t =
    List.fold_left
      (fun acc (m : Cr.modul) ->
        List.fold_left
          (fun acc (n : Cr.nominal) ->
            List.fold_left
              (fun acc (b : Cr.binder) -> Symbol.Set.add b.var acc)
              acc n.nominal_params)
          acc m.nominals)
      Symbol.Set.empty modules
end

(* ------------------------------------------------------------------ *)
(* Session: stdlib + user modules + REPL definitions                   *)
(* ------------------------------------------------------------------ *)

type compiled_module = {
  cm_core : Cr.modul;
  cm_anf : Anf_ir.modul;
  cm_env : Core_env.t;
}

type bundle = {
  b_modules : compiled_module list;
  b_tests : (string list * string) list;
}

type session = {
  stdlib_root : string;
  mutable stdlib_units : source_unit list;
  mutable user_units : source_unit list;
  mutable repl_defs : (string * string) list;
  interner : Canon.intern;
  mutable cache : (string * bundle) option;
}

let repl_module_path = [ "MafuyuRepl" ]
let repl_file = "<repl>"

let repl_imports sess =
  sess.user_units
  |> List.filter (fun u -> u.su_path <> repl_module_path)
  |> List.map (fun u ->
         "import " ^ String.concat "." u.su_path)
  |> String.concat "\n"

let repl_source sess defs =
  let imports = repl_imports sess in
  let body = String.concat "\n" (List.map snd defs) in
  imports ^ (if imports = "" || body = "" then "" else "\n") ^ body
  ^ if body = "" then "" else "\n"

let repl_unit sess defs =
  {
    su_file = repl_file;
    su_path = repl_module_path;
    su_source = repl_source sess defs;
  }

let current_units sess =
  let base = sess.stdlib_units @ sess.user_units in
  if sess.repl_defs = [] then base else base @ [ repl_unit sess sess.repl_defs ]

let create_session stdlib_root =
  {
    stdlib_root;
    stdlib_units = load_stdlib_units stdlib_root;
    user_units = [];
    repl_defs = [];
    interner = Canon.create ();
    cache = None;
  }

let units_fingerprint ~include_tests units =
  let buf = Buffer.create 4096 in
  List.iter
    (fun u ->
      Buffer.add_string buf u.su_file;
      Buffer.add_char buf '\000';
      Buffer.add_string buf (String.concat "." u.su_path);
      Buffer.add_char buf '\000';
      Buffer.add_string buf u.su_source;
      Buffer.add_char buf '\000')
    units;
  Digest.to_hex (Digest.string (Buffer.contents buf))
  ^ if include_tests then "|tests" else "|notests"

type elaborated_module = {
  em_core : Cr.modul;
  em_prior_env : Core_env.t;
}

type elaborated_bundle = {
  eb_modules : elaborated_module list;
  eb_tests : (string list * string) list;
  eb_lang : Lang_item.t -> Symbol.t option;
}

let elaborate_bundle ?(skip_lint = false) ~include_tests sess units =
  Canon.begin_compile sess.interner;
  let inputs =
    List.map
      (fun u ->
        (u.su_path, Frontend.parse ~filename:u.su_file u.su_source))
      units
  in
  let resolved, metadata = Renamer.resolve_with_metadata ~include_tests inputs in
  let tests =
    List.concat_map
      (fun (m : Resolved_ast.modul) ->
        List.filter_map
          (fun (d : Resolved_ast.resolved_def) ->
            if
              List.exists
                (fun (a : Resolved_ast.r_attr) -> a.r_attr_name = "test")
                d.attrs
            then Some (m.module_path, d.sym.orig_name)
            else None)
          m.defs)
      resolved
  in
  let checked = Elaborate.check_modules metadata resolved in
  let checked = List.map (Canon.module_ sess.interner) checked in
  let lang_entries =
    metadata.lookup_lang_items ()
    |> List.map (fun (name, sym) -> (name, Canon.intern_sym sess.interner sym))
  in
  let lang_hook (item : Lang_item.t) =
    List.assoc_opt (Lang_item.to_string item) lang_entries
  in
  let rec add_env prior acc = function
    | [] -> List.rev acc
    | (m : Cr.modul) :: rest ->
        let env_cur = Core_env.add_module prior m in
        let entry = { em_core = m; em_prior_env = prior } in
        add_env env_cur (entry :: acc) rest
  in
  let modules = add_env (Core_env.empty ~lang:lang_hook []) [] checked in
  if not (skip_lint || external_skip_lint) then
    List.iter
      (fun (em : elaborated_module) ->
        Core_lint.check_module em.em_prior_env em.em_core)
      modules;
  { eb_modules = modules; eb_tests = tests; eb_lang = lang_hook }

let cached_bundle ?(skip_lint = false) ~include_tests sess units =
  let key =
    units_fingerprint ~include_tests units ^ if skip_lint then "|skiplint" else ""
  in
  match sess.cache with
  | Some (cached_key, bundle) when String.equal cached_key key -> bundle
  | _ ->
      let eb = elaborate_bundle ~skip_lint ~include_tests sess units in
      let raw_modules =
        List.map (fun (em : elaborated_module) -> em.em_core) eb.eb_modules
      in
      let nominal_syms = Normalize.nominal_param_symbols raw_modules in
      let rec lower prior acc = function
        | [] -> List.rev acc
        | (em : elaborated_module) :: rest ->
            let temp_env = Core_env.add_module prior em.em_core in
            let core = Normalize.module_ temp_env nominal_syms em.em_core in
            let env_cur = Core_env.add_module prior core in
            let anf = Lower_anf.lower_module env_cur core in
            let cm = { cm_core = core; cm_anf = anf; cm_env = env_cur } in
            lower env_cur (cm :: acc) rest
      in
      let modules =
        lower (Core_env.empty ~lang:eb.eb_lang []) [] eb.eb_modules
      in
      let bundle = { b_modules = modules; b_tests = eb.eb_tests } in
      sess.cache <- Some (key, bundle);
      bundle

let find_compiled bundle path =
  List.find_opt
    (fun cm -> cm.cm_core.Cr.module_path = path)
    bundle.b_modules

let find_compiled_exn bundle path =
  match find_compiled bundle path with
  | Some cm -> cm
  | None ->
      Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
        ("module not found in compilation: " ^ String.concat "." path)

let apply_overlay ~matches units ov_file ov_path ov_source =
  if List.exists matches units then
    List.map
      (fun u -> if matches u then { u with su_source = ov_source } else u)
      units
  else
    units
    @ [ { su_file = ov_file; su_path = ov_path; su_source = ov_source } ]

let persist_source sess ~file ~path ~source =
  let normalized = normalize_path file in
  let file_matches u =
    String.equal u.su_file file || String.equal (normalize_path u.su_file) normalized
  in
  let replaced = ref false in
  let update units =
    List.map
      (fun u ->
        if file_matches u then begin
          replaced := true;
          { u with su_source = source }
        end
        else u)
      units
  in
  sess.stdlib_units <- update sess.stdlib_units;
  sess.user_units <- update sess.user_units;
  if not !replaced then
    sess.user_units <-
      sess.user_units @ [ { su_file = file; su_path = path; su_source = source } ]

let find_unit_for_file sess file =
  let normalized = normalize_path file in
  let match_unit u =
    String.equal u.su_file file || String.equal (normalize_path u.su_file) normalized
  in
  match
    List.find_opt match_unit sess.stdlib_units
  with
  | Some _ as found -> found
  | None -> List.find_opt match_unit sess.user_units

let upsert_assoc key value pairs =
  if List.mem_assoc key pairs then
    List.map
      (fun (k, v) -> if String.equal k key then (k, value) else (k, v))
      pairs
  else pairs @ [ (key, value) ]

let strip_let_prefix s =
  let t = String.trim s in
  if starts_with ~prefix:"let rec " t then
    String.trim (String.sub t 8 (String.length t - 8))
  else if starts_with ~prefix:"let " t then
    String.trim (String.sub t 4 (String.length t - 4))
  else t

(* ------------------------------------------------------------------ *)
(* Extracting lowered definitions, modules, expressions                *)
(* ------------------------------------------------------------------ *)

let core_def_table cm =
  let tbl = Hashtbl.create 64 in
  List.iter
    (fun (d : Cr.definition) -> Hashtbl.replace tbl d.def_sym.Symbol.id d)
    cm.cm_core.Cr.defs;
  tbl

let row_has_div env (row : Cr.eff_row) =
  match Core_env.intrinsic env Intrinsic_id.Eff_div with
  | None -> false
  | Some div ->
      List.exists
        (function
          | Cr.CTyCon (s, _, _) -> Symbol.equal s div
          | _ -> false)
        row.Cr.eff_items

let declared_total env (d : Cr.definition) =
  match Nbe.whnf env d.Cr.def_ty with
  | Cr.CPi (_, eff, _) -> not (row_has_div env eff)
  | _ -> true

let state_inner_type env (header : Cr.definition) =
  match Core_env.intrinsic env Intrinsic_id.Ty_state_slot with
  | None -> None
  | Some slot_sym -> (
      match Nbe.whnf env header.Cr.def_ty with
      | Cr.CTyCon (s, _, [ inner ]) when Symbol.equal s slot_sym -> Some inner
      | _ -> None)

let lowered_states_of_cm cm =
  let defs = core_def_table cm in
  List.filter_map
    (fun ((sym, abi, init) : Anf_ir.anf_state_decl) ->
      let header = Hashtbl.find_opt defs sym.Symbol.id in
      let ty_opt =
        match header with
        | Some h -> state_inner_type cm.cm_env h
        | None -> None
      in
      let type_repr =
        Option.map
          (fun ty ->
            try State_store.repr_of_type cm.cm_env ty with _ -> "")
          ty_opt
      in
      Some
        {
          Live_kernel.ls_sym = sym;
          ls_type = ty_opt;
          ls_type_repr = type_repr;
          ls_abi_hash = abi;
          ls_init = init;
        })
    cm.cm_anf.Anf_ir.states

let lowered_defs_of_cm cm =
  let defs = core_def_table cm in
  let funs =
    List.filter_map
      (fun (decl : Anf_ir.anf_fun_decl) ->
        let core_opt = Hashtbl.find_opt defs decl.Anf_ir.sym.Symbol.id in
        let ld =
          Live_kernel.lowered_def_of_decl ?core:core_opt
            ~layouts:cm.cm_anf.Anf_ir.layouts decl
        in
        let total =
          match core_opt with
          | Some c -> declared_total cm.cm_env c
          | None -> true
        in
        Some
          {
            ld with
            Live_kernel.ld_is_total = total;
            ld_declared_total = total;
          })
      cm.cm_anf.Anf_ir.funs
  in
  let nominals =
    List.map
      (fun (n : Cr.nominal) ->
        let core_opt = Hashtbl.find_opt defs n.nominal_sym.Symbol.id in
        Live_kernel.lowered_def_of_nominal ?core:core_opt
          ~layouts:cm.cm_anf.Anf_ir.layouts n)
      cm.cm_core.Cr.nominals
  in
  let state_headers =
    List.filter_map
      (fun ((sym, abi, _) : Anf_ir.anf_state_decl) ->
        match Hashtbl.find_opt defs sym.Symbol.id with
        | None -> None
        | Some core ->
            let sig_h = Live_graph.sig_hash_of_def core in
            let def_h = Live_graph.definitional_hash_of_def core in
            Some
              ({
                 Live_kernel.ld_sym = sym;
                 ld_decl = None;
                 ld_core = Some core;
                 ld_nominal = None;
                 ld_is_total = true;
                 ld_declared_total = true;
                 ld_abi_hash = Some abi;
                 ld_sig_hash = Some sig_h;
                 ld_definitional_hash = Some def_h;
                 ld_runtime_deps = Symbol.Set.empty;
                 ld_compile_time_deps = Symbol.Set.empty;
                 ld_epoch_unfolded_deps = Symbol.Set.empty;
                 ld_layouts = cm.cm_anf.Anf_ir.layouts;
               }
                : Live_kernel.lowered_def))
      cm.cm_anf.Anf_ir.states
  in
  funs @ nominals @ state_headers

let lowered_module_of_cm cm =
  {
    Live_kernel.lm_anf = cm.cm_anf;
    lm_defs = lowered_defs_of_cm cm;
    lm_states = lowered_states_of_cm cm;
    lm_nominals = cm.cm_core.Cr.nominals;
    lm_env = Some cm.cm_env;
  }

let name_matches (sym : Symbol.t) (name : string) =
  String.equal sym.Symbol.orig_name name
  || String.equal (Symbol.qualified sym) name
  || ends_with ~suffix:("." ^ name) (Symbol.qualified sym)

let lowered_def_for_name cm name =
  let defs = core_def_table cm in
  match
    List.find_opt
      (fun (n : Cr.nominal) -> name_matches n.nominal_sym name)
      cm.cm_core.Cr.nominals
  with
  | Some nom ->
      let core_opt = Hashtbl.find_opt defs nom.nominal_sym.Symbol.id in
      Live_kernel.lowered_def_of_nominal ?core:core_opt
        ~layouts:cm.cm_anf.Anf_ir.layouts nom
  | None -> (
      match
        List.find_opt
          (fun (d : Cr.definition) -> name_matches d.def_sym name)
          cm.cm_core.Cr.defs
      with
      | None ->
          Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
            ("unknown definition '" ^ name ^ "' in module "
            ^ String.concat "." cm.cm_core.Cr.module_path)
      | Some core_def -> (
          match
            List.find_opt
              (fun (f : Anf_ir.anf_fun_decl) ->
                Symbol.equal f.Anf_ir.sym core_def.def_sym)
              cm.cm_anf.Anf_ir.funs
          with
          | None ->
              Diagnostic.raise_error Diagnostic.Elaborate
                core_def.def_span
                ("definition '" ^ name
                ^ "' has no lowered runtime definition")
          | Some decl ->
              let total = declared_total cm.cm_env core_def in
              let ld =
                Live_kernel.lowered_def_of_decl ~core:core_def
                  ~layouts:cm.cm_anf.Anf_ir.layouts decl
              in
              {
                ld with
                Live_kernel.ld_is_total = total;
                ld_declared_total = total;
              }))

let find_repl_def_source def_name source =
  let t = String.trim source in
  let source = if t = "" then source else t in
  (def_name, source)

(* ------------------------------------------------------------------ *)
(* Compiler hook implementations                                       *)
(* ------------------------------------------------------------------ *)

let compile_def_impl sess ~file ~def_name ~source =
  if String.equal file repl_file then begin
    let source = strip_let_prefix source in
    let def_name, source = find_repl_def_source def_name source in
    let proposed = upsert_assoc def_name source sess.repl_defs in
    let base_units = sess.stdlib_units @ sess.user_units in
    let units = base_units @ [ repl_unit sess proposed ] in
    let bundle = cached_bundle ~include_tests:false sess units in
    let cm = find_compiled_exn bundle repl_module_path in
    let ld = lowered_def_for_name cm def_name in
    sess.repl_defs <- proposed;
    ld
  end
  else begin
    let base_units = current_units sess in
    let existing = find_unit_for_file sess file in
    let path =
      match existing with
      | Some u -> u.su_path
      | None -> module_path_of_file ~stdlib_root:sess.stdlib_root file
    in
    let matches u =
      match existing with
      | Some e -> String.equal u.su_file e.su_file
      | None -> String.equal u.su_file file
    in
    let units = apply_overlay ~matches base_units file path source in
    let bundle = cached_bundle ~include_tests:false sess units in
    let cm = find_compiled_exn bundle path in
    let ld = lowered_def_for_name cm def_name in
    let stored_file = match existing with Some u -> u.su_file | None -> file in
    persist_source sess ~file:stored_file ~path ~source;
    ld
  end

let compile_module_impl sess ~file ~source =
  let base_units = current_units sess in
  let existing = find_unit_for_file sess file in
  let path =
    match existing with
    | Some u -> u.su_path
    | None -> module_path_of_file ~stdlib_root:sess.stdlib_root file
  in
  let matches u =
    match existing with
    | Some e -> String.equal u.su_file e.su_file
    | None -> String.equal u.su_file file
  in
  let units = apply_overlay ~matches base_units file path source in
  let bundle = cached_bundle ~include_tests:false sess units in
  let cm = find_compiled_exn bundle path in
  let stored_file = match existing with Some u -> u.su_file | None -> file in
  persist_source sess ~file:stored_file ~path ~source;
  lowered_module_of_cm cm

let compile_expr_impl sess ~module_path ~expr_source =
  let target_path =
    if module_path = [] then repl_module_path else module_path
  in
  let base_units = current_units sess in
  let base_units =
    if
      target_path = repl_module_path
      && not (List.exists (fun u -> u.su_path = target_path) base_units)
    then base_units @ [ repl_unit sess sess.repl_defs ]
    else base_units
  in
  let existing =
    List.find_opt (fun u -> u.su_path = target_path) base_units
  in
  match existing with
  | None ->
      Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
        ("unknown module scope for expression: "
        ^ String.concat "." target_path)
  | Some unit ->
      let eval_name = "__mafuyu_eval_expr" in
      let expr_source = String.trim expr_source in
      let new_source =
        unit.su_source ^ "\n" ^ eval_name ^ " = " ^ expr_source ^ "\n"
      in
      let units =
        apply_overlay
          ~matches:(fun u -> u.su_path = target_path)
          base_units unit.su_file target_path new_source
      in
      let bundle =
        cached_bundle ~skip_lint:true ~include_tests:false sess units
      in
      let cm = find_compiled_exn bundle target_path in
      let core_def =
        match
          List.find_opt
            (fun (d : Cr.definition) ->
              String.equal d.def_sym.Symbol.orig_name eval_name)
            cm.cm_core.Cr.defs
        with
        | Some d -> d
        | None ->
            Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
              "expression elaboration produced no definition"
      in
      let decl =
        match
          List.find_opt
            (fun (f : Anf_ir.anf_fun_decl) ->
              Symbol.equal f.Anf_ir.sym core_def.def_sym)
            cm.cm_anf.Anf_ir.funs
        with
        | Some d -> d
        | None ->
            Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
              "expression lowering produced no runtime function"
      in
      let expr =
        match decl.Anf_ir.params with
        | [] -> decl.Anf_ir.body
        | [ p ] ->
            Anf_ir.ALet
              (p, Anf_ir.CAtom (Anf_ir.ALit Literal.LUnit), decl.Anf_ir.body)
        | _ ->
            Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
              "expression function unexpectedly has multiple parameters"
      in
      let ret_ty = core_def.def_ty in
      let type_repr =
        try State_store.repr_of_type cm.cm_env ret_ty with _ -> ""
      in
      Live_kernel.lowered_expr_of_anf ?sym:(Some core_def.def_sym)
        ?type_:(Some ret_ty) ~type_repr
        ?abi_hash:(Some decl.Anf_ir.abi_hash) expr

let hooks_of_session sess : Live_kernel.compiler_hooks =
  let guard f =
    try Ok (f ()) with
    | Diagnostic.Error d -> Error [ d ]
    | Failure msg -> Error [ Live_kernel.diag msg ]
    | Sys_error msg -> Error [ Live_kernel.diag msg ]
  in
  {
    Live_kernel.compile_def =
      (fun ~file ~def_name ~source ->
        guard (fun () -> compile_def_impl sess ~file ~def_name ~source));
    compile_module =
      (fun ~file ~source ->
        guard (fun () -> compile_module_impl sess ~file ~source));
    compile_expr =
      (fun ~module_path ~expr_source ->
        guard (fun () -> compile_expr_impl sess ~module_path ~expr_source));
    recheck_defs =
      (fun syms ->
        try
          let bundle =
            cached_bundle ~include_tests:false sess (current_units sess)
          in
          let wanted =
            List.fold_left
              (fun acc (s : Symbol.t) ->
                Symbol.Set.add s acc)
              Symbol.Set.empty syms
          in
          let defs =
            List.concat_map lowered_defs_of_cm bundle.b_modules
            |> List.filter (fun (ld : Live_kernel.lowered_def) ->
                   Symbol.Set.mem ld.Live_kernel.ld_sym wanted)
          in
          Some (defs, [])
        with
        | Diagnostic.Error d -> Some ([], [ d ])
        | Failure msg -> Some ([], [ Live_kernel.diag msg ])
        | Sys_error msg -> Some ([], [ Live_kernel.diag msg ]));
    check_invariants = (fun _ _ -> Ok ());
    eval_default = (fun _ -> None);
    render_value = (fun _ _ -> None);
  }

let create_kernel sess =
  Live_kernel.create ~hooks:(hooks_of_session sess) ()

let kernel_preload sess kernel =
  let units = current_units sess in
  let bundle = cached_bundle ~include_tests:false sess units in
  List.iter
    (fun cm ->
      let path = cm.cm_core.Cr.module_path in
      match List.find_opt (fun u -> u.su_path = path) units with
      | None -> ()
      | Some unit -> (
          let result =
            Live_kernel.reload_module kernel ~file:unit.su_file
              ~source:unit.su_source
          in
          if not result.Live_kernel.committed then
            let message =
              match result.Live_kernel.errors with
              | d :: _ -> Format.asprintf "%a" Diagnostic.pp d
              | [] -> "failed to load module " ^ String.concat "." path
            in
            Diagnostic.raise_error Diagnostic.Elaborate Span.dummy message))
    bundle.b_modules;
  bundle

(* ------------------------------------------------------------------ *)
(* Running and testing on the VM                                       *)
(* ------------------------------------------------------------------ *)

let find_decl_by_name anf name =
  List.find_opt
    (fun (d : Anf_ir.anf_fun_decl) -> String.equal d.sym.Symbol.orig_name name)
    anf.Anf_ir.funs

let user_paths sess =
  List.map (fun u -> u.su_path) sess.user_units

let find_entry sess bundle target_path entry_name =
  let candidates =
    match find_compiled bundle target_path with
    | Some cm -> [ cm ]
    | None -> []
  in
  let users = user_paths sess in
  let others =
    List.filter
      (fun cm ->
        cm.cm_core.Cr.module_path <> target_path
        && List.mem cm.cm_core.Cr.module_path users)
      bundle.b_modules
    |> List.rev
  in
  let search name =
    List.find_map
      (fun cm ->
        match find_decl_by_name cm.cm_anf name with
        | Some decl -> Some (cm, decl)
        | None -> None)
      (candidates @ others)
  in
  match entry_name with
  | Some name -> (
      match search name with
      | Some found -> found
      | None ->
          Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
            ("entry definition '" ^ name ^ "' not found"))
  | None -> (
      match search "run" with
      | Some found -> found
      | None -> (
          match search "main" with
          | Some found -> found
          | None ->
              Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
                "no entry definition 'run' or 'main' found"))

let entry_argv (decl : Anf_ir.anf_fun_decl) =
  match decl.params with
  | [] -> [||]
  | [ _ ] -> [| Obj.repr () |]
  | params ->
      Diagnostic.raise_error Diagnostic.Elaborate Span.dummy
        (Printf.sprintf "entry %s expects %d arguments"
           (Symbol.qualified decl.sym) (List.length params))

let peel_params env n ty =
  let rec go k ty =
    if k <= 0 then ty
    else
      match Nbe.whnf env ty with
      | Cr.CPi (_, _, ret) -> go (k - 1) ret
      | _ -> ty
  in
  go n ty

let entry_return_type cm (decl : Anf_ir.anf_fun_decl) =
  let defs = core_def_table cm in
  match Hashtbl.find_opt defs decl.Anf_ir.sym.Symbol.id with
  | None -> None
  | Some core -> Some (peel_params cm.cm_env (List.length decl.Anf_ir.params) core.Cr.def_ty)

let is_unit_type env ty =
  match Nbe.whnf env ty with
  | Cr.CTyCon (s, _, []) -> (
      match Core_env.intrinsic env Intrinsic_id.Ty_unit with
      | Some unit -> Symbol.equal s unit
      | None -> false)
  | _ -> false

let console_effect_symbol bundle =
  List.find_map
    (fun cm ->
      List.find_map
        (fun (n : Cr.nominal) ->
          if
            n.Cr.nominal_sym.Symbol.module_path = [ "Sys"; "Console" ]
            && String.equal n.Cr.nominal_sym.Symbol.orig_name "Console"
          then Some n.Cr.nominal_sym
          else None)
        cm.cm_core.Cr.nominals)
    bundle.b_modules

let console_ev_entry (sym : Symbol.t) : Rt.Fiber_ctx.ev_entry =
  let unit () = Obj.repr () in
  let print args =
    (match args with
    | [| v |] -> print_string (Obj.obj v : string)
    | _ -> ());
    flush stdout;
    unit ()
  in
  let println args =
    (match args with
    | [| v |] -> print_endline (Obj.obj v : string)
    | _ -> ());
    flush stdout;
    unit ()
  in
  let read_line _ =
    let line =
      try input_line stdin with End_of_file -> ""
    in
    Obj.repr line
  in
  {
    Rt.Fiber_ctx.eff_sym = sym.Symbol.id;
    handler = Rt.Fiber_ctx.Tail_ops [| print; println; read_line |];
    parent_evv = [];
  }

let with_console bundle f =
  match console_effect_symbol bundle with
  | Some sym -> Rt.Evv.with_bundle [ console_ev_entry sym ] f
  | None -> f ()

let load_bundle_vm bundle =
  let vm = Vm_eval.create_vm () in
  List.iter
    (fun cm -> Vm_eval.load_module vm cm.cm_anf)
    bundle.b_modules;
  vm

let run_fresh_vm ~vm bundle sym argv =
  let ctx = Rt.Fiber_ctx.make () in
  Rt.Fiber_ctx.with_current ctx (fun () ->
      with_console bundle (fun () ->
          Sym_cell.run_default (fun () -> Vm_eval.eval_fun vm sym argv)))

(* ------------------------------------------------------------------ *)
(* Command implementations                                             *)
(* ------------------------------------------------------------------ *)

type parsed_opts = {
  mutable opt_stdlib : string option;
  mutable opt_entry : string option;
  mutable opt_deny_todo : bool;
  mutable opt_output : string option;
  mutable opt_files : string list;
}

let new_opts () =
  {
    opt_stdlib = None;
    opt_entry = None;
    opt_deny_todo = false;
    opt_output = None;
    opt_files = [];
  }

let parse_option ~allow_entry ~allow_build argv =
  let opts = new_opts () in
  let take_value flag = function
    | value :: rest -> (value, rest)
    | [] -> usage_error (flag ^ " requires a value")
  in
  let rec go = function
    | [] -> opts
    | "--" :: rest ->
        opts.opt_files <- opts.opt_files @ rest;
        opts
    | "--help" :: _ | "-h" :: _ ->
        print_usage ();
        exit 0
    | "--stdlib" :: rest ->
        let value, rest = take_value "--stdlib" rest in
        opts.opt_stdlib <- Some value;
        go rest
    | arg :: rest when starts_with ~prefix:"--stdlib=" arg ->
        opts.opt_stdlib <-
          Some (String.sub arg 9 (String.length arg - 9));
        go rest
    | "--entry" :: rest when allow_entry ->
        let value, rest = take_value "--entry" rest in
        opts.opt_entry <- Some value;
        go rest
    | arg :: rest when allow_entry && starts_with ~prefix:"--entry=" arg ->
        opts.opt_entry <-
          Some (String.sub arg 8 (String.length arg - 8));
        go rest
    | "--deny-todo" :: rest when allow_build ->
        opts.opt_deny_todo <- true;
        go rest
    | "-o" :: rest when allow_build ->
        let value, rest = take_value "-o" rest in
        opts.opt_output <- Some value;
        go rest
    | "--output" :: rest when allow_build ->
        let value, rest = take_value "--output" rest in
        opts.opt_output <- Some value;
        go rest
    | arg :: rest when allow_build && starts_with ~prefix:"--output=" arg ->
        opts.opt_output <-
          Some (String.sub arg 9 (String.length arg - 9));
        go rest
    | arg :: _ when starts_with ~prefix:"-" arg && arg <> "-" ->
        usage_error ("unknown option " ^ arg)
    | file :: rest ->
        opts.opt_files <- opts.opt_files @ [ file ];
        go rest
  in
  go argv

let require_files opts =
  match opts.opt_files with
  | [] -> usage_error "at least one source file is required"
  | files -> files

let make_session_with_files opts files =
  let root =
    find_stdlib_dir opts.opt_stdlib
  in
  let sess = create_session root in
  let units =
    List.map
      (fun file ->
        {
          su_file = file;
          su_path = module_path_of_file ~stdlib_root:root file;
          su_source = read_file file;
        })
      files
  in
  sess.user_units <- units;
  sess

let target_path_of_file sess file =
  match find_unit_for_file sess file with
  | Some u -> u.su_path
  | None -> module_path_of_file ~stdlib_root:sess.stdlib_root file

let fmt_command argv =
  let opts = parse_option ~allow_entry:false ~allow_build:false argv in
  let files = require_files opts in
  List.iter
    (fun file ->
      let source = read_file file in
      let file_ast = Frontend.parse ~filename:file source in
      print_string (Pprint.file file_ast))
    files;
  flush stdout

let check_command argv =
  let opts = parse_option ~allow_entry:false ~allow_build:false argv in
  let files = require_files opts in
  let sess = make_session_with_files opts files in
  ignore
    (elaborate_bundle ~include_tests:false sess (current_units sess));
  Printf.printf "checked %d file(s): OK\n%!" (List.length files)

let run_command argv =
  let opts = parse_option ~allow_entry:true ~allow_build:false argv in
  let files = require_files opts in
  let sess = make_session_with_files opts files in
  let bundle =
    cached_bundle ~include_tests:false sess (current_units sess)
  in
  let target_path = target_path_of_file sess (List.hd (List.rev files)) in
  let cm, decl = find_entry sess bundle target_path opts.opt_entry in
  let vm = load_bundle_vm bundle in
  let argv = entry_argv decl in
  let value = run_fresh_vm ~vm bundle decl.sym argv in
  (match entry_return_type cm decl with
  | Some ret_ty when is_unit_type cm.cm_env ret_ty -> ()
  | Some ret_ty ->
      print_endline (State_store.value_repr_with_env cm.cm_env value (Some ret_ty))
  | None -> print_endline (State_store.generic_value_repr value));
  flush stdout

let describe_exn (exn : exn) : string =
  match exn with
  | Sym_cell.Todo_reached { Sym_cell.tr_msg; tr_span; _ } ->
      Printf.sprintf "todo reached (%s): %s" tr_span tr_msg
  | Sym_cell.Stale_def d ->
      "stale definition " ^ Symbol.qualified d.Sym_cell.sd_sym
  | Sym_cell.Stale_frame_call c ->
      "stale frame call " ^ Symbol.qualified c.Sym_cell.sf_sym
  | _ -> Printexc.to_string exn

let test_command argv =
  let opts = parse_option ~allow_entry:false ~allow_build:false argv in
  let files = require_files opts in
  let sess = make_session_with_files opts files in
  let bundle =
    cached_bundle ~include_tests:true sess (current_units sess)
  in
  let vm = load_bundle_vm bundle in
  let passed = ref 0 in
  let failed = ref 0 in
  List.iter
    (fun (module_path, name) ->
      let label =
        String.concat "." module_path ^ "." ^ name
      in
      let outcome =
        try
          let cm = find_compiled_exn bundle module_path in
          match find_decl_by_name cm.cm_anf name with
          | None -> Error "test definition was not lowered"
          | Some decl -> (
              try
                ignore (run_fresh_vm ~vm bundle decl.sym (entry_argv decl));
                Ok ()
              with exn -> Error (describe_exn exn))
        with
        | Diagnostic.Error d -> Error (Format.asprintf "%a" Diagnostic.pp d)
        | Failure msg -> Error msg
        | Sys_error msg -> Error msg
      in
      match outcome with
      | Ok () ->
          incr passed;
          Printf.printf "PASS %s\n%!" label
      | Error msg ->
          incr failed;
          Printf.printf "FAIL %s: %s\n%!" label msg)
    bundle.b_tests;
  Printf.printf "%d passed, %d failed\n%!" !passed !failed;
  flush stdout;
  if !failed > 0 then exit 1

let default_output_name files =
  match List.rev files with
  | [] -> "a.out"
  | last :: _ ->
      let base = Filename.basename last in
      let stem =
        if ends_with ~suffix:".mf" base then
          String.sub base 0 (String.length base - 3)
        else base
      in
      if stem = "" then "a.out" else stem

(* Native code generation only needs definitions reachable from the entry
   symbol; pruning keeps the emitted program small and avoids unrelated
   library definitions with constructs not otherwise used by the program. *)
let prune_anf ~entry (moduls : Anf_ir.modul list) : Anf_ir.modul list =
  let refs : (int, Symbol.Set.t) Hashtbl.t = Hashtbl.create 256 in
  let add_sym set sym = Symbol.Set.add sym set in
  let rec scan_atom set (a : Anf_ir.anf_atom) =
    match a with
    | Anf_ir.AVar _ | Anf_ir.ALit _ -> set
    | Anf_ir.AGlobal (sym, _) -> add_sym set sym
  and scan_comp set (c : Anf_ir.anf_comp) =
    match c with
    | Anf_ir.CAtom a -> scan_atom set a
    | Anf_ir.CCall { fn; args; _ } ->
        List.fold_left scan_atom (scan_atom set fn) args
    | Anf_ir.CMakeClosure { fn; captures } ->
        List.fold_left scan_atom (add_sym set fn) captures
    | Anf_ir.CMakeTuple args
    | Anf_ir.CMakeStruct (_, args)
    | Anf_ir.CMakeCtor { args; _ }
    | Anf_ir.CIntrinsic (_, args)
    | Anf_ir.CExtOcaml { args; _ } ->
        List.fold_left scan_atom set args
    | Anf_ir.CTupleProj { target; _ }
    | Anf_ir.CField { target; _ }
    | Anf_ir.CCtorField { target; _ } ->
        scan_atom set target
    | Anf_ir.CPerform { eff_sym; args; _ } ->
        List.fold_left scan_atom (add_sym set eff_sym) args
    | Anf_ir.CHandle bundle ->
        let set = scan_expr set bundle.Anf_ir.body_expr in
        let set =
          List.fold_left
            (fun set (h : Anf_ir.anf_eff_handler) ->
              List.fold_left
                (fun set (op : Anf_ir.anf_handler_op) ->
                  scan_expr set op.Anf_ir.op_body)
                set h.Anf_ir.ops)
            set bundle.Anf_ir.handlers
        in
        scan_expr set bundle.Anf_ir.ret_expr
    | Anf_ir.CMask { eff_sym; body_fn; captures; _ } ->
        let set = add_sym set eff_sym in
        List.fold_left scan_atom (add_sym set body_fn) captures
    | Anf_ir.CNatSucc a -> scan_atom set a
  and scan_expr set (e : Anf_ir.anf_expr) =
    match e with
    | Anf_ir.AReturn a -> scan_atom set a
    | Anf_ir.ALet (_, c, rest) -> scan_expr (scan_comp set c) rest
    | Anf_ir.AJoin { join_body; rest; _ } ->
        scan_expr (scan_expr set join_body) rest
    | Anf_ir.AJump (_, args) -> List.fold_left scan_atom set args
    | Anf_ir.ASwitch { scrut; cases; default } ->
        let set = scan_atom set scrut in
        let set =
          List.fold_left
            (fun set (_, body) -> scan_expr set body)
            set cases
        in
        Option.fold ~none:set ~some:(scan_expr set) default
    | Anf_ir.ASwitchNat { scrut; zero_case; succ_case; _ } ->
        scan_expr (scan_expr (scan_atom set scrut) zero_case) succ_case
    | Anf_ir.ASwitchLit { scrut; cases; default } ->
        let set = scan_atom set scrut in
        let set =
          List.fold_left
            (fun set (_, body) -> scan_expr set body)
            set cases
        in
        Option.fold ~none:set ~some:(scan_expr set) default
  in
  List.iter
    (fun (m : Anf_ir.modul) ->
      List.iter
        (fun (d : Anf_ir.anf_fun_decl) ->
          let deps = scan_expr Symbol.Set.empty d.Anf_ir.body in
          Hashtbl.replace refs d.Anf_ir.sym.Symbol.id deps)
        m.Anf_ir.funs;
      List.iter
        (fun ((sym, _, init) : Anf_ir.anf_state_decl) ->
          let deps = scan_expr Symbol.Set.empty init in
          Hashtbl.replace refs sym.Symbol.id deps)
        m.Anf_ir.states)
    moduls;
  let reachable = Hashtbl.create 256 in
  let queue = Queue.create () in
  let enqueue sym =
    if not (Hashtbl.mem reachable sym.Symbol.id) then begin
      Hashtbl.replace reachable sym.Symbol.id ();
      Queue.push sym queue
    end
  in
  enqueue entry;
  while not (Queue.is_empty queue) do
    let sym = Queue.pop queue in
    match Hashtbl.find_opt refs sym.Symbol.id with
    | None -> ()
    | Some deps -> Symbol.Set.iter enqueue deps
  done;
  List.map
    (fun (m : Anf_ir.modul) ->
      {
        m with
        Anf_ir.funs =
          List.filter
            (fun (d : Anf_ir.anf_fun_decl) ->
              Hashtbl.mem reachable d.Anf_ir.sym.Symbol.id)
            m.Anf_ir.funs;
        states =
          List.filter
            (fun ((sym, _, _) : Anf_ir.anf_state_decl) ->
              Hashtbl.mem reachable sym.Symbol.id)
            m.Anf_ir.states;
      })
    moduls

let build_command argv =
  let opts = parse_option ~allow_entry:true ~allow_build:true argv in
  let files = require_files opts in
  let sess = make_session_with_files opts files in
  let bundle =
    cached_bundle ~include_tests:false sess (current_units sess)
  in
  let target_path = target_path_of_file sess (List.hd (List.rev files)) in
  let _cm, decl = find_entry sess bundle target_path opts.opt_entry in
  let moduls =
    List.map (fun cm -> cm.cm_anf) bundle.b_modules
    |> prune_anf ~entry:decl.sym
  in
  match
    Build_driver.build ~deny_todo:opts.opt_deny_todo ~entry_sym:decl.sym
      moduls
  with
  | Error message -> failwith message
  | Ok binary ->
      let output =
        match opts.opt_output with
        | Some path -> path
        | None -> default_output_name files
      in
      let dir = Filename.dirname binary in
      let status =
        Fun.protect
          ~finally:(fun () -> Build_driver.remove_tree dir)
          (fun () ->
            let command =
              Printf.sprintf "cp %s %s" (Filename.quote binary)
                (Filename.quote output)
            in
            Sys.command command)
      in
      if status <> 0 then failwith ("failed to write " ^ output);
      Printf.printf "built %s\n%!" output

let make_read_line () =
  let tty =
    try Unix.isatty Unix.stdin with Unix.Unix_error _ -> false
  in
  if tty then (
    (try ignore (LNoise.history_set ~max_length:256) with _ -> ());
    fun prompt ->
      try
        let line = LNoise.linenoise prompt in
        (match line with
        | Some s when String.trim s <> "" ->
            (try ignore (LNoise.history_add s) with _ -> ())
        | _ -> ());
        line
      with Sys.Break -> Some ""),
    tty
  else
    ((fun _prompt ->
       try Some (input_line stdin) with End_of_file -> None),
     false)

let repl_command argv =
  let opts = parse_option ~allow_entry:false ~allow_build:false argv in
  let sess = make_session_with_files opts opts.opt_files in
  let kernel = create_kernel sess in
  ignore (kernel_preload sess kernel);
  let read_line, tty = make_read_line () in
  if tty then
    print_endline
      "Mafuyu Live Kernel REPL — type :help for commands, :q to quit";
  Repl.run ~kernel ~read_line
    ~write:(fun s ->
      print_string s;
      flush stdout)
    ()

let live_server_command argv =
  let opts = parse_option ~allow_entry:false ~allow_build:false argv in
  let sess = make_session_with_files opts opts.opt_files in
  let kernel = create_kernel sess in
  ignore (kernel_preload sess kernel);
  let protocol = Live_protocol.create kernel in
  Live_protocol.serve_stdio ~in_channel:stdin ~out_channel:stdout protocol

(* ------------------------------------------------------------------ *)
(* Entry point                                                         *)
(* ------------------------------------------------------------------ *)

let main () =
  let args = Array.to_list Sys.argv |> List.tl in
  match args with
  | [] ->
      usage_error "missing command"
  | [ "--help" ] | [ "-h" ] | [ "help" ] ->
      print_usage ()
  | ("--version" | "-v") :: _ ->
      print_endline "mafuyu 2"
  | "fmt" :: rest -> fmt_command rest
  | "check" :: rest -> check_command rest
  | "run" :: rest -> run_command rest
  | "build" :: rest -> build_command rest
  | "test" :: rest -> test_command rest
  | "repl" :: rest -> repl_command rest
  | "live-server" :: rest -> live_server_command rest
  | command :: _ ->
      usage_error ("unknown command " ^ command)

let () =
  try main () with
  | Diagnostic.Error diagnostic ->
      Format.eprintf "%a@." Diagnostic.pp diagnostic;
      exit 1
  | Sys_error message ->
      Printf.eprintf "mafuyu: %s\n%!" message;
      exit 1
  | Failure message ->
      Printf.eprintf "mafuyu: %s\n%!" message;
      exit 1
  | Unix.Unix_error (error, fn, arg) ->
      Printf.eprintf "mafuyu: %s: %s(%s)\n%!" fn (Unix.error_message error) arg;
      exit 1
  | exn ->
      Printf.eprintf "mafuyu: error: %s\n%!" (Printexc.to_string exn);
      exit 1
