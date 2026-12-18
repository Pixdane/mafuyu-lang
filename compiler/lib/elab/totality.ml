(* Totality: size-change termination for pure recursive definitions.

   The analysis runs on the call graph that is actually present in the kernel
   terms, so mutual recursion (module level or [CLetRec]) is handled uniformly.
   Destructing a value with [CMatch] introduces a strict subterm relation from
   the scrutinee to every constructor payload; projecting a recursive struct
   field does the same.  Relations are transitive by construction (a payload of
   a payload is still strict) and compose along call edges.

   Recursion is accepted when every idempotent size-change graph of every cycle
   carries a strict decrease on its diagonal (the standard Lee-Jones-Ben-Amram
   criterion).  This is strictly stronger than "some edge decreases", which is
   unsound for cyclic permutations of parameters.

   The three [Div] rules of 02 §2.1:
   - an unannotated SCC is run through SCT; success keeps it pure, failure
     infers [Div] on the SCC ([infer_scc_div]);
   - an explicit total signature ([->] / [->[E]]) whose SCC fails SCT, or which
     calls a diverging definition, is a compile-time [Totality] error;
   - an explicit diverging signature ([~>] / [~>[E]]) is accepted whether or
     not SCT succeeds, and its declared [Div] is preserved unchanged.

   A recursive symbol used in a non-call position (higher-order escape) makes
   the pure analysis unsound and is rejected. *)

type label = int (* 0 = absent, 1 = non-increasing, 2 = strictly decreasing *)

(* ------------------------------------------------------------------ *)
(* Effect helpers                                                     *)
(* ------------------------------------------------------------------ *)

let row_has_div env (row : Core_ir.eff_row) =
  match Core_env.intrinsic env Intrinsic_id.Eff_div with
  | None -> false
  | Some div_sym ->
      List.exists
        (function
          | Core_ir.CTyCon (s, _, _) -> Symbol.equal s div_sym
          | _ -> false)
        row.eff_items

(* Evaluation of a lambda is pure; [Div] on the arrows it implements is
   distinct from [Div] on an arrow it merely returns. *)
let rec body_diverges env body ty =
  match body, Nbe.whnf env ty with
  | Core_ir.CLam (_, body), Core_ir.CPi (_, eff, ret) ->
      row_has_div env eff || body_diverges env body ret
  | _ -> false

let definition_diverges env (d : Core_ir.definition) =
  row_has_div env d.def_eff
  ||
  match d.def_body with
  | Some body -> body_diverges env body d.def_ty
  | None -> (
      (* A bodyless declaration (extern/intrinsic) carries its divergence in
         the outermost arrow row of its declared type. *)
      match Nbe.whnf env d.def_ty with
      | Core_ir.CPi (_, eff, _) -> row_has_div env eff
      | _ -> false)

(* ------------------------------------------------------------------ *)
(* Direct children                                                    *)
(* ------------------------------------------------------------------ *)

let children f (t : Core_ir.tm) =
  match t with
  | Core_ir.CVar _ | Core_ir.CGlobal _ | Core_ir.CSort _ | Core_ir.CLit _ -> ()
  | Core_ir.CEffRow r -> List.iter f r.eff_items
  | Core_ir.CPi (b, eff, ret) ->
      f b.ty;
      List.iter f eff.eff_items;
      f ret
  | Core_ir.CLam (b, body) ->
      f b.ty;
      f body
  | Core_ir.CApp (g, _, a) ->
      f g;
      f a
  | Core_ir.CLet { ty; rhs; body; _ } ->
      f ty;
      f rhs;
      f body
  | Core_ir.CLetRec (binds, body) ->
      List.iter (fun (_, ty, rhs) -> f ty; f rhs) binds;
      f body
  | Core_ir.CJoin { params; join_ty; join_eff; join_body; rest; _ } ->
      List.iter (fun (_, _, p) -> f p) params;
      f join_ty;
      List.iter f join_eff.eff_items;
      f join_body;
      f rest
  | Core_ir.CJump (_, args) -> List.iter f args
  | Core_ir.CTupleTy ts | Core_ir.CTuple ts -> List.iter f ts
  | Core_ir.CTupleProj (t, _) -> f t
  | Core_ir.CTyCon (_, _, args) -> List.iter f args
  | Core_ir.CDataCon (_, idxs, fields) ->
      List.iter f idxs;
      List.iter f fields
  | Core_ir.CStruct (_, idxs, fields) ->
      List.iter f idxs;
      List.iter f fields
  | Core_ir.CProj { target; _ } -> f target
  | Core_ir.CMatch { scrut; scrut_ty; motive; branches; _ } ->
      f scrut;
      f scrut_ty;
      f motive;
      List.iter
        (fun (br : Core_ir.c_branch) ->
          List.iter (fun (_, _, ty) -> f ty) br.bound_vars;
          f br.rhs)
        branches
  | Core_ir.CMatchLit { scrut; ty; cases; default } ->
      f scrut;
      f ty;
      List.iter (fun (_, rhs) -> f rhs) cases;
      f default
  | Core_ir.CPerform { eff_args; args; _ } ->
      List.iter f eff_args;
      List.iter f args
  | Core_ir.CHandle { handlers; body; body_ty; ans_ty; ret_body; _ } ->
      f body;
      f body_ty;
      f ans_ty;
      f ret_body;
      List.iter
        (fun (h : Core_ir.c_eff_handler) ->
          List.iter f h.eff_args;
          List.iter
            (fun (op : Core_ir.c_handler_op) ->
              List.iter (fun (_, ty) -> f ty) op.params;
              (match op.k_mode with
              | Core_ir.KUnused -> ()
              | Core_ir.KTail (_, ty)
              | Core_ir.KScoped (_, ty)
              | Core_ir.KDetached (_, ty) ->
                  f ty);
              f op.body)
            h.ops)
        handlers
  | Core_ir.CMask { eff_args; body; _ } ->
      List.iter f eff_args;
      f body
  | Core_ir.CIntrinsic (_, _, args) -> List.iter f args

let rec params_of_body tm =
  match tm with
  | Core_ir.CLam (b, rest) -> b.Core_ir.var :: params_of_body rest
  | _ -> []

(* ------------------------------------------------------------------ *)
(* Nodes and edges                                                    *)
(* ------------------------------------------------------------------ *)

module SizeEnv = Symbol.Map

type node = {
  n_sym : Symbol.t;
  n_params : Symbol.t array;
  n_arity : int;
  n_body : Core_ir.tm;
  n_span : Span.t;
  n_pure : bool;
}

type edge = {
  e_src : Symbol.t;
  e_dst : Symbol.t;
  e_mat : int array; (* rows = src arity, cols = dst arity *)
}

type analysis = {
  nodes : (Symbol.t, node) Hashtbl.t;
  mutable order : Symbol.t list;
  mutable edges : edge list;
  mutable escapes : (Symbol.t * Symbol.t) list;
  mutable external_div_edges : (Symbol.t * Symbol.t) list;
  lookup_nominal : Symbol.t -> Core_ir.nominal option;
  is_diverging_global : Symbol.t -> bool;
}

(* ------------------------------------------------------------------ *)
(* Size of a term under an environment of known sizes                 *)
(* ------------------------------------------------------------------ *)

(* A struct field is a strict physical subterm when its type *contains* the
   struct, including behind a function arrow (the [Knot] shape is rejected by
   positivity first, so a recursive payload here is always a container). *)
let field_is_recursive an struct_sym idx =
  match an.lookup_nominal struct_sym with
  | Some n -> (
      let fields =
        match n.Core_ir.nominal_kind with
        | Core_ir.Struct fs | Core_ir.Trait fs -> fs
        | _ -> []
      in
      match List.nth_opt fields idx with
      | None -> false
      | Some f ->
          let found = ref false in
          Core_term.iter
            (fun t ->
              match t with
              | Core_ir.CTyCon (s, _, _) when Symbol.equal s struct_sym -> found := true
              | _ -> ())
            f.Core_ir.field_binder.ty;
          !found)
  | None -> false

let rec size_of_term an env (tm : Core_ir.tm) =
  match tm with
  | Core_ir.CVar s | Core_ir.CGlobal (s, _) -> (
      match SizeEnv.find_opt s env with Some v -> Some v | None -> None)
  | Core_ir.CProj { target; struct_sym; field_idx } -> (
      match size_of_term an env target with
      | Some (i, d) when field_is_recursive an struct_sym field_idx ->
          Some (i, d + 1)
      | _ -> None)
  | _ -> None

(* ------------------------------------------------------------------ *)
(* Scanning a body                                                    *)
(* ------------------------------------------------------------------ *)

let spine tm =
  let rec go args t =
    match t with
    | Core_ir.CApp (f, _, a) -> go (a :: args) f
    | _ -> (t, args)
  in
  go [] tm

let sym_of_head = function
  | Core_ir.CVar s -> Some s
  | Core_ir.CGlobal (s, _) -> Some s
  | _ -> None

(* The scanner walks value positions; type positions can index over recursive
   terms but can never call, so only references are tracked there.  Every
   applied recursive symbol becomes a call edge with size relations; every
   non-applied reference is a higher-order escape. *)

let scan_body an node body =
  let rec walk env t =
    match t with
    | Core_ir.CVar s | Core_ir.CGlobal (s, _) ->
        if Hashtbl.mem an.nodes s then
          an.escapes <- (node.n_sym, s) :: an.escapes
    | _ -> (
        let head, args = spine t in
        match (sym_of_head head, args) with
        | Some s, _ :: _ when Hashtbl.mem an.nodes s ->
            let callee = Hashtbl.find an.nodes s in
            let rows = node.n_arity and cols = callee.n_arity in
            let mat = Array.make (max 1 (rows * cols)) 0 in
            if rows * cols > 0 then
              List.iteri
                (fun j arg ->
                  if j < cols then
                    match size_of_term an env arg with
                    | Some (i, d) when i < rows ->
                        mat.(i * cols + j) <- (if d > 0 then 2 else 1)
                    | _ -> ())
                args;
            an.edges <- { e_src = node.n_sym; e_dst = s; e_mat = mat } :: an.edges;
            List.iter (walk env) args
        | Some s, _ :: _ ->
            (match head with
            | Core_ir.CGlobal _ when an.is_diverging_global s ->
                an.external_div_edges <- (node.n_sym, s) :: an.external_div_edges
            | _ -> ());
            walk_node env t
        | _ -> walk_node env t)
  and walk_node env t =
    match t with
    | Core_ir.CVar s | Core_ir.CGlobal (s, _) ->
        if Hashtbl.mem an.nodes s then an.escapes <- (node.n_sym, s) :: an.escapes
    | Core_ir.CMatch { scrut; scrut_ty; motive; branches; _ } ->
        walk env scrut;
        walk_type env scrut_ty;
        walk_type env motive;
        let base = size_of_term an env scrut in
        List.iter
          (fun (br : Core_ir.c_branch) ->
            let env' =
              List.fold_left
                (fun e (v, _, _) ->
                  match base with
                  | Some (i, d) -> SizeEnv.add v (i, d + 1) e
                  | None -> e)
                env br.Core_ir.bound_vars
            in
            List.iter (fun (_, _, ty) -> walk_type env ty) br.Core_ir.bound_vars;
            walk env' br.Core_ir.rhs)
          branches
    | Core_ir.CLet { var; ty; rhs; body; _ } ->
        walk_type env ty;
        walk env rhs;
        let env' =
          match size_of_term an env rhs with
          | Some v -> SizeEnv.add var v env
          | None -> SizeEnv.remove var env
        in
        walk env' body
    | Core_ir.CLetRec (binds, rest) ->
        List.iter (fun (_, ty, _) -> walk_type env ty) binds;
        List.iter (fun (_, _, rhs) -> walk env rhs) binds;
        walk env rest
    | Core_ir.CHandle
        { handlers; body; body_ty; ans_ty; ret_var; ret_body } ->
        walk_type env body_ty;
        walk_type env ans_ty;
        walk env body;
        List.iter
          (fun (h : Core_ir.c_eff_handler) ->
            List.iter (walk_type env) h.eff_args;
            List.iter
              (fun (op : Core_ir.c_handler_op) ->
                List.iter (fun (_, ty) -> walk_type env ty) op.params;
                let env' =
                  List.fold_left
                    (fun e (v, _) -> SizeEnv.remove v e)
                    env op.params
                in
                let env' =
                  match op.k_mode with
                  | Core_ir.KUnused -> env'
                  | Core_ir.KTail (v, ty)
                  | Core_ir.KScoped (v, ty)
                  | Core_ir.KDetached (v, ty) ->
                      walk_type env ty;
                      SizeEnv.remove v env'
                in
                walk env' op.body)
              h.ops)
          handlers;
        walk (SizeEnv.remove ret_var env) ret_body
    | Core_ir.CMask { eff_args; body; _ } ->
        List.iter (walk_type env) eff_args;
        walk env body
    | Core_ir.CJoin { params; join_ty; join_body; rest; _ } ->
        List.iter (fun (_, _, p) -> walk_type env p) params;
        walk_type env join_ty;
        walk env join_body;
        walk env rest
    | Core_ir.CLam (b, body) ->
        walk_type env b.Core_ir.ty;
        walk env body
    | t -> children (walk env) t
  (* A type position may *call* a definition to compute an index (e.g.
     [Vec (f 3) Int]).  That is a compile-time use of a value that is checked
     on its own body, not a higher-order escape of a value, so types are never
     scanned for escapes. *)
  and walk_type _env t = children (fun sub -> walk_type _env sub) t
  in
  (* Parameters start at identity size so that a call argument mentioning one
     is a relation on that slot. *)
  let env0 =
    Array.fold_left (fun (e, i) v -> (SizeEnv.add v (i, 0) e, i + 1))
      (SizeEnv.empty, 0) node.n_params
    |> fst
  in
  walk env0 body

(* ------------------------------------------------------------------ *)
(* Matrix algebra                                                     *)
(* ------------------------------------------------------------------ *)

let combine a b = if a = 0 || b = 0 then 0 else max a b

let compose ~rows ~mid ~cols m n =
  let out = Array.make (max 1 (rows * cols)) 0 in
  if rows * mid * cols > 0 then
    for i = 0 to rows - 1 do
      for k = 0 to cols - 1 do
        let best = ref 0 in
        for j = 0 to mid - 1 do
          let c = combine m.(i * mid + j) n.(j * cols + k) in
          if c > !best then best := c
        done;
        out.(i * cols + k) <- !best
      done
    done;
  out

(* Finite closure of matrices for a fixed (src, dst) pair.  A hard cap keeps
   the analysis bounded; exceeding it fails closed. *)
let max_matrices = 100_000

let closure an =
  if an.edges = [] then []
  else
    let tbl : ((Symbol.t * Symbol.t), (int array * int * int) list) Hashtbl.t =
      Hashtbl.create 32
    in
    let count = ref 0 in
    let add src dst m rows cols =
      let key = (src, dst) in
      let prev = match Hashtbl.find_opt tbl key with Some l -> l | None -> [] in
      if List.exists (fun (m', _, _) -> m' = m) prev then false
      else (
        incr count;
        if !count > max_matrices then raise Exit;
        Hashtbl.replace tbl key ((m, rows, cols) :: prev);
        true)
    in
    List.iter
      (fun e ->
        let src = Hashtbl.find an.nodes e.e_src in
        let dst = Hashtbl.find an.nodes e.e_dst in
        ignore (add e.e_src e.e_dst e.e_mat src.n_arity dst.n_arity))
      an.edges;
    (* Saturate under composition, one pass at a time so new edges extend. *)
    let changed = ref true in
    while !changed do
      changed := false;
      let snapshot =
        Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl []
      in
      List.iter
        (fun ((a, b), l1) ->
          List.iter
            (fun ((b', c), l2) ->
              if Symbol.equal b b' then
                List.iter
                  (fun (m1, r1, mid) ->
                    List.iter
                      (fun (m2, mid2, c2) ->
                        if mid = mid2 then
                          let m = compose ~rows:r1 ~mid ~cols:c2 m1 m2 in
                          if add a c m r1 c2 then changed := true)
                      l2)
                  l1)
            snapshot)
        snapshot
    done;
    Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl []

(* ------------------------------------------------------------------ *)
(* Building an analysis                                               *)
(* ------------------------------------------------------------------ *)

type analyzed = {
  an : analysis;
  deps : Symbol.t -> Symbol.Set.t;
  sccs : Symbol.t list list;
  by_pair : (Symbol.t * Symbol.t, (int array * int * int) list) Hashtbl.t;
}

let build_analysis ?(prior = []) env (modul : Core_ir.modul) =
  let an =
    {
      nodes = Hashtbl.create 32;
      order = [];
      edges = [];
      escapes = [];
      external_div_edges = [];
      lookup_nominal = Core_env.find_nominal env;
      is_diverging_global = (fun sym ->
        match Core_env.find_def env sym with
        | Some d -> definition_diverges env d
        | None -> false);
    }
  in
  let add_node ~sym ~body ~span ~pure =
    if not (Hashtbl.mem an.nodes sym) then (
      let params = Array.of_list (params_of_body body) in
      Hashtbl.replace an.nodes sym
        {
          n_sym = sym;
          n_params = params;
          n_arity = Array.length params;
          n_body = body;
          n_span = span;
          n_pure = pure;
        };
      an.order <- sym :: an.order)
  in
  (* Imported definitions join the call graph so that mutual recursion across
     module boundaries is never cut; they are exempt from local reporting. *)
  let imported =
    List.concat_map (fun (m : Core_ir.modul) -> m.Core_ir.defs) prior
  in
  List.iter
    (fun (d : Core_ir.definition) ->
      match d.Core_ir.def_body with
      | None -> ()
      | Some body ->
          let pure = not (definition_diverges env d) in
          add_node ~sym:d.Core_ir.def_sym ~body ~span:d.Core_ir.def_span ~pure)
    imported;
  List.iter
    (fun (d : Core_ir.definition) ->
      match d.Core_ir.def_body with
      | None -> ()
      | Some body ->
          let pure = not (definition_diverges env d) in
          add_node ~sym:d.Core_ir.def_sym ~body ~span:d.Core_ir.def_span ~pure)
    modul.Core_ir.defs;
  (* Nested [CLetRec]: register each binding as its own node. *)
  let rec discover (t : Core_ir.tm) =
    (match t with
    | Core_ir.CLetRec (binds, _) ->
        List.iter
          (fun (sym, ty, rhs) ->
            let pure = not (body_diverges env rhs ty) in
            add_node ~sym ~body:rhs ~span:Span.dummy ~pure)
          binds
    | _ -> ());
    children discover t
  in
  List.iter
    (fun (d : Core_ir.definition) ->
      match d.Core_ir.def_body with Some b -> discover b | None -> ())
    modul.Core_ir.defs;
  List.iter
    (fun sym -> scan_body an (Hashtbl.find an.nodes sym) (Hashtbl.find an.nodes sym).n_body)
    an.order;
  (* Dependency graph over nodes. *)
  let deps sym =
    let called =
      List.fold_left
        (fun acc e -> if Symbol.equal e.e_src sym then Symbol.Set.add e.e_dst acc else acc)
        Symbol.Set.empty an.edges
    in
    let called =
      List.fold_left
        (fun acc (src, dst) -> if Symbol.equal src sym then Symbol.Set.add dst acc else acc)
        called an.escapes
    in
    List.fold_left
      (fun acc (src, dst) -> if Symbol.equal src sym then Symbol.Set.add dst acc else acc)
      called an.external_div_edges
  in
  let bindings = List.map (fun s -> (s, deps s)) an.order in
  let graph = Dep_dag.of_dependencies bindings in
  let sccs = Dep_dag.sccs graph in
  let by_pair =
    let tbl = Hashtbl.create 32 in
    List.iter (fun ((a, b), l) -> Hashtbl.replace tbl (a, b) l) (closure an);
    tbl
  in
  { an; deps; sccs; by_pair }

let is_cyclic deps = function
  | [ s ] -> Symbol.Set.mem s (deps s)
  | [] -> false
  | _ -> true

let scc_set scc =
  List.fold_left (fun acc s -> Symbol.Set.add s acc) Symbol.Set.empty scc

let find_mats by_pair a b =
  match Hashtbl.find_opt by_pair (a, b) with Some l -> l | None -> []

(* Lee-Jones-Ben-Amram: every idempotent closed size-change graph of an SCC
   must contain a strictly decreasing diagonal entry. *)
let scc_sct_ok an by_pair scc =
  List.for_all
    (fun sym ->
      match Hashtbl.find_opt an.nodes sym with
      | None -> true
      | Some node ->
          List.for_all
            (fun (m, rows, cols) ->
              if rows = node.n_arity && cols = node.n_arity then (
                let squared = compose ~rows ~mid:rows ~cols m m in
                if squared = m then
                  let strict = ref false in
                  for i = 0 to rows - 1 do
                    if m.(i * cols + i) = 2 then strict := true
                  done;
                  !strict
                else true)
              else true)
            (find_mats by_pair sym sym))
    scc

(* ------------------------------------------------------------------ *)
(* Public module check                                                *)
(* ------------------------------------------------------------------ *)

let check_module ?(prior = []) env (modul : Core_ir.modul) =
  let analyzed =
    try build_analysis ~prior env modul
    with Exit ->
      let first =
        match modul.Core_ir.defs with
        | d :: _ -> d.Core_ir.def_span
        | [] -> Span.dummy
      in
      Diagnostic.raise_error Diagnostic.Totality first
        "termination analysis exceeded its size-change graph bound"
  in
  let { an; deps; sccs; by_pair } = analyzed in
  let imported =
    List.concat_map (fun (m : Core_ir.modul) -> m.Core_ir.defs) prior
  in
  let imported_only =
    List.fold_left
      (fun acc (d : Core_ir.definition) -> Symbol.Set.add d.Core_ir.def_sym acc)
      Symbol.Set.empty imported
  in
  let locals =
    List.fold_left
      (fun acc (d : Core_ir.definition) -> Symbol.Set.add d.Core_ir.def_sym acc)
      Symbol.Set.empty modul.Core_ir.defs
  in
  let reported s = not (Symbol.Set.mem s imported_only) || Symbol.Set.mem s locals in
  let recursive_members =
    List.fold_left
      (fun acc scc ->
        if is_cyclic deps scc then
          List.fold_left (fun a s -> Symbol.Set.add s a) acc scc
        else acc)
      Symbol.Set.empty sccs
  in
  let recursive sym = Symbol.Set.mem sym recursive_members in
  (* Higher-order escape of a recursive symbol is unsound. *)
  List.iter
    (fun (src, dst) ->
      if recursive dst && reported src then
        let n = Hashtbl.find an.nodes src in
        Diagnostic.raise_error Diagnostic.Totality n.n_span
          (Printf.sprintf
             "recursive function %s escapes into a higher-order position; \
              structural termination cannot be verified"
             (Symbol.qualified dst)))
    an.escapes;
  (* Explicit total definitions may not call diverging definitions. *)
  let diverging_call_error src_sym dst_sym =
    let src = Hashtbl.find an.nodes src_sym in
    Diagnostic.raise_error Diagnostic.Totality src.n_span
      (Printf.sprintf
         "pure definition %s calls diverging definition %s; it must be \
          declared with [~>]"
         (Symbol.qualified src_sym) (Symbol.qualified dst_sym))
  in
  List.iter
    (fun e ->
      let src = Hashtbl.find an.nodes e.e_src and dst = Hashtbl.find an.nodes e.e_dst in
      if src.n_pure && not dst.n_pure && reported src.n_sym then
        diverging_call_error src.n_sym dst.n_sym)
    an.edges;
  List.iter
    (fun (src_sym, dst_sym) ->
      match Hashtbl.find_opt an.nodes src_sym with
      | Some src when src.n_pure && reported src_sym ->
          diverging_call_error src_sym dst_sym
      | _ -> ())
    an.external_div_edges;
  (* Size-change criterion for every cyclic SCC that does not already declare
     [Div].  Explicit diverging SCCs are accepted and preserve their signature. *)
  List.iter
    (fun scc ->
      if is_cyclic deps scc then
        let diverging =
          List.exists
            (fun s ->
              match Hashtbl.find_opt an.nodes s with
              | Some n -> not n.n_pure
              | None -> false)
            scc
        in
        if not diverging && not (scc_sct_ok an by_pair scc) then
          let sym =
            match List.find_opt reported scc with
            | Some s -> s
            | None -> List.hd scc
          in
          let node = Hashtbl.find an.nodes sym in
          Diagnostic.raise_error Diagnostic.Totality node.n_span
            (Printf.sprintf
               "recursive definition %s has a non-decreasing cycle; \
                structural termination cannot be verified"
               (Symbol.qualified sym)))
    sccs

(* ------------------------------------------------------------------ *)
(* Unannotated SCC inference                                           *)
(* ------------------------------------------------------------------ *)

(* [infer_scc_div env defs] is the unannotated-signature entry point: it runs
   SCT on the given SCC and returns [true] when the elaborated definitions must
   be assigned a [~>] / [~>[E]] signature (an explicit [Div] already present,
   a call to a diverging definition, a higher-order escape, or a failed SCT
   check), and [false] when the SCC can stay total ([->] / [->[E]]). *)
let infer_scc_div env (defs : Core_ir.definition list) =
  let modul = { Core_ir.module_path = []; defs; nominals = [] } in
  let analyzed =
    try Some (build_analysis env modul) with Exit -> None
  in
  match analyzed with
  | None -> true
  | Some { an; deps; sccs; by_pair } ->
      let div = ref Symbol.Set.empty in
      let add s = div := Symbol.Set.add s !div in
      let add_scc scc = List.iter add scc in
      (* Explicit [Div] declarations and calls to already diverging globals. *)
      List.iter
        (fun sym ->
          match Hashtbl.find_opt an.nodes sym with
          | Some n when not n.n_pure -> add sym
          | _ -> ())
        an.order;
      List.iter
        (fun (src, _) -> add src)
        an.external_div_edges;
      (* A higher-order escape of a recursive member makes the SCC fail. *)
      List.iter
        (fun scc ->
          let set = scc_set scc in
          if List.exists (fun (_, dst) -> Symbol.Set.mem dst set) an.escapes then
            add_scc scc)
        sccs;
      (* Fixpoint: failed cyclic SCCs and callers of diverging definitions. *)
      List.iter
        (fun scc ->
          if List.exists (fun s -> Symbol.Set.mem s !div) scc then add_scc scc)
        sccs;
      let changed = ref true in
      while !changed do
        changed := false;
        List.iter
          (fun scc ->
            let has_div = List.exists (fun s -> Symbol.Set.mem s !div) scc in
            if not has_div then
              let cyclic = is_cyclic deps scc in
              let fails = cyclic && not (scc_sct_ok an by_pair scc) in
              let calls_div =
                List.exists
                  (fun s ->
                    Symbol.Set.exists (fun d -> Symbol.Set.mem d !div) (deps s))
                  scc
              in
              if fails || calls_div then (
                add_scc scc;
                changed := true))
          sccs
      done;
      let top_syms =
        List.fold_left
          (fun acc (d : Core_ir.definition) -> Symbol.Set.add d.def_sym acc)
          Symbol.Set.empty defs
      in
      Symbol.Set.exists (fun s -> Symbol.Set.mem s !div) top_syms

(* ------------------------------------------------------------------ *)
(* Lexical-initialization stratification: no_local_closure             *)
(* ------------------------------------------------------------------ *)

let intrinsic_of_nominal env sym =
  match Core_env.find_def env sym with
  | Some { Core_ir.def_intrinsic = Some id; _ } -> Some id
  | _ ->
      Intrinsic_id.Map.fold
        (fun id s acc ->
          match acc with
          | Some _ -> acc
          | None -> if Symbol.equal s sym then Some id else None)
        env.Core_env.intrinsics None

(* Given a zone-normalized type [ty] and a region symbol [s], return whether
   [ty] contains no closure/value that captures [s] behind the pure local
   value-container shells.  Same-region [Cell s a], [MutArray s a] and
   [MutBuf s] shells are stripped recursively; tuples are stripped elementwise;
   pure transparent aliases are unfolded by [Nbe.whnf].  Every remaining inner
   type must satisfy [s \notin FV(inner)]: pure arrows such as [Int -> Int]
   pass, while closures capturing [s], [Ref s a] and existential/GADT shells
   mentioning [s] are rejected. *)
let no_local_closure env s ty =
  let spine tm =
    let rec go acc t =
      match t with Core_ir.CApp (f, _, a) -> go (a :: acc) f | _ -> (t, acc)
    in
    go [] tm
  in
  let same_region arg =
    match Nbe.whnf env arg with
    | Core_ir.CVar v -> Symbol.equal v s
    | _ -> false
  in
  let rec strip depth tm =
    if depth <= 0 then false
    else
      let tm = try Nbe.whnf env tm with Nbe.Out_of_fuel _ -> tm in
      match tm with
      | Core_ir.CTupleTy ts | Core_ir.CTuple ts ->
          List.for_all (strip (depth - 1)) ts
      | _ -> (
          let head, extra = spine tm in
          match head with
          | Core_ir.CTyCon (sym, _, args0) -> (
              let args = args0 @ extra in
              match (intrinsic_of_nominal env sym, args) with
              | Some Intrinsic_id.Ty_cell, [ reg; inner ] when same_region reg ->
                  strip (depth - 1) inner
              | Some Intrinsic_id.Ty_mut_array, [ reg; inner ] when same_region reg ->
                  strip (depth - 1) inner
              | Some Intrinsic_id.Ty_mut_buf, [ reg ] when same_region reg -> true
              | _ -> not (Symbol.Set.mem s (Core_term.free_vars tm)))
          | _ -> not (Symbol.Set.mem s (Core_term.free_vars tm)))
  in
  strip 64 ty

let check_no_local_closure env span s ty =
  if not (no_local_closure env s ty) then
    Diagnostic.raise_error Diagnostic.Totality span
      (Printf.sprintf
         "local allocation payload must not capture region %s (no_local_closure \
          violated)"
         (Symbol.qualified s))
