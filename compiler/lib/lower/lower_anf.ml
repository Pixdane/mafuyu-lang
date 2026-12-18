(* Layer 3 §3: strict left-to-right effectful ANF lowering.

   The pass consumes the timing-preserving erased IR produced by [Erase] and
   emits [Anf_ir.modul].  Key invariants:

   - applications are evaluated strictly left-to-right; a known direct call
     is only batched into one [CCall] when its intermediate partial
     applications are pure (direct lambda spine);
   - immediate `handle` + `\:` fusion collapses
     `(\thunk -> handle thunk () with ...) (\() -> body)` into a single
     in-place [CHandle] with zero closure allocation;
   - remaining local lambdas are lifted to top-level [anf_fun_decl]s; lambdas
     with no free variables become [AGlobal] values (zero closure allocation),
     otherwise [CMakeClosure] captures their resolved free-variable atoms;
   - tail calls in function bodies and join bodies are marked [is_tail = true];
   - every top-level declaration carries a deterministic ABI digest computed
     from its canonicalised `Core_ir` type signature. *)

open Core_ir
open Anf_ir
open Erase

type lctx = {
  cenv : Core_env.t;
  module_path : string list;
  layouts : type_layout Symbol.Map.t;
  vars : anf_atom Symbol.Map.t;
  lifted : anf_fun_decl list ref;
  digests : (Symbol.t, Digest.t) Hashtbl.t;
  arities : (Symbol.t, int) Hashtbl.t;
  intrinsic_arities : (Intrinsic_id.t, int) Hashtbl.t;
  mutable lift_counter : int;
}

let fresh_sym ctx name =
  Symbol.fresh ~module_path:ctx.module_path ~ns:Symbol.Ns_local name

let fresh_var ctx name = fresh_sym ctx name
let fresh_label ctx name = fresh_sym ctx name

let resolve ctx v =
  match Symbol.Map.find_opt v ctx.vars with
  | Some a -> a
  | None -> AVar v

let fresh_lifted ctx prefix =
  let n = ctx.lift_counter in
  ctx.lift_counter <- n + 1;
  fresh_var ctx (Printf.sprintf "%s$%d" prefix n)

let digest_lifted ctx sym =
  Digest.string
    ("lifted:" ^ String.concat "." ctx.module_path ^ ":" ^ sym.Symbol.orig_name)

let register_lifted ctx ~arity (decl : anf_fun_decl) digest =
  ctx.lifted := decl :: !(ctx.lifted);
  Hashtbl.replace ctx.digests decl.sym digest;
  Hashtbl.replace ctx.arities decl.sym arity

(* ------------------------------------------------------------------ *)
(* Canonical signature serialisation for ABI hashes                   *)
(* ------------------------------------------------------------------ *)

let sym_free_name (s : Symbol.t) =
  "g:" ^ Symbol.qualified s ^ "@" ^ string_of_int s.hygiene_scope

let bound_index env s =
  let rec go i = function
    | [] -> None
    | x :: xs -> if Symbol.equal x s then Some i else go (i + 1) xs
  in
  go 0 env

let sym_name env s =
  match bound_index env s with
  | Some i -> "b" ^ string_of_int i
  | None -> sym_free_name s

let add buf s =
  Buffer.add_string buf s;
  Buffer.add_char buf '|'

let serialize_level env buf l =
  let nf = Core_term.level_nf l in
  add buf ("lc" ^ string_of_int nf.nf_const);
  List.iter
    (fun (v, k) ->
      add buf (sym_name env v ^ "^" ^ string_of_int k))
    nf.nf_atoms

let serialize_sort env buf = function
  | SType l ->
      add buf "st";
      serialize_level env buf l
  | STrait l ->
      add buf "sr";
      serialize_level env buf l
  | SEffect -> add buf "se"
  | SEffects -> add buf "ses"
  | SLevel -> add buf "sl"

let rec serialize_row env buf (r : eff_row) =
  add buf "row";
  List.iter (fun t -> serialize_tm env buf t) r.eff_items;
  match r.eff_tail with
  | None -> add buf "closed"
  | Some v ->
      add buf "tail";
      add buf (sym_name env v)

and serialize_binder env buf (b : binder) =
  add buf (match b.qty with QZero -> "q0" | QOmega -> "qw");
  add buf
    (match b.info with
    | BExplicit -> "ex"
    | BImplicit -> "im"
    | BDict -> "di");
  serialize_tm env buf b.ty

and serialize_literal buf (l : Literal.t) =
  match l with
  | Literal.LUnit -> add buf "unit"
  | Literal.LBool b -> add buf (if b then "true" else "false")
  | Literal.LNat z -> add buf ("nat" ^ Z.to_string z)
  | Literal.LInt i -> add buf ("int" ^ Int64.to_string i)
  | Literal.LFloat f -> add buf ("flt" ^ Int64.to_string (Int64.bits_of_float f))
  | Literal.LChar c -> add buf ("chr" ^ string_of_int (Uchar.to_int c))
  | Literal.LString s -> add buf ("str" ^ string_of_int (String.length s) ^ ":" ^ s)

and serialize_tm env buf (tm : Core_ir.tm) =
  match tm with
  | CVar v -> add buf ("v" ^ sym_name env v)
  | CGlobal (s, lvls) ->
      add buf ("g" ^ sym_free_name s);
      List.iter (fun l -> serialize_level env buf l) lvls
  | CSort s ->
      add buf "sort";
      serialize_sort env buf s
  | CEffRow r ->
      add buf "eff";
      serialize_row env buf r
  | CLit l ->
      add buf "lit";
      serialize_literal buf l
  | CPi (b, eff, ret) ->
      add buf "pi";
      serialize_binder env buf b;
      serialize_row env buf eff;
      serialize_tm (b.var :: env) buf ret
  | CLam (b, body) ->
      add buf "lam";
      serialize_binder env buf b;
      serialize_tm (b.var :: env) buf body
  | CApp (f, q, a) ->
      add buf "app";
      add buf (match q with QZero -> "q0" | QOmega -> "qw");
      serialize_tm env buf f;
      serialize_tm env buf a
  | CLet { var; qty; ty; rhs; body } ->
      add buf "let";
      add buf (match qty with QZero -> "q0" | QOmega -> "qw");
      serialize_tm env buf ty;
      serialize_tm env buf rhs;
      serialize_tm (var :: env) buf body
  | CLetRec (bindings, body) ->
      add buf "letrec";
      let vars = List.map (fun (v, _, _) -> v) bindings in
      List.iter
        (fun (_, ty, rhs) ->
          serialize_tm env buf ty;
          serialize_tm (vars @ env) buf rhs)
        bindings;
      serialize_tm (vars @ env) buf body
  | CJoin j ->
      add buf "join";
      add buf (sym_free_name j.label);
      let binders =
        List.map
          (fun (v, q, ty) -> { var = v; qty = q; info = BExplicit; ty })
          j.params
      in
      let penv =
        List.fold_left (fun e (b : binder) -> b.var :: e) env binders
      in
      List.iter (fun (b : binder) -> serialize_binder env buf b) binders;
      serialize_tm env buf j.join_ty;
      serialize_row env buf j.join_eff;
      serialize_tm penv buf j.join_body;
      serialize_tm env buf j.rest
  | CJump (label, args) ->
      add buf "jump";
      add buf (sym_free_name label);
      List.iter (serialize_tm env buf) args
  | CTupleTy xs ->
      add buf "tuple_ty";
      List.iter (serialize_tm env buf) xs
  | CTuple xs ->
      add buf "tuple";
      List.iter (serialize_tm env buf) xs
  | CTupleProj (t, idx) ->
      add buf "tproj";
      add buf (string_of_int idx);
      serialize_tm env buf t
  | CTyCon (s, lvls, args) ->
      add buf ("tycon" ^ sym_free_name s);
      List.iter (fun l -> serialize_level env buf l) lvls;
      List.iter (serialize_tm env buf) args
  | CDataCon (s, indices, payload) ->
      add buf ("datacon" ^ sym_free_name s);
      List.iter (serialize_tm env buf) indices;
      List.iter (serialize_tm env buf) payload
  | CStruct (s, indices, fields) ->
      add buf ("struct" ^ sym_free_name s);
      List.iter (serialize_tm env buf) indices;
      List.iter (serialize_tm env buf) fields
  | CProj { target; struct_sym; field_idx } ->
      add buf "proj";
      add buf (sym_free_name struct_sym);
      add buf (string_of_int field_idx);
      serialize_tm env buf target
  | CMatch m ->
      add buf "match";
      serialize_tm env buf m.scrut;
      serialize_tm env buf m.scrut_ty;
      serialize_tm env buf m.motive;
      List.iter
        (fun (br : c_branch) ->
          add buf ("ctor" ^ sym_free_name br.ctor_sym);
          let vars = List.map (fun (v, _, _) -> v) br.bound_vars in
          List.iter
            (fun (v, q, ty) ->
              add buf (match q with QZero -> "q0" | QOmega -> "qw");
              add buf (sym_name env v);
              serialize_tm env buf ty)
            br.bound_vars;
          serialize_tm (vars @ env) buf br.rhs)
        m.branches;
      List.iter
        (fun (s, w) ->
          add buf ("imp" ^ sym_free_name s);
          add buf
            (match w with
            | WDisjoint_ctor -> "disjoint"
            | WDecide_contra -> "decide"))
        m.impossible_ctors
  | CMatchLit m ->
      add buf "match_lit";
      serialize_tm env buf m.scrut;
      serialize_tm env buf m.ty;
      List.iter
        (fun (l, rhs) ->
          serialize_literal buf l;
          serialize_tm env buf rhs)
        m.cases;
      serialize_tm env buf m.default
  | CPerform p ->
      add buf "perform";
      add buf (sym_free_name p.eff_sym);
      add buf (string_of_int p.op_idx);
      List.iter (serialize_tm env buf) p.eff_args;
      List.iter (serialize_tm env buf) p.args
  | CHandle h ->
      add buf "handle";
      serialize_tm env buf h.body;
      serialize_tm env buf h.body_ty;
      serialize_tm env buf h.ans_ty;
      List.iter
        (fun (eh : c_eff_handler) ->
          add buf "handler";
          add buf
            (match eh.tier with
            | HTier_tail_ops -> "tail_ops"
            | HTier_abort -> "abort"
            | HTier_ctl_scoped -> "ctl_scoped"
            | HTier_ctl_detached -> "ctl_detached");
          add buf (sym_free_name eh.eff_sym);
          List.iter (serialize_tm env buf) eh.eff_args;
          List.iter
            (fun (op : c_handler_op) ->
              add buf (string_of_int op.op_idx);
              let kvar, kty =
                match op.k_mode with
                | KUnused -> (None, None)
                | KTail (v, ty) -> (Some v, Some ty)
                | KScoped (v, ty) -> (Some v, Some ty)
                | KDetached (v, ty) -> (Some v, Some ty)
              in
              let params = List.map fst op.params in
              let vars = params @ (match kvar with Some v -> [ v ] | None -> []) in
              let oenv = vars @ env in
              List.iter
                (fun (v, ty) ->
                  add buf (sym_name env v);
                  serialize_tm env buf ty)
                op.params;
              (match (kvar, kty) with
              | Some v, Some ty ->
                  add buf (sym_name env v);
                  serialize_tm env buf ty
              | _ -> ());
              serialize_tm oenv buf op.body)
            eh.ops)
        h.handlers;
      add buf (sym_name env h.ret_var);
      serialize_tm (h.ret_var :: env) buf h.ret_body
  | CMask m ->
      add buf "mask";
      add buf (string_of_int m.skip);
      add buf (sym_free_name m.eff_sym);
      List.iter (serialize_tm env buf) m.eff_args;
      serialize_tm env buf m.body
  | CIntrinsic (id, lvls, args) ->
      add buf ("intr" ^ Intrinsic_id.to_string id);
      List.iter (fun l -> serialize_level env buf l) lvls;
      List.iter (serialize_tm env buf) args

let abi_hash_of_ty tm =
  let buf = Buffer.create 128 in
  serialize_tm [] buf tm;
  Digest.string (Buffer.contents buf)

(* ------------------------------------------------------------------ *)
(* Context setup and queries                                          *)
(* ------------------------------------------------------------------ *)

let core_direct_arity tm =
  let rec go n tm =
    match tm with
    | CLam (b, body) -> go (if b.qty = QOmega then n + 1 else n) body
    | _ -> n
  in
  go 0 tm

let e_direct_arity tm =
  let rec go n = function
    | ELam (_, body) -> go (n + 1) body
    | _ -> n
  in
  go 0 tm

let make_ctx env (em : e_modul) =
  let layouts =
    List.fold_left
      (fun m (sym, layout) -> Symbol.Map.add sym layout m)
      Symbol.Map.empty em.emod_layouts
  in
  let ctx =
    {
      cenv = env;
      module_path = em.emod_path;
      layouts;
      vars = Symbol.Map.empty;
      lifted = ref [];
      digests = Hashtbl.create 64;
      arities = Hashtbl.create 64;
      intrinsic_arities = Hashtbl.create 32;
      lift_counter = 0;
    }
  in
  List.iter
    (fun (d : e_def) ->
      let digest = abi_hash_of_ty d.ed_ty in
      Hashtbl.replace ctx.digests d.ed_sym digest;
      Hashtbl.replace ctx.arities d.ed_sym (e_direct_arity d.ed_body);
      match d.ed_kind with
      | EDef_state_init state_sym ->
          Hashtbl.replace ctx.digests state_sym digest;
          Hashtbl.replace ctx.arities state_sym 0
      | EDef_runtime -> ())
    em.emod_defs;
  ctx

let digest_of_ctx ctx sym =
  match Hashtbl.find_opt ctx.digests sym with
  | Some d -> d
  | None ->
      let d =
        match Core_env.find_def ctx.cenv sym with
        | Some d -> abi_hash_of_ty d.def_ty
        | None -> Digest.string (Symbol.qualified sym)
      in
      Hashtbl.replace ctx.digests sym d;
      d

let arity_of_ctx ctx sym =
  match Hashtbl.find_opt ctx.arities sym with
  | Some n -> n
  | None ->
      let n =
        match Core_env.find_def ctx.cenv sym with
        | Some d -> (
            match d.def_body with
            | Some body -> core_direct_arity body
            | None -> 0)
        | None -> 0
      in
      Hashtbl.replace ctx.arities sym n;
      n

let is_level_binder env (b : binder) =
  match Nbe.whnf env b.ty with
  | CSort SLevel -> true
  | _ -> false

let intrinsic_arity ctx id =
  match Hashtbl.find_opt ctx.intrinsic_arities id with
  | Some n -> n
  | None ->
      let n =
        match Core_env.intrinsic ctx.cenv id with
        | None -> 0
        | Some sym -> (
            match Core_env.find_def ctx.cenv sym with
            | None -> 0
            | Some d ->
                let rec go ty =
                  match Nbe.whnf ctx.cenv ty with
                  | CPi (b, _, ret) ->
                      if is_level_binder ctx.cenv b then go ret
                      else (if b.qty = QOmega then 1 else 0) + go ret
                  | _ -> 0
                in
                go d.def_ty)
      in
      Hashtbl.replace ctx.intrinsic_arities id n;
      n

let peel_elams tm =
  let rec go acc = function
    | ELam (p, body) -> go (p :: acc) body
    | rest -> (List.rev acc, rest)
  in
  go [] tm

let flatten_eapp tm =
  let rec go acc = function
    | EApp (f, a) -> go (a :: acc) f
    | head -> (head, acc)
  in
  go [] tm

let split_n n xs =
  let rec go n acc = function
    | [] -> (List.rev acc, [])
    | rest when n <= 0 -> (List.rev acc, rest)
    | x :: xs' -> go (n - 1) (x :: acc) xs'
  in
  go n [] xs

(* ------------------------------------------------------------------ *)
(* Lowering                                                           *)
(* ------------------------------------------------------------------ *)

let rec lower_c (ctx : lctx) ~tail (e : e_tm) (k : anf_atom -> anf_expr) :
    anf_expr =
  match e with
  | EVar v -> k (resolve ctx v)
  | ELit l -> k (ALit l)
  | ENatZero -> k (ALit (Literal.LNat Z.zero))
  | ENatSucc e1 ->
      lower_c ctx ~tail:false e1 (fun a ->
          match a with
          | ALit (Literal.LNat n) -> k (ALit (Literal.LNat (Z.succ n)))
          | _ ->
              let tmp = fresh_var ctx "nat_succ" in
              ALet (tmp, CNatSucc a, k (AVar tmp)))
  | EGlobal sym -> k (AGlobal (sym, digest_of_ctx ctx sym))
  | EIntrinsicRef id -> lower_intrinsic_ref ctx id k
  | EIntrinsic (id, args) -> lower_intrinsic_app ctx ~tail id args k
  | EApp _ -> lower_eapp ctx ~tail e k
  | ELet (v, rhs, body) ->
      lower_c ctx ~tail:false rhs (fun a ->
          let vars = Symbol.Map.add v a ctx.vars in
          lower_c { ctx with vars } ~tail body k)
  | ELam _ -> lower_lambda_value ctx e k
  | ELetRec (binds, body) -> lower_letrec ctx ~tail binds body k
  | EJoin { label; params; join_body; rest } ->
      let jb = lower_c ctx ~tail join_body k in
      let rest_e = lower_c ctx ~tail rest k in
      AJoin { label; params; join_body = jb; rest = rest_e }
  | EJump (label, args) ->
      lower_atoms ctx args (fun atoms -> AJump (label, atoms))
  | ETuple es ->
      lower_atoms ctx es (fun atoms ->
          let tmp = fresh_var ctx "tuple" in
          ALet (tmp, CMakeTuple atoms, k (AVar tmp)))
  | ETupleProj (t, idx) ->
      lower_c ctx ~tail:false t (fun a ->
          let tmp = fresh_var ctx "tproj" in
          ALet (tmp, CTupleProj { target = a; idx }, k (AVar tmp)))
  | EStruct (sym, args) ->
      lower_atoms ctx args (fun atoms ->
          let tmp = fresh_var ctx "struct" in
          ALet (tmp, CMakeStruct (sym, atoms), k (AVar tmp)))
  | EProj { target; idx; unboxed } ->
      lower_c ctx ~tail:false target (fun a ->
          if unboxed then k a
          else
            let tmp = fresh_var ctx "field" in
            ALet (tmp, CField { target = a; idx; unboxed = false }, k (AVar tmp)))
  | ECtor { ctor; nominal = _; tag; unboxed; args } ->
      lower_atoms ctx args (fun atoms ->
          let tmp = fresh_var ctx "ctor" in
          ALet (tmp, CMakeCtor { ctor; tag; unboxed; args = atoms }, k (AVar tmp)))
  | EPerform { eff_sym; op_idx; args } ->
      lower_atoms ctx args (fun atoms ->
          let tmp = fresh_var ctx "perform" in
          ALet (tmp, CPerform { eff_sym; op_idx; args = atoms }, k (AVar tmp)))
  | EMatch m -> lower_match ctx ~tail m k
  | EMatchLit m ->
      lower_match_lit ctx ~tail m.ml_scrut m.ml_cases m.ml_default k
  | EMatchNat m ->
      lower_match_nat ctx ~tail m.mn_scrut m.mn_zero_case m.mn_succ_var
        m.mn_succ_case k
  | EHandle h -> lower_handle_bundle ctx ~body_ctx:ctx ~tail h h.ebody k
  | EMask { skip; eff_sym; body } ->
      let thunk =
        match body with
        | ELam _ -> body
        | _ ->
            let u = fresh_var ctx "unit" in
            ELam (u, EApp (body, ELit Literal.LUnit))
      in
      let fn_sym, captures = lift_lambda_decl ctx thunk in
      let tmp = fresh_var ctx "mask" in
      ALet
        ( tmp,
          CMask { skip; eff_sym; body_fn = fn_sym; captures },
          k (AVar tmp) )
  | ETypeTerm ->
      failwith "lower_anf: type-level term reached runtime lowering"

and lower_atoms ctx es k =
  match es with
  | [] -> k []
  | e :: rest ->
      lower_c ctx ~tail:false e (fun a ->
          lower_atoms ctx rest (fun atoms -> k (a :: atoms)))

and lower_lambda_value ctx e k =
  let fn_sym, captures = lift_lambda_decl ctx e in
  if captures = [] then k (AGlobal (fn_sym, digest_lifted ctx fn_sym))
  else
    let tmp = fresh_var ctx "closure" in
    ALet (tmp, CMakeClosure { fn = fn_sym; captures }, k (AVar tmp))

and lift_lambda_decl ctx e_lam =
  let params, body = peel_elams e_lam in
  let caps = Symbol.Set.elements (free_vars_e e_lam) in
  let cap_atoms = List.map (fun v -> resolve ctx v) caps in
  let fn_sym = fresh_lifted ctx "lambda" in
  let cap_params =
    List.map (fun (v : Symbol.t) -> fresh_var ctx (v.orig_name ^ "$cap")) caps
  in
  let vars =
    List.fold_left2
      (fun m v p -> Symbol.Map.add v (AVar p) m)
      Symbol.Map.empty caps cap_params
  in
  let body_anf =
    lower_c { ctx with vars } ~tail:true body (fun a -> AReturn a)
  in
  let digest = digest_lifted ctx fn_sym in
  let decl =
    {
      sym = fn_sym;
      abi_hash = digest;
      params = cap_params @ params;
      body = body_anf;
    }
  in
  register_lifted ctx ~arity:(List.length params) decl digest;
  (fn_sym, cap_atoms)

and lower_letrec ctx ~tail binds body k =
  let group_vars = List.map fst binds in
  let group_set = Symbol.Set.of_list group_vars in
  let rhs_free =
    List.fold_left
      (fun acc (_, rhs) -> Symbol.Set.union acc (free_vars_e rhs))
      Symbol.Set.empty binds
  in
  let outer_caps = Symbol.Set.elements (Symbol.Set.diff rhs_free group_set) in
  let cap_atoms = List.map (resolve ctx) outer_caps in
  let bindings =
    List.map
      (fun (v, rhs) ->
        match rhs with
        | ELam _ ->
            let params, body = peel_elams rhs in
            let fn_sym =
              fresh_lifted ctx ("letrec_" ^ v.Symbol.orig_name)
            in
            (v, params, body, fn_sym)
        | _ -> failwith "lower_anf: local recursive binding is not a lambda")
      binds
  in
  List.iter
    (fun (_, params, _, fn_sym) ->
      let digest = digest_lifted ctx fn_sym in
      Hashtbl.replace ctx.digests fn_sym digest;
      Hashtbl.replace ctx.arities fn_sym (List.length params))
    bindings;
  let lifted =
    List.map
      (fun (v, params, body, fn_sym) ->
        let cap_params =
          List.map
            (fun (cv : Symbol.t) -> fresh_var ctx (cv.orig_name ^ "$cap"))
            outer_caps
        in
        let cap_map =
          List.fold_left2
            (fun m cv cp -> Symbol.Map.add cv (AVar cp) m)
            Symbol.Map.empty outer_caps cap_params
        in
        let ctx_fn, wrap_body =
          if outer_caps = [] then
            let vars =
              List.fold_left
                (fun m (g, _, _, gsym) ->
                  Symbol.Map.add g
                    (AGlobal (gsym, digest_lifted ctx gsym))
                    m)
                cap_map bindings
            in
            ({ ctx with vars }, fun x -> x)
          else
            let selfs =
              List.map
                (fun (g, _, _, gsym) ->
                  let sym = fresh_var ctx (g.Symbol.orig_name ^ "$self") in
                  (g, gsym, sym))
                bindings
            in
            let vars =
              List.fold_left
                (fun m (g, _, sym) -> Symbol.Map.add g (AVar sym) m)
                cap_map selfs
            in
            let wrap body_anf =
              List.fold_right
                (fun (_, gsym, sym) acc ->
                  ALet
                    ( sym,
                      CMakeClosure
                        {
                          fn = gsym;
                          captures =
                            List.map (fun (cp : Symbol.t) -> AVar cp) cap_params;
                        },
                      acc ))
                selfs body_anf
            in
            ({ ctx with vars }, wrap)
        in
        let body_anf =
          lower_c ctx_fn ~tail:true body (fun a -> AReturn a)
        in
        let body_anf = wrap_body body_anf in
        let digest = digest_lifted ctx fn_sym in
        let decl =
          {
            sym = fn_sym;
            abi_hash = digest;
            params = cap_params @ params;
            body = body_anf;
          }
        in
        register_lifted ctx ~arity:(List.length params) decl digest;
        (v, fn_sym))
      bindings
  in
  if outer_caps = [] then
    let vars =
      List.fold_left
        (fun m (v, fn_sym) ->
          Symbol.Map.add v (AGlobal (fn_sym, digest_lifted ctx fn_sym)) m)
        ctx.vars lifted
    in
    lower_c { ctx with vars } ~tail body k
  else
    let ctx_body =
      {
        ctx with
        vars =
          List.fold_left
            (fun m (v, _) -> Symbol.Map.remove v m)
            ctx.vars lifted;
      }
    in
    let body_anf = lower_c ctx_body ~tail body k in
    List.fold_right
      (fun (v, fn_sym) acc ->
        ALet
          (v, CMakeClosure { fn = fn_sym; captures = cap_atoms }, acc))
      lifted body_anf

and lower_eapp ctx ~tail e k =
  let head, args = flatten_eapp e in
  match try_handle_fusion head args with
  | Some (unit_pat, inner, h) ->
      let body_ctx =
        { ctx with vars = Symbol.Map.add unit_pat (ALit Literal.LUnit) ctx.vars }
      in
      lower_handle_bundle ctx ~body_ctx ~tail h inner k
  | None -> (
      match head with
      | ELam _ ->
          let params, body = peel_elams head in
          let consumed, rest = split_n (List.length params) args in
          lower_atoms ctx consumed (fun atoms ->
              let vars =
                List.fold_left2
                  (fun m p a -> Symbol.Map.add p a m)
                  ctx.vars params atoms
              in
              let ctx' = { ctx with vars } in
              if rest = [] then lower_c ctx' ~tail body k
              else
                lower_c ctx' ~tail:false body (fun fn_atom ->
                    apply_known_or_seq ctx ~tail fn_atom None rest k))
      | EIntrinsicRef id -> lower_intrinsic_app ctx ~tail id args k
      | EIntrinsic _ ->
          lower_c ctx ~tail:false head (fun fn_atom ->
              apply_sequential ctx ~tail fn_atom args k)
      | EGlobal sym ->
          apply_known_or_seq ctx ~tail
            (AGlobal (sym, digest_of_ctx ctx sym))
            (Some sym) args k
      | EVar v -> (
          match resolve ctx v with
          | AGlobal (sym, _) as a ->
              apply_known_or_seq ctx ~tail a (Some sym) args k
          | a -> apply_known_or_seq ctx ~tail a None args k)
      | _ ->
          lower_c ctx ~tail:false head (fun fn_atom ->
              match fn_atom with
              | AGlobal (sym, _) ->
                  apply_known_or_seq ctx ~tail fn_atom (Some sym) args k
              | _ -> apply_sequential ctx ~tail fn_atom args k))

and apply_known_or_seq ctx ~tail fn_atom sym_opt args k =
  let n = match sym_opt with Some s -> arity_of_ctx ctx s | None -> 0 in
  let len = List.length args in
  if n > 0 && len > 0 then
    if len <= n then
      lower_atoms ctx args (fun atoms -> emit_call ctx ~tail fn_atom atoms k)
    else
      let first, rest = split_n n args in
      lower_atoms ctx first (fun atoms ->
          let tmp = fresh_var ctx "call" in
          ALet
            ( tmp,
              CCall { fn = fn_atom; args = atoms; is_tail = false },
              apply_sequential ctx ~tail (AVar tmp) rest k ))
  else apply_sequential ctx ~tail fn_atom args k

and emit_call ctx ~tail fn_atom args_atoms k =
  let tmp = fresh_var ctx "call" in
  ALet (tmp, CCall { fn = fn_atom; args = args_atoms; is_tail = tail }, k (AVar tmp))

and apply_sequential ctx ~tail fn_atom args k =
  match args with
  | [] -> k fn_atom
  | [ a ] ->
      lower_c ctx ~tail:false a (fun a_atom ->
          emit_call ctx ~tail fn_atom [ a_atom ] k)
  | a :: rest ->
      lower_c ctx ~tail:false a (fun a_atom ->
          let tmp = fresh_var ctx "call" in
          ALet
            ( tmp,
              CCall { fn = fn_atom; args = [ a_atom ]; is_tail = false },
              apply_sequential ctx ~tail (AVar tmp) rest k ))

and lower_intrinsic_ref ctx id k =
  let n = intrinsic_arity ctx id in
  if n = 0 then
    let tmp = fresh_var ctx "intrinsic" in
    ALet (tmp, CIntrinsic (id, []), k (AVar tmp))
  else lower_intrinsic_partial ctx id [] k

and lower_intrinsic_app ctx ~tail id args k =
  let n = intrinsic_arity ctx id in
  if n = 0 then
    lower_atoms ctx args (fun atoms ->
        let tmp = fresh_var ctx "intrinsic" in
        ALet (tmp, CIntrinsic (id, atoms), k (AVar tmp)))
  else
    let len = List.length args in
    if len <= n then
      lower_atoms ctx args (fun atoms ->
          if len = n then
            let tmp = fresh_var ctx "intrinsic" in
            ALet (tmp, CIntrinsic (id, atoms), k (AVar tmp))
          else lower_intrinsic_partial ctx id atoms k)
    else
      let first, rest = split_n n args in
      lower_atoms ctx first (fun atoms ->
          let tmp = fresh_var ctx "intrinsic" in
          ALet
            ( tmp,
              CIntrinsic (id, atoms),
              apply_sequential ctx ~tail (AVar tmp) rest k ))

and lower_intrinsic_partial ctx id atoms k =
  let n = intrinsic_arity ctx id in
  let klen = List.length atoms in
  if klen >= n then
    let tmp = fresh_var ctx "intrinsic" in
    ALet (tmp, CIntrinsic (id, atoms), k (AVar tmp))
  else
    let rem = n - klen in
    let fn_sym = fresh_lifted ctx "intrinsic" in
    let rem_params =
      List.init rem (fun i -> fresh_var ctx ("arg" ^ string_of_int i))
    in
    if klen = 0 then begin
      let tmpb = fresh_var ctx "intrinsic" in
      let body =
        ALet
          ( tmpb,
            CIntrinsic (id, List.map (fun p -> AVar p) rem_params),
            AReturn (AVar tmpb) )
      in
      let digest = digest_lifted ctx fn_sym in
      let decl =
        {
          sym = fn_sym;
          abi_hash = digest;
          params = rem_params;
          body;
        }
      in
      register_lifted ctx ~arity:rem decl digest;
      k (AGlobal (fn_sym, digest))
    end
    else begin
      let cap_params =
        List.init klen (fun i -> fresh_var ctx ("cap" ^ string_of_int i))
      in
      let all_params = cap_params @ rem_params in
      let tmpb = fresh_var ctx "intrinsic" in
      let body =
        ALet
          ( tmpb,
            CIntrinsic (id, List.map (fun p -> AVar p) all_params),
            AReturn (AVar tmpb) )
      in
      let digest = digest_lifted ctx fn_sym in
      let decl =
        {
          sym = fn_sym;
          abi_hash = digest;
          params = all_params;
          body;
        }
      in
      register_lifted ctx ~arity:rem decl digest;
      let tmp = fresh_var ctx "closure" in
      ALet (tmp, CMakeClosure { fn = fn_sym; captures = atoms }, k (AVar tmp))
    end

and lower_handle_bundle ctx ~body_ctx ~tail h body_e k =
  let body_expr = lower_c body_ctx ~tail:false body_e (fun a -> AReturn a) in
  let ctx_ret =
    { ctx with vars = Symbol.Map.remove h.eret_var ctx.vars }
  in
  let ret_expr = lower_c ctx_ret ~tail h.eret_expr (fun a -> AReturn a) in
  let handlers =
    List.map
      (fun (eh : e_eff_handler) ->
        let ops =
          List.map
            (fun (op : e_handler_op) ->
              let kvar =
                match op.k_kind with
                | Anf_k_unused -> []
                | Anf_k_tail v | Anf_k_scoped v | Anf_k_detached v -> [ v ]
              in
              let ctx_op =
                {
                  ctx with
                  vars =
                    List.fold_left
                      (fun m v -> Symbol.Map.remove v m)
                      ctx.vars (op.op_params @ kvar);
                }
              in
              let op_body =
                lower_c ctx_op ~tail op.op_body (fun a -> AReturn a)
              in
              {
                op_idx = op.op_idx;
                k_kind = op.k_kind;
                params = op.op_params;
                op_body;
              })
            eh.hops
        in
        { tier = eh.htier; eff_sym = eh.heff_sym; ops })
      h.ehandlers
  in
  let bundle =
    {
      handlers;
      body_expr;
      ret_var = h.eret_var;
      ret_expr;
    }
  in
  let tmp = fresh_var ctx "handle" in
  ALet (tmp, CHandle bundle, k (AVar tmp))

and try_handle_fusion head args =
  match (head, args) with
  | ELam (thunk_var, EHandle h), [ ELam (unit_pat, inner) ] ->
      let body_ok =
        match h.ebody with
        | EApp (EVar v, ELit Literal.LUnit) -> Symbol.equal v thunk_var
        | _ -> false
      in
      let used_elsewhere =
        Symbol.Set.mem thunk_var (free_vars_e h.eret_expr)
        || List.exists
             (fun (eh : e_eff_handler) ->
               List.exists
                 (fun (op : e_handler_op) ->
                   Symbol.Set.mem thunk_var (free_vars_e op.op_body))
                 eh.hops)
             h.ehandlers
      in
      if body_ok && not used_elsewhere then Some (unit_pat, inner, h) else None
  | _ -> None

and lower_match ctx ~tail (m : e_match) k =
  lower_c ctx ~tail:false m.em_scrut (fun scrut ->
      let layout = Symbol.Map.find_opt m.em_nominal ctx.layouts in
      match layout with
      | Some Unboxed_single -> (
          match m.em_cases with
          | [ c ] ->
              let ctx_case =
                {
                  ctx with
                  vars =
                    List.fold_left
                      (fun mm v -> Symbol.Map.remove v mm)
                      ctx.vars c.mc_vars;
                }
              in
              let ctx_case =
                match c.mc_vars with
                | [ v ] ->
                    {
                      ctx_case with
                      vars = Symbol.Map.add v scrut ctx_case.vars;
                    }
                | [] -> ctx_case
                | _ ->
                    failwith
                      "lower_anf: unboxed enum branch binds multiple variables"
              in
              lower_c ctx_case ~tail c.mc_rhs k
          | [] -> (
              match m.em_default with
              | Some d -> lower_c ctx ~tail d k
              | None -> failwith "lower_anf: empty unboxed enum match")
          | _ ->
              failwith
                "lower_anf: unboxed enum has more than one constructor branch")
      | _ -> lower_match_switch ctx ~tail m scrut k)

and lower_match_switch ctx ~tail (m : e_match) scrut k =
  let make_branch ~tail_mode c cont =
    let ctx_case =
      {
        ctx with
        vars =
          List.fold_left
            (fun mm v -> Symbol.Map.remove v mm)
            ctx.vars c.mc_vars;
      }
    in
    let rec bind idx vars =
      match vars with
      | [] -> lower_c ctx_case ~tail:tail_mode c.mc_rhs cont
      | v :: vs ->
          let rest = bind (idx + 1) vs in
          ALet
            ( v,
              CCtorField
                {
                  target = scrut;
                  ctor_tag = c.mc_tag;
                  idx;
                  unboxed = false;
                },
              rest )
    in
    bind 0 c.mc_vars
  in
  let sorted_cases =
    List.sort
      (fun (a : e_match_case) b -> Int.compare a.mc_tag b.mc_tag)
      m.em_cases
  in
  if tail then
    let cases =
      List.map
        (fun c ->
          (c.mc_tag, make_branch ~tail_mode:true c (fun a -> AReturn a)))
        sorted_cases
    in
    let default =
      Option.map
        (fun d -> lower_c ctx ~tail:true d (fun a -> AReturn a))
        m.em_default
    in
    ASwitch { scrut; cases; default }
  else
    let lbl = fresh_label ctx "match" in
    let r = fresh_var ctx "match" in
    let cases =
      List.map
        (fun c ->
          ( c.mc_tag,
            make_branch ~tail_mode:false c (fun a -> AJump (lbl, [ a ])) ))
        sorted_cases
    in
    let default =
      Option.map
        (fun d -> lower_c ctx ~tail:false d (fun a -> AJump (lbl, [ a ])))
        m.em_default
    in
    AJoin
      {
        label = lbl;
        params = [ r ];
        join_body = k (AVar r);
        rest = ASwitch { scrut; cases; default };
      }

and lower_match_lit ctx ~tail scrut cases default k =
  lower_c ctx ~tail:false scrut (fun scrut_atom ->
      if tail then
        let cases_e =
          List.map
            (fun (lit, rhs) ->
              (lit, lower_c ctx ~tail:true rhs (fun a -> AReturn a)))
            cases
        in
        let default_e = lower_c ctx ~tail:true default (fun a -> AReturn a) in
        ASwitchLit { scrut = scrut_atom; cases = cases_e; default = Some default_e }
      else
        let lbl = fresh_label ctx "match_lit" in
        let r = fresh_var ctx "match_lit" in
        let cases_e =
          List.map
            (fun (lit, rhs) ->
              ( lit,
                lower_c ctx ~tail:false rhs (fun a -> AJump (lbl, [ a ])) ))
            cases
        in
        let default_e =
          lower_c ctx ~tail:false default (fun a -> AJump (lbl, [ a ]))
        in
        AJoin
          {
            label = lbl;
            params = [ r ];
            join_body = k (AVar r);
            rest =
              ASwitchLit
                {
                  scrut = scrut_atom;
                  cases = cases_e;
                  default = Some default_e;
                };
          })

and lower_match_nat ctx ~tail scrut zero_case succ_var succ_case k =
  lower_c ctx ~tail:false scrut (fun scrut_atom ->
      let ctx_succ =
        { ctx with vars = Symbol.Map.remove succ_var ctx.vars }
      in
      if tail then
        let zero_e = lower_c ctx ~tail:true zero_case (fun a -> AReturn a) in
        let succ_e = lower_c ctx_succ ~tail:true succ_case (fun a -> AReturn a) in
        ASwitchNat
          {
            scrut = scrut_atom;
            zero_case = zero_e;
            succ_var;
            succ_case = succ_e;
          }
      else
        let lbl = fresh_label ctx "match_nat" in
        let r = fresh_var ctx "match_nat" in
        let zero_e =
          lower_c ctx ~tail:false zero_case (fun a -> AJump (lbl, [ a ]))
        in
        let succ_e =
          lower_c ctx_succ ~tail:false succ_case (fun a -> AJump (lbl, [ a ]))
        in
        AJoin
          {
            label = lbl;
            params = [ r ];
            join_body = k (AVar r);
            rest =
              ASwitchNat
                {
                  scrut = scrut_atom;
                  zero_case = zero_e;
                  succ_var;
                  succ_case = succ_e;
                };
          })

and lower_module env (m : Core_ir.modul) : modul =
  let em = Erase.erase_module env m in
  let ctx = make_ctx env em in
  let funs = ref [] in
  let states = ref [] in
  List.iter
    (fun (d : e_def) ->
      match d.ed_kind with
      | EDef_state_init state_sym ->
          let init_body =
            lower_c ctx ~tail:true d.ed_body (fun a -> AReturn a)
          in
          let digest = digest_of_ctx ctx state_sym in
          states := (state_sym, digest, init_body) :: !states
      | EDef_runtime ->
          let params, body_e = peel_elams d.ed_body in
          let body = lower_c ctx ~tail:true body_e (fun a -> AReturn a) in
          let digest = digest_of_ctx ctx d.ed_sym in
          let decl =
            { sym = d.ed_sym; abi_hash = digest; params; body }
          in
          funs := decl :: !funs)
    em.emod_defs;
  let lifted = List.rev !(ctx.lifted) in
  let funs = List.rev !funs @ lifted in
  let states = List.rev !states in
  {
    module_path = em.emod_path;
    funs;
    states;
    layouts = em.emod_layouts;
  }
