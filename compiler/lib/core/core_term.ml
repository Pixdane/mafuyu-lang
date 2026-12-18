(* Total structural operations over the Core_ir syntax.

   Every function here is total over `tm`: no constructor is skipped, and any
   future constructor falls out of the compiler as a non-exhaustive match
   warning rather than silently escaping substitution or free variables. *)

open Core_ir

(* ------------------------------------------------------------------ *)
(* Universe level algebra                                              *)
(* ------------------------------------------------------------------ *)

(* Normal form of a universe level: `max c (max_i (u_i + k_i))` with a
   constant part and a finite set of atoms (level variable, non-negative
   offset). This is what makes `max` associative/commutative/idempotent and
   `succ` distribute, so definitional equality is decidable and complete for
   the documented algebra `LConst | LVar | LSucc | LMax`. *)
type level_nf = { nf_const : int; nf_atoms : (Symbol.t * int) list }

let level_nf (l : level) =
  (* Each subterm yields `max c (max_i u_i + k_i)`; `LMax` merges pointwise and
     `LSucc` shifts the whole normal form by one, so `succ (max a b)` and
     `max (succ a) (succ b)` share one normal form. *)
  let merge atoms (v, k) =
    match List.assoc_opt v atoms with
    | Some k' when k' >= k -> atoms
    | Some _ -> (v, k) :: List.remove_assoc v atoms
    | None -> (v, k) :: atoms
  in
  let rec go = function
    | LConst n -> (n, [])
    | LVar v -> (0, [ (v, 0) ])
    | LSucc l ->
        let c, atoms = go l in
        (c + 1, List.map (fun (v, k) -> (v, k + 1)) atoms)
    | LMax (a, b) ->
        let ca, aa = go a in
        let cb, ab = go b in
        (max ca cb, List.fold_left merge aa ab)
  in
  let c, atoms = go l in
  { nf_const = c; nf_atoms = List.sort Stdlib.compare atoms }

let level_equal (a : level) (b : level) =
  match (a, b) with
  | LConst x, LConst y -> x = y
  | _ ->
      let na = level_nf a and nb = level_nf b in
      na.nf_const = nb.nf_const && na.nf_atoms = nb.nf_atoms

let level_max a b =
  match (a, b) with
  | LConst x, LConst y -> LConst (max x y)
  | _, LConst 0 -> a
  | LConst 0, _ -> b
  | _ -> LMax (a, b)

let rec level_subst var repl l =
  match l with
  | LVar v when Symbol.equal v var -> repl
  | LVar _ | LConst _ -> l
  | LSucc x -> LSucc (level_subst var repl x)
  | LMax (x, y) -> LMax (level_subst var repl x, level_subst var repl y)

let rec level_iter f l =
  f l;
  match l with
  | LConst _ | LVar _ -> ()
  | LSucc x -> level_iter f x
  | LMax (x, y) ->
      level_iter f x;
      level_iter f y

(* ------------------------------------------------------------------ *)
(* Generic fold / iter                                                *)
(* ------------------------------------------------------------------ *)

(** [fold f acc tm] folds over the root and every embedded term, including
    binder types, effect rows, branch types and handler clause types. *)
let rec fold f acc tm =
  let acc = f acc tm in
  let fold_list acc xs = List.fold_left (fun acc x -> fold f acc x) acc xs in
  let fold_binder acc b =
    let acc = fold f acc b.ty in
    acc
  in
  let fold_row acc r = fold_list acc r.eff_items in
  match tm with
  | CVar _ | CGlobal _ | CSort _ | CLit _ -> acc
  | CEffRow r -> fold_row acc r
  | CPi (b, eff, ret) -> fold f (fold_row (fold_binder acc b) eff) ret
  | CLam (b, body) -> fold f (fold_binder acc b) body
  | CApp (fn, _, arg) -> fold f (fold f acc fn) arg
  | CLet { qty = _; var = _; ty; rhs; body } ->
      fold f (fold f (fold f acc ty) rhs) body
  | CLetRec (bindings, body) ->
      let acc = List.fold_left (fun acc (_, ty, rhs) -> fold f (fold f acc ty) rhs) acc bindings in
      fold f acc body
  | CJoin { label = _; params; join_ty; join_eff; join_body; rest } ->
      let acc =
        List.fold_left (fun acc (_, _, ty) -> fold f acc ty) acc params
      in
      let acc = fold f (fold_row (fold f acc join_ty) join_eff) join_body in
      fold f acc rest
  | CJump (_, args) -> fold_list acc args
  | CTupleTy xs -> fold_list acc xs
  | CTuple xs -> fold_list acc xs
  | CTupleProj (t, _) -> fold f acc t
  | CTyCon (_, _, args) -> fold_list acc args
  | CDataCon (_, indices, payload) -> fold_list (fold_list acc indices) payload
  | CStruct (_, indices, fields) -> fold_list (fold_list acc indices) fields
  | CProj { target; struct_sym = _; field_idx = _ } -> fold f acc target
  | CMatch { scrut; scrut_ty; motive; branches; impossible_ctors = _ } ->
      let acc = fold f (fold f (fold f acc scrut) scrut_ty) motive in
      List.fold_left
        (fun acc (b : c_branch) ->
          let acc = List.fold_left (fun acc (_, _, ty) -> fold f acc ty) acc b.bound_vars in
          fold f acc b.rhs)
        acc branches
  | CMatchLit { scrut; ty; cases; default } ->
      let acc = fold f (fold f acc scrut) ty in
      let acc = List.fold_left (fun acc (_, rhs) -> fold f acc rhs) acc cases in
      fold f acc default
  | CPerform { eff_sym = _; eff_args; op_idx = _; args } ->
      fold_list (fold_list acc eff_args) args
  | CHandle { handlers; body = hbody; body_ty; ans_ty; ret_var = _; ret_body } ->
      let acc = fold f (fold f (fold f (fold f acc hbody) body_ty) ans_ty) ret_body in
      List.fold_left
        (fun acc (h : c_eff_handler) ->
          let acc = fold_list acc h.eff_args in
          List.fold_left
            (fun acc (op : c_handler_op) ->
              let acc = List.fold_left (fun acc (_, ty) -> fold f acc ty) acc op.params in
              let acc =
                match op.k_mode with
                | KUnused -> acc
                | KTail (_, x) | KScoped (_, x) | KDetached (_, x) -> fold f acc x
              in
              fold f acc op.body)
            acc h.ops)
        acc handlers
  | CMask { skip = _; eff_sym = _; eff_args; body } -> fold f (fold_list acc eff_args) body
  | CIntrinsic (_, _, args) -> fold_list acc args

let iter f tm = ignore (fold (fun () x -> f x) () tm)

(* ------------------------------------------------------------------ *)
(* Free variables                                                     *)
(* ------------------------------------------------------------------ *)

(* Value-variable free variables, plus level variables that occur in levels.
   The two namespaces are separate ([Symbol.Ns_type_var] vs locals), so union
   is safe and keeps [occurs]-style checks conservative. Binder types are in
   scope of strictly earlier binders of the same telescope, like the kernel
   does, but not of the binder they belong to. *)
let free_vars tm =
  let bound = ref Symbol.Set.empty in
  let acc = ref Symbol.Set.empty in
  let add v = if not (Symbol.Set.mem v !bound) then acc := Symbol.Set.add v !acc in
  (* A level variable is bound by an ordinary binder of sort [SLevel], so both
     namespaces share the same scope set. *)
  let add_level l = level_iter (function LVar v -> add v | _ -> ()) l in
  let with_bound vars f =
    let saved = !bound in
    bound := List.fold_left (fun s v -> Symbol.Set.add v s) !bound vars;
    Fun.protect ~finally:(fun () -> bound := saved) f
  in
  let rec go tm =
    let go_eff eff =
      List.iter go eff.eff_items;
      Option.iter add eff.eff_tail
    in
    match tm with
    | CVar v -> add v
    | CGlobal (_, lvls) -> List.iter add_level lvls
    | CTyCon (_, lvls, args) | CIntrinsic (_, lvls, args) ->
        List.iter add_level lvls;
        List.iter go args
    | CSort s -> (
        match s with
        | SType l | STrait l -> add_level l
        | SEffect | SEffects | SLevel -> ())
    | CLit _ -> ()
    | CEffRow r -> go_eff r
    | CPi (b, eff, ret) ->
        go b.ty;
        go_eff eff;
        with_bound [ b.var ] (fun () -> go ret)
    | CLam (b, body) ->
        go b.ty;
        with_bound [ b.var ] (fun () -> go body)
    | CApp (fn, _, arg) ->
        go fn;
        go arg
    | CLet { var; ty; rhs; body; _ } ->
        go ty;
        go rhs;
        with_bound [ var ] (fun () -> go body)
    | CLetRec (bindings, body) ->
        let vars = List.map (fun (v, _, _) -> v) bindings in
        List.iter (fun (_, ty, rhs) -> go ty; with_bound vars (fun () -> go rhs)) bindings;
        with_bound vars (fun () -> go body)
    | CJoin j ->
        List.iter (fun (_, _, ty) -> go ty) j.params;
        go j.join_ty;
        go_eff j.join_eff;
        with_bound (List.map (fun (v, _, _) -> v) j.params) (fun () -> go j.join_body);
        go j.rest
    | CJump (_, args) | CTupleTy args | CTuple args -> List.iter go args
    | CTupleProj (t, _) | CProj { target = t; _ } -> go t
    | CDataCon (_, indices, payload) | CStruct (_, indices, payload) ->
        List.iter go indices;
        List.iter go payload
    | CMatch m ->
        go m.scrut;
        go m.scrut_ty;
        go m.motive;
        List.iter
          (fun (b : c_branch) ->
            List.iter (fun (_, _, ty) -> go ty) b.bound_vars;
            with_bound (List.map (fun (v, _, _) -> v) b.bound_vars) (fun () -> go b.rhs))
          m.branches
    | CMatchLit m ->
        go m.scrut;
        go m.ty;
        List.iter (fun (_, rhs) -> go rhs) m.cases;
        go m.default
    | CPerform p ->
        List.iter go p.eff_args;
        List.iter go p.args
    | CHandle h ->
        go h.body;
        go h.body_ty;
        go h.ans_ty;
        List.iter
          (fun (hd : c_eff_handler) ->
            List.iter go hd.eff_args;
            List.iter
              (fun (op : c_handler_op) ->
                List.iter (fun (_, ty) -> go ty) op.params;
                let binders = List.map fst op.params in
                let binders =
                  match op.k_mode with
                  | KUnused -> binders
                  | KTail (v, ty) | KScoped (v, ty) | KDetached (v, ty) ->
                      go ty;
                      v :: binders
                in
                with_bound binders (fun () -> go op.body))
              hd.ops)
          h.handlers;
        with_bound [ h.ret_var ] (fun () -> go h.ret_body)
    | CMask m ->
        List.iter go m.eff_args;
        go m.body
  in
  go tm;
  !acc

(* ------------------------------------------------------------------ *)
(* Substitution                                                       *)
(* ------------------------------------------------------------------ *)

(* Capture-avoiding substitution of a term for a value variable. Levels are a
   separate namespace; [subst_level] handles those. *)
let subst var repl tm =
  let rec go tm =
    match tm with
    | CVar v -> if Symbol.equal v var then repl else tm
    | CGlobal _ | CSort _ | CLit _ -> tm
    | CEffRow r -> CEffRow (go_eff r)
    | CPi (b, eff, ret) ->
        let b = { b with ty = go b.ty } in
        let eff = go_eff eff in
        if Symbol.equal b.var var then CPi (b, eff, ret) else CPi (b, eff, go ret)
    | CLam (b, body) ->
        let b = { b with ty = go b.ty } in
        if Symbol.equal b.var var then CLam (b, body) else CLam (b, go body)
    | CApp (fn, q, arg) -> CApp (go fn, q, go arg)
    | CLet { var = v; qty; ty; rhs; body } ->
        if Symbol.equal v var then
          CLet { var = v; qty; ty = go ty; rhs = go rhs; body }
        else CLet { var = v; qty; ty = go ty; rhs = go rhs; body = go body }
    | CLetRec (bindings, body) ->
        let shadowed = List.exists (fun (v, _, _) -> Symbol.equal v var) bindings in
        let bindings =
          List.map (fun (v, ty, rhs) -> (v, go ty, if shadowed then rhs else go rhs)) bindings
        in
        CLetRec (bindings, if shadowed then body else go body)
    | CJoin j ->
        let shadowed = List.exists (fun (v, _, _) -> Symbol.equal v var) j.params in
        let params = List.map (fun (v, q, ty) -> (v, q, go ty)) j.params in
        let join_body = if shadowed then j.join_body else go j.join_body in
        CJoin
          {
            j with
            params;
            join_ty = go j.join_ty;
            join_eff = go_eff j.join_eff;
            join_body;
            rest = go j.rest;
          }
    | CJump (l, args) -> CJump (l, List.map go args)
    | CTupleTy xs -> CTupleTy (List.map go xs)
    | CTuple xs -> CTuple (List.map go xs)
    | CTupleProj (t, i) -> CTupleProj (go t, i)
    | CTyCon (s, lvls, args) -> CTyCon (s, lvls, List.map go args)
    | CDataCon (s, i, p) -> CDataCon (s, List.map go i, List.map go p)
    | CStruct (s, i, flds) -> CStruct (s, List.map go i, List.map go flds)
    | CProj p -> CProj { target = go p.target; struct_sym = p.struct_sym; field_idx = p.field_idx }
    | CMatch m ->
        CMatch
          {
            m with
            scrut = go m.scrut;
            scrut_ty = go m.scrut_ty;
            motive = go m.motive;
            branches =
              List.map
                (fun (b : c_branch) ->
                  let bound_types = List.map (fun (v, q, ty) -> (v, q, go ty)) b.bound_vars in
                  let shadowed = List.exists (fun (v, _, _) -> Symbol.equal v var) b.bound_vars in
                  { b with bound_vars = bound_types; rhs = if shadowed then b.rhs else go b.rhs })
                m.branches;
          }
    | CMatchLit m ->
        CMatchLit
          {
            scrut = go m.scrut;
            ty = go m.ty;
            cases = List.map (fun (lit, rhs) -> (lit, go rhs)) m.cases;
            default = go m.default;
          }
    | CPerform p ->
        CPerform
          {
            eff_sym = p.eff_sym;
            eff_args = List.map go p.eff_args;
            op_idx = p.op_idx;
            args = List.map go p.args;
          }
    | CHandle h ->
        let ret_shadowed = Symbol.equal h.ret_var var in
        let handlers =
          List.map
            (fun (hd : c_eff_handler) ->
              {
                hd with
                eff_args = List.map go hd.eff_args;
                ops =
                  List.map
                    (fun (op : c_handler_op) ->
                      let params = List.map (fun (v, ty) -> (v, go ty)) op.params in
                      let k_mode, k_shadowed =
                        match op.k_mode with
                        | KUnused -> (KUnused, false)
                        | KTail (v, ty) -> (KTail (v, go ty), Symbol.equal v var)
                        | KScoped (v, ty) -> (KScoped (v, go ty), Symbol.equal v var)
                        | KDetached (v, ty) -> (KDetached (v, go ty), Symbol.equal v var)
                      in
                      let param_shadowed =
                        List.exists (fun (v, _) -> Symbol.equal v var) op.params
                      in
                      {
                        op with
                        params;
                        k_mode;
                        body =
                          if param_shadowed || k_shadowed then op.body else go op.body;
                      })
                    hd.ops;
              })
            h.handlers
        in
        CHandle
          {
            h with
            body = go h.body;
            body_ty = go h.body_ty;
            ans_ty = go h.ans_ty;
            ret_body = if ret_shadowed then h.ret_body else go h.ret_body;
            handlers;
          }
    | CMask m -> CMask { m with eff_args = List.map go m.eff_args; body = go m.body }
    | CIntrinsic (i, lvls, args) -> CIntrinsic (i, lvls, List.map go args)
  and go_eff r =
    let eff_items = List.map go r.eff_items in
    match r.eff_tail, repl with
    | Some tail, CEffRow suffix when Symbol.equal tail var ->
        let eff_items = match suffix.eff_items with [] -> eff_items | xs -> eff_items @ xs in
        { eff_items; eff_tail = suffix.eff_tail }
    | Some tail, CVar fresh when Symbol.equal tail var ->
        { eff_items; eff_tail = Some fresh }
    | _ -> { r with eff_items }
  in
  go tm

(* Application spine helpers for intrinsic evaluation. *)
let spine tm =
  let rec go acc tm =
    match tm with CApp (f, q, a) -> go ((q, a) :: acc) f | h -> (h, acc)
  in
  go [] tm
