(* Layer 2 §3.1: fuelled normalization by evaluation.

   Nbe is part of the trusted base. It evaluates only the pure fragment: the
   Nat recursion/add/satSub/mul calculus, β for lambdas, ι for known data
   constructors, tuple and struct projections, literal cases and the pure
   intrinsic primitives. Effectful forms (perform/handle/mask) are never
   entered, so their evaluation timing is preserved.

   δ-unfolding is restricted to definitions that are transparent (hence not
   `pub opaque`), carry a body (hence not `extern`), are pure and have no
   intrinsic tag. Every unfolding is reported through [Core_env.note_unfold]
   so the live kernel can track compile-time dependencies.

   All reduction is bounded by [max_nbe_steps]; exhaustion raises
   [Out_of_fuel]. Callers own the diagnostic stage. *)

open Core_ir

let max_nbe_steps = 50_000

exception Out_of_fuel of string

type fuel = { mutable left : int }

let tick f =
  if f.left <= 0 then
    raise
      (Out_of_fuel
         (Printf.sprintf "type normalization exceeded %d reduction steps" max_nbe_steps))
  else f.left <- f.left - 1

(* ------------------------------------------------------------------ *)
(* Semantic values                                                    *)
(* ------------------------------------------------------------------ *)

type value =
  | VSort of sort
  | VEffRow of value list * Symbol.t option
  | VLit of Literal.t
  | VPi of vbinder * value list * Symbol.t option * closure
  | VLam of vbinder * closure
  | VTyCon of Symbol.t * level list * value list
  | VDataCon of Symbol.t * value list * value list
  | VStruct of Symbol.t * value list * value list
  | VTuple of value list
  | VTupleTy of value list
  | (* The Nat domain value is `k + u`: a [Z.t] constant offset in front of an
       optional neutral. A positive offset proves the term is not `Zero`, which
       is what makes ι applicable through `Succ` even when `u` is rigid. *)
    VNat of Z.t * neutral option
  | VNeutral of neutral
  | VStuck of tm

and vbinder = { vb_var : Symbol.t; vb_qty : qty; vb_info : binder_info; vb_ty : value }

and neutral =
  | NApp of head * (qty * value) list
  | NAdd of neutral * value
  | NSubSat of neutral * value

and head =
  | HV of Symbol.t
  | HG of Symbol.t * level list
  | HI of Intrinsic_id.t * level list
  | HProj of Symbol.t * int * value
  | HTupleProj of int * value
  | HMatch of vmatch
  | HMatchLit of vmatch_lit
  | HJump of Symbol.t * value list

and vmatch = {
  vm_scrut : value;
  vm_scrut_ty : value;
  vm_motive : value;
  vm_branches : vbranch list;
  vm_impossibles : (Symbol.t * impossibility_witness) list;
}

and vbranch = { vb_ctor : Symbol.t; vb_binders : (Symbol.t * qty * value) list; vb_body : closure }

and vmatch_lit = {
  vl_scrut : value;
  vl_ty : value;
  vl_cases : (Literal.t * closure) list;
  vl_default : closure;
}

and binding = Direct of value | Thunk of value option ref * (unit -> value)

and ctx = {
  c_env : binding Symbol.Map.t;
  c_levels : level Symbol.Map.t;
  c_joins : join_entry Symbol.Map.t;
}

and join_entry = { je_params : (Symbol.t * qty * value) list; je_body : tm; je_ctx : ctx }

and closure = { clo_ctx : ctx; clo_bind : (Symbol.t * value option) list; clo_body : tm }

let empty_ctx = { c_env = Symbol.Map.empty; c_levels = Symbol.Map.empty; c_joins = Symbol.Map.empty }

(* A rigid free variable stands for itself. *)
let self_value var = VNeutral (NApp (HV var, []))

let bind_value ctx var _ty v =
  { ctx with c_env = Symbol.Map.add var (Direct v) ctx.c_env }

let identity_binding ctx var =
  match Symbol.Map.find_opt var ctx.c_env with
  | None -> true
  | Some (Direct (VNeutral (NApp (HV w, [])))) -> Symbol.equal var w
  | Some (Direct _) | Some (Thunk _) -> false

let lookup ctx var =
  match Symbol.Map.find_opt var ctx.c_env with
  | Some (Direct v) -> v
  | Some (Thunk (cell, thunk)) -> (
      match !cell with
      | Some v -> v
      | None ->
          let v = thunk () in
          cell := Some v;
          v)
  | None -> self_value var

let rec eval_level ctx = function
  | LVar v as original ->
      (match Symbol.Map.find_opt v ctx.c_levels with
      | Some resolved -> resolved
      | None -> (match Symbol.Map.find_opt v ctx.c_env with
          | Some (Direct (VNeutral (NApp (HV w, [])))) -> LVar w
          | _ -> original))
  | LConst _ as l -> l
  | LSucc l -> LSucc (eval_level ctx l)
  | LMax (a, b) -> LMax (eval_level ctx a, eval_level ctx b)

let eval_sort ctx = function
  | SType l -> SType (eval_level ctx l)
  | STrait l -> STrait (eval_level ctx l)
  | (SEffect | SEffects | SLevel) as s -> s

let mk_closure ctx binders body = { clo_ctx = ctx; clo_bind = binders; clo_body = body }

(* ------------------------------------------------------------------ *)
(* Literal and Int helpers                                            *)
(* ------------------------------------------------------------------ *)

let int63_min = Z.neg (Z.shift_left Z.one 62)

let wrap_int63 z =
  let modulus = Z.shift_left Z.one 63 in
  let half = Z.shift_left Z.one 62 in
  let v = Z.erem z modulus in
  Z.to_int64 (if Z.geq v half then Z.sub v modulus else v)

let to_z (n : int64) = Z.of_int64 n
let lit_int = function VLit (Literal.LInt n) -> Some n | _ -> None
let lit_float = function VLit (Literal.LFloat f) -> Some f | _ -> None
let lit_char = function VLit (Literal.LChar c) -> Some c | _ -> None
let lit_string = function VLit (Literal.LString s) -> Some s | _ -> None
let mk_int n = VLit (Literal.LInt n)
let mk_bool b = VLit (Literal.LBool b)
let mk_string s = VLit (Literal.LString s)
let mk_float f = VLit (Literal.LFloat f)
let mk_nat k = VNat (k, None)

let bool_ctors env =
  match Core_env.lang env Lang_item.Bool_type with
  | None -> None
  | Some owner -> (
      match Core_env.find_nominal env owner with
      | Some { nominal_kind = Enum [f; t]; _ }
        when f.ctor_implicits = [] && f.ctor_args = []
          && t.ctor_implicits = [] && t.ctor_args = [] ->
          Some (f.ctor_sym, t.ctor_sym)
      | _ -> None)

(* §3.1: a neutral `Nat` term is the semantic value `0 + u`. Well-typed core
   terms only pass `Nat`-typed neutrals to `Nat` primitives, so this coercion
   is exactly the spec's representation rather than a guess. *)
let as_nat = function VNeutral u -> VNat (Z.zero, Some u) | v -> v

(* Decidable literal equality. OCaml's polymorphic `=` makes NaN unequal to
   itself, which would break reflexivity of conversion, so floats compare by
   bits. *)
let lit_equal (a : Literal.t) (b : Literal.t) =
  match (a, b) with
  | Literal.LFloat x, Literal.LFloat y ->
      Int64.equal (Int64.bits_of_float x) (Int64.bits_of_float y)
  | Literal.LChar x, Literal.LChar y -> Uchar.equal x y
  | Literal.LUnit, Literal.LUnit -> true
  | (Literal.LBool _ | Literal.LNat _ | Literal.LInt _ | Literal.LString _), _ -> a = b
  | (Literal.LChar _ | Literal.LFloat _ | Literal.LUnit), _ -> false

let rec eval env fuel ctx tm =
  tick fuel;
  match tm with
  | CVar v -> lookup ctx v
  | CGlobal (sym, lvls) -> eval_global env fuel sym (List.map (eval_level ctx) lvls)
  | CSort s -> VSort (eval_sort ctx s)
  | CEffRow r ->
      let items, tail = eval_row env fuel ctx r in
      VEffRow (items, tail)
  | CLit (Literal.LNat k) -> VNat (k, None)
  | CLit l -> VLit l
  | CPi (b, eff, ret) ->
      let vb = { vb_var = b.var; vb_qty = b.qty; vb_info = b.info; vb_ty = eval env fuel ctx b.ty } in
      let items, tail = eval_row env fuel ctx eff in
      VPi (vb, items, tail, mk_closure ctx [ (b.var, Some vb.vb_ty) ] ret)
  | CLam (b, body) ->
      let vb = { vb_var = b.var; vb_qty = b.qty; vb_info = b.info; vb_ty = eval env fuel ctx b.ty } in
      (* §2.3 rule 6: entering a lambda opens a new join-label scope. *)
      VLam (vb, mk_closure { ctx with c_joins = Symbol.Map.empty } [ (b.var, Some vb.vb_ty) ] body)
  | CApp (fn, q, arg) -> apply env fuel (eval env fuel ctx fn) q (eval env fuel ctx arg)
  | CLet { var; qty = _; ty = _; rhs; body } ->
      let v = eval env fuel ctx rhs in
      eval env fuel (bind_value ctx var None v) body
  | CLetRec (bindings, body) ->
      let ctx_ref = ref ctx in
      let ctx' =
        {
          ctx with
          c_env =
            List.fold_left
              (fun m (v, _, rhs) ->
                let cell = ref None in
                Symbol.Map.add v
                  (Thunk (cell, fun () -> eval env fuel !ctx_ref rhs))
                  m)
              ctx.c_env bindings
        }
      in
      ctx_ref := ctx';
      eval env fuel ctx' body
  | CJoin { label; params; join_ty = _; join_eff = _; join_body; rest } ->
      let params = List.map (fun (v, q, ty) -> (v, q, eval env fuel ctx ty)) params in
      let joins = Symbol.Map.add label { je_params = params; je_body = join_body; je_ctx = ctx } ctx.c_joins in
      eval env fuel { ctx with c_joins = joins } rest
  | CJump (label, args) ->
      let args = List.map (eval env fuel ctx) args in
      (match Symbol.Map.find_opt label ctx.c_joins with
      | Some entry when List.length entry.je_params = List.length args ->
          (* Tail control: evaluate the arguments once, bind them in the label's
             lexical environment and run the body directly — no closure. The
             label is reachable again from inside the body, so recursive jumps
             re-enter with the same outer environment. *)
          let ctx' =
            List.fold_left2
              (fun c (v, _, ty) a -> bind_value c v (Some ty) a)
              entry.je_ctx entry.je_params args
          in
          let ctx' = { ctx' with c_joins = Symbol.Map.add label entry ctx'.c_joins } in
          eval env fuel ctx' entry.je_body
      | Some _ | None -> VNeutral (NApp (HJump (label, args), [])))
  | CTupleTy xs -> VTupleTy (List.map (eval env fuel ctx) xs)
  | CTuple xs -> VTuple (List.map (eval env fuel ctx) xs)
  | CTupleProj (t, idx) -> (
      match eval env fuel ctx t with
      | VTuple xs -> (
          match List.nth_opt xs idx with
          | Some v -> v
          | None -> VNeutral (NApp (HTupleProj (idx, VTuple xs), [])))
      | v -> VNeutral (NApp (HTupleProj (idx, v), [])))
  | CTyCon (sym, lvls, args) -> VTyCon (sym, List.map (eval_level ctx) lvls, List.map (eval env fuel ctx) args)
  | CDataCon (sym, indices, payload) ->
      let indices = List.map (eval env fuel ctx) indices in
      let payload = List.map (eval env fuel ctx) payload in
      eval_data env sym indices payload
  | CStruct (sym, indices, fields) ->
      VStruct (sym, List.map (eval env fuel ctx) indices, List.map (eval env fuel ctx) fields)
  | CProj { target; struct_sym; field_idx } -> (
      match eval env fuel ctx target with
      | VStruct (sym, indices, fields) when Symbol.equal sym struct_sym -> (
          match List.nth_opt fields field_idx with
          | Some v -> v
          | None -> VNeutral (NApp (HProj (struct_sym, field_idx, VStruct (sym, indices, fields)), [])))
      | v -> VNeutral (NApp (HProj (struct_sym, field_idx, v), [])))
  | CMatch { scrut; scrut_ty; motive; branches; impossible_ctors } ->
      eval_match env fuel ctx scrut scrut_ty motive branches impossible_ctors
  | CMatchLit { scrut; ty; cases; default } -> eval_match_lit env fuel ctx scrut ty cases default
  | CPerform _ | CHandle _ | CMask _ -> VStuck tm
  | CIntrinsic (id, lvls, args) ->
      let lvls = List.map (eval_level ctx) lvls in
      let args = List.map (fun a -> (QOmega, eval env fuel ctx a)) args in
      (match try_reduce env fuel id args with
      | Some v -> v
      | None -> VNeutral (NApp (HI (id, lvls), args)))

and eval_row env fuel ctx r =
  let items = List.map (eval env fuel ctx) r.eff_items in
  match r.eff_tail with
  | None -> items, None
  | Some v -> (match lookup ctx v with
      | VEffRow ([], tail) -> items, tail
      | VEffRow (suffix, tail) -> items @ suffix, tail
      | VNeutral (NApp (HV w, [])) -> items, Some w
      | _ -> items, r.eff_tail)

and eval_global env fuel sym lvls =
  match Core_env.find_def env sym with
  | Some d when d.def_intrinsic <> None ->
      VNeutral (NApp (HI (Option.get d.def_intrinsic, lvls), []))
  | Some d when Core_env.delta_eligible env d -> (
      let rec instantiate ctx levels body =
        match levels, body with
        | [], body ->
            Core_env.note_unfold env sym;
            eval env fuel ctx body
        | l :: rest, CLam (b, body) when b.qty = QZero && b.ty = CSort SLevel ->
            instantiate { ctx with c_levels = Symbol.Map.add b.var l ctx.c_levels } rest body
        | _ -> VNeutral (NApp (HG (sym, lvls), []))
      in
      match d.def_body with
      | Some body -> instantiate empty_ctx lvls body
      | None -> VNeutral (NApp (HG (sym, lvls), [])))
  | Some _ | None -> VNeutral (NApp (HG (sym, lvls), []))

and apply env fuel fn q a =
  tick fuel;
  match fn with
  | VLam (b, cl) -> eval env fuel (bind_value cl.clo_ctx b.vb_var (Some b.vb_ty) a) cl.clo_body
  | VNeutral (NApp (HI (id, lvls), args)) -> (
      match try_reduce env fuel id (args @ [ (q, a) ]) with
      | Some v -> v
      | None -> VNeutral (NApp (HI (id, lvls), args @ [ (q, a) ])))
  | VNeutral (NApp (h, args)) -> VNeutral (NApp (h, args @ [ (q, a) ]))
  | v -> VStuck (CApp (quote env fuel ~full:false v, q, quote env fuel ~full:false a))

and eval_data env sym indices payload =
  let zero = Core_env.lang env Lang_item.Nat_zero in
  let succ = Core_env.lang env Lang_item.Nat_succ in
  match (zero, succ, payload) with
  | Some z, _, [] when Symbol.equal z sym -> VNat (Z.zero, None)
  | _, Some s, [ n ] when Symbol.equal s sym -> (
      match n with
      | VNat (k, base) -> VNat (Z.succ k, base)
      | VNeutral u -> VNat (Z.one, Some u)
      | _ -> VDataCon (sym, indices, payload))
  | _ -> (
      match sym.Symbol.ns, indices, payload with
      | Symbol.Ns_ctor owner, [], [] when
          Option.fold ~none:false ~some:(Symbol.equal owner) (Core_env.lang env Lang_item.Bool_type) ->
          (match bool_ctors env with
          | Some (f, _) when Symbol.equal sym f -> mk_bool false
          | Some (_, t) when Symbol.equal sym t -> mk_bool true
          | _ -> VDataCon (sym, indices, payload))
      | _ -> VDataCon (sym, indices, payload))

and eval_match env fuel ctx scrut_tm scrut_ty_tm motive_tm branches_tm impossibles =
  let scrut = eval env fuel ctx scrut_tm in
  let scrut_ty = eval env fuel ctx scrut_ty_tm in
  let motive = eval env fuel ctx motive_tm in
  let stuck () =
    VNeutral
      (NApp
         ( HMatch
             {
               vm_scrut = scrut;
               vm_scrut_ty = scrut_ty;
               vm_motive = motive;
               vm_branches = List.map (value_branch env fuel ctx) branches_tm;
               vm_impossibles = impossibles;
             },
           [] ))
  in
  let branch ctor payload =
    match List.find_opt (fun (b : c_branch) -> Symbol.equal b.ctor_sym ctor) branches_tm with
    | Some branch -> eval env fuel (bind_branch ctx (value_branch env fuel ctx branch) payload) branch.rhs
    | None -> stuck ()
  in
  match scrut with
  | VDataCon (ctor, _, payload) -> branch ctor payload
  | VLit (Literal.LBool flag) -> (
      match bool_ctors env with
      | Some (f, t) -> branch (if flag then t else f) []
      | None -> stuck ())
  | VNat (k, base) -> (
      (* A positive constant offset `k + u` is never `Zero`, so its `Succ`
         branch is taken even when `u` is neutral (the `Vec (Succ m)` case).
         A bare neutral `0 + u` may be either constructor, so it stays stuck. *)
      match base with
      | Some _ when Z.equal k Z.zero -> stuck ()
      | _ ->
          let wants_zero = base = None && Z.equal k Z.zero in
          let wanted = if wants_zero then Lang_item.Nat_zero else Lang_item.Nat_succ in
          (match Core_env.lang env wanted with
          | None -> stuck ()
          | Some sym ->
              let payload = if wants_zero then [] else [ VNat (Z.pred k, base) ] in
              branch sym payload))
  | _ -> stuck ()

and value_branch env fuel ctx (b : c_branch) =
  let binders = List.map (fun (v, q, ty) -> (v, q, eval env fuel ctx ty)) b.bound_vars in
  {
    vb_ctor = b.ctor_sym;
    vb_binders = binders;
    vb_body = mk_closure ctx (List.map (fun (v, _, ty) -> (v, Some ty)) binders) b.rhs;
  }

and bind_branch ctx (branch : vbranch) payload =
  let rec go c binders args =
    match (binders, args) with
    | (v, _, ty) :: rb, a :: ra -> go (bind_value c v (Some ty) a) rb ra
    | _ -> c
  in
  go ctx branch.vb_binders payload

and eval_match_lit env fuel ctx scrut_tm ty_tm cases_tm default_tm =
  let scrut = eval env fuel ctx scrut_tm in
  let ty = eval env fuel ctx ty_tm in
  let clauses = List.map (fun (lit, rhs) -> (lit, mk_closure ctx [] rhs)) cases_tm in
  let default = mk_closure ctx [] default_tm in
  let chosen =
    match scrut with
    | VLit l -> (
        match List.find_opt (fun (l', _) -> lit_equal l l') clauses with
        | Some (_, cl) -> Some cl
        | None -> Some default)
    | VNat (k, None) -> (
        match List.find_opt (fun (l, _) -> l = Literal.LNat k) clauses with
        | Some (_, cl) -> Some cl
        | None -> Some default)
    | _ -> None
  in
  match chosen with
  | Some cl -> eval env fuel cl.clo_ctx cl.clo_body
  | None ->
      VNeutral
        (NApp
           ( HMatchLit
               { vl_scrut = scrut; vl_ty = ty; vl_cases = clauses; vl_default = default },
             [] ))

(* ------------------------------------------------------------------ *)
(* Pure intrinsic reduction                                           *)
(* ------------------------------------------------------------------ *)

and apply_all env fuel v args =
  List.fold_left (fun v (q, a) -> apply env fuel v q a) v args

and try_reduce env fuel id (args : (qty * value) list) =
  (* Erased type arguments never participate in computation. *)
  let vals = List.filter_map (fun (q, v) -> if q = QZero then None else Some v) args in
  let nats = List.map as_nat vals in
  (* A reduced primitive may still be over-applied (a CPS continuation that
     returned a function); leftover runtime arguments are applied in order. *)
  let finish v rest = Some (apply_all env fuel v (List.map (fun a -> (QOmega, a)) rest)) in
  let arity1 f = match vals with a :: rest -> Option.bind (f a) (fun v -> finish v rest) | [] -> None in
  let arity2 f = match vals with a :: b :: rest -> Option.bind (f a b) (fun v -> finish v rest) | _ -> None in
  let arity1_nat f = match nats with a :: rest -> Option.bind (f a) (fun v -> finish v rest) | [] -> None in
  let arity2_nat f =
    match nats with
    | a :: b :: rest -> Option.bind (f a b) (fun v -> finish v rest)
    | _ -> None
  in
  let cmp2_nat f =
    arity2_nat (fun a b ->
        match (a, b) with
        | VNat (x, None), VNat (y, None) -> Some (mk_bool (f x y))
        | _ -> None)
  in
  let int2 f =
    arity2 (fun a b ->
        match (lit_int a, lit_int b) with
        | Some x, Some y -> Some (mk_int (wrap_int63 (f (to_z x) (to_z y))))
        | _ -> None)
  in
  let flt2 f =
    arity2 (fun a b ->
        match (lit_float a, lit_float b) with
        | Some x, Some y -> Some (mk_float (f x y))
        | _ -> None)
  in
  let int_cmp f =
    arity2 (fun a b ->
        match (lit_int a, lit_int b) with
        | Some x, Some y -> Some (mk_bool (f x y))
        | _ -> None)
  in
  let flt_cmp f =
    arity2 (fun a b ->
        match (lit_float a, lit_float b) with
        | Some x, Some y -> Some (mk_bool (f x y))
        | _ -> None)
  in
  let chr_cmp f =
    arity2 (fun a b ->
        match (lit_char a, lit_char b) with
        | Some x, Some y -> Some (mk_bool (f (Uchar.to_int x) (Uchar.to_int y)))
        | _ -> None)
  in
  let str_cmp f =
    arity2 (fun a b ->
        match (lit_string a, lit_string b) with
        | Some x, Some y -> Some (mk_bool (f x y))
        | _ -> None)
  in
  let cps_nat (op : Z.t -> Z.t -> Z.t) = function
    | zero :: on_ok :: a :: b :: rest -> (
        match (a, b) with
        | VNat (x, None), VNat (y, None) ->
            if Z.equal y Z.zero then finish zero rest
            else finish (apply env fuel on_ok QOmega (mk_nat (op x y))) rest
        | _ -> None)
    | _ -> None
  in
  let cps_int (div : bool) = function
    | on_zero :: on_overflow :: on_ok :: a :: b :: rest -> (
        match (lit_int a, lit_int b) with
        | Some x, Some y ->
            let x = to_z x and y = to_z y in
            if Z.equal y Z.zero then finish on_zero rest
            else if Z.equal x int63_min && Z.equal y Z.minus_one then finish on_overflow rest
            else
              let q = if div then Z.div x y else Z.rem x y in
              finish (apply env fuel on_ok QOmega (mk_int (wrap_int63 q))) rest
        | _ -> None)
    | _ -> None
  in
  (* §3.1: immutable array length reduces structurally through literals and
     appends. An append preserves both operands symbolically:
     [immArrayLength (immArrayAppend xs ys)] normalizes to
     [natAdd (immArrayLength xs) (immArrayLength ys)] even when neither
     operand is a literal. *)
  let rec array_len = function
    | VNeutral (NApp (HI (Intrinsic_id.Imm_array_lit, _), _ty :: elems)) ->
        Some (VNat (Z.of_int (List.length elems), None))
    | VNeutral (NApp (HI (Intrinsic_id.Imm_array_append, _), [ (_, xs); (_, ys) ])) ->
        let len_of v =
          match array_len v with
          | Some len -> len
          | None ->
              VNeutral
                (NApp (HI (Intrinsic_id.Imm_array_length, []), [ (QOmega, v) ]))
        in
        let lx = as_nat (len_of xs) and ly = as_nat (len_of ys) in
        (match (lx, ly) with
        | VNat (kx, None), VNat (ky, base) ->
            Some (VNat (Z.add kx ky, base))
        | VNat (kx, Some u), v2 ->
            Some (VNat (kx, Some (NAdd (u, v2))))
        | _ -> None)
    | _ -> None
  in
  match id with
  | Intrinsic_id.Nat_add -> (
      match nats with
      | VNat (k1, None) :: VNat (k2, base) :: rest -> finish (VNat (Z.add k1 k2, base)) rest
      | VNat (k1, Some u) :: v2 :: rest -> finish (VNat (k1, Some (NAdd (u, v2)))) rest
      | _ -> None)
  | Intrinsic_id.Nat_sub_sat -> (
      match nats with
      | VNat (k1, None) :: VNat (k2, None) :: rest ->
          finish (VNat (Z.max Z.zero (Z.sub k1 k2), None)) rest
      | VNat (k1, Some u) :: VNat (k2, None) :: rest ->
          if Z.geq k1 k2 then finish (VNat (Z.sub k1 k2, Some u)) rest
          else finish (VNat (Z.zero, Some (NSubSat (u, VNat (Z.sub k2 k1, None))))) rest
      | _ -> None)
  | Intrinsic_id.Nat_mul ->
      arity2_nat (fun a b ->
          match (a, b) with
          | VNat (x, None), VNat (y, None) -> Some (mk_nat (Z.mul x y))
          | _ -> None)
  | Intrinsic_id.Nat_div_cps -> cps_nat Z.div nats
  | Intrinsic_id.Nat_mod_cps -> cps_nat Z.rem nats
  | Intrinsic_id.Nat_eq -> cmp2_nat Z.equal
  | Intrinsic_id.Nat_lt -> cmp2_nat Z.lt
  | Intrinsic_id.Nat_le -> cmp2_nat Z.leq
  | Intrinsic_id.Nat_show ->
      arity1_nat (function VNat (k, None) -> Some (mk_string (Z.to_string k)) | _ -> None)
  | Intrinsic_id.Int_add_wrap -> int2 Z.add
  | Intrinsic_id.Int_sub_wrap -> int2 Z.sub
  | Intrinsic_id.Int_mul_wrap -> int2 Z.mul
  | Intrinsic_id.Int_div_cps -> cps_int true vals
  | Intrinsic_id.Int_mod_cps -> cps_int false vals
  | Intrinsic_id.Int_neg_wrap ->
      arity1 (function VLit (Literal.LInt x) -> Some (mk_int (wrap_int63 (Z.neg (to_z x)))) | _ -> None)
  | Intrinsic_id.Int_eq -> int_cmp Int64.equal
  | Intrinsic_id.Int_lt -> int_cmp (fun a b -> Int64.compare a b < 0)
  | Intrinsic_id.Int_le -> int_cmp (fun a b -> Int64.compare a b <= 0)
  | Intrinsic_id.Int_show ->
      arity1 (function VLit (Literal.LInt x) -> Some (mk_string (Int64.to_string x)) | _ -> None)
  | Intrinsic_id.Flt_add -> flt2 ( +. )
  | Intrinsic_id.Flt_sub -> flt2 ( -. )
  | Intrinsic_id.Flt_mul -> flt2 ( *. )
  | Intrinsic_id.Flt_div -> flt2 ( /. )
  | Intrinsic_id.Flt_rem -> flt2 Float.rem
  | Intrinsic_id.Flt_pow -> flt2 Float.pow
  | Intrinsic_id.Flt_neg ->
      arity1 (function VLit (Literal.LFloat f) -> Some (mk_float (-.f)) | _ -> None)
  | Intrinsic_id.Flt_eq -> flt_cmp ( = )
  | Intrinsic_id.Flt_lt -> flt_cmp ( < )
  | Intrinsic_id.Chr_eq -> chr_cmp ( = )
  | Intrinsic_id.Chr_lt -> chr_cmp ( < )
  | Intrinsic_id.Chr_to_nat ->
      arity1 (function VLit (Literal.LChar c) -> Some (mk_nat (Z.of_int (Uchar.to_int c))) | _ -> None)
  | Intrinsic_id.Chr_from_cps -> (
      match nats with
      | fallback :: on_ok :: n :: rest -> (
          match n with
          | VNat (k, None) ->
              if
                Z.geq k Z.zero
                && Z.leq k (Z.of_int 0x10FFFF)
                && not (Z.geq k (Z.of_int 0xD800) && Z.leq k (Z.of_int 0xDFFF))
              then
                finish
                  (apply env fuel on_ok QOmega (VLit (Literal.LChar (Uchar.of_int (Z.to_int k)))))
                  rest
              else finish fallback rest
          | _ -> None)
      | _ -> None)
  | Intrinsic_id.Imm_array_length -> arity1 array_len
  | Intrinsic_id.Str_concat ->
      arity2 (fun a b ->
          match (lit_string a, lit_string b) with
          | Some x, Some y -> Some (mk_string (x ^ y))
          | _ -> None)
  | Intrinsic_id.Str_byte_len ->
      (* [String] is immutable UTF-8; the length primitive counts its bytes,
         matching the `bytes.length` contract. *)
      arity1 (function VLit (Literal.LString s) -> Some (mk_nat (Z.of_int (String.length s))) | _ -> None)
  | Intrinsic_id.Str_eq -> str_cmp String.equal
  | Intrinsic_id.Str_lt -> str_cmp (fun a b -> String.compare a b < 0)
  | _ -> None

(* ------------------------------------------------------------------ *)
(* Readback                                                           *)
(* ------------------------------------------------------------------ *)

and quote env fuel ~full v =
  tick fuel;
  match v with
  | VSort s -> CSort s
  | VEffRow (items, tail) ->
      CEffRow { eff_items = List.map (quote env fuel ~full) items; eff_tail = tail }
  | VLit l -> CLit l
  | VPi (b, items, tail, cl) ->
      CPi
        ( quote_vbinder env fuel ~full b,
          { eff_items = List.map (quote env fuel ~full) items; eff_tail = tail },
          quote_closure env fuel ~full cl )
  | VLam (b, cl) -> CLam (quote_vbinder env fuel ~full b, quote_closure env fuel ~full cl)
  | VTyCon (sym, lvls, args) -> CTyCon (sym, lvls, List.map (quote env fuel ~full) args)
  | VDataCon (sym, indices, payload) ->
      CDataCon (sym, List.map (quote env fuel ~full) indices, List.map (quote env fuel ~full) payload)
  | VStruct (sym, indices, fields) ->
      CStruct (sym, List.map (quote env fuel ~full) indices, List.map (quote env fuel ~full) fields)
  | VTuple xs -> CTuple (List.map (quote env fuel ~full) xs)
  | VTupleTy xs -> CTupleTy (List.map (quote env fuel ~full) xs)
  | VNat (k, None) -> CLit (Literal.LNat k)
  | VNat (k, Some u) ->
      if Z.equal k Z.zero then quote_neutral env fuel ~full u
      else
        CIntrinsic
          (Intrinsic_id.Nat_add, [], [ CLit (Literal.LNat k); quote_neutral env fuel ~full u ])
  | VNeutral n -> quote_neutral env fuel ~full n
  | VStuck tm -> tm

and quote_vbinder env fuel ~full (b : vbinder) =
  { var = b.vb_var; qty = b.vb_qty; info = b.vb_info; ty = quote env fuel ~full b.vb_ty }

(* Closures capture values, not syntax. Weak readback keeps the body verbatim
   whenever every free variable is either re-bound by the closure or is an
   identity binding in the captured context, so nothing can become dangling.
   Otherwise the captured substitutions are pushed one layer and readback
   continues; that terminates because each fallback removes a binding. *)
and quote_closure env fuel ~full (cl : closure) =
  if full then
    let ctx =
      List.fold_left (fun c (v, ty) -> bind_value c v ty (self_value v)) cl.clo_ctx cl.clo_bind
    in
    quote env fuel ~full (eval env fuel ctx cl.clo_body)
  else
    let saved =
      List.exists (fun (v, _) -> not (identity_binding cl.clo_ctx v)) cl.clo_bind
      || not
           (Symbol.Set.for_all
              (fun v ->
                List.exists (fun (w, _) -> Symbol.equal v w) cl.clo_bind
                || identity_binding cl.clo_ctx v)
              (Core_term.free_vars cl.clo_body))
    in
    if not saved then cl.clo_body
    else
      let ctx =
        List.fold_left (fun c (v, ty) -> bind_value c v ty (self_value v)) cl.clo_ctx cl.clo_bind
      in
      quote env fuel ~full (eval env fuel ctx cl.clo_body)

and quote_neutral env fuel ~full n =
  match n with
  | NAdd (u, v) ->
      CIntrinsic
        (Intrinsic_id.Nat_add, [], [ quote_neutral env fuel ~full u; quote env fuel ~full v ])
  | NSubSat (u, v) ->
      CIntrinsic
        (Intrinsic_id.Nat_sub_sat, [], [ quote_neutral env fuel ~full u; quote env fuel ~full v ])
  | NApp (h, args) -> (
      match (h, args) with
      | HI (id, lvls), args when List.for_all (fun (q, _) -> q = QOmega) args ->
          CIntrinsic (id, lvls, List.map (fun (_, a) -> quote env fuel ~full a) args)
      | HI (id, lvls), [] -> CIntrinsic (id, lvls, [])
      | _ ->
          List.fold_left
            (fun fn (q, a) -> CApp (fn, q, quote env fuel ~full a))
            (quote_head env fuel ~full h) args)

and quote_head env fuel ~full h =
  match h with
  | HV v -> CVar v
  | HG (sym, lvls) -> CGlobal (sym, lvls)
  | HI (id, lvls) -> CIntrinsic (id, lvls, [])
  | HProj (sym, idx, target) -> CProj { target = quote env fuel ~full target; struct_sym = sym; field_idx = idx }
  | HTupleProj (idx, target) -> CTupleProj (quote env fuel ~full target, idx)
  | HMatch m ->
      CMatch
        {
          scrut = quote env fuel ~full m.vm_scrut;
          scrut_ty = quote env fuel ~full m.vm_scrut_ty;
          motive = quote env fuel ~full m.vm_motive;
          branches =
            List.map
              (fun (b : vbranch) ->
                {
                  ctor_sym = b.vb_ctor;
                  bound_vars = List.map (fun (v, q, ty) -> (v, q, quote env fuel ~full ty)) b.vb_binders;
                  rhs = quote_closure env fuel ~full b.vb_body;
                })
              m.vm_branches;
          impossible_ctors = m.vm_impossibles;
        }
  | HMatchLit m ->
      CMatchLit
        {
          scrut = quote env fuel ~full m.vl_scrut;
          ty = quote env fuel ~full m.vl_ty;
          cases = List.map (fun (lit, cl) -> (lit, quote_closure env fuel ~full cl)) m.vl_cases;
          default = quote_closure env fuel ~full m.vl_default;
        }
  | HJump (label, args) -> CJump (label, List.map (quote env fuel ~full) args)

(* ------------------------------------------------------------------ *)
(* Conversion                                                         *)
(* ------------------------------------------------------------------ *)

let sort_conv s1 s2 =
  match (s1, s2) with
  | SType l1, SType l2 | STrait l1, STrait l2 -> Core_term.level_equal l1 l2
  | SEffect, SEffect | SEffects, SEffects | SLevel, SLevel -> true
  | _ -> false

let rec conv_value env fuel a b =
  tick fuel;
  match (a, b) with
  | VSort s1, VSort s2 -> sort_conv s1 s2
  | VEffRow (i1, t1), VEffRow (i2, t2) ->
      t1 = t2 && List.length i1 = List.length i2 && List.for_all2 (conv_value env fuel) i1 i2
  | VLit l1, VLit l2 -> lit_equal l1 l2
  | VPi (b1, i1, t1, c1), VPi (b2, i2, t2, c2) ->
      Core_ir.qty_equal b1.vb_qty b2.vb_qty
      && b1.vb_info = b2.vb_info
      && conv_value env fuel b1.vb_ty b2.vb_ty
      && t1 = t2
      && List.length i1 = List.length i2
      && List.for_all2 (conv_value env fuel) i1 i2
      && conv_closures env fuel
           [ (b1.vb_var, Some b1.vb_ty) ] c1
           [ (b2.vb_var, Some b2.vb_ty) ] c2
  | VLam (b1, c1), VLam (b2, c2) ->
      b1.vb_qty = b2.vb_qty
      && b1.vb_info = b2.vb_info
      && conv_value env fuel b1.vb_ty b2.vb_ty
      && conv_closures env fuel
           [ (b1.vb_var, Some b1.vb_ty) ] c1
           [ (b2.vb_var, Some b2.vb_ty) ] c2
  | VTyCon (s1, l1, a1), VTyCon (s2, l2, a2) ->
      Symbol.equal s1 s2
      && List.length l1 = List.length l2
      && List.for_all2 Core_term.level_equal l1 l2
      && conv_values env fuel a1 a2
  | VDataCon (s1, i1, p1), VDataCon (s2, i2, p2) ->
      Symbol.equal s1 s2 && conv_values env fuel i1 i2 && conv_values env fuel p1 p2
  | VStruct (s1, i1, p1), VStruct (s2, i2, p2) ->
      Symbol.equal s1 s2 && conv_values env fuel i1 i2 && conv_values env fuel p1 p2
  | VTuple a1, VTuple a2 | VTupleTy a1, VTupleTy a2 -> conv_values env fuel a1 a2
  | VNat (k1, n1), VNat (k2, n2) -> Z.equal k1 k2 && conv_neutral_opt env fuel n1 n2
  | VNat (k, Some u), VNeutral n | VNeutral n, VNat (k, Some u) ->
      Z.equal k Z.zero && conv_neutral env fuel u n
  | VNeutral n1, VNeutral n2 -> conv_neutral env fuel n1 n2
  | VStuck t1, VStuck t2 -> Stdlib.compare t1 t2 = 0
  | _ -> false

and conv_values env fuel xs ys =
  List.length xs = List.length ys && List.for_all2 (conv_value env fuel) xs ys

and conv_neutral_opt env fuel a b =
  match (a, b) with
  | None, None -> true
  | Some x, Some y -> conv_neutral env fuel x y
  | _ -> false

and conv_neutral env fuel a b =
  match (a, b) with
  | NAdd (u1, v1), NAdd (u2, v2) | NSubSat (u1, v1), NSubSat (u2, v2) ->
      conv_neutral env fuel u1 u2 && conv_value env fuel v1 v2
  | NApp (h1, s1), NApp (h2, s2) ->
      List.length s1 = List.length s2
      && conv_head env fuel h1 h2
      && List.for_all2 (fun (_, x) (_, y) -> conv_value env fuel x y) s1 s2
  | _ -> false

and conv_head env fuel h1 h2 =
  match (h1, h2) with
  | HV v1, HV v2 -> Symbol.equal v1 v2
  | HG (s1, l1), HG (s2, l2) ->
      Symbol.equal s1 s2
      && List.length l1 = List.length l2
      && List.for_all2 Core_term.level_equal l1 l2
  | HI (i1, l1), HI (i2, l2) ->
      i1 = i2 && List.length l1 = List.length l2 && List.for_all2 Core_term.level_equal l1 l2
  | HProj (s1, i1, t1), HProj (s2, i2, t2) -> s1 = s2 && i1 = i2 && conv_value env fuel t1 t2
  | HTupleProj (i1, t1), HTupleProj (i2, t2) -> i1 = i2 && conv_value env fuel t1 t2
  | HJump (l1, a1), HJump (l2, a2) -> Symbol.equal l1 l2 && conv_values env fuel a1 a2
  | HMatch m1, HMatch m2 -> conv_match env fuel m1 m2
  | HMatchLit m1, HMatchLit m2 ->
      conv_value env fuel m1.vl_scrut m2.vl_scrut
      && conv_value env fuel m1.vl_ty m2.vl_ty
      && List.length m1.vl_cases = List.length m2.vl_cases
      && List.for_all2
           (fun (l1, c1) (l2, c2) ->
             lit_equal l1 l2 && conv_closures env fuel [] c1 [] c2)
           m1.vl_cases m2.vl_cases
      && conv_closures env fuel [] m1.vl_default [] m2.vl_default
  | _ -> false

and conv_match env fuel m1 m2 =
  conv_value env fuel m1.vm_scrut m2.vm_scrut
  && conv_value env fuel m1.vm_scrut_ty m2.vm_scrut_ty
  && conv_value env fuel m1.vm_motive m2.vm_motive
  && List.length m1.vm_impossibles = List.length m2.vm_impossibles
  && List.for_all2
       (fun (s1, w1) (s2, w2) -> Symbol.equal s1 s2 && w1 = w2)
       m1.vm_impossibles m2.vm_impossibles
  && List.length m1.vm_branches = List.length m2.vm_branches
  && List.for_all2
       (fun (b1 : vbranch) (b2 : vbranch) ->
         Symbol.equal b1.vb_ctor b2.vb_ctor
         && List.length b1.vb_binders = List.length b2.vb_binders
         && List.for_all2
              (fun (_, q1, t1) (_, q2, t2) -> q1 = q2 && conv_value env fuel t1 t2)
              b1.vb_binders b2.vb_binders
         && conv_closures env fuel
              (List.map (fun (v, _, ty) -> (v, Some ty)) b1.vb_binders) b1.vb_body
              (List.map (fun (v, _, ty) -> (v, Some ty)) b2.vb_binders) b2.vb_body)
       m1.vm_branches m2.vm_branches

(* Compare two closures under a shared rigid neutral per binder. The left
   binder symbols serve as the shared representatives; the two contexts are
   disjoint, so this is capture-free and alpha-rigid. *)
and conv_closures env fuel binders1 c1 binders2 c2 =
  if List.length binders1 <> List.length binders2 then false
  else
    let shared = List.map (fun (v, _) -> v) binders1 in
    let bind ctx binders =
      List.fold_left2
        (fun c (v, ty) r -> bind_value c v ty (self_value r))
        ctx binders shared
    in
    let ctx1 = bind c1.clo_ctx binders1 in
    let ctx2 = bind c2.clo_ctx binders2 in
    conv_value env fuel (eval env fuel ctx1 c1.clo_body) (eval env fuel ctx2 c2.clo_body)

(* ------------------------------------------------------------------ *)
(* Public interface                                                   *)
(* ------------------------------------------------------------------ *)

let with_fuel f = f { left = max_nbe_steps }

let normalize env tm = with_fuel (fun fuel -> quote env fuel ~full:true (eval env fuel empty_ctx tm))

let whnf env tm = with_fuel (fun fuel -> quote env fuel ~full:false (eval env fuel empty_ctx tm))

let conv env a b =
  with_fuel (fun fuel ->
      conv_value env fuel (eval env fuel empty_ctx a) (eval env fuel empty_ctx b))
