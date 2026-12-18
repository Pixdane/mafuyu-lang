(* Decide: bounded arithmetic decision procedure for the kernel's Nat indices.

   Everything here is driven by *shape* plus registered intrinsic / lang item
   hooks; no standard library symbol name or path is mentioned.

   Propositions checked here are equalities [Equal lhs rhs], recognised
   structurally as a nominal family with exactly one nullary constructor whose
   return type repeats its last two arguments.  [lhs] and [rhs] are either Nat
   terms (linear arithmetic over [Zero]/[Succ]/[natAdd]/[natMul]/[natSubSat])
   or Bool terms (comparisons, literals and total [if-then-else] matches).

   Boolean structure is expanded into a bounded DNF; every clause is checked
   with an exact integer Fourier-Motzkin procedure over Zarith integers.  Only
   Nat comparisons ever reach the linear solver, so 63-bit wrapping [Int] can
   never be admitted into LIA. *)

(* ------------------------------------------------------------------ *)
(* Normalisation helpers                                              *)
(* ------------------------------------------------------------------ *)

let whnf env tm = Nbe.whnf env tm
let conv env a b = Nbe.conv env a b

let rec spine t acc =
  match t with
  | Core_ir.CApp (f, _, a) -> spine f (a :: acc)
  | _ -> (t, acc)

let type_spine env tm =
  match whnf env tm with
  | Core_ir.CTyCon (s, lvls, args) -> Some (s, lvls, args)
  | t -> (
      let head, args = spine t [] in
      match head with
      | Core_ir.CTyCon (s, lvls, args0) -> Some (s, lvls, args0 @ args)
      | _ -> None)

(* ------------------------------------------------------------------ *)
(* Intrinsic dispatch by tag, never by name                           *)
(* ------------------------------------------------------------------ *)

let intrinsic_of_symbol env s =
  match Core_env.find_def env s with
  | Some { Core_ir.def_intrinsic = Some id; _ } -> Some id
  | _ ->
      Intrinsic_id.Map.fold
        (fun id sym acc ->
          match acc with
          | Some _ -> acc
          | None -> if Symbol.equal sym s then Some id else None)
        env.Core_env.intrinsics None

(* Recognise a call by *either* its [CIntrinsic] node or its registered
   global symbol, so that both post-elaboration shapes are covered. *)
let decompose_intrinsic env tm =
  match whnf env tm with
  | Core_ir.CIntrinsic (id, _, args) -> Some (id, args)
  | t -> (
      let head, args = spine t [] in
      match head with
      | Core_ir.CIntrinsic (id, _, args0) -> Some (id, args0 @ args)
      | Core_ir.CGlobal (s, _) ->
          Option.map (fun id -> (id, args)) (intrinsic_of_symbol env s)
      | _ -> None)

let nat_comparison env tm =
  match decompose_intrinsic env tm with
  | Some
      ( (Intrinsic_id.Nat_eq | Intrinsic_id.Nat_le | Intrinsic_id.Nat_lt) as id,
        [ a; b ] ) ->
      Some (id, a, b)
  | _ -> None

(* ------------------------------------------------------------------ *)
(* Bool shape                                                         *)
(* ------------------------------------------------------------------ *)

let is_bool_ctor env c =
  match Nbe.bool_ctors env with
  | Some (f, t) -> Symbol.equal c f || Symbol.equal c t
  | None -> false

let bool_value env tm =
  match whnf env tm with
  | Core_ir.CLit (Literal.LBool flag) -> Some flag
  | Core_ir.CDataCon (c, _, []) -> (
      match Nbe.bool_ctors env with
      | Some (f, _) when Symbol.equal c f -> Some false
      | Some (_, t) when Symbol.equal c t -> Some true
      | _ -> None)
  | _ -> None

let nat_type_sym env =
  match Core_env.lang env Lang_item.Nat_type with
  | Some s -> Some s
  | None -> Core_env.intrinsic env Intrinsic_id.Ty_nat

let int_type_sym env = Core_env.intrinsic env Intrinsic_id.Ty_int

let bool_type_sym env =
  match Core_env.lang env Lang_item.Bool_type with
  | Some s -> Some s
  | None -> Core_env.intrinsic env Intrinsic_id.Ty_bool

let is_nominal_ty env sym ty =
  match type_spine env ty with
  | Some (s, _, _) -> Symbol.equal s sym
  | None -> false

let is_nat_type env ty =
  match nat_type_sym env with Some s -> is_nominal_ty env s ty | None -> false

let is_int_type env ty =
  match int_type_sym env with Some s -> is_nominal_ty env s ty | None -> false

let is_bool_ty env ty =
  match bool_type_sym env with
  | Some b -> is_nominal_ty env b ty
  | None -> false

(* A Bool match is only a boolean connective when it covers both
   constructors; a partial match may be stuck in the omitted world. *)
let covers_bool env branches =
  match Nbe.bool_ctors env with
  | None -> false
  | Some (f, t) ->
      let has c =
        List.exists
          (fun (b : Core_ir.c_branch) -> Symbol.equal b.Core_ir.ctor_sym c)
          branches
      in
      has f && has t

(* Is the term *Bool-valued*?  A total match on Bool is only Bool-valued when
   every branch is, so that a Nat-valued [if b then 1 else 2] is never mistaken
   for a proposition. *)
let rec bool_shaped ?(depth = 16) env tm =
  if depth <= 0 then false
  else
    match whnf env tm with
    | Core_ir.CDataCon (c, _, _) -> is_bool_ctor env c
    | Core_ir.CMatch { scrut_ty; branches; _ }
      when is_bool_ty env scrut_ty && covers_bool env branches ->
        List.for_all
          (fun (b : Core_ir.c_branch) -> bool_shaped ~depth:(depth - 1) env b.Core_ir.rhs)
          branches
    | t -> nat_comparison env t <> None

(* Shape predicates for the Nat/Int boundary.  Nat-valued *operators* mark
   their arguments Nat (their signatures guarantee it), but a bare variable has
   no type here, so it is never assumed Nat and never assumed non-negative. *)
let nat_zero_sym env = Core_env.lang env Lang_item.Nat_zero
let nat_succ_sym env = Core_env.lang env Lang_item.Nat_succ

let nat_intrinsic_id env tm =
  match decompose_intrinsic env tm with
  | Some ((Intrinsic_id.Nat_add | Intrinsic_id.Nat_sub_sat | Intrinsic_id.Nat_mul) as id, _) ->
      Some id
  | _ -> None

(* A term that is *recognisably* 63-bit [Int]: an [Int] intrinsic or an [LInt]
   literal.  Such a term is never handed to the linear solver, because [Int] is
   bounded and wraps, so Nat reasoning about it would be unsound. *)
let rec int_shaped ?(depth = 16) env tm =
  if depth <= 0 then false
  else
    let tm = whnf env tm in
    match tm with
    | Core_ir.CLit (Literal.LInt _) -> true
    | Core_ir.CIntrinsic
        ( ( Intrinsic_id.Int_add_wrap | Intrinsic_id.Int_sub_wrap
          | Intrinsic_id.Int_mul_wrap | Intrinsic_id.Int_neg_wrap
          | Intrinsic_id.Int_div_cps | Intrinsic_id.Int_mod_cps
          | Intrinsic_id.Int_eq | Intrinsic_id.Int_lt | Intrinsic_id.Int_le
          | Intrinsic_id.Int_show ),
          _,
          _ ) ->
        true
    | Core_ir.CApp _ -> (
        let head, _ = spine tm [] in
        match head with
        | Core_ir.CGlobal (s, _) ->
            List.exists
              (fun id ->
                match Core_env.intrinsic env id with
                | Some s' -> Symbol.equal s s'
                | None -> false)
              [
                Intrinsic_id.Int_add_wrap;
                Intrinsic_id.Int_sub_wrap;
                Intrinsic_id.Int_mul_wrap;
                Intrinsic_id.Int_neg_wrap;
                Intrinsic_id.Int_div_cps;
                Intrinsic_id.Int_mod_cps;
                Intrinsic_id.Int_eq;
                Intrinsic_id.Int_lt;
                Intrinsic_id.Int_le;
              ]
        | _ -> false)
    | Core_ir.CMatch { scrut_ty; branches; _ } ->
        (* Only a Bool-shaped match can hide Int behind it; anything else is
           left to the atom path. *)
        if is_bool_ty env scrut_ty then
          List.exists
            (fun (br : Core_ir.c_branch) ->
              int_shaped ~depth:(depth - 1) env br.Core_ir.rhs)
            branches
        else false
    | _ -> false

(* Rewrite the two immutable-array length equations structurally so that
   [immArrayLength [x,y,z]] is [3] and
   [immArrayLength (immArrayAppend xs ys)] is
   [natAdd (immArrayLength xs) (immArrayLength ys)] everywhere, including as
   arguments of otherwise rigid neutral atoms. *)
let rec rewrite_array_lengths env tm =
  let r = rewrite_array_lengths env in
  let row (r' : Core_ir.eff_row) =
    { r' with eff_items = List.map r r'.eff_items }
  in
  match tm with
  | Core_ir.CIntrinsic (Intrinsic_id.Imm_array_length, lvls, args) -> (
      let args = List.map r args in
      match List.rev args with
      | [] -> Core_ir.CIntrinsic (Intrinsic_id.Imm_array_length, lvls, args)
      | arg :: rev_prefix -> (
          match decompose_intrinsic env arg with
          | Some (Intrinsic_id.Imm_array_lit, a) ->
              let n = match a with _ :: elems -> List.length elems | [] -> 0 in
              Core_ir.CLit (Literal.LNat (Z.of_int (max 0 n)))
          | Some (Intrinsic_id.Imm_array_append, a) when List.length a >= 2 ->
              let n = List.length a in
              let xs = List.nth a (n - 2) and ys = List.nth a (n - 1) in
              let lx =
                r (Core_ir.CIntrinsic (Intrinsic_id.Imm_array_length, [], [ xs ]))
              in
              let ly =
                r (Core_ir.CIntrinsic (Intrinsic_id.Imm_array_length, [], [ ys ]))
              in
              Core_ir.CIntrinsic (Intrinsic_id.Nat_add, [], [ lx; ly ])
          | _ ->
              Core_ir.CIntrinsic
                (Intrinsic_id.Imm_array_length, lvls, List.rev (arg :: rev_prefix))))
  | Core_ir.CIntrinsic (id, lvls, args) ->
      Core_ir.CIntrinsic (id, lvls, List.map r args)
  | Core_ir.CVar _ | Core_ir.CGlobal _ | Core_ir.CSort _ | Core_ir.CLit _ -> tm
  | Core_ir.CEffRow e -> Core_ir.CEffRow (row e)
  | Core_ir.CPi (b, eff, ret) ->
      Core_ir.CPi ({ b with Core_ir.ty = r b.Core_ir.ty }, row eff, r ret)
  | Core_ir.CLam (b, body) ->
      Core_ir.CLam ({ b with Core_ir.ty = r b.Core_ir.ty }, r body)
  | Core_ir.CApp (f, q, a) -> Core_ir.CApp (r f, q, r a)
  | Core_ir.CLet l ->
      Core_ir.CLet
        { l with ty = r l.ty; rhs = r l.rhs; body = r l.body }
  | Core_ir.CLetRec (bs, body) ->
      Core_ir.CLetRec
        (List.map (fun (v, ty, rhs) -> (v, r ty, r rhs)) bs, r body)
  | Core_ir.CJoin j ->
      Core_ir.CJoin
        {
          j with
          params = List.map (fun (v, q, ty) -> (v, q, r ty)) j.params;
          join_ty = r j.join_ty;
          join_eff = row j.join_eff;
          join_body = r j.join_body;
          rest = r j.rest;
        }
  | Core_ir.CJump (l, args) -> Core_ir.CJump (l, List.map r args)
  | Core_ir.CTupleTy ts -> Core_ir.CTupleTy (List.map r ts)
  | Core_ir.CTuple ts -> Core_ir.CTuple (List.map r ts)
  | Core_ir.CTupleProj (t, i) -> Core_ir.CTupleProj (r t, i)
  | Core_ir.CTyCon (s, lvls, args) -> Core_ir.CTyCon (s, lvls, List.map r args)
  | Core_ir.CDataCon (s, idxs, payload) ->
      Core_ir.CDataCon (s, List.map r idxs, List.map r payload)
  | Core_ir.CStruct (s, idxs, fields) ->
      Core_ir.CStruct (s, List.map r idxs, List.map r fields)
  | Core_ir.CProj p -> Core_ir.CProj { p with target = r p.target }
  | Core_ir.CMatch m ->
      Core_ir.CMatch
        {
          m with
          scrut = r m.scrut;
          scrut_ty = r m.scrut_ty;
          motive = r m.motive;
          branches =
            List.map
              (fun (b : Core_ir.c_branch) ->
                {
                  b with
                  Core_ir.bound_vars =
                    List.map (fun (v, q, ty) -> (v, q, r ty)) b.Core_ir.bound_vars;
                  rhs = r b.Core_ir.rhs;
                })
              m.branches;
        }
  | Core_ir.CMatchLit m ->
      Core_ir.CMatchLit
        {
          scrut = r m.scrut;
          ty = r m.ty;
          cases = List.map (fun (l, rhs) -> (l, r rhs)) m.cases;
          default = r m.default;
        }
  | Core_ir.CPerform p ->
      Core_ir.CPerform
        {
          p with
          eff_args = List.map r p.eff_args;
          args = List.map r p.args;
        }
  | Core_ir.CHandle h ->
      Core_ir.CHandle
        {
          h with
          body = r h.body;
          body_ty = r h.body_ty;
          ans_ty = r h.ans_ty;
          ret_body = r h.ret_body;
          handlers =
            List.map
              (fun (hd : Core_ir.c_eff_handler) ->
                {
                  hd with
                  Core_ir.eff_args = List.map r hd.eff_args;
                  ops =
                    List.map
                      (fun (op : Core_ir.c_handler_op) ->
                        {
                          op with
                          Core_ir.params =
                            List.map (fun (v, ty) -> (v, r ty)) op.Core_ir.params;
                          k_mode =
                            (match op.Core_ir.k_mode with
                            | Core_ir.KUnused -> Core_ir.KUnused
                            | Core_ir.KTail (v, ty) -> Core_ir.KTail (v, r ty)
                            | Core_ir.KScoped (v, ty) -> Core_ir.KScoped (v, r ty)
                            | Core_ir.KDetached (v, ty) -> Core_ir.KDetached (v, r ty));
                          body = r op.Core_ir.body;
                        })
                      hd.ops;
                })
              h.handlers;
        }
  | Core_ir.CMask m ->
      Core_ir.CMask
        {
          m with
          eff_args = List.map r m.eff_args;
          body = r m.body;
        }

(* Normalise a Nat-domain term through NbE before it is treated as an atom.
   Fuelled normalization can expose literal array lengths and beta/delta
   equalities; if the fuel bound is hit we fall back to weak head
   normalization. *)
let normalize_nat env tm =
  let tm = try Nbe.normalize env tm with Nbe.Out_of_fuel _ -> whnf env tm in
  rewrite_array_lengths env tm

let peel_type_args env ty args =
  let rec go ty args =
    match whnf env ty, args with
    | Core_ir.CPi (b, _, ret), _ when
        (match whnf env b.ty with Core_ir.CSort Core_ir.SLevel -> true | _ -> false) ->
        go ret args
    | Core_ir.CPi (b, _, ret), a :: rest ->
        go (Core_term.subst b.var a ret) rest
    | _, _ -> whnf env ty
  in
  go ty args

let ctor_is_nat env c =
  match Core_env.find_ctor env c with
  | Some (n, _) -> (
      match nat_type_sym env with
      | Some ns -> Symbol.equal n.Core_ir.nominal_sym ns
      | None -> false)
  | None -> (
      match (nat_zero_sym env, nat_succ_sym env) with
      | Some z, _ when Symbol.equal z c -> true
      | _, Some s when Symbol.equal s c -> true
      | _ -> false)

let field_decl env struct_sym idx =
  match Core_env.find_nominal env struct_sym with
  | Some n -> (
      match n.Core_ir.nominal_kind with
      | Core_ir.Struct fs | Core_ir.Trait fs -> (
          match List.nth_opt fs idx with Some f -> Some (n, f) | None -> None)
      | _ -> None)
  | None -> None

let proj_nat env struct_sym idx =
  match field_decl env struct_sym idx with
  | None -> false
  | Some (n, f) ->
      let fty = f.Core_ir.field_binder.ty in
      is_nat_type env fty
      || (match whnf env fty with
         | Core_ir.CVar v ->
             List.exists
               (fun (b : Core_ir.binder) ->
                 Symbol.equal b.Core_ir.var v && is_nat_type env b.Core_ir.ty)
               n.Core_ir.nominal_params
         | _ -> false)

let proj_int env struct_sym idx =
  match field_decl env struct_sym idx with
  | None -> false
  | Some (n, f) ->
      let fty = f.Core_ir.field_binder.ty in
      is_int_type env fty
      || (match whnf env fty with
         | Core_ir.CVar v ->
             List.exists
               (fun (b : Core_ir.binder) ->
                 Symbol.equal b.Core_ir.var v && is_int_type env b.Core_ir.ty)
               n.Core_ir.nominal_params
         | _ -> false)

let intrinsic_is_nat env id args =
  match id with
  | Intrinsic_id.Nat_add
  | Intrinsic_id.Nat_sub_sat
  | Intrinsic_id.Nat_mul
  | Intrinsic_id.Imm_array_length
  | Intrinsic_id.Mut_array_length
  | Intrinsic_id.Mut_buf_length
  | Intrinsic_id.Imm_bytes_length
  | Intrinsic_id.Bytes_length
  | Intrinsic_id.Str_byte_len
  | Intrinsic_id.Chr_to_nat ->
      true
  | _ -> (
      match Core_env.intrinsic env id with
      | Some sym -> (
          match Core_env.find_def env sym with
          | Some d -> is_nat_type env (peel_type_args env d.Core_ir.def_ty args)
          | None -> false)
      | None -> false)

let intrinsic_is_int env id args =
  match id with
  | Intrinsic_id.Int_add_wrap
  | Intrinsic_id.Int_sub_wrap
  | Intrinsic_id.Int_mul_wrap
  | Intrinsic_id.Int_neg_wrap
  | Intrinsic_id.Int_div_cps
  | Intrinsic_id.Int_mod_cps
  | Intrinsic_id.Int_eq
  | Intrinsic_id.Int_lt
  | Intrinsic_id.Int_le
  | Intrinsic_id.Int_show
  | Intrinsic_id.Int_bit_and
  | Intrinsic_id.Int_bit_or
  | Intrinsic_id.Int_bit_xor
  | Intrinsic_id.Int_bit_not
  | Intrinsic_id.Int_shl
  | Intrinsic_id.Int_lsr
  | Intrinsic_id.Int_asr ->
      true
  | _ -> (
      match Core_env.intrinsic env id with
      | Some sym -> (
          match Core_env.find_def env sym with
          | Some d -> is_int_type env (peel_type_args env d.Core_ir.def_ty args)
          | None -> false)
      | None -> false)

let rec is_nat_typed ?(depth = 16) env tyenv tm =
  if depth <= 0 then false
  else
    let tm = normalize_nat env tm in
    match tm with
    | Core_ir.CLit (Literal.LNat _) -> true
    | Core_ir.CDataCon (c, _, _) -> ctor_is_nat env c
    | Core_ir.CIntrinsic (id, _, args) -> intrinsic_is_nat env id args
    | Core_ir.CVar v -> (
        match Symbol.Map.find_opt v tyenv with
        | Some ty -> is_nat_type env ty
        | None -> false)
    | Core_ir.CGlobal (s, _) -> (
        match Core_env.find_def env s with
        | Some d -> is_nat_type env d.Core_ir.def_ty
        | None -> false)
    | Core_ir.CApp _ -> (
        let head, args = spine tm [] in
        match head with
        | Core_ir.CIntrinsic (id, _, args0) ->
            intrinsic_is_nat env id (args0 @ args)
        | Core_ir.CGlobal (s, _) -> (
            match Core_env.find_def env s with
            | Some d -> is_nat_type env (peel_type_args env d.Core_ir.def_ty args)
            | None -> false)
        | Core_ir.CVar v -> (
            match Symbol.Map.find_opt v tyenv with
            | Some ty -> is_nat_type env (peel_type_args env ty args)
            | None -> false)
        | _ -> false)
    | Core_ir.CProj { struct_sym; field_idx; _ } -> proj_nat env struct_sym field_idx
    | Core_ir.CMatch { scrut_ty; branches; _ } when is_bool_ty env scrut_ty ->
        List.for_all
          (fun (br : Core_ir.c_branch) ->
            is_nat_typed ~depth:(depth - 1) env tyenv br.Core_ir.rhs)
          branches
    | Core_ir.CMatchLit { ty; _ } -> is_nat_type env ty
    | _ -> false

let rec is_int_typed ?(depth = 16) env tyenv tm =
  if depth <= 0 then false
  else
    let tm = normalize_nat env tm in
    match tm with
    | Core_ir.CLit (Literal.LInt _) -> true
    | Core_ir.CIntrinsic (id, _, args) -> intrinsic_is_int env id args
    | Core_ir.CVar v -> (
        match Symbol.Map.find_opt v tyenv with
        | Some ty -> is_int_type env ty
        | None -> false)
    | Core_ir.CGlobal (s, _) -> (
        match Core_env.find_def env s with
        | Some d -> is_int_type env d.Core_ir.def_ty
        | None -> false)
    | Core_ir.CApp _ -> (
        let head, args = spine tm [] in
        match head with
        | Core_ir.CIntrinsic (id, _, args0) -> intrinsic_is_int env id (args0 @ args)
        | Core_ir.CGlobal (s, _) -> (
            match Core_env.find_def env s with
            | Some d -> is_int_type env (peel_type_args env d.Core_ir.def_ty args)
            | None -> false)
        | Core_ir.CVar v -> (
            match Symbol.Map.find_opt v tyenv with
            | Some ty -> is_int_type env (peel_type_args env ty args)
            | None -> false)
        | _ -> false)
    | Core_ir.CProj { struct_sym; field_idx; _ } -> proj_int env struct_sym field_idx
    | Core_ir.CMatch { scrut_ty; branches; _ } when is_bool_ty env scrut_ty ->
        List.exists
          (fun (br : Core_ir.c_branch) ->
            is_int_typed ~depth:(depth - 1) env tyenv br.Core_ir.rhs)
          branches
    | Core_ir.CMatchLit { ty; _ } -> is_int_type env ty
    | _ -> false

let is_definitely_non_nat env tyenv tm =
  if int_shaped env tm || is_int_typed env tyenv tm then true
  else
    let tm = normalize_nat env tm in
    match tm with
    | Core_ir.CLit (Literal.LNat _) -> false
    | Core_ir.CLit _ -> true
    | Core_ir.CDataCon (c, _, _) -> not (ctor_is_nat env c)
    | Core_ir.CVar _ -> false
    | Core_ir.CIntrinsic (id, _, args) -> not (intrinsic_is_nat env id args)
    | Core_ir.CApp _ -> not (is_nat_typed env tyenv tm)
    | Core_ir.CProj { struct_sym; field_idx; _ } -> not (proj_nat env struct_sym field_idx)
    | Core_ir.CGlobal _ -> not (is_nat_typed env tyenv tm)
    | Core_ir.CMatch { scrut_ty; branches; _ } ->
        if is_bool_ty env scrut_ty then
          not
            (List.for_all
               (fun (br : Core_ir.c_branch) -> is_nat_typed env tyenv br.Core_ir.rhs)
               branches)
        else true
    | _ -> true

(* ------------------------------------------------------------------ *)
(* Linear forms over Nat atoms                                        *)
(* ------------------------------------------------------------------ *)

type lin = { cst : Z.t; co : (int * Z.t) list }

let zero_lin = { cst = Z.zero; co = [] }

let add_co xs ys =
  let tbl = Hashtbl.create 8 in
  List.iter
    (fun (v, a) ->
      let prev = match Hashtbl.find_opt tbl v with Some b -> b | None -> Z.zero in
      Hashtbl.replace tbl v (Z.add a prev))
    (xs @ ys);
  Hashtbl.fold
    (fun v a acc -> if Z.equal a Z.zero then acc else (v, a) :: acc)
    tbl []

let scale_co k xs =
  if Z.equal k Z.zero then [] else List.map (fun (v, a) -> (v, Z.mul a k)) xs

let lin_add a b = { cst = Z.add a.cst b.cst; co = add_co a.co b.co }
let lin_neg a = { cst = Z.neg a.cst; co = scale_co (Z.neg Z.one) a.co }
let lin_sub a b = lin_add a (lin_neg b)
let lin_const z = { cst = z; co = [] }

(* ------------------------------------------------------------------ *)
(* Constraint store: [cst + sum a_i v_i <= 0] with integer coefficients *)
(* ------------------------------------------------------------------ *)

type cstr = { cst : Z.t; terms : (int * Z.t) list }

let mk_cstr cst terms =
  let terms = add_co terms [] in
  let g = List.fold_left (fun g (_, a) -> Z.gcd g (Z.abs a)) Z.zero terms in
  if Z.equal g Z.zero || Z.equal g Z.one then { cst; terms }
  else
    {
      cst = Z.cdiv cst g;
      terms = List.map (fun (v, a) -> (v, Z.divexact a g)) terms;
    }

let le0 (l : lin) = [ mk_cstr l.cst l.co ]
let lt0 (l : lin) = [ mk_cstr (Z.succ l.cst) l.co ]

(* One [store] spans a whole goal (all worlds and guard branches) so that the
   same syntactic atom always gets the same variable.  Consequences that only
   hold in one world (disjunctions from saturated subtraction or [<>]) are
   collected per world in [concl] and never leak across worlds. *)
type store = {
  mutable atoms : (Core_ir.tm * int * bool) list; (* term, variable, is-Nat *)
  mutable next : int;
  mutable disj : (cstr list * cstr list) list;
  tyenv : Core_ir.tm Symbol.Map.t;
}

let new_store ?(tyenv = Symbol.Map.empty) () = { atoms = []; next = 0; disj = []; tyenv }

(* Atoms remember whether they are known to denote a Nat: only those may take
   the non-negativity constraint.  This is what keeps [Int] out of LIA. *)
let var_of st env ~nat tm =
  let tm = normalize_nat env tm in
  let nat = nat || is_nat_typed env st.tyenv tm in
  match List.find_opt (fun (a, _, _) -> conv env a tm) st.atoms with
  | Some (a, v, n) ->
      if nat && not n then
        st.atoms <-
          List.map
            (fun (x, w, m) -> if x == a then (x, w, true) else (x, w, m))
            st.atoms;
      v
  | None ->
      let v = st.next in
      st.next <- v + 1;
      st.atoms <- (tm, v, nat) :: st.atoms;
      v

let atom_is_nat st v =
  List.exists (fun (_, w, n) -> w = v && n) st.atoms

exception Too_complex

let rec array_len_lin env st disj arg =
  let arg = normalize_nat env arg in
  match decompose_intrinsic env arg with
  | Some (Intrinsic_id.Imm_array_lit, args) ->
      let n = max 0 (List.length args - 1) in
      lin_const (Z.of_int n)
  | Some (Intrinsic_id.Imm_array_append, args) when List.length args >= 2 ->
      let n = List.length args in
      let xs = List.nth args (n - 2) and ys = List.nth args (n - 1) in
      lin_add (array_len_lin env st disj xs) (array_len_lin env st disj ys)
  | _ ->
      let full = Core_ir.CIntrinsic (Intrinsic_id.Imm_array_length, [], [ arg ]) in
      let v = var_of st env ~nat:true full in
      { cst = Z.zero; co = [ (v, Z.one) ] }

let rec lin_of env st disj ~nat tm =
  let tm = normalize_nat env tm in
  let nat = nat || is_nat_typed env st.tyenv tm in
  match tm with
  | Core_ir.CLit (Literal.LNat z) -> lin_const z
  | Core_ir.CDataCon (c, _, []) -> (
      match nat_zero_sym env with
      | Some z when Symbol.equal z c -> zero_lin
      | _ ->
          let v = var_of st env ~nat tm in
          { cst = Z.zero; co = [ (v, Z.one) ] })
  | Core_ir.CDataCon (c, _, [ a ]) -> (
      match nat_succ_sym env with
      | Some su when Symbol.equal su c ->
          lin_add (lin_of env st disj ~nat:true a) (lin_const Z.one)
      | _ ->
          let v = var_of st env ~nat tm in
          { cst = Z.zero; co = [ (v, Z.one) ] })
  | _ -> (
      match decompose_intrinsic env tm with
      | Some (Intrinsic_id.Imm_array_length, args) when args <> [] ->
          let arg = List.nth args (List.length args - 1) in
          array_len_lin env st disj arg
      | Some (Intrinsic_id.Nat_add, [ a; b ]) ->
          lin_add (lin_of env st disj ~nat:true a) (lin_of env st disj ~nat:true b)
      | Some (Intrinsic_id.Nat_mul, [ a; b ]) -> (
          let la = lin_of env st disj ~nat:true a
          and lb = lin_of env st disj ~nat:true b in
          if la.co = [] then { cst = Z.mul la.cst lb.cst; co = scale_co la.cst lb.co }
          else if lb.co = [] then
            { cst = Z.mul lb.cst la.cst; co = scale_co lb.cst la.co }
          else
            (* Non-linear product: a fresh atom (sound over-approximation). *)
            let v = var_of st env ~nat:true tm in
            { cst = Z.zero; co = [ (v, Z.one) ] })
      | Some (Intrinsic_id.Nat_sub_sat, [ a; b ]) ->
          let la = lin_of env st disj ~nat:true a
          and lb = lin_of env st disj ~nat:true b in
          let d = lin_sub la lb in
          let v = var_of st env ~nat:true tm in
          let z = { cst = Z.zero; co = [ (v, Z.one) ] } in
          (* z = max(0, a - b) is piecewise linear. *)
          let branch_pos =
            le0 (lin_neg d) @ le0 (lin_sub z d) @ le0 (lin_sub d z)
          in
          let branch_neg = le0 d @ le0 z @ le0 (lin_neg z) in
          disj := (branch_pos, branch_neg) :: !disj;
          z
      | _ ->
          let v = var_of st env ~nat tm in
          { cst = Z.zero; co = [ (v, Z.one) ] })

(* ------------------------------------------------------------------ *)
(* Fourier-Motzkin feasibility                                        *)
(* ------------------------------------------------------------------ *)

(* Every atom in a store comes from translating [Nat] comparisons or their
   subterms, so all of them denote natural numbers; their non-negativity is a
   sound extra constraint.  No 63-bit [Int] term is ever translated here. *)
let nonneg v = mk_cstr Z.zero [ (v, Z.neg Z.one) ]

(* Constraints are integral, and combining a strictly positive with a strictly
   negative occurrence of [v] keeps integrality, so no rounding is needed. *)
let eliminate var cs =
  let pos = ref [] and neg = ref [] and keep = ref [] in
  List.iter
    (fun c ->
      match List.assoc_opt var c.terms with
      | None -> keep := c :: !keep
      | Some a ->
          if Z.sign a > 0 then pos := (c, a) :: !pos
          else if Z.sign a < 0 then neg := (c, a) :: !neg
          else keep := c :: !keep)
    cs;
  let produced =
    if !pos = [] || !neg = [] then []
    else
      List.concat_map
        (fun (cu, au) ->
          List.map
            (fun (cl, al) ->
              let m1 = Z.abs al and m2 = au in
              mk_cstr
                (Z.add (Z.mul cu.cst m1) (Z.mul cl.cst m2))
                (add_co (scale_co m1 cu.terms) (scale_co m2 cl.terms)))
            !neg)
        !pos
  in
  produced @ List.map (fun c -> mk_cstr c.cst c.terms) !keep

let feasible_system st disj base =
  try
    let choices =
      List.fold_left
        (fun acc (b1, b2) ->
          if List.length acc * 2 > 16 then raise Too_complex
          else List.concat_map (fun cs -> [ cs @ b1; cs @ b2 ]) acc)
        [ [] ] disj
    in
    List.exists
      (fun extra ->
        let nat_cs =
          List.filter_map
            (fun v -> if atom_is_nat st v then Some (nonneg v) else None)
            (List.init st.next Fun.id)
        in
        let cs = base @ extra @ nat_cs in
        let cs =
          List.fold_left (fun cs v -> eliminate v cs) cs (List.init st.next Fun.id)
        in
        if List.length cs > 4096 then raise Too_complex;
        not (List.exists (fun c -> c.terms = [] && Z.sign c.cst > 0) cs))
      choices
  with Too_complex -> true

(* ------------------------------------------------------------------ *)
(* Equality propositions                                              *)
(* ------------------------------------------------------------------ *)

let single_nullary_ctor env s =
  match Core_env.find_nominal env s with
  | Some { Core_ir.nominal_kind = Core_ir.Enum cargs; _ } -> (
      match cargs with
      | [ c ] when c.Core_ir.ctor_args = [] -> Some c
      | _ -> None)
  | _ -> None

(* The goal is an equality when it is headed by a nominal with a single nullary
   constructor whose declared return repeats its last two index arguments. *)
let equality_sides env goal =
  match type_spine env goal with
  | Some (s, _, args) when List.length args >= 2 -> (
      match single_nullary_ctor env s with
      | None -> None
      | Some ctor -> (
          match type_spine env ctor.Core_ir.ctor_ret with
          | Some (_, _, rargs) when List.length rargs >= 2 -> (
              (* The defining pattern must repeat its last two index arguments;
                 the suffix alignment tolerates any extra prefix parameters. *)
              let k = List.length rargs in
              match (List.nth rargs (k - 2), List.nth rargs (k - 1)) with
              | Core_ir.CVar v, Core_ir.CVar w when Symbol.equal v w ->
                  let n = List.length args in
                  Some (List.nth args (n - 2), List.nth args (n - 1))
              | _ -> None)
          | _ -> None))
  | _ -> None

(* ------------------------------------------------------------------ *)
(* QZero assumption and refinement harvesting                         *)
(* ------------------------------------------------------------------ *)

let boolish env tm = bool_value env tm <> None || bool_shaped env tm

let subst_terms subst tm =
  List.fold_left (fun acc (var, repl) -> Core_term.subst var repl acc) tm subst

(* Collect in-scope typing facts and visible QZero refinement equalities of a
   struct-typed local variable, e.g. [xs : Vec n a] contributes the equality
   [immArrayLength xs.raw = n] from the field [0 sizeOk]. *)
let harvest_local_refinements env locals =
  let tyenv = ref Symbol.Map.empty in
  List.iter (fun (v, ty) -> tyenv := Symbol.Map.add v ty !tyenv) locals;
  let eqs = ref [] in
  let is_level_binder (b : Core_ir.binder) =
    match whnf env b.Core_ir.ty with
    | Core_ir.CSort Core_ir.SLevel -> true
    | _ -> false
  in
  List.iter
    (fun (x, ty) ->
      let ty = whnf env ty in
      match type_spine env ty with
      | Some (sym, _, args) -> (
          match Core_env.find_nominal env sym with
          | Some n when not n.Core_ir.nominal_opaque -> (
              match n.Core_ir.nominal_kind with
              | Core_ir.Struct fields ->
                  let value_params =
                    List.filter (fun b -> not (is_level_binder b)) n.Core_ir.nominal_params
                  in
                  if List.length value_params = List.length args then (
                    let subst = ref [] in
                    let rec bind_params ps as_ =
                      match (ps, as_) with
                      | b :: bs, a :: aa ->
                          let bty = subst_terms !subst b.Core_ir.ty in
                          (match whnf env a with
                          | Core_ir.CVar v -> tyenv := Symbol.Map.add v bty !tyenv
                          | _ -> ());
                          subst := (b.Core_ir.var, a) :: !subst;
                          bind_params bs aa
                      | _ -> ()
                    in
                    bind_params value_params args;
                    List.iteri
                      (fun i (f : Core_ir.field) ->
                        let fty = subst_terms !subst f.Core_ir.field_binder.ty in
                        if f.Core_ir.field_binder.qty = Core_ir.QZero then (
                          match equality_sides env fty with
                          | Some (a, b) -> eqs := (a, b) :: !eqs
                          | None -> ());
                        let proj =
                          Core_ir.CProj
                            {
                              target = Core_ir.CVar x;
                              struct_sym = sym;
                              field_idx = i;
                            }
                        in
                        subst := (f.Core_ir.field_binder.var, proj) :: !subst)
                      fields)
              | _ -> ())
          | _ -> ())
      | None -> ())
    locals;
  (!tyenv, !eqs)

let equality_pairs_of_assumptions env assumptions =
  List.filter_map
    (fun a ->
      match equality_sides env a with
      | Some (x, y) when not (boolish env x) && not (boolish env y) -> Some (x, y)
      | _ -> None)
    assumptions

(* A QZero equality hypothesis [Equal x y] over Nat-domain terms contributes
   the two linear inequalities [x <= y] and [y <= x].  Bool equalities are
   handled by the Boolean route and 63-bit [Int] terms are never admitted. *)
let nat_eq_assumptions env tyenv x y =
  if boolish env x || boolish env y then []
  else if
    int_shaped env x || int_shaped env y || is_int_typed env tyenv x
    || is_int_typed env tyenv y
  then []
  else if is_definitely_non_nat env tyenv x || is_definitely_non_nat env tyenv y then []
  else
    [
      Core_ir.CIntrinsic (Intrinsic_id.Nat_le, [], [ x; y ]);
      Core_ir.CIntrinsic (Intrinsic_id.Nat_le, [], [ y; x ]);
    ]

let prepare_env env ~locals assumptions =
  let tyenv, local_eqs = harvest_local_refinements env locals in
  let assumption_eqs = equality_pairs_of_assumptions env assumptions in
  let extra =
    List.concat_map
      (fun (x, y) -> nat_eq_assumptions env tyenv x y)
      (local_eqs @ assumption_eqs)
  in
  (tyenv, assumptions @ extra)

(* ------------------------------------------------------------------ *)
(* Boolean clauses                                                    *)
(* ------------------------------------------------------------------ *)

type lit = { atom : Core_ir.tm; pos : bool }
type clause = lit list

let max_clauses = 64
let max_variants = 64

let conj cap xs ys =
  if List.length xs * List.length ys > cap then raise Too_complex;
  List.concat_map (fun x -> List.map (fun y -> x @ y) ys) xs

(* Expand a Bool-valued term into disjunctive clauses of literals. *)
let rec dnf env ~cap ~pos tm : clause list =
  let tm = whnf env tm in
  match tm with
  | Core_ir.CDataCon _ -> (
      match bool_value env tm with
      | Some b -> if Bool.equal b pos then [ [] ] else []
      | None -> [ [ { atom = tm; pos } ] ])
  | Core_ir.CMatch { scrut; branches; scrut_ty; _ }
    when is_bool_ty env scrut_ty && covers_bool env branches ->
      List.concat_map
        (fun (b : Core_ir.c_branch) ->
          match bool_value env (Core_ir.CDataCon (b.ctor_sym, [], [])) with
          | None -> []
          | Some ctrue ->
              List.map
                (fun cl -> { atom = scrut; pos = ctrue } :: cl)
                (dnf env ~cap ~pos b.rhs))
        branches
  | _ -> [ [ { atom = tm; pos } ] ]

(* An assumption contributes knowledge.  When it equates two Bool terms its
   content is a biconditional, i.e. a disjunction, and must be expanded. *)
let assumption_dnf env a =
  match equality_sides env a with
  (* [b = True] / [b = False] constrain [b] directly.  Well-typedness makes the
     other side Bool, so reading the equality as a literal is sound. *)
  | Some (x, y) -> (
      match (bool_value env x, bool_value env y) with
      | Some b, None -> [ [ { atom = y; pos = b } ] ]
      | None, Some b -> [ [ { atom = x; pos = b } ] ]
      | _ when bool_shaped env x && bool_shaped env y ->
      conj max_clauses
        (dnf env ~cap:max_clauses ~pos:true x)
        (dnf env ~cap:max_clauses ~pos:true y)
      @ conj max_clauses
          (dnf env ~cap:max_clauses ~pos:false x)
          (dnf env ~cap:max_clauses ~pos:false y)
      | _ -> dnf env ~cap:max_clauses ~pos:true a)
  | None -> dnf env ~cap:max_clauses ~pos:true a

let dnf_assumptions env assumptions =
  List.fold_left
    (fun acc a -> conj max_clauses acc (assumption_dnf env a))
    [ [] ] assumptions

(* ------------------------------------------------------------------ *)
(* Literal -> constraint translation                                  *)
(* ------------------------------------------------------------------ *)

(* [None] means the clause is propositionally inconsistent (a literal and its
   negation on the same atom).  The returned disjunctions are local to this
   clause and must be checked only in its worlds. *)
let translate_lits st env disj clause =
  let out = ref [] and opaque = ref [] in
  List.iter
    (fun lit ->
      match nat_comparison env lit.atom with
      | Some (id, a, b) ->
          let la = lin_of env st disj ~nat:true a
          and lb = lin_of env st disj ~nat:true b in
          let cs =
            match (id, lit.pos) with
            | Intrinsic_id.Nat_eq, true ->
                le0 (lin_sub la lb) @ le0 (lin_sub lb la)
            | Intrinsic_id.Nat_eq, false ->
                disj := (lt0 (lin_sub la lb), lt0 (lin_sub lb la)) :: !disj;
                []
            | Intrinsic_id.Nat_le, true -> le0 (lin_sub la lb)
            | Intrinsic_id.Nat_le, false -> lt0 (lin_sub lb la)
            | Intrinsic_id.Nat_lt, true -> lt0 (lin_sub la lb)
            | Intrinsic_id.Nat_lt, false -> le0 (lin_sub lb la)
            | _ -> []
          in
          out := cs @ !out
      | None -> opaque := lit :: !opaque)
    clause;
  let contradiction =
    List.exists
      (fun l ->
        List.exists
          (fun m -> (not (Bool.equal l.pos m.pos)) && conv env l.atom m.atom)
          !opaque)
      !opaque
  in
  if contradiction then None else Some !out

(* A Boolean condition inside an arithmetic term splits the term into guarded
   linear pieces.  Each piece carries the literal guards it is subject to *and*
   the piecewise disjunctions that justified its linear form; both are local to
   the variant and every returned list is exhaustive. *)
type variant = {
  v_guard : clause;
  v_lin : lin;
  v_disj : (cstr list * cstr list) list;
}

let rec lin_variants env st ?(nat = false) tm : variant list =
  let tm = normalize_nat env tm in
  let nat = nat || is_nat_typed env st.tyenv tm in
  match tm with
  | Core_ir.CLit _ | Core_ir.CDataCon _ ->
      let d = ref [] in
      let v_lin = lin_of env st d ~nat tm in
      [ { v_guard = []; v_lin; v_disj = !d } ]
  | Core_ir.CMatch { scrut; branches; scrut_ty; _ }
    when is_bool_ty env scrut_ty && covers_bool env branches ->
      List.concat_map
        (fun (b : Core_ir.c_branch) ->
          match bool_value env (Core_ir.CDataCon (b.ctor_sym, [], [])) with
          | None -> []
          | Some ctrue ->
              List.map
                (fun v ->
                  { v with v_guard = { atom = scrut; pos = ctrue } :: v.v_guard })
                (lin_variants env st ~nat b.rhs))
        branches
  | _ -> (
      match decompose_intrinsic env tm with
      | Some ((Intrinsic_id.Nat_add | Intrinsic_id.Nat_mul) as id, [ a; b ]) ->
          let va = lin_variants env st ~nat a and vb = lin_variants env st ~nat b in
          if List.length va * List.length vb > max_variants then raise Too_complex;
          List.concat_map
            (fun x ->
              List.map
                (fun y ->
                  let v_lin =
                    if id = Intrinsic_id.Nat_add then lin_add x.v_lin y.v_lin
                    else lin_mul x.v_lin y.v_lin
                  in
                  { v_guard = x.v_guard @ y.v_guard; v_lin; v_disj = x.v_disj @ y.v_disj })
                vb)
            va
      | _ ->
          let d = ref [] in
          let v_lin = lin_of env st d ~nat tm in
          [ { v_guard = []; v_lin; v_disj = !d } ])

and lin_mul a b =
  if a.co = [] then { cst = Z.mul a.cst b.cst; co = scale_co a.cst b.co }
  else if b.co = [] then { cst = Z.mul b.cst a.cst; co = scale_co b.cst a.co }
  else raise Too_complex

(* ------------------------------------------------------------------ *)
(* Semantic core                                                      *)
(* ------------------------------------------------------------------ *)

(* Goal [a = b]: in every reachable world, and for every reachable combination
   of guard branches, neither [a < b] nor [b < a] may be feasible. *)
let nat_route env ~tyenv base a b =
  List.for_all
    (fun clause ->
      let st = new_store ~tyenv () in
      (* Atom naming is shared across the goal, but piecewise disjunctions stay
         inside the variant that produced them. *)
      let va = lin_variants env st a and vb = lin_variants env st b in
      if List.length va * List.length vb > max_variants then raise Too_complex;
      List.for_all
        (fun x ->
          List.for_all
            (fun y ->
              let disj = ref [] in
              let la = x.v_lin and lb = y.v_lin in
              match
                translate_lits st env disj
                  (clause @ x.v_guard @ y.v_guard)
              with
              | None -> true
              | Some cs ->
                  let disj = !disj @ x.v_disj @ y.v_disj in
                  let feasible l = feasible_system st disj (cs @ l) in
                  not
                    (feasible (lt0 (lin_sub la lb))
                    || feasible (lt0 (lin_sub lb la))))
            vb)
        va)
    base

let bool_route env ~tyenv base a b =
  List.for_all
    (fun clause ->
      let violations =
        conj max_clauses
          (dnf env ~cap:max_clauses ~pos:true a)
          (dnf env ~cap:max_clauses ~pos:false b)
        @ conj max_clauses
            (dnf env ~cap:max_clauses ~pos:false a)
            (dnf env ~cap:max_clauses ~pos:true b)
      in
      List.for_all
        (fun v ->
          let st = new_store ~tyenv () and disj = ref [] in
          match translate_lits st env disj (clause @ v) with
          | None -> true
          | Some cs -> not (feasible_system st !disj cs))
        violations)
    base

(* Congruence/injectivity closure: [Mk a = Mk b] holds when the components do,
   and for nominals/tuples the same holds componentwise.  This is the
   constructor-injectivity part of 02 §3.4; Nat components then go through the
   linear solver. *)
let rec proves_terms env ~tyenv ~assumptions a b =
  if conv env a b then true
  else
    let a = whnf env a and b = whnf env b in
    match (a, b) with
    | Core_ir.CDataCon (c1, i1, p1), Core_ir.CDataCon (c2, i2, p2)
      when Symbol.equal c1 c2 && List.length i1 = List.length i2
           && List.length p1 = List.length p2 ->
        List.for_all2 (proves_terms env ~tyenv ~assumptions) i1 i2
        && List.for_all2 (proves_terms env ~tyenv ~assumptions) p1 p2
    | Core_ir.CTyCon (s1, _, x1), Core_ir.CTyCon (s2, _, x2)
      when Symbol.equal s1 s2 && List.length x1 = List.length x2 ->
        List.for_all2 (proves_terms env ~tyenv ~assumptions) x1 x2
    | Core_ir.CTupleTy x1, Core_ir.CTupleTy x2 | Core_ir.CTuple x1, Core_ir.CTuple x2
      when List.length x1 = List.length x2 ->
        List.for_all2 (proves_terms env ~tyenv ~assumptions) x1 x2
    | _ -> (
        match (nat_comparison env a, nat_comparison env b) with
        (* Two decidable Nat atoms: [a = b] is a Boolean equivalence, which is
           stronger than [a = b] as Nat terms, so it is only used when both
           sides really are the same comparison shape. *)
        | Some _, Some _ when conv env a b -> true
        | _ ->
            let base = dnf_assumptions env assumptions in
            if bool_shaped env a && bool_shaped env b then
              bool_route env ~tyenv base a b
            else if
              int_shaped env a || int_shaped env b || is_int_typed env tyenv a
              || is_int_typed env tyenv b
            then
              (* [Int] is 63-bit and wraps; it must never enter Nat LIA. *)
              false
            else nat_route env ~tyenv base a b)

let proves ?(locals = []) env ~assumptions ~goal =
  try
    let tyenv, assumptions = prepare_env env ~locals assumptions in
    match equality_sides env goal with
    | None -> false
    | Some (a, b) -> proves_terms env ~tyenv ~assumptions a b
  with Too_complex -> false

(* Prove that two Nat terms are never equal.  Equality is the *joint* system
   [a <= b && b <= a]; checking the two halves separately would be unsound
   (each relaxation can be satisfiable while the conjunction is not). *)
let nat_equal_infeasible env a b =
  let tyenv = Symbol.Map.empty in
  if
    int_shaped env a || int_shaped env b || is_int_typed env tyenv a
    || is_int_typed env tyenv b
  then false
  else
  try
    (* These terms are compared as Nat index values, so their atoms are Nat. *)
    let st = new_store ~tyenv () in
    let va = lin_variants env st ~nat:true a
    and vb = lin_variants env st ~nat:true b in
    List.for_all
      (fun x ->
        List.for_all
          (fun y ->
            let disj = ref [] in
            let la = x.v_lin and lb = y.v_lin in
            match translate_lits st env disj (x.v_guard @ y.v_guard) with
            | None -> true
            | Some cs ->
                let disj = !disj @ x.v_disj @ y.v_disj in
                let eq = cs @ le0 (lin_sub la lb) @ le0 (lin_sub lb la) in
                not (feasible_system st disj eq))
          vb)
      va
  with Too_complex -> false

(* ------------------------------------------------------------------ *)
(* Proof witnesses                                                    *)
(* ------------------------------------------------------------------ *)

let decide_is env tm =
  match tm with
  | Core_ir.CIntrinsic (Intrinsic_id.Proof_decide, _, _) -> true
  | _ -> (
      match Core_env.intrinsic env Intrinsic_id.Proof_decide with
      | Some s -> (
          match spine tm [] with
          | Core_ir.CGlobal (s', _), _ -> Symbol.equal s s'
          | _ -> false)
      | None -> false)

let decide_args tm =
  match tm with
  | Core_ir.CIntrinsic (Intrinsic_id.Proof_decide, _, args) -> args
  | _ ->
      let head, args = spine tm [] in
      (match head with
      | Core_ir.CIntrinsic (Intrinsic_id.Proof_decide, _, hargs) -> hargs @ args
      | _ -> args)

let decide_witness env goal =
  let lvls = match type_spine env goal with Some (_, l, _) -> l | None -> [] in
  Core_ir.CIntrinsic (Intrinsic_id.Proof_decide, lvls, [ goal ])

(* Instantiate a constructor's declared implicit binders in order. *)
let instantiate_ret ctor idxs =
  if List.length ctor.Core_ir.ctor_implicits = List.length idxs then
    Some
      (List.fold_left2
         (fun acc (b : Core_ir.binder) v -> Core_term.subst b.Core_ir.var v acc)
         ctor.Core_ir.ctor_ret ctor.Core_ir.ctor_implicits idxs)
  else None

(* Align a constructor's return spine with the goal args, matching the suffix
   (the goal may carry extra erased prefix implicits).  Returns the
   constructor's implicit arguments in declaration order. *)
let match_ctor_ret env ctor goal_args =
  match type_spine env ctor.Core_ir.ctor_ret with
  | Some (_, _, rargs) when List.length rargs <= List.length goal_args ->
      let n = List.length goal_args - List.length rargs in
      let goal_args = List.filteri (fun i _ -> i >= n) goal_args in
      let tbl = Hashtbl.create 4 in
      let ok = ref true in
      List.iter2
        (fun r g ->
          match r with
          | Core_ir.CVar v
            when List.exists
                   (fun (b : Core_ir.binder) -> Symbol.equal b.Core_ir.var v)
                   ctor.Core_ir.ctor_implicits -> (
              match Hashtbl.find_opt tbl v.Symbol.id with
              | None -> Hashtbl.add tbl v.Symbol.id g
              | Some prev -> if not (conv env prev g) then ok := false)
          | _ -> if not (conv env r g) then ok := false)
        rargs goal_args;
      if not !ok then None
      else
        let idxs =
          List.map
            (fun (b : Core_ir.binder) ->
              Hashtbl.find_opt tbl b.Core_ir.var.Symbol.id)
            ctor.Core_ir.ctor_implicits
        in
        if List.exists (fun x -> x = None) idxs then None
        else Some (List.map Option.get idxs)
  | _ -> None

(* Total map over every level occurrence of a term.  Kept local so this
   module stays below core_lint in the build graph. *)
let rec map_levels_tm f tm =
  let m = map_levels_tm f in
  let mrow r = { Core_ir.eff_items = List.map m r.Core_ir.eff_items; eff_tail = r.Core_ir.eff_tail } in
  let mb b = { b with Core_ir.ty = m b.Core_ir.ty } in
  let ms = function
    | Core_ir.SType l -> Core_ir.SType (f l)
    | Core_ir.STrait l -> Core_ir.STrait (f l)
    | Core_ir.SEffect -> Core_ir.SEffect
    | Core_ir.SEffects -> Core_ir.SEffects
    | Core_ir.SLevel -> Core_ir.SLevel
  in
  match tm with
  | Core_ir.CVar _ | Core_ir.CLit _ -> tm
  | Core_ir.CGlobal (s, ls) -> Core_ir.CGlobal (s, List.map f ls)
  | Core_ir.CSort s -> Core_ir.CSort (ms s)
  | Core_ir.CEffRow r -> Core_ir.CEffRow (mrow r)
  | Core_ir.CPi (b, e, ret) -> Core_ir.CPi (mb b, mrow e, m ret)
  | Core_ir.CLam (b, body) -> Core_ir.CLam (mb b, m body)
  | Core_ir.CApp (a, q, b) -> Core_ir.CApp (m a, q, m b)
  | Core_ir.CLet l -> Core_ir.CLet { l with ty = m l.ty; rhs = m l.rhs; body = m l.body }
  | Core_ir.CLetRec (bs, body) ->
      Core_ir.CLetRec (List.map (fun (v, t, r) -> (v, m t, m r)) bs, m body)
  | Core_ir.CJoin j ->
      Core_ir.CJoin
        {
          j with
          params = List.map (fun (v, q, t) -> (v, q, m t)) j.params;
          join_ty = m j.join_ty;
          join_eff = mrow j.join_eff;
          join_body = m j.join_body;
          rest = m j.rest;
        }
  | Core_ir.CJump (l, args) -> Core_ir.CJump (l, List.map m args)
  | Core_ir.CTupleTy xs -> Core_ir.CTupleTy (List.map m xs)
  | Core_ir.CTuple xs -> Core_ir.CTuple (List.map m xs)
  | Core_ir.CTupleProj (t, i) -> Core_ir.CTupleProj (m t, i)
  | Core_ir.CTyCon (s, ls, args) -> Core_ir.CTyCon (s, List.map f ls, List.map m args)
  | Core_ir.CDataCon (s, i, p) -> Core_ir.CDataCon (s, List.map m i, List.map m p)
  | Core_ir.CStruct (s, i, p) -> Core_ir.CStruct (s, List.map m i, List.map m p)
  | Core_ir.CProj { target; struct_sym; field_idx } ->
      Core_ir.CProj { target = m target; struct_sym; field_idx }
  | Core_ir.CMatch mm ->
      Core_ir.CMatch
        {
          mm with
          scrut = m mm.scrut;
          scrut_ty = m mm.scrut_ty;
          motive = m mm.motive;
          branches =
            List.map
              (fun (b : Core_ir.c_branch) ->
                {
                  b with
                  bound_vars = List.map (fun (v, q, t) -> (v, q, m t)) b.bound_vars;
                  rhs = m b.rhs;
                })
              mm.branches;
        }
  | Core_ir.CMatchLit mm ->
      Core_ir.CMatchLit
        {
          scrut = m mm.scrut;
          ty = m mm.ty;
          cases = List.map (fun (l, r) -> (l, m r)) mm.cases;
          default = m mm.default;
        }
  | Core_ir.CPerform p ->
      Core_ir.CPerform { p with eff_args = List.map m p.eff_args; args = List.map m p.args }
  | Core_ir.CHandle h ->
      Core_ir.CHandle
        {
          h with
          handlers =
            List.map
              (fun (hd : Core_ir.c_eff_handler) ->
                {
                  hd with
                  eff_args = List.map m hd.eff_args;
                  ops =
                    List.map
                      (fun (o : Core_ir.c_handler_op) ->
                        {
                          o with
                          params = List.map (fun (v, t) -> (v, m t)) o.params;
                          k_mode =
                            (match o.k_mode with
                            | Core_ir.KUnused -> Core_ir.KUnused
                            | Core_ir.KTail (v, t) -> Core_ir.KTail (v, m t)
                            | Core_ir.KScoped (v, t) -> Core_ir.KScoped (v, m t)
                            | Core_ir.KDetached (v, t) -> Core_ir.KDetached (v, m t));
                          body = m o.body;
                        })
                      hd.ops;
                })
              h.handlers;
          body = m h.body;
          body_ty = m h.body_ty;
          ans_ty = m h.ans_ty;
          ret_body = m h.ret_body;
        }
  | Core_ir.CMask mk ->
      Core_ir.CMask { mk with eff_args = List.map m mk.eff_args; body = m mk.body }
  | Core_ir.CIntrinsic (id, ls, args) -> Core_ir.CIntrinsic (id, List.map f ls, List.map m args)

let split_level_params env params =
  let rec go acc = function
    | (b : Core_ir.binder) :: rest
      when match whnf env b.ty with Core_ir.CSort Core_ir.SLevel -> true | _ -> false ->
        go (b :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  go [] params

(* Constructor return types are stated over the nominal's universe
   parameters.  A proof about a goal at concrete levels must instantiate them
   before matching or comparing the constructor result. *)
let instantiate_ctor_levels env sym lvls ctor =
  match Core_env.find_nominal env sym with
  | None -> None
  | Some n ->
      let lparams, _ = split_level_params env n.Core_ir.nominal_params in
      if List.length lparams <> List.length lvls then None
      else
        let ctor_ret =
          map_levels_tm
            (fun level ->
              List.fold_left2
                (fun level (b : Core_ir.binder) arg ->
                  Core_term.level_subst b.var arg level)
                level lparams lvls)
            ctor.Core_ir.ctor_ret
        in
        Some { ctor with Core_ir.ctor_ret }

let refl_witness env goal =
  match type_spine env goal with
  | None -> None
  | Some (s, lvls, args) -> (
      match single_nullary_ctor env s with
      | None -> None
      | Some ctor -> (
          match instantiate_ctor_levels env s lvls ctor with
          | None -> None
          | Some ctor -> (
              match match_ctor_ret env ctor args with
              | None -> None
              | Some idxs -> (
                  match instantiate_ret ctor idxs with
                  | Some ret when conv env ret goal ->
                      Some (Core_ir.CDataCon (ctor.Core_ir.ctor_sym, idxs, []))
                  | _ -> None))))

let is_refl_witness env goal w =
  match (w, type_spine env goal) with
  | Core_ir.CDataCon (c, idxs, _), Some (s, lvls, args) -> (
      match Core_env.find_ctor env c with
      | Some (nominal, ctor)
        when Symbol.equal nominal.Core_ir.nominal_sym s
             && ctor.Core_ir.ctor_args = [] -> (
          match instantiate_ctor_levels env s lvls ctor with
          | None -> false
          | Some ctor -> (
              match instantiate_ret ctor idxs with
              | Some ret ->
                  conv env ret goal && match_ctor_ret env ctor args <> None
              | None -> false))
      | _ -> false)
  | _ -> false

let is_decide_witness env goal w =
  decide_is env w
  &&
  match List.rev (decide_args w) with
  | last :: _ -> conv env last goal
  | [] -> false

(* ------------------------------------------------------------------ *)
(* Public API                                                         *)
(* ------------------------------------------------------------------ *)

let prove ?(locals = []) env ~assumptions ~goal =
  match equality_sides env goal with
  | None -> None
  | Some (a, b) ->
      if conv env a b then refl_witness env goal
      else
        let tyenv, assumptions = prepare_env env ~locals assumptions in
        if proves_terms env ~tyenv ~assumptions a b then
          Some (decide_witness env goal)
        else None

let check ?(locals = []) env ~assumptions ~goal witness =
  if is_decide_witness env goal witness then
    (* A decide witness is a proof only if the goal really holds; [conv] is
       also accepted here because [prove] emits [Refl] in that case, but a
       caller-supplied [decide] must still be sound. *)
    (match equality_sides env goal with
    | Some (a, b) -> conv env a b || proves env ~locals ~assumptions ~goal
    | None -> false)
  else if is_refl_witness env goal witness then
    match equality_sides env goal with Some (a, b) -> conv env a b | None -> false
  else false

(* Assumptions are Bool terms.  The conjunction is unsatisfiable iff every
   clause of the expanded DNF is ruled out by the solver. *)
let inconsistent ?(locals = []) env assumptions =
  try
    let tyenv, assumptions = prepare_env env ~locals assumptions in
    let clauses = dnf_assumptions env assumptions in
    List.for_all
      (fun clause ->
        let st = new_store ~tyenv () and disj = ref [] in
        match translate_lits st env disj clause with
        | None -> true
        | Some cs -> not (feasible_system st !disj cs))
      clauses
  with Too_complex -> false

(* Constructor / index disjointness between a constructible template type and
   the actual scrutinee type. *)
(* Two index positions are contradictory when their constructors differ or
   when Nat arithmetic shows they can never be equal. *)
let index_disjoint env x y =
  if nat_equal_infeasible env x y then Some Core_ir.WDecide_contra else None

let rec disjoint_args env xs ys =
  match (xs, ys) with
  | [], [] -> None
  | x :: xs, y :: ys -> (
      match disjoint_arg env x y with
      | Some w -> Some w
      | None -> (
          match index_disjoint env x y with
          | Some w -> Some w
          | None -> disjoint_args env xs ys))
  | _ -> None

and disjoint_arg env x y =
  let x = whnf env x and y = whnf env y in
  match (x, y) with
  | Core_ir.CDataCon (cx, _, ax), Core_ir.CDataCon (cy, _, ay) ->
      if not (Symbol.equal cx cy) then Some Core_ir.WDisjoint_ctor
      else disjoint_args env ax ay
  | Core_ir.CDataCon _, _ | _, Core_ir.CDataCon _ -> (
      (* A closed constructor against anything else is only contradictory when
         the arithmetic says the two values can never coincide. *)
      match nat_equal_infeasible env x y with
      | true -> Some Core_ir.WDecide_contra
      | false -> None)
  | _ -> (
      match (type_spine env x, type_spine env y) with
      | Some (sx, _, ax), Some (sy, _, ay)
        when Symbol.equal sx sy && List.length ax = List.length ay ->
          disjoint_args env ax ay
      | Some (sx, _, ax), Some (sy, _, ay)
        when (not (Symbol.equal sx sy))
             && List.length ax = List.length ay
             && List.for_all2 (fun p q -> conv env p q) ax ay ->
          Some Core_ir.WDisjoint_ctor
      | _ -> index_disjoint env x y)

let disjoint env template actual =
  match (type_spine env template, type_spine env actual) with
  | Some (s1, _, a1), Some (s2, _, a2)
    when Symbol.equal s1 s2 && List.length a1 = List.length a2 ->
      disjoint_args env a1 a2
  | _ -> disjoint_arg env template actual
