(* Strict positivity and subtyping variance for nominal type constructors.

   Two independent summaries are maintained per nominal parameter, as demanded
   by 02 §2.2: [variance] (with double-negation cancellation, for [sub_ty]) and
   [positivity] (no cancellation, for inductive well-foundedness).  Both are
   computed as a least fixed point over the nominal dependency closure, so
   mutual recursion is handled without ever consulting a precomputed table. *)

type variance = Covariant | Contravariant | Invariant | Irrelevant

type positivity = StrictlyPositive | NonStrictlyPositive | Unused

module SymTbl = Hashtbl.Make (struct
  type t = Symbol.t

  let equal = Symbol.equal
  let hash = Hashtbl.hash
end)

(* Built-in opaque primitive types: their parameters cannot be inspected from
   fields, so the exact §2.2 variance/positivity table is keyed by the closed
   intrinsic tag.  The nominal symbol is linked to its tag either through its
   definition's [def_intrinsic] or through the environment's intrinsic map. *)
let primitive_intrinsic (env : Core_env.t) sym =
  match Core_env.find_def env sym with
  | Some { Core_ir.def_intrinsic = Some id; _ } -> Some id
  | _ ->
      Intrinsic_id.Map.fold
        (fun id s acc ->
          match acc with
          | Some _ -> acc
          | None -> if Symbol.equal s sym then Some id else None)
        env.Core_env.intrinsics None

let all_invariant_nonstrict = function
  | Intrinsic_id.Ty_cell
  | Intrinsic_id.Ty_ref
  | Intrinsic_id.Ty_mut_array
  | Intrinsic_id.Ty_mut_buf
  | Intrinsic_id.Ty_boundary
  | Intrinsic_id.Ty_raw_cont
  | Intrinsic_id.Ty_domain
  | Intrinsic_id.Ty_channel
  | Intrinsic_id.Ty_state_slot
  | Intrinsic_id.Ty_task
  | Intrinsic_id.Ty_async_mutex
  | Intrinsic_id.Ty_async_queue
  | Intrinsic_id.Ty_async_promise -> true
  | _ -> false

let intrinsic_slot id i =
  match id with
  | Intrinsic_id.Ty_array ->
      if i = 0 then Some (Covariant, StrictlyPositive) else None
  | Intrinsic_id.Ty_scope -> (
      match i with
      | 0 -> Some (Invariant, NonStrictlyPositive)
      | 1 -> Some (Contravariant, NonStrictlyPositive)
      | _ -> None)
  | Intrinsic_id.Ty_continuation -> (
      match i with
      | 0 -> Some (Invariant, NonStrictlyPositive)
      | 1 -> Some (Covariant, StrictlyPositive)
      | 2 -> Some (Contravariant, NonStrictlyPositive)
      | 3 -> Some (Covariant, StrictlyPositive)
      | _ -> None)
  | Intrinsic_id.Ty_send_fn -> (
      match i with
      | 0 -> Some (Covariant, StrictlyPositive)
      | 1 -> Some (Contravariant, NonStrictlyPositive)
      | 2 -> Some (Covariant, StrictlyPositive)
      | _ -> None)
  | id when all_invariant_nonstrict id -> Some (Invariant, NonStrictlyPositive)
  | _ -> None

(* A parameter is a type parameter when its kind ends in a sort.  Parameters of
   other kinds (indices such as [Vec]'s [n : Nat]) are never tracked: they can
   only hold values, and the only meaningful variance there is "always use
   symmetric unification", which [Irrelevant] already triggers in [sub_ty]. *)
let is_type_param (b : Core_ir.binder) =
  let rec ends_in_sort tm =
    match tm with
    | Core_ir.CSort Core_ir.SLevel -> false
    | Core_ir.CSort _ -> true
    | Core_ir.CPi (_, _, ret) -> ends_in_sort ret
    | _ -> false
  in
  ends_in_sort b.ty

let field_types (n : Core_ir.nominal) : Core_ir.tm list =
  match n.Core_ir.nominal_kind with
  | Core_ir.Abstract -> []
  | Core_ir.Enum ctors ->
      List.concat_map
        (fun (c : Core_ir.constructor) ->
          List.map (fun (b : Core_ir.binder) -> b.ty) c.ctor_implicits
          @ List.map (fun (b : Core_ir.binder) -> b.ty) c.ctor_args
          @ [ c.ctor_ret ])
        ctors
  | Core_ir.Struct fields | Core_ir.Trait fields ->
      List.map (fun (f : Core_ir.field) -> f.field_binder.ty) fields
  | Core_ir.Effect ops ->
      List.map (fun (o : Core_ir.operation) -> o.op_ty) ops

let recursive_syms (group : Symbol.Set.t) (tm : Core_ir.tm) =
  let found = ref false in
  Core_term.iter
    (fun t ->
      match t with
      | Core_ir.CTyCon (s, _, _) when Symbol.Set.mem s group -> found := true
      | _ -> ())
    tm;
  !found

(* ------------------------------------------------------------------ *)
(* Fixed-point summary computation                                    *)
(* ------------------------------------------------------------------ *)

type entry = {
  nominal : Core_ir.nominal;
  params : (Symbol.t * int) list; (* tracked type parameters only *)
  arity : int;
  is_type : bool array;
  (* [known] is false for [Abstract] and [pub opaque] nominals: their fields
     are not available here, so no slot can be assumed unused. *)
  known : bool;
  primitive : Intrinsic_id.t option;
  mutable vp : bool array;
  mutable vn : bool array;
  mutable pos : int array; (* 0 = unused, 1 = strictly positive, 2 = non-strict *)
}

let intrinsic_slot_of_entry (e : entry) i =
  match e.primitive with Some id -> intrinsic_slot id i | None -> None

let entry_of_nominal ~intrinsic_of (n : Core_ir.nominal) =
  (* [CTyCon (sym, lvls, args)] splits prenex [SLevel] binders into [lvls],
     so parameter slot indices in [args] correspond strictly to non-level
     binders. *)
  let non_level_params =
    List.filter
      (fun (b : Core_ir.binder) -> b.ty <> Core_ir.CSort Core_ir.SLevel)
      n.Core_ir.nominal_params
  in
  let params = Array.of_list non_level_params in
  let arity = Array.length params in
  let is_type = Array.map is_type_param params in
  let tracked =
    List.filter_map
      (fun i -> if is_type.(i) then Some (params.(i).var, i) else None)
      (List.init arity Fun.id)
  in
  let known =
    (not n.Core_ir.nominal_opaque) && n.Core_ir.nominal_kind <> Core_ir.Abstract
  in
  {
    nominal = n;
    params = tracked;
    arity;
    is_type;
    known;
    primitive = intrinsic_of n.Core_ir.nominal_sym;
    vp = Array.make arity false;
    vn = Array.make arity false;
    pos = Array.make arity 0;
  }

let variance_of_entry (e : entry) i =
  if i < 0 || i >= e.arity || not e.is_type.(i) then Irrelevant
  else
    match intrinsic_slot_of_entry e i with
    | Some (v, _) -> v
    | None -> (
        match (e.vp.(i), e.vn.(i)) with
        | true, true -> Invariant
        | true, false -> Covariant
        | false, true -> Contravariant
        | false, false -> Irrelevant)

let positivity_of_entry (e : entry) i =
  if i < 0 || i >= e.arity || not e.is_type.(i) then Unused
  else
    match intrinsic_slot_of_entry e i with
    | Some (_, p) -> p
    | None ->
        if not e.known then NonStrictlyPositive
        else
          match e.pos.(i) with
          | 2 -> NonStrictlyPositive
          | 1 -> StrictlyPositive
          | _ -> Unused

let slot_of tbl s i ~f =
  match SymTbl.find_opt tbl s with
  | Some e when i >= 0 && i < e.arity -> Some (f e i)
  | _ -> None

(* Variance: scan a type, propagating polarity.  An [Invariant] slot or an
   effect row forces both signs; an [Irrelevant] slot is not inspected. *)
let rec scan_variance tbl (e : entry) (tm : Core_ir.tm) vp vn =
  let params = e.params in
  let set sym flip =
    match List.assoc_opt sym params with
    | None -> ()
    | Some i -> if flip then vn.(i) <- true else vp.(i) <- true
  in
  let rec mark_both tm =
    (match tm with
    | Core_ir.CVar s ->
        set s false;
        set s true
    | _ -> ());
    iter_children mark_both tm
  and go flip tm =
    match tm with
    | Core_ir.CVar s -> set s flip
    | Core_ir.CTyCon (s, _, args) ->
        List.iteri
          (fun i a ->
            match slot_of tbl s i ~f:variance_of_entry with
            | Some Covariant -> go flip a
            | Some Contravariant -> go (not flip) a
            | Some Irrelevant -> ()
            | Some Invariant | None -> mark_both a)
          args
    | Core_ir.CPi (b, eff, ret) ->
        go (not flip) b.ty;
        List.iter mark_both eff.eff_items;
        go flip ret
    | Core_ir.CEffRow r -> List.iter mark_both r.eff_items
    | _ -> iter_children (go flip) tm
  in
  go false tm

and iter_children : (Core_ir.tm -> unit) -> Core_ir.tm -> unit =
 fun f t ->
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

(* Positivity: occurrences under any CPi domain, effect row, or a
   non-strictly-positive argument slot are permanently non-strict. *)
let scan_positivity tbl (e : entry) (tm : Core_ir.tm) pos =
  let params = e.params in
  let set bad sym =
    match List.assoc_opt sym params with
    | None -> ()
    | Some i ->
        let v = if bad then 2 else 1 in
        if v > pos.(i) then pos.(i) <- v
  in
  let rec go bad tm =
    match tm with
    | Core_ir.CVar s -> set bad s
    | Core_ir.CTyCon (s, _, args) ->
        List.iteri
          (fun i a ->
            match slot_of tbl s i ~f:positivity_of_entry with
            | Some Unused -> ()
            | Some StrictlyPositive -> go bad a
            | Some NonStrictlyPositive -> go true a
            | None -> go true a)
          args
    | Core_ir.CPi (b, eff, ret) ->
        go true b.ty;
        List.iter (go true) eff.eff_items;
        go bad ret
    | Core_ir.CEffRow r -> List.iter (go true) r.eff_items
    | _ -> iter_children (go bad) tm
  in
  go false tm

let mark_gadt_index_invariance (e : entry) vp vn =
  match e.nominal.Core_ir.nominal_kind with
  | Core_ir.Enum ctors ->
      let param_vars =
        List.filter_map
          (fun (b : Core_ir.binder) ->
            if b.ty = Core_ir.CSort Core_ir.SLevel then None else Some b.var)
          e.nominal.Core_ir.nominal_params
        |> Array.of_list
      in
      List.iter
        (fun (c : Core_ir.constructor) ->
          match c.Core_ir.ctor_ret with
          | Core_ir.CTyCon (s, _, ret_args)
            when Symbol.equal s e.nominal.Core_ir.nominal_sym ->
              let arg_vars =
                List.fold_left
                  (fun acc (b : Core_ir.binder) -> Symbol.Set.add b.var acc)
                  Symbol.Set.empty c.ctor_args
              in
              let ret_var_counts = Hashtbl.create 8 in
              List.iter
                (function
                  | Core_ir.CVar v ->
                      let prev = Option.value (Hashtbl.find_opt ret_var_counts v) ~default:0 in
                      Hashtbl.replace ret_var_counts v (prev + 1)
                  | _ -> ())
                ret_args;
              List.iteri
                (fun i ret_arg ->
                  if i < e.arity && e.is_type.(i) then
                    let constrained =
                      match ret_arg with
                      | Core_ir.CVar v ->
                          let dup =
                            Option.value (Hashtbl.find_opt ret_var_counts v) ~default:0 > 1
                          in
                          dup || (not (Symbol.equal v param_vars.(i)) && Symbol.Set.mem v arg_vars)
                      | _ -> true
                    in
                    if constrained then (
                      vp.(i) <- true;
                      vn.(i) <- true))
                ret_args
          | _ -> ())
        ctors
  | _ -> ()

let recompute_variance tbl (e : entry) =
  let arity = e.arity in
  let vp = Array.make arity false and vn = Array.make arity false in
  List.iter (fun tm -> scan_variance tbl e tm vp vn) (field_types e.nominal);
  mark_gadt_index_invariance e vp vn;
  (vp, vn)

let recompute_positivity tbl (e : entry) =
  let pos = Array.make e.arity 0 in
  List.iter (fun tm -> scan_positivity tbl e tm pos) (field_types e.nominal);
  pos

let collect_closure ~intrinsic_of lookup seeds =
  let tbl = SymTbl.create 32 in
  let queue = Queue.create () in
  List.iter
    (fun s ->
      match lookup s with
      | Some n when not (SymTbl.mem tbl s) ->
          SymTbl.add tbl s (entry_of_nominal ~intrinsic_of n);
          Queue.push n queue
      | _ -> ())
    seeds;
  while not (Queue.is_empty queue) do
    let n = Queue.pop queue in
    List.iter
      (fun tm ->
        Core_term.iter
          (fun t ->
            match t with
            | Core_ir.CTyCon (s, _, _) when not (SymTbl.mem tbl s) -> (
              match lookup s with
              | Some n2 ->
                    SymTbl.add tbl s (entry_of_nominal ~intrinsic_of n2);
                    Queue.push n2 queue
                | None -> ())
            | _ -> ())
          tm)
      (field_types n)
  done;
  tbl

(* The two summaries are defined by mutually recursive equations, and the
   dispatch on a nominal's slot depends on that nominal's own summary, so a
   naive iteration need not be monotone.  We therefore iterate to stability and
   then *verify*: any entry that does not reproduce itself is downgraded to the
   conservative value (no variance information, non-strictly-positive) and the
   process repeats.  Because conservative values only ever make consumers more
   conservative, this terminates; if it does not stabilise within the bound the
   whole closure is returned conservative, which can only reject programs. *)
let conservative_entry (e : entry) =
  Array.fill e.vp 0 e.arity false;
  Array.fill e.vn 0 e.arity false;
  Array.fill e.pos 0 e.arity 2

let compute_summaries ~intrinsic_of lookup seeds =
  let tbl = collect_closure ~intrinsic_of lookup seeds in
  let entries = SymTbl.fold (fun _ e acc -> e :: acc) tbl [] in
  let total = List.fold_left (fun acc e -> acc + e.arity) 0 entries in
  let bound = (8 * total) + 16 in
  let refresh e =
    let vp, vn = recompute_variance tbl e in
    (vp, vn, recompute_positivity tbl e)
  in
  let run_inner () =
    let iterations = ref 0 and changed = ref true in
    while !changed && !iterations < bound do
      incr iterations;
      changed := false;
      let updates = List.map (fun e -> (e, refresh e)) entries in
      List.iter
        (fun (e, (vp, vn, pos)) ->
          for i = 0 to e.arity - 1 do
            if vp.(i) <> e.vp.(i) || vn.(i) <> e.vn.(i) || pos.(i) <> e.pos.(i)
            then changed := true
          done;
          e.vp <- vp;
          e.vn <- vn;
          e.pos <- pos)
        updates
    done
  in
  let stable () =
    List.for_all
      (fun e ->
        let vp, vn, pos = refresh e in
        let same = ref true in
        for i = 0 to e.arity - 1 do
          if vp.(i) <> e.vp.(i) || vn.(i) <> e.vn.(i) || pos.(i) <> e.pos.(i)
          then same := false
        done;
        !same)
      entries
  in
  let rounds = ref 0 and done_ = ref false in
  while not !done_ && !rounds < 8 do
    incr rounds;
    run_inner ();
    if stable () then done_ := true
    else List.iter conservative_entry entries
  done;
  if not !done_ then List.iter conservative_entry entries;
  tbl

(* ------------------------------------------------------------------ *)
(* Public summary API                                                 *)
(* ------------------------------------------------------------------ *)

let summary_of_table tbl s =
  match SymTbl.find_opt tbl s with
  | None -> []
  | Some e ->
      List.init e.arity (fun i ->
          (variance_of_entry e i, positivity_of_entry e i))

let summary env sym =
  let lookup s = Core_env.find_nominal env s in
  let intrinsic_of s = primitive_intrinsic env s in
  let tbl = compute_summaries ~intrinsic_of lookup [ sym ] in
  summary_of_table tbl sym

(* ------------------------------------------------------------------ *)
(* Module check                                                       *)
(* ------------------------------------------------------------------ *)

let is_inductive (n : Core_ir.nominal) =
  match (n.Core_ir.nominal_kind, n.Core_ir.nominal_sort) with
  | (Core_ir.Enum _ | Core_ir.Struct _), Core_ir.SType _ -> true
  | Core_ir.Effect _, Core_ir.SEffect -> true
  | Core_ir.Trait _, Core_ir.STrait _ -> true
  | _ -> false

let check_group ~span ~group ~slot_positivity ~field_types_of =
  let fail msg =
    Diagnostic.raise_error Diagnostic.Positivity span msg
  in
  let occurs tm = recursive_syms group tm in
  let rec walk bad tm =
    match tm with
    | Core_ir.CTyCon (s, _, args) when Symbol.Set.mem s group ->
        if bad then
          fail
            "recursive type occurs in a non-strictly-positive position \
             (function domain, effect row, or opaque slot)";
        List.iteri
          (fun i a ->
            match slot_positivity s i with
            | Some Unused -> ()
            | Some StrictlyPositive -> walk bad a
            | Some NonStrictlyPositive | None ->
                if occurs a then
                  fail
                    (Printf.sprintf
                       "recursive type group member is passed to a \
                        non-strictly-positive parameter of %s"
                       (Symbol.qualified s)))
          args
    | Core_ir.CTyCon (s, _, args) ->
        List.iteri
          (fun i a ->
            match slot_positivity s i with
            | Some Unused -> ()
            | Some StrictlyPositive -> walk bad a
            | Some NonStrictlyPositive | None ->
                if occurs a then
                  fail
                    (Printf.sprintf
                       "recursive type occurs inside a non-strictly-positive \
                        parameter of %s"
                       (Symbol.qualified s)))
          args
    | Core_ir.CPi (b, eff, ret) ->
        if occurs b.ty then
          fail "recursive type occurs in a function domain (higher-order escape)";
        if List.exists occurs eff.eff_items then
          fail "recursive type occurs in an effect row";
        walk bad ret
    | Core_ir.CEffRow r ->
        if List.exists occurs r.eff_items then
          fail "recursive type occurs in an effect row"
    | _ -> iter_children (walk bad) tm
  in
  List.iter (fun tm -> walk false tm) field_types_of

let check_module ?(prior = []) env (modul : Core_ir.modul) =
  let local = SymTbl.create 16 in
  List.iter (fun n -> SymTbl.replace local n.Core_ir.nominal_sym n) modul.nominals;
  let lookup s =
    match SymTbl.find_opt local s with
    | Some n -> Some n
    | None -> Core_env.find_nominal env s
  in
  let seeds = List.map (fun n -> n.Core_ir.nominal_sym) modul.nominals in
  let local_intrinsic = Hashtbl.create 16 in
  List.iter
    (fun (d : Core_ir.definition) ->
      match d.Core_ir.def_intrinsic with
      | Some id -> Hashtbl.replace local_intrinsic d.Core_ir.def_sym id
      | None -> ())
    modul.defs;
  let intrinsic_of s =
    match Hashtbl.find_opt local_intrinsic s with
    | Some id -> Some id
    | None -> primitive_intrinsic env s
  in
  let tbl = compute_summaries ~intrinsic_of lookup seeds in
  let slot_positivity s i =
    match SymTbl.find_opt tbl s with
    | Some e -> Some (positivity_of_entry e i)
    | None -> None
  in
  (* Induction only constrains constructors that are actually *declared* as
     inductive in this module.  A parameter that is [Abstract] here but opened
     with [Enum]/[Struct] in an upstream module is checked against its own
     declaration; a mismatch can never be observed locally. *)
  (* Grouping spans up to [prior] modules: a nominal declared in an upstream
     module may still be part of the same recursive group.  Upstream members
     are never re-checked (they were checked where declared); only the local
     members are. *)
  let upstream =
    List.concat_map (fun (m : Core_ir.modul) -> m.Core_ir.nominals) prior
  in
  let local_inductive = List.filter is_inductive (upstream @ modul.nominals) in
  let local_only =
    List.fold_left
      (fun acc n -> Symbol.Set.add n.Core_ir.nominal_sym acc)
      Symbol.Set.empty (List.filter is_inductive modul.nominals)
  in
  let local_set =
    List.fold_left
      (fun acc n -> Symbol.Set.add n.Core_ir.nominal_sym acc)
      Symbol.Set.empty local_inductive
  in
  let dependent_syms n =
    let acc = ref Symbol.Set.empty in
    List.iter
      (fun tm ->
        Core_term.iter
          (fun t ->
            match t with
            | Core_ir.CTyCon (s, _, _) when Symbol.Set.mem s local_set ->
                acc := Symbol.Set.add s !acc
            | _ -> ())
          tm)
      (field_types n);
    !acc
  in
  let deps =
    List.map
      (fun n -> (n.Core_ir.nominal_sym, dependent_syms n))
      local_inductive
  in
  let graph =
    List.fold_left
      (fun g (s, d) -> Symbol.Map.add s d g)
      Symbol.Map.empty deps
  in
  let sccs = Dep_dag.sccs (Dep_dag.of_dependencies deps) in
  List.iter
    (fun group_list ->
      let self_recursive =
        List.length group_list > 1
        || List.exists
             (fun s ->
               match Symbol.Map.find_opt s graph with
               | Some d -> Symbol.Set.mem s d
               | None -> false)
             group_list
      in
      if self_recursive then
        (* Only the local members can be recursive here: an upstream nominal
           was already checked where it was declared. *)
        let group =
          List.fold_left
            (fun acc s -> Symbol.Set.add s acc)
            Symbol.Set.empty group_list
        in
        List.iter
          (fun s ->
            if Symbol.Set.mem s local_only then
              match SymTbl.find_opt tbl s with
              | None -> ()
              | Some e ->
                  check_group ~span:e.nominal.nominal_span ~group
                    ~slot_positivity
                    ~field_types_of:(field_types e.nominal))
          group_list)
    sccs
