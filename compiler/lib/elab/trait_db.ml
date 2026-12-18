(* Layer 2 §4.2: globally coherent trait resolution.

   Two-levelled search: lexical givens first, then the global instance table.
   Instance matching is trial unification on the head only (never on
   prerequisites); prerequisites are solved recursively.  Declaration checks
   that a use site cannot discover — overlap, functional-dependency coverage,
   the orphan rule and Paterson termination — run in [add].

   Sealed traits are keyed by [Intrinsic_id.t], never by a standard-library
   symbol name. *)

open Core_ir

type fundep = int list * int list

type instance = {
  sym : Symbol.t;            (* dictionary symbol of this instance *)
  vars : binder list;        (* universally quantified head parameters *)
  prerequisites : tm list;   (* `Q_1 => ... =>` goals *)
  head : tm;                 (* `Trait τ_1 ... τ_n` *)
  span : Span.t;
}

type trait = { tr_fundeps : fundep list }

type t = {
  traits : (Symbol.t, trait) Hashtbl.t;
  instances : (Symbol.t, instance list) Hashtbl.t;
  sealed : (Symbol.t, Intrinsic_id.t) Hashtbl.t;
}

(* Search budget.  Paterson termination is checked at declaration time; this
   is a defensive bound on goals that arise only after meta solutions. *)
let max_steps = 4096

let create () =
  { traits = Hashtbl.create 16;
    instances = Hashtbl.create 32;
    sealed = Hashtbl.create 8 }

let diagnostic span message =
  Diagnostic.raise_error Diagnostic.Elaborate span message


(* ------------------------------------------------------------------ *)
(* Small term helpers                                                  *)
(* ------------------------------------------------------------------ *)

let rec spine acc tm =
  match tm with CApp (f, _, a) -> spine (a :: acc) f | head -> (head, List.rev acc)

let head_nominal tm =
  match tm with CTyCon (s, lvls, args) -> Some (s, lvls, args) | _ -> None

let fv tm = Core_term.free_vars tm

let unique xs = List.sort_uniq Symbol.compare xs

let sym_path (s : Symbol.t) = s.Symbol.module_path

let intrinsic_of_symbol env sym =
  match Core_env.find_def env sym with Some d -> d.def_intrinsic | None -> None

let level0_is_closed u tm =
  let z = Unify.zonk u tm in
  Symbol.Set.is_empty (fv z) && not (Unify.has_unsolved_in u z)

(* ------------------------------------------------------------------ *)
(* Registration                                                        *)
(* ------------------------------------------------------------------ *)

let register_trait t sym fundeps = Hashtbl.replace t.traits sym { tr_fundeps = fundeps }

(* A sealed trait is synthesized by the compiler, not by user instances. *)
let register_sealed t sym id = Hashtbl.replace t.sealed sym id

let sealed_of t sym = Hashtbl.find_opt t.sealed sym
let fundeps_of t sym = match Hashtbl.find_opt t.traits sym with Some tr -> tr.tr_fundeps | None -> []

(* ------------------------------------------------------------------ *)
(* Declaration checks (§4.2)                                           *)
(* ------------------------------------------------------------------ *)

(* Rename each instance apart by replacing its head variables with fresh
   metas, then unify the selected slots of both heads. *)
let heads_unify u (a : instance) (b : instance) slots =
  let fresh_vars (i : instance) =
    List.map
      (fun (bd : binder) -> (bd.var, Unify.fresh u ~scope:[] i.span ~kind:bd.ty))
      i.vars
  in
  let subst_vars sub tm =
    List.fold_left (fun acc (v, m) -> Core_term.subst v m acc) tm sub
  in
  let sa = fresh_vars a and sb = fresh_vars b in
  let head_a = subst_vars sa a.head and head_b = subst_vars sb b.head in
  match head_nominal head_a, head_nominal head_b with
  | Some (_, _, args_a), Some (_, _, args_b) ->
      let selected args =
        List.filter_map
          (fun i -> match List.nth_opt args i with Some x -> Some x | None -> None)
          slots
      in
      let la = selected args_a and lb = selected args_b in
      if List.length la <> List.length lb then false
      else List.for_all2 (fun x y -> Unify.try_unify u a.span x y) la lb
  | _ -> false

(* Zero-overlap: two global instance heads of one trait may not unify after
   renaming apart.  With a functional dependency only determining slots are
   compared. *)
let overlapping t u (a : instance) (b : instance) =
  match head_nominal (Unify.zonk u a.head) with
  | Some (tr, _, args) ->
      let arity = List.length args in
      (match fundeps_of t tr with
       | (ins, _) :: _ when ins <> [] -> heads_unify u a b ins
       | _ -> heads_unify u a b (List.init arity Fun.id))
  | None -> false

(* Fundep coverage: every output free variable must be determined by the
   input variables, possibly through prerequisite dependencies. *)
let vars_in_slots args idxs =
  List.concat_map
    (fun i ->
      match List.nth_opt args i with
      | Some a -> unique (List.of_seq (Symbol.Set.to_seq (fv a)))
      | None -> [])
    idxs

let fundep_coverage t u (i : instance) (ins, outs) =
  let args =
    match head_nominal (Unify.zonk u i.head) with Some (_, _, args) -> args | None -> []
  in
  let vars_at idxs =
    List.concat_map
      (fun i -> match List.nth_opt args i with Some a -> unique (List.of_seq (Symbol.Set.to_seq (fv a))) | None -> [])
      idxs
  in
  let determined = ref (vars_at ins) in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun q ->
        match head_nominal (Unify.zonk u q) with
        | Some (qtr, _, qargs) ->
            List.iter
              (fun (qins, qouts) ->
                if List.for_all (fun v -> List.mem v !determined) (vars_in_slots qargs qins)
                then
                  List.iter
                    (fun v ->
                      if not (List.mem v !determined) then begin
                        determined := v :: !determined;
                        changed := true
                      end)
                    (vars_in_slots qargs qouts))
              (fundeps_of t qtr)
        | None -> ())
      i.prerequisites
  done;
  List.for_all (fun v -> List.mem v !determined) (vars_in_slots args outs)

(* Paterson: each prerequisite is smaller than the head and mentions only
   variables that the head binds. *)
let type_size tm =
  let n = ref 0 in
  Unify.iter_tm (fun _ -> incr n) tm;
  !n

let paterson_ok (i : instance) =
  let head_vars = unique (List.of_seq (Symbol.Set.to_seq (fv i.head))) in
  let head_size = type_size i.head in
  List.for_all
    (fun q ->
      let q_vars = List.of_seq (Symbol.Set.to_seq (fv q)) in
      List.for_all (fun v -> List.mem v head_vars) q_vars
      && type_size q < head_size)
    i.prerequisites

(* Orphan rule (§4.2.3). *)
let orphan_ok env u0 (i : instance) =
  let current = Core_env.path env in
  match head_nominal (Unify.zonk u0 i.head) with
  | None -> false
  | Some (tr, _, args) ->
      let trait_module = sym_path tr in
      if trait_module = current then true
      else
        match args with
        | [] -> false
        | first :: _ -> (
            match head_nominal (Unify.zonk u0 first) with
            | Some (head_sym, _, _) ->
                let head_module = sym_path head_sym in
                head_module = current
            | None -> false)

(* ------------------------------------------------------------------ *)
(* Instance registration                                               *)
(* ------------------------------------------------------------------ *)

let add t u (i : instance) =
  let head = Unify.zonk u i.head in
  match head_nominal head with
  | None -> diagnostic i.span "instance head is not a trait application"
  | Some (tr, _, _) ->
      (match sealed_of t tr with
       | Some _ -> diagnostic i.span "instances of a sealed trait cannot be declared"
       | None -> ());
      (* Coherence before anything else: no overlapping global instances. *)
      let existing = Option.value (Hashtbl.find_opt t.instances tr) ~default:[] in
      List.iter
        (fun other ->
          if overlapping t u i other then
            diagnostic i.span
              "overlapping trait instance: another global instance already matches these parameters")
        existing;
      (* Functional-dependency coverage. *)
      List.iter
        (fun fd ->
          if not (fundep_coverage t u i fd) then
            diagnostic i.span
              "instance does not determine its functional-dependency outputs")
        (fundeps_of t tr);
      (* Paterson structural termination. *)
      if not (paterson_ok i) then
        diagnostic i.span
          "instance violates the Paterson condition: a prerequisite is not smaller than the head";
      (* Orphan rule. *)
      if not (orphan_ok (Unify.env u) u i) then
        diagnostic i.span
          "orphan instance: it belongs neither to the trait's module nor to the module defining the head type";
      Hashtbl.replace t.instances tr (existing @ [ i ])

(* ------------------------------------------------------------------ *)
(* Sealed trait synthesis (§5.1.3)                                     *)
(* ------------------------------------------------------------------ *)

let open_row = { eff_items = []; eff_tail = None }

(* The sealed traits are registered as nullary dictionary values except
   HasField, whose payload is the projection closure. *)
let nullary_dict sym args = CStruct (sym, args, [])

(* Close nominal parameters over the ones present in a [CTyCon]. *)
let nominal_tparams env (n : nominal) =
  let rec drop_levels = function
    | (b : binder) :: rest
      when (match Nbe.whnf env b.ty with CSort SLevel -> true | _ -> false) ->
        drop_levels rest
    | rest -> rest
  in
  drop_levels n.nominal_params

let rec ends_in_sort env tm =
  match Nbe.whnf env tm with
  | CSort _ -> true
  | CPi (_, _, ret) -> ends_in_sort env ret
  | _ -> false

let tm_has_region env tm =
  match Core_env.intrinsic env Intrinsic_id.Ty_region with
  | None -> false
  | Some region_sym ->
      let found = ref false in
      Core_term.iter
        (fun t ->
          match t with
          | CTyCon (s, _, _) when Symbol.equal s region_sym -> found := true
          | _ -> ())
        tm;
      !found

(* Instantiate a nominal's field telescope by its concrete type arguments. *)
let nominal_app env (n : nominal) args =
  let tparams = nominal_tparams env n in
  if List.length tparams <> List.length args then None
  else
    let sub =
      List.map2 (fun (b : binder) a -> (b.var, a)) tparams args
    in
    let subst tm =
      List.fold_left (fun acc (v, repl) -> Core_term.subst v repl acc) tm sub
    in
    let type_args =
      List.filter_map
        (fun ((b : binder), a) -> if ends_in_sort env b.ty then Some a else None)
        (List.combine tparams args)
    in
    let region_param =
      List.exists (fun (b : binder) -> tm_has_region env b.ty) tparams
    in
    Some (subst, type_args, region_param)

let send_ok env u sym =
  let scalar = function
    | Intrinsic_id.Ty_unit | Intrinsic_id.Ty_void | Intrinsic_id.Ty_bool
    | Intrinsic_id.Ty_nat | Intrinsic_id.Ty_int | Intrinsic_id.Ty_float
    | Intrinsic_id.Ty_char | Intrinsic_id.Ty_string | Intrinsic_id.Ty_imm_bytes
    | Intrinsic_id.Ty_type_id | Intrinsic_id.Ty_code
    | Intrinsic_id.Ty_send_any_box | Intrinsic_id.Ty_channel
    | Intrinsic_id.Ty_send_fn ->
        true
    | _ -> false
  in
  let rec go visited tm =
    let tm = Nbe.whnf env (Unify.zonk u tm) in
    match tm with
    | CIntrinsic (id, _, args) -> go_intr visited id args
    | CTyCon (s, _, args) -> (
        match intrinsic_of_symbol env s with
        | Some id -> go_intr visited id args
        | None -> go_nominal visited s args)
    | CTupleTy ts -> List.for_all (go visited) ts
    | _ -> false
  and go_intr visited id args =
    match id with
    | Intrinsic_id.Ty_array -> (
        match args with
        | [ elem ] -> go visited elem
        | _ -> false)
    | id when scalar id -> true
    | _ -> false
  and go_nominal visited s args =
    match Core_env.find_nominal env s with
    | None -> false
    | Some n -> (
        match nominal_app env n args with
        | None -> false
        | Some (subst, type_args, region_param) ->
            if region_param then false
            else if not (List.for_all (go visited) type_args) then false
            else if Symbol.Set.mem s visited then true
            else
              let visited = Symbol.Set.add s visited in
              match n.nominal_kind with
              | Struct fields ->
                  List.for_all
                    (fun (f : field) -> go visited (subst f.field_binder.ty))
                    fields
              | Enum ctors ->
                  List.for_all
                    (fun (c : constructor) ->
                      List.for_all
                        (fun (b : binder) -> go visited (subst b.ty))
                        (c.ctor_implicits @ c.ctor_args))
                    ctors
              | _ -> false)
  in
  go Symbol.Set.empty sym

let typerep_ok env u sym =
  let scalar = function
    | Intrinsic_id.Ty_unit | Intrinsic_id.Ty_void | Intrinsic_id.Ty_bool
    | Intrinsic_id.Ty_nat | Intrinsic_id.Ty_int | Intrinsic_id.Ty_float
    | Intrinsic_id.Ty_char | Intrinsic_id.Ty_string | Intrinsic_id.Ty_imm_bytes
    | Intrinsic_id.Ty_type_id ->
        true
    | _ -> false
  in
  let rec go visited tm =
    let tm = Nbe.whnf env (Unify.zonk u tm) in
    match tm with
    | CIntrinsic (id, _, args) -> go_intr visited id args
    | CTyCon (s, _, args) -> (
        match intrinsic_of_symbol env s with
        | Some id -> go_intr visited id args
        | None -> go_nominal visited s args)
    | CTupleTy ts -> List.for_all (go visited) ts
    | CPi _ -> false
    | _ -> false
  and go_intr visited id args =
    match id with
    | Intrinsic_id.Ty_array -> (
        match args with
        | [ elem ] -> go visited elem
        | _ -> false)
    | Intrinsic_id.Ty_code ->
        List.for_all (go visited) args
    | id when scalar id -> true
    | _ -> false
  and go_nominal visited s args =
    match Core_env.find_nominal env s with
    | None -> false
    | Some n -> (
        match nominal_app env n args with
        | None -> false
        | Some (subst, type_args, region_param) ->
            if region_param then false
            else if not (List.for_all (go visited) type_args) then false
            else if Symbol.Set.mem s visited then true
            else
              let visited = Symbol.Set.add s visited in
              match n.nominal_kind with
              | Struct fields ->
                  List.for_all
                    (fun (f : field) -> go visited (subst f.field_binder.ty))
                    fields
              | Enum ctors ->
                  List.for_all
                    (fun (c : constructor) ->
                      List.for_all
                        (fun (b : binder) -> go visited (subst b.ty))
                        (c.ctor_implicits @ c.ctor_args))
                    ctors
              | Abstract -> true
              | _ -> false)
  in
  go Symbol.Set.empty sym

let comptime_ok env u sym =
  let scalar = function
    | Intrinsic_id.Ty_unit | Intrinsic_id.Ty_void | Intrinsic_id.Ty_bool
    | Intrinsic_id.Ty_nat | Intrinsic_id.Ty_int | Intrinsic_id.Ty_float
    | Intrinsic_id.Ty_char | Intrinsic_id.Ty_string | Intrinsic_id.Ty_imm_bytes ->
        true
    | _ -> false
  in
  let rec go visited tm =
    let tm = Nbe.whnf env (Unify.zonk u tm) in
    match tm with
    | CIntrinsic (id, _, args) -> go_intr visited id args
    | CTyCon (s, _, args) -> (
        match intrinsic_of_symbol env s with
        | Some id -> go_intr visited id args
        | None -> go_nominal visited s args)
    | CTupleTy ts -> List.for_all (go visited) ts
    | CPi _ -> false
    | _ -> false
  and go_intr visited id args =
    match id with
    | Intrinsic_id.Ty_array -> (
        match args with
        | [ elem ] -> go visited elem
        | _ -> false)
    | id when scalar id -> true
    | _ -> false
  and go_nominal visited s args =
    match Core_env.find_nominal env s with
    | None -> false
    | Some n -> (
        match nominal_app env n args with
        | None -> false
        | Some (subst, type_args, region_param) ->
            if region_param then false
            else if not (List.for_all (go visited) type_args) then false
            else if n.nominal_opaque then false
            else if Symbol.Set.mem s visited then true
            else
              let visited = Symbol.Set.add s visited in
              match n.nominal_kind with
              | Struct fields ->
                  List.for_all
                    (fun (f : field) ->
                      if f.field_binder.qty = QZero then false
                      else go visited (subst f.field_binder.ty))
                    fields
              | Enum ctors ->
                  List.for_all
                    (fun (c : constructor) ->
                      List.for_all
                        (fun (b : binder) ->
                          b.qty = QOmega && go visited (subst b.ty))
                        (c.ctor_implicits @ c.ctor_args))
                    ctors
              | _ -> false)
  in
  go Symbol.Set.empty sym

(* HasField R "f" A: non-dependent QOmega field of a visible nominal struct. *)
let has_field _t u span tr (args : tm list) =
  match args with
  | [ r; name; a ] ->
      let field_name =
        match Unify.zonk u name with
        | CLit (Literal.LString s) -> s
        | _ -> diagnostic span "the HasField field name must be a string literal"
      in
      let env = Unify.env u in
      let r = Nbe.whnf env (Unify.zonk u r) in
      (match r with
       | CTyCon (rsym, _lvls, rargs) -> (
           match Core_env.find_nominal env rsym with
           | Some n when n.nominal_opaque && sym_path rsym <> Core_env.path env ->
               diagnostic span "HasField receiver is an opaque type from another module"
           | Some ({ nominal_kind = Struct fields; _ } as n) -> (
               let subst =
                 match nominal_app env n rargs with
                 | Some (subst, _, _) -> subst
                 | None ->
                     diagnostic span
                       (Printf.sprintf "HasField receiver %s has the wrong number of arguments"
                          (Symbol.qualified rsym))
               in
               let idx = ref None in
               List.iteri
                 (fun i (f : field) ->
                   if f.field_name = field_name && !idx = None then idx := Some i)
                 fields;
               match !idx with
               | None ->
                   diagnostic span
                     (Printf.sprintf "type %s has no field %s"
                        (Symbol.qualified rsym) field_name)
               | Some i ->
                   let f = List.nth fields i in
                   if f.field_binder.qty = QZero then
                     diagnostic span
                       (Printf.sprintf
                          "HasField cannot synthesize an erased (QZero) field %s"
                          field_name);
                   let field_ty = subst f.field_binder.ty in
                   let field_syms =
                     List.fold_left
                       (fun acc (g : field) ->
                         let acc = Symbol.Set.add g.field_binder.var acc in
                         match g.field_sym with
                         | Some s -> Symbol.Set.add s acc
                         | None -> acc)
                       Symbol.Set.empty fields
                   in
                   let deps =
                     Symbol.Set.inter
                       (Core_term.free_vars field_ty)
                       field_syms
                   in
                   if not (Symbol.Set.is_empty deps) then
                     diagnostic span
                       (Printf.sprintf
                          "HasField cannot synthesize the dependent field %s; project it directly"
                          field_name);
                   Unify.unify u span a field_ty;
                   let receiver =
                     Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local "r" in
                   let binder =
                     { var = receiver; qty = QOmega; info = BExplicit; ty = r }
                   in
                   let projection =
                     CLam
                       ( binder,
                         CProj { target = CVar receiver; struct_sym = rsym; field_idx = i } )
                   in
                   CStruct (tr, [ r; name; a ], [ projection ]))
           | _ ->
               diagnostic span
                 (Printf.sprintf "HasField receiver must be a nominal struct, got %s"
                    (Symbol.qualified rsym)))
       | _ -> diagnostic span "HasField receiver type is not determined")
  | _ -> diagnostic span "HasField expects three arguments"

(* ------------------------------------------------------------------ *)
(* Dictionary search                                                   *)
(* ------------------------------------------------------------------ *)

(* Evidence for a matched instance: dictionary symbol applied to the
   instantiated type parameters and then to the prerequisite dictionaries. *)
let instance_evidence (i : instance) var_terms dicts =
  let head = CGlobal (i.sym, []) in
  let applied =
    List.fold_left2
      (fun acc (b : binder) term -> CApp (acc, b.qty, term))
      head i.vars var_terms
  in
  List.fold_left (fun acc d -> CApp (acc, QOmega, d)) applied dicts

let local_evidence u span locals goal =
  match List.find_opt (fun (given, _) -> Unify.try_unify u span given goal) locals with
  | Some (_, evidence) -> Some evidence
  | None ->
      let env = Unify.env u in
      List.find_map (fun (given, evidence) ->
        match Nbe.whnf env (Unify.zonk u given) with
        | CTyCon (owner, _, args) -> (
            match Core_env.find_nominal env owner with
            | Some { nominal_kind = Trait fields; nominal_params; _ }
              when List.length nominal_params = List.length args ->
                let instantiate ty =
                  List.fold_left2 (fun ty b arg -> Core_term.subst b.var arg ty)
                    ty nominal_params args
                in
                let rec seek idx = function
                  | [] -> None
                  | f :: rest ->
                      let super = f.field_sym = None && String.starts_with ~prefix:"$super:" f.field_name in
                      if super && Unify.try_unify u span (instantiate f.field_binder.ty) goal then
                        Some (CProj { target = evidence; struct_sym = owner; field_idx = idx })
                      else seek (idx + 1) rest
                in
                seek 0 fields
            | _ -> None)
        | _ -> None) locals

exception Search_limit

let fresh_var_solved u (_, m) =
  match m with
  | CVar v -> (
      match Unify.meta_of u v with
      | Some { m_sol = Some _; _ } -> true
      | Some { m_sol = None; _ } -> false
      | None -> true)
  | _ -> true

let var_terms_determined u var_terms =
  List.for_all (fresh_var_solved u) var_terms

let rec solve_with budget t u span ~scope ~locals ~goal =
  if !budget = 0 then raise Search_limit;
  decr budget;
  let goal = Unify.zonk u goal in
  match head_nominal goal with
  | None -> diagnostic span "trait goal is not determined"
  | Some (tr, _lvls, args) ->
      (match local_evidence u span locals goal with
       | Some evidence -> evidence
       | None -> (
           match sealed_of t tr with
           | Some id -> (
               match id with
               | Intrinsic_id.Trait_send -> (
                   match args with
                   | [ ty ] ->
                       if not (level0_is_closed u ty) then
                         diagnostic span "Send requires a closed type";
                       if send_ok (Unify.env u) u ty then nullary_dict tr args
                       else
                         diagnostic span
                           (Printf.sprintf "type does not satisfy Send: %s" (symbol_name u ty))
                   | _ -> diagnostic span "Send expects one argument")
               | Intrinsic_id.Trait_typerep -> (
                   match args with
                   | [ ty ] ->
                       if not (level0_is_closed u ty) then
                         diagnostic span "TypeRep requires a closed Type 0 type";
                       if typerep_ok (Unify.env u) u ty then nullary_dict tr args
                       else
                         diagnostic span
                           (Printf.sprintf "type does not satisfy TypeRep: %s" (symbol_name u ty))
                   | _ -> diagnostic span "TypeRep expects one argument")
               | Intrinsic_id.Trait_comptime_val -> (
                   match args with
                   | [ ty ] ->
                       if not (level0_is_closed u ty) then
                         diagnostic span "ComptimeVal requires a closed Type 0 type";
                       if comptime_ok (Unify.env u) u ty then nullary_dict tr args
                       else
                         diagnostic span
                           (Printf.sprintf "type does not satisfy ComptimeVal: %s"
                              (symbol_name u ty))
                   | _ -> diagnostic span "ComptimeVal expects one argument")
               | Intrinsic_id.Trait_has_field -> has_field t u span tr args
               | _ -> diagnostic span "internal error: unknown sealed trait")
           | None -> global_solve budget t u span ~scope ~locals ~goal ~tr))

and symbol_name u tm =
  match Nbe.whnf (Unify.env u) tm with
  | CTyCon (s, _, _) -> Symbol.qualified s
  | _ -> "<type>"

(* Global search: every instance that matches the head is a candidate; the
   solution must be unique. *)
and global_solve budget t u span ~scope ~locals ~goal ~tr =
  let candidates = Option.value (Hashtbl.find_opt t.instances tr) ~default:[] in
  match candidates with
  | [] -> diagnostic span ("no instance found for trait " ^ Symbol.qualified tr)
  | [i] ->
      let base = Unify.snapshot u in
      (match try_instance budget t u span ~scope ~locals i goal with
      | Some evidence -> evidence
      | None ->
          Unify.restore u base;
          diagnostic span ("no instance matches trait goal for " ^ Symbol.qualified tr)
      | exception exn ->
          Unify.restore u base;
          raise exn)
  | _ ->
      let baseline = Unify.snapshot u in
      let rec search success = function
        | [] -> (
            match success with
            | Some (evidence, committed) -> Unify.restore u committed; evidence
            | None -> diagnostic span ("no instance matches trait goal for " ^ Symbol.qualified tr))
        | i :: rest ->
            let trial = Fun.protect ~finally:(fun () -> Unify.restore u baseline) (fun () ->
              Option.map (fun evidence -> evidence, Unify.snapshot u)
                (try_instance budget t u span ~scope ~locals i goal)) in
            match success, trial with
            | Some _, Some _ ->
                diagnostic span ("ambiguous trait goal for " ^ Symbol.qualified tr)
            | _, None -> search success rest
            | None, Some _ -> search trial rest
      in
      search None candidates

and try_instance budget t u span ~scope ~locals (i : instance) goal =
  (* Instantiate the universally quantified head parameters as fresh metas. *)
  let var_terms =
    List.map
      (fun (b : binder) ->
        let m = Unify.fresh u ~scope i.span ~kind:b.ty in
        (b.var, m))
      i.vars
  in
  let subst tm =
    List.fold_left (fun acc (v, m) -> Core_term.subst v m acc) tm var_terms
  in
  let head = subst i.head in
  let pending_before = Unify.pending_count u in
  let unified =
    try Unify.unify u span head goal; true
    with Diagnostic.Error _ -> false
  in
  if not unified || Unify.pending_count u <> pending_before then None
  else (
      try
        (* All head parameters must be fully determined by the goal. *)
        let terms = List.map (fun (_, m) -> Unify.zonk u m) var_terms in
        if not (var_terms_determined u var_terms) then None
        else
          let dicts =
            List.map (fun q -> solve_with budget t u span ~scope ~locals ~goal:(subst q)) i.prerequisites
          in
          Some (instance_evidence i terms dicts)
      with Diagnostic.Error _ -> None)

let solve ?(scope = []) t u span ~locals ~goal =
  try solve_with (ref max_steps) t u span ~scope ~locals ~goal
  with Search_limit -> diagnostic span "trait resolution exceeded its search budget"

(* ------------------------------------------------------------------ *)
(* Introspection                                                       *)
(* ------------------------------------------------------------------ *)

let instance_count t sym =
  List.length (Option.value (Hashtbl.find_opt t.instances sym) ~default:[])

let iter_instances t f =
  Hashtbl.iter (fun _ is -> List.iter f is) t.instances
