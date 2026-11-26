(** Internal type kernel for Phase 1a.

    The representation is deliberately explicit: unbound metavariables carry their kind
    and Rémy level, quantified variables are first-class binders, branch-local rigid
    constants are skolems, and rows are ordinary values of kind [KRow] built from
    [TRow_empty] / [TRow_extend]. There is no [KVar]: every type parameter, quantifier and
    signature has a fixed monomorphic kind.

    All mutable state written through the helpers below is recorded on {!Trail}, so
    speculative unification can be rolled back atomically. *)

type kind =
  | KType
  | KConstraint
  | KRow
  | KTraits
  | KUser of int * string
  | KArrow of kind * kind

type variance = Covariant | Contravariant | Invariant | Bivariant
type role = Representational | Nominal

type tcon_info = {
  stamp : int;
  name : string;
  kind : kind;
  mutable variances : variance list;
  mutable roles : role list;
  origin_module : string;
  visibility : Core_ast.visibility;
}

type binder = {
  binder_id : int;
  binder_name : string;
  binder_kind : kind;
  mutable proto_lacks : t list;
}

and t =
  | TVar of tvar
  | TBound of binder
  | TSkolem of binder * int
  | TCon of tcon_info
  | TApp of t * t
  | TArrow of t * t
  | TTuple of t list
  | TForall of binder list * t
  | TQual of constraint_ list * t
  | TRow_empty
  | TRow_extend of Symbol.t * t * t
  | TTraits_empty
  | TTraits_extend of t * t

and constraint_ =
  | CPred of t
  | CLacks of t * t list
  | CForall of binder list * constraint_ list * t
  | CRowFields of t * t

and tvar = {
  id : int;
  kind : kind;
  mutable level : int;
  mutable link : t option;
  mutable lacks : Symbol.t list;
  mutable proto_lacks : t list;
}

(* ------------------------------------------------------------------ *)
(* Fresh names                                                         *)
(* ------------------------------------------------------------------ *)

let next_var_id = ref 0
let next_binder_id = ref 0
let next_stamp = ref 0

let fresh_binder ?(name = "") kind =
  incr next_binder_id;
  let id = !next_binder_id in
  let binder_name = if name = "" then "t" ^ string_of_int id else name in
  { binder_id = id; binder_name; binder_kind = kind; proto_lacks = [] }

let fresh ~level kind =
  incr next_var_id;
  TVar { id = !next_var_id; kind; level; link = None; lacks = []; proto_lacks = [] }

(** Instantiate a binder for use inside a quantified type: a fresh metavariable of the
    binder's kind that inherits the binder's declaration-time [proto_lacks]. *)
let fresh_from_binder ~level (binder : binder) =
  incr next_var_id;
  TVar
    {
      id = !next_var_id;
      kind = binder.binder_kind;
      level;
      link = None;
      lacks = [];
      proto_lacks = binder.proto_lacks;
    }

(** Instantiate a binder as a rigid skolem. The skolem keeps the declaration-time
    [proto_lacks] as its [lacks_given] set, used by the rigid row guard. *)
let skolem_from_binder ~level (binder : binder) =
  incr next_binder_id;
  let id = !next_binder_id in
  let skolem =
    {
      binder_id = id;
      binder_name = binder.binder_name;
      binder_kind = binder.binder_kind;
      proto_lacks = binder.proto_lacks;
    }
  in
  TSkolem (skolem, level)

let make_con ~origin_module ~visibility ~name ~kind ~variances ~roles =
  incr next_stamp;
  { stamp = !next_stamp; name; kind; variances; roles; origin_module; visibility }

(* ------------------------------------------------------------------ *)
(* Undo trail                                                          *)
(* ------------------------------------------------------------------ *)

(** A growable stack of undo actions. [snapshot]/[rollback] are meant to be used in LIFO
    order, which is how unification transactions nest.

    Successful transactions call {!commit} on the snapshot they took. When the last live
    snapshot is released there is no scope left that could undo the history, so the whole
    trail is discarded; ordinary unification therefore does not retain prior type graphs.
    A driver may wrap a whole check in one [snapshot] and [commit] it afterwards to
    discard all per-binding exploration history at once. *)
module Trail : sig
  type snapshot

  val snapshot : unit -> snapshot
  val rollback : snapshot -> unit
  val commit : snapshot -> unit
  val release : unit -> unit
  val recording : unit -> bool
  val push : (unit -> unit) -> unit
end = struct
  type snapshot = { mark : int; token : int }
  type undo = unit -> unit

  let capacity = 256
  let entries : undo array ref = ref (Array.make capacity (fun () -> ()))
  let count = ref 0
  let next_token = ref 0

  (* Live snapshots, newest first. Absence of entries means no scope can
     possibly roll the history back. Tokens keep equal marks from distinct
     nested scopes apart. *)
  let live : snapshot list ref = ref []
  let noop = fun () -> ()

  let discard_history () =
    for i = 0 to !count - 1 do
      !entries.(i) <- noop
    done;
    count := 0

  let recording () = !live <> []

  let push undo =
    if !count >= Array.length !entries then begin
      let larger = Array.make (2 * Array.length !entries) noop in
      Array.blit !entries 0 larger 0 !count;
      entries := larger
    end;
    !entries.(!count) <- undo;
    incr count

  let snapshot () =
    assert (recording () || !count = 0);
    incr next_token;
    let snap = { mark = !count; token = !next_token } in
    live := snap :: !live;
    snap

  (* Drop [target] and every snapshot newer than it. Older snapshots (even
     ones with the same mark) are preserved. *)
  let drop_live snap =
    let rec drop = function
      | [] -> invalid_arg "Types.Trail: inactive snapshot"
      | s :: rest -> if s.token = snap.token then rest else drop rest
    in
    live := drop !live

  let rollback snap =
    drop_live snap;
    let target = snap.mark in
    let i = ref !count in
    while !i > target do
      decr i;
      let undo = !entries.(!i) in
      !entries.(!i) <- noop;
      undo ()
    done;
    count := target;
    if !live = [] then discard_history ()

  let commit snap =
    (* Keeping the mutations, ending this scope and any nested scopes still
       registered inside it. If no scope remains, the undo history can no
       longer be used and is freed immediately. *)
    drop_live snap;
    if !live = [] then discard_history ()

  let release () =
    (* Unconditional hard reset: used by a driver that owns the outermost
       scope and has finished checking. Do not call while an inner rollback
       is still needed. *)
    discard_history ();
    live := []
end

let set_level tv level =
  if tv.level <> level then begin
    ( if Trail.recording () then
        let old = tv.level in
        Trail.push (fun () -> tv.level <- old)
    );
    tv.level <- level
  end

let set_link tv value =
  match tv.link with
  | Some _ -> invalid_arg "Types.set_link: metavariable already linked"
  | None ->
      if Trail.recording () then Trail.push (fun () -> tv.link <- None);
      tv.link <- Some value

let set_lacks tv lacks =
  ( if Trail.recording () then
      let old = tv.lacks in
      Trail.push (fun () -> tv.lacks <- old)
  );
  tv.lacks <- lacks

let set_proto_lacks (tv : tvar) proto_lacks =
  ( if Trail.recording () then
      let old = tv.proto_lacks in
      Trail.push (fun () -> tv.proto_lacks <- old)
  );
  tv.proto_lacks <- proto_lacks

(* ------------------------------------------------------------------ *)
(* Inspection                                                          *)
(* ------------------------------------------------------------------ *)

let rec repr t =
  match t with
  | TVar tv -> (
      match tv.link with Some linked -> repr linked | None -> t
    )
  | _ -> t

let is_core name info =
  String.equal info.origin_module "Core" && String.equal info.name name

let rec strip_qualification t =
  match repr t with TQual (_, body) -> strip_qualification body | t -> t

let qualify constraints body =
  match constraints with [] -> body | _ -> TQual (constraints, body)

let peel t =
  let rec loop binders constraints t =
    match repr t with
    | TForall (more, body) -> loop (List.rev_append more binders) constraints body
    | TQual (more, body) -> loop binders (List.rev_append more constraints) body
    | t -> (List.rev binders, List.rev constraints, t)
  in
  loop [] [] t

let rec map_constraint_types f = function
  | CPred predicate -> CPred (f predicate)
  | CLacks (row, members) -> CLacks (f row, List.map f members)
  | CForall (binders, premises, head) ->
      CForall (binders, List.map (map_constraint_types f) premises, f head)
  | CRowFields (head, row) -> CRowFields (f head, f row)

let rec iter_constraint_types f = function
  | CPred predicate -> f predicate
  | CLacks (row, members) ->
      f row;
      List.iter f members
  | CForall (_, premises, head) ->
      List.iter (iter_constraint_types f) premises;
      f head
  | CRowFields (head, row) ->
      f head;
      f row

let rec exists_constraint_type f = function
  | CPred predicate -> f predicate
  | CLacks (row, members) -> f row || List.exists f members
  | CForall (_, premises, head) ->
      f head || List.exists (exists_constraint_type f) premises
  | CRowFields (head, row) -> f head || f row

let rec kind_of t =
  match repr t with
  | TVar tv -> tv.kind
  | TBound b -> b.binder_kind
  | TSkolem (b, _) -> b.binder_kind
  | TCon info -> info.kind
  | TApp (f, x) -> (
      match repr f with
      | TCon info when is_core "Coercible" info -> KArrow (kind_of x, KConstraint)
      | _ -> (
          match kind_of f with KArrow (_, result) -> result | _ -> KType
        )
    )
  | TArrow _ -> KType
  | TTuple _ -> KType
  | TForall (_, body) | TQual (_, body) -> kind_of body
  | TRow_empty -> KRow
  | TRow_extend _ -> KRow
  | TTraits_empty -> KTraits
  | TTraits_extend _ -> KTraits

let rec equal_kind a b =
  match (a, b) with
  | KType, KType | KConstraint, KConstraint | KRow, KRow | KTraits, KTraits -> true
  | KUser (stamp_a, _), KUser (stamp_b, _) -> stamp_a = stamp_b
  | KArrow (a1, b1), KArrow (a2, b2) -> equal_kind a1 a2 && equal_kind b1 b2
  | _ -> false

let rec show_kind = function
  | KType -> "Type"
  | KConstraint -> "Constraint"
  | KRow -> "Row"
  | KTraits -> "Traits"
  | KUser (_, name) -> name
  | KArrow (a, b) -> "(" ^ show_kind a ^ " -> " ^ show_kind b ^ ")"

(* ------------------------------------------------------------------ *)
(* Printing                                                            *)
(* ------------------------------------------------------------------ *)

let rec show t = pp 0 (repr t)

and pp prec t =
  let paren b s = if b then "(" ^ s ^ ")" else s in
  match t with
  | TVar tv -> "?" ^ string_of_int tv.id
  | TBound b -> b.binder_name
  | TSkolem (b, _) -> "!" ^ b.binder_name ^ "#" ^ string_of_int b.binder_id
  | TCon info -> info.name
  | TApp (f, x) -> paren (prec > 2) (pp 2 f ^ " " ^ pp 3 x)
  | TArrow (a, b) -> paren (prec > 1) (pp 2 a ^ " -> " ^ pp 1 b)
  | TTuple elements -> "(" ^ String.concat ", " (List.map (pp 0) elements) ^ ")"
  | TForall (binders, body) ->
      let names = String.concat " " (List.map (fun b -> b.binder_name) binders) in
      paren (prec > 1) ("forall " ^ names ^ ". " ^ pp 1 body)
  | TQual (constraints, body) ->
      let head = String.concat ", " (List.map show_constraint constraints) in
      let head = paren (List.length constraints <> 1) head in
      paren (prec > 1) (head ^ " => " ^ pp 1 (repr body))
  | TRow_empty -> "{}"
  | TRow_extend _ -> show_row t
  | TTraits_empty -> "{}"
  | TTraits_extend _ -> show_traits_row t

and show_constraint = function
  | CPred predicate -> show predicate
  | CLacks (row, members) ->
      show row ^ " \\ {" ^ String.concat ", " (List.map show members) ^ "}"
  | CForall (binders, premises, head) -> show (TForall (binders, qualify premises head))
  | CRowFields (head, row) -> "RowFields " ^ pp 3 (repr head) ^ " " ^ pp 3 (repr row)

and show_row row =
  let rec fields acc t =
    match repr t with
    | TRow_extend (label, field, rest) -> fields ((label, field) :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  let fields, rest = fields [] row in
  let body =
    String.concat ", "
      (List.map (fun (label, field) -> Symbol.text label ^ " : " ^ pp 0 field) fields)
  in
  match rest with
  | TRow_empty -> "{" ^ body ^ "}"
  | rest ->
      let separator = if body = "" then "" else body ^ " " in
      "{" ^ separator ^ "| " ^ pp 0 rest ^ "}"

and show_traits_row row =
  let rec members acc t =
    match repr t with
    | TTraits_extend (member, rest) -> members (member :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  let members, rest = members [] row in
  let body = String.concat ", " (List.map (pp 0) members) in
  match rest with
  | TTraits_empty -> "{" ^ body ^ "}"
  | rest ->
      let separator = if body = "" then "" else body ^ " " in
      "{" ^ separator ^ "| " ^ pp 0 rest ^ "}"

(* ------------------------------------------------------------------ *)
(* Substitution and instantiation                                      *)
(* ------------------------------------------------------------------ *)

(** Replace [TBound] binders by their mapped type, respecting nested [forall] shadowing.
    Links are resolved so the result has no hidden indirection. *)
let rec subst mapping t =
  let rec go mapping t =
    match t with
    | TVar tv -> (
        match tv.link with Some linked -> go mapping linked | None -> TVar tv
      )
    | TBound b -> (
        match List.assoc_opt b.binder_id mapping with
        | Some replacement -> replacement
        | None -> TBound b
      )
    | TSkolem _ -> t
    | TCon _ -> t
    | TApp (f, x) -> TApp (go mapping f, go mapping x)
    | TArrow (a, b) -> TArrow (go mapping a, go mapping b)
    | TTuple elements -> TTuple (List.map (go mapping) elements)
    | TForall (binders, body) ->
        let inner = without_binders binders mapping in
        let binders =
          List.map
            (fun (binder : binder) ->
              { binder with proto_lacks = List.map (go inner) binder.proto_lacks }
            )
            binders
        in
        TForall (binders, go inner body)
    | TQual (constraints, body) ->
        TQual (List.map (subst_constraint mapping) constraints, go mapping body)
    | TRow_empty -> t
    | TRow_extend (label, field, rest) ->
        TRow_extend (label, go mapping field, go mapping rest)
    | TTraits_empty -> t
    | TTraits_extend (member, rest) -> TTraits_extend (go mapping member, go mapping rest)
  in
  go mapping t

and subst_constraint mapping = function
  | CForall (binders, premises, head) ->
      let inner = without_binders binders mapping in
      let binders =
        List.map
          (fun (binder : binder) ->
            { binder with proto_lacks = List.map (subst inner) binder.proto_lacks }
          )
          binders
      in
      CForall (binders, List.map (subst_constraint inner) premises, subst inner head)
  | constraint_ -> map_constraint_types (subst mapping) constraint_

and without_binders binders mapping =
  List.filter
    (fun (id, _) -> not (List.exists (fun b -> b.binder_id = id) binders))
    mapping

(** Instantiate all leading quantifiers only, leaving nested [forall]s alone. *)
let instantiate ~level t =
  let rec go t =
    match repr t with
    | TForall (binders, body) ->
        let mapping =
          List.map (fun b -> (b.binder_id, fresh_from_binder ~level b)) binders
        in
        go (subst mapping body)
    | t -> t
  in
  go t

let free_vars t =
  let seen = Hashtbl.create 16 in
  let found = ref [] in
  let rec go t =
    match repr t with
    | TVar tv ->
        if not (Hashtbl.mem seen tv.id) then begin
          Hashtbl.add seen tv.id ();
          found := tv :: !found
        end
    | TBound _ | TSkolem _ | TCon _ -> ()
    | TApp (f, x) ->
        go f;
        go x
    | TArrow (a, b) ->
        go a;
        go b
    | TTuple elements -> List.iter go elements
    | TForall (_, body) -> go body
    | TQual (constraints, body) ->
        List.iter (iter_constraint_types go) constraints;
        go body
    | TRow_empty -> ()
    | TRow_extend (_, field, rest) ->
        go field;
        go rest
    | TTraits_empty -> ()
    | TTraits_extend (member, rest) ->
        go member;
        go rest
  in
  go t;
  List.rev !found

(** Resolve every link, returning a term made only of unlinked cells and rigid binders.
    Surviving unlinked metavariables are the caller's responsibility (exported schemes
    must reject them). *)
let rec freeze t =
  match t with
  | TVar tv -> (
      match tv.link with Some linked -> freeze linked | None -> TVar tv
    )
  | TBound _ | TSkolem _ | TCon _ -> t
  | TApp (f, x) -> TApp (freeze f, freeze x)
  | TArrow (a, b) -> TArrow (freeze a, freeze b)
  | TTuple elements -> TTuple (List.map freeze elements)
  | TForall (binders, body) -> TForall (List.map freeze_binder binders, freeze body)
  | TQual (constraints, body) ->
      TQual (List.map freeze_constraint constraints, freeze body)
  | TRow_empty -> t
  | TRow_extend (label, field, rest) -> TRow_extend (label, freeze field, freeze rest)
  | TTraits_empty -> t
  | TTraits_extend (member, rest) -> TTraits_extend (freeze member, freeze rest)

and freeze_binder (binder : binder) =
  { binder with proto_lacks = List.map freeze binder.proto_lacks }

and freeze_constraint = function
  | CForall (binders, premises, head) ->
      CForall
        (List.map freeze_binder binders, List.map freeze_constraint premises, freeze head)
  | constraint_ -> map_constraint_types freeze constraint_

let rec map_constructors f t =
  let go = map_constructors f in
  let rec map_constraint = function
    | CForall (binders, premises, head) ->
        let binders =
          List.map
            (fun (binder : binder) ->
              { binder with proto_lacks = List.map go binder.proto_lacks }
            )
            binders
        in
        CForall (binders, List.map map_constraint premises, go head)
    | constraint_ -> map_constraint_types go constraint_
  in
  match repr t with
  | TCon info -> TCon (f info)
  | TApp (head, arg) -> TApp (go head, go arg)
  | TArrow (domain, codomain) -> TArrow (go domain, go codomain)
  | TTuple elements -> TTuple (List.map go elements)
  | TForall (binders, body) ->
      let binders =
        List.map
          (fun (binder : binder) ->
            { binder with proto_lacks = List.map go binder.proto_lacks }
          )
          binders
      in
      TForall (binders, go body)
  | TQual (constraints, body) -> TQual (List.map map_constraint constraints, go body)
  | TRow_extend (label, field, rest) -> TRow_extend (label, go field, go rest)
  | TTraits_extend (member, rest) -> TTraits_extend (go member, go rest)
  | (TVar _ | TBound _ | TSkolem _ | TRow_empty | TTraits_empty) as t -> t

let trait_spine t =
  let rec go acc t =
    match repr t with
    | TTraits_extend (member, rest) -> go (member :: acc) rest
    | tail -> (List.rev acc, tail)
  in
  go [] t

let trait_row members tail =
  List.fold_right (fun member rest -> TTraits_extend (member, rest)) members tail

let equal a b =
  let pairwise f a b = List.length a = List.length b && List.for_all2 f a b in
  let rec ty scope a b =
    let a = repr a and b = repr b in
    (scope = [] && a == b)
    ||
    match (a, b) with
    | TVar a, TVar b -> a.id = b.id
    | TBound a, TBound b -> (
        match List.assoc_opt a.binder_id scope with
        | Some mapped -> mapped = b.binder_id
        | None ->
            a.binder_id = b.binder_id
            && not (List.exists (fun (_, id) -> id = b.binder_id) scope)
      )
    | TSkolem (a, _), TSkolem (b, _) -> a.binder_id = b.binder_id
    | TCon a, TCon b -> a.stamp = b.stamp
    | TApp (f, x), TApp (g, y) | TArrow (f, x), TArrow (g, y) ->
        ty scope f g && ty scope x y
    | TTuple a, TTuple b -> pairwise (ty scope) a b
    | TForall (a, body_a), TForall (b, body_b) ->
        Option.fold ~none:false
          ~some:(fun scope -> ty scope body_a body_b)
          (bind scope a b)
    | TQual (a, body_a), TQual (b, body_b) ->
        pairwise (constraint_ scope) a b && ty scope body_a body_b
    | TRow_empty, TRow_empty -> true
    | TRow_extend (l, a, rest_a), TRow_extend (r, b, rest_b) when Symbol.equal l r ->
        ty scope a b && ty scope rest_a rest_b
    | TRow_extend _, TRow_extend _ ->
        let fields_a, tail_a = sorted_row a and fields_b, tail_b = sorted_row b in
        pairwise (fun (l, a) (r, b) -> Symbol.equal l r && ty scope a b) fields_a fields_b
        && ty scope tail_a tail_b
    | TTraits_empty, TTraits_empty -> true
    | TTraits_extend _, TTraits_extend _ ->
        let members_a, tail_a = trait_spine a and members_b, tail_b = trait_spine b in
        same_type_set scope members_a members_b && ty scope tail_a tail_b
    | _ -> false
  and constraint_ scope a b =
    match (a, b) with
    | CPred a, CPred b -> ty scope a b
    | CRowFields (a, r), CRowFields (b, s) -> ty scope a b && ty scope r s
    | CLacks (a, xs), CLacks (b, ys) -> ty scope a b && same_type_set scope xs ys
    | CForall (a, pre_a, head_a), CForall (b, pre_b, head_b) ->
        Option.fold ~none:false
          ~some:(fun scope ->
            pairwise (constraint_ scope) pre_a pre_b && ty scope head_a head_b
          )
          (bind scope a b)
    | _ -> false
  and bind scope left right =
    match (left, right) with
    | [], [] -> Some scope
    | a :: left, b :: right
      when equal_kind a.binder_kind b.binder_kind
           && same_type_set scope a.proto_lacks b.proto_lacks ->
        bind ((a.binder_id, b.binder_id) :: scope) left right
    | _ -> None
  and same_type_set scope xs ys =
    (* Protocol sets are unordered; the kind checker rejects duplicates, but this stays a
       multiset comparison so malformed inputs do not compare equal by accident. *)
    let rec remove x = function
      | [] -> None
      | y :: rest ->
          if ty scope x y then Some rest else Option.map (List.cons y) (remove x rest)
    in
    let rec go ys = function
      | [] -> ys = []
      | x :: rest -> (
          match remove x ys with None -> false | Some remaining -> go remaining rest
        )
    in
    go ys xs
  and sorted_row row =
    let rec collect reversed row =
      match repr row with
      | TRow_extend (label, field, tail) -> collect ((label, field) :: reversed) tail
      | tail ->
          ( List.stable_sort (fun (a, _) (b, _) -> Symbol.compare a b) (List.rev reversed),
            tail
          )
    in
    collect [] row
  in
  ty [] a b

let spine t =
  let rec go acc t =
    let t = repr t in
    match t with TApp (f, x) -> go (x :: acc) f | _ -> (t, acc)
  in
  go [] t

(** Build a type application, normalising the saturated builtin arrow [((->) a b)] to
    {!TArrow}. Partially applied arrows stay as [TApp] so higher-kinded uses such as
    [((->) r)] keep their constructor. *)
let application head args =
  match (repr head, args) with
  | TCon info, [ left; right ] when String.equal info.name "->" -> TArrow (left, right)
  | TApp (TCon info, left), [ right ] when String.equal info.name "->" ->
      TArrow (left, right)
  | _ -> List.fold_left (fun accumulated arg -> TApp (accumulated, arg)) head args
