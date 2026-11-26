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

type tcon_info = {
  stamp : int;
  name : string;
  kind : kind;
  mutable variances : variance list;
  roles : Core_ast.role list;
}

type binder = { binder_id : int; binder_name : string; binder_kind : kind }

type t =
  | TVar of tvar
  | TBound of binder
  | TSkolem of binder * int
  | TCon of tcon_info
  | TApp of t * t
  | TArrow of t * t
  | TTuple of t list
  | TForall of binder list * t
  | TRow_empty
  | TRow_extend of Symbol.t * t * t

and tvar = {
  id : int;
  kind : kind;
  mutable level : int;
  mutable link : t option;
  mutable lacks : Symbol.t list;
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
  { binder_id = id; binder_name; binder_kind = kind }

let fresh ~level kind =
  incr next_var_id;
  TVar { id = !next_var_id; kind; level; link = None; lacks = [] }

let make_con ~name ~kind ~variances ~roles =
  incr next_stamp;
  { stamp = !next_stamp; name; kind; variances; roles }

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

(* ------------------------------------------------------------------ *)
(* Inspection                                                          *)
(* ------------------------------------------------------------------ *)

let rec repr t =
  match t with
  | TVar tv -> (
      match tv.link with Some linked -> repr linked | None -> t
    )
  | _ -> t

let rec kind_of t =
  match repr t with
  | TVar tv -> tv.kind
  | TBound b -> b.binder_kind
  | TSkolem (b, _) -> b.binder_kind
  | TCon info -> info.kind
  | TApp (f, _) -> (
      match kind_of f with KArrow (_, result) -> result | _ -> KType
    )
  | TArrow _ -> KType
  | TTuple _ -> KType
  | TForall (_, body) -> kind_of body
  | TRow_empty -> KRow
  | TRow_extend _ -> KRow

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
  | TRow_empty -> "{}"
  | TRow_extend _ -> show_row t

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

(* ------------------------------------------------------------------ *)
(* Substitution and instantiation                                      *)
(* ------------------------------------------------------------------ *)

(** Replace [TBound] binders by their mapped type, respecting nested [forall] shadowing.
    Links are resolved so the result has no hidden indirection. *)
let subst mapping t =
  let remove binder mapping =
    List.filter (fun (id, _) -> id <> binder.binder_id) mapping
  in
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
        let inner =
          List.fold_left (fun acc binder -> remove binder acc) mapping binders
        in
        TForall (binders, go inner body)
    | TRow_empty -> t
    | TRow_extend (label, field, rest) ->
        TRow_extend (label, go mapping field, go mapping rest)
  in
  go mapping t

(** Instantiate all leading quantifiers only, leaving nested [forall]s alone. *)
let instantiate ~level t =
  let rec go t =
    match repr t with
    | TForall (binders, body) ->
        let mapping =
          List.map (fun b -> (b.binder_id, fresh ~level b.binder_kind)) binders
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
    | TRow_empty -> ()
    | TRow_extend (_, field, rest) ->
        go field;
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
  | TForall (binders, body) -> TForall (binders, freeze body)
  | TRow_empty -> t
  | TRow_extend (label, field, rest) -> TRow_extend (label, freeze field, freeze rest)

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
