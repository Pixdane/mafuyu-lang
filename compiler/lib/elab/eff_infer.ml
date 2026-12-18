(* Layer 2 §3.3: bidirectional subtyping with quantity preservation and
   effect-row inference on top of [Unify]'s row store. *)

open Core_ir

let diagnostic span message = Diagnostic.raise_error Diagnostic.Elaborate span message

(* ------------------------------------------------------------------ *)
(* Structural subtyping                                                *)
(* ------------------------------------------------------------------ *)

(* Nominal parameter variance comes from the independent [Positivity]
   summary.  Without a summary the parameter is invariant. *)
let variance_at u sym idx =
  match Positivity.summary (Unify.env u) sym with
  | [] -> Positivity.Invariant
  | summary -> (
      match List.nth_opt summary idx with
      | Some (v, _) -> v
      | None -> Positivity.Invariant)

let rec sub_ty u span actual expected =
  let actual = Unify.zonk u actual and expected = Unify.zonk u expected in
  match actual, expected with
  | CPi (b1, e1, r1), CPi (b2, e2, r2) ->
      (* Function subtyping must preserve the bound quantity (§3.3.3). *)
      if b1.qty <> b2.qty then
        diagnostic span "function quantity mismatch in subtyping";
      sub_ty u span b2.ty b1.ty;
      let e2 = subst_row b2.var (CVar b1.var) e2 in
      let r2 = Core_term.subst b2.var (CVar b1.var) r2 in
      sub_eff u span e1 e2;
      sub_ty u span r1 r2
  | CTyCon (s1, l1, a1), CTyCon (s2, l2, a2) when Symbol.equal s1 s2 ->
      if List.length l1 <> List.length l2 || List.length a1 <> List.length a2 then
        diagnostic span "type constructor arity mismatch in subtyping";
      List.iter2 (fun x y -> Unify.unify_level u span x y) l1 l2;
      List.iteri
        (fun i (x, y) ->
          match variance_at u s1 i with
          | Positivity.Covariant -> sub_ty u span x y
          | Positivity.Contravariant -> sub_ty u span y x
          | Positivity.Invariant | Positivity.Irrelevant -> Unify.unify u span x y)
        (List.combine a1 a2)
  | CTupleTy a1, CTupleTy a2 ->
      if List.length a1 <> List.length a2 then diagnostic span "tuple arity mismatch";
      List.iter2 (sub_ty u span) a1 a2
  | CEffRow r1, CEffRow r2 -> sub_eff u span r1 r2
  | CSort (STrait l), CSort (SType m) -> Unify.level_le u span l m
  | CSort (SType l1), CSort (SType l2) -> Unify.level_le u span l1 l2
  | CSort (STrait l1), CSort (STrait l2) -> Unify.level_le u span l1 l2
  | CSort s1, CSort s2 when s1 = s2 -> ()
  (* Flexible or unrelated heads defer to unification, which performs the
     Miller/HKT spine solving. *)
  | _ -> Unify.unify u span actual expected

and subst_row var replacement (r : eff_row) =
  Unify.subst_row var replacement r

(* ------------------------------------------------------------------ *)
(* Effect rows                                                         *)
(* ------------------------------------------------------------------ *)

(* [sub_eff actual expected]: the four-branch substitution-safe judgement. *)
and sub_eff u span actual expected = Unify.sub_eff_row u span actual expected

(* Row equality (same effect constructors and operands, same tail). *)
let unify_eff u span a b = Unify.unify_eff_row u span a b

(* Sequential composition of computation rows. *)
let join u span a b = Unify.join_eff_row u span a b

(* End of a declaration group: remaining constraint-free row metas default to
   the empty closed row; value/type metas never default. *)
let default u = Unify.default_eff_rows u

(* Universe inequality and equality entry points. *)
let level_le u span a b = Unify.level_le u span a b
let level_eq u span a b = Unify.unify_level u span a b

(* ------------------------------------------------------------------ *)
(* Small helpers for the elaborator and sealed-trait checks            *)
(* ------------------------------------------------------------------ *)

let head_whnf u tm = Nbe.whnf (Unify.env u) (Unify.zonk u tm)

let is_function_type u tm =
  match head_whnf u tm with CPi _ -> true | _ -> false

(* Does [tm] contain a function type anywhere (after zonking)? *)
let contains_function_type u tm =
  let found = ref false in
  Unify.iter_tm
    (fun t ->
      match t with CPi _ -> found := true | _ -> ())
    tm;
  if !found then true
  else begin
    Unify.iter_tm
      (fun t ->
        match Nbe.whnf (Unify.env u) t with CPi _ -> found := true | _ -> ())
      tm;
    !found
  end

(* Is the effect row wholly concrete (no unsolved row tail)? *)
let is_closed_row u (r : eff_row) =
  match (Unify.zonk_row u r).eff_tail with
  | None -> true
  | Some v -> not (Unify.is_row_meta u v)

(* Flatten a surface effect list into one row: a row-typed item is spliced
   in (§3.3.1).  At most one open tail may remain, and it must be last. *)
let flatten_row u (items : tm list) : eff_row =
  let rec go acc = function
    | [] -> { eff_items = List.rev acc; eff_tail = None }
    | item :: rest -> (
        match Unify.zonk u item with
        | CEffRow r ->
            let r = Unify.zonk_row u r in
            let acc = List.rev_append r.eff_items acc in
            (match r.eff_tail with
             | None -> go acc rest
             | Some tail ->
                 if rest <> [] then
                   diagnostic Span.dummy
                     "an open effect row must be the last item of an effect row";
                 { eff_items = List.rev acc; eff_tail = Some tail })
        | t -> go (t :: acc) rest)
  in
  go [] items
