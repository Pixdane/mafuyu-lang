(* Layer 2 §3.1 / Layer 5: the module environment shared by the trusted base.

   [Core_env] is a persistent snapshot: every [add_module] produces a new value
   and nothing is ever mutated. Layers above it extend the environment by
   pushing modules; the trusted base resolves globals through it and never
   hardcodes a standard-library symbol. *)

module M = Symbol.Map

type t = {
  path : string list;
  defs : Core_ir.definition M.t;
  nominals : Core_ir.nominal M.t;
  ctors : (Core_ir.nominal * Core_ir.constructor) M.t;
  intrinsics : Symbol.t Intrinsic_id.Map.t;
  lang_items : Symbol.t Lang_item.Map.t;
  lang_hook : Lang_item.t -> Symbol.t option;
  on_unfold : Symbol.t -> unit;
}

let empty ?(lang = fun _ -> None) ?(on_unfold = fun _ -> ()) path =
  {
    path;
    defs = M.empty;
    nominals = M.empty;
    ctors = M.empty;
    intrinsics = Intrinsic_id.Map.empty;
    lang_items = Lang_item.Map.empty;
    lang_hook = lang;
    on_unfold;
  }

let path env = env.path

let find_def env sym = M.find_opt sym env.defs

let find_nominal env sym = M.find_opt sym env.nominals

let find_ctor env sym = M.find_opt sym env.ctors

let intrinsic (env : t) id : Symbol.t option = Intrinsic_id.Map.find_opt id env.intrinsics

let lang (env : t) item : Symbol.t option =
  match Lang_item.Map.find_opt item env.lang_items with
  | Some sym -> Some sym
  | None -> env.lang_hook item

(* Register a definition together with its intrinsic tag, if any. *)
let register_def (env : t) (d : Core_ir.definition) : t =
  let env = { env with defs = M.add d.def_sym d env.defs } in
  match d.def_intrinsic with
  | None -> env
  | Some id -> { env with intrinsics = Intrinsic_id.Map.add id d.def_sym env.intrinsics }

(* The `#[lang("...")]` attribute is not part of [Core_ir.definition]; the
   elaborator publishes the binding explicitly. *)
let add_lang (env : t) item sym : t =
  { env with lang_items = Lang_item.Map.add item sym env.lang_items }

let register_nominal env (n : Core_ir.nominal) =
  let env = { env with nominals = M.add n.nominal_sym n env.nominals } in
  match n.nominal_kind with
  | Core_ir.Enum ctors ->
      let ctors =
        List.fold_left
          (fun cs (c : Core_ir.constructor) -> M.add c.ctor_sym (n, c) cs)
          env.ctors ctors
      in
      { env with ctors }
  | Abstract | Struct _ | Trait _ | Effect _ -> env

let add_module env (m : Core_ir.modul) =
  let env = List.fold_left register_def env m.defs in
  List.fold_left register_nominal env m.nominals

let with_path env path = { env with path }

let note_unfold env sym = env.on_unfold sym

let is_marker_sym (env : t) (sym : Symbol.t) =
  match find_def env sym with
  | Some { def_intrinsic = Some id; _ } -> Intrinsic_id.is_marker_effect id
  | _ ->
      Intrinsic_id.Map.exists
        (fun id s -> Intrinsic_id.is_marker_effect id && Symbol.equal s sym)
        env.intrinsics

(* δ-visibility. §3.1 permits unfolding a transparent, pure, total definition
   that is not `pub opaque` and not `extern`. Core encodes those two negative
   cases structurally: `def_transparent = false` is a cross-module opaque
   definition, and an extern or other intrinsic has `def_intrinsic <> None`
   (and a hidden body). Purity is `-[]->`. Export visibility is already
   enforced by what reached the environment: a private definition of another
   module is never registered here.

   NbE-`comptime` fire-triangle separation: the definition body must also lie
   in the pure structured βδι subset, excluding handle/mask/perform and every
   control/local-state/trust-gate intrinsic. *)
let delta_eligible (_env : t) (d : Core_ir.definition) =
  let rec pure_arrows = function
    | Core_ir.CPi (_, eff, ret) -> Core_ir.is_empty_row eff && pure_arrows ret
    | _ -> true
  in
  let pure_body body =
    not
      (Core_term.fold
         (fun excluded tm ->
           excluded
           ||
           match tm with
           | Core_ir.CHandle _ | Core_ir.CMask _ | Core_ir.CPerform _ -> true
           | Core_ir.CIntrinsic (id, _, _) -> Intrinsic_id.is_fire_triangle_excluded id
           | _ -> false)
         false body)
  in
  d.def_transparent && Option.is_some d.def_body && Option.is_none d.def_intrinsic
  && Core_ir.is_empty_row d.def_eff && pure_arrows d.def_ty
  && match d.def_body with Some body -> pure_body body | None -> false
