(* OCaml 5 native backend verification: Core_ir -> Lower_anf -> VM and
   native OCaml 5 backend, with differential checks. *)

module Rt = Mafuyu_runtime
open Core_ir

(* ------------------------------------------------------------------ *)
(* Core_ir construction helpers                                        *)
(* ------------------------------------------------------------------ *)

let fake_pos =
  { Lexing.pos_fname = "native_backend_test.core"; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }

let span = Span.make fake_pos fake_pos

let key ?(ns = Symbol.Ns_local) name =
  Symbol.fresh ~module_path:[ "NativeTest" ] ~ns name

let sort n = SType (LConst n)
let any_sym = key ~ns:Symbol.Ns_def "Any"
let any_ty = CTyCon (any_sym, [], [])

let bind ?(qty = QOmega) ?(info = BExplicit) name ty =
  { var = key name; qty; info; ty }

let arrow arg ret = CPi (arg, empty_row, ret)

let nominal nominal_sym nominal_params nominal_kind =
  {
    nominal_sym;
    nominal_params;
    nominal_sort = sort 0;
    nominal_kind;
    nominal_opaque = false;
    nominal_span = span;
  }

let field name binder =
  {
    field_name = name;
    field_sym = None;
    field_binder = binder;
    field_default = None;
  }

let ctor ?(implicits = []) ?(args = []) sym ret =
  {
    ctor_sym = sym;
    ctor_implicits = implicits;
    ctor_args = args;
    ctor_record = None;
    ctor_ret = ret;
  }

let definition ?(intrinsic = None) ?(body = None) sym ty =
  {
    def_sym = sym;
    def_ty = ty;
    def_body = body;
    def_eff = empty_row;
    def_transparent = true;
    def_is_value = false;
    def_intrinsic = intrinsic;
    def_span = span;
  }

let runtime_def sym ty body = definition ~body:(Some body) sym ty

let module_of ?(nominals = []) defs =
  { module_path = [ "NativeTest" ]; defs; nominals }

(* ------------------------------------------------------------------ *)
(* Shared bootstrap environment                                        *)
(* ------------------------------------------------------------------ *)

let nat_sym = key ~ns:Symbol.Ns_def "Nat"
let nat_zero_sym = key ~ns:(Symbol.Ns_ctor nat_sym) "Zero"
let nat_succ_sym = key ~ns:(Symbol.Ns_ctor nat_sym) "Succ"
let nat_ty = CTyCon (nat_sym, [], [])

let intrinsic_params n =
  List.init n (fun i -> bind ("arg" ^ string_of_int i) any_ty)

let intrinsic_def id arity =
  let sym =
    Symbol.fresh ~module_path:[ "NativeTest"; "Intrinsics" ] ~ns:Symbol.Ns_def
      ("I_" ^ Intrinsic_id.to_string id)
  in
  let ty =
    List.fold_right
      (fun b acc -> CPi (b, empty_row, acc))
      (intrinsic_params arity) any_ty
  in
  definition ~intrinsic:(Some id) sym ty

let intrinsic_table =
  [
    (Intrinsic_id.Local_run, 1);
    (Intrinsic_id.Scope_run, 1);
    (Intrinsic_id.Scope_on_exit, 2);
    (Intrinsic_id.Scope_on_abort, 2);
    (Intrinsic_id.Scope_uncancelable, 1);
    (Intrinsic_id.Scope_adopt, 2);
    (Intrinsic_id.Cont_try_resume_cps, 4);
    (Intrinsic_id.Cell_new, 1);
    (Intrinsic_id.Cell_get, 1);
    (Intrinsic_id.Cell_set, 2);
    (Intrinsic_id.Ref_new, 1);
    (Intrinsic_id.Ref_get, 1);
    (Intrinsic_id.Ref_set, 2);
    (Intrinsic_id.Unsafe_pure, 1);
    (Intrinsic_id.Unsafe_io, 1);
    (Intrinsic_id.Debug_todo, 1);
    (Intrinsic_id.Nat_add, 2);
    (Intrinsic_id.Nat_sub_sat, 2);
    (Intrinsic_id.Nat_mul, 2);
    (Intrinsic_id.Nat_eq, 2);
    (Intrinsic_id.Nat_lt, 2);
    (Intrinsic_id.Nat_le, 2);
    (Intrinsic_id.Nat_show, 1);
    (Intrinsic_id.Int_add_wrap, 2);
    (Intrinsic_id.Int_sub_wrap, 2);
    (Intrinsic_id.Int_mul_wrap, 2);
    (Intrinsic_id.Int_neg_wrap, 1);
    (Intrinsic_id.Int_eq, 2);
    (Intrinsic_id.Int_lt, 2);
    (Intrinsic_id.Int_le, 2);
    (Intrinsic_id.Int_show, 1);
    (Intrinsic_id.Str_concat, 2);
    (Intrinsic_id.Str_eq, 2);
    (Intrinsic_id.Thread_spawn, 1);
    (Intrinsic_id.Thread_join, 1);
    (Intrinsic_id.Thread_chan_bounded, 1);
    (Intrinsic_id.Thread_chan_send, 2);
    (Intrinsic_id.Thread_chan_recv, 2);
    (Intrinsic_id.Async_run_test, 1);
    (Intrinsic_id.Async_both, 2);
    (Intrinsic_id.Async_all, 1);
    (Intrinsic_id.Async_race, 2);
    (Intrinsic_id.Async_spawn, 2);
    (Intrinsic_id.Async_spawn_daemon, 2);
    (Intrinsic_id.Async_task_await, 2);
    (Intrinsic_id.Async_task_poll, 2);
    (Intrinsic_id.Async_task_cancel, 2);
    (Intrinsic_id.Async_mutex_new, 1);
    (Intrinsic_id.Async_mutex_with_lock, 2);
    (Intrinsic_id.Async_queue_bounded, 1);
    (Intrinsic_id.Async_queue_push, 2);
    (Intrinsic_id.Async_queue_pop, 2);
    (Intrinsic_id.Async_promise_new, 1);
    (Intrinsic_id.Async_promise_fulfill, 2);
    (Intrinsic_id.Async_promise_await, 2);
  ]

let base_env =
  let lang = function
    | Lang_item.Nat_type -> Some nat_sym
    | Lang_item.Nat_zero -> Some nat_zero_sym
    | Lang_item.Nat_succ -> Some nat_succ_sym
    | _ -> None
  in
  let intr_mod =
    module_of
      (List.map (fun (id, arity) -> intrinsic_def id arity) intrinsic_table)
  in
  let env = Core_env.add_module (Core_env.empty ~lang [ "NativeTest" ]) intr_mod in
  env
  |> fun e -> Core_env.add_lang e Lang_item.Nat_type nat_sym
  |> fun e -> Core_env.add_lang e Lang_item.Nat_zero nat_zero_sym
  |> fun e -> Core_env.add_lang e Lang_item.Nat_succ nat_succ_sym

let lower_test_module m =
  let env = Core_env.add_module base_env m in
  let anf = Lower_anf.lower_module env m in
  (env, anf)

(* ------------------------------------------------------------------ *)
(* Term builders                                                       *)
(* ------------------------------------------------------------------ *)

let int_lit i = CLit (Literal.LInt (Int64.of_int i))
let nat_lit z = CLit (Literal.LNat z)
let str_lit s = CLit (Literal.LString s)
let unit_lit = CLit Literal.LUnit

let app f a = CApp (f, QOmega, a)
let apps f args = List.fold_left (fun acc a -> app acc a) f args
let gcall sym args = apps (CGlobal (sym, [])) args
let intr id args = CIntrinsic (id, [], args)

let iadd a b = intr Intrinsic_id.Int_add_wrap [ a; b ]
let isub a b = intr Intrinsic_id.Int_sub_wrap [ a; b ]
let imul a b = intr Intrinsic_id.Int_mul_wrap [ a; b ]
let ineg a = intr Intrinsic_id.Int_neg_wrap [ a ]
let ieq a b = intr Intrinsic_id.Int_eq [ a; b ]
let ilt a b = intr Intrinsic_id.Int_lt [ a; b ]
let ile a b = intr Intrinsic_id.Int_le [ a; b ]
let ishow a = intr Intrinsic_id.Int_show [ a ]

let nadd a b = intr Intrinsic_id.Nat_add [ a; b ]
let nsub a b = intr Intrinsic_id.Nat_sub_sat [ a; b ]
let nmul a b = intr Intrinsic_id.Nat_mul [ a; b ]
let neq a b = intr Intrinsic_id.Nat_eq [ a; b ]
let nlt a b = intr Intrinsic_id.Nat_lt [ a; b ]
let nle a b = intr Intrinsic_id.Nat_le [ a; b ]
let nshow a = intr Intrinsic_id.Nat_show [ a ]

let sconcat a b = intr Intrinsic_id.Str_concat [ a; b ]

let concat_all = function
  | [] -> str_lit ""
  | x :: rest -> List.fold_left sconcat x rest

let if_bool cond then_e else_e =
  CMatchLit
    {
      scrut = cond;
      ty = any_ty;
      cases = [ (Literal.LBool true, then_e) ];
      default = else_e;
    }

let let_b ?(qty = QOmega) v rhs body =
  CLet { var = v; qty; ty = any_ty; rhs; body }

let def_fn ?(params = []) name body =
  let sym = key ~ns:Symbol.Ns_def name in
  let ty = List.fold_right arrow params any_ty in
  let lam = List.fold_right (fun p acc -> CLam (p, acc)) params body in
  (sym, runtime_def sym ty lam)

let def_named ?(params = []) sym body =
  let ty = List.fold_right arrow params any_ty in
  let lam = List.fold_right (fun p acc -> CLam (p, acc)) params body in
  runtime_def sym ty lam

(* ------------------------------------------------------------------ *)
(* VM vs native output rendering                                       *)
(* ------------------------------------------------------------------ *)

(* Mirrors the generated native program's [mf_show] exactly. *)
let rec show_obj depth (v : Obj.t) : string =
  if depth <= 0 then "..."
  else if Obj.is_int v then string_of_int (Obj.obj v : int)
  else if Obj.is_block v then
    let tag = Obj.tag v in
    if tag = Obj.string_tag then Printf.sprintf "%S" (Obj.obj v : string)
    else if tag = Obj.double_tag then Float.to_string (Obj.obj v : float)
    else if tag = 0 then
      let n = Obj.size v in
      let rec fields i acc =
        if i >= n then List.rev acc
        else
          fields (i + 1) (show_obj (depth - 1) (Obj.field v i) :: acc)
      in
      Printf.sprintf "[|%s|]" (String.concat "; " (fields 0 []))
    else "<value>"
  else "<value>"

let strip_final_newline s =
  let n = String.length s in
  if n > 0 && s.[n - 1] = '\n' then String.sub s 0 (n - 1) else s

let lower_and_diff ?expected ~(entry : Symbol.t) (m : Core_ir.modul) :
    Anf_ir.modul =
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let vm_value = Vm_eval.eval_fun vm entry [| Obj.repr () |] in
  let vm_out = show_obj 8 vm_value in
  let native_out =
    match Build_driver.compile_and_run ~entry_sym:entry [ anf ] with
    | Ok out -> strip_final_newline out
    | Error message ->
        Alcotest.failf "native build failed for %s:\n%s"
          (Symbol.qualified entry) message
  in
  Alcotest.(check string)
    (Printf.sprintf "VM and native outputs agree for %s"
       (Symbol.qualified entry))
    vm_out native_out;
  (match expected with
  | None -> ()
  | Some expected ->
      Alcotest.(check string)
        (Printf.sprintf "expected output for %s" (Symbol.qualified entry))
        expected vm_out);
  anf

(* ------------------------------------------------------------------ *)
(* 1. Representations: tuples, structs, Unboxed_single, enums, closures, recursion *)
(* ------------------------------------------------------------------ *)

let test_representations () =
  let pair_sym = key ~ns:Symbol.Ns_def "Pair2" in
  let x_f = bind "x" any_ty in
  let y_f = bind "y" any_ty in
  let pair_nom =
    nominal pair_sym []
      (Struct [ field "x" x_f; field "y" y_f ])
  in
  let wrap_sym = key ~ns:Symbol.Ns_def "Wrap1" in
  let v_f = bind "v" any_ty in
  let wrap_nom = nominal wrap_sym [] (Struct [ field "v" v_f ]) in
  let shape_sym = key ~ns:Symbol.Ns_def "Shape" in
  let shape_ty = CTyCon (shape_sym, [], []) in
  let point_sym = key ~ns:(Symbol.Ns_ctor shape_sym) "Point" in
  let circle_sym = key ~ns:(Symbol.Ns_ctor shape_sym) "Circle" in
  let rect_sym = key ~ns:(Symbol.Ns_ctor shape_sym) "Rect" in
  let r_b = bind "r" any_ty in
  let w_b = bind "w" any_ty in
  let h_b = bind "h" any_ty in
  let shape_nom =
    nominal shape_sym []
      (Enum
         [
           ctor point_sym shape_ty;
           ctor ~args:[ r_b ] circle_sym shape_ty;
           ctor ~args:[ w_b; h_b ] rect_sym shape_ty;
         ])
  in
  let pa = bind "a" any_ty in
  let pb = bind "b" any_ty in
  let pair_make_sym, pair_make_def =
    def_fn "pair_make" ~params:[ pa; pb ]
      (CStruct (pair_sym, [], [ CVar pa.var; CVar pb.var ]))
  in
  let pv = bind "p" any_ty in
  let pair_sum_sym, pair_sum_def =
    def_fn "pair_sum" ~params:[ pv ]
      (iadd
         (CProj { target = CVar pv.var; struct_sym = pair_sym; field_idx = 0 })
         (CProj { target = CVar pv.var; struct_sym = pair_sym; field_idx = 1 }))
  in
  let va = bind "a" any_ty in
  let wrap_make_sym, wrap_make_def =
    def_fn "wrap_make" ~params:[ va ]
      (CStruct (wrap_sym, [], [ CVar va.var ]))
  in
  let wv = bind "w" any_ty in
  let wrap_get_sym, wrap_get_def =
    def_fn "wrap_get" ~params:[ wv ]
      (CProj { target = CVar wv.var; struct_sym = wrap_sym; field_idx = 0 })
  in
  let sv = bind "s" any_ty in
  let r_pat = bind "cr" any_ty in
  let w_pat = bind "cw" any_ty in
  let h_pat = bind "ch" any_ty in
  let shape_area_sym, shape_area_def =
    def_fn "shape_area" ~params:[ sv ]
      (CMatch
         {
           scrut = CVar sv.var;
           scrut_ty = shape_ty;
           motive = any_ty;
           branches =
             [
               { ctor_sym = point_sym; bound_vars = []; rhs = int_lit 0 };
               {
                 ctor_sym = circle_sym;
                 bound_vars = [ (r_pat.var, QOmega, any_ty) ];
                 rhs = imul (imul (CVar r_pat.var) (CVar r_pat.var)) (int_lit 3);
               };
               {
                 ctor_sym = rect_sym;
                 bound_vars =
                   [ (w_pat.var, QOmega, any_ty); (h_pat.var, QOmega, any_ty) ];
                 rhs = imul (CVar w_pat.var) (CVar h_pat.var);
               };
             ];
           impossible_ctors = [];
         })
  in
  let ta = bind "a" any_ty in
  let tb = bind "b" any_ty in
  let tup = key "tup" in
  let proj0 = key "p0" in
  let proj1 = key "p1" in
  let tuple_demo_sym, tuple_demo_def =
    def_fn "tuple_demo" ~params:[ ta; tb ]
      (let_b tup (CTuple [ CVar ta.var; CVar tb.var ])
         (let_b proj0 (CTupleProj (CVar tup, 0))
            (let_b proj1 (CTupleProj (CVar tup, 1))
               (iadd (imul (CVar proj0) (int_lit 10)) (CVar proj1)))))
  in
  let off = bind "off" any_ty in
  let xarg = bind "x" any_ty in
  let make_adder_sym, make_adder_def =
    def_fn "make_adder" ~params:[ off ]
      (CLam (xarg, iadd (CVar off.var) (CVar xarg.var)))
  in
  let ux = bind "x" any_ty in
  let uy = bind "y" any_ty in
  let fvar = key "f" in
  let adder_use_sym, adder_use_def =
    def_fn "adder_use" ~params:[ ux; uy ]
      (let_b fvar (gcall make_adder_sym [ CVar ux.var ])
         (app (CVar fvar) (CVar uy.var)))
  in
  let nvar = bind "n" any_ty in
  let pred = bind "p" any_ty in
  let sum_sym = key ~ns:Symbol.Ns_def "nat_sum" in
  let sum_def =
    def_named ~params:[ nvar ] sum_sym
      (CMatch
         {
           scrut = CVar nvar.var;
           scrut_ty = nat_ty;
           motive = any_ty;
           branches =
             [
               { ctor_sym = nat_zero_sym; bound_vars = []; rhs = nat_lit Z.zero };
               {
                 ctor_sym = nat_succ_sym;
                 bound_vars = [ (pred.var, QOmega, nat_ty) ];
                 rhs =
                   nadd (CVar nvar.var)
                     (gcall sum_sym [ CVar pred.var ]);
               };
             ];
           impossible_ctors = [];
         })
  in
  let fib_sym = key ~ns:Symbol.Ns_def "fib_int" in
  let fn = bind "n" any_ty in
  let fib_def =
    def_named ~params:[ fn ] fib_sym
      (if_bool
         (ile (CVar fn.var) (int_lit 1))
         (CVar fn.var)
         (iadd
            (gcall fib_sym [ isub (CVar fn.var) (int_lit 1) ])
            (gcall fib_sym [ isub (CVar fn.var) (int_lit 2) ])))
  in
  let u = bind "u" any_ty in
  let entry_sym, entry_def =
    def_fn "entries" ~params:[ u ]
      (CTuple
         [
           gcall pair_sum_sym
             [ gcall pair_make_sym [ int_lit 4; int_lit 5 ] ];
           gcall wrap_get_sym
             [ gcall wrap_make_sym [ int_lit 42 ] ];
           gcall shape_area_sym [ CDataCon (point_sym, [], []) ];
           gcall shape_area_sym
             [ CDataCon (circle_sym, [], [ int_lit 3 ]) ];
           gcall shape_area_sym
             [ CDataCon (rect_sym, [], [ int_lit 4; int_lit 5 ]) ];
           gcall tuple_demo_sym [ int_lit 3; int_lit 7 ];
           gcall adder_use_sym [ int_lit 10; int_lit 5 ];
           nshow (gcall sum_sym [ nat_lit (Z.of_int 6) ]);
           gcall fib_sym [ int_lit 10 ];
         ])
  in
  let m =
    module_of
      ~nominals:[ pair_nom; wrap_nom; shape_nom ]
      [
        pair_make_def;
        pair_sum_def;
        wrap_make_def;
        wrap_get_def;
        shape_area_def;
        tuple_demo_def;
        make_adder_def;
        adder_use_def;
        sum_def;
        fib_def;
        entry_def;
      ]
  in
  let anf =
    lower_and_diff
      ~expected:"[|9; 42; 0; 27; 20; 37; 15; \"21\"; 55|]"
      ~entry:entry_sym m
  in
  (match Anf_ir.layout_of anf wrap_sym with
  | Some Anf_ir.Unboxed_single -> ()
  | Some _ -> Alcotest.fail "Wrap1 layout is not Unboxed_single"
  | None -> Alcotest.fail "Wrap1 layout was not published");
  (match Anf_ir.layout_of anf pair_sym with
  | Some (Anf_ir.Boxed_struct _) -> ()
  | Some _ -> Alcotest.fail "Pair2 layout is not Boxed_struct"
  | None -> Alcotest.fail "Pair2 layout was not published");
  (match Anf_ir.layout_of anf shape_sym with
  | Some (Anf_ir.Boxed_enum _) -> ()
  | Some _ -> Alcotest.fail "Shape layout is not Boxed_enum"
  | None -> Alcotest.fail "Shape layout was not published")
;;

let rec anf_expr_has_intrinsic pred (e : Anf_ir.anf_expr) : bool =
  match e with
  | Anf_ir.AReturn _ | Anf_ir.AJump _ -> false
  | Anf_ir.ALet (_, c, rest) ->
      anf_comp_has_intrinsic pred c || anf_expr_has_intrinsic pred rest
  | Anf_ir.AJoin { join_body; rest; _ } ->
      anf_expr_has_intrinsic pred join_body
      || anf_expr_has_intrinsic pred rest
  | Anf_ir.ASwitch { cases; default; _ } ->
      List.exists (fun (_, b) -> anf_expr_has_intrinsic pred b) cases
      || Option.fold ~none:false ~some:(anf_expr_has_intrinsic pred) default
  | Anf_ir.ASwitchNat { zero_case; succ_case; _ } ->
      anf_expr_has_intrinsic pred zero_case
      || anf_expr_has_intrinsic pred succ_case
  | Anf_ir.ASwitchLit { cases; default; _ } ->
      List.exists (fun (_, b) -> anf_expr_has_intrinsic pred b) cases
      || Option.fold ~none:false ~some:(anf_expr_has_intrinsic pred) default

and anf_comp_has_intrinsic pred (c : Anf_ir.anf_comp) : bool =
  match c with
  | Anf_ir.CIntrinsic (id, _) -> pred id
  | Anf_ir.CHandle b ->
      anf_expr_has_intrinsic pred b.body_expr
      || anf_expr_has_intrinsic pred b.ret_expr
      || List.exists
           (fun (h : Anf_ir.anf_eff_handler) ->
             List.exists
               (fun (op : Anf_ir.anf_handler_op) ->
                 anf_expr_has_intrinsic pred op.op_body)
               h.ops)
           b.handlers
  | _ -> false

let anf_contains_intrinsic pred anf =
  List.exists
    (fun (d : Anf_ir.anf_fun_decl) -> anf_expr_has_intrinsic pred d.body)
    anf.Anf_ir.funs

(* ------------------------------------------------------------------ *)
(* 2. Four-tier CHandle and positional CMask differential tests       *)
(* ------------------------------------------------------------------ *)

let test_handle_tiers_and_mask () =
  let tail_eff = key ~ns:Symbol.Ns_def "TailEff" in
  let abort_eff = key ~ns:Symbol.Ns_def "AbortEff" in
  let ctl_eff = key ~ns:Symbol.Ns_def "CtlEff" in
  let susp_eff = key ~ns:Symbol.Ns_def "SuspEff" in
  let yield_eff = key ~ns:Symbol.Ns_def "YieldEff" in

  let tier1_sym, tier1_def =
    let u = bind "u" any_ty in
    let x = bind "x" any_ty in
    let k = key "k1" in
    let rv = key "ret1" in
    let handler =
      {
        tier = HTier_tail_ops;
        eff_sym = tail_eff;
        eff_args = [];
        ops =
          [
            {
              op_idx = 0;
              params = [ (x.var, any_ty) ];
              k_mode = KTail (k, any_ty);
              body = app (CVar k) (imul (CVar x.var) (int_lit 2));
            };
          ];
      }
    in
    def_fn "tier1" ~params:[ u ]
      (CHandle
         {
           handlers = [ handler ];
           body =
             CPerform
               {
                 eff_sym = tail_eff;
                 eff_args = [];
                 op_idx = 0;
                 args = [ int_lit 21 ];
               };
           body_ty = any_ty;
           ans_ty = any_ty;
           ret_var = rv;
           ret_body = iadd (CVar rv) (int_lit 100);
         })
  in

  let tier2_sym, tier2_def =
    let u = bind "u" any_ty in
    let x = bind "x" any_ty in
    let rv = key "ret2" in
    let handler =
      {
        tier = HTier_abort;
        eff_sym = abort_eff;
        eff_args = [];
        ops =
          [
            {
              op_idx = 0;
              params = [ (x.var, any_ty) ];
              k_mode = KUnused;
              body = imul (CVar x.var) (int_lit 2);
            };
          ];
      }
    in
    def_fn "tier2" ~params:[ u ]
      (CHandle
         {
           handlers = [ handler ];
           body =
             CPerform
               {
                 eff_sym = abort_eff;
                 eff_args = [];
                 op_idx = 0;
                 args = [ int_lit 42 ];
               };
           body_ty = any_ty;
           ans_ty = any_ty;
           ret_var = rv;
           ret_body = iadd (CVar rv) (int_lit 100);
         })
  in

  let tier3_sym, tier3_def =
    let u = bind "u" any_ty in
    let x = bind "x" any_ty in
    let k = key "k3" in
    let rv = key "ret3" in
    let perf = key "perf" in
    let handler =
      {
        tier = HTier_ctl_scoped;
        eff_sym = ctl_eff;
        eff_args = [];
        ops =
          [
            {
              op_idx = 0;
              params = [ (x.var, any_ty) ];
              k_mode = KScoped (k, any_ty);
              body = app (CVar k) (imul (CVar x.var) (int_lit 2));
            };
          ];
      }
    in
    def_fn "tier3" ~params:[ u ]
      (CHandle
         {
           handlers = [ handler ];
           body =
             let_b perf
               (CPerform
                  {
                    eff_sym = ctl_eff;
                    eff_args = [];
                    op_idx = 0;
                    args = [ int_lit 7 ];
                  })
               (iadd (CVar perf) (int_lit 10));
           body_ty = any_ty;
           ans_ty = any_ty;
           ret_var = rv;
           ret_body = iadd (CVar rv) (int_lit 1);
         })
  in

  let tier4_sym, tier4_def =
    let u_sc = bind "u4" any_ty in
    let sc = bind "sc" any_ty in
    let kraw = key "kraw" in
    let rv = key "ret4" in
    let cont = key "cont" in
    let first = key "first" in
    let second = key "second" in
    let r_body = key "rbody" in
    let some_p = bind "somep" any_ty in
    let none_value = int_lit (-1) in
    let some_cb = CLam (some_p, CVar some_p.var) in
    let try_resume v =
      CIntrinsic
        ( Intrinsic_id.Cont_try_resume_cps,
          [],
          [ none_value; some_cb; CVar cont; v ] )
    in
    let handler =
      {
        tier = HTier_ctl_detached;
        eff_sym = susp_eff;
        eff_args = [];
        ops =
          [
            {
              op_idx = 0;
              params = [];
              k_mode = KDetached (kraw, any_ty);
              body =
                let_b cont
                  (intr Intrinsic_id.Scope_adopt [ CVar sc.var; CVar kraw ])
                  (let_b first
                     (try_resume (int_lit 7))
                     (let_b second
                        (try_resume (int_lit 8))
                        (CTuple [ CVar first; CVar second ])));
            };
          ];
      }
    in
    let handle_body =
      let_b r_body
        (CPerform
           {
             eff_sym = susp_eff;
             eff_args = [];
             op_idx = 0;
             args = [];
           })
        (iadd (CVar r_body) (int_lit 100))
    in
    def_fn "tier4" ~params:[ u_sc ]
      (CIntrinsic
         ( Intrinsic_id.Scope_run,
           [],
           [
             CLam
               ( sc,
                 CHandle
                   {
                     handlers = [ handler ];
                     body = handle_body;
                     body_ty = any_ty;
                     ans_ty = any_ty;
                     ret_var = rv;
                     ret_body = CVar rv;
                   } );
           ] ))
  in

  let mask_sym, mask_def =
    let u = bind "u" any_ty in
    let make_mask skip =
      let ub = bind "um" any_ty in
      CMask
        {
          skip;
          eff_sym = yield_eff;
          eff_args = [];
          body =
            CLam
              ( ub,
                CPerform
                  {
                    eff_sym = yield_eff;
                    eff_args = [];
                    op_idx = 0;
                    args = [];
                  } );
        }
    in
    let make_yield_handler label =
      let k = key ("ky_" ^ label) in
      {
        tier = HTier_tail_ops;
        eff_sym = yield_eff;
        eff_args = [];
        ops =
          [
            {
              op_idx = 0;
              params = [];
              k_mode = KTail (k, any_ty);
              body = app (CVar k) (str_lit label);
            };
          ];
      }
    in
    let rv_inner = key "ret_inner" in
    let inner_handle =
      CHandle
        {
          handlers = [ make_yield_handler "a" ];
          body = CTuple [ make_mask 0; make_mask 1 ];
          body_ty = any_ty;
          ans_ty = any_ty;
          ret_var = rv_inner;
          ret_body = CVar rv_inner;
        }
    in
    let rv_outer = key "ret_outer" in
    let outer_handle =
      CHandle
        {
          handlers = [ make_yield_handler "b" ];
          body = inner_handle;
          body_ty = any_ty;
          ans_ty = any_ty;
          ret_var = rv_outer;
          ret_body = CVar rv_outer;
        }
    in
    def_fn "mask_demo" ~params:[ u ] outer_handle
  in

  let u = bind "u" any_ty in
  let entry_sym, entry_def =
    def_fn "effect_entry" ~params:[ u ]
      (CTuple
         [
           gcall tier1_sym [ unit_lit ];
           gcall tier2_sym [ unit_lit ];
           gcall tier3_sym [ unit_lit ];
           gcall tier4_sym [ unit_lit ];
           gcall mask_sym [ unit_lit ];
         ])
  in
  let m =
    module_of
      [
        tier1_def;
        tier2_def;
        tier3_def;
        tier4_def;
        mask_def;
        entry_def;
      ]
  in
  let anf =
    lower_and_diff
      ~expected:"[|142; 84; 25; [|107; -1|]; [|\"b\"; \"a\"|]|]"
      ~entry:entry_sym m
  in
  ignore anf
;;

(* ------------------------------------------------------------------ *)
(* 3. Local.run + Cell and Scope.run LIFO differential tests          *)
(* ------------------------------------------------------------------ *)

let test_local_cell_and_scope () =
  let local_sym, local_def =
    let u = bind "u" any_ty in
    let ub = bind "ub" any_ty in
    let cell = key "cell" in
    let old = key "old" in
    let body =
      let_b cell (intr Intrinsic_id.Cell_new [ int_lit 10 ])
        (let_b old (intr Intrinsic_id.Cell_get [ CVar cell ])
           (let_b (key "setres")
              (intr Intrinsic_id.Cell_set
                 [ CVar cell; iadd (CVar old) (int_lit 5) ])
              (intr Intrinsic_id.Cell_get [ CVar cell ])))
    in
    def_fn "local_cell" ~params:[ u ]
      (CIntrinsic
         ( Intrinsic_id.Local_run,
           [],
           [ CLam (ub, body) ] ))
  in

  let scope_sym, scope_def =
    let u = bind "u" any_ty in
    let log = key "log" in
    let mk_append marker =
      let ub = bind "uapp" any_ty in
      let cur = key "cur" in
      CLam
        ( ub,
          let_b cur (intr Intrinsic_id.Cell_get [ CVar log ])
            (let_b (key "setres")
               (intr Intrinsic_id.Cell_set
                  [ CVar log; sconcat (CVar cur) (str_lit marker) ])
               unit_lit) )
    in
    let mk_scope_cleanup marker =
      let ub = bind "ucl" any_ty in
      CLam (ub, app (mk_append marker) unit_lit)
    in
    let sc_norm = bind "sc_norm" any_ty in
    let normal_scope_body =
      let_b (key "r1")
        (intr Intrinsic_id.Scope_on_exit
           [ CVar sc_norm.var; mk_scope_cleanup "1" ])
        (let_b (key "r2")
           (intr Intrinsic_id.Scope_on_abort
              [ CVar sc_norm.var; mk_scope_cleanup "2" ])
           (let_b (key "r3")
              (intr Intrinsic_id.Scope_on_exit
                 [ CVar sc_norm.var; mk_scope_cleanup "3" ])
              unit_lit))
    in
    let normal_run =
      CIntrinsic
        ( Intrinsic_id.Scope_run,
          [],
          [ CLam (sc_norm, normal_scope_body) ] )
    in
    let after_normal = key "after_normal" in

    let fail_eff = key ~ns:Symbol.Ns_def "ScopeFail" in
    let fail_handler =
      {
        tier = HTier_abort;
        eff_sym = fail_eff;
        eff_args = [];
        ops =
          [
            {
              op_idx = 0;
              params = [];
              k_mode = KUnused;
              body = unit_lit;
            };
          ];
      }
    in
    let sc_abort = bind "sc_abort" any_ty in
    let abort_scope_body =
      let_b (key "a1")
        (intr Intrinsic_id.Scope_on_exit
           [ CVar sc_abort.var; mk_scope_cleanup "1" ])
        (let_b (key "a2")
           (intr Intrinsic_id.Scope_on_abort
              [ CVar sc_abort.var; mk_scope_cleanup "2" ])
           (let_b (key "a3")
              (intr Intrinsic_id.Scope_on_exit
                 [ CVar sc_abort.var; mk_scope_cleanup "3" ])
              (CPerform
                 {
                   eff_sym = fail_eff;
                   eff_args = [];
                   op_idx = 0;
                   args = [];
                 })))
    in
    let abort_run =
      CIntrinsic
        ( Intrinsic_id.Scope_run,
          [],
          [ CLam (sc_abort, abort_scope_body) ] )
    in
    let abort_rv = key "abort_rv" in
    let handled_abort =
      CHandle
        {
          handlers = [ fail_handler ];
          body = abort_run;
          body_ty = any_ty;
          ans_ty = any_ty;
          ret_var = abort_rv;
          ret_body = CVar abort_rv;
        }
    in
    let after_abort = key "after_abort" in
    let body =
      let_b log (intr Intrinsic_id.Cell_new [ str_lit "" ])
        (let_b (key "normres") normal_run
           (let_b after_normal
              (intr Intrinsic_id.Cell_get [ CVar log ])
              (let_b (key "reset")
                 (intr Intrinsic_id.Cell_set [ CVar log; str_lit "" ])
                 (let_b (key "abres") handled_abort
                    (let_b after_abort
                       (intr Intrinsic_id.Cell_get [ CVar log ])
                       (CTuple [ CVar after_normal; CVar after_abort ]))))))
    in
    def_fn "scope_lifo" ~params:[ u ] body
  in

  let u = bind "u" any_ty in
  let entry_sym, entry_def =
    def_fn "scope_entry" ~params:[ u ]
      (CTuple
         [
           gcall local_sym [ unit_lit ];
           gcall scope_sym [ unit_lit ];
         ])
  in
  let m = module_of [ local_def; scope_def; entry_def ] in
  let anf =
    lower_and_diff
      ~expected:"[|15; [|\"31\"; \"321\"|]|]"
      ~entry:entry_sym m
  in
  Alcotest.(check bool)
    "Local.run is erased before Anf_ir" false
    (anf_contains_intrinsic
       (fun id -> id = Intrinsic_id.Local_run)
       anf)
;;

(* ------------------------------------------------------------------ *)
(* 4. Unsafe.pure / Unsafe.io zero-overhead erasure                    *)
(* ------------------------------------------------------------------ *)

let test_unsafe_erasure () =
  let u = bind "u" any_ty in
  let th = bind "th" any_ty in
  let pure_sym, pure_def =
    def_fn "unsafe_pure" ~params:[ u ]
      (intr Intrinsic_id.Unsafe_pure
         [ CLam (th, iadd (int_lit 20) (int_lit 22)) ])
  in
  let th2 = bind "th2" any_ty in
  let io_sym, io_def =
    def_fn "unsafe_io" ~params:[ u ]
      (intr Intrinsic_id.Unsafe_io
         [ CLam (th2, imul (int_lit 6) (int_lit 7)) ])
  in
  let cell = key "cell" in
  let old = key "old" in
  let th3 = bind "th3" any_ty in
  let res = key "res" in
  let effectful_sym, effectful_def =
    def_fn "unsafe_once" ~params:[ u ]
      (let_b cell (intr Intrinsic_id.Cell_new [ int_lit 0 ])
         (let_b res
            (intr Intrinsic_id.Unsafe_pure
               [
                 CLam
                   ( th3,
                     let_b old (intr Intrinsic_id.Cell_get [ CVar cell ])
                       (let_b (key "inc")
                          (intr Intrinsic_id.Cell_set
                             [ CVar cell; iadd (CVar old) (int_lit 1) ])
                          (iadd (int_lit 40) (int_lit 2))) );
               ])
            (CTuple
               [
                 CVar res;
                 intr Intrinsic_id.Cell_get [ CVar cell ];
               ])))
  in
  let u2 = bind "u2" any_ty in
  let entry_sym, entry_def =
    def_fn "unsafe_entry" ~params:[ u2 ]
      (CTuple
         [
           gcall pure_sym [ unit_lit ];
           gcall io_sym [ unit_lit ];
           gcall effectful_sym [ unit_lit ];
         ])
  in
  let m =
    module_of
      [ pure_def; io_def; effectful_def; entry_def ]
  in
  let anf =
    lower_and_diff
      ~expected:"[|42; 42; [|42; 1|]|]"
      ~entry:entry_sym m
  in
  Alcotest.(check bool)
    "Unsafe_pure / Unsafe_io are erased before Anf_ir" false
    (anf_contains_intrinsic
       (function
         | Intrinsic_id.Unsafe_pure | Intrinsic_id.Unsafe_io -> true
         | _ -> false)
       anf)
;;

(* ------------------------------------------------------------------ *)
(* 5. Multi-Domain Thread-per-Core Async                               *)
(* ------------------------------------------------------------------ *)

let test_thread_domain_async () =
  let size_hint = bind "u_hint" any_ty in
  let thunk_a = bind "ua" any_ty in
  let thunk_b = bind "ub" any_ty in
  let ra = bind "ra" any_ty in
  let rb = bind "rb" any_ty in
  let async_work_sym =
    key ~ns:Symbol.Ns_def "async_work"
  in
  let async_work_def =
    let pair_var = key "pair" in
    let race_var = key "race" in
    let a_proj = key "ap" in
    let b_proj = key "bp" in
    let run_thunk = bind "run_thunk" any_ty in
    def_named ~params:[ size_hint ] async_work_sym
      (intr Intrinsic_id.Async_run_test
         [
           CLam
             ( run_thunk,
               let_b pair_var
                 (intr Intrinsic_id.Async_both
                    [
                      CLam (thunk_a, iadd (int_lit 10) (int_lit 20));
                      CLam (thunk_b, imul (int_lit 6) (int_lit 7));
                    ])
                 (let_b a_proj (CTupleProj (CVar pair_var, 0))
                    (let_b b_proj (CTupleProj (CVar pair_var, 1))
                       (let_b race_var
                          (intr Intrinsic_id.Async_race
                             [
                               CLam (ra, int_lit 7);
                               CLam (rb, int_lit 9);
                             ])
                          (iadd
                             (iadd (CVar a_proj) (CVar b_proj))
                             (CVar race_var))))) );
         ])
  in
  let u3 = bind "u3" any_ty in
  let ch = key "ch" in
  let dom = key "dom" in
  let from_ch = key "from_ch" in
  let joined = key "joined" in
  let child_unit = bind "cu" any_ty in
  let r_child = key "r_child" in
  let child_thunk =
    CLam
      ( child_unit,
        let_b r_child
          (gcall async_work_sym [ unit_lit ])
          (let_b (key "sent")
             (intr Intrinsic_id.Thread_chan_send
                [ CVar ch; CVar r_child ])
             (CVar r_child)) )
  in
  let entry_sym, entry_def =
    def_fn "thread_entry" ~params:[ u3 ]
      (let_b ch
         (intr Intrinsic_id.Thread_chan_bounded [ nat_lit (Z.of_int 1) ])
         (let_b dom
            (intr Intrinsic_id.Thread_spawn [ child_thunk ])
            (let_b from_ch
               (intr Intrinsic_id.Thread_chan_recv
                  [ CVar ch; unit_lit ])
               (let_b joined
                  (intr Intrinsic_id.Thread_join [ CVar dom ])
                  (CTuple [ CVar from_ch; CVar joined ])))))
  in
  let m =
    module_of [ async_work_def; entry_def ]
  in
  let anf =
    lower_and_diff ~expected:"[|79; 79|]" ~entry:entry_sym m
  in
  ignore anf
;;

(* ------------------------------------------------------------------ *)
(* 6. Debug_todo production gate                                       *)
(* ------------------------------------------------------------------ *)

let capture_stderr (f : unit -> 'a) : 'a * string =
  let tmp = Filename.temp_file "native_backend_stderr" ".log" in
  let out_fd =
    Unix.openfile tmp [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600
  in
  let saved = Unix.dup Unix.stderr in
  flush stderr;
  Unix.dup2 out_fd Unix.stderr;
  Unix.close out_fd;
  let result =
    Fun.protect
      ~finally:(fun () ->
        flush stderr;
        Unix.dup2 saved Unix.stderr;
        Unix.close saved)
      f
  in
  let text = In_channel.with_open_bin tmp In_channel.input_all in
  Unix.unlink tmp;
  (result, text)

let test_debug_todo_gate () =
  let u = bind "u" any_ty in
  let todo_sym, todo_def =
    def_fn "todo_entry" ~params:[ u ]
      (intr Intrinsic_id.Debug_todo [ str_lit "unfinished" ])
  in
  let _env, anf = lower_test_module (module_of [ todo_def ]) in
  (match
     Build_driver.compile_and_run ~deny_todo:true ~entry_sym:todo_sym [ anf ]
   with
  | Ok _ -> Alcotest.fail "deny_todo:true accepted a Debug_todo module"
  | Error message ->
      let has_sub needle =
        let n = String.length needle and s = String.length message in
        let rec go i =
          i + n <= s
          && (String.sub message i n = needle || go (i + 1))
        in
        go 0
      in
      Alcotest.(check bool)
        "deny_todo rejection reports the todo gate" true
        (has_sub "deny-todo" || has_sub "`todo`"));
  let outcome, warning_text =
    capture_stderr (fun () ->
        Build_driver.build ~deny_todo:false ~entry_sym:todo_sym [ anf ])
  in
  (match outcome with
  | Error message ->
      Alcotest.failf "default build rejected Debug_todo: %s" message
  | Ok binary -> Build_driver.remove_tree (Filename.dirname binary));
  let contains needle text =
    let n = String.length needle and s = String.length text in
    let rec go i =
      i + n <= s
      && (String.sub text i n = needle || go (i + 1))
    in
    go 0
  in
  Alcotest.(check bool)
    "default ~deny_todo:false emits a compile-time warning" true
    (contains "warning" warning_text && contains "todo" warning_text)
;;

(* ------------------------------------------------------------------ *)
(* 7. QCheck randomized VM vs native differential properties           *)
(* ------------------------------------------------------------------ *)

let nat_of_digits digits =
  List.fold_left
    (fun acc d -> Z.add (Z.mul acc (Z.of_int 10)) (Z.of_int d))
    Z.zero digits

let qcheck_int_gen = QCheck2.Gen.int_range (-10000) 10000

let qcheck_nat_gen =
  QCheck2.Gen.map nat_of_digits
    (QCheck2.Gen.list_size (QCheck2.Gen.int_range 0 24)
       (QCheck2.Gen.int_range 0 9))

let qcheck_scalar_gen =
  QCheck2.Gen.pair
    (QCheck2.Gen.list_size (QCheck2.Gen.int_range 2 8)
       (QCheck2.Gen.pair qcheck_int_gen qcheck_int_gen))
    (QCheck2.Gen.list_size (QCheck2.Gen.int_range 2 8)
       (QCheck2.Gen.pair qcheck_nat_gen qcheck_nat_gen))

let build_random_module (int_pairs : (int * int) list)
    (nat_pairs : (Z.t * Z.t) list) : Symbol.t * Core_ir.modul =
  let pair_sym = key ~ns:Symbol.Ns_def "QPair" in
  let xf = bind "x" any_ty and yf = bind "y" any_ty in
  let pair_nom =
    nominal pair_sym [] (Struct [ field "x" xf; field "y" yf ])
  in
  let wrap_sym = key ~ns:Symbol.Ns_def "QWrap" in
  let vf = bind "v" any_ty in
  let wrap_nom = nominal wrap_sym [] (Struct [ field "v" vf ]) in
  let enum_sym = key ~ns:Symbol.Ns_def "QBin" in
  let enum_ty = CTyCon (enum_sym, [], []) in
  let none_sym = key ~ns:(Symbol.Ns_ctor enum_sym) "QNone" in
  let some_sym = key ~ns:(Symbol.Ns_ctor enum_sym) "QSome" in
  let arg_b = bind "arg" any_ty in
  let enum_nom =
    nominal enum_sym []
      (Enum
         [
           ctor none_sym enum_ty;
           ctor ~args:[ arg_b ] some_sym enum_ty;
         ])
  in

  let a = bind "a" any_ty and b = bind "b" any_ty in
  let int_calc_sym, int_calc_def =
    def_fn "q_int_calc" ~params:[ a; b ]
      (let s = key "s" in
       let p = key "p" in
       let n = key "n" in
       let x = key "x" in
       let_b s (iadd (CVar a.var) (CVar b.var))
         (let_b p (imul (CVar s) (isub (CVar b.var) (CVar a.var)))
            (let_b n (ineg (CVar p))
               (let_b x
                  (if_bool (ilt (CVar a.var) (CVar b.var))
                     (iadd (CVar p) (CVar a.var))
                     (isub (CVar p) (CVar b.var)))
                  (if_bool (ieq (CVar n) (CVar p))
                     (imul (CVar x) (CVar s))
                     (isub (CVar s) (CVar x)))))))
  in
  let tuple_sym, tuple_def =
    let ta = bind "ta" any_ty and tb = bind "tb" any_ty in
    let tup = key "tup" in
    let p0 = key "tp0" in
    let p1 = key "tp1" in
    def_fn "q_tuple" ~params:[ ta; tb ]
      (let_b tup (CTuple [ CVar ta.var; CVar tb.var ])
         (let_b p0 (CTupleProj (CVar tup, 0))
            (let_b p1 (CTupleProj (CVar tup, 1))
               (iadd (imul (CVar p0) (int_lit 7)) (CVar p1)))))
  in
  let pair_make_sym, pair_make_def =
    let pa = bind "pa" any_ty and pb = bind "pb" any_ty in
    def_fn "q_pair_make" ~params:[ pa; pb ]
      (CStruct (pair_sym, [], [ CVar pa.var; CVar pb.var ]))
  in
  let pair_proj_sym, pair_proj_def =
    let pv = bind "pv" any_ty in
    def_fn "q_pair_proj" ~params:[ pv ]
      (iadd
         (imul
            (CProj { target = CVar pv.var; struct_sym = pair_sym; field_idx = 0 })
            (int_lit 3))
         (CProj { target = CVar pv.var; struct_sym = pair_sym; field_idx = 1 }))
  in
  let wrap_make_sym, wrap_make_def =
    let wa = bind "wa" any_ty in
    def_fn "q_wrap_make" ~params:[ wa ]
      (CStruct (wrap_sym, [], [ CVar wa.var ]))
  in
  let wrap_proj_sym, wrap_proj_def =
    let wv = bind "wv" any_ty in
    def_fn "q_wrap_proj" ~params:[ wv ]
      (iadd
         (CProj { target = CVar wv.var; struct_sym = wrap_sym; field_idx = 0 })
         (int_lit 1))
  in
  let enum_eval_sym, enum_eval_def =
    let n = bind "en" any_ty in
    let match_var = key "ev" in
    let pat = bind "pat" any_ty in
    let body =
      let_b match_var
        (if_bool (ilt (CVar n.var) (int_lit 0))
           (CDataCon (none_sym, [], []))
           (CDataCon (some_sym, [], [ CVar n.var ])))
        (CMatch
           {
             scrut = CVar match_var;
             scrut_ty = enum_ty;
             motive = any_ty;
             branches =
               [
                 { ctor_sym = none_sym; bound_vars = []; rhs = int_lit 0 };
                 {
                   ctor_sym = some_sym;
                   bound_vars = [ (pat.var, QOmega, any_ty) ];
                   rhs = iadd (CVar pat.var) (int_lit 5);
                 };
               ];
             impossible_ctors = [];
           })
    in
    def_fn "q_enum_eval" ~params:[ n ] body
  in
  let adder_sym, adder_def =
    let off = bind "off" any_ty in
    let x = bind "x" any_ty in
    def_fn "q_make_adder" ~params:[ off ]
      (CLam (x, iadd (CVar off.var) (CVar x.var)))
  in
  let adder_use_sym, adder_use_def =
    let ux = bind "ux" any_ty and uy = bind "uy" any_ty in
    let f = key "qf" in
    def_fn "q_adder_use" ~params:[ ux; uy ]
      (let_b f (gcall adder_sym [ CVar ux.var ])
         (app (CVar f) (CVar uy.var)))
  in
  let nat_calc_sym, nat_calc_def =
    let na = bind "na" any_ty and nb = bind "nb" any_ty in
    let s = key "ns" in
    let d = key "nd" in
    def_fn "q_nat_calc" ~params:[ na; nb ]
      (let_b s (nadd (CVar na.var) (CVar nb.var))
         (let_b d
            (nsub (nmul (CVar na.var) (nat_lit (Z.of_int 2))) (CVar s))
            (if_bool (nlt (CVar na.var) (CVar nb.var))
               (nadd (CVar d) (CVar nb.var))
               (if_bool (neq (CVar na.var) (CVar nb.var))
                  (nsub (CVar d) (CVar na.var))
                  (if_bool (nle (CVar d) (CVar s)) (CVar s) (CVar d))))))
  in
  let nat_sum_sym = key ~ns:Symbol.Ns_def "q_nat_sum" in
  let nvar = bind "nsn" any_ty in
  let pred = bind "nsp" any_ty in
  let nat_sum_def =
    def_named ~params:[ nvar ] nat_sum_sym
      (CMatch
         {
           scrut = CVar nvar.var;
           scrut_ty = nat_ty;
           motive = any_ty;
           branches =
             [
               { ctor_sym = nat_zero_sym; bound_vars = []; rhs = nat_lit Z.zero };
               {
                 ctor_sym = nat_succ_sym;
                 bound_vars = [ (pred.var, QOmega, nat_ty) ];
                 rhs =
                   nadd (CVar nvar.var) (gcall nat_sum_sym [ CVar pred.var ]);
               };
             ];
           impossible_ctors = [];
         })
  in
  let mk_show_int e = ishow e in
  let sep = str_lit ";" in
  let int_parts =
    List.map
      (fun (ia, ib) ->
        let la = int_lit ia and lb = int_lit ib in
        let r_int = mk_show_int (gcall int_calc_sym [ la; lb ]) in
        let r_tuple = mk_show_int (gcall tuple_sym [ la; lb ]) in
        let r_pair =
          mk_show_int
            (gcall pair_proj_sym
               [ gcall pair_make_sym [ la; lb ] ])
        in
        let r_wrap =
          mk_show_int
            (gcall wrap_proj_sym [ gcall wrap_make_sym [ la ] ])
        in
        let r_enum = mk_show_int (gcall enum_eval_sym [ la ]) in
        let r_closure =
          mk_show_int (gcall adder_use_sym [ la; lb ])
        in
        concat_all
          [
            r_int; sep; r_tuple; sep; r_pair; sep; r_wrap; sep; r_enum;
            sep; r_closure;
          ])
      int_pairs
  in
  let nat_parts =
    List.map
      (fun (na, nb) ->
        let la = nat_lit na and lb = nat_lit nb in
        let small = Z.rem na (Z.of_int 25) in
        concat_all
          [
            nshow (gcall nat_calc_sym [ la; lb ]);
            sep;
            nshow (gcall nat_sum_sym [ nat_lit small ]);
          ])
      nat_pairs
  in
  let all_parts =
    match int_parts @ nat_parts with
    | [] -> [ str_lit "" ]
    | xs -> xs
  in
  let u = bind "u" any_ty in
  let entry_sym, entry_def =
    def_fn "q_entry" ~params:[ u ]
      (concat_all
         (List.fold_left
            (fun acc p -> acc @ [ sep; p ])
            [] all_parts))
  in
  let defs =
    [
      int_calc_def;
      tuple_def;
      pair_make_def;
      pair_proj_def;
      wrap_make_def;
      wrap_proj_def;
      enum_eval_def;
      adder_def;
      adder_use_def;
      nat_calc_def;
      nat_sum_def;
      entry_def;
    ]
  in
  (entry_sym, module_of ~nominals:[ pair_nom; wrap_nom; enum_nom ] defs)

let qcheck_scalar_test =
  QCheck2.Test.make ~name:"QCheck VM/native scalar/composite differential"
    ~count:8 qcheck_scalar_gen (fun (int_pairs, nat_pairs) ->
      let entry, m = build_random_module int_pairs nat_pairs in
      let _anf = lower_and_diff ~entry m in
      true)

let test_handle_nonid_and_primitives_diff () =
  let nat_i n = nat_lit (Z.of_int n) in
  let eff_sym = key ~ns:Symbol.Ns_def "YieldD" in
  let p_b = key "pb" and k_b = key "kb" and r_b = key "rb" in
  let h_nest =
    {
      tier = HTier_ctl_scoped;
      eff_sym;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (p_b, any_ty) ];
            k_mode = KScoped (k_b, any_ty);
            body =
              intr Intrinsic_id.Nat_add
                [ CVar p_b; CApp (CVar k_b, QOmega, nat_i 0) ];
          };
        ];
    }
  in
  let nested_handle =
    CHandle
      {
        handlers = [ h_nest ];
        body =
          CLet
            {
              var = key "_1";
              qty = QOmega;
              ty = any_ty;
              rhs = CPerform { eff_sym; eff_args = []; op_idx = 0; args = [ nat_i 10 ] };
              body =
                CLet
                  {
                    var = key "_2";
                    qty = QOmega;
                    ty = any_ty;
                    rhs = CPerform { eff_sym; eff_args = []; op_idx = 0; args = [ nat_i 20 ] };
                    body = nat_i 3;
                  };
            };
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var = r_b;
        ret_body = intr Intrinsic_id.Nat_add [ CVar r_b; nat_i 100 ];
      }
  in
  let ok_b = bind "x" any_ty in
  let div_ovf =
    intr Intrinsic_id.Int_div_cps
      [
        int_lit (-10);
        int_lit (-20);
        CLam (ok_b, CVar ok_b.var);
        CLit (Literal.LInt (Int64.of_int Stdlib.min_int));
        int_lit (-1);
      ]
  in
  let nan_v = intr Intrinsic_id.Flt_div [ CLit (Literal.LFloat 0.0); CLit (Literal.LFloat 0.0) ] in
  let nan_eq = intr Intrinsic_id.Flt_eq [ nan_v; nan_v ] in
  let mb = bind "mb" any_ty in
  let utf8_bad =
    let raw =
      intr Intrinsic_id.Imm_bytes_build
        [
          nat_i 2;
          CLam
            ( mb,
              CLet
                {
                  var = key "_w0";
                  qty = QOmega;
                  ty = any_ty;
                  rhs = intr Intrinsic_id.Mut_buf_set [ CVar mb.var; nat_i 0; nat_i 0xFF ];
                  body = intr Intrinsic_id.Mut_buf_set [ CVar mb.var; nat_i 1; nat_i 0xFE ];
                } );
        ]
    in
    intr Intrinsic_id.Imm_bytes_to_utf8 [ str_lit "bad-utf8"; CLam (ok_b, CVar ok_b.var); raw ]
  in
  let any_miss =
    let bx = intr Intrinsic_id.Any_pack [ str_lit "T1"; int_lit 7 ] in
    intr Intrinsic_id.Any_downcast [ str_lit "T2"; int_lit (-9); CLam (ok_b, CVar ok_b.var); bx ]
  in
  let any_hit =
    let bx = intr Intrinsic_id.Any_pack [ str_lit "T1"; int_lit 7 ] in
    intr Intrinsic_id.Any_downcast [ str_lit "T1"; int_lit (-9); CLam (ok_b, CVar ok_b.var); bx ]
  in
  let u = bind "u" any_ty in
  let entry_sym, entry_def =
    def_fn "diff_bugfix_entry" ~params:[ u ]
      (concat_all
         [
           nshow nested_handle;
           str_lit "|";
           ishow div_ovf;
           str_lit "|";
           if_bool nan_eq (str_lit "true") (str_lit "false");
           str_lit "|";
           utf8_bad;
           str_lit "|";
           ishow any_miss;
           str_lit "|";
           ishow any_hit;
         ])
  in
  let _ = lower_and_diff ~entry:entry_sym (module_of [ entry_def ]) in
  ()

let test name run = Alcotest.test_case name `Quick run

let () =
  Alcotest.run "Native Backend"
    [
      ( "differential",
        [
          test "tuples, structs, unboxed, enums, closures, recursion"
            test_representations;
          test "four-tier CHandle and positional CMask"
            test_handle_tiers_and_mask;
          test "Local.run + Cell and Scope.run LIFO"
            test_local_cell_and_scope;
          test "Unsafe.pure / Unsafe.io native erasure"
            test_unsafe_erasure;
          test "multi-Domain Thread-per-Core Async"
            test_thread_domain_async;
          test "Debug_todo production gate" test_debug_todo_gate;
          test "Tier 3 non-id return, Int_div overflow, NaN eq, UTF-8, AnyBox"
            test_handle_nonid_and_primitives_diff;
          QCheck_alcotest.to_alcotest ~speed_level:`Quick qcheck_scalar_test;
        ] );
    ]
