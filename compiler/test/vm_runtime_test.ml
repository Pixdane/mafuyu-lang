(* Lowering, Live VM, and runtime verification:
   Core_ir -> Erase -> Lower_anf -> Bytecode/Vm_eval + Mafuyu_runtime. *)

module Rt = Mafuyu_runtime
open Core_ir

(* ------------------------------------------------------------------ *)
(* Core_ir construction helpers                                        *)
(* ------------------------------------------------------------------ *)

let fake_pos =
  { Lexing.pos_fname = "vm_runtime_test.core"; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }

let span = Span.make fake_pos fake_pos

let key ?(ns = Symbol.Ns_local) name =
  Symbol.fresh ~module_path:[ "VmTest" ] ~ns name

let sort n = SType (LConst n)

let any_sym = key ~ns:Symbol.Ns_def "Any"
let any_ty = CTyCon (any_sym, [], [])

let bind ?(qty = QOmega) ?(info = BExplicit) name ty =
  { var = key name; qty; info; ty }

let arrow arg ret = CPi (arg, empty_row, ret)

let nominal nominal_sym nominal_params nominal_sort nominal_kind =
  {
    nominal_sym;
    nominal_params;
    nominal_sort;
    nominal_kind;
    nominal_opaque = false;
    nominal_span = span;
  }

let field name binder =
  { field_name = name; field_sym = None; field_binder = binder; field_default = None }

let ctor sym ret =
  {
    ctor_sym = sym;
    ctor_implicits = [];
    ctor_args = [];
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
  { module_path = [ "VmTest" ]; defs; nominals }

(* ------------------------------------------------------------------ *)
(* Shared bootstrap environment with intrinsic signatures              *)
(* ------------------------------------------------------------------ *)

let nat_sym = key ~ns:Symbol.Ns_def "Nat"
let nat_zero_sym = key ~ns:(Symbol.Ns_ctor nat_sym) "Zero"
let nat_succ_sym = key ~ns:(Symbol.Ns_ctor nat_sym) "Succ"

let intrinsic_params n =
  List.init n (fun i -> bind ("arg" ^ string_of_int i) any_ty)

let intrinsic_def id arity =
  let sym =
    Symbol.fresh ~module_path:[ "VmTest"; "Intrinsics" ] ~ns:Symbol.Ns_def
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
    (Intrinsic_id.Nat_add, 2);
    (Intrinsic_id.Debug_todo, 1);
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
    (Intrinsic_id.Async_run_test, 1);
  ]

let base_env =
  let lang = function
    | Lang_item.Nat_type -> Some nat_sym
    | Lang_item.Nat_zero -> Some nat_zero_sym
    | Lang_item.Nat_succ -> Some nat_succ_sym
    | _ -> None
  in
  let intr_mod =
    module_of (List.map (fun (id, arity) -> intrinsic_def id arity) intrinsic_table)
  in
  let env = Core_env.add_module (Core_env.empty ~lang [ "VmTest" ]) intr_mod in
  env |> fun e -> Core_env.add_lang e Lang_item.Nat_type nat_sym
  |> fun e -> Core_env.add_lang e Lang_item.Nat_zero nat_zero_sym
  |> fun e -> Core_env.add_lang e Lang_item.Nat_succ nat_succ_sym

let lower_test_module m =
  let env = Core_env.add_module base_env m in
  let anf = Lower_anf.lower_module env m in
  (env, anf)

(* ------------------------------------------------------------------ *)
(* ANF inspection helpers                                             *)
(* ------------------------------------------------------------------ *)

let rec iter_anf_expr f (e : Anf_ir.anf_expr) : unit =
  f e;
  match e with
  | Anf_ir.AReturn _ | Anf_ir.AJump _ -> ()
  | Anf_ir.ALet (_, comp, rest) ->
      iter_anf_comp f comp;
      iter_anf_expr f rest
  | Anf_ir.AJoin { join_body; rest; _ } ->
      iter_anf_expr f join_body;
      iter_anf_expr f rest
  | Anf_ir.ASwitch { cases; default; _ } ->
      List.iter (fun (_, body) -> iter_anf_expr f body) cases;
      Option.iter (iter_anf_expr f) default
  | Anf_ir.ASwitchNat { zero_case; succ_case; _ } ->
      iter_anf_expr f zero_case;
      iter_anf_expr f succ_case
  | Anf_ir.ASwitchLit { cases; default; _ } ->
      List.iter (fun (_, body) -> iter_anf_expr f body) cases;
      Option.iter (iter_anf_expr f) default

and iter_anf_comp f (c : Anf_ir.anf_comp) : unit =
  match c with
  | Anf_ir.CHandle bundle ->
      iter_anf_expr f bundle.body_expr;
      iter_anf_expr f bundle.ret_expr;
      List.iter
        (fun (h : Anf_ir.anf_eff_handler) ->
          List.iter
            (fun (op : Anf_ir.anf_handler_op) -> iter_anf_expr f op.op_body)
            h.ops)
        bundle.handlers
  | Anf_ir.CAtom _ | Anf_ir.CCall _ | Anf_ir.CMakeClosure _
  | Anf_ir.CMakeTuple _ | Anf_ir.CTupleProj _ | Anf_ir.CMakeStruct _
  | Anf_ir.CMakeCtor _ | Anf_ir.CField _ | Anf_ir.CCtorField _
  | Anf_ir.CPerform _ | Anf_ir.CMask _ | Anf_ir.CIntrinsic _
  | Anf_ir.CExtOcaml _ | Anf_ir.CNatSucc _ ->
      ()

let anf_contains_fun anf pred =
  let rec expr_has (e : Anf_ir.anf_expr) =
    match e with
    | Anf_ir.AReturn _ | Anf_ir.AJump _ -> false
    | Anf_ir.ALet (_, c, rest) -> comp_has c || expr_has rest
    | Anf_ir.AJoin { join_body; rest; _ } -> expr_has join_body || expr_has rest
    | Anf_ir.ASwitch { cases; default; _ } ->
        List.exists (fun (_, b) -> expr_has b) cases
        || (match default with Some d -> expr_has d | None -> false)
    | Anf_ir.ASwitchNat { zero_case; succ_case; _ } ->
        expr_has zero_case || expr_has succ_case
    | Anf_ir.ASwitchLit { cases; default; _ } ->
        List.exists (fun (_, b) -> expr_has b) cases
        || (match default with Some d -> expr_has d | None -> false)
  and comp_has (c : Anf_ir.anf_comp) =
    match c with
    | Anf_ir.CHandle b ->
        expr_has b.body_expr
        || List.exists
             (fun (h : Anf_ir.anf_eff_handler) ->
               List.exists
                 (fun (op : Anf_ir.anf_handler_op) -> expr_has op.op_body)
                 h.ops)
             b.handlers
    | _ -> pred c
  in
  List.exists (fun (d : Anf_ir.anf_fun_decl) -> expr_has d.body)
    anf.Anf_ir.funs

let find_anf_fun anf sym =
  match
    List.find_opt
      (fun (d : Anf_ir.anf_fun_decl) -> Symbol.equal d.sym sym)
      anf.Anf_ir.funs
  with
  | Some d -> d
  | None ->
      Alcotest.failf "lowered module omitted %s" (Symbol.qualified sym)

let first_handle anf =
  let found = ref None in
  List.iter
    (fun (d : Anf_ir.anf_fun_decl) ->
      let rec expr (e : Anf_ir.anf_expr) =
        match e with
        | Anf_ir.ALet (_, c, rest) ->
            (match c with
            | Anf_ir.CHandle b when !found = None -> found := Some b
            | _ -> ());
            expr rest
        | Anf_ir.AJoin { join_body; rest; _ } ->
            expr join_body;
            expr rest
        | Anf_ir.ASwitch { cases; default; _ } ->
            List.iter (fun (_, b) -> expr b) cases;
            Option.iter expr default
        | Anf_ir.ASwitchNat { zero_case; succ_case; _ } ->
            expr zero_case;
            expr succ_case
        | Anf_ir.ASwitchLit { cases; default; _ } ->
            List.iter (fun (_, b) -> expr b) cases;
            Option.iter expr default
        | Anf_ir.AReturn _ | Anf_ir.AJump _ -> ()
      in
      expr d.body)
    anf.Anf_ir.funs;
  match !found with
  | Some b -> b
  | None -> Alcotest.fail "expected an Anf_ir.CHandle bundle"

(* ------------------------------------------------------------------ *)
(* Runtime effect-entry helper                                        *)
(* ------------------------------------------------------------------ *)

let with_tail_effect (eff_sym : Symbol.t) (handler : Obj.t array -> Obj.t)
    (f : unit -> 'a) : 'a =
  let ctx = Rt.Fiber_ctx.current () in
  let saved = ctx.evv in
  let entry =
    {
      Rt.Fiber_ctx.eff_sym = eff_sym.Symbol.id;
      handler = Rt.Fiber_ctx.Tail_ops [| handler |];
      parent_evv = saved;
    }
  in
  ctx.evv <- entry :: saved;
  Fun.protect ~finally:(fun () -> ctx.evv <- saved) f

let with_log_effect (eff_sym : Symbol.t) (log : string list ref)
    (f : unit -> 'a) : 'a =
  with_tail_effect eff_sym
    (fun args ->
      let value : string = Obj.obj args.(0) in
      log := !log @ [ value ];
      Obj.repr ())
    f

(* ------------------------------------------------------------------ *)
(* 1. Timing-preserving QZero erasure, Unboxed_single, Local.run      *)
(* ------------------------------------------------------------------ *)

let test_timing_erasure () =
  let console_eff = key ~ns:Symbol.Ns_def "Console" in
  let f_sym = key ~ns:Symbol.Ns_def "f" in
  let n_binder = bind ~qty:QZero "n" any_ty in
  let u_binder = bind "u" any_ty in
  let perform_print =
    CPerform
      {
        eff_sym = console_eff;
        eff_args = [];
        op_idx = 0;
        args = [ CLit (Literal.LString "hi") ];
      }
  in
  let f_body = CLam (n_binder, CLam (u_binder, perform_print)) in
  let f_def =
    runtime_def f_sym
      (arrow n_binder (arrow u_binder any_ty))
      f_body
  in
  let construct_sym = key ~ns:Symbol.Ns_def "construct_f_at_1" in
  let construct_body =
    CApp (CGlobal (f_sym, []), QZero, CLit (Literal.LNat Z.one))
  in
  let construct_def =
    runtime_def construct_sym (arrow u_binder any_ty) construct_body
  in
  let run_two_sym = key ~ns:Symbol.Ns_def "run_two" in
  let dummy = bind "dummy" any_ty in
  let call_at n =
    CApp
      ( CApp
          (CGlobal (f_sym, []), QZero, CLit (Literal.LNat n)),
        QOmega,
        CLit Literal.LUnit )
  in
  let run_two_body =
    CLam
      ( dummy,
        CLet
          {
            var = key "r1";
            qty = QOmega;
            ty = any_ty;
            rhs = call_at Z.one;
            body =
              CLet
                {
                  var = key "r2";
                  qty = QOmega;
                  ty = any_ty;
                  rhs = call_at (Z.of_int 2);
                  body = CLit Literal.LUnit;
                };
          } )
  in
  let run_two_def =
    runtime_def run_two_sym (arrow dummy any_ty) run_two_body
  in
  let m = module_of [ f_def; construct_def; run_two_def ] in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  let count = ref 0 in
  let seen = ref [] in
  Vm_eval.load_module vm anf;
  Alcotest.(check int) "constructing f @1 performs no effect" 0 !count;
  with_tail_effect console_eff
    (fun args ->
      incr count;
      seen := (Obj.obj args.(0) : string) :: !seen;
      Obj.repr ())
    (fun () ->
      ignore (Vm_eval.eval_fun vm run_two_sym [| Obj.repr () |]));
  Alcotest.(check int) "calling f @1 (); f @2 () performs twice" 2 !count;
  Alcotest.(check (list string))
    "both calls carry the original argument" [ "hi"; "hi" ] (List.rev !seen)

let test_local_run_erasure () =
  let run_sym = key ~ns:Symbol.Ns_def "local_body" in
  let u_binder = bind "u" any_ty in
  let inner_u = bind "inner" any_ty in
  let body =
    CLam
      ( u_binder,
        CIntrinsic
          ( Intrinsic_id.Local_run,
            [],
            [ CLam (inner_u, CLit (Literal.LString "body")) ] ) )
  in
  let m = module_of [ runtime_def run_sym (arrow u_binder any_ty) body ] in
  let _env, anf = lower_test_module m in
  Alcotest.(check bool)
    "Local.run leaves zero Local_run intrinsics in Anf_ir" false
    (anf_contains_fun anf (function
      | Anf_ir.CIntrinsic (Intrinsic_id.Local_run, _) -> true
      | _ -> false));
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let result = Vm_eval.eval_fun vm run_sym [| Obj.repr () |] in
  Alcotest.(check string) "Local.run erased to bare body" "body"
    (Obj.obj result)

let test_unboxed_single_layout () =
  let vec_sym = key ~ns:Symbol.Ns_def "Vec" in
  let n_param = bind ~qty:QZero "n" any_ty in
  let a_param = bind ~qty:QZero "a" any_ty in
  let raw_field = bind "raw" any_ty in
  let size_field = bind ~qty:QZero "sizeOk" any_ty in
  let vec_nom =
    nominal vec_sym [ n_param; a_param ] (sort 0)
      (Struct [ field "raw" raw_field; field "sizeOk" size_field ])
  in
  let wrap_sym = key ~ns:Symbol.Ns_def "wrap_vec" in
  let x_binder = bind "x" any_ty in
  let wrap_body =
    CLam
      ( x_binder,
        CStruct
          ( vec_sym,
            [ CLit (Literal.LNat Z.one); CLit Literal.LUnit ],
            [ CVar x_binder.var; CLit Literal.LUnit ] ) )
  in
  let unwrap_sym = key ~ns:Symbol.Ns_def "unwrap_vec" in
  let v_binder = bind "v" any_ty in
  let unwrap_body =
    CLam
      ( v_binder,
        CProj { target = CVar v_binder.var; struct_sym = vec_sym; field_idx = 0 } )
  in
  let wrap_def = runtime_def wrap_sym (arrow x_binder any_ty) wrap_body in
  let unwrap_def = runtime_def unwrap_sym (arrow v_binder any_ty) unwrap_body in
  let m = module_of ~nominals:[ vec_nom ] [ wrap_def; unwrap_def ] in
  let _env, anf = lower_test_module m in
  (match Anf_ir.layout_of anf vec_sym with
  | Some Anf_ir.Unboxed_single -> ()
  | Some _ -> Alcotest.fail "Vec layout is not Unboxed_single"
  | None -> Alcotest.fail "Vec layout was not published");
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let arr = [| Obj.repr (Z.of_int 1); Obj.repr (Z.of_int 2) |] in
  let input = Obj.repr arr in
  let wrapped = Vm_eval.eval_fun vm wrap_sym [| input |] in
  Alcotest.(check bool) "Unboxed_single struct has zero wrapper overhead"
    true (wrapped == input);
  let unwrapped = Vm_eval.eval_fun vm unwrap_sym [| wrapped |] in
  Alcotest.(check bool) "Unboxed_single field projection is identity" true
    (unwrapped == input)

(* ------------------------------------------------------------------ *)
(* 2. Handle fusion, four tiers, positional CMask                     *)
(* ------------------------------------------------------------------ *)

let test_handle_fusion () =
  let eff_sym = key ~ns:Symbol.Ns_def "Fake" in
  let thunk_var = bind "thunk" any_ty in
  let unit_pat = bind "u" any_ty in
  let ret_var = key "ret" in
  let k_sym = key "k" in
  let handler =
    {
      tier = HTier_tail_ops;
      eff_sym;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [];
            k_mode = KTail (k_sym, any_ty);
            body = CLit Literal.LUnit;
          };
        ];
    }
  in
  let handle_term =
    CHandle
      {
        handlers = [ handler ];
        body = CApp (CVar thunk_var.var, QOmega, CLit Literal.LUnit);
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var;
        ret_body = CVar ret_var;
      }
  in
  let fused_expr =
    CApp
      ( CLam (thunk_var, handle_term),
        QOmega,
        CLam (unit_pat, CLit (Literal.LString "fused")) )
  in
  let run_sym = key ~ns:Symbol.Ns_def "fused_runner" in
  let arg = bind "arg" any_ty in
  let m =
    module_of
      [ runtime_def run_sym (arrow arg any_ty) (CLam (arg, fused_expr)) ]
  in
  let _env, anf = lower_test_module m in
  let decl = find_anf_fun anf run_sym in
  let has_handle = ref false in
  iter_anf_expr
    (fun e ->
      match e with
      | Anf_ir.ALet (_, Anf_ir.CHandle _, _) -> has_handle := true
      | _ -> ())
    decl.body;
  Alcotest.(check bool) "immediate handle + \\: fuses to in-place CHandle" true
    !has_handle;
  Alcotest.(check bool) "fusion allocates no thunk closure" false
    (anf_contains_fun anf (function
      | Anf_ir.CMakeClosure _ -> true
      | _ -> false));
  Alcotest.(check int) "fusion adds no lifted thunk helper" 1
    (List.length anf.Anf_ir.funs);
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let result = Vm_eval.eval_fun vm run_sym [| Obj.repr () |] in
  Alcotest.(check string) "fused handle evaluates body" "fused" (Obj.obj result)

let test_flat_tier1_tier2 () =
  let reader_eff = key ~ns:Symbol.Ns_def "Reader" in
  let fail_eff = key ~ns:Symbol.Ns_def "Fail" in
  let log_eff = key ~ns:Symbol.Ns_def "Log2" in
  let res_sym = key ~ns:Symbol.Ns_def "Result2" in
  let ok_sym = key ~ns:(Symbol.Ns_ctor res_sym) "Ok" in
  let err_sym = key ~ns:(Symbol.Ns_ctor res_sym) "Err" in
  let res_ty = CTyCon (res_sym, [], []) in
  let res_nom =
    nominal res_sym [] (sort 0)
      (Enum [ ctor ok_sym res_ty; ctor err_sym res_ty ])
  in
  let ok x =
    CDataCon (ok_sym, [], [ x ])
  in
  let err x =
    CDataCon (err_sym, [], [ x ])
  in
  let perform_log s =
    CPerform
      {
        eff_sym = log_eff;
        eff_args = [];
        op_idx = 0;
        args = [ CLit (Literal.LString s) ];
      }
  in
  let k_reader = key "k_reader" in
  let reader_handler =
    {
      tier = HTier_tail_ops;
      eff_sym = reader_eff;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [];
            k_mode = KTail (k_reader, any_ty);
            body =
              CApp (CVar k_reader, QOmega, CLit (Literal.LNat (Z.of_int 41)));
          };
        ];
    }
  in
  let e_sym = key "e" in
  let fail_handler =
    {
      tier = HTier_abort;
      eff_sym = fail_eff;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (e_sym, any_ty) ];
            k_mode = KUnused;
            body = err (CVar e_sym);
          };
        ];
    }
  in
  let x_sym = key "x" in
  let normal_body =
    CLet
      {
        var = x_sym;
        qty = QOmega;
        ty = any_ty;
        rhs =
          CPerform
            {
              eff_sym = reader_eff;
              eff_args = [];
              op_idx = 0;
              args = [];
            };
        body = CVar x_sym;
      }
  in
  let cleanup_always = bind "u_always" any_ty in
  let cleanup_abort = bind "u_abort" any_ty in
  let sc_binder = bind "sc" any_ty in
  let scope_body =
    CLet
      {
        var = key "reg1";
        qty = QOmega;
        ty = any_ty;
        rhs =
          CIntrinsic
            ( Intrinsic_id.Scope_on_exit,
              [],
              [
                CVar sc_binder.var;
                CLam (cleanup_always, perform_log "always");
              ] );
        body =
          CLet
            {
              var = key "reg2";
              qty = QOmega;
              ty = any_ty;
              rhs =
                CIntrinsic
                  ( Intrinsic_id.Scope_on_abort,
                    [],
                    [
                      CVar sc_binder.var;
                      CLam (cleanup_abort, perform_log "abort");
                    ] );
              body =
                CPerform
                  {
                    eff_sym = fail_eff;
                    eff_args = [];
                    op_idx = 0;
                    args = [ CLit (Literal.LString "boom") ];
                  };
            };
      }
  in
  let abort_body =
    CIntrinsic
      ( Intrinsic_id.Scope_run,
        [],
        [ CLam (sc_binder, scope_body) ] )
  in
  let mode = bind "mode" any_ty in
  let ret_var = key "ret_val" in
  let handle_body =
    CMatchLit
      {
        scrut = CVar mode.var;
        ty = any_ty;
        cases = [ (Literal.LInt 0L, normal_body) ];
        default = abort_body;
      }
  in
  let ret_body =
    ok
      (CIntrinsic
         ( Intrinsic_id.Nat_add,
           [],
           [ CVar ret_var; CLit (Literal.LNat Z.one) ] ))
  in
  let handle =
    CHandle
      {
        handlers = [ reader_handler; fail_handler ];
        body = handle_body;
        body_ty = any_ty;
        ans_ty = res_ty;
        ret_var;
        ret_body;
      }
  in
  let run_sym = key ~ns:Symbol.Ns_def "run_tier12" in
  let m =
    module_of ~nominals:[ res_nom ]
      [ runtime_def run_sym (arrow mode res_ty) (CLam (mode, handle)) ]
  in
  let _env, anf = lower_test_module m in
  let bundle = first_handle anf in
  let reader_lowered =
    List.find
      (fun (h : Anf_ir.anf_eff_handler) ->
        Symbol.equal h.eff_sym reader_eff)
      bundle.Anf_ir.handlers
  in
  Alcotest.(check bool)
    "Reader stays Tier 1 even with non-identity ok ret_expr" true
    (reader_lowered.tier = Anf_ir.Anf_tier_tail_ops);
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let log = ref [] in
  let normal =
    with_log_effect log_eff log (fun () ->
        Vm_eval.eval_fun vm run_sym
          [| Obj.repr (Int64.to_int 0L) |])
  in
  Alcotest.(check int) "normal path runs no Scope cleanup" 0 (List.length !log);
  Alcotest.(check int) "normal path returns Ok tag" 0 (Bytecode.ctor_tag normal);
  let ok_payload = Bytecode.ctor_field normal 0 in
  Alcotest.(check bool) "normal path returns Ok (env + 1)"
    true
    (Z.equal (Obj.obj ok_payload) (Z.of_int 42));
  let log = ref [] in
  let aborted =
    with_log_effect log_eff log (fun () ->
        Vm_eval.eval_fun vm run_sym [| Obj.repr (Int64.to_int 1L) |])
  in
  Alcotest.(check int) "abort path returns Err tag" 1 (Bytecode.ctor_tag aborted);
  let err_payload = Bytecode.ctor_field aborted 0 in
  Alcotest.(check string) "abort path skips ret_expr and returns Err e"
    "boom" (Obj.obj err_payload);
  Alcotest.(check (list string))
    "abort unwinds inner Scope Always + On_abort in LIFO order"
    [ "abort"; "always" ] !log

let test_tier3_scoped () =
  let ctl_eff = key ~ns:Symbol.Ns_def "Ctl3" in
  let log_eff = key ~ns:Symbol.Ns_def "Log3" in
  let make_handle handler body ret_var ret_body =
    CHandle
      {
        handlers = [ handler ];
        body;
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var;
        ret_body;
      }
  in
  let run_non_tail_sym = key ~ns:Symbol.Ns_def "run_non_tail" in
  let u1 = bind "u" any_ty in
  let n_sym = key "n" in
  let k_sym = key "k" in
  let ret1 = key "ret1" in
  let handler_non_tail =
    {
      tier = HTier_ctl_scoped;
      eff_sym = ctl_eff;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (n_sym, any_ty) ];
            k_mode = KScoped (k_sym, any_ty);
            body =
              CIntrinsic
                ( Intrinsic_id.Nat_add,
                  [],
                  [
                    CLit (Literal.LNat Z.one);
                    CApp (CVar k_sym, QOmega, CVar n_sym);
                  ] );
          };
        ];
    }
  in
  let body_non_tail =
    make_handle handler_non_tail
      (CPerform
         {
           eff_sym = ctl_eff;
           eff_args = [];
           op_idx = 0;
           args = [ CLit (Literal.LNat (Z.of_int 10)) ];
         })
      ret1 (CVar ret1)
  in
  let def_non_tail =
    runtime_def run_non_tail_sym (arrow u1 any_ty)
      (CLam (u1, body_non_tail))
  in
  let run_abandon_sym = key ~ns:Symbol.Ns_def "run_abandon" in
  let u2 = bind "u" any_ty in
  let sc_binder = bind "sc" any_ty in
  let cleanup_u = bind "cu" any_ty in
  let perform_log =
    CPerform
      {
        eff_sym = log_eff;
        eff_args = [];
        op_idx = 0;
        args = [ CLit (Literal.LString "canceled") ];
      }
  in
  let inner_scope_body =
    CLet
      {
        var = key "reg";
        qty = QOmega;
        ty = any_ty;
        rhs =
          CIntrinsic
            ( Intrinsic_id.Scope_on_exit,
              [],
              [ CVar sc_binder.var; CLam (cleanup_u, perform_log) ] );
        body =
          CPerform
            {
              eff_sym = ctl_eff;
              eff_args = [];
              op_idx = 0;
              args = [ CLit (Literal.LNat (Z.of_int 10)) ];
            };
      }
  in
  let n_sym2 = key "n2" in
  let k_sym2 = key "k2" in
  let ret2 = key "ret2" in
  let handler_abandon =
    {
      tier = HTier_ctl_scoped;
      eff_sym = ctl_eff;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (n_sym2, any_ty) ];
            k_mode = KScoped (k_sym2, any_ty);
            body = CLit (Literal.LNat (Z.of_int 99));
          };
        ];
    }
  in
  let body_abandon =
    make_handle handler_abandon
      (CIntrinsic
         ( Intrinsic_id.Scope_run,
           [],
           [ CLam (sc_binder, inner_scope_body) ] ))
      ret2 (CVar ret2)
  in
  let def_abandon =
    runtime_def run_abandon_sym (arrow u2 any_ty)
      (CLam (u2, body_abandon))
  in
  let m = module_of [ def_non_tail; def_abandon ] in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let non_tail = Vm_eval.eval_fun vm run_non_tail_sym [| Obj.repr () |] in
  Alcotest.(check bool) "non-tail k invocation computes 1 + k 10" true
    (Z.equal (Obj.obj non_tail) (Z.of_int 11));
  let log = ref [] in
  let result =
    with_log_effect log_eff log (fun () ->
        Vm_eval.eval_fun vm run_abandon_sym [| Obj.repr () |])
  in
  Alcotest.(check bool) "abandoned scoped handler still returns its value"
    true
    (Z.equal (Obj.obj result) (Z.of_int 99));
  Alcotest.(check (list string))
    "unconsumed scoped k auto-cancels suspended inner Scope" [ "canceled" ]
    !log

let test_tier4_detached () =
  let susp_eff = key ~ns:Symbol.Ns_def "Susp4" in
  let log_eff = key ~ns:Symbol.Ns_def "Log4" in
  let opt_sym = key ~ns:Symbol.Ns_def "Option4" in
  let none_sym = key ~ns:(Symbol.Ns_ctor opt_sym) "None" in
  let some_sym = key ~ns:(Symbol.Ns_ctor opt_sym) "Some" in
  let opt_ty = CTyCon (opt_sym, [], []) in
  let opt_nom =
    nominal opt_sym [] (sort 0)
      (Enum [ ctor none_sym opt_ty; ctor some_sym opt_ty ])
  in
  let none_v = CDataCon (none_sym, [], []) in
  let some_v x = CDataCon (some_sym, [], [ x ]) in
  let perform_log s =
    CPerform
      {
        eff_sym = log_eff;
        eff_args = [];
        op_idx = 0;
        args = [ CLit (Literal.LString s) ];
      }
  in
  (* resume_twice *)
  let resume_sym = key ~ns:Symbol.Ns_def "resume_twice" in
  let u1 = bind "u" any_ty in
  let sc1 = bind "sc" any_ty in
  let k1 = key "k1" in
  let cont_v = key "cont" in
  let first_v = key "first" in
  let second_v = key "second" in
  let r_arg = bind "r" any_ty in
  let some_cb = CLam (r_arg, some_v (CVar r_arg.var)) in
  let try_resume v =
    CIntrinsic
      ( Intrinsic_id.Cont_try_resume_cps,
        [],
        [ none_v; some_cb; CVar cont_v; v ] )
  in
  let ret1 = key "ret1" in
  let handler_resume =
    {
      tier = HTier_ctl_detached;
      eff_sym = susp_eff;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [];
            k_mode = KDetached (k1, any_ty);
            body =
              CLet
                {
                  var = cont_v;
                  qty = QOmega;
                  ty = any_ty;
                  rhs =
                    CIntrinsic
                      ( Intrinsic_id.Scope_adopt,
                        [],
                        [ CVar sc1.var; CVar k1 ] );
                  body =
                    CLet
                      {
                        var = first_v;
                        qty = QOmega;
                        ty = any_ty;
                        rhs = try_resume (CLit (Literal.LNat (Z.of_int 7)));
                        body =
                          CLet
                            {
                              var = second_v;
                              qty = QOmega;
                              ty = any_ty;
                              rhs = try_resume (CLit (Literal.LNat (Z.of_int 8)));
                              body =
                                CTuple
                                  [ CVar first_v; CVar second_v ];
                            };
                      };
                };
          };
        ];
    }
  in
  let r_body = bind "rbody" any_ty in
  let handle_body =
    CLet
      {
        var = r_body.var;
        qty = QOmega;
        ty = any_ty;
        rhs =
          CPerform
            {
              eff_sym = susp_eff;
              eff_args = [];
              op_idx = 0;
              args = [];
            };
        body =
          CIntrinsic
            ( Intrinsic_id.Nat_add,
              [],
              [ CVar r_body.var; CLit (Literal.LNat (Z.of_int 100)) ] );
      }
  in
  let handle_resume =
    CHandle
      {
        handlers = [ handler_resume ];
        body = handle_body;
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var = ret1;
        ret_body = CVar ret1;
      }
  in
  let resume_scope_body = handle_resume in
  let resume_def =
    runtime_def resume_sym (arrow u1 any_ty)
      (CLam
         ( u1,
           CIntrinsic
             ( Intrinsic_id.Scope_run,
               [],
               [ CLam (sc1, resume_scope_body) ] ) ))
  in
  (* abandon *)
  let abandon_sym = key ~ns:Symbol.Ns_def "abandon_adopted" in
  let u2 = bind "u" any_ty in
  let sc2 = bind "sc" any_ty in
  let k2 = key "k2" in
  let ret2 = key "ret2" in
  let handler_abandon =
    {
      tier = HTier_ctl_detached;
      eff_sym = susp_eff;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [];
            k_mode = KDetached (k2, any_ty);
            body =
              CLet
                {
                  var = key "adopted";
                  qty = QOmega;
                  ty = any_ty;
                  rhs =
                    CIntrinsic
                      ( Intrinsic_id.Scope_adopt,
                        [],
                        [ CVar sc2.var; CVar k2 ] );
                  body = CLit Literal.LUnit;
                };
          };
        ];
    }
  in
  let inner_sc = bind "inner_sc" any_ty in
  let inner_cleanup_u = bind "inner_u" any_ty in
  let inner_body =
    CLet
      {
        var = key "inner_reg";
        qty = QOmega;
        ty = any_ty;
        rhs =
          CIntrinsic
            ( Intrinsic_id.Scope_on_exit,
              [],
              [
                CVar inner_sc.var;
                CLam (inner_cleanup_u, perform_log "canceled");
              ] );
        body =
          CPerform
            {
              eff_sym = susp_eff;
              eff_args = [];
              op_idx = 0;
              args = [];
            };
      }
  in
  let handle_abandon =
    CHandle
      {
        handlers = [ handler_abandon ];
        body =
          CIntrinsic
            ( Intrinsic_id.Scope_run,
              [],
              [ CLam (inner_sc, inner_body) ] );
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var = ret2;
        ret_body = CVar ret2;
      }
  in
  let res2 = bind "res2" any_ty in
  let late_u = bind "late_u" any_ty in
  let outer_scope_body =
    CLet
      {
        var = res2.var;
        qty = QOmega;
        ty = any_ty;
        rhs = handle_abandon;
        body =
          CLet
            {
              var = key "late_reg";
              qty = QOmega;
              ty = any_ty;
              rhs =
                CIntrinsic
                  ( Intrinsic_id.Scope_on_exit,
                    [],
                    [
                      CVar sc2.var;
                      CLam (late_u, perform_log "outer_exit_after_handle");
                    ] );
              body = CVar res2.var;
            };
      }
  in
  let abandon_def =
    runtime_def abandon_sym (arrow u2 any_ty)
      (CLam
         ( u2,
           CIntrinsic
             ( Intrinsic_id.Scope_run,
               [],
               [ CLam (sc2, outer_scope_body) ] ) ))
  in
  let m = module_of ~nominals:[ opt_nom ] [ resume_def; abandon_def ] in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let tuple = Vm_eval.eval_fun vm resume_sym [| Obj.repr () |] in
  let first = Bytecode.tuple_proj tuple 0 in
  let second = Bytecode.tuple_proj tuple 1 in
  Alcotest.(check int) "first resume returns Some" 1 (Bytecode.ctor_tag first);
  let resumed = Bytecode.ctor_field first 0 in
  Alcotest.(check bool) "first resume yields body result 107" true
    (Z.equal (Obj.obj resumed) (Z.of_int 107));
  Alcotest.(check int) "second resume returns None" 0 (Bytecode.ctor_tag second);
  let log = ref [] in
  ignore
    (with_log_effect log_eff log (fun () ->
         Vm_eval.eval_fun vm abandon_sym [| Obj.repr () |]));
  Alcotest.(check (list string))
    "unresumed adopted continuation cancels on Scope exit (LIFO order)"
    [ "outer_exit_after_handle"; "canceled" ] !log

let test_cmask_positions () =
  let yield_eff = key ~ns:Symbol.Ns_def "Yield2" in
  let make_mask skip =
    let u = bind "u" any_ty in
    CMask
      {
        skip;
        eff_sym = yield_eff;
        eff_args = [];
        body =
          CLam
            ( u,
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
    let k = key ("k_" ^ label) in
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
            body = CApp (CVar k, QOmega, CLit (Literal.LString label));
          };
        ];
    }
  in
  let ret_inner = key "ret_inner" in
  let inner_handle =
    CHandle
      {
        handlers = [ make_yield_handler "a" ];
        body = CTuple [ make_mask 0; make_mask 1 ];
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var = ret_inner;
        ret_body = CVar ret_inner;
      }
  in
  let ret_outer = key "ret_outer" in
  let outer_handle =
    CHandle
      {
        handlers = [ make_yield_handler "b" ];
        body = inner_handle;
        body_ty = any_ty;
        ans_ty = any_ty;
        ret_var = ret_outer;
        ret_body = CVar ret_outer;
      }
  in
  let run_sym = key ~ns:Symbol.Ns_def "run_masks" in
  let u = bind "u" any_ty in
  let m =
    module_of
      [ runtime_def run_sym (arrow u any_ty) (CLam (u, outer_handle)) ]
  in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let tuple = Vm_eval.eval_fun vm run_sym [| Obj.repr () |] in
  let skip0 = Bytecode.tuple_proj tuple 0 in
  let skip1 = Bytecode.tuple_proj tuple 1 in
  Alcotest.(check string) "skip=0 masks innermost handler" "b"
    (Obj.obj skip0);
  Alcotest.(check string)
    "skip=1 masks outer handler while inner Yield a stays visible" "a"
    (Obj.obj skip1)

(* ------------------------------------------------------------------ *)
(* 3. Scope LIFO, uncancelable shield, cancellation isolation, faults *)
(* ------------------------------------------------------------------ *)

exception Scope_boom

let test_scope_lifo () =
  let log = ref [] in
  let push s = log := !log @ [ s ] in
  Rt.Scope_rt.run (fun sc ->
      Rt.Scope_rt.on_exit sc (fun () -> push "always1");
      Rt.Scope_rt.on_abort sc (fun () -> push "abort");
      Rt.Scope_rt.on_exit sc (fun () -> push "always2"));
  Alcotest.(check (list string))
    "normal Scope exit runs Always cleanups LIFO and skips On_abort"
    [ "always2"; "always1" ] !log;
  let log = ref [] in
  let push s = log := !log @ [ s ] in
  (try
     Rt.Scope_rt.run (fun sc ->
         Rt.Scope_rt.on_exit sc (fun () -> push "always1");
         Rt.Scope_rt.on_abort sc (fun () -> push "abort");
         Rt.Scope_rt.on_exit sc (fun () -> push "always2");
         raise Scope_boom)
   with Scope_boom -> ());
  Alcotest.(check (list string))
    "abort Scope exit runs On_abort together with Always in LIFO order"
    [ "always2"; "abort"; "always1" ] !log

let test_spawn_lifo_before_resource () =
  let log = ref [] in
  let push s = log := !log @ [ s ] in
  (try
     Rt.Async_rt.run_test (fun () ->
         Rt.Scope_rt.run (fun sc ->
             Rt.Scope_rt.on_exit sc (fun () -> push "resource_closed");
             ignore
               (Rt.Async_rt.spawn sc (fun () ->
                    Fun.protect
                      ~finally:(fun () -> push "child_stopped")
                      (fun () ->
                        Rt.Async_rt.sleep_seconds 10.0;
                        ())));
             Rt.Async_rt.yield ();
             raise Scope_boom))
   with Scope_boom -> ());
  Alcotest.(check (list string))
    "spawned child fiber stops before earlier outer resource closes"
    [ "child_stopped"; "resource_closed" ] !log

let test_uncancelable_cleanup_shield () =
  let cleanup_done = ref false in
  let result =
    Rt.Async_rt.run_test (fun () ->
        Rt.Async_rt.race
          (fun () ->
            Rt.Async_rt.sleep_seconds 0.05;
            "winner")
          (fun () ->
            Rt.Scope_rt.run (fun sc ->
                Rt.Scope_rt.on_exit sc (fun () ->
                    Rt.Async_rt.sleep_seconds 0.2;
                    cleanup_done := true);
                ());
            "loser"))
  in
  Alcotest.(check string) "race winner completes" "winner" result;
  Alcotest.(check bool)
    "async cleanup inside Scope.onExit completes despite outer race cancel"
    true !cleanup_done

let test_cancel_sentinel_not_swallowed () =
  let abort_ran = ref false in
  let task_cancelled = ref false in
  Rt.Async_rt.run_test (fun () ->
      Rt.Scope_rt.run (fun sc ->
          let pid = Rt.Fiber_ctx.fresh_prompt_id () in
          let task =
            Rt.Async_rt.spawn sc (fun () ->
                Rt.Evv.with_abort_prompt ~prompt_id:pid
                  ~on_abort:(fun _ _ -> abort_ran := true)
                  (fun () ->
                    Rt.Async_rt.sleep_seconds 10.0;
                    ()))
          in
          Rt.Async_rt.sleep_ms 1.0;
          Rt.Async_rt.task_cancel task;
          task_cancelled := Rt.Async_rt.task_poll task = None));
  Alcotest.(check bool)
    "Fail abort handler never catches Async cancellation sentinel" false
    !abort_ran;
  Alcotest.(check bool) "cancelled task remains Cancelled" true
    !task_cancelled;
  let race_abort_ran = ref false in
  let loser_completed = ref false in
  let winner =
    Rt.Async_rt.run_test (fun () ->
        Rt.Async_rt.race
          (fun () ->
            Rt.Async_rt.sleep_seconds 0.05;
            "winner")
          (fun () ->
            Rt.Evv.with_abort_prompt
              ~prompt_id:(Rt.Fiber_ctx.fresh_prompt_id ())
              ~on_abort:(fun _ _ -> race_abort_ran := true; "aborted")
              (fun () ->
                Rt.Async_rt.sleep_seconds 10.0;
                loser_completed := true;
                "loser")))
  in
  Alcotest.(check string) "race resolves to the surviving branch" "winner"
    winner;
  Alcotest.(check bool)
    "Fail abort handler did not catch race cancellation of loser" false
    !race_abort_ran;
  Alcotest.(check bool) "cancelled race loser never completes its body" false
    !loser_completed

let test_double_fault () =
  let primary = Failure "primary" in
  let secondary = Failure "secondary" in
  let logged = ref [] in
  let saved = !(Rt.Kernel_state.cleanup_fault_log) in
  Rt.Kernel_state.cleanup_fault_log := (fun exn -> logged := exn :: !logged);
  Fun.protect
    ~finally:(fun () -> Rt.Kernel_state.cleanup_fault_log := saved)
    (fun () ->
      let raised =
        match
          Rt.Scope_rt.run (fun sc ->
              Rt.Scope_rt.on_exit sc (fun () -> raise secondary);
              raise primary)
        with
        | _ -> None
        | exception exn -> Some exn
      in
      match raised with
      | None -> Alcotest.fail "Scope.run swallowed the primary exception"
      | Some exn ->
          Alcotest.(check bool) "primary outcome wins" true (exn == primary));
  Alcotest.(check bool)
    "secondary cleanup fault is logged to cleanup_fault_log" true
    (List.exists (fun exn -> exn == secondary) !logged)

(* ------------------------------------------------------------------ *)
(* 4. Deterministic virtual clock & deadlock detection                *)
(* ------------------------------------------------------------------ *)

let test_virtual_clock_timeout_race () =
  let started = Unix.gettimeofday () in
  let result =
    Rt.Async_rt.run_test (fun () ->
        Rt.Async_rt.race
          (fun () ->
            Rt.Async_rt.sleep_seconds 30.0;
            "timeout")
          (fun () ->
            Rt.Async_rt.sleep_seconds 0.05;
            "fast"))
  in
  let elapsed = Unix.gettimeofday () -. started in
  Alcotest.(check string) "virtual clock selects the short sleep" "fast" result;
  Alcotest.(check bool) "30s virtual timeout completes under 50ms wall-clock"
    true
    (elapsed < 0.05)

let test_deadlock_detection () =
  let detected = ref false in
  (try
     ignore
       (Rt.Async_rt.run_test (fun () ->
            let p1 : int Rt.Async_rt.promise = Rt.Async_rt.promise_new () in
            let p2 : int Rt.Async_rt.promise = Rt.Async_rt.promise_new () in
            Rt.Async_rt.both
              (fun () -> Rt.Async_rt.promise_await p1)
              (fun () -> Rt.Async_rt.promise_await p2)))
   with Rt.Async_rt.DeadlockDetected -> detected := true);
  Alcotest.(check bool)
    "mutual Promise.await deadlock deterministically raises DeadlockDetected"
    true !detected

(* ------------------------------------------------------------------ *)
(* 5. Constant-stack tail recursion & Debug_todo suspension           *)
(* ------------------------------------------------------------------ *)

let test_tail_recursion_constant_stack () =
  let countdown_sym = key ~ns:Symbol.Ns_def "countdown" in
  let n_binder = bind "n" any_ty in
  let pred_sym = key "pred" in
  let nat_ty = CTyCon (nat_sym, [], []) in
  let branches =
    [
      {
        ctor_sym = nat_zero_sym;
        bound_vars = [];
        rhs = CLit (Literal.LNat Z.zero);
      };
      {
        ctor_sym = nat_succ_sym;
        bound_vars = [ (pred_sym, QOmega, nat_ty) ];
        rhs = CApp (CGlobal (countdown_sym, []), QOmega, CVar pred_sym);
      };
    ]
  in
  let match_term =
    CMatch
      {
        scrut = CVar n_binder.var;
        scrut_ty = nat_ty;
        motive = any_ty;
        branches;
        impossible_ctors = [];
      }
  in
  let body = CLam (n_binder, match_term) in
  let m =
    module_of
      [ runtime_def countdown_sym (arrow n_binder nat_ty) body ]
  in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let result =
    Vm_eval.eval_fun vm countdown_sym
      [| Obj.repr (Z.of_int 50000) |]
  in
  Alcotest.(check bool) "50,000 tail-recursive steps reach zero" true
    (Z.equal (Obj.obj result) Z.zero)

let test_debug_todo_suspension () =
  let todo_sym = key ~ns:Symbol.Ns_def "todo_fn" in
  let u = bind "u" any_ty in
  let body =
    CLam
      ( u,
        CIntrinsic
          ( Intrinsic_id.Debug_todo,
            [],
            [ CLit (Literal.LString "fill me") ] ) )
  in
  let m = module_of [ runtime_def todo_sym (arrow u any_ty) body ] in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let step =
    Sym_cell.run_step (fun () ->
        Vm_eval.eval_fun vm todo_sym [| Obj.repr () |])
  in
  match step with
  | Sym_cell.Step_suspend (k, Sym_cell.TodoReached info) ->
      Alcotest.(check string) "todo suspends with its message" "fill me"
        info.Sym_cell.tr_msg;
      let resumed =
        Effect.Deep.continue k (Obj.repr "supplied")
      in
      (match resumed with
      | Sym_cell.Step_return v ->
          Alcotest.(check string) "todo resumes with supplied value"
            "supplied" (Obj.obj v)
      | Sym_cell.Step_exn (exn, _) ->
          Alcotest.failf "resuming Debug_todo raised %s"
            (Printexc.to_string exn)
      | Sym_cell.Step_suspend _ ->
          Alcotest.fail "unexpected second suspension after resume")
  | Sym_cell.Step_return _ -> Alcotest.fail "Debug_todo did not suspend"
  | Sym_cell.Step_exn (exn, _) ->
      Alcotest.failf "Debug_todo raised %s" (Printexc.to_string exn)
  | Sym_cell.Step_suspend (_, Sym_cell.StaleDef _) ->
      Alcotest.fail "expected TodoReached suspension"
  | Sym_cell.Step_suspend (_, Sym_cell.StaleFrameCall _) ->
      Alcotest.fail "expected TodoReached suspension"

(* ------------------------------------------------------------------ *)

let test_tier3_non_id_return_and_reentrant () =
  let nat_add a b = CIntrinsic (Intrinsic_id.Nat_add, [], [ a; b ]) in
  let make_handle h body ret_var ret_body =
    CHandle { handlers = [ h ]; body; body_ty = any_ty; ans_ty = any_ty; ret_var; ret_body }
  in
  let eff_sym = key ~ns:Symbol.Ns_def "YieldR" in
  let r_a = key "rv" in
  let ret_a = nat_add (CVar r_a) (CLit (Literal.LNat (Z.of_int 100))) in
  (* Case A: aborting Tier 3 op returns AnsTy directly without running ret_expr. *)
  let p_a = key "pa" and k_a = key "ka" in
  let h_abort =
    {
      tier = HTier_ctl_scoped;
      eff_sym;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (p_a, any_ty) ];
            k_mode = KScoped (k_a, any_ty);
            body = nat_add (CVar p_a) (CLit (Literal.LNat (Z.of_int 5)));
          };
        ];
    }
  in
  let body_a =
    make_handle h_abort
      (CPerform { eff_sym; eff_args = []; op_idx = 0; args = [ CLit (Literal.LNat (Z.of_int 7)) ] })
      r_a ret_a
  in
  let run_a = key ~ns:Symbol.Ns_def "run_tier3_abort_nonid" in
  let ua = bind "u" any_ty in
  (* Case B: nested resumes apply ret_expr ONCE and preserve outer param register. *)
  let p_b = key "pb" and k_b = key "kb" in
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
              nat_add (CVar p_b)
                (CApp (CVar k_b, QOmega, CLit (Literal.LNat Z.zero)));
          };
        ];
    }
  in
  let r_b = key "rb" in
  let ret_b = nat_add (CVar r_b) (CLit (Literal.LNat (Z.of_int 100))) in
  let body_b =
    make_handle h_nest
      (CLet
         {
           var = key "_1";
           qty = QOmega;
           ty = any_ty;
           rhs = CPerform { eff_sym; eff_args = []; op_idx = 0; args = [ CLit (Literal.LNat (Z.of_int 10)) ] };
           body =
             CLet
               {
                 var = key "_2";
                 qty = QOmega;
                 ty = any_ty;
                 rhs = CPerform { eff_sym; eff_args = []; op_idx = 0; args = [ CLit (Literal.LNat (Z.of_int 20)) ] };
                 body = CLit (Literal.LNat (Z.of_int 3));
               };
         })
      r_b ret_b
  in
  let run_b = key ~ns:Symbol.Ns_def "run_tier3_nest_nonid" in
  let ub = bind "u" any_ty in
  let m =
    module_of
      [
        runtime_def run_a (arrow ua any_ty) (CLam (ua, body_a));
        runtime_def run_b (arrow ub any_ty) (CLam (ub, body_b));
      ]
  in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let va = Vm_eval.eval_fun vm run_a [| Obj.repr () |] in
  Alcotest.(check bool) "Tier 3 non-resuming op skips ret_expr (7 + 5 = 12)" true
    (Z.equal (Obj.obj va) (Z.of_int 12));
  let vb = Vm_eval.eval_fun vm run_b [| Obj.repr () |] in
  (* 10 + (20 + (3 + 100)) = 133; if ret_expr ran twice or p_b clobbered, would fail! *)
  Alcotest.(check bool) "Tier 3 nested resumes run ret_expr once and keep params (133)" true
    (Z.equal (Obj.obj vb) (Z.of_int 133))

let test_ffi_primitives_regression () =
  (* 1. Async_both actually runs concurrently (promise handshake between branches). *)
  let p_var = key "prom" in
  let u1 = bind "u1" any_ty and u2 = bind "u2" any_ty and u_top = bind "ut" any_ty in
  let both_body =
    CLet
      {
        var = p_var;
        qty = QOmega;
        ty = any_ty;
        rhs = CIntrinsic (Intrinsic_id.Async_promise_new, [], [ CLit LUnit ]);
        body =
          CIntrinsic
            ( Intrinsic_id.Async_both,
              [],
              [
                CLam (u1, CIntrinsic (Intrinsic_id.Async_promise_await, [], [ CVar p_var; CLit LUnit ]));
                CLam
                  ( u2,
                    CLet
                      {
                        var = key "_f";
                        qty = QOmega;
                        ty = any_ty;
                        rhs =
                          CIntrinsic
                            ( Intrinsic_id.Async_promise_fulfill,
                              [],
                              [ CVar p_var; CLit (Literal.LInt 42L) ] );
                        body = CLit (Literal.LInt 7L);
                      } );
              ] );
      }
  in
  let run_both = key ~ns:Symbol.Ns_def "run_both_conc" in
  (* 2. Int_div_cps zero & min_int/-1 overflow; Flt_eq NaN; Imm_bytes Nat & UTF-8; AnyBox tags. *)
  let id_ok = bind "x" any_ty in
  let div_zero =
    CIntrinsic
      ( Intrinsic_id.Int_div_cps,
        [],
        [
          CLit (Literal.LInt (-10L));
          CLit (Literal.LInt (-20L));
          CLam (id_ok, CVar id_ok.var);
          CLit (Literal.LInt 5L);
          CLit (Literal.LInt 0L);
        ] )
  in
  let div_ovf =
    CIntrinsic
      ( Intrinsic_id.Int_div_cps,
        [],
        [
          CLit (Literal.LInt (-10L));
          CLit (Literal.LInt (-20L));
          CLam (id_ok, CVar id_ok.var);
          CLit (Literal.LInt (Int64.of_int Stdlib.min_int));
          CLit (Literal.LInt (-1L));
        ] )
  in
  let nan_val =
    CIntrinsic (Intrinsic_id.Flt_div, [], [ CLit (Literal.LFloat 0.0); CLit (Literal.LFloat 0.0) ])
  in
  let nan_eq = CIntrinsic (Intrinsic_id.Flt_eq, [], [ nan_val; nan_val ]) in
  let mb = bind "mb" any_ty in
  let utf8_bad =
    let raw =
      CIntrinsic
        ( Intrinsic_id.Imm_bytes_build,
          [],
          [
            CLit (Literal.LNat (Z.of_int 2));
            CLam
              ( mb,
                CLet
                  {
                    var = key "_s0";
                    qty = QOmega;
                    ty = any_ty;
                    rhs =
                      CIntrinsic
                        ( Intrinsic_id.Mut_buf_set,
                          [],
                          [ CVar mb.var; CLit (Literal.LNat Z.zero); CLit (Literal.LNat (Z.of_int 0xFF)) ] );
                    body =
                      CIntrinsic
                        ( Intrinsic_id.Mut_buf_set,
                          [],
                          [ CVar mb.var; CLit (Literal.LNat Z.one); CLit (Literal.LNat (Z.of_int 0xFE)) ] );
                  } );
          ] )
    in
    CIntrinsic
      ( Intrinsic_id.Imm_bytes_to_utf8,
        [],
        [ CLit (Literal.LString "invalid"); CLam (id_ok, CVar id_ok.var); raw ] )
  in
  let any_mismatch =
    let bx = CIntrinsic (Intrinsic_id.Any_pack, [], [ CLit (Literal.LString "tag_int"); CLit (Literal.LInt 99L) ]) in
    CIntrinsic
      ( Intrinsic_id.Any_downcast,
        [],
        [
          CLit (Literal.LString "tag_str");
          CLit (Literal.LInt (-1L));
          CLam (id_ok, CVar id_ok.var);
          bx;
        ] )
  in
  let mk_fn name body =
    let s = key ~ns:Symbol.Ns_def name in
    let u = bind "u" any_ty in
    (s, runtime_def s (arrow u any_ty) (CLam (u, body)))
  in
  let s_dz, d_dz = mk_fn "test_dz" div_zero in
  let s_do, d_do = mk_fn "test_do" div_ovf in
  let s_nan, d_nan = mk_fn "test_nan" nan_eq in
  let s_utf, d_utf = mk_fn "test_utf" utf8_bad in
  let s_any, d_any = mk_fn "test_any" any_mismatch in
  let m =
    module_of
      [
        runtime_def run_both (arrow u_top any_ty) (CLam (u_top, both_body));
        d_dz; d_do; d_nan; d_utf; d_any;
      ]
  in
  let _env, anf = lower_test_module m in
  let vm = Vm_eval.create_vm () in
  Vm_eval.load_module vm anf;
  let pair =
    Mafuyu_runtime.Async_rt.run_test (fun () ->
        Vm_eval.eval_fun vm run_both [| Obj.repr () |])
  in
  let tup : Obj.t array = Obj.obj pair in
  Alcotest.(check int) "Async_both left awaited 42" 42 (Obj.obj tup.(0));
  Alcotest.(check int) "Async_both right returned 7" 7 (Obj.obj tup.(1));
  Alcotest.(check int) "Int_div_cps div-by-zero calls args.(0)" (-10)
    (Obj.obj (Vm_eval.eval_fun vm s_dz [| Obj.repr () |]));
  Alcotest.(check int) "Int_div_cps min_int/-1 calls args.(1)" (-20)
    (Obj.obj (Vm_eval.eval_fun vm s_do [| Obj.repr () |]));
  Alcotest.(check bool) "Flt_eq NaN == NaN is false" false
    (Bytecode.ctor_tag (Vm_eval.eval_fun vm s_nan [| Obj.repr () |]) = 1);
  Alcotest.(check string) "Imm_bytes_to_utf8 rejects invalid UTF-8" "invalid"
    (Obj.obj (Vm_eval.eval_fun vm s_utf [| Obj.repr () |]));
  Alcotest.(check int) "Any_downcast rejects mismatched TypeRep tag" (-1)
    (Obj.obj (Vm_eval.eval_fun vm s_any [| Obj.repr () |]))

let test name run = Alcotest.test_case name `Quick run

let () =
  Alcotest.run "VM & Runtime"
    [
      ( "erase",
        [
          test "QZero timing preservation, Unboxed_single and Local.run"
            (fun () ->
              test_timing_erasure ();
              test_unboxed_single_layout ();
              test_local_run_erasure ());
        ] );
      ( "handle tiers",
        [
          test "immediate handle + \\: fusion" test_handle_fusion;
          test "Tier 1 tail ops + Tier 2 abort flat bundle" test_flat_tier1_tier2;
          test "Tier 3 lexical ctl scoped continuation" test_tier3_scoped;
          test "Tier 3 non-identity return and re-entrant op isolation"
            test_tier3_non_id_return_and_reentrant;
          test "Tier 4 detached continuation adoption and resume"
            test_tier4_detached;
          test "positional CMask skip=0 and skip=1" test_cmask_positions;
        ] );
      ( "scope and async",
        [
          test "Scope.run LIFO cleanups" test_scope_lifo;
          test "spawned child stops before outer resource closes"
            test_spawn_lifo_before_resource;
          test "uncancelable cleanup shield under race" test_uncancelable_cleanup_shield;
          test "cancellation sentinel is not swallowed by Fail catch"
            test_cancel_sentinel_not_swallowed;
          test "double-fault primary wins and secondary is logged"
            test_double_fault;
        ] );
      ( "determinism",
        [
          test "virtual clock timeout race completes fast"
            test_virtual_clock_timeout_race;
          test "mutual Promise.await raises DeadlockDetected"
            test_deadlock_detection;
        ] );
      ( "vm",
        [
          test "constant-stack tail recursion" test_tail_recursion_constant_stack;
          test "Debug_todo suspends and resumes" test_debug_todo_suspension;
          test "FFI primitives: Async_both, Int_div_cps, Flt_eq NaN, UTF-8, AnyBox"
            test_ffi_primitives_regression;
        ] );
    ]
