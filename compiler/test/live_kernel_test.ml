(* Live Kernel & RPC verification: schema_epoch gates, state migration,
   restart recovery, and the JSON-RPC 2.0 session protocol. *)

module Rt = Mafuyu_runtime
module A = Anf_ir
open Core_ir

(* ------------------------------------------------------------------ *)
(* Core_ir helpers                                                     *)
(* ------------------------------------------------------------------ *)

let fake_pos =
  { Lexing.pos_fname = "live_kernel_test.mf"; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }

let dummy_span = Span.make fake_pos fake_pos

let def_sym ?(module_path = [ "KernelTest" ]) name =
  Symbol.fresh ~module_path ~ns:Symbol.Ns_def name

let local_sym ?(module_path = [ "KernelTest" ]) name =
  Symbol.fresh ~module_path ~ns:Symbol.Ns_local name

let ctor_sym parent name =
  Symbol.fresh ~module_path:[ "KernelTest" ] ~ns:(Symbol.Ns_ctor parent) name

let bind ?(qty = QOmega) ?(info = BExplicit) name ty =
  { var = local_sym name; qty; info; ty }

let scalar sym = CTyCon (sym, [], [])
let int_type = scalar (def_sym "Int")
let unit_type = scalar (def_sym "Unit")
let string_type = scalar (def_sym "String")

let nominal ?(params = []) ?(opaque = false) sym kind =
  {
    nominal_sym = sym;
    nominal_params = params;
    nominal_sort = SType (LConst 0);
    nominal_kind = kind;
    nominal_opaque = opaque;
    nominal_span = dummy_span;
  }

let mk_field ?(default = None) name ty =
  {
    field_name = name;
    field_sym = None;
    field_binder = bind name ty;
    field_default = default;
  }

let mk_ctor ?(args = []) ?(record = None) sym ret =
  {
    ctor_sym = sym;
    ctor_implicits = [];
    ctor_args = args;
    ctor_record = record;
    ctor_ret = ret;
  }

let def_term ?(intrinsic = None) ?(body = None) sym ty =
  {
    def_sym = sym;
    def_ty = ty;
    def_body = body;
    def_eff = empty_row;
    def_transparent = true;
    def_is_value = false;
    def_intrinsic = intrinsic;
    def_span = dummy_span;
  }

(* ------------------------------------------------------------------ *)
(* Anf_ir helpers                                                      *)
(* ------------------------------------------------------------------ *)

let fresh name = local_sym name
let int_atom n = A.ALit (Literal.LInt (Int64.of_int n))
let str_atom s = A.ALit (Literal.LString s)
let unit_atom = A.ALit Literal.LUnit
let var v = A.AVar v
let intr id args = A.CIntrinsic (id, args)

let call_global sym abi args =
  A.CCall { fn = A.AGlobal (sym, abi); args; is_tail = false }

let let_ name comp body =
  let v = fresh name in
  A.ALet (v, comp, body v)

let expr_call sym abi args =
  let_ "callres" (call_global sym abi args) (fun v -> A.AReturn (var v))

let body_add_int x delta =
  let_ "sum" (intr Intrinsic_id.Int_add_wrap [ var x; int_atom delta ])
    (fun v -> A.AReturn (var v))

let body_todo_add1 msg =
  let t = fresh "todo_val" in
  A.ALet
    ( t,
      intr Intrinsic_id.Debug_todo [ str_atom msg ],
      let_ "sum" (intr Intrinsic_id.Int_add_wrap [ var t; int_atom 1 ])
        (fun v -> A.AReturn (var v)) )

let mk_decl ?(params = []) sym abi body : A.anf_fun_decl =
  { A.sym; abi_hash = abi; params; body }

let mk_ld ?core ?nominal ?(is_total = true) ?declared_total
    ?(runtime_deps = Symbol.Set.empty)
    ?(compile_time_deps = Symbol.Set.empty)
    ?(epoch_unfolded_deps = Symbol.Set.empty) ?(layouts = []) decl =
  Live_kernel.lowered_def_of_decl ?core ?nominal ~is_total ?declared_total
    ~runtime_deps ~compile_time_deps ~epoch_unfolded_deps ~layouts decl

let mk_expr ?(type_ = int_type) ?(type_repr = "Int") ?sym expr =
  Live_kernel.lowered_expr_of_anf ?sym ~type_ ~type_repr expr

let mk_state ?(ty = None) ?(type_repr = None) sym abi init =
  Live_kernel.lowered_state_of_decl ~sym ~abi_hash:abi init
  |> fun base ->
  match (ty, type_repr) with
  | None, None -> base
  | _ -> { base with Live_kernel.ls_type = ty; ls_type_repr = type_repr }

let module_of_parts ?(funs = []) ?(states = []) ?(layouts = []) ?(nominals = [])
    ?(module_path = [ "KernelTest" ]) () =
  let anf : A.modul =
    { A.module_path; funs; states = []; layouts }
  in
  Live_kernel.lowered_module_of_anf ~states ~nominals anf

(* ------------------------------------------------------------------ *)
(* Compiler hooks harness                                              *)
(* ------------------------------------------------------------------ *)

type harness = {
  defs_tbl : (string, Live_kernel.lowered_def) Hashtbl.t;
  mods_tbl : (string, Live_kernel.lowered_module) Hashtbl.t;
  exprs_tbl : (string, Live_kernel.lowered_expr) Hashtbl.t;
  invariants : Symbol.t -> Obj.t -> (unit, string) result;
  defaults : Core_ir.tm -> Obj.t option;
  mutable recheck :
    Symbol.t list -> (Live_kernel.lowered_def list * Diagnostic.t list) option;
  renderer : Obj.t -> Core_ir.tm option -> string option;
  mutable trace : Symbol.t -> Sym_cell.trace_event -> unit;
}

let make_harness () =
  {
    defs_tbl = Hashtbl.create 16;
    mods_tbl = Hashtbl.create 16;
    exprs_tbl = Hashtbl.create 16;
    invariants = (fun _ _ -> Ok ());
    defaults = (fun _ -> None);
    recheck = (fun _ -> None);
    renderer = (fun _ _ -> None);
    trace = (fun _ _ -> ());
  }

let mod_key file source = file ^ "|" ^ source
let def_key file def_name source = file ^ "|" ^ def_name ^ "|" ^ source
let expr_key module_path source = String.concat "." module_path ^ "|" ^ source

let add_def h file def_name source ld =
  Hashtbl.replace h.defs_tbl (def_key file def_name source) ld

let add_module h file source lm =
  Hashtbl.replace h.mods_tbl (mod_key file source) lm

let add_expr h module_path source le =
  Hashtbl.replace h.exprs_tbl (expr_key module_path source) le

let hooks_for h : Live_kernel.compiler_hooks =
  {
    compile_def =
      (fun ~file ~def_name ~source ->
        match Hashtbl.find_opt h.defs_tbl (def_key file def_name source) with
        | Some ld -> Ok ld
        | None ->
            Error
              [
                Live_kernel.diag
                  ("no lowered definition for " ^ def_name ^ " / " ^ source);
              ]);
    compile_module =
      (fun ~file ~source ->
        match Hashtbl.find_opt h.mods_tbl (mod_key file source) with
        | Some lm -> Ok lm
        | None ->
            Error [ Live_kernel.diag ("no lowered module for " ^ source) ]);
    compile_expr =
      (fun ~module_path ~expr_source ->
        match
          Hashtbl.find_opt h.exprs_tbl (expr_key module_path expr_source)
        with
        | Some le -> Ok le
        | None -> (
            match int_of_string_opt (String.trim expr_source) with
            | Some n ->
                Ok (mk_expr (A.AReturn (int_atom n)))
            | None ->
                Error
                  [
                    Live_kernel.diag
                      ("no lowered expression for " ^ expr_source);
                  ]));
    recheck_defs = (fun syms -> h.recheck syms);
    check_invariants = (fun sym v -> h.invariants sym v);
    eval_default = (fun tm -> h.defaults tm);
    render_value = (fun v ty -> h.renderer v ty);
  }

let create_kernel h =
  Live_kernel.create ~hooks:(hooks_for h) ~on_trace:(fun s ev -> h.trace s ev) ()

let expect_stale name f =
  try
    let _ = f () in
    Alcotest.fail (name ^ ": expected Eff_stale_epoch_unwind")
  with exn when exn == Rt.Kernel_state.Eff_stale_epoch_unwind -> ()

let expect_status_valid cell =
  match cell.Sym_cell.version |> Atomic.get |> fun v -> v.Sym_cell.status with
  | Sym_cell.Def_valid -> true
  | Sym_cell.Def_stale _ -> false

let digest_of s = Digest.string s

let has_substring haystack needle =
  let n = String.length needle and s = String.length haystack in
  let rec go i =
    i + n <= s
    && (String.sub haystack i n = needle || go (i + 1))
  in
  go 0

(* ------------------------------------------------------------------ *)
(* Scope / state helper modules                                        *)
(* ------------------------------------------------------------------ *)

let make_state_log_cleanup_decl ~cleanup_sym ~abi ~state_sym ~state_abi =
  let marker = fresh "marker" in
  let unitp = fresh "unitp" in
  let st = A.AGlobal (state_sym, state_abi) in
  let body =
    let_ "cur" (intr Intrinsic_id.Lstate_get [ st ]) (fun cur ->
        let_ "next"
          (intr Intrinsic_id.Str_concat [ var cur; var marker ])
          (fun nxt ->
            let_ "setres"
              (intr Intrinsic_id.Lstate_set [ st; var nxt ])
              (fun _ -> A.AReturn unit_atom)))
  in
  mk_decl ~params:[ marker; unitp ] cleanup_sym abi body

let make_scope_cleanup_body_decl ~body_sym ~abi ~cleanup_sym ~cleanups =
  let sc = fresh "sc" in
  let rec register = function
    | [] ->
        let t = fresh "todo_val" in
        A.ALet
          (t, intr Intrinsic_id.Debug_todo [ str_atom "abort me" ],
           A.AReturn (var t))
    | (kind, marker) :: rest ->
        let intrinsic =
          match kind with
          | `Exit -> Intrinsic_id.Scope_on_exit
          | `Abort -> Intrinsic_id.Scope_on_abort
        in
        let_ "closure"
          (A.CMakeClosure
             { fn = cleanup_sym; captures = [ str_atom marker ] })
          (fun closure ->
            let_ "reg" (intr intrinsic [ var sc; var closure ]) (fun _ ->
                register rest))
  in
  mk_decl ~params:[ sc ] body_sym abi (register cleanups)

let expr_scope_run body_sym =
  let_ "body_fn"
    (A.CMakeClosure { fn = body_sym; captures = [] })
    (fun fn ->
      let_ "scres" (intr Intrinsic_id.Scope_run [ var fn ]) (fun v ->
          A.AReturn (var v)))

(* ------------------------------------------------------------------ *)
(* 1. Live evalDef, atomic Sym_cell swap, stale callers, totality     *)
(* ------------------------------------------------------------------ *)

let test_same_signature_hot_reload () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "live_kernel_test.ml" in
  let f_sym = def_sym "f" in
  let abi = digest_of "f-abi" in
  let x = fresh "x" in
  let ld1 = mk_ld (mk_decl ~params:[ x ] f_sym abi (body_add_int x 1)) in
  let x2 = fresh "x2" in
  let ld2 = mk_ld (mk_decl ~params:[ x2 ] f_sym abi (body_add_int x2 2)) in
  add_def h file "f" "v1" ld1;
  add_def h file "f" "v2" ld2;
  let before = Live_kernel.current_epoch () in
  let r1 = Live_kernel.eval_def k ~file ~def_name:"f" ~source:"v1" in
  Alcotest.(check bool) "initial evalDef commits" true r1.committed;
  Alcotest.(check int) "unchanged signature keeps epoch" before
    r1.schema_epoch;
  add_expr h [ "KernelTest" ] "call-f" (mk_expr (expr_call f_sym abi [ int_atom 5 ]));
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-f" with
  | Live_kernel.Expr_value { value_repr; _ } ->
      Alcotest.(check string) "v1 body runs" "6" value_repr
  | _ -> Alcotest.fail "v1 call did not return a value");
  let r2 = Live_kernel.eval_def k ~file ~def_name:"f" ~source:"v2" in
  Alcotest.(check bool) "same-signature evalDef commits" true r2.committed;
  Alcotest.(check int) "same-signature evalDef keeps epoch" before
    r2.schema_epoch;
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-f" with
  | Live_kernel.Expr_value { value_repr; _ } ->
      Alcotest.(check string) "new calls immediately observe v2 body" "7"
        value_repr
  | _ -> Alcotest.fail "v2 call did not return a value");
  (* An in-flight call keeps executing the old snapshot after the cell swap. *)
  let hold_sym = def_sym "hold" in
  let hold_abi = digest_of "hold-abi" in
  let hu = fresh "hu" in
  let hold1 =
    mk_ld (mk_decl ~params:[ hu ] hold_sym hold_abi (body_todo_add1 "pause"))
  in
  let hold2 =
    mk_ld (mk_decl ~params:[ hu ] hold_sym hold_abi (A.AReturn (int_atom 99)))
  in
  add_def h file "hold" "h1" hold1;
  add_def h file "hold" "h2" hold2;
  Alcotest.(check bool) "hold v1 commits" true
    (Live_kernel.eval_def k ~file ~def_name:"hold" ~source:"h1").committed;
  add_expr h [ "KernelTest" ] "call-hold"
    (mk_expr (expr_call hold_sym hold_abi [ unit_atom ]));
  let suspended =
    match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-hold" with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "hold v1 did not suspend"
  in
  Alcotest.(check bool) "hold v2 commits" true
    (Live_kernel.eval_def k ~file ~def_name:"hold" ~source:"h2").committed;
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-hold" with
  | Live_kernel.Expr_value { value_repr; _ } ->
      Alcotest.(check string) "fresh call after swap uses v2" "99" value_repr
  | _ -> Alcotest.fail "fresh hold call did not return");
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"SupplyValue" ~arg_expr:"10" ()
   with
  | Live_kernel.Restart_done v ->
      Alcotest.(check int) "in-flight old frame resumes old body (10 + 1)" 11
        (Obj.obj v : int)
  | _ -> Alcotest.fail "old in-flight continuation did not complete");
  let cell =
    Option.get (Sym_cell.Registry.find k.vm.vm_registry f_sym)
  in
  Alcotest.(check bool) "cell has a single atomic valid snapshot" true
    (expect_status_valid cell)

let test_abi_change_marks_downstream_stale () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "live_kernel_test.ml" in
  let callee = def_sym "callee" in
  let caller = def_sym "caller" in
  let abi1 = digest_of "callee-abi-1" in
  let abi2 = digest_of "callee-abi-2" in
  let caller_abi = digest_of "caller-abi" in
  let cu = fresh "cu" in
  let bu = fresh "bu" in
  let callee1 =
    mk_ld (mk_decl ~params:[ cu ] callee abi1 (A.AReturn (int_atom 1)))
  in
  let callee2 =
    mk_ld (mk_decl ~params:[ cu ] callee abi2 (A.AReturn (int_atom 2)))
  in
  let caller_ld =
    mk_ld
      (mk_decl ~params:[ bu ] caller caller_abi
         (expr_call callee abi1 [ unit_atom ]))
  in
  add_def h file "callee" "v1" callee1;
  add_def h file "callee" "v2" callee2;
  add_def h file "caller" "v1" caller_ld;
  ignore (Live_kernel.eval_def k ~file ~def_name:"callee" ~source:"v1");
  ignore (Live_kernel.eval_def k ~file ~def_name:"caller" ~source:"v1");
  add_expr h [ "KernelTest" ] "call-caller"
    (mk_expr (expr_call caller caller_abi [ unit_atom ]));
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-caller" with
  | Live_kernel.Expr_value { value_repr; _ } ->
      Alcotest.(check string) "caller v1 calls callee v1" "1" value_repr
  | _ -> Alcotest.fail "caller v1 did not return");
  let r =
    Live_kernel.eval_def k ~file ~def_name:"callee" ~source:"v2"
  in
  Alcotest.(check bool) "abi change commits callee" true r.committed;
  Alcotest.(check bool) "downstream caller reported stale"
    true
    (List.length r.stale > 0);
  let caller_cell =
    Option.get (Sym_cell.Registry.find k.vm.vm_registry caller)
  in
  Alcotest.(check bool) "caller cell is marked Def_stale" false
    (expect_status_valid caller_cell);
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-caller" with
  | Live_kernel.Expr_suspended rec_ ->
      let view = Restart_mgr.view k.restarts rec_ in
      Alcotest.(check string) "stale caller suspends with StaleDef"
        "StaleDef" view.Restart_mgr.reason
  | _ -> Alcotest.fail "calling stale caller did not suspend");
  add_expr h [ "KernelTest" ] "call-old-ref"
    (mk_expr (expr_call callee abi1 [ unit_atom ]));
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-old-ref" with
  | Live_kernel.Expr_suspended rec_ ->
      let view = Restart_mgr.view k.restarts rec_ in
      Alcotest.(check string) "old direct call suspends with StaleFrameCall"
        "StaleFrameCall" view.Restart_mgr.reason
  | _ -> Alcotest.fail "old frame reference did not suspend")

let test_recheck_hook_recompiles_downstream () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "live_kernel_test.ml" in
  let callee = def_sym "callee" in
  let caller = def_sym "caller" in
  let abi1 = digest_of "r-callee-abi-1" in
  let abi2 = digest_of "r-callee-abi-2" in
  let caller_abi = digest_of "r-caller-abi" in
  let cu = fresh "cu" in
  let bu = fresh "bu" in
  let callee1 =
    mk_ld (mk_decl ~params:[ cu ] callee abi1 (A.AReturn (int_atom 3)))
  in
  let callee2 =
    mk_ld (mk_decl ~params:[ cu ] callee abi2 (A.AReturn (int_atom 4)))
  in
  let caller1 =
    mk_ld
      (mk_decl ~params:[ bu ] caller caller_abi
         (expr_call callee abi1 [ unit_atom ]))
  in
  let caller2 =
    mk_ld
      (mk_decl ~params:[ bu ] caller caller_abi
         (expr_call callee abi2 [ unit_atom ]))
  in
  add_def h file "callee" "v1" callee1;
  add_def h file "callee" "v2" callee2;
  add_def h file "caller" "v1" caller1;
  ignore (Live_kernel.eval_def k ~file ~def_name:"callee" ~source:"v1");
  ignore (Live_kernel.eval_def k ~file ~def_name:"caller" ~source:"v1");
  h.recheck <-
    (fun syms ->
      if List.exists (fun s -> Symbol.equal s caller) syms then
        Some ([ caller2 ], [])
      else None);
  let r = Live_kernel.eval_def k ~file ~def_name:"callee" ~source:"v2" in
  Alcotest.(check bool) "recheck transaction commits" true r.committed;
  Alcotest.(check int) "recheck publishes no stale diagnostics" 0
    (List.length r.stale);
  Alcotest.(check bool) "updated list contains recompiled caller" true
    (List.exists
       (fun name -> String.equal name (Symbol.qualified caller))
       r.updated);
  add_expr h [ "KernelTest" ] "call-caller-r"
    (mk_expr (expr_call caller caller_abi [ unit_atom ]));
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-caller-r" with
  | Live_kernel.Expr_value { value_repr; _ } ->
      Alcotest.(check string) "recompiled caller links new callee" "4"
        value_repr
  | _ -> Alcotest.fail "recompiled caller did not return")

let test_compile_time_unfold_bumps_epoch () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "live_kernel_test.ml" in
  let dep = def_sym "dep" in
  let user = def_sym "user" in
  let dep_abi = digest_of "dep-abi" in
  let user_abi = digest_of "user-abi" in
  let dep1 = mk_ld (mk_decl dep dep_abi (A.AReturn (int_atom 1))) in
  let dep2 = mk_ld (mk_decl dep dep_abi (A.AReturn (int_atom 2))) in
  let user_ld =
    mk_ld ~compile_time_deps:(Symbol.Set.singleton dep)
      ~epoch_unfolded_deps:(Symbol.Set.singleton dep)
      (mk_decl user user_abi (A.AReturn (int_atom 7)))
  in
  add_def h file "dep" "v1" dep1;
  add_def h file "dep" "v2" dep2;
  add_def h file "user" "v1" user_ld;
  ignore (Live_kernel.eval_def k ~file ~def_name:"dep" ~source:"v1");
  ignore (Live_kernel.eval_def k ~file ~def_name:"user" ~source:"v1");
  Alcotest.(check bool) "dep is in sticky epoch_unfolded_defs" true
    (Live_graph.is_epoch_unfolded k.graph dep);
  let before = Live_kernel.current_epoch () in
  let r = Live_kernel.eval_def k ~file ~def_name:"dep" ~source:"v2" in
  Alcotest.(check bool) "compile-time dep change commits" true r.committed;
  Alcotest.(check int) "sticky definitional hash change bumps schema_epoch"
    (before + 1) r.schema_epoch;
  Alcotest.(check bool) "compile-time dependent marked stale" true
    (List.length r.stale > 0);
  let user_cell =
    Option.get (Sym_cell.Registry.find k.vm.vm_registry user)
  in
  Alcotest.(check bool) "dependent cell is Def_stale" false
    (expect_status_valid user_cell)

let test_totality_gate_transactional () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "live_kernel_test.ml" in
  let f_sym = def_sym "total_f" in
  let abi = digest_of "total-f-abi" in
  let x = fresh "x" in
  let good = mk_ld (mk_decl ~params:[ x ] f_sym abi (body_add_int x 1)) in
  let bad =
    mk_ld ~is_total:false
      (mk_decl f_sym abi (A.AReturn (int_atom 0)))
  in
  add_def h file "total_f" "good" good;
  add_def h file "total_f" "bad" bad;
  ignore (Live_kernel.eval_def k ~file ~def_name:"total_f" ~source:"good");
  add_expr h [ "KernelTest" ] "call-total"
    (mk_expr (expr_call f_sym abi [ int_atom 5 ]));
  let epoch_before = Live_kernel.current_epoch () in
  let r =
    Live_kernel.eval_def k ~file ~def_name:"total_f" ~source:"bad"
  in
  Alcotest.(check bool) "non-total update rejected" false r.committed;
  Alcotest.(check bool) "rejection carries Totality diagnostic" true
    (List.exists
       (fun (d : Diagnostic.t) -> d.Diagnostic.stage = Diagnostic.Totality)
       r.errors);
  Alcotest.(check int) "failed transaction does not bump epoch" epoch_before
    (Live_kernel.current_epoch ());
  (match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-total" with
  | Live_kernel.Expr_value { value_repr; _ } ->
      Alcotest.(check string) "previous cell stays runnable and untouched" "6"
        value_repr
  | _ -> Alcotest.fail "previous total definition was lost");
  let cell =
    Option.get (Sym_cell.Registry.find k.vm.vm_registry f_sym)
  in
  Alcotest.(check bool) "cell remains Def_valid" true
    (expect_status_valid cell)

(* ------------------------------------------------------------------ *)
(* 2. schema_epoch triggers, sweep, and five runtime gates             *)
(* ------------------------------------------------------------------ *)

let test_nominal_change_sweeps_async () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "live_kernel_test.ml" in
  let s_sym = def_sym "S" in
  let nom1 = nominal s_sym (Struct [ mk_field "x" int_type ]) in
  let nom2 =
    nominal s_sym (Struct [ mk_field "x" int_type; mk_field "y" int_type ])
  in
  add_def h file "S" "n1" (Live_kernel.lowered_def_of_nominal nom1);
  add_def h file "S" "n2" (Live_kernel.lowered_def_of_nominal nom2);
  let r0 = Live_kernel.eval_def k ~file ~def_name:"S" ~source:"n1" in
  Alcotest.(check bool) "initial nominal commit" true r0.committed;
  let epoch_before = Live_kernel.current_epoch () in
  let before_poll, r, stale_exn =
    Rt.Async_rt.run_test (fun () ->
        Rt.Scope_rt.run (fun sc ->
            let p : int Rt.Async_rt.Promise.t =
              Rt.Async_rt.Promise.create ()
            in
            let task =
              Rt.Async_rt.spawn sc (fun () -> Rt.Async_rt.Promise.await p)
            in
            Rt.Async_rt.yield ();
            let before_poll = Rt.Async_rt.Task.poll task in
            let r =
              Live_kernel.eval_def k ~file ~def_name:"S" ~source:"n2"
            in
            Rt.Async_rt.yield ();
            let stale_exn =
              try
                ignore (Rt.Async_rt.Task.await task);
                None
              with exn -> Some exn
            in
            (before_poll, r, stale_exn)))
  in
  Alcotest.(check bool) "async task was suspended before bump" true
    (before_poll = None);
  Alcotest.(check bool) "nominal layout change commits" true r.committed;
  Alcotest.(check int) "nominal layout change bumps schema_epoch" (epoch_before + 1)
    r.schema_epoch;
  (match stale_exn with
  | Some exn when exn == Rt.Kernel_state.Eff_stale_epoch_unwind -> ()
  | Some exn ->
      Alcotest.failf "swept task failed with %s" (Printexc.to_string exn)
  | None -> Alcotest.fail "stale suspended Async task was not cancelled")

let test_gate1_thread_spawn () =
  let epoch = Live_kernel.current_epoch () in
  let stale_ctx = Rt.Fiber_ctx.make ~birth_epoch:(epoch - 1) () in
  expect_stale "stale parent Thread_spawn" (fun () ->
      Rt.Fiber_ctx.with_current stale_ctx (fun () ->
          Rt.Thread_rt.spawn (fun () -> ())));
  let current_ctx = Rt.Fiber_ctx.make ~birth_epoch:epoch () in
  let child_epoch =
    Rt.Fiber_ctx.with_current current_ctx (fun () ->
        let d =
          Rt.Thread_rt.spawn (fun () ->
              (Rt.Fiber_ctx.current ()).Rt.Fiber_ctx.birth_epoch)
        in
        Rt.Thread_rt.join d)
  in
  Alcotest.(check int) "child inherits parent birth_epoch" epoch child_epoch

let test_gate2_scope_world_dispatch () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "gate2.ml" in
  let g_sym = def_sym "world_g" in
  let g_abi = digest_of "world-g-abi" in
  let gu = fresh "gu" in
  let g1 =
    mk_ld (mk_decl ~params:[ gu ] g_sym g_abi (A.AReturn (int_atom 1)))
  in
  let g2 =
    mk_ld (mk_decl ~params:[ gu ] g_sym g_abi (A.AReturn (int_atom 2)))
  in
  let cleanup_sym = def_sym "world_cleanup" in
  let cleanup_abi = digest_of "world-cleanup-abi" in
  let scope_body_sym = def_sym "world_scope_body" in
  let scope_body_abi = digest_of "world-scope-body-abi" in
  let raw_code = "kernel_test.record_world_dispatch" in
  let recorded = ref None in
  Ffi_bridge.register_source_stub ~raw_code (fun args ->
      recorded := Some (Obj.obj args.(0) : int);
      Obj.repr ());
  let unitp = fresh "unitp" in
  let cleanup_body =
    let_ "gv" (call_global g_sym g_abi [ unit_atom ]) (fun gv ->
        let_ "rec"
          (A.CExtOcaml { raw_code; args=[ var gv ] })
          (fun _ -> A.AReturn unit_atom))
  in
  let cleanup_decl =
    mk_decl ~params:[ unitp ] cleanup_sym cleanup_abi cleanup_body
  in
  let sc = fresh "sc" in
  let scope_body =
    let_ "cl"
      (A.CMakeClosure { fn = cleanup_sym; captures = [] })
      (fun cl ->
        let_ "reg"
          (intr Intrinsic_id.Scope_on_exit [ var sc; var cl ])
          (fun _ ->
            let t = fresh "todo_val" in
            A.ALet
              (t, intr Intrinsic_id.Debug_todo [ str_atom "world pause" ],
               A.AReturn (var t))))
  in
  let scope_decl =
    mk_decl ~params:[ sc ] scope_body_sym scope_body_abi scope_body
  in
  let g1_decl = Option.get g1.Live_kernel.ld_decl in
  let anf : A.modul =
    {
      A.module_path = [ "KernelTest" ];
      funs = [ g1_decl; cleanup_decl; scope_decl ];
      states = [];
      layouts = [];
    }
  in
  let lm = Live_kernel.lowered_module_of_anf anf in
  add_module h file "m1" lm;
  add_def h file "world_g" "g2" g2;
  let r0 = Live_kernel.reload_module k ~file ~source:"m1" in
  Alcotest.(check bool) "gate2 module loaded" true r0.committed;
  add_expr h [ "KernelTest" ] "scope-world"
    (mk_expr (expr_scope_run scope_body_sym) ~type_repr:"Int");
  let suspended =
    match Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"scope-world" with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "gate2 expression did not suspend"
  in
  Alcotest.(check bool) "g updated same ABI" true
    (Live_kernel.eval_def k ~file ~def_name:"world_g" ~source:"g2").committed;
  ignore (Live_graph.advance_schema_epoch ());
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"AbortTask" ()
   with
  | Live_kernel.Restart_aborted -> ()
  | _ -> Alcotest.fail "AbortTask did not abort gate2 scope");
  Alcotest.(check (option int)) "cleanup schedules from old world snapshot"
    (Some 1) !recorded

let test_gate2_forward_call_rejects_stale_epoch () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "gate2b.ml" in
  let g_sym = def_sym "gate2_g" in
  let abi = digest_of "gate2-g-abi" in
  let gu = fresh "gu" in
  add_def h file "gate2_g" "v1"
    (mk_ld (mk_decl ~params:[ gu ] g_sym abi (A.AReturn (int_atom 5))));
  ignore (Live_kernel.eval_def k ~file ~def_name:"gate2_g" ~source:"v1");
  let stale_ctx =
    Rt.Fiber_ctx.make ~birth_epoch:(Live_kernel.current_epoch () - 1) ()
  in
  expect_stale "cross-epoch CALL_SYM" (fun () ->
      Rt.Fiber_ctx.with_current stale_ctx (fun () ->
          Vm_eval.eval_fun k.vm g_sym [| Obj.repr () |]))

let test_gate3_state_guard_and_cleanup () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "gate3.ml" in
  let state_sym = def_sym "gate3_state" in
  let state_abi = digest_of "gate3-state-abi" in
  let cleanup_sym = def_sym "gate3_cleanup" in
  let cleanup_abi = digest_of "gate3-cleanup-abi" in
  let scope_body_sym = def_sym "gate3_scope" in
  let scope_body_abi = digest_of "gate3-scope-abi" in
  let cleanup_decl =
    make_state_log_cleanup_decl ~cleanup_sym ~abi:cleanup_abi ~state_sym
      ~state_abi
  in
  let scope_decl =
    make_scope_cleanup_body_decl ~body_sym:scope_body_sym
      ~abi:scope_body_abi ~cleanup_sym
      ~cleanups:[ (`Exit, "X") ]
  in
  let state_ls =
    mk_state state_sym state_abi (A.AReturn (str_atom "old"))
  in
  let lm =
    module_of_parts
      ~funs:[ cleanup_decl; scope_decl ]
      ~states:[ state_ls ] ()
  in
  add_module h file "m1" lm;
  let r = Live_kernel.reload_module k ~file ~source:"m1" in
  Alcotest.(check bool) "gate3 module loaded" true r.committed;
  let get_expr =
    let_ "v"
      (intr Intrinsic_id.Lstate_get [ A.AGlobal (state_sym, state_abi) ])
      (fun v -> A.AReturn (var v))
  in
  let set_expr =
    let_ "u"
      (intr Intrinsic_id.Lstate_set
         [ A.AGlobal (state_sym, state_abi); str_atom "new" ])
      (fun _ -> A.AReturn unit_atom)
  in
  let stale_ctx =
    Rt.Fiber_ctx.make ~birth_epoch:(Live_kernel.current_epoch () - 1) ()
  in
  expect_stale "Gate 3 Lstate_get" (fun () ->
      Rt.Fiber_ctx.with_current stale_ctx (fun () ->
          ignore (Vm_eval.eval_expr k.vm get_expr)));
  expect_stale "Gate 3 Lstate_set" (fun () ->
      Rt.Fiber_ctx.with_current stale_ctx (fun () ->
          ignore (Vm_eval.eval_expr k.vm set_expr)));
  Alcotest.(check string) "stale direct state writes left value untouched"
    "old"
    (Obj.obj (Option.get (State_store.get_value k.store state_sym)) : string);
  (* Old-epoch Scope cleanup must run once, be denied state write, and log. *)
  add_expr h [ "KernelTest" ] "scope-state-guard"
    (mk_expr (expr_scope_run scope_body_sym));
  let suspended =
    match
      Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"scope-state-guard"
    with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "gate3 scope did not suspend"
  in
  ignore (Live_graph.advance_schema_epoch ());
  let faults = ref [] in
  let old_log = !(Rt.Kernel_state.cleanup_fault_log) in
  Rt.Kernel_state.cleanup_fault_log := (fun exn -> faults := exn :: !faults);
  let outcome =
    Fun.protect
      ~finally:(fun () -> Rt.Kernel_state.cleanup_fault_log := old_log)
      (fun () ->
        Live_kernel.invoke_restart k
          ~suspension_id:suspended.Restart_mgr.r_id ~restart_id:"AbortTask" ())
  in
  (match outcome with
  | Live_kernel.Restart_aborted -> ()
  | _ -> Alcotest.fail "gate3 AbortTask did not abort");
  Alcotest.(check int) "old cleanup executed exactly once" 1
    (List.length !faults);
  (match !faults with
  | [ exn ] when exn == Rt.Kernel_state.Eff_stale_epoch_unwind -> ()
  | _ -> Alcotest.fail "old cleanup did not hit Gate 3 stale-epoch guard");
  Alcotest.(check string) "Gate 3 blocked old cleanup state write" "old"
    (Obj.obj (Option.get (State_store.get_value k.store state_sym)) : string)

let test_gate4_channel_guard () =
  let epoch = Live_kernel.current_epoch () in
  let ch = Rt.Thread_rt.bounded 1 in
  let cur_ctx = Rt.Fiber_ctx.make ~birth_epoch:epoch () in
  Rt.Fiber_ctx.with_current cur_ctx (fun () ->
      Rt.Thread_rt.send ch (Obj.repr 7));
  let new_epoch = Rt.Kernel_state.bump_epoch () in
  let old_ctx = Rt.Fiber_ctx.make ~birth_epoch:epoch () in
  let new_ctx = Rt.Fiber_ctx.make ~birth_epoch:new_epoch () in
  expect_stale "Gate 4 old ctx send" (fun () ->
      Rt.Fiber_ctx.with_current old_ctx (fun () ->
          Rt.Thread_rt.send ch (Obj.repr 8)));
  expect_stale "Gate 4 old ctx recv" (fun () ->
      Rt.Fiber_ctx.with_current old_ctx (fun () ->
          Rt.Thread_rt.recv ch));
  expect_stale "Gate 4 new epoch send to old channel" (fun () ->
      Rt.Fiber_ctx.with_current new_ctx (fun () ->
          Rt.Thread_rt.send ch (Obj.repr 9)));
  expect_stale "Gate 4 new epoch recv from old channel" (fun () ->
      Rt.Fiber_ctx.with_current new_ctx (fun () ->
          Rt.Thread_rt.recv ch))

let test_gate5_continuation_stale_resume () =
  let eff_sym = 901337 in
  let raw_ref = ref None in
  let epoch = Live_kernel.current_epoch () in
  let ctx = Rt.Fiber_ctx.make ~birth_epoch:epoch () in
  Rt.Fiber_ctx.with_current ctx (fun () ->
      let entry = Rt.Evv.make_deep_entry ~eff_sym () in
      ignore
        (Rt.Evv.with_bundle [ entry ] (fun () ->
             Rt.Evv.with_deep_prompt ~entry ~auto_cancel:false
               ~on_op:(fun _ _ raw ->
                 raw_ref := Some raw;
                 Obj.repr ())
               (fun () ->
                 Rt.Evv.perform ~eff_sym ~op_idx:0 ~args:[||]))));
  let raw =
    match !raw_ref with
    | Some r -> r
    | None -> Alcotest.fail "deep handler did not capture continuation"
  in
  ignore (Rt.Kernel_state.bump_epoch ());
  let cont : Rt.Evv.continuation = { Rt.Evv.raw = raw } in
  let resumed = Rt.Scope_rt.try_resume cont (Obj.repr 0) in
  Alcotest.(check bool) "cross-epoch Continuation.try_resume returns None"
    true
    (resumed = None);
  Alcotest.(check bool) "stale residual continuation stack cancelled" true
    (Rt.Evv.Raw_cont.is_consumed raw)

(* ------------------------------------------------------------------ *)
(* 3. StateValue validation, four migration branches, state store      *)
(* ------------------------------------------------------------------ *)

let test_state_value_validator () =
  let array_sym = def_sym "Array" in
  let tree_sym = def_sym "Tree" in
  let tree_ty = CTyCon (tree_sym, [], []) in
  let tree_nom =
    nominal tree_sym
      (Struct
         [
           mk_field "label" string_type;
           mk_field "children" (CTyCon (array_sym, [], [ tree_ty ]));
         ])
  in
  let shape_sym = def_sym "Shape" in
  let shape_ty = CTyCon (shape_sym, [], []) in
  let circle_sym = ctor_sym shape_sym "Circle" in
  let empty_sym = ctor_sym shape_sym "Empty" in
  let arg = bind "radius" int_type in
  let shape_nom =
    nominal shape_sym
      (Enum
         [
           mk_ctor ~args:[ arg ] circle_sym shape_ty;
           mk_ctor empty_sym shape_ty;
         ])
  in
  let bad_sym = def_sym "BadStruct" in
  let bad_nom =
    nominal bad_sym
      (Struct
         [
           mk_field "fn"
             (CPi (bind "x" int_type, empty_row, int_type));
         ])
  in
  let local_sym_nom = def_sym "Local" in
  let local_nom = nominal local_sym_nom Abstract in
  let async_sym_nom = def_sym "Async" in
  let async_nom = nominal async_sym_nom Abstract in
  let env = Core_env.empty [ "KernelTest" ] in
  let env = Core_env.register_nominal env tree_nom in
  let env = Core_env.register_nominal env shape_nom in
  let env = Core_env.register_nominal env bad_nom in
  let env = Core_env.register_nominal env local_nom in
  let env = Core_env.register_nominal env async_nom in
  let ok name ty =
    match State_store.validate_state_type env ty with
    | Ok () -> ()
    | Error msg ->
        Alcotest.failf "StateValue should accept %s: %s" name msg
  in
  let reject name ty =
    match State_store.validate_state_type env ty with
    | Error _ -> ()
    | Ok () ->
        Alcotest.failf "StateValue should reject %s" name
  in
  List.iter
    (fun name -> ok ("scalar " ^ name) (scalar (def_sym name)))
    [ "Unit"; "Bool"; "Nat"; "Int"; "Float"; "Char"; "String"; "ImmBytes" ];
  ok "Array Int" (CTyCon (array_sym, [], [ int_type ]));
  ok "tuple" (CTupleTy [ int_type; string_type; tree_ty ]);
  ok "recursive struct Tree" tree_ty;
  ok "enum Shape" shape_ty;
  ok "persistent Set Int" (CTyCon (def_sym "Set", [], [ int_type ]));
  ok "numeric Tensor Int" (CTyCon (def_sym "Tensor", [], [ int_type ]));
  reject "function closure"
    (CPi (bind "x" int_type, empty_row, int_type));
  reject "struct containing closure"
    (CTyCon (bad_sym, [], []));
  reject "Local handle" (CTyCon (local_sym_nom, [], []));
  reject "Async handle" (CTyCon (async_sym_nom, [], []));
  List.iter
    (fun name ->
      reject (name ^ " handle") (CTyCon (def_sym name, [], [])))
    [
      "Cell";
      "Ref";
      "Scope";
      "Channel";
      "Domain";
      "Task";
      "Continuation";
      "Boundary";
      "MutVec";
      "Bytes";
      "Slice";
      "AnyBox";
      "SendAnyBox";
      "AsyncMutex";
      "AsyncQueue";
      "AsyncPromise";
    ]

let test_migration_four_branches () =
  let contract ~layout ~rev ~nonrev =
    Live_graph.contract_of_hashes
      ~layout_hash:(digest_of layout)
      ~reverifiable_hash:(digest_of rev)
      ~non_reverifiable_hash:(digest_of nonrev)
  in
  let v = Obj.repr 5 in
  (* Branch 1: identical contract -> retain verbatim. *)
  let c1 = contract ~layout:"L" ~rev:"R" ~nonrev:"N" in
  (match
     Migrate_engine.migrate ~type_name:"T" ~old_contract:c1
       ~new_contract:c1 v
   with
  | Migrate_engine.Retained v' ->
      Alcotest.(check bool) "unchanged contract retains identical value" true
        (v' == v)
  | _ -> Alcotest.fail "unchanged contract did not retain value");
  (* Branch 2: non-reverifiable contract changed -> explicit migrator. *)
  let c2_old = contract ~layout:"L" ~rev:"R" ~nonrev:"N1" in
  let c2_new = contract ~layout:"L" ~rev:"R" ~nonrev:"N2" in
  Alcotest.(check bool) "non-reverifiable classified"
    true
    (Migrate_engine.classify c2_old c2_new
    = Migrate_engine.Non_reverifiable_changed);
  (match
     Migrate_engine.migrate ~type_name:"T" ~old_contract:c2_old
       ~new_contract:c2_new v
   with
  | Migrate_engine.Prompt p ->
      Alcotest.(check bool) "prompt identifies non-reverifiable branch" true
        (p.Migrate_engine.prompt_branch
        = Migrate_engine.Non_reverifiable_changed)
  | _ -> Alcotest.fail "missing migrator was not prompted");
  let migrated_calls = ref 0 in
  let outcome =
    Migrate_engine.migrate ~type_name:"T" ~old_contract:c2_old
      ~new_contract:c2_new
      ~migrator:(fun x ->
        incr migrated_calls;
        Obj.repr ((Obj.obj x : int) + 1))
      ~check_invariants:(fun _ -> Ok ()) v
  in
  (match outcome with
  | Migrate_engine.Migrated v' ->
      Alcotest.(check int) "explicit migrator invoked once" 1 !migrated_calls;
      Alcotest.(check int) "explicit migrator result observed" 6
        (Obj.obj v' : int)
  | _ -> Alcotest.fail "explicit migrator did not migrate");
  (* Branch 3: only reverifiable contract changed -> re-verify predicate. *)
  let c3_old = contract ~layout:"L" ~rev:"R1" ~nonrev:"N" in
  let c3_new = contract ~layout:"L" ~rev:"R2" ~nonrev:"N" in
  Alcotest.(check bool) "reverifiable classified"
    true
    (Migrate_engine.classify c3_old c3_new
    = Migrate_engine.Only_reverifiable_changed);
  (match
     Migrate_engine.migrate ~type_name:"T" ~old_contract:c3_old
       ~new_contract:c3_new
       ~check_invariants:(fun _ -> Ok ()) v
   with
  | Migrate_engine.Reverified v' ->
      Alcotest.(check bool) "passing re-verification retains value" true
        (v' == v)
  | _ -> Alcotest.fail "passing reverification did not retain");
  (match
     Migrate_engine.migrate ~type_name:"T" ~old_contract:c3_old
       ~new_contract:c3_new
       ~check_invariants:(fun _ -> Error "invariant broken") v
   with
  | Migrate_engine.Prompt p ->
      Alcotest.(check bool) "failed re-verification prompts on branch" true
        (p.Migrate_engine.prompt_branch
        = Migrate_engine.Only_reverifiable_changed)
  | _ -> Alcotest.fail "failed reverification was not prompted");
  (* Branch 4: layout changed -> automatic same-name field/default migration. *)
  let cfg_sym = def_sym "Cfg" in
  let old_nom = nominal cfg_sym (Struct [ mk_field "a" int_type ]) in
  let new_nom =
    nominal cfg_sym
      (Struct
         [
           mk_field "a" int_type;
           mk_field
             ~default:(Some (CLit (Literal.LInt 42L)))
             "b" int_type;
         ])
  in
  let old_c = Live_graph.type_contract_of_nominal old_nom in
  let new_c = Live_graph.type_contract_of_nominal new_nom in
  Alcotest.(check bool) "layout classified"
    true
    (Migrate_engine.classify old_c new_c = Migrate_engine.Layout_changed);
  let old_layout =
    Anf_ir.Boxed_struct { runtime_indices = 0; runtime_fields = 1 }
  in
  let new_layout =
    Anf_ir.Boxed_struct { runtime_indices = 0; runtime_fields = 2 }
  in
  let old_v = Obj.repr [| Obj.repr 5 |] in
  (match
     Migrate_engine.migrate ~type_name:"Cfg" ~old_contract:old_c
       ~new_contract:new_c ~old_nominal:old_nom ~new_nominal:new_nom
       ~old_layout ~new_layout old_v
   with
  | Migrate_engine.Migrated v' -> (
      match Migrate_engine.block_fields v' with
      | Some arr when Array.length arr = 2 ->
          Alcotest.(check int) "old field preserved" 5
            (Obj.obj arr.(0) : int);
          Alcotest.(check int) "new field filled from default" 42
            (Obj.obj arr.(1) : int)
      | _ -> Alcotest.fail "migrated struct has wrong runtime fields")
  | _ -> Alcotest.fail "added-field layout migration did not run");
  (* Reordered fields preserve values by name. *)
  let old_nom2 =
    nominal cfg_sym
      (Struct [ mk_field "a" int_type; mk_field "b" int_type ])
  in
  let new_nom2 =
    nominal cfg_sym
      (Struct [ mk_field "b" int_type; mk_field "a" int_type ])
  in
  let old_c2 = Live_graph.type_contract_of_nominal old_nom2 in
  let new_c2 = Live_graph.type_contract_of_nominal new_nom2 in
  Alcotest.(check bool) "reordered layout classified"
    true
    (Migrate_engine.classify old_c2 new_c2 = Migrate_engine.Layout_changed);
  let old_v2 = Obj.repr [| Obj.repr 10; Obj.repr 20 |] in
  (match
     Migrate_engine.migrate ~type_name:"Cfg" ~old_contract:old_c2
       ~new_contract:new_c2 ~old_nominal:old_nom2 ~new_nominal:new_nom2
       ~old_layout:(Anf_ir.Boxed_struct { runtime_indices = 0; runtime_fields = 2 })
       ~new_layout:(Anf_ir.Boxed_struct { runtime_indices = 0; runtime_fields = 2 })
       old_v2
   with
  | Migrate_engine.Migrated v' -> (
      match Migrate_engine.block_fields v' with
      | Some arr when Array.length arr = 2 ->
          Alcotest.(check int) "reordered field b stays 20" 20
            (Obj.obj arr.(0) : int);
          Alcotest.(check int) "reordered field a stays 10" 10
            (Obj.obj arr.(1) : int)
      | _ -> Alcotest.fail "reordered struct has wrong runtime fields")
  | _ -> Alcotest.fail "reordered layout migration did not run");
  (* Enum constructor remap rewrites the tag while preserving payload. *)
  let enum_sym = def_sym "Choice" in
  let enum_ty = CTyCon (enum_sym, [], []) in
  let a_sym = ctor_sym enum_sym "A" in
  let b_sym = ctor_sym enum_sym "B" in
  let payload = bind "payload" int_type in
  let old_enum_nom =
    nominal enum_sym
      (Enum
         [
           mk_ctor ~args:[ payload ] a_sym enum_ty;
           mk_ctor b_sym enum_ty;
         ])
  in
  let new_enum_nom =
    nominal enum_sym
      (Enum
         [
           mk_ctor b_sym enum_ty;
           mk_ctor ~args:[ payload ] a_sym enum_ty;
         ])
  in
  let old_ec = Live_graph.type_contract_of_nominal old_enum_nom in
  let new_ec = Live_graph.type_contract_of_nominal new_enum_nom in
  Alcotest.(check bool) "enum layout classified"
    true
    (Migrate_engine.classify old_ec new_ec = Migrate_engine.Layout_changed);
  let old_ev =
    Bytecode.make_ctor ~tag:0 ~unboxed:false [| Obj.repr 7 |]
  in
  (match
     Migrate_engine.migrate ~type_name:"Choice" ~old_contract:old_ec
       ~new_contract:new_ec ~old_nominal:old_enum_nom
       ~new_nominal:new_enum_nom old_ev
   with
  | Migrate_engine.Migrated v' -> (
      match Migrate_engine.block_fields v' with
      | Some arr when Array.length arr = 2 ->
          Alcotest.(check int) "constructor tag remapped" 1
            (Obj.obj arr.(0) : int);
          Alcotest.(check int) "constructor payload preserved" 7
            (Obj.obj arr.(1) : int)
      | _ -> Alcotest.fail "migrated enum has wrong block shape")
  | _ -> Alcotest.fail "enum layout migration did not run")

let test_kernel_state_layout_and_nonrev_migration () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "state.ml" in
  let cfg_sym = def_sym "StateCfg" in
  let cfg_ty = CTyCon (cfg_sym, [], []) in
  let state_sym = def_sym "cfg_state" in
  let state_abi = digest_of "cfg-state-abi" in
  let nom1 = nominal cfg_sym (Struct [ mk_field "a" int_type ]) in
  let nom2 =
    nominal cfg_sym
      (Struct
         [
           mk_field "a" int_type;
           mk_field
             ~default:(Some (CLit (Literal.LInt 42L)))
             "b" int_type;
         ])
  in
  let nom3 = { nom2 with nominal_opaque = true } in
  let layout1 = Anf_ir.Boxed_struct { runtime_indices = 0; runtime_fields = 1 } in
  let layout2 = Anf_ir.Boxed_struct { runtime_indices = 0; runtime_fields = 2 } in
  let make_lm nom layout =
    let state_ls =
      mk_state ~ty:(Some cfg_ty) ~type_repr:(Some "StateCfg") state_sym
        state_abi (A.AReturn (int_atom 0))
    in
    module_of_parts ~states:[ state_ls ] ~layouts:[ (cfg_sym, layout) ]
      ~nominals:[ nom ] ()
  in
  add_module h file "s1" (make_lm nom1 layout1);
  add_module h file "s2" (make_lm nom2 layout2);
  add_module h file "s3" (make_lm nom3 layout2);
  let r1 = Live_kernel.reload_module k ~file ~source:"s1" in
  Alcotest.(check bool) "initial state module commits" true r1.committed;
  State_store.set_value k.store state_sym
    (Obj.repr [| Obj.repr 5 |]);
  let epoch_before = Live_kernel.current_epoch () in
  let r2 = Live_kernel.reload_module k ~file ~source:"s2" in
  Alcotest.(check bool) "layout migration commits" true r2.committed;
  Alcotest.(check int) "layout migration bumps schema_epoch" (epoch_before + 1)
    r2.schema_epoch;
  let migrated = Option.get (State_store.get_value k.store state_sym) in
  (match Migrate_engine.block_fields migrated with
  | Some arr when Array.length arr = 2 ->
      Alcotest.(check int) "state old field preserved" 5
        (Obj.obj arr.(0) : int);
      Alcotest.(check int) "state new field default filled" 42
        (Obj.obj arr.(1) : int)
  | _ -> Alcotest.fail "state value was not auto-migrated");
  let views = Live_kernel.inspect_state k ~state_name:"cfg_state" () in
  (match views with
  | [ view ] ->
      Alcotest.(check bool) "inspectState renders migrated fields"
        true
        (has_substring view.State_store.value_repr "5"
        && has_substring view.State_store.value_repr "42")
  | _ -> Alcotest.fail "expected one inspected state slot");
  (* Non-reverifiable change requires explicit migrator. *)
  let epoch_before_prompt = Live_kernel.current_epoch () in
  let failed = Live_kernel.reload_module k ~file ~source:"s3" in
  Alcotest.(check bool) "non-reverifiable change without migrator rejected"
    false failed.committed;
  Alcotest.(check bool) "prompt mentions migration requirement" true
    (List.exists
       (fun (d : Diagnostic.t) ->
         has_substring d.Diagnostic.message "MigrationPrompt"
         && has_substring d.Diagnostic.message "non_reverifiable")
       failed.errors);
  Alcotest.(check int) "failed migration leaves epoch unchanged"
    epoch_before_prompt
    (Live_kernel.current_epoch ());
  Live_kernel.register_migrator k cfg_sym (fun v -> v);
  let r3 = Live_kernel.reload_module k ~file ~source:"s3" in
  Alcotest.(check bool) "explicit migrator allows non-reverifiable change"
    true r3.committed;
  Alcotest.(check int) "explicit migration still bumps schema_epoch"
    (epoch_before_prompt + 1) r3.schema_epoch;
  let after = Option.get (State_store.get_value k.store state_sym) in
  (match Migrate_engine.block_fields after with
  | Some arr when Array.length arr = 2 ->
      Alcotest.(check int) "field a preserved across explicit migration" 5
        (Obj.obj arr.(0) : int);
      Alcotest.(check int) "field b preserved across explicit migration" 42
        (Obj.obj arr.(1) : int)
  | _ -> Alcotest.fail "state value lost after explicit migration")

(* ------------------------------------------------------------------ *)
(* 4. Debug_todo / RuntimeTrap suspension and Restart_mgr              *)
(* ------------------------------------------------------------------ *)

let custom_span =
  Span.make
    { Lexing.pos_fname = "live.mf"; pos_lnum = 12; pos_bol = 0; pos_cnum = 4 }
    { Lexing.pos_fname = "live.mf"; pos_lnum = 12; pos_bol = 0; pos_cnum = 9 }

let expected_custom_span = Sym_cell.format_span custom_span

let test_todo_suspension_span_and_supply () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "todo.ml" in
  let foo = def_sym "todo_fn" in
  let foo_abi = digest_of "todo-fn-abi" in
  let tu = fresh "tu" in
  let core =
    { (def_term foo unit_type) with def_span = custom_span }
  in
  let ld =
    mk_ld ~core
      (mk_decl ~params:[ tu ] foo foo_abi (body_todo_add1 "need"))
  in
  add_def h file "todo_fn" "v1" ld;
  ignore (Live_kernel.eval_def k ~file ~def_name:"todo_fn" ~source:"v1");
  let step =
    Live_kernel.with_fresh_fiber (fun () ->
        Sym_cell.run_step (fun () ->
            Vm_eval.eval_fun k.vm foo [| Obj.repr () |]))
  in
  (match step with
  | Sym_cell.Step_suspend (_, Sym_cell.TodoReached info) ->
      Alcotest.(check string) "todo message preserved" "need"
        info.Sym_cell.tr_msg;
      Alcotest.(check string) "todo carries precise def span"
        expected_custom_span info.Sym_cell.tr_span
  | _ -> Alcotest.fail "todo did not suspend");
  add_expr h [ "KernelTest" ] "call-todo"
    (mk_expr (expr_call foo foo_abi [ unit_atom ]));
  let suspended =
    match
      Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-todo"
    with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "todo expression did not suspend"
  in
  let view = Restart_mgr.view k.restarts suspended in
  Alcotest.(check string) "suspension reason is TodoReached" "TodoReached"
    view.Restart_mgr.reason;
  Alcotest.(check int) "suspension birth epoch current"
    (Live_kernel.current_epoch ())
    view.Restart_mgr.birth_epoch;
  (match view.Restart_mgr.stack with
  | top :: _ ->
      Alcotest.(check bool) "top frame is todo definition" true
        (Symbol.equal top.Sym_cell.fi_sym foo);
      Alcotest.(check string) "stack frame carries precise Span.t"
        expected_custom_span
        (Sym_cell.format_span top.Sym_cell.fi_span)
  | [] -> Alcotest.fail "suspension stack is empty");
  let kinds =
    List.map
      (fun (rd : Restart_mgr.restart_desc) ->
        (Restart_mgr.kind_string rd.Restart_mgr.kind, rd.Restart_mgr.enabled))
      view.Restart_mgr.restarts
  in
  Alcotest.(check bool) "RetryDef descriptor advertised/enabled" true
    (List.mem ("RetryDef", true) kinds);
  Alcotest.(check bool) "SupplyValue descriptor advertised/enabled" true
    (List.mem ("SupplyValue", true) kinds);
  Alcotest.(check bool) "AbortTask descriptor advertised/enabled" true
    (List.mem ("AbortTask", true) kinds);
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"SupplyValue" ~arg_expr:"41" ()
   with
  | Live_kernel.Restart_done v ->
      Alcotest.(check int) "SupplyValue resumes and completes body" 42
        (Obj.obj v : int)
  | _ -> Alcotest.fail "SupplyValue did not complete suspension");
  Alcotest.(check bool) "completed suspension forgotten" true
    (Restart_mgr.find k.restarts suspended.Restart_mgr.r_id = None)

let test_retry_def_after_hot_patch () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "retry.ml" in
  let foo = def_sym "retry_fn" in
  let foo_abi = digest_of "retry-fn-abi" in
  let fu = fresh "fu" in
  add_def h file "retry_fn" "v1"
    (mk_ld (mk_decl ~params:[ fu ] foo foo_abi (body_todo_add1 "stub")));
  add_def h file "retry_fn" "v2"
    (mk_ld (mk_decl foo foo_abi (A.AReturn (int_atom 77))));
  add_def h file "retry_fn" "v2u"
    (mk_ld (mk_decl ~params:[ fu ] foo foo_abi (A.AReturn (int_atom 77))));
  ignore (Live_kernel.eval_def k ~file ~def_name:"retry_fn" ~source:"v1");
  add_expr h [ "KernelTest" ] "call-retry"
    (mk_expr (expr_call foo foo_abi [ unit_atom ]));
  let suspended =
    match
      Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-retry"
    with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "retry expression did not suspend"
  in
  Alcotest.(check bool) "hot-patched definition commits" true
    (Live_kernel.eval_def k ~file ~def_name:"retry_fn" ~source:"v2u").committed;
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"RetryDef" ()
   with
  | Live_kernel.Restart_done v ->
      Alcotest.(check int) "RetryDef re-executes fixed definition" 77
        (Obj.obj v : int)
  | _ -> Alcotest.fail "RetryDef did not complete");
  Alcotest.(check bool) "abandoned suspension forgotten" true
    (Restart_mgr.find k.restarts suspended.Restart_mgr.r_id = None)

let test_abort_task_lifo_cleanup () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "abort.ml" in
  let state_sym = def_sym "abort_log" in
  let state_abi = digest_of "abort-log-abi" in
  let cleanup_sym = def_sym "abort_cleanup" in
  let cleanup_abi = digest_of "abort-cleanup-abi" in
  let scope_body_sym = def_sym "abort_scope" in
  let scope_body_abi = digest_of "abort-scope-abi" in
  let cleanup_decl =
    make_state_log_cleanup_decl ~cleanup_sym ~abi:cleanup_abi ~state_sym
      ~state_abi
  in
  let scope_decl =
    make_scope_cleanup_body_decl ~body_sym:scope_body_sym
      ~abi:scope_body_abi ~cleanup_sym
      ~cleanups:[ (`Exit, "1"); (`Abort, "2"); (`Exit, "3") ]
  in
  let state_ls =
    mk_state state_sym state_abi (A.AReturn (str_atom ""))
  in
  add_module h file "m1"
    (module_of_parts ~funs:[ cleanup_decl; scope_decl ]
       ~states:[ state_ls ] ());
  Alcotest.(check bool) "abort helper module loaded" true
    (Live_kernel.reload_module k ~file ~source:"m1").committed;
  add_expr h [ "KernelTest" ] "scope-abort"
    (mk_expr (expr_scope_run scope_body_sym));
  let suspended =
    match
      Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"scope-abort"
    with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "scope abort expression did not suspend"
  in
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"AbortTask" ()
   with
  | Live_kernel.Restart_aborted -> ()
  | _ -> Alcotest.fail "AbortTask did not abort");
  Alcotest.(check string) "AbortTask unwinds Scope cleanups LIFO" "321"
    (Obj.obj (Option.get (State_store.get_value k.store state_sym)) : string)

let test_cross_epoch_restart_rejection () =
  let h = make_harness () in
  let k = create_kernel h in
  let file = "cross.ml" in
  let foo = def_sym "cross_fn" in
  let foo_abi = digest_of "cross-fn-abi" in
  let cu = fresh "cu" in
  add_def h file "cross_fn" "v1"
    (mk_ld (mk_decl ~params:[ cu ] foo foo_abi (body_todo_add1 "pause")));
  ignore (Live_kernel.eval_def k ~file ~def_name:"cross_fn" ~source:"v1");
  add_expr h [ "KernelTest" ] "call-cross"
    (mk_expr (expr_call foo foo_abi [ unit_atom ]));
  let suspended =
    match
      Live_kernel.eval_expr k ~module_path:[ "KernelTest" ] ~expr_source:"call-cross"
    with
    | Live_kernel.Expr_suspended rec_ -> rec_
    | _ -> Alcotest.fail "cross-epoch expression did not suspend"
  in
  let before = Restart_mgr.view k.restarts suspended in
  Alcotest.(check bool) "SupplyValue enabled before epoch change" true
    (List.exists
       (fun (rd : Restart_mgr.restart_desc) ->
         rd.Restart_mgr.kind = Restart_mgr.SupplyValue && rd.Restart_mgr.enabled)
       before.Restart_mgr.restarts);
  ignore (Rt.Kernel_state.bump_epoch ());
  let view = Restart_mgr.view k.restarts suspended in
  Alcotest.(check bool) "RetryDef disabled across epoch" false
    (List.exists
       (fun (rd : Restart_mgr.restart_desc) ->
         rd.Restart_mgr.kind = Restart_mgr.RetryDef && rd.Restart_mgr.enabled)
       view.Restart_mgr.restarts);
  Alcotest.(check bool) "SupplyValue disabled across epoch" false
    (List.exists
       (fun (rd : Restart_mgr.restart_desc) ->
         rd.Restart_mgr.kind = Restart_mgr.SupplyValue && rd.Restart_mgr.enabled)
       view.Restart_mgr.restarts);
  Alcotest.(check bool) "AbortTask stays enabled across epoch" true
    (List.exists
       (fun (rd : Restart_mgr.restart_desc) ->
         rd.Restart_mgr.kind = Restart_mgr.AbortTask && rd.Restart_mgr.enabled)
       view.Restart_mgr.restarts);
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"SupplyValue" ~arg_expr:"1" ()
   with
  | Live_kernel.Restart_rejected msg ->
      Alcotest.(check bool) "cross-epoch rejection names epoch gate" true
        (has_substring msg "cross-epoch")
  | _ -> Alcotest.fail "cross-epoch SupplyValue was not rejected");
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"RetryDef" ()
   with
  | Live_kernel.Restart_rejected _ -> ()
  | _ -> Alcotest.fail "cross-epoch RetryDef was not rejected");
  (match
     Live_kernel.invoke_restart k ~suspension_id:suspended.Restart_mgr.r_id
       ~restart_id:"AbortTask" ()
   with
  | Live_kernel.Restart_aborted -> ()
  | _ -> Alcotest.fail "cross-epoch AbortTask was not allowed")

(* ------------------------------------------------------------------ *)
(* 5. JSON-RPC 2.0 protocol: all nine methods and error envelopes      *)
(* ------------------------------------------------------------------ *)

let jobj pairs = Json_codec.Object pairs
let jstr s = Json_codec.String s
let jarr xs = Json_codec.Array xs
let jbool b = Json_codec.Bool b
let jint n = Json_codec.int n

let parse_json s =
  match Json_codec.parse s with
  | Ok j -> j
  | Error msg -> Alcotest.failf "invalid JSON: %s" msg

let member j key =
  match Json_codec.member key j with
  | Some v -> v
  | None -> Alcotest.failf "missing JSON member %s" key

let as_str j =
  match j with Json_codec.String s -> s | _ -> Alcotest.fail "expected JSON string"

let as_int_j j =
  match Json_codec.as_int j with
  | Some n -> n
  | None -> Alcotest.fail "expected JSON int"

let as_bool_j j =
  match Json_codec.as_bool j with
  | Some b -> b
  | None -> Alcotest.fail "expected JSON bool"

let as_arr j =
  match Json_codec.as_array j with
  | Some xs -> xs
  | None -> Alcotest.fail "expected JSON array"

let parse_response s =
  let j = parse_json s in
  (match Json_codec.member "jsonrpc" j with
  | Some (Json_codec.String "2.0") -> ()
  | _ -> Alcotest.fail "response jsonrpc must be 2.0");
  j

let result_of s = member (parse_response s) "result"

let error_of s =
  let j = parse_response s in
  member (member j "error") "code" |> as_int_j

let error_message_of s =
  let j = parse_response s in
  member (member j "error") "message" |> as_str

let rpc proto ?(id = Some (jint 1)) method_name params =
  let base =
    [
      ("jsonrpc", jstr "2.0");
      ("method", jstr method_name);
      ("params", params);
    ]
  in
  let members =
    match id with Some idv -> base @ [ ("id", idv) ] | None -> base
  in
  Live_protocol.handle_request proto
    (Json_codec.to_string (jobj members))

let test_rpc_all_methods () =
  let h = make_harness () in
  let trace_events = ref [] in
  h.trace <- (fun sym ev -> trace_events := (sym, ev) :: !trace_events);
  let k = create_kernel h in
  let notifications = ref [] in
  let proto =
    Live_protocol.create
      ~notify:(fun line -> notifications := line :: !notifications)
      k
  in
  let file = "rpc.ml" in
  let state_sym = def_sym "counter" in
  let state_abi = digest_of "counter-abi" in
  let run_sym = def_sym "run" in
  let run_abi = digest_of "run-abi" in
  let target_sym = def_sym "target" in
  let target_abi = digest_of "target-abi" in
  let todo_sym = def_sym "todo_fn" in
  let todo_abi = digest_of "rpc-todo-abi" in
  let run_decl = mk_decl run_sym run_abi (A.AReturn (int_atom 7)) in
  let tt = fresh "tt" in
  let target_decl =
    mk_decl ~params:[ tt ] target_sym target_abi (A.AReturn (int_atom 1))
  in
  let tu = fresh "tu" in
  let todo_decl =
    mk_decl ~params:[ tu ] todo_sym todo_abi (body_todo_add1 "rpc pause")
  in
  let state_ls =
    mk_state ~ty:(Some int_type) ~type_repr:(Some "Int") state_sym state_abi
      (A.AReturn (int_atom 10))
  in
  let lm =
    module_of_parts ~funs:[ run_decl; target_decl; todo_decl ]
      ~states:[ state_ls ] ()
  in
  add_module h file "mod1" lm;
  add_def h file "target" "target-v2"
    (mk_ld
       (mk_decl ~params:[ tt ] target_sym target_abi
          (A.AReturn (int_atom 2))));
  add_expr h [ "KernelTest" ] "eval:target"
    (mk_expr (expr_call target_sym target_abi [ unit_atom ]));
  add_expr h [ "KernelTest" ] "eval:todo"
    (mk_expr (expr_call todo_sym todo_abi [ unit_atom ]));
  let state_set_expr =
    let_ "u"
      (intr Intrinsic_id.Lstate_set
         [ A.AGlobal (state_sym, state_abi); int_atom 99 ])
      (fun _ -> A.AReturn unit_atom)
  in
  add_expr h [ "KernelTest" ] "eval:setstate"
    (mk_expr ~type_:unit_type ~type_repr:"Unit" state_set_expr);
  (* 1. kernel/reloadModule *)
  let reload_resp =
    rpc proto ~id:(Some (jint 1)) "kernel/reloadModule"
      (jobj [ ("file", jstr file); ("source", jstr "mod1") ])
  in
  let rr = result_of reload_resp in
  Alcotest.(check bool) "reloadModule committed" true
    (member rr "committed" |> as_bool_j);
  Alcotest.(check bool) "reloadModule reports updated defs" true
    (List.length (as_arr (member rr "updated")) > 0);
  Alcotest.(check int) "reloadModule reports schemaEpoch"
    (Live_kernel.current_epoch ())
    (member rr "schemaEpoch" |> as_int_j);
  (* 2. kernel/restartEntry *)
  let entry_resp =
    rpc proto ~id:(Some (jint 2)) "kernel/restartEntry"
      (jobj [ ("file", jstr file) ])
  in
  let er = result_of entry_resp in
  Alcotest.(check bool) "restartEntry started" true
    (member er "started" |> as_bool_j);
  Alcotest.(check bool) "restartEntry completed synchronously" false
    (member er "suspended" |> as_bool_j);
  (* 3. kernel/evalExpr (fresh value) *)
  let expr_resp =
    rpc proto ~id:(Some (jint 3)) "kernel/evalExpr"
      (jobj
         [
           ("modulePath", jarr [ jstr "KernelTest" ]);
           ("exprSource", jstr "eval:target");
         ])
  in
  (match result_of expr_resp with
  | res ->
      Alcotest.(check string) "evalExpr v1 value" "1"
        (member res "valueRepr" |> as_str);
      Alcotest.(check string) "evalExpr typeRepr" "Int"
        (member res "typeRepr" |> as_str));
  (* 4. kernel/evalDef + evalExpr observes new body *)
  let def_resp =
    rpc proto ~id:(Some (jint 4)) "kernel/evalDef"
      (jobj
         [
           ("file", jstr file);
           ("defName", jstr "target");
           ("source", jstr "target-v2");
         ])
  in
  let dr = result_of def_resp in
  Alcotest.(check bool) "evalDef committed" true
    (member dr "committed" |> as_bool_j);
  let expr_resp2 =
    rpc proto ~id:(Some (jint 5)) "kernel/evalExpr"
      (jobj
         [
           ("modulePath", jarr [ jstr "KernelTest" ]);
           ("exprSource", jstr "eval:target");
         ])
  in
  Alcotest.(check string) "evalExpr after evalDef" "2"
    (member (result_of expr_resp2) "valueRepr" |> as_str);
  (* 5. kernel/setTrace toggles SymCell.trace_hook *)
  let trace_on =
    rpc proto ~id:(Some (jint 6)) "kernel/setTrace"
      (jobj [ ("targetSym", jstr "target"); ("enabled", jbool true) ])
  in
  Alcotest.(check bool) "setTrace reports enabled" true
    (member (result_of trace_on) "enabled" |> as_bool_j);
  trace_events := [];
  ignore
    (rpc proto ~id:(Some (jint 7)) "kernel/evalExpr"
       (jobj
          [
            ("modulePath", jarr [ jstr "KernelTest" ]);
            ("exprSource", jstr "eval:target");
          ]));
  Alcotest.(check bool) "setTrace enabled emits call/return events" true
    (List.exists
       (fun (sym, ev) ->
         Symbol.equal sym target_sym
         &&
         match ev with
         | Sym_cell.Trace_call _ | Sym_cell.Trace_return _ -> true
         | _ -> false)
       !trace_events);
  ignore
    (rpc proto ~id:(Some (jint 8)) "kernel/setTrace"
       (jobj [ ("targetSym", jstr "target"); ("enabled", jbool false) ]));
  trace_events := [];
  ignore
    (rpc proto ~id:(Some (jint 9)) "kernel/evalExpr"
       (jobj
          [
            ("modulePath", jarr [ jstr "KernelTest" ]);
            ("exprSource", jstr "eval:target");
          ]));
  Alcotest.(check int) "setTrace disabled clears trace_hook" 0
    (List.length !trace_events);
  (* 6. kernel/inspectState (initial state) *)
  let inspect_resp =
    rpc proto ~id:(Some (jint 10)) "kernel/inspectState"
      (jobj [ ("stateName", jstr "counter") ])
  in
  let ir = result_of inspect_resp in
  let states = as_arr (member ir "states") in
  (match states with
  | [ st ] ->
      Alcotest.(check string) "inspectState stateSym" (Symbol.qualified state_sym)
        (member st "stateSym" |> as_str);
      Alcotest.(check string) "inspectState valueRepr" "10"
        (member st "valueRepr" |> as_str);
      Alcotest.(check string) "inspectState typeRepr" "Int"
        (member st "typeRepr" |> as_str);
      let hash = member st "contractHash" |> as_str in
      Alcotest.(check bool) "inspectState exposes contractHash true"
        true
        (String.length hash > 0)
  | _ -> Alcotest.fail "inspectState expected exactly one state");
  Alcotest.(check int) "inspectState reports schemaEpoch"
    (Live_kernel.current_epoch ())
    (member ir "schemaEpoch" |> as_int_j);
  (* 7. kernel/evalExpr mutates state, kernel/resetState restores init *)
  ignore
    (rpc proto ~id:(Some (jint 11)) "kernel/evalExpr"
       (jobj
          [
            ("modulePath", jarr [ jstr "KernelTest" ]);
            ("exprSource", jstr "eval:setstate");
          ]));
  let inspect_after_mut =
    result_of
      (rpc proto ~id:(Some (jint 12)) "kernel/inspectState"
         (jobj [ ("stateName", jstr "counter") ]))
  in
  (match as_arr (member inspect_after_mut "states") with
  | [ st ] ->
      Alcotest.(check string) "state mutation observed" "99"
        (member st "valueRepr" |> as_str)
  | _ -> Alcotest.fail "expected state after mutation");
  let reset_resp =
    rpc proto ~id:(Some (jint 13)) "kernel/resetState"
      (jobj [ ("stateSym", jstr "counter") ])
  in
  let reset_r = result_of reset_resp in
  Alcotest.(check string) "resetState restores init value" "10"
    (member reset_r "valueRepr" |> as_str);
  let inspect_after_reset =
    result_of
      (rpc proto ~id:(Some (jint 14)) "kernel/inspectState"
         (jobj [ ("stateName", jstr "counter") ]))
  in
  (match as_arr (member inspect_after_reset "states") with
  | [ st ] ->
      Alcotest.(check string) "state reset observed" "10"
        (member st "valueRepr" |> as_str)
  | _ -> Alcotest.fail "expected state after reset");
  (* 8. kernel/evalExpr suspension + kernel/suspended notification *)
  let suspend_resp =
    rpc proto ~id:(Some (jint 15)) "kernel/evalExpr"
      (jobj
         [
           ("modulePath", jarr [ jstr "KernelTest" ]);
           ("exprSource", jstr "eval:todo");
         ])
  in
  let sr = result_of suspend_resp in
  let suspended_repr = member sr "valueRepr" |> as_str in
  Alcotest.(check bool) "evalExpr reports suspension repr" true
    (has_substring suspended_repr "<suspended:");
  Alcotest.(check int) "exactly one suspended notification emitted" 1
    (List.length !notifications);
  let notif = parse_json (List.hd !notifications) in
  Alcotest.(check string) "notification method" "kernel/suspended"
    (member notif "method" |> as_str);
  let np = member notif "params" in
  let suspension_id = member np "suspensionId" |> as_int_j in
  Alcotest.(check string) "notification reason" "TodoReached"
    (member np "reason" |> as_str);
  Alcotest.(check int) "notification schemaEpoch"
    (Live_kernel.current_epoch ())
    (member np "schemaEpoch" |> as_int_j);
  let frames = as_arr (member np "stack") in
  Alcotest.(check bool) "notification stack has frames" true
    (List.length frames > 0);
  List.iter
    (fun frame ->
      ignore (member frame "sym" |> as_str);
      ignore (member frame "pc" |> as_int_j);
      ignore (member frame "span" |> as_str))
    frames;
  let restarts = as_arr (member np "restarts") in
  let kinds =
    List.map
      (fun rd ->
        let kind = member rd "kind" |> as_str in
        ignore (member rd "id" |> as_str);
        ignore (member rd "enabled" |> as_bool_j);
        kind)
      restarts
  in
  List.iter
    (fun kind ->
      Alcotest.(check bool)
        ("notification advertises " ^ kind)
        true
        (List.mem kind kinds))
    [ "RetryDef"; "SupplyValue"; "AbortTask" ];
  (* 9. kernel/invokeRestart resumes with supplied value *)
  let invoke_resp =
    rpc proto ~id:(Some (jint 16)) "kernel/invokeRestart"
      (jobj
         [
           ("suspensionId", jint suspension_id);
           ("restartId", jstr "SupplyValue");
           ("argExpr", jstr "9");
         ])
  in
  let inv = result_of invoke_resp in
  Alcotest.(check bool) "invokeRestart ok" true
    (member inv "ok" |> as_bool_j);
  Alcotest.(check bool) "invokeRestart completes suspension" false
    (member inv "suspended" |> as_bool_j);
  Alcotest.(check bool) "invocation removed suspension record" true
    (Restart_mgr.find k.restarts suspension_id = None)

let test_rpc_error_responses () =
  let h = make_harness () in
  let k = create_kernel h in
  let proto = Live_protocol.create k in
  let bad_json = Live_protocol.handle_request proto "{not valid json" in
  Alcotest.(check int) "invalid JSON parse error -32700" (-32700)
    (error_of bad_json);
  let bad_json_id =
    Json_codec.member "id" (parse_response bad_json)
  in
  Alcotest.(check bool) "parse error id is null" true
    (match bad_json_id with Some Json_codec.Null -> true | _ -> false);
  let unknown =
    rpc proto ~id:(Some (jint 21)) "kernel/nope" (jobj [])
  in
  Alcotest.(check int) "unknown method -32601" (-32601) (error_of unknown);
  let missing_method =
    Live_protocol.handle_request proto
      (Json_codec.to_string
         (jobj [ ("jsonrpc", jstr "2.0"); ("id", jint 22) ]))
  in
  Alcotest.(check int) "missing method -32600" (-32600)
    (error_of missing_method);
  let wrong_version =
    Live_protocol.handle_request proto
      (Json_codec.to_string
         (jobj
            [
              ("jsonrpc", jstr "1.0");
              ("id", jint 23);
              ("method", jstr "kernel/inspectState");
              ("params", jobj []);
            ]))
  in
  Alcotest.(check int) "wrong jsonrpc version -32600" (-32600)
    (error_of wrong_version);
  let batch =
    Live_protocol.handle_request proto
      (Json_codec.to_string (jarr [ jobj [] ]))
  in
  Alcotest.(check int) "batch invalid request -32600" (-32600)
    (error_of batch);
  let invalid_params =
    rpc proto ~id:(Some (jint 24)) "kernel/evalDef"
      (jobj [ ("file", jstr "rpc.ml"); ("defName", jstr "target") ])
  in
  Alcotest.(check int) "missing required param -32602" (-32602)
    (error_of invalid_params);
  let bad_param_type =
    rpc proto ~id:(Some (jint 25)) "kernel/inspectState"
      (jobj [ ("modulePath", jstr "not-an-array") ])
  in
  Alcotest.(check int) "wrong parameter type -32602" (-32602)
    (error_of bad_param_type);
  let suspended_request =
    rpc proto ~id:(Some (jint 26)) "kernel/suspended" (jobj [])
  in
  Alcotest.(check int) "kernel/suspended is notification only -32602"
    (-32602)
    (error_of suspended_request);
  Alcotest.(check bool) "error responses carry message" true
    (String.length (error_message_of invalid_params) > 0);
  let notification_only =
    rpc proto ~id:None "kernel/setTrace"
      (jobj [ ("targetSym", jstr "x"); ("enabled", jbool true) ])
  in
  Alcotest.(check string) "id-less request produces no response" ""
    notification_only

(* ------------------------------------------------------------------ *)

let test_layout_hash_qomega_vs_qzero () =
  let sym = def_sym "CfgHash" in
  let n_int = nominal sym (Struct [ mk_field "port" int_type ]) in
  let n_str = nominal sym (Struct [ mk_field "port" string_type ]) in
  let c_int = Live_graph.type_contract_of_nominal n_int in
  let c_str = Live_graph.type_contract_of_nominal n_str in
  Alcotest.(check bool) "changing QOmega field type classifies as Layout_changed" true
    (Migrate_engine.classify c_int c_str = Migrate_engine.Layout_changed);
  let mk_qzero_field name ty =
    {
      Core_ir.field_name = name;
      field_sym = None;
      field_binder =
        {
          Core_ir.var = local_sym name;
          qty = Core_ir.QZero;
          info = Core_ir.BExplicit;
          ty;
        };
      field_default = None;
    }
  in
  let n_ref1 =
    nominal sym (Struct [ mk_field "port" int_type; mk_qzero_field "ok" int_type ])
  in
  let n_ref2 =
    nominal sym (Struct [ mk_field "port" int_type; mk_qzero_field "ok" string_type ])
  in
  let c_ref1 = Live_graph.type_contract_of_nominal n_ref1 in
  let c_ref2 = Live_graph.type_contract_of_nominal n_ref2 in
  Alcotest.(check bool) "changing only QZero refinement classifies as Only_reverifiable_changed"
    true
    (Migrate_engine.classify c_ref1 c_ref2 = Migrate_engine.Only_reverifiable_changed)

let test_rpc_serve_stdio_framing () =
  let k = Live_kernel.create () in
  let proto = Live_protocol.create k in
  let req_json =
    {|{"jsonrpc":"2.0","id":1,"method":"kernel/inspectState","params":{}}|}
  in
  let framed =
    Printf.sprintf "Content-Length: %d\r\n\r\n%s\n%s\n"
      (String.length req_json) req_json req_json
  in
  let in_file = Filename.temp_file "mf_rpc_in" ".txt" in
  let out_file = Filename.temp_file "mf_rpc_out" ".txt" in
  Fun.protect
    ~finally:(fun () ->
      (try Sys.remove in_file with _ -> ());
      try Sys.remove out_file with _ -> ())
    (fun () ->
      let oc = open_out_bin in_file in
      output_string oc framed;
      close_out oc;
      let ic = open_in_bin in_file in
      let out_c = open_out_bin out_file in
      Fun.protect
        ~finally:(fun () ->
          close_in_noerr ic;
          close_out_noerr out_c)
        (fun () -> Live_protocol.serve_stdio ~in_channel:ic ~out_channel:out_c proto);
      let res_ic = open_in_bin out_file in
      let n = in_channel_length res_ic in
      let output = really_input_string res_ic n in
      close_in res_ic;
      let lines =
        String.split_on_char '\n' output
        |> List.filter (fun s -> String.trim s <> "")
      in
      Alcotest.(check int) "both Content-Length and line-delimited requests answered" 2
        (List.length lines))

let test name run = Alcotest.test_case name `Quick run

let () =
  Alcotest.run "Live Kernel & RPC"
    [
      ( "live evalDef",
        [
          test "same-signature hot reload and in-flight snapshot"
            test_same_signature_hot_reload;
          test "abi change marks downstream stale and suspends calls"
            test_abi_change_marks_downstream_stale;
          test "recheck hook recompiles downstream"
            test_recheck_hook_recompiles_downstream;
          test "compile-time unfolded definition bumps schema_epoch"
            test_compile_time_unfold_bumps_epoch;
          test "totality gate rejects update transactionally"
            test_totality_gate_transactional;
        ] );
      ( "schema epoch gates",
        [
          test "nominal layout change bumps epoch and sweeps Async"
            test_nominal_change_sweeps_async;
          test "gate 1 Thread.spawn inherits and checks birth_epoch"
            test_gate1_thread_spawn;
          test "gate 2 forward call rejects stale epoch"
            test_gate2_forward_call_rejects_stale_epoch;
          test "gate 2 Scope cleanup dispatches item.world snapshot"
            test_gate2_scope_world_dispatch;
          test "gate 3 state guard blocks old cleanup writes"
            test_gate3_state_guard_and_cleanup;
          test "gate 4 Channel epoch guard" test_gate4_channel_guard;
          test "gate 5 cross-epoch continuation resume returns None"
            test_gate5_continuation_stale_resume;
        ] );
      ( "state value and migration",
        [
          test "StateValue validator accepts and rejects"
            test_state_value_validator;
          test "four migration branches" test_migration_four_branches;
          test "kernel state layout and non-reverifiable migration"
            test_kernel_state_layout_and_nonrev_migration;
          test "QOmega type change is Layout_changed, QZero is Only_reverifiable"
            test_layout_hash_qomega_vs_qzero;
        ] );
      ( "restart manager",
        [
          test "todo suspends with span and descriptors; SupplyValue resumes"
            test_todo_suspension_span_and_supply;
          test "RetryDef after hot patch" test_retry_def_after_hot_patch;
          test "AbortTask unwinds Scope cleanups LIFO"
            test_abort_task_lifo_cleanup;
          test "cross-epoch restart rejection and AbortTask"
            test_cross_epoch_restart_rejection;
        ] );
      ( "json-rpc",
        [
          test "all nine methods round-trip" test_rpc_all_methods;
          test "JSON-RPC error envelopes" test_rpc_error_responses;
          test "serve_stdio Content-Length and line framing"
            test_rpc_serve_stdio_framing;
        ] );
    ]
