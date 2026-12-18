open Core_ir

let path = [ "KernelTest" ]
let key ?(ns = Symbol.Ns_local) name = Symbol.fresh ~module_path:path ~ns name
let def_key name = key ~ns:Symbol.Ns_def name
let ctor_key owner name = key ~ns:(Symbol.Ns_ctor owner) name
let position = { Lexing.pos_fname = "forged.core"; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }
let span = Span.make position position
let sort n = SType (LConst n)
let bind_sym ?(qty = QOmega) ?(info = BExplicit) var ty = { var; qty; info; ty }
let bind ?(qty = QOmega) ?(info = BExplicit) name ty = bind_sym ~qty ~info (key name) ty
let arrow arg ret = CPi (arg, empty_row, ret)

let nominal ?(opaque = false) nominal_sym nominal_params nominal_sort nominal_kind =
  {
    nominal_sym;
    nominal_params;
    nominal_sort;
    nominal_kind;
    nominal_opaque = opaque;
    nominal_span = span;
  }

let ctor ?(implicits = []) ?(args = []) ?record sym ret =
  {
    ctor_sym = sym;
    ctor_implicits = implicits;
    ctor_args = args;
    ctor_record = record;
    ctor_ret = ret;
  }

let def ?(transparent = true) ?(intrinsic = None) ?(is_value = false)
    ?(eff = empty_row) sym ty body =
  {
    def_sym = sym;
    def_ty = ty;
    def_body = body;
    def_eff = eff;
    def_transparent = transparent;
    def_is_value = is_value;
    def_intrinsic = intrinsic;
    def_span = span;
  }

let definition sym ty body = def sym ty (Some body)

let assemble ?(nominals = []) defs = { module_path = path; defs; nominals }

let intrinsic_type_def sym id =
  def ~transparent:false ~intrinsic:(Some id) sym (CSort (SType (LConst 0))) None

(* ------------------------------------------------------------------ *)
(* Shared kernel environment                                           *)
(* ------------------------------------------------------------------ *)

let prim_nullary name id =
  let sym = def_key name in
  let ty = CTyCon (sym, [], []) in
  (sym, ty, nominal sym [] (sort 0) Abstract, intrinsic_type_def sym id)

let token_sym = def_key "Token"
let token_ty = CTyCon (token_sym, [], [])
let token_ctor = ctor_key token_sym "TokenValue"
let token_value = CDataCon (token_ctor, [], [])
let token_decl = nominal token_sym [] (sort 0) (Enum [ ctor token_ctor token_ty ])

let _, unit_ty, unit_decl, unit_def = prim_nullary "Unit" Intrinsic_id.Ty_unit
let _, string_ty, string_decl, string_def =
  prim_nullary "String" Intrinsic_id.Ty_string
let _, int_ty, int_decl, int_def = prim_nullary "Int" Intrinsic_id.Ty_int
let _, bytes_ty, bytes_decl, bytes_def =
  prim_nullary "Bytes" Intrinsic_id.Ty_bytes
let region_sym, region_ty, region_decl, region_def =
  prim_nullary "Region" Intrinsic_id.Ty_region
let void_sym = def_key "Void"
let void_ty = CTyCon (void_sym, [], [])
let void_decl = nominal void_sym [] (sort 0) (Enum [])
let void_def = intrinsic_type_def void_sym Intrinsic_id.Ty_void

let nat_sym = def_key "Nat"
let nat_ty = CTyCon (nat_sym, [], [])
let nat_zero_ctor = ctor_key nat_sym "Zero"
let nat_succ_ctor = ctor_key nat_sym "Succ"
let nat_pred = bind "pred" nat_ty
let nat_decl =
  nominal nat_sym [] (sort 0)
    (Enum
       [
         ctor nat_zero_ctor nat_ty;
         ctor ~args:[ nat_pred ] nat_succ_ctor nat_ty;
       ])
let nat_def = intrinsic_type_def nat_sym Intrinsic_id.Ty_nat

let bool_sym = def_key "Bool"
let bool_ty = CTyCon (bool_sym, [], [])
let bool_false_ctor = ctor_key bool_sym "False"
let bool_true_ctor = ctor_key bool_sym "True"
let bool_decl =
  nominal bool_sym [] (sort 0)
    (Enum [ ctor bool_false_ctor bool_ty; ctor bool_true_ctor bool_ty ])
let bool_def = intrinsic_type_def bool_sym Intrinsic_id.Ty_bool

let array_sym = def_key "Array"
let array_param = bind ~qty:QZero "array_elem" (CSort (sort 0))
let array_decl = nominal ~opaque:true array_sym [ array_param ] (sort 0) Abstract
let array_def = intrinsic_type_def array_sym Intrinsic_id.Ty_array
let array_ty a = CTyCon (array_sym, [], [ a ])

let region_const_sym = def_key "region_value"
let region_const = CGlobal (region_const_sym, [])
let region_const_def = def ~transparent:false region_const_sym region_ty None

let scope_sym = def_key "Scope"
let scope_region_param = bind ~qty:QZero "scope_region" region_ty
let scope_effects_param = bind ~qty:QZero "scope_effects" (CSort SEffects)
let scope_decl =
  nominal ~opaque:true scope_sym [ scope_region_param; scope_effects_param ] (sort 0) Abstract
let scope_def = intrinsic_type_def scope_sym Intrinsic_id.Ty_scope
let scope_ty = CTyCon (scope_sym, [], [ region_const; CEffRow empty_row ])
let scope_value_sym = def_key "scope_value"
let scope_value_def = def scope_value_sym scope_ty None

let cell_sym = def_key "Cell"
let cell_region_param = bind ~qty:QZero "cell_region" region_ty
let cell_elem_param = bind ~qty:QZero "cell_elem" (CSort (sort 0))
let cell_decl =
  nominal ~opaque:true cell_sym [ cell_region_param; cell_elem_param ] (sort 0) Abstract
let cell_def = intrinsic_type_def cell_sym Intrinsic_id.Ty_cell

let ref_sym = def_key "Ref"
let ref_region_param = bind ~qty:QZero "ref_region" region_ty
let ref_elem_param = bind ~qty:QZero "ref_elem" (CSort (sort 0))
let ref_decl =
  nominal ~opaque:true ref_sym [ ref_region_param; ref_elem_param ] (sort 0) Abstract
let ref_def = intrinsic_type_def ref_sym Intrinsic_id.Ty_ref

let mut_array_sym = def_key "MutArray"
let mut_array_region_param = bind ~qty:QZero "mut_array_region" region_ty
let mut_array_elem_param = bind ~qty:QZero "mut_array_elem" (CSort (sort 0))
let mut_array_decl =
  nominal ~opaque:true mut_array_sym
    [ mut_array_region_param; mut_array_elem_param ]
    (sort 0) Abstract
let mut_array_def = intrinsic_type_def mut_array_sym Intrinsic_id.Ty_mut_array

let mut_buf_sym = def_key "MutBuf"
let mut_buf_region_param = bind ~qty:QZero "mut_buf_region" region_ty
let mut_buf_decl =
  nominal ~opaque:true mut_buf_sym [ mut_buf_region_param ] (sort 0) Abstract
let mut_buf_def = intrinsic_type_def mut_buf_sym Intrinsic_id.Ty_mut_buf

let domain_sym = def_key "Domain"
let domain_elem_param = bind ~qty:QZero "domain_elem" (CSort (sort 0))
let domain_decl = nominal ~opaque:true domain_sym [ domain_elem_param ] (sort 0) Abstract
let domain_def = intrinsic_type_def domain_sym Intrinsic_id.Ty_domain

let marker_decl name id =
  let sym = def_key name in
  let decl = nominal sym [] SEffect Abstract in
  let d = def ~transparent:false ~intrinsic:(Some id) sym (CSort SEffect) None in
  (sym, decl, d)

let div_sym, div_decl, div_def = marker_decl "Div" Intrinsic_id.Eff_div
let _, thread_decl, thread_def = marker_decl "Thread" Intrinsic_id.Eff_thread
let _, live_state_decl, live_state_def =
  marker_decl "LiveState" Intrinsic_id.Eff_live_state
let _, unsafe_decl, unsafe_def = marker_decl "Unsafe" Intrinsic_id.Eff_unsafe
let _, ffi_decl, ffi_def = marker_decl "FFI" Intrinsic_id.Eff_ffi

let local_sym = def_key "Local"
let local_region_param = bind ~qty:QZero "local_region" region_ty
let local_decl = nominal local_sym [ local_region_param ] SEffect Abstract
let local_def =
  def ~transparent:false ~intrinsic:(Some Intrinsic_id.Eff_local) local_sym (CSort SEffect) None
let local_item arg = CTyCon (local_sym, [], [ arg ])
let marker_item sym = CTyCon (sym, [], [])

let reader_sym = def_key "Reader"
let reader_elem_param = bind ~qty:QZero "reader_elem" (CSort (sort 0))
let reader_ask_sym = def_key "Reader_ask"
let reader_ask_param = bind "p" unit_ty
let reader_decl =
  nominal reader_sym [ reader_elem_param ] SEffect
    (Effect
       [
         {
           op_sym = reader_ask_sym;
           op_ty = CPi (reader_ask_param, empty_row, CVar reader_elem_param.var);
         };
       ])

let fail_effect_sym = def_key "Fail"
let fail_op_sym = def_key "Fail_abort"
let fail_param = bind "reason" string_ty
let fail_effect_decl =
  nominal fail_effect_sym [] SEffect
    (Effect
       [ { op_sym = fail_op_sym; op_ty = CPi (fail_param, empty_row, token_ty) } ])

let ctrl_sym = def_key "Ctrl"
let ctrl_op_sym = def_key "Ctrl_step"
let ctrl_param = bind "p" unit_ty
let ctrl_decl =
  nominal ctrl_sym [] SEffect
    (Effect
       [ { op_sym = ctrl_op_sym; op_ty = CPi (ctrl_param, empty_row, token_ty) } ])

let yield_sym = def_key "Yield"
let yield_param = bind ~qty:QZero "yield_elem" (CSort (sort 0))
let yield_op_sym = def_key "Yield_emit"
let yield_value = bind "value" (CVar yield_param.var)
let yield_decl =
  nominal yield_sym [ yield_param ] SEffect
    (Effect
       [ { op_sym = yield_op_sym; op_ty = CPi (yield_value, empty_row, unit_ty) } ])

let other_sym = def_key "Other"
let other_decl = nominal other_sym [] SEffect (Effect [])
let abstract_effect_sym = def_key "AbstractEffect"
let abstract_effect_decl = nominal abstract_effect_sym [] SEffect Abstract

let outcome_sym = def_key "Outcome"
let outcome_ty = CTyCon (outcome_sym, [], [])
let ok_ctor = ctor_key outcome_sym "Ok"
let err_ctor = ctor_key outcome_sym "Err"
let ok_arg = bind "value" token_ty
let err_arg = bind "reason" string_ty
let outcome_decl =
  nominal outcome_sym [] (sort 0)
    (Enum
       [
         ctor ~args:[ ok_arg ] ok_ctor outcome_ty;
         ctor ~args:[ err_arg ] err_ctor outcome_ty;
       ])

let lang = function
  | Lang_item.Nat_type -> Some nat_sym
  | Lang_item.Nat_zero -> Some nat_zero_ctor
  | Lang_item.Nat_succ -> Some nat_succ_ctor
  | Lang_item.Bool_type -> Some bool_sym
  | Lang_item.Array_type -> Some array_sym
  | _ -> None

let base_nominals =
  [
    token_decl;
    unit_decl;
    string_decl;
    int_decl;
    bytes_decl;
    region_decl;
    void_decl;
    nat_decl;
    bool_decl;
    array_decl;
    scope_decl;
    cell_decl;
    ref_decl;
    mut_array_decl;
    mut_buf_decl;
    domain_decl;
    div_decl;
    thread_decl;
    live_state_decl;
    unsafe_decl;
    ffi_decl;
    local_decl;
    reader_decl;
    fail_effect_decl;
    ctrl_decl;
    yield_decl;
    other_decl;
    abstract_effect_decl;
    outcome_decl;
  ]

let base_defs =
  [
    unit_def;
    string_def;
    int_def;
    bytes_def;
    region_def;
    void_def;
    nat_def;
    bool_def;
    array_def;
    scope_def;
    cell_def;
    ref_def;
    mut_array_def;
    mut_buf_def;
    domain_def;
    div_def;
    thread_def;
    live_state_def;
    unsafe_def;
    ffi_def;
    local_def;
    region_const_def;
    scope_value_def;
  ]

let base_module = assemble ~nominals:base_nominals base_defs
let env = Core_env.add_module (Core_env.empty ~lang path) base_module
let env_with_unfold on_unfold =
  Core_env.add_module (Core_env.empty ~lang ~on_unfold path) base_module

let check modl =
  match Core_lint.check_module env modl with
  | () -> ()
  | exception Diagnostic.Error d ->
      Alcotest.fail (Format.asprintf "%a" Diagnostic.pp d)

let rejects_stage stage modl =
  match Core_lint.check_module env modl with
  | () -> Alcotest.fail "malformed Core module was accepted"
  | exception Diagnostic.Error d ->
      Alcotest.(check string) (Format.asprintf "%a" Diagnostic.pp d)
        (Diagnostic.stage_name stage) (Diagnostic.stage_name d.stage);
      Alcotest.(check string) "diagnostic carries original interface span" "forged.core"
        d.span.Span.start_pos.Lexing.pos_fname

let rejects = rejects_stage Diagnostic.Core_lint

let one ?(nominals = []) name ty body =
  assemble ~nominals [ definition (def_key name) ty body ]

let expect_elaborate label f =
  match f () with
  | _ -> Alcotest.fail (label ^ ": expected an elaboration diagnostic")
  | exception Diagnostic.Error d ->
      Alcotest.(check string) label "Elaborate" (Diagnostic.stage_name d.stage)

(* ------------------------------------------------------------------ *)
(* Binary effect rows                                                 *)
(* ------------------------------------------------------------------ *)

let meta_var tm = match tm with CVar v -> v | _ -> Alcotest.fail "expected a metavariable"

let open_row_widening () =
  let u = Unify.create env in
  let e = meta_var (Unify.fresh u span ~kind:(CSort SEffects)) in
  let expected = { eff_items = []; eff_tail = Some e } in
  Unify.sub_eff_row u span empty_row expected;
  Alcotest.(check bool) "the open tail stays flexible" true (Unify.is_row_meta u e)

let closed_against_open_residue () =
  let u = Unify.create env in
  let e = meta_var (Unify.fresh u span ~kind:(CSort SEffects)) in
  let expected = { eff_items = []; eff_tail = Some e } in
  let reader_int = CTyCon (reader_sym, [], [ int_ty ]) in
  Unify.sub_eff_row u span { eff_items = [ reader_int ]; eff_tail = None } expected;
  let solved = Unify.zonk_row u expected in
  Alcotest.(check int) "residue retains the one uncovered item" 1
    (List.length solved.eff_items);
  Alcotest.(check bool) "residue item is the reader effect" true
    (Nbe.conv env (List.hd solved.eff_items) reader_int);
  match solved.eff_tail with
  | Some next ->
      Alcotest.(check bool) "residue tail is a fresh flexible meta" true
        (Unify.is_row_meta u next && not (Symbol.equal next e))
  | None -> Alcotest.fail "closed-against-open residue closed the fresh tail"

let open_row_negative () =
  let e = key "e" in
  let act = { eff_items = []; eff_tail = Some e } in
  let exp = { eff_items = [ CTyCon (reader_sym, [], [ string_ty ]) ]; eff_tail = Some e } in
  expect_elaborate "open row cannot gain an algebraic slot" (fun () ->
      Unify.sub_eff_row (Unify.create env) span act exp);
  Alcotest.(check bool) "Core_lint rejects the same open-row widening" false
    (Core_lint.sub_eff env act exp);
  let e_binder = bind ~qty:QZero "e" (CSort SEffects) in
  let arg = bind "arg" token_ty in
  let callback =
    bind "callback"
      (CPi (arg, { eff_items = []; eff_tail = Some e_binder.var }, token_ty))
  in
  let result_arrow =
    CPi (arg, { eff_items = [ CTyCon (reader_sym, [], [ string_ty ]) ]; eff_tail = Some e_binder.var }, token_ty)
  in
  let ty = CPi (e_binder, empty_row, CPi (callback, empty_row, result_arrow)) in
  let body =
    CLam
      ( e_binder,
        CLam
          ( callback,
            CLam (arg, CApp (CVar callback.var, QOmega, CVar arg.var)) ) )
  in
  rejects (one "widen_open" ty body)

let marker_widening () =
  let e = key "e" in
  let s = key "s" in
  let act = { eff_items = []; eff_tail = Some e } in
  let exp =
    {
      eff_items = [ local_item (CVar s); marker_item div_sym ];
      eff_tail = Some e;
    }
  in
  let u = Unify.create env in
  let unify_ok =
    try
      Unify.sub_eff_row u span act exp;
      true
    with Diagnostic.Error _ -> false
  in
  Alcotest.(check bool) "open rows widen by physical markers" true unify_ok;
  Alcotest.(check bool) "Core_lint accepts marker-only widening" true
    (Core_lint.sub_eff env act exp);
  let e_binder = bind ~qty:QZero "e" (CSort SEffects) in
  let s_var = key "s" in
  let s_binder = bind_sym ~qty:QZero s_var region_ty in
  let arg = bind "arg" token_ty in
  let act = { eff_items = []; eff_tail = Some e_binder.var } in
  let exp =
    {
      eff_items = [ local_item (CVar s_var); marker_item div_sym ];
      eff_tail = Some e_binder.var;
    }
  in
  let callback = bind "callback" (CPi (arg, act, token_ty)) in
  let x = bind "x" token_ty in
  let ty =
    CPi
      ( e_binder,
        empty_row,
        CPi (s_binder, empty_row, CPi (callback, empty_row, CPi (x, exp, token_ty))) )
  in
  let body =
    CLam
      ( e_binder,
        CLam
          ( s_binder,
            CLam
              ( callback,
                CLam (x, CApp (CVar callback.var, QOmega, CVar x.var)) ) ) )
  in
  check (assemble [ definition (def_key "marker_widen") ty body ])

let local_adsorption_inner () =
  let u = Unify.create env in
  let s_in = key "s_in" and s_out = key "s_out" in
  let scope = [ bind_sym s_in region_ty; bind_sym s_out region_ty ] in
  let q = Unify.fresh u ~scope span ~kind:region_ty in
  let q_sym = meta_var q in
  let act = { eff_items = [ local_item q ]; eff_tail = None } in
  let exp =
    {
      eff_items = [ local_item (CVar s_in); local_item (CVar s_out) ];
      eff_tail = None;
    }
  in
  Unify.sub_eff_row u span act exp;
  match Unify.zonk u (CVar q_sym) with
  | CVar v -> Alcotest.(check bool) "adsorbs the innermost in-scope Local" true (Symbol.equal v s_in)
  | _ -> Alcotest.fail "Local region meta did not instantiate to a region variable"

let local_adsorption_promotion () =
  let u = Unify.create env in
  let s_in = key "s_in" and s_out = key "s_out" in
  let scope = [ bind_sym s_out region_ty ] in
  let q = Unify.fresh u ~scope span ~kind:region_ty in
  let q_sym = meta_var q in
  let act = { eff_items = [ local_item q ]; eff_tail = None } in
  let exp =
    {
      eff_items = [ local_item (CVar s_in); local_item (CVar s_out) ];
      eff_tail = None;
    }
  in
  Unify.sub_eff_row u span act exp;
  match Unify.zonk u (CVar q_sym) with
  | CVar v -> Alcotest.(check bool) "promotes past the out-of-scope inner Local" true (Symbol.equal v s_out)
  | _ -> Alcotest.fail "Local region meta did not instantiate to a region variable"

let local_adsorption_escape () =
  let u = Unify.create env in
  let q = Unify.fresh u span ~kind:region_ty in
  let act = { eff_items = [ local_item q ]; eff_tail = None } in
  expect_elaborate "no enclosing Local allows region escape" (fun () ->
      Unify.sub_eff_row u span act empty_row);
  let s_out = key "s_out" in
  let u2 = Unify.create env in
  let q2 = Unify.fresh u2 span ~kind:region_ty in
  let act2 = { eff_items = [ local_item q2 ]; eff_tail = None } in
  let exp2 = { eff_items = [ local_item (CVar s_out) ]; eff_tail = None } in
  expect_elaborate "Local meta cannot escape a scope it cannot mention" (fun () ->
      Unify.sub_eff_row u2 span act2 exp2)

let join_distinct_locals () =
  let u = Unify.create env in
  let s_in = key "s_in" and s_out = key "s_out" in
  let r_in = { eff_items = [ local_item (CVar s_in) ]; eff_tail = None } in
  let r_out = { eff_items = [ local_item (CVar s_out) ]; eff_tail = None } in
  let joined = Unify.join_eff_row u span r_in r_out in
  Alcotest.(check int) "distinct rigid Local markers both survive" 2
    (List.length joined.eff_items);
  match joined.eff_items with
  | [ a; b ] ->
      Alcotest.(check bool) "inner Local remains first" true
        (Nbe.conv env a (List.hd r_in.eff_items));
      Alcotest.(check bool) "outer Local remains second" true
        (Nbe.conv env b (List.hd r_out.eff_items))
  | _ -> Alcotest.fail "join did not preserve exactly two Local markers"

let join_zip_longest_stack () =
  let u = Unify.create env in
  let reader_int = CTyCon (reader_sym, [], [ int_ty ]) in
  let a = { eff_items = [ reader_int ]; eff_tail = None } in
  let b = { eff_items = [ reader_int; reader_int ]; eff_tail = None } in
  let joined = Unify.join_eff_row u span a b in
  Alcotest.(check int) "zip_longest keeps the deeper stack layer" 2
    (List.length joined.eff_items);
  List.iter
    (fun item ->
      Alcotest.(check bool) "stacked Reader items remain identical" true
        (Nbe.conv env item reader_int))
    joined.eff_items

let scope_contravariance () =
  let region = CVar (key "r") in
  let fs_sym = def_key "Fs" in
  let console_sym = def_key "Console" in
  let fs = CTyCon (fs_sym, [], []) in
  let console = CTyCon (console_sym, [], []) in
  let fs_decl = nominal fs_sym [] SEffect (Effect []) in
  let console_decl = nominal console_sym [] SEffect (Effect []) in
  let scope_env =
    Core_env.add_module env (assemble ~nominals:[ fs_decl; console_decl ] [])
  in
  let mk row = CTyCon (scope_sym, [], [ region; CEffRow row ]) in
  let wide = mk { eff_items = [ fs; console ]; eff_tail = None } in
  let narrow = mk { eff_items = [ fs ]; eff_tail = None } in
  let u = Unify.create scope_env in
  Eff_infer.sub_ty u span wide narrow;
  let u2 = Unify.create scope_env in
  expect_elaborate "Scope is contravariant in its effect row" (fun () ->
      Eff_infer.sub_ty u2 span narrow wide)

(* ------------------------------------------------------------------ *)
(* Core_lint kernel rules                                              *)
(* ------------------------------------------------------------------ *)

let reader_handler ?(tier = HTier_tail_ops) ?(op_body = None) () =
  let p = key "ask_param" in
  let k = key "resume" in
  let k_ty = CPi (bind_sym k token_ty, empty_row, outcome_ty) in
  let body = Option.value op_body ~default:(CApp (CVar k, QOmega, token_value)) in
  {
    tier;
    eff_sym = reader_sym;
    eff_args = [ token_ty ];
    ops =
      [
        {
          op_idx = 0;
          params = [ (p, unit_ty) ];
          k_mode = KTail (k, k_ty);
          body;
        };
      ];
  }

let fail_handler () =
  let m = key "message" in
  {
    tier = HTier_abort;
    eff_sym = fail_effect_sym;
    eff_args = [];
    ops =
      [
        {
          op_idx = 0;
          params = [ (m, string_ty) ];
          k_mode = KUnused;
          body = CDataCon (err_ctor, [], [ CVar m ]);
        };
      ];
  }

let ok_ret_body () =
  let r = key "result" in
  (r, CDataCon (ok_ctor, [], [ CVar r ]))

let perform ?(eff_args = []) eff_sym args =
  CPerform { eff_sym; eff_args; op_idx = 0; args }

let run_body reader_args =
  let tmp = key "tmp" in
  CLet
    {
      var = tmp;
      qty = QOmega;
      ty = token_ty;
      rhs = perform ~eff_args:reader_args reader_sym [ CLit LUnit ];
      body = perform fail_effect_sym [ CLit (LString "boom") ];
    }

let flat_multi_effect_handle () =
  let ret_var, ret_body = ok_ret_body () in
  let handler =
    CHandle
      {
        handlers = [ reader_handler (); fail_handler () ];
        body = run_body [ token_ty ];
        body_ty = token_ty;
        ans_ty = outcome_ty;
        ret_var;
        ret_body;
      }
  in
  check (one "runWithCfg" outcome_ty handler)

let scoped_handle make_body =
  let p = key "p" in
  let k = key "k" in
  let k_ty = CPi (bind_sym k token_ty, empty_row, outcome_ty) in
  let handler =
    {
      tier = HTier_ctl_scoped;
      eff_sym = ctrl_sym;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (p, unit_ty) ];
            k_mode = KScoped (k, k_ty);
            body = make_body k;
          };
        ];
    }
  in
  let ret_var, ret_body = ok_ret_body () in
  CHandle
    {
      handlers = [ handler ];
      body = perform ctrl_sym [ CLit LUnit ];
      body_ty = token_ty;
      ans_ty = outcome_ty;
      ret_var;
      ret_body;
    }

let scoped_affine () =
  let body k = CApp (CVar k, QOmega, token_value) in
  check (one "scopedAffine" outcome_ty (scoped_handle body))

let scoped_duplicate () =
  let body k =
    let tmp = bind "tmp" outcome_ty in
    CLet
      {
        var = tmp.var;
        qty = QOmega;
        ty = outcome_ty;
        rhs = CApp (CVar k, QOmega, token_value);
        body = CApp (CVar k, QOmega, token_value);
      }
  in
  rejects (one "scopedDuplicate" outcome_ty (scoped_handle body))

let scoped_closure () =
  let body k =
    let x = bind "x" token_ty in
    let fn = key "fn" in
    let fn_ty = CPi (x, empty_row, outcome_ty) in
    let rhs = CLam (x, CApp (CVar k, QOmega, CVar x.var)) in
    CLet
      {
        var = fn;
        qty = QOmega;
        ty = fn_ty;
        rhs;
        body = CApp (CVar fn, QOmega, token_value);
      }
  in
  rejects (one "scopedClosure" outcome_ty (scoped_handle body))

let detached_handle op_body =
  let p = key "p" in
  let k = key "k" in
  let ret_var, ret_body = ok_ret_body () in
  let scope_adopt_sym = def_key "scope_adopt" in
  let adopt_ty =
    CPi
      ( bind "scope" scope_ty,
        empty_row,
        CPi (bind "continuation" token_ty, empty_row, outcome_ty) )
  in
  let adopt_def =
    def ~transparent:false ~intrinsic:(Some Intrinsic_id.Scope_adopt) scope_adopt_sym adopt_ty None
  in
  let handler =
    {
      tier = HTier_ctl_detached;
      eff_sym = ctrl_sym;
      eff_args = [];
      ops =
        [
          {
            op_idx = 0;
            params = [ (p, unit_ty) ];
            k_mode = KDetached (k, token_ty);
            body = op_body k;
          };
        ];
    }
  in
  let handler =
    CHandle
      {
        handlers = [ handler ];
        body = perform ctrl_sym [ CLit LUnit ];
        body_ty = token_ty;
        ans_ty = outcome_ty;
        ret_var;
        ret_body;
      }
  in
  assemble [ adopt_def; definition (def_key "detached") outcome_ty handler ]

let detached_adopt () =
  let op_body k =
    CIntrinsic
      ( Intrinsic_id.Scope_adopt,
        [],
        [ CGlobal (scope_value_sym, []); CVar k ] )
  in
  check (detached_handle op_body)

let detached_bare_escape () =
  let op_body k =
    let tmp = bind "raw" token_ty in
    CLet
      {
        var = tmp.var;
        qty = QOmega;
        ty = token_ty;
        rhs = CVar k;
        body = CDataCon (ok_ctor, [], [ token_value ]);
      }
  in
  rejects (detached_handle op_body)

let yield_row =
  {
    eff_items =
      [ CTyCon (yield_sym, [], [ token_ty ]); CTyCon (yield_sym, [], [ string_ty ]) ];
    eff_tail = None;
  }

let mask_module skip eff_sym eff_args =
  let x = bind "x" unit_ty in
  let u = bind "u" unit_ty in
  let mask =
    CMask { skip; eff_sym; eff_args; body = CLam (u, CLit LUnit) }
  in
  one "masked" (CPi (x, yield_row, unit_ty)) (CLam (x, mask))

let mask_skip0 () = check (mask_module 0 yield_sym [ token_ty ])
let mask_skip1 () = check (mask_module 1 yield_sym [ string_ty ])

let mask_missing () =
  rejects (mask_module 0 other_sym [])

let mask_abstract () =
  rejects (mask_module 0 (key "abstract_effect") [])

let mask_wrong_instance () =
  rejects (mask_module 0 yield_sym [ string_ty ])

let qzero_arrow_effect () =
  let erased = bind ~qty:QZero "erased" token_ty in
  let ty = CPi (erased, { eff_items = [ marker_item div_sym ]; eff_tail = None }, token_ty) in
  rejects (assemble [ def (def_key "bad_qzero_arrow") ty None ])

let debug_todo_qzero_proof () =
  let pf = bind ~qty:QZero "proof" token_ty in
  let ty = CPi (pf, empty_row, token_ty) in
  let body = CLam (pf, CIntrinsic (Intrinsic_id.Debug_todo, [], [])) in
  rejects (one "forged_proof" ty body)

let debug_todo_type_position () =
  let field = bind "bad" (CIntrinsic (Intrinsic_id.Debug_todo, [], [])) in
  let decl =
    nominal (def_key "BadNominal") [] (sort 0)
      (Struct [ { field_name = "bad"; field_sym = None; field_binder = field; field_default = None } ])
  in
  rejects (assemble ~nominals:[ decl ] [])

let effect_op_qzero_param () =
  let p = bind ~qty:QZero "p" token_ty in
  let op_ty = CPi (p, empty_row, token_ty) in
  let decl =
    nominal (def_key "BadEffect") [] SEffect
      (Effect [ { op_sym = def_key "bad_op"; op_ty } ])
  in
  rejects (assemble ~nominals:[ decl ] [])

let slevel_restricted_to_prenex_erased () =
  rejects (assemble [ def (def_key "naked_level") (CSort SLevel) None ]);
  let u = bind ~qty:QOmega "u" (CSort SLevel) in
  rejects (assemble [ def (def_key "runtime_level") (arrow u token_ty) None ])

let unbound_local () =
  let arg = bind "x" token_ty in
  let mk body = one "scope" (arrow arg token_ty) (CLam (arg, body)) in
  check (mk (CVar arg.var));
  rejects (mk (CVar (key "unsolved")))

let erased_read_runtime () =
  let arg = bind "x" token_ty in
  let erased = bind ~qty:QZero "erased" token_ty in
  let body =
    CLam
      ( arg,
        CLet
          {
            var = erased.var;
            qty = QZero;
            ty = token_ty;
            rhs = token_value;
            body = CVar erased.var;
          } )
  in
  rejects (one "erasedRead" (arrow arg token_ty) body)

let raw_application_quantity () =
  let erased = bind ~qty:QZero "erased" token_ty in
  let arg = bind "runtime" token_ty in
  let identity = CLam (erased, CLam (arg, CVar arg.var)) in
  let mk qty = one "erasure" (arrow arg token_ty) (CApp (identity, qty, token_value)) in
  check (mk QZero);
  rejects (mk QOmega)

let universe_field_bound () =
  let obj = def_key "Container" in
  let mk ty =
    let field_binder = bind "contents" ty in
    let field =
      { field_name = "contents"; field_sym = None; field_binder; field_default = None }
    in
    assemble ~nominals:[ nominal obj [] (sort 0) (Struct [ field ]) ] []
  in
  check (mk token_ty);
  rejects (mk (CSort (sort 0)))

let void_empty_match () =
  let v = bind "v" void_ty in
  let motive = CLam (bind "scrut" void_ty, token_ty) in
  let rhs =
    CMatch
      {
        scrut = CVar v.var;
        scrut_ty = void_ty;
        motive;
        branches = [];
        impossible_ctors = [];
      }
  in
  check (one "absurd" (arrow v token_ty) (CLam (v, rhs)))

let exhaustive_match () =
  let arg = bind "arg" token_ty in
  let motive = CLam (bind "scrut" token_ty, token_ty) in
  let mk branches impossible_ctors =
    let rhs =
      CMatch
        {
          scrut = CVar arg.var;
          scrut_ty = token_ty;
          motive;
          branches;
          impossible_ctors;
        }
    in
    one "case" (arrow arg token_ty) (CLam (arg, rhs))
  in
  check (mk [ { ctor_sym = token_ctor; bound_vars = []; rhs = token_value } ] []);
  rejects (mk [] [ (token_ctor, WDisjoint_ctor) ]);
  rejects (mk [] [ (token_ctor, WDecide_contra) ])

let verified_decide_impossibility_witness () =
  let box = def_key "Box" in
  let box_param = bind ~qty:QZero "box_index" nat_ty in
  let box_ctor = ctor_key box "Mk" in
  let box_at n = CTyCon (box, [], [ CLit (LNat n) ]) in
  let box_decl =
    nominal box [ box_param ] (sort 0)
      (Enum [ ctor box_ctor (box_at (Z.of_int 2)) ])
  in
  let scrut_ty = box_at (Z.of_int 5) in
  let arg = bind "arg" scrut_ty in
  let motive = CLam (bind "scrut" scrut_ty, token_ty) in
  let body =
    CLam
      ( arg,
        CMatch
          {
            scrut = CVar arg.var;
            scrut_ty;
            motive;
            branches = [];
            impossible_ctors = [ (box_ctor, WDecide_contra) ];
          } )
  in
  check
    (assemble ~nominals:[ box_decl ]
       [ definition (def_key "impossible") (arrow arg token_ty) body ])

let join_tail_position () =
  let arg = bind "arg" token_ty in
  let label = key "label" in
  let mk rest =
    let rhs =
      CJoin
        {
          label;
          params = [];
          join_ty = token_ty;
          join_eff = empty_row;
          join_body = token_value;
          rest;
        }
    in
    one "jump" (arrow arg token_ty) (CLam (arg, rhs))
  in
  let jump = CJump (label, []) in
  check (mk jump);
  let x = bind "x" token_ty in
  rejects (mk (CApp (CLam (x, CVar x.var), QOmega, jump)))

let effect_row_parameter () =
  let contract = def_key "Callable" in
  let e = bind ~qty:QZero "e" (CSort SEffects) in
  let arg = bind "arg" token_ty in
  let open_row = { eff_items = []; eff_tail = Some e.var } in
  let method_binder = bind "call" (CPi (arg, open_row, token_ty)) in
  let fields =
    [
      {
        field_name = "call";
        field_sym = None;
        field_binder = method_binder;
        field_default = None;
      };
    ]
  in
  let contract_def = nominal contract [ e ] (STrait (LConst 0)) (Trait fields) in
  let args = [ CEffRow empty_row ] in
  let ty = CTyCon (contract, [], args) in
  let dict = CStruct (contract, args, [ CLam (arg, CVar arg.var) ]) in
  check
    (assemble ~nominals:[ contract_def ]
       [ definition (def_key "dict") ty dict ])

(* ------------------------------------------------------------------ *)
(* NbE, Delta eligibility, and Decide                                  *)
(* ------------------------------------------------------------------ *)

let pure_nat_function_unfolds () =
  let sym = def_key "add65" in
  let n = bind "n" nat_ty in
  let ty = CPi (n, empty_row, nat_ty) in
  let body =
    CLam
      ( n,
        CIntrinsic (Intrinsic_id.Nat_add, [], [ CLit (LNat (Z.of_int 65)); CVar n.var ]) )
  in
  let d = definition sym ty body in
  let local = Core_env.add_module env (assemble [ d ]) in
  Alcotest.(check bool) "pure structural Nat body is delta eligible" true
    (Core_env.delta_eligible local d);
  let neutral = CVar (key "neutral") in
  let lhs = CApp (CGlobal (sym, []), QOmega, neutral) in
  let rhs =
    CDataCon
      ( nat_succ_ctor,
        [],
        [ CIntrinsic (Intrinsic_id.Nat_add, [], [ CLit (LNat (Z.of_int 64)); neutral ]) ] )
  in
  Alcotest.(check bool) "65 + n normalizes to Succ (64 + n)" true
    (Nbe.conv local lhs rhs)

let fire_triangle_excludes name body_of =
  let sym = def_key name in
  let n = bind "n" nat_ty in
  let ty = CPi (n, empty_row, nat_ty) in
  let d = definition sym ty (CLam (n, body_of n.var)) in
  let local = Core_env.add_module env (assemble [ d ]) in
  Alcotest.(check bool) (name ^ " is not delta eligible") false
    (Core_env.delta_eligible local d);
  let call = CApp (CGlobal (sym, []), QOmega, CLit (LNat Z.one)) in
  match Nbe.normalize local call with
  | CApp (CGlobal (s, []), QOmega, CLit (LNat k)) ->
      Alcotest.(check bool) (name ^ " stays a rigid global neutral") true
        (Symbol.equal s sym && Z.equal k Z.one)
  | _ -> Alcotest.fail (name ^ " was unfolded instead of staying rigid")

let fire_triangle_handle () =
  fire_triangle_excludes "with_handle" (fun _ ->
      CHandle
        {
          handlers = [];
          body = CLit (LNat (Z.of_int 9));
          body_ty = nat_ty;
          ans_ty = nat_ty;
          ret_var = key "ret";
          ret_body = CLit (LNat (Z.of_int 9));
        })

let fire_triangle_local_run () =
  fire_triangle_excludes "with_local_run" (fun _ ->
      CIntrinsic (Intrinsic_id.Local_run, [], [ CLit LUnit ]))

let fire_triangle_cell_new () =
  fire_triangle_excludes "with_cell_new" (fun _ ->
      CIntrinsic (Intrinsic_id.Cell_new, [], [ CLit LUnit ]))

let fire_triangle_debug_todo () =
  fire_triangle_excludes "with_todo" (fun _ ->
      CIntrinsic (Intrinsic_id.Debug_todo, [], []))

let effectful_arrow_not_unfolded () =
  let unfolded = ref Symbol.Set.empty in
  let local = env_with_unfold (fun sym -> unfolded := Symbol.Set.add sym !unfolded) in
  let arg = bind "arg" token_ty in
  let mk name eff =
    definition (def_key name) (CPi (arg, eff, token_ty)) (CLam (arg, CVar arg.var))
  in
  let pure = mk "pure_signature" empty_row in
  let eff =
    mk "effectful_signature"
      { eff_items = [ marker_item div_sym ]; eff_tail = None }
  in
  let local = Core_env.add_module local (assemble [ pure; eff ]) in
  let call d = CApp (CGlobal (d.def_sym, []), QOmega, token_value) in
  Alcotest.(check bool) "pure signature unfolds" true (Nbe.conv local (call pure) token_value);
  Alcotest.(check bool) "effectful signature stays rigid" false
    (Nbe.conv local (call eff) token_value);
  Alcotest.(check bool) "only the pure unfolding is reported" true
    (Symbol.Set.equal !unfolded (Symbol.Set.singleton pure.def_sym))

let array_length_literal () =
  let lit =
    CIntrinsic
      ( Intrinsic_id.Imm_array_lit,
        [],
        [
          token_ty;
          CLit (LNat Z.one);
          CLit (LNat (Z.of_int 2));
          CLit (LNat (Z.of_int 3));
        ] )
  in
  let len = CIntrinsic (Intrinsic_id.Imm_array_length, [], [ lit ]) in
  Alcotest.(check bool) "immArrayLength [T; a; b; c] reduces to 3" true
    (Nbe.conv env len (CLit (LNat (Z.of_int 3))))

let array_length_append () =
  let xs = CVar (key "xs") and ys = CVar (key "ys") in
  let append = CIntrinsic (Intrinsic_id.Imm_array_append, [], [ xs; ys ]) in
  let lhs = CIntrinsic (Intrinsic_id.Imm_array_length, [], [ append ]) in
  let rhs =
    CIntrinsic
      ( Intrinsic_id.Nat_add,
        [],
        [
          CIntrinsic (Intrinsic_id.Imm_array_length, [], [ xs ]);
          CIntrinsic (Intrinsic_id.Imm_array_length, [], [ ys ]);
        ] )
  in
  Alcotest.(check bool) "immArrayLength distributes over immArrayAppend" true
    (Nbe.conv env lhs rhs)

let decide_harvests_size_ok () =
  let eq_sym = def_key "Equal" in
  let eq_ctor_sym = ctor_key eq_sym "Refl" in
  let eq_a = bind ~qty:QZero "eq_type" (CSort (sort 0)) in
  let eq_lhs = bind ~qty:QZero "eq_lhs" (CVar eq_a.var) in
  let eq_rhs = bind ~qty:QZero "eq_rhs" (CVar eq_a.var) in
  let eq_refl_x = bind ~qty:QZero "eq_x" (CVar eq_a.var) in
  let eq_type a l r = CTyCon (eq_sym, [], [ a; l; r ]) in
  let eq_decl =
    nominal eq_sym [ eq_a; eq_lhs; eq_rhs ] (sort 0)
      (Enum
         [
           {
             ctor_sym = eq_ctor_sym;
             ctor_implicits = [ eq_refl_x ];
             ctor_args = [];
             ctor_record = None;
             ctor_ret =
               eq_type (CVar eq_a.var) (CVar eq_refl_x.var) (CVar eq_refl_x.var);
           };
         ])
  in
  let vec_sym = def_key "Vec" in
  let vec_n = bind ~qty:QZero "vec_len" nat_ty in
  let vec_a = bind ~qty:QZero "vec_elem" (CSort (sort 0)) in
  let vec_raw = bind "raw" (array_ty (CVar vec_a.var)) in
  let vec_size =
    bind ~qty:QZero "sizeOk"
      (eq_type nat_ty
         (CIntrinsic (Intrinsic_id.Imm_array_length, [], [ CVar vec_raw.var ]))
         (CVar vec_n.var))
  in
  let raw_field =
    {
      field_name = "raw";
      field_sym = None;
      field_binder = vec_raw;
      field_default = None;
    }
  in
  let size_field =
    {
      field_name = "sizeOk";
      field_sym = None;
      field_binder = vec_size;
      field_default = None;
    }
  in
  let vec_decl =
    nominal vec_sym [ vec_n; vec_a ] (sort 0) (Struct [ raw_field; size_field ])
  in
  let local_env =
    Core_env.add_module env (assemble ~nominals:[ eq_decl; vec_decl ] [])
  in
  let m = key "m" and n = key "n" in
  let xs = key "xs" and ys = key "ys" in
  let vec_ty len = CTyCon (vec_sym, [], [ CVar len; token_ty ]) in
  let raw_of v = CProj { target = CVar v; struct_sym = vec_sym; field_idx = 0 } in
  let append =
    CIntrinsic (Intrinsic_id.Imm_array_append, [], [ raw_of xs; raw_of ys ])
  in
  let goal =
    eq_type nat_ty
      (CIntrinsic (Intrinsic_id.Imm_array_length, [], [ append ]))
      (CIntrinsic (Intrinsic_id.Nat_add, [], [ CVar m; CVar n ]))
  in
  let locals = [ (xs, vec_ty m); (ys, vec_ty n) ] in
  let witness = Decide.prove ~locals local_env ~assumptions:[] ~goal in
  match witness with
  | None -> Alcotest.fail "Decide did not harvest the QZero sizeOk refinements"
  | Some w ->
      Alcotest.(check bool) "Decide independently checks the harvested proof" true
        (Decide.check local_env ~locals ~assumptions:[] ~goal w);
      Alcotest.(check bool) "without the refinements the goal is not provable" true
        (Option.is_none (Decide.prove local_env ~assumptions:[] ~goal))

let very_large_offset () =
  let neutral = CVar (key "neutral") in
  let add n = CIntrinsic (Intrinsic_id.Nat_add, [], [ CLit (LNat n); neutral ]) in
  let n = Z.shift_left Z.one 256 in
  Alcotest.(check bool) "offset still folds above word size" true
    (Nbe.conv env (add (Z.succ n)) (CDataCon (nat_succ_ctor, [], [ add n ])))

let prenex_levels () =
  let l = bind ~qty:QZero ~info:BImplicit "u" (CSort SLevel) in
  let r = bind ~qty:QZero ~info:BImplicit "renamed" (CSort SLevel) in
  let indexed b = CSort (SType (LVar b.var)) in
  Alcotest.(check bool) "universe binders compare up to alpha-renaming" true
    (Nbe.conv env (arrow l (indexed l)) (arrow r (indexed r)));
  let sym = def_key "universe_alias" in
  let ty = arrow l (CSort (SType (LSucc (LVar l.var)))) in
  let body = CLam (l, indexed l) in
  let d = definition sym ty body in
  check (assemble [ d ]);
  let local = Core_env.add_module env (assemble [ d ]) in
  Alcotest.(check bool) "global level arguments instantiate its body" true
    (Nbe.conv local (CGlobal (sym, [ LConst 2 ])) (CSort (sort 2)));
  let s = def_key "Small" in
  let mk ty =
    let b = bind "field" ty in
    assemble ~nominals:[ nominal s [ l ] (sort 1)
      (Struct [ { field_name = "field"; field_sym = None; field_binder = b; field_default = None } ]) ] []
  in
  check (mk (CSort (sort 0)));
  rejects (mk (indexed l))

let max_of_maxima () =
  let a = LVar (key "a") and b = LVar (key "b") in
  let c = LVar (key "c") and d = LVar (key "d") in
  let max = Core_term.level_max in
  Alcotest.(check bool) "combining two maxima terminates and preserves all bounds" true
    (Core_term.level_equal (max (max a b) (max c d)) (max (max d a) (max b c)))

let row_beta () =
  let e = bind ~qty:QZero "e" (CSort SEffects) in
  let arg = bind "x" token_ty in
  let pi = CPi (arg, { eff_items = []; eff_tail = Some e.var }, token_ty) in
  let inst = CApp (CLam (e, pi), QZero, CEffRow empty_row) in
  Alcotest.(check bool) "NbE beta-instantiates a latent row" true
    (Nbe.conv env inst (arrow arg token_ty))

let bool_iota () =
  let equals x y = CIntrinsic (Intrinsic_id.Nat_eq, [], [ CLit (LNat x); CLit (LNat y) ]) in
  let branch ctor value =
    { ctor_sym = ctor; bound_vars = []; rhs = CLit (LString value) }
  in
  let choose scrut =
    CMatch
      {
        scrut;
        scrut_ty = bool_ty;
        motive = CLit LUnit;
        branches =
          [
            branch bool_false_ctor "miss";
            branch bool_true_ctor "hit";
          ];
        impossible_ctors = [];
      }
  in
  Alcotest.(check bool) "Bool constructor and true intrinsic compare equally" true
    (Nbe.conv env (CDataCon (bool_true_ctor, [], [])) (equals Z.one Z.one));
  Alcotest.(check bool) "false intrinsic selects the false branch" true
    (Nbe.conv env (choose (equals Z.one Z.zero)) (CLit (LString "miss")))

(* ------------------------------------------------------------------ *)
(* Positivity & Totality                                               *)
(* ------------------------------------------------------------------ *)

let rose_tree_positive () =
  let rose = def_key "RoseTree" in
  let param = bind ~qty:QZero "a" (CSort (sort 0)) in
  let rose_ty = CTyCon (rose, [], [ CVar param.var ]) in
  let rose_ctor = ctor_key rose "Rose" in
  let payload = bind "payload" (CVar param.var) in
  let children = bind "children" (array_ty rose_ty) in
  let decl =
    nominal rose [ param ] (sort 0)
      (Enum [ ctor ~args:[ payload; children ] rose_ctor rose_ty ])
  in
  Positivity.check_module env (assemble ~nominals:[ decl ] []);
  Alcotest.(check bool) "Array is covariant and strictly positive" true
    (match Positivity.summary env array_sym with
    | [ (Positivity.Covariant, Positivity.StrictlyPositive) ] -> true
    | _ -> false)

let negative_effect_rejected () =
  let loop = def_key "Loop" in
  let op_sym = def_key "Loop_omega" in
  let unit_arg = bind "u" unit_ty in
  let thunk_unit = bind "u2" unit_ty in
  let loop_ty = CTyCon (loop, [], []) in
  let op_ty =
    CPi
      ( unit_arg,
        empty_row,
        CPi (thunk_unit, { eff_items = [ loop_ty ]; eff_tail = None }, void_ty) )
  in
  let decl =
    nominal loop [] SEffect (Effect [ { op_sym; op_ty } ])
  in
  match Positivity.check_module env (assemble ~nominals:[ decl ] []) with
  | () -> Alcotest.fail "negative self-referential effect was accepted"
  | exception Diagnostic.Error d ->
      Alcotest.(check string) "Positivity stage" "Positivity"
        (Diagnostic.stage_name d.stage)

let negative_scope_smuggling_rejected () =
  let loop = def_key "Loop" in
  let knot = def_key "Knot" in
  let loop_ty = CTyCon (loop, [], []) in
  let knot_ty = CTyCon (knot, [], []) in
  let loop_op_ty = CPi (bind "u" unit_ty, empty_row, knot_ty) in
  let loop_decl =
    nominal loop [] SEffect
      (Effect [ { op_sym = def_key "Loop_op"; op_ty = loop_op_ty } ])
  in
  let field_binder =
    bind "sc"
      (CTyCon
         ( scope_sym,
           [],
           [ region_const; CEffRow { eff_items = [ loop_ty ]; eff_tail = None } ] ))
  in
  let knot_decl =
    nominal knot [] (sort 0)
      (Struct
         [ { field_name = "sc"; field_sym = None; field_binder; field_default = None } ])
  in
  match Positivity.check_module env (assemble ~nominals:[ loop_decl; knot_decl ] []) with
  | () -> Alcotest.fail "negative occurrence through contravariant Scope was accepted"
  | exception Diagnostic.Error d ->
      Alcotest.(check string) "Positivity stage" "Positivity"
        (Diagnostic.stage_name d.stage)

let no_local_closure_rules () =
  let s = key "s" in
  let region = CVar s in
  let cell_mut_array =
    CTyCon (cell_sym, [], [ region; CTyCon (mut_array_sym, [], [ region; int_ty ]) ])
  in
  let pure_arrow = CPi (bind "x" int_ty, empty_row, int_ty) in
  let local_arrow =
    CPi
      ( bind "x" unit_ty,
        { eff_items = [ local_item region ]; eff_tail = None },
        unit_ty )
  in
  let ref_ty = CTyCon (ref_sym, [], [ region; int_ty ]) in
  Alcotest.(check bool) "Cell s (MutArray s Int) has no local closure" true
    (Totality.no_local_closure env s cell_mut_array);
  Alcotest.(check bool) "pure arrow Int -> Int has no local closure" true
    (Totality.no_local_closure env s pure_arrow);
  Alcotest.(check bool) "Unit ->[Local s] Unit captures the region" false
    (Totality.no_local_closure env s local_arrow);
  Alcotest.(check bool) "Ref s Int is rejected by no_local_closure" false
    (Totality.no_local_closure env s ref_ty)

let div_contract () =
  let arg = bind "arg" token_ty in
  let sym = def_key "loop" in
  let body = CLam (arg, CApp (CGlobal (sym, []), QOmega, CVar arg.var)) in
  let mk eff = assemble [ definition sym (CPi (arg, eff, token_ty)) body ] in
  let div_row = { eff_items = [ marker_item div_sym ]; eff_tail = None } in
  Totality.check_module env (mk div_row);
  match Totality.check_module env (mk empty_row) with
  | () -> Alcotest.fail "a pure signature must not admit this loop"
  | exception Diagnostic.Error d ->
      Alcotest.(check string) "precise phase" "Totality" (Diagnostic.stage_name d.stage)

(* ------------------------------------------------------------------ *)
(* Trait_db sealed Send & coherence                                    *)
(* ------------------------------------------------------------------ *)

let send_trait_sym = def_key "SendTrait"
let send_db =
  let db = Trait_db.create () in
  Trait_db.register_trait db send_trait_sym [];
  Trait_db.register_sealed db send_trait_sym Intrinsic_id.Trait_send;
  db

let send_goal ty = CTyCon (send_trait_sym, [], [ ty ])

let send_accepts_array () =
  let u = Unify.create env in
  let target = array_ty int_ty in
  match Trait_db.solve send_db u span ~locals:[] ~goal:(send_goal target) with
  | CStruct (sym, [ idx ], []) ->
      Alcotest.(check bool) "Send (Array Int) synthesizes its sealed dictionary" true
        (Symbol.equal sym send_trait_sym && Nbe.conv env idx target)
  | _ -> Alcotest.fail "expected an indexed empty Send dictionary"

let send_rejects label ty =
  let u = Unify.create env in
  match Trait_db.solve send_db u span ~locals:[] ~goal:(send_goal ty) with
  | _ -> Alcotest.fail (label ^ ": Send accepted a non-sendable type")
  | exception Diagnostic.Error d ->
      Alcotest.(check string) label "Elaborate" (Diagnostic.stage_name d.stage)

let send_rejections () =
  let closed_region = CTyCon (region_sym, [], []) in
  send_rejects "Cell" (CTyCon (cell_sym, [], [ closed_region; int_ty ]));
  send_rejects "Scope" (CTyCon (scope_sym, [], [ closed_region; CEffRow empty_row ]));
  send_rejects "arrow" (CPi (bind "x" int_ty, empty_row, int_ty));
  send_rejects "Bytes" bytes_ty;
  send_rejects "Domain" (CTyCon (domain_sym, [], [ int_ty ]))

let ambiguous_instance () =
  let param = bind ~qty:QZero "type" (CSort (sort 0)) in
  let contract = def_key "Contract" in
  let nominal_contract = nominal contract [ param ] (STrait (LConst 0)) (Trait []) in
  let other = def_key "OtherNominal" in
  let candidate ty = CTyCon (contract, [], [ ty ]) in
  let local_env =
    Core_env.add_module env
      (assemble ~nominals:[ nominal_contract; nominal other [] (sort 0) Abstract ] [])
  in
  let u = Unify.create local_env and db = Trait_db.create () in
  Trait_db.register_trait db contract [];
  let add name ty =
    let sym = def_key name in
    Trait_db.add db u
      { sym; vars = []; prerequisites = []; head = candidate ty; span };
    sym
  in
  let token_impl = add "token_instance" token_ty in
  ignore (add "other_instance" (CTyCon (other, [], [])));
  let unknown = Unify.fresh u span ~kind:(CSort (sort 0)) in
  (match Trait_db.solve db u span ~locals:[] ~goal:(candidate unknown) with
  | _ -> Alcotest.fail "instance order silently resolved an ambiguous goal"
  | exception Diagnostic.Error d ->
      Alcotest.(check string) "precise phase" "Elaborate" (Diagnostic.stage_name d.stage));
  Alcotest.(check bool) "failed search did not specialize the unknown" true
    (Unify.has_unsolved_in u unknown);
  match Trait_db.solve db u span ~locals:[] ~goal:(candidate token_ty) with
  | CGlobal (resolved, []) ->
      Alcotest.(check int) "known anchor selects the matching instance" token_impl.id
        resolved.id
  | _ -> Alcotest.fail "expected the concrete instance"

let local_superclass () =
  let param = bind ~qty:QZero "type" (CSort (sort 0)) in
  let super = def_key "Super" in
  let derived = def_key "Derived" in
  let slot = bind "super" (CTyCon (super, [], [ CVar param.var ])) in
  let field =
    { field_name = "$super:Super"; field_sym = None; field_binder = slot; field_default = None }
  in
  let local_env =
    Core_env.add_module env
      (assemble ~nominals:[
        nominal super [ param ] (STrait (LConst 0)) (Trait []);
        nominal derived [ param ] (STrait (LConst 0)) (Trait [ field ]);
      ] [])
  in
  let u = Unify.create local_env and db = Trait_db.create () in
  let a = key "dict" in
  let locals = [ (CTyCon (derived, [], [ token_ty ]), CVar a) ] in
  match Trait_db.solve db u span ~locals ~goal:(CTyCon (super, [], [ token_ty ])) with
  | CProj { target = CVar source; struct_sym; field_idx = 0 } ->
      Alcotest.(check bool) "evidence comes from the given, not a global lookup" true
        (Symbol.equal a source && Symbol.equal derived struct_sym)
  | _ -> Alcotest.fail "expected a direct projection of the given superclass slot"

let nbe_sort_level_normalization () =
  let u = key "u" in
  let s1 = CSort (SType (LMax (LVar u, LConst 0))) in
  let s2 = CSort (SType (LVar u)) in
  Alcotest.(check bool) "VSort uses normalized level equality" true
    (Nbe.conv env s1 s2)

let core_lint_letrec_and_checks () =
  (* CLetRec body can reference the recursively bound variable. *)
  let f = key "f" in
  let x = bind "x" int_ty in
  let div_eff = CTyCon (div_sym, [], []) in
  let f_ty = CPi (x, { eff_items = [ div_eff ]; eff_tail = None }, int_ty) in
  let letrec_tm =
    CLetRec
      ( [ (f, f_ty, CLam (x, CApp (CVar f, QOmega, CVar x.var))) ],
        CApp (CVar f, QOmega, CLit (LInt 1L)) )
  in
  let u = bind "u" unit_ty in
  let fn_ty = CPi (u, { eff_items = [ div_eff ]; eff_tail = None }, int_ty) in
  Core_lint.check_module env (assemble [ definition (def_key "letrec_ok") fn_ty (CLam (u, letrec_tm)) ]);
  (* CMatchLit rejects mismatched literal type. *)
  let bad_lit =
    CMatchLit
      {
        scrut = CLit (LInt 1L);
        ty = int_ty;
        cases = [ (LString "bad", CLit (LInt 0L)) ];
        default = CLit (LInt 2L);
      }
  in
  (match Core_lint.check_module env (assemble [ definition (def_key "bad_lit") int_ty bad_lit ]) with
  | () -> Alcotest.fail "CMatchLit accepted mismatched literal type"
  | exception Diagnostic.Error _ -> ());
  (* CMatch rejects branch binder with wrong type. *)
  let opt_sym = def_key "OptT" in
  let a = bind ~qty:QZero "a" (CSort (sort 0)) in
  let some_sym = ctor_key opt_sym "SomeT" in
  let x_arg = bind "x" (CVar a.var) in
  let opt_decl =
    nominal opt_sym [ a ] (sort 0)
      (Enum [ ctor ~implicits:[ a ] ~args:[ x_arg ] some_sym (CTyCon (opt_sym, [], [ CVar a.var ])) ])
  in
  let env2 = Core_env.add_module env (assemble ~nominals:[ opt_decl ] []) in
  let scrut_b = bind "s" (CTyCon (opt_sym, [], [ int_ty ])) in
  let a' = key "a'" and bad_x = key "bx" in
  let bad_match =
    CLam
      ( scrut_b,
        CMatch
          {
            scrut = CVar scrut_b.var;
            scrut_ty = scrut_b.ty;
            motive = CLam (bind "m" scrut_b.ty, string_ty);
            branches =
              [
                {
                  ctor_sym = some_sym;
                  bound_vars = [ (a', QZero, CSort (sort 0)); (bad_x, QOmega, string_ty) ];
                  rhs = CVar bad_x;
                };
              ];
            impossible_ctors = [];
          } )
  in
  let bad_match_ty = CPi (scrut_b, empty_row, string_ty) in
  (match Core_lint.check_module env2 (assemble [ definition (def_key "bad_match") bad_match_ty bad_match ]) with
  | () -> Alcotest.fail "CMatch accepted branch with mismatched binder type"
  | exception Diagnostic.Error _ -> ())

let positivity_gadt_and_level_alignment () =
  (* GADT index parameter must be Invariant, not Irrelevant/Covariant. *)
  let expr_sym = def_key "GadtExpr" in
  let a = bind ~qty:QZero "a" (CSort (sort 0)) in
  let lit_sym = ctor_key expr_sym "Lit" in
  let expr_decl =
    nominal expr_sym [ a ] (sort 0)
      (Enum [ ctor ~args:[ bind "n" int_ty ] lit_sym (CTyCon (expr_sym, [], [ int_ty ])) ])
  in
  let env_g = Core_env.add_module env (assemble ~nominals:[ expr_decl ] []) in
  Alcotest.(check bool) "GADT index is Invariant" true
    (match Positivity.summary env_g expr_sym with
    | [ (Positivity.Invariant, _) ] -> true
    | _ -> false);
  (* SLevel-polymorphic nominal summary aligns with CTyCon args (excluding SLevel). *)
  let box_sym = def_key "PolyBox" in
  let u = bind ~qty:QZero "u" (CSort SLevel) in
  let t = bind ~qty:QZero "t" (CSort (SType (LVar u.var))) in
  let box_decl =
    nominal box_sym [ u; t ] (SType (LVar u.var))
      (Struct [ { field_name = "v"; field_sym = None; field_binder = bind "v" (CVar t.var); field_default = None } ])
  in
  let env_p = Core_env.add_module env (assemble ~nominals:[ box_decl ] []) in
  Alcotest.(check bool) "level-polymorphic nominal summary excludes SLevel" true
    (match Positivity.summary env_p box_sym with
    | [ (Positivity.Covariant, Positivity.StrictlyPositive) ] -> true
    | _ -> false)

let unify_alpha_row_tail () =
  let u = Unify.create env in
  let e1 = bind ~qty:QZero ~info:BImplicit "e1" (CSort SEffects) in
  let e2 = bind ~qty:QZero ~info:BImplicit "e2" (CSort SEffects) in
  let x1 = bind "x1" int_ty and x2 = bind "x2" int_ty in
  let t1 =
    CPi (e1, empty_row, CPi (x1, { eff_items = []; eff_tail = Some e1.var }, int_ty))
  in
  let t2 =
    CPi (e2, empty_row, CPi (x2, { eff_items = []; eff_tail = Some e2.var }, int_ty))
  in
  Unify.unify u Span.dummy t1 t2;
  Unify.finish u

let orphan_rule_rejects_third_party_module () =
  let mod_a = [ "ModA" ] in
  let tr_sym = Symbol.fresh ~module_path:mod_a ~ns:Symbol.Ns_def "TrA" in
  let ty_sym = Symbol.fresh ~module_path:mod_a ~ns:Symbol.Ns_def "TyA" in
  let a = bind ~qty:QZero "a" (CSort (sort 0)) in
  let tr_nom = nominal tr_sym [ a ] (STrait (LConst 0)) (Trait []) in
  let ty_nom = nominal ty_sym [] (sort 0) (Struct []) in
  let env_c =
    Core_env.add_module (Core_env.empty [ "ModC" ])
      (assemble ~nominals:[ tr_nom; ty_nom ] [])
  in
  let db = Trait_db.create () in
  let u = Unify.create env_c in
  let inst : Trait_db.instance =
    {
      sym = Symbol.fresh ~module_path:[ "ModC" ] ~ns:Symbol.Ns_def "inst_orphan";
      vars = [];
      prerequisites = [];
      head = CTyCon (tr_sym, [], [ CTyCon (ty_sym, [], []) ]);
      span = Span.dummy;
    }
  in
  match Trait_db.add db u inst with
  | () -> Alcotest.fail "1-param orphan instance in third-party module was accepted"
  | exception Diagnostic.Error _ -> ()

let () =
  Alcotest.run "Type Kernel"
    [
      ( "effect rows",
        List.map
          (fun (label, run) -> Alcotest.test_case label `Quick run)
          [
            ("open row widening keeps the tail flexible", open_row_widening);
            ("closed against open row leaves a residue", closed_against_open_residue);
            ("open row cannot gain an algebraic effect", open_row_negative);
            ("open rows widen by physical markers", marker_widening);
            ("Local meta adsorbs the innermost in-scope region", local_adsorption_inner);
            ("Local meta promotes past an out-of-scope region", local_adsorption_promotion);
            ("Local meta cannot escape its scope", local_adsorption_escape);
            ("join preserves distinct rigid Local markers", join_distinct_locals);
            ("join uses zip_longest and preserves a stacked effect", join_zip_longest_stack);
            ("Scope is contravariant in its effect row", scope_contravariance);
          ] );
      ( "core lint",
        List.map
          (fun (label, run) -> Alcotest.test_case label `Quick run)
          [
            ("flat multi-effect handle accepts a non-identity return", flat_multi_effect_handle);
            ("scoped affine resume is accepted once", scoped_affine);
            ("scoped resume rejects duplicate use", scoped_duplicate);
            ("scoped resume rejects closure capture", scoped_closure);
            ("detached resume passes through Scope.adopt", detached_adopt);
            ("detached resume cannot escape bare", detached_bare_escape);
            ("mask skip 0 removes the top repeated effect", mask_skip0);
            ("mask skip 1 masks the behind repeated effect", mask_skip1);
            ("mask of a missing effect is rejected", mask_missing);
            ("mask of an abstract effect is rejected", mask_abstract);
            ("mask of a mismatched instance is rejected", mask_wrong_instance);
            ("0-quantity arrow cannot carry effects", qzero_arrow_effect);
            ("todo cannot forge a 0-quantity proof", debug_todo_qzero_proof);
            ("todo cannot appear in a type position", debug_todo_type_position);
            ("Effect operation cannot take an erased parameter", effect_op_qzero_param);
            ("SLevel is restricted to prenex erased binders", slevel_restricted_to_prenex_erased);
            ("unbound local is rejected", unbound_local);
            ("erased variable cannot be read at runtime", erased_read_runtime);
            ("beta reduction cannot hide a wrong application quantity", raw_application_quantity);
            ("nominal field cannot exceed its universe", universe_field_bound);
            ("Void admits the empty match", void_empty_match);
            ("match refuses unverified impossibility witnesses", exhaustive_match);
            ("match accepts a Decide-verified impossibility witness", verified_decide_impossibility_witness);
            ("jump is only valid in tail position", join_tail_position);
            ("effect row parameters instantiate dictionary methods", effect_row_parameter);
            ("CLetRec body scope, CMatch binder types, CMatchLit", core_lint_letrec_and_checks);
          ] );
      ( "nbe",
        List.map
          (fun (label, run) -> Alcotest.test_case label `Quick run)
          [
            ("pure structural Nat function unfolds", pure_nat_function_unfolds);
            ("CHandle body is not delta eligible", fire_triangle_handle);
            ("Local_run body is not delta eligible", fire_triangle_local_run);
            ("Cell_new body is not delta eligible", fire_triangle_cell_new);
            ("Debug_todo body is not delta eligible", fire_triangle_debug_todo);
            ("effectful signature is not delta expanded", effectful_arrow_not_unfolded);
            ("immArrayLength of a literal reduces to its length", array_length_literal);
            ("immArrayLength distributes over immArrayAppend", array_length_append);
            ("Decide harvests QZero sizeOk refinements", decide_harvests_size_ok);
            ("arbitrary precision open Nat offset", very_large_offset);
            ("prenex levels instantiate and retain bounds", prenex_levels);
            ("maximum of maxima normalizes", max_of_maxima);
            ("NbE beta instantiates a latent effect row", row_beta);
            ("Bool constructors and intrinsic results share iota reduction", bool_iota);
            ("VSort uses normalized universe level equality", nbe_sort_level_normalization);
            ("Unify preserves alpha-renamed row tail variables", unify_alpha_row_tail);
          ] );
      ( "positivity and totality",
        List.map
          (fun (label, run) -> Alcotest.test_case label `Quick run)
          [
            ("RoseTree with Array is strictly positive", rose_tree_positive);
            ("negative self-referential Effect is rejected", negative_effect_rejected);
            ("negative occurrence through contravariant Scope is rejected", negative_scope_smuggling_rejected);
            ("no_local_closure allows local containers and pure arrows", no_local_closure_rules);
            ("declared Div admits a loop but a pure arrow does not", div_contract);
            ("GADT index invariance and SLevel variance alignment", positivity_gadt_and_level_alignment);
          ] );
      ( "trait database",
        List.map
          (fun (label, run) -> Alcotest.test_case label `Quick run)
          [
            ("Send accepts Array Int", send_accepts_array);
            ("Send rejects non-sendable closed types", send_rejections);
            ("underdetermined goals do not commit an instance by order", ambiguous_instance);
            ("a lexical given supplies its superclass by projection", local_superclass);
            ("1-param orphan instance in third-party module is rejected", orphan_rule_rejects_third_party_module);
          ] );
    ]
