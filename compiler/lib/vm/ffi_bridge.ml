(* Layer 3 §4.1: FFI bridge for the live bytecode VM.

   Every statically linked [Intrinsic_id.t] primitive is dispatched here over
   the runtime value representation documented in [Bytecode].  Two host
   callbacks keep the bridge independent of the evaluator:

   - [call] invokes an arbitrary VM function value (the CPS primitives and
     [Scope] / [Async] runners need this);
   - [state_get] / [state_set] address `#[state]` slots.  Gate 3
     (`birth_epoch == schema_epoch`) is enforced here, unconditionally, even
     while a [Scope] cleanup runs.

   `[ocaml| ... |]` stubs are cached by MD5 digest.  Registering a host
   callback once per digest keeps normal hot reload away from `ocamlopt`;
   [precompile_stub] is the explicit, opt-in path that fills the `.cmxs`
   cache, and [run_ext_ocaml] will load such a cached plugin with [Dynlink]. *)

type env = {
  call : Obj.t -> Obj.t array -> Obj.t;
  state_get : Symbol.t -> Obj.t;
  state_set : Symbol.t -> Obj.t -> unit;
  current_span : unit -> string;
  current_stack : unit -> Sym_cell.frame_info list;
}

type any_box = { ab_type_id : string; ab_value : Obj.t }

type send_any_box = { sab_type_id : string; sab_value : Obj.t }

(* ------------------------------------------------------------------ *)
(* Value coercions                                                     *)
(* ------------------------------------------------------------------ *)

let unit_value : Obj.t = Obj.repr ()

let z (v : Obj.t) : Z.t = (Obj.obj v : Z.t)

let int_ (v : Obj.t) : int = (Obj.obj v : int)

let float_ (v : Obj.t) : float = (Obj.obj v : float)

let string_ (v : Obj.t) : string = (Obj.obj v : string)

let bytes_ (v : Obj.t) : bytes = (Obj.obj v : bytes)

let uchar_ (v : Obj.t) : Uchar.t = (Obj.obj v : Uchar.t)

let array_ (v : Obj.t) : Obj.t array = (Obj.obj v : Obj.t array)

let bool_value (b : bool) : Obj.t = Bytecode.make_bool b

let nat_of_int (n : int) : Obj.t = Obj.repr (Mafuyu_runtime.Nat.of_int n)

let int_of_nat (name : string) (v : Obj.t) : int =
  match Mafuyu_runtime.Nat.to_int_opt (z v) with
  | Some n -> n
  | None -> invalid_arg (name ^ ": Nat out of machine-int range")

let shift_count (v : Obj.t) : int =
  match Mafuyu_runtime.Nat.to_int_opt (z v) with
  | Some n when n < 63 -> n
  | Some _ | None -> 63

let last (name : string) (args : Obj.t array) (n : int) : Obj.t array =
  let len = Array.length args in
  if len < n then
    invalid_arg
      (Printf.sprintf "Ffi_bridge: %s expects at least %d arguments, got %d" name
         n len);
  if len = n then args else Array.sub args (len - n) n

let arity (name : string) (args : Obj.t array) (n : int) : unit =
  let len = Array.length args in
  if len <> n then
    invalid_arg
      (Printf.sprintf "Ffi_bridge: %s expects %d arguments, got %d" name n len)

let state_slot_sym (v : Obj.t) : Symbol.t =
  match (Obj.obj v : Bytecode.fn_value) with
  | Bytecode.Fn_global (sym, _) -> sym
  | Bytecode.Fn_closure _ | Bytecode.Fn_host _ ->
      invalid_arg "Ffi_bridge: expected a StateSlot handle"

(* ------------------------------------------------------------------ *)
(* UTF-8                                                               *)
(* ------------------------------------------------------------------ *)

let valid_scalar (cp : int) : bool =
  cp >= 0 && cp <= 0x10FFFF && not (cp >= 0xD800 && cp <= 0xDFFF)

let utf8_decode_at (s : string) (i : int) : (Uchar.t * int) option =
  let n = String.length s in
  if i < 0 || i >= n then None
  else
    let b0 = Char.code (String.unsafe_get s i) in
    if b0 < 0x80 then Some (Uchar.of_int b0, i + 1)
    else if b0 < 0xC2 then None
    else if b0 <= 0xDF then
      if i + 1 >= n then None
      else
        let b1 = Char.code (String.unsafe_get s (i + 1)) in
        if b1 land 0xC0 <> 0x80 then None
        else
          let cp = ((b0 land 0x1F) lsl 6) lor (b1 land 0x3F) in
          Some (Uchar.of_int cp, i + 2)
    else if b0 <= 0xEF then
      if i + 2 >= n then None
      else
        let b1 = Char.code (String.unsafe_get s (i + 1)) in
        let b2 = Char.code (String.unsafe_get s (i + 2)) in
        if b1 land 0xC0 <> 0x80 || b2 land 0xC0 <> 0x80 then None
        else
          let cp =
            ((b0 land 0x0F) lsl 12) lor ((b1 land 0x3F) lsl 6) lor (b2 land 0x3F)
          in
          if cp < 0x800 || not (valid_scalar cp) then None
          else Some (Uchar.of_int cp, i + 3)
    else if b0 <= 0xF4 then
      if i + 3 >= n then None
      else
        let b1 = Char.code (String.unsafe_get s (i + 1)) in
        let b2 = Char.code (String.unsafe_get s (i + 2)) in
        let b3 = Char.code (String.unsafe_get s (i + 3)) in
        if
          b1 land 0xC0 <> 0x80 || b2 land 0xC0 <> 0x80 || b3 land 0xC0 <> 0x80
        then None
        else
          let cp =
            ((b0 land 0x07) lsl 18)
            lor ((b1 land 0x3F) lsl 12)
            lor ((b2 land 0x3F) lsl 6)
            lor (b3 land 0x3F)
          in
          if cp < 0x10000 || not (valid_scalar cp) then None
          else Some (Uchar.of_int cp, i + 4)
    else None

let utf8_boundary (s : string) (i : int) : bool =
  i = 0 || i = String.length s
  || Char.code (String.unsafe_get s i) land 0xC0 <> 0x80

let utf8_slice_valid (s : string) (off : int) (len : int) : bool =
  let n = String.length s in
  if off < 0 || len < 0 || off > n - len then false
  else if not (utf8_boundary s off && utf8_boundary s (off + len)) then false
  else
    let stop = off + len in
    let rec loop i =
      if i >= stop then true
      else
        match utf8_decode_at s i with
        | Some (_, next) when next <= stop -> loop next
        | Some _ | None -> false
    in
    loop off

let byte_of_uchar (c : Uchar.t) : char = Char.chr (Uchar.to_int c land 0xFF)

let uchar_of_byte (b : char) : Uchar.t = Uchar.of_int (Char.code b)

(* ------------------------------------------------------------------ *)
(* CExtOcaml stub cache                                                *)
(* ------------------------------------------------------------------ *)

let stub_mutex = Stdlib.Mutex.create ()

let stubs : (string, Obj.t array -> Obj.t) Hashtbl.t = Hashtbl.create 16

let stub_cache_dir : string option ref = ref None

let with_stub_lock (f : unit -> 'a) : 'a =
  Stdlib.Mutex.lock stub_mutex;
  Fun.protect ~finally:(fun () -> Stdlib.Mutex.unlock stub_mutex) f

let register_stub ~(digest : string) (f : Obj.t array -> Obj.t) : unit =
  with_stub_lock (fun () -> Hashtbl.replace stubs digest f)

let register_source_stub ~(raw_code : string) (f : Obj.t array -> Obj.t) : unit =
  register_stub ~digest:(Digest.to_hex (Digest.string raw_code)) f

let find_stub (digest : string) : (Obj.t array -> Obj.t) option =
  with_stub_lock (fun () -> Hashtbl.find_opt stubs digest)

let set_stub_cache_dir (dir : string option) : unit = stub_cache_dir := dir

let cache_file (digest : string) (suffix : string) : string option =
  Option.map
    (fun dir -> Filename.concat dir (digest ^ suffix))
    !stub_cache_dir

let load_cached_cmxs (digest : string) : unit =
  match cache_file digest ".cmxs" with
  | Some path when Sys.file_exists path -> (
      try Dynlink.loadfile path
      with Dynlink.Error err ->
        failwith
          ("Ffi_bridge: cannot load cached stub " ^ path ^ ": "
         ^ Dynlink.error_message err))
  | Some _ | None -> ()

let run_ext_ocaml ~(digest : string) ~(raw_code : string) (args : Obj.t array) :
    Obj.t =
  match find_stub digest with
  | Some f -> f args
  | None -> (
      load_cached_cmxs digest;
      match find_stub digest with
      | Some f -> f args
      | None ->
          let where =
            match cache_file digest ".ml" with
            | Some p -> " (expected cache source: " ^ p ^ ")"
            | None -> ""
          in
          failwith
            (Printf.sprintf
               "Ffi_bridge: no compiled stub for digest %s%s; raw code: %s" digest
               where
               (if String.length raw_code > 80 then String.sub raw_code 0 80 ^ "..."
                else raw_code)))

let precompile_stub ?(ocamlopt = "ocamlopt") ?(include_dirs = [])
    ~(cache_dir : string) ~(raw_code : string) () : string =
  let digest = Digest.to_hex (Digest.string raw_code) in
  let source = Filename.concat cache_dir (digest ^ ".ml") in
  let target = Filename.concat cache_dir (digest ^ ".cmxs") in
  let oc = open_out source in
  Printf.fprintf oc
    "let () =\n  Ffi_bridge.register_source_stub ~raw_code:%S\n    (%s)\n" raw_code
    raw_code;
  close_out oc;
  let includes = List.concat_map (fun dir -> [ "-I"; dir ]) include_dirs in
  let cmd =
    String.concat " "
      (List.map Filename.quote
         ((ocamlopt :: "-shared" :: "-o" :: target :: includes) @ [ source ]))
  in
  let status = Sys.command cmd in
  if status <> 0 then
    failwith
      (Printf.sprintf "Ffi_bridge: ocamlopt failed for stub %s (exit %d)" digest
         status);
  Dynlink.loadfile target;
  match find_stub digest with
  | Some _ -> target
  | None ->
      failwith
        ("Ffi_bridge: cached stub " ^ target
       ^ " did not register itself; link it against mafuyu_vm")

(* ------------------------------------------------------------------ *)
(* Intrinsic dispatch                                                  *)
(* ------------------------------------------------------------------ *)

let check_state_gate () : unit =
  let ctx = Mafuyu_runtime.Fiber_ctx.current () in
  if ctx.birth_epoch <> Atomic.get Mafuyu_runtime.Kernel_state.schema_epoch then
    raise Mafuyu_runtime.Kernel_state.Eff_stale_epoch_unwind

let call (env : env) (f : Obj.t) (args : Obj.t array) : Obj.t = env.call f args

let apply (env : env) (id : Intrinsic_id.t) (args : Obj.t array) : Obj.t =
  match id with
  (* ---------------------------------------------------------------- *)
  (* Interactive placeholder: suspend with a precise .mf location.     *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Debug_todo ->
      arity "debug.todo" args 1;
      let msg = string_ args.(0) in
      Sym_cell.suspend
        (Sym_cell.TodoReached
           {
             tr_msg = msg;
             tr_span = env.current_span ();
             tr_stack = env.current_stack ();
           })
  (* ---------------------------------------------------------------- *)
  (* Lexical Local / Scope                                            *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Scope_run ->
      arity "scope.run" args 1;
      Mafuyu_runtime.Scope_rt.run (fun sc ->
          call env args.(0) [| Obj.repr sc |])
  | Intrinsic_id.Scope_on_exit ->
      arity "scope.on_exit" args 2;
      let sc : Mafuyu_runtime.Scope_rt.scope = Obj.obj args.(0) in
      Mafuyu_runtime.Scope_rt.on_exit sc (fun () ->
          ignore (call env args.(1) [| unit_value |]));
      unit_value
  | Intrinsic_id.Scope_on_abort ->
      arity "scope.on_abort" args 2;
      let sc : Mafuyu_runtime.Scope_rt.scope = Obj.obj args.(0) in
      Mafuyu_runtime.Scope_rt.on_abort sc (fun () ->
          ignore (call env args.(1) [| unit_value |]));
      unit_value
  | Intrinsic_id.Scope_uncancelable ->
      arity "scope.uncancelable" args 1;
      Mafuyu_runtime.Scope_rt.uncancelable (fun () ->
          call env args.(0) [| unit_value |])
  | Intrinsic_id.Scope_adopt ->
      arity "scope.adopt" args 2;
      let sc : Mafuyu_runtime.Scope_rt.scope = Obj.obj args.(0) in
      let raw : Mafuyu_runtime.Evv.raw_cont = Obj.obj args.(1) in
      Obj.repr (Mafuyu_runtime.Scope_rt.adopt sc raw)
  | Intrinsic_id.Cont_try_resume_cps ->
      arity "cont.try_resume_cps" args 4;
      let cont : Mafuyu_runtime.Evv.continuation = Obj.obj args.(2) in
      Mafuyu_runtime.Scope_rt.try_resume_cps args.(0)
        (fun result -> call env args.(1) [| result |])
        cont args.(3)
  (* ---------------------------------------------------------------- *)
  (* Cells, refs, boundaries                                          *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Cell_new ->
      arity "cell.new" args 1;
      Obj.repr (ref args.(0))
  | Intrinsic_id.Cell_get ->
      arity "cell.get" args 1;
      !(Obj.obj args.(0))
  | Intrinsic_id.Cell_set ->
      arity "cell.set" args 2;
      (Obj.obj args.(0) : Obj.t ref) := args.(1);
      unit_value
  | Intrinsic_id.Ref_new ->
      arity "ref.new" args 1;
      Obj.repr (ref args.(0))
  | Intrinsic_id.Ref_get ->
      arity "ref.get" args 1;
      !(Obj.obj args.(0))
  | Intrinsic_id.Ref_set ->
      arity "ref.set" args 2;
      (Obj.obj args.(0) : Obj.t ref) := args.(1);
      unit_value
  | Intrinsic_id.Boundary_run ->
      arity "boundary.run" args 1;
      Mafuyu_runtime.Boundary_rt.run (fun b ->
          call env args.(0) [| Obj.repr b |])
  | Intrinsic_id.Boundary_break ->
      arity "boundary.break" args 2;
      let b : Obj.t Mafuyu_runtime.Boundary_rt.t = Obj.obj args.(0) in
      Mafuyu_runtime.Boundary_rt.break b args.(1)
  (* ---------------------------------------------------------------- *)
  (* Immutable bytes / mutable buffers                                *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Imm_bytes_build ->
      arity "imm_bytes.build" args 2;
      let len = int_of_nat "imm_bytes.build" args.(0) in
      let buf = Bytes.create len in
      ignore (call env args.(1) [| Obj.repr buf |]);
      Obj.repr (Bytes.unsafe_to_string buf)
  | Intrinsic_id.Imm_bytes_length ->
      arity "imm_bytes.length" args 1;
      nat_of_int (String.length (string_ args.(0)))
  | Intrinsic_id.Imm_bytes_get_cps ->
      arity "imm_bytes.get_cps" args 4;
      let s = string_ args.(2) in
      (match Mafuyu_runtime.Nat.to_int_opt (z args.(3)) with
      | Some i when i >= 0 && i < String.length s ->
          call env args.(1) [| nat_of_int (Char.code (String.unsafe_get s i)) |]
      | _ -> args.(0))
  | Intrinsic_id.Imm_bytes_to_utf8 ->
      arity "imm_bytes.to_utf8" args 3;
      let s = string_ args.(2) in
      if String.is_valid_utf_8 s then call env args.(1) [| args.(2) |]
      else args.(0)
  | Intrinsic_id.Mut_buf_length ->
      arity "mut_buf.length" args 1;
      nat_of_int (Bytes.length (bytes_ args.(0)))
  | Intrinsic_id.Mut_buf_get_cps ->
      arity "mut_buf.get_cps" args 4;
      let b = bytes_ args.(2) in
      (match Mafuyu_runtime.Nat.to_int_opt (z args.(3)) with
      | Some i when i >= 0 && i < Bytes.length b ->
          call env args.(1) [| nat_of_int (Char.code (Bytes.unsafe_get b i)) |]
      | _ -> args.(0))
  | Intrinsic_id.Mut_buf_set ->
      arity "mut_buf.set" args 3;
      let b = bytes_ args.(0) in
      (match
         ( Mafuyu_runtime.Nat.to_int_opt (z args.(1)),
           Mafuyu_runtime.Nat.to_int_opt (z args.(2)) )
       with
      | Some i, Some v when i >= 0 && i < Bytes.length b && v >= 0 && v <= 255 ->
          Bytes.unsafe_set b i (Char.chr v);
          bool_value true
      | _ -> bool_value false)
  (* ---------------------------------------------------------------- *)
  (* Immutable arrays                                                 *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Imm_array_lit -> Obj.repr (Array.copy args)
  | Intrinsic_id.Imm_array_length ->
      arity "imm_array.length" args 1;
      nat_of_int (Array.length (array_ args.(0)))
  | Intrinsic_id.Imm_array_get_cps ->
      arity "imm_array.get_cps" args 4;
      let a = array_ args.(2) in
      (match Mafuyu_runtime.Nat.to_int_opt (z args.(3)) with
      | Some i when i >= 0 && i < Array.length a ->
          call env args.(1) [| Array.unsafe_get a i |]
      | _ -> args.(0))
  | Intrinsic_id.Imm_array_append ->
      arity "imm_array.append" args 2;
      Obj.repr (Array.append (array_ args.(0)) (array_ args.(1)))
  | Intrinsic_id.Imm_array_unsafe_at ->
      arity "imm_array.unsafe_at" args 2;
      Array.unsafe_get (array_ args.(0))
        (Mafuyu_runtime.Nat.to_int (z args.(1)))
  | Intrinsic_id.Imm_array_slice ->
      arity "imm_array.slice" args 3;
      let off = int_of_nat "imm_array.slice" args.(1) in
      let len = int_of_nat "imm_array.slice" args.(2) in
      Obj.repr (Array.sub (array_ args.(0)) off len)
  (* ---------------------------------------------------------------- *)
  (* Mutable arrays                                                   *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Mut_array_empty ->
      arity "mut_array.empty" args 1;
      Obj.repr (Mafuyu_runtime.Mut_array_rt.empty ())
  | Intrinsic_id.Mut_array_make ->
      arity "mut_array.make" args 2;
      Obj.repr (Mafuyu_runtime.Mut_array_rt.make (z args.(0)) args.(1))
  | Intrinsic_id.Mut_array_thaw ->
      arity "mut_array.thaw" args 1;
      Obj.repr (Mafuyu_runtime.Mut_array_rt.thaw (array_ args.(0)))
  | Intrinsic_id.Mut_array_length ->
      arity "mut_array.length" args 1;
      Obj.repr (Mafuyu_runtime.Mut_array_rt.length (array_ args.(0)))
  | Intrinsic_id.Mut_array_get_cps ->
      arity "mut_array.get_cps" args 4;
      Mafuyu_runtime.Mut_array_rt.get_cps args.(0)
        (fun v -> call env args.(1) [| v |])
        (array_ args.(2)) (z args.(3))
  | Intrinsic_id.Mut_array_set ->
      arity "mut_array.set" args 3;
      bool_value
        (Mafuyu_runtime.Mut_array_rt.set (array_ args.(0)) (z args.(1)) args.(2))
  | Intrinsic_id.Mut_array_blit ->
      arity "mut_array.blit" args 5;
      bool_value
        (Mafuyu_runtime.Mut_array_rt.blit (array_ args.(0)) (z args.(1))
           (array_ args.(2)) (z args.(3)) (z args.(4)))
  | Intrinsic_id.Mut_array_freeze_slice ->
      arity "mut_array.freeze_slice" args 3;
      Obj.repr
        (Mafuyu_runtime.Mut_array_rt.freeze_slice (array_ args.(0)) (z args.(1))
           (z args.(2)))
  (* ---------------------------------------------------------------- *)
  (* Threads: Domain + Channel                                        *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Thread_spawn ->
      let args = last "thread.spawn" args 1 in
      Obj.repr
        (Mafuyu_runtime.Thread_rt.spawn (fun () ->
             call env args.(0) [| unit_value |]))
  | Intrinsic_id.Thread_join ->
      arity "thread.join" args 1;
      let d : Obj.t Domain.t = Obj.obj args.(0) in
      Mafuyu_runtime.Thread_rt.join d
  | Intrinsic_id.Thread_chan_bounded ->
      let args = last "thread.chan_bounded" args 1 in
      Obj.repr (Mafuyu_runtime.Thread_rt.bounded_nat (z args.(0)))
  | Intrinsic_id.Thread_chan_send ->
      let args = last "thread.chan_send" args 2 in
      let ch : Obj.t Mafuyu_runtime.Thread_rt.channel = Obj.obj args.(0) in
      Mafuyu_runtime.Thread_rt.send ch args.(1);
      unit_value
  | Intrinsic_id.Thread_chan_recv ->
      let args = last "thread.chan_recv" args 2 in
      let ch : Obj.t Mafuyu_runtime.Thread_rt.channel = Obj.obj args.(0) in
      Mafuyu_runtime.Thread_rt.recv ch
  (* ---------------------------------------------------------------- *)
  (* LiveState: Gate 3 hard guard                                     *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Lstate_get ->
      arity "lstate.get" args 1;
      check_state_gate ();
      env.state_get (state_slot_sym args.(0))
  | Intrinsic_id.Lstate_set ->
      arity "lstate.set" args 2;
      check_state_gate ();
      env.state_set (state_slot_sym args.(0)) args.(1);
      unit_value
  (* ---------------------------------------------------------------- *)
  (* SendFn / AnyBox                                                  *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Send_fn_mk ->
      let args = last "send_fn.mk" args 1 in
      args.(0)
  | Intrinsic_id.Any_pack ->
      if Array.length args >= 2 then
        Obj.repr { ab_type_id = string_ args.(0); ab_value = args.(1) }
      else
        let args = last "any.pack" args 1 in
        Obj.repr { ab_type_id = ""; ab_value = args.(0) }
  | Intrinsic_id.Any_downcast ->
      if Array.length args >= 4 then
        let expected_id = string_ args.(0) in
        let boxed : any_box = Obj.obj args.(3) in
        if String.equal expected_id boxed.ab_type_id then
          call env args.(2) [| boxed.ab_value |]
        else args.(1)
      else
        let args = last "any.downcast" args 3 in
        let boxed : any_box = Obj.obj args.(2) in
        if boxed.ab_type_id = "" then call env args.(1) [| boxed.ab_value |]
        else args.(0)
  | Intrinsic_id.Send_any_pack ->
      if Array.length args >= 3 then
        Obj.repr { sab_type_id = string_ args.(0); sab_value = args.(2) }
      else if Array.length args = 2 then
        Obj.repr { sab_type_id = string_ args.(0); sab_value = args.(1) }
      else
        let args = last "send_any.pack" args 1 in
        Obj.repr { sab_type_id = ""; sab_value = args.(0) }
  | Intrinsic_id.Send_any_downcast ->
      if Array.length args >= 4 then
        let expected_id = string_ args.(0) in
        let boxed : send_any_box = Obj.obj args.(3) in
        if String.equal expected_id boxed.sab_type_id then
          call env args.(2) [| boxed.sab_value |]
        else args.(1)
      else
        let args = last "send_any.downcast" args 3 in
        let boxed : send_any_box = Obj.obj args.(2) in
        if boxed.sab_type_id = "" then call env args.(1) [| boxed.sab_value |]
        else args.(0)
  (* ---------------------------------------------------------------- *)
  (* Async (single-core cooperative scheduler)                        *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Async_both ->
      arity "async.both" args 2;
      let a, b =
        Mafuyu_runtime.Async_rt.both
          (fun () -> call env args.(0) [| unit_value |])
          (fun () -> call env args.(1) [| unit_value |])
      in
      Bytecode.make_tuple [| a; b |]
  | Intrinsic_id.Async_all ->
      arity "async.all" args 1;
      let fs = array_ args.(0) in
      let thunks = Array.map (fun f () -> call env f [| unit_value |]) fs in
      Obj.repr (Mafuyu_runtime.Async_rt.all thunks)
  | Intrinsic_id.Async_race ->
      arity "async.race" args 2;
      Mafuyu_runtime.Async_rt.race
        (fun () -> call env args.(0) [| unit_value |])
        (fun () -> call env args.(1) [| unit_value |])
  | Intrinsic_id.Async_spawn ->
      arity "async.spawn" args 2;
      let sc : Mafuyu_runtime.Scope_rt.scope = Obj.obj args.(0) in
      Obj.repr
        (Mafuyu_runtime.Async_rt.spawn sc (fun () ->
             call env args.(1) [| unit_value |]))
  | Intrinsic_id.Async_spawn_daemon ->
      arity "async.spawn_daemon" args 2;
      let sc : Mafuyu_runtime.Scope_rt.scope = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.spawn_daemon sc (fun () ->
          call env args.(1) [| unit_value |]);
      unit_value
  | Intrinsic_id.Async_task_await ->
      arity "async.task_await" args 2;
      let task : Obj.t Mafuyu_runtime.Async_rt.task = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.task_await task
  | Intrinsic_id.Async_task_poll ->
      arity "async.task_poll" args 2;
      let task : Obj.t Mafuyu_runtime.Async_rt.task = Obj.obj args.(0) in
      (match Mafuyu_runtime.Async_rt.task_poll task with
      | Some v -> Bytecode.make_some v
      | None -> Bytecode.make_none ())
  | Intrinsic_id.Async_task_cancel ->
      arity "async.task_cancel" args 2;
      let task : Obj.t Mafuyu_runtime.Async_rt.task = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.task_cancel task;
      unit_value
  | Intrinsic_id.Async_mutex_new ->
      arity "async.mutex_new" args 1;
      Obj.repr (Mafuyu_runtime.Async_rt.mutex_new ())
  | Intrinsic_id.Async_mutex_with_lock ->
      arity "async.mutex_with_lock" args 2;
      let m : Mafuyu_runtime.Async_rt.mutex = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.mutex_with_lock m (fun () ->
          call env args.(1) [| unit_value |])
  | Intrinsic_id.Async_queue_bounded ->
      arity "async.queue_bounded" args 1;
      Obj.repr (Mafuyu_runtime.Async_rt.queue_bounded_nat (z args.(0)))
  | Intrinsic_id.Async_queue_push ->
      arity "async.queue_push" args 2;
      let q : Obj.t Mafuyu_runtime.Async_rt.bounded_queue = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.queue_push q args.(1);
      unit_value
  | Intrinsic_id.Async_queue_pop ->
      arity "async.queue_pop" args 2;
      let q : Obj.t Mafuyu_runtime.Async_rt.bounded_queue = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.queue_pop q
  | Intrinsic_id.Async_promise_new ->
      arity "async.promise_new" args 1;
      Obj.repr (Mafuyu_runtime.Async_rt.promise_new ())
  | Intrinsic_id.Async_promise_fulfill ->
      arity "async.promise_fulfill" args 2;
      let p : Obj.t Mafuyu_runtime.Async_rt.promise = Obj.obj args.(0) in
      bool_value (Mafuyu_runtime.Async_rt.promise_fulfill p args.(1))
  | Intrinsic_id.Async_promise_await ->
      arity "async.promise_await" args 2;
      let p : Obj.t Mafuyu_runtime.Async_rt.promise = Obj.obj args.(0) in
      Mafuyu_runtime.Async_rt.promise_await p
  | Intrinsic_id.Async_run_test ->
      arity "async.run_test" args 1;
      Mafuyu_runtime.Async_rt.run_test (fun () ->
          call env args.(0) [| unit_value |])
  (* ---------------------------------------------------------------- *)
  (* Nat                                                              *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Nat_add ->
      arity "nat.add" args 2;
      Obj.repr (Mafuyu_runtime.Nat.add (z args.(0)) (z args.(1)))
  | Intrinsic_id.Nat_sub_sat ->
      arity "nat.sub_sat" args 2;
      Obj.repr (Mafuyu_runtime.Nat.sub_sat (z args.(0)) (z args.(1)))
  | Intrinsic_id.Nat_mul ->
      arity "nat.mul" args 2;
      Obj.repr (Mafuyu_runtime.Nat.mul (z args.(0)) (z args.(1)))
  | Intrinsic_id.Nat_div_cps ->
      arity "nat.div_cps" args 4;
      (match Mafuyu_runtime.Nat.div_opt (z args.(2)) (z args.(3)) with
      | Some q -> call env args.(1) [| Obj.repr q |]
      | None -> args.(0))
  | Intrinsic_id.Nat_mod_cps ->
      arity "nat.mod_cps" args 4;
      (match Mafuyu_runtime.Nat.mod_opt (z args.(2)) (z args.(3)) with
      | Some r -> call env args.(1) [| Obj.repr r |]
      | None -> args.(0))
  | Intrinsic_id.Nat_eq ->
      arity "nat.eq" args 2;
      bool_value (Mafuyu_runtime.Nat.eq (z args.(0)) (z args.(1)))
  | Intrinsic_id.Nat_lt ->
      arity "nat.lt" args 2;
      bool_value (Mafuyu_runtime.Nat.lt (z args.(0)) (z args.(1)))
  | Intrinsic_id.Nat_le ->
      arity "nat.le" args 2;
      bool_value (Mafuyu_runtime.Nat.le (z args.(0)) (z args.(1)))
  | Intrinsic_id.Nat_show ->
      arity "nat.show" args 1;
      Obj.repr (Mafuyu_runtime.Nat.to_string (z args.(0)))
  | Intrinsic_id.Nat_to_int_cps ->
      arity "nat.to_int_cps" args 3;
      (match Mafuyu_runtime.Nat.to_int_opt (z args.(2)) with
      | Some n -> call env args.(1) [| Obj.repr n |]
      | None -> args.(0))
  (* ---------------------------------------------------------------- *)
  (* Int: 63-bit two's complement, modular wrap                       *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Int_add_wrap ->
      arity "int.add_wrap" args 2;
      Obj.repr (int_ args.(0) + int_ args.(1))
  | Intrinsic_id.Int_sub_wrap ->
      arity "int.sub_wrap" args 2;
      Obj.repr (int_ args.(0) - int_ args.(1))
  | Intrinsic_id.Int_mul_wrap ->
      arity "int.mul_wrap" args 2;
      Obj.repr (int_ args.(0) * int_ args.(1))
  | Intrinsic_id.Int_neg_wrap ->
      arity "int.neg_wrap" args 1;
      Obj.repr (-int_ args.(0))
  | Intrinsic_id.Int_div_cps ->
      arity "int.div_cps" args 5;
      let a = int_ args.(3) in
      let b = int_ args.(4) in
      if b = 0 then args.(0)
      else if a = Stdlib.min_int && b = -1 then args.(1)
      else call env args.(2) [| Obj.repr (a / b) |]
  | Intrinsic_id.Int_mod_cps ->
      arity "int.mod_cps" args 5;
      let a = int_ args.(3) in
      let b = int_ args.(4) in
      if b = 0 then args.(0)
      else if a = Stdlib.min_int && b = -1 then args.(1)
      else call env args.(2) [| Obj.repr (a mod b) |]
  | Intrinsic_id.Int_eq ->
      arity "int.eq" args 2;
      bool_value (Int.equal (int_ args.(0)) (int_ args.(1)))
  | Intrinsic_id.Int_lt ->
      arity "int.lt" args 2;
      bool_value (int_ args.(0) < int_ args.(1))
  | Intrinsic_id.Int_le ->
      arity "int.le" args 2;
      bool_value (int_ args.(0) <= int_ args.(1))
  | Intrinsic_id.Int_bit_and ->
      arity "int.bit_and" args 2;
      Obj.repr (int_ args.(0) land int_ args.(1))
  | Intrinsic_id.Int_bit_or ->
      arity "int.bit_or" args 2;
      Obj.repr (int_ args.(0) lor int_ args.(1))
  | Intrinsic_id.Int_bit_xor ->
      arity "int.bit_xor" args 2;
      Obj.repr (int_ args.(0) lxor int_ args.(1))
  | Intrinsic_id.Int_bit_not ->
      arity "int.bit_not" args 1;
      Obj.repr (lnot (int_ args.(0)))
  | Intrinsic_id.Int_shl ->
      arity "int.shl" args 2;
      let n = shift_count args.(1) in
      Obj.repr (if n >= 63 then 0 else int_ args.(0) lsl n)
  | Intrinsic_id.Int_lsr ->
      arity "int.lsr" args 2;
      let n = shift_count args.(1) in
      Obj.repr (if n >= 63 then 0 else (int_ args.(0) lsr n) land Stdlib.max_int)
  | Intrinsic_id.Int_asr ->
      arity "int.asr" args 2;
      let n = shift_count args.(1) in
      let i = int_ args.(0) in
      Obj.repr (if n >= 63 then if i < 0 then -1 else 0 else i asr n)
  | Intrinsic_id.Int_to_nat_cps ->
      arity "int.to_nat_cps" args 3;
      let i = int_ args.(2) in
      if i < 0 then args.(0) else call env args.(1) [| Obj.repr (Z.of_int i) |]
  | Intrinsic_id.Int_to_flt ->
      arity "int.to_flt" args 1;
      Obj.repr (float_of_int (int_ args.(0)))
  | Intrinsic_id.Int_show ->
      arity "int.show" args 1;
      Obj.repr (string_of_int (int_ args.(0)))
  (* ---------------------------------------------------------------- *)
  (* Float                                                            *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Flt_add ->
      arity "flt.add" args 2;
      Obj.repr (float_ args.(0) +. float_ args.(1))
  | Intrinsic_id.Flt_sub ->
      arity "flt.sub" args 2;
      Obj.repr (float_ args.(0) -. float_ args.(1))
  | Intrinsic_id.Flt_mul ->
      arity "flt.mul" args 2;
      Obj.repr (float_ args.(0) *. float_ args.(1))
  | Intrinsic_id.Flt_div ->
      arity "flt.div" args 2;
      Obj.repr (float_ args.(0) /. float_ args.(1))
  | Intrinsic_id.Flt_rem ->
      arity "flt.rem" args 2;
      Obj.repr (Float.rem (float_ args.(0)) (float_ args.(1)))
  | Intrinsic_id.Flt_pow ->
      arity "flt.pow" args 2;
      Obj.repr (Float.pow (float_ args.(0)) (float_ args.(1)))
  | Intrinsic_id.Flt_neg ->
      arity "flt.neg" args 1;
      Obj.repr (-.float_ args.(0))
  | Intrinsic_id.Flt_eq ->
      arity "flt.eq" args 2;
      bool_value (float_ args.(0) = float_ args.(1))
  | Intrinsic_id.Flt_lt ->
      arity "flt.lt" args 2;
      bool_value (float_ args.(0) < float_ args.(1))
  | Intrinsic_id.Flt_to_int_cps ->
      arity "flt.to_int_cps" args 3;
      let f = float_ args.(2) in
      if
        Float.is_nan f || f >= 4611686018427387904.0
        || f < -4611686018427387904.0
      then args.(0)
      else call env args.(1) [| Obj.repr (int_of_float f) |]
  | Intrinsic_id.Flt_show ->
      arity "flt.show" args 1;
      Obj.repr (string_of_float (float_ args.(0)))
  (* ---------------------------------------------------------------- *)
  (* Char                                                             *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Chr_eq ->
      arity "chr.eq" args 2;
      bool_value (Uchar.equal (uchar_ args.(0)) (uchar_ args.(1)))
  | Intrinsic_id.Chr_lt ->
      arity "chr.lt" args 2;
      bool_value (Uchar.compare (uchar_ args.(0)) (uchar_ args.(1)) < 0)
  | Intrinsic_id.Chr_to_nat ->
      arity "chr.to_nat" args 1;
      Obj.repr (Z.of_int (Uchar.to_int (uchar_ args.(0))))
  | Intrinsic_id.Chr_from_cps ->
      arity "chr.from_cps" args 3;
      let cp = int_of_nat "chr.from_cps" args.(2) in
      if valid_scalar cp then
        call env args.(1) [| Obj.repr (Uchar.of_int cp) |]
      else args.(0)
  | Intrinsic_id.Chr_to_utf8 ->
      arity "chr.to_utf8" args 1;
      let buf = Buffer.create 4 in
      Buffer.add_utf_8_uchar buf (uchar_ args.(0));
      Obj.repr (Buffer.contents buf)
  (* ---------------------------------------------------------------- *)
  (* String                                                           *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Str_concat ->
      arity "str.concat" args 2;
      Obj.repr (string_ args.(0) ^ string_ args.(1))
  | Intrinsic_id.Str_byte_len ->
      arity "str.byte_len" args 1;
      nat_of_int (String.length (string_ args.(0)))
  | Intrinsic_id.Str_decode_utf8_cps ->
      arity "str.decode_utf8_cps" args 4;
      let s = string_ args.(2) in
      let i = int_of_nat "str.decode_utf8_cps" args.(3) in
      (match utf8_decode_at s i with
      | Some (c, next) ->
          call env args.(1) [| Obj.repr c; Obj.repr (Z.of_int next) |]
      | None -> args.(0))
  | Intrinsic_id.Str_slice_bytes_cps ->
      arity "str.slice_bytes_cps" args 5;
      let s = string_ args.(2) in
      let off = int_of_nat "str.slice_bytes_cps" args.(3) in
      let len = int_of_nat "str.slice_bytes_cps" args.(4) in
      if utf8_slice_valid s off len then
        call env args.(1) [| Obj.repr (String.sub s off len) |]
      else args.(0)
  | Intrinsic_id.Str_to_imm_bytes ->
      arity "str.to_imm_bytes" args 1;
      args.(0)
  | Intrinsic_id.Str_eq ->
      arity "str.eq" args 2;
      bool_value (String.equal (string_ args.(0)) (string_ args.(1)))
  | Intrinsic_id.Str_lt ->
      arity "str.lt" args 2;
      bool_value (String.compare (string_ args.(0)) (string_ args.(1)) < 0)
  (* ---------------------------------------------------------------- *)
  (* Unmanaged Bytes                                                  *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Bytes_create ->
      arity "bytes.create" args 2;
      let len = int_of_nat "bytes.create" args.(0) in
      Obj.repr (Bytes.make len (byte_of_uchar (uchar_ args.(1))))
  | Intrinsic_id.Bytes_length ->
      arity "bytes.length" args 1;
      nat_of_int (Bytes.length (bytes_ args.(0)))
  | Intrinsic_id.Bytes_get_cps ->
      arity "bytes.get_cps" args 4;
      let b = bytes_ args.(2) in
      (match Mafuyu_runtime.Nat.to_int_opt (z args.(3)) with
      | Some i when i >= 0 && i < Bytes.length b ->
          call env args.(1) [| Obj.repr (uchar_of_byte (Bytes.unsafe_get b i)) |]
      | _ -> args.(0))
  | Intrinsic_id.Bytes_set ->
      arity "bytes.set" args 3;
      let b = bytes_ args.(0) in
      (match Mafuyu_runtime.Nat.to_int_opt (z args.(1)) with
      | Some i when i >= 0 && i < Bytes.length b ->
          Bytes.unsafe_set b i (byte_of_uchar (uchar_ args.(2)));
          bool_value true
      | _ -> bool_value false)
  (* ---------------------------------------------------------------- *)
  (* Compile-time only: erased before runtime lowering                *)
  (* ---------------------------------------------------------------- *)
  | Intrinsic_id.Ty_unit | Intrinsic_id.Ty_void | Intrinsic_id.Ty_bool
  | Intrinsic_id.Ty_nat | Intrinsic_id.Ty_int | Intrinsic_id.Ty_float
  | Intrinsic_id.Ty_char | Intrinsic_id.Ty_string | Intrinsic_id.Ty_imm_bytes
  | Intrinsic_id.Ty_bytes | Intrinsic_id.Ty_any_box
  | Intrinsic_id.Ty_send_any_box | Intrinsic_id.Ty_region
  | Intrinsic_id.Ty_scope | Intrinsic_id.Ty_cell | Intrinsic_id.Ty_ref
  | Intrinsic_id.Ty_mut_buf | Intrinsic_id.Ty_boundary | Intrinsic_id.Ty_array
  | Intrinsic_id.Ty_mut_array | Intrinsic_id.Ty_raw_cont
  | Intrinsic_id.Ty_continuation | Intrinsic_id.Ty_domain
  | Intrinsic_id.Ty_channel | Intrinsic_id.Ty_state_slot
  | Intrinsic_id.Ty_send_fn | Intrinsic_id.Ty_code | Intrinsic_id.Ty_type_id
  | Intrinsic_id.Ty_task | Intrinsic_id.Ty_async_mutex
  | Intrinsic_id.Ty_async_queue | Intrinsic_id.Ty_async_promise
  | Intrinsic_id.Proof_decide | Intrinsic_id.Eff_div | Intrinsic_id.Eff_local
  | Intrinsic_id.Eff_thread | Intrinsic_id.Eff_live_state
  | Intrinsic_id.Eff_unsafe | Intrinsic_id.Eff_ffi | Intrinsic_id.Eff_meta
  | Intrinsic_id.Unsafe_pure | Intrinsic_id.Unsafe_io | Intrinsic_id.Eff_mask
  | Intrinsic_id.Eff_mask_behind | Intrinsic_id.Local_run
  | Intrinsic_id.Trait_send | Intrinsic_id.Trait_has_field
  | Intrinsic_id.Trait_typerep | Intrinsic_id.Trait_comptime_val
  | Intrinsic_id.Meta_comptime | Intrinsic_id.Meta_reify_code ->
      failwith
        ("Ffi_bridge: " ^ Intrinsic_id.to_string id ^ " has no runtime meaning")

