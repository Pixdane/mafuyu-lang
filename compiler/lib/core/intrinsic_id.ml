(* Layer 5 §1.1: closed intrinsic tag table.

   The compiler never names a standard-library symbol; it names an intrinsic key.
   The surface attribute `#[intrinsic("...")]` is resolved through [of_string],
   and every consumer downstream switches on this closed variant. *)

type t =
  | Ty_unit
  | Ty_void
  | Ty_bool
  | Ty_nat
  | Ty_int
  | Ty_float
  | Ty_char
  | Ty_string
  | Ty_imm_bytes
  | Ty_bytes
  | Ty_any_box
  | Ty_send_any_box
  | Ty_region
  | Ty_scope
  | Ty_cell
  | Ty_ref
  | Ty_mut_buf
  | Ty_boundary
  | Ty_array
  | Ty_mut_array
  | Ty_raw_cont
  | Ty_continuation
  | Ty_domain
  | Ty_channel
  | Ty_state_slot
  | Ty_send_fn
  | Ty_code
  | Ty_type_id
  | Ty_task
  | Ty_async_mutex
  | Ty_async_queue
  | Ty_async_promise
  | Proof_decide
  | Debug_todo
  | Eff_div
  | Eff_local
  | Eff_thread
  | Eff_live_state
  | Eff_unsafe
  | Eff_ffi
  | Eff_meta
  | Unsafe_pure
  | Unsafe_io
  | Eff_mask
  | Eff_mask_behind
  | Local_run
  | Scope_run
  | Scope_on_exit
  | Scope_on_abort
  | Scope_uncancelable
  | Scope_adopt
  | Cont_try_resume_cps
  | Cell_new
  | Cell_get
  | Cell_set
  | Ref_new
  | Ref_get
  | Ref_set
  | Boundary_run
  | Boundary_break
  | Imm_bytes_build
  | Imm_bytes_length
  | Imm_bytes_get_cps
  | Imm_bytes_to_utf8
  | Mut_buf_length
  | Mut_buf_get_cps
  | Mut_buf_set
  | Imm_array_lit
  | Imm_array_length
  | Imm_array_get_cps
  | Imm_array_append
  | Imm_array_unsafe_at
  | Imm_array_slice
  | Mut_array_empty
  | Mut_array_make
  | Mut_array_thaw
  | Mut_array_length
  | Mut_array_get_cps
  | Mut_array_set
  | Mut_array_blit
  | Mut_array_freeze_slice
  | Thread_spawn
  | Thread_join
  | Thread_chan_bounded
  | Thread_chan_send
  | Thread_chan_recv
  | Lstate_get
  | Lstate_set
  | Send_fn_mk
  | Async_both
  | Async_all
  | Async_race
  | Async_spawn
  | Async_spawn_daemon
  | Async_task_await
  | Async_task_poll
  | Async_task_cancel
  | Async_mutex_new
  | Async_mutex_with_lock
  | Async_queue_bounded
  | Async_queue_push
  | Async_queue_pop
  | Async_promise_new
  | Async_promise_fulfill
  | Async_promise_await
  | Async_run_test
  | Nat_add
  | Nat_sub_sat
  | Nat_mul
  | Nat_div_cps
  | Nat_mod_cps
  | Nat_eq
  | Nat_lt
  | Nat_le
  | Nat_show
  | Nat_to_int_cps
  | Int_add_wrap
  | Int_sub_wrap
  | Int_mul_wrap
  | Int_neg_wrap
  | Int_div_cps
  | Int_mod_cps
  | Int_eq
  | Int_lt
  | Int_le
  | Int_bit_and
  | Int_bit_or
  | Int_bit_xor
  | Int_bit_not
  | Int_shl
  | Int_lsr
  | Int_asr
  | Int_to_nat_cps
  | Int_to_flt
  | Int_show
  | Flt_add
  | Flt_sub
  | Flt_mul
  | Flt_div
  | Flt_rem
  | Flt_pow
  | Flt_neg
  | Flt_eq
  | Flt_lt
  | Flt_to_int_cps
  | Flt_show
  | Chr_eq
  | Chr_lt
  | Chr_to_nat
  | Chr_from_cps
  | Chr_to_utf8
  | Str_concat
  | Str_byte_len
  | Str_decode_utf8_cps
  | Str_slice_bytes_cps
  | Str_to_imm_bytes
  | Str_eq
  | Str_lt
  | Bytes_create
  | Bytes_length
  | Bytes_get_cps
  | Bytes_set
  | Trait_send
  | Trait_has_field
  | Trait_typerep
  | Trait_comptime_val
  | Meta_comptime
  | Meta_reify_code
  | Any_pack
  | Any_downcast
  | Send_any_pack
  | Send_any_downcast

let to_string = function
  | Ty_unit -> "ty.unit"
  | Ty_void -> "ty.void"
  | Ty_bool -> "ty.bool"
  | Ty_nat -> "ty.nat"
  | Ty_int -> "ty.int"
  | Ty_float -> "ty.float"
  | Ty_char -> "ty.char"
  | Ty_string -> "ty.string"
  | Ty_imm_bytes -> "ty.imm_bytes"
  | Ty_bytes -> "ty.bytes"
  | Ty_any_box -> "ty.any_box"
  | Ty_send_any_box -> "ty.send_any_box"
  | Ty_region -> "ty.region"
  | Ty_scope -> "ty.scope"
  | Ty_cell -> "ty.cell"
  | Ty_ref -> "ty.ref"
  | Ty_mut_buf -> "ty.mut_buf"
  | Ty_boundary -> "ty.boundary"
  | Ty_array -> "ty.array"
  | Ty_mut_array -> "ty.mut_array"
  | Ty_raw_cont -> "ty.raw_cont"
  | Ty_continuation -> "ty.continuation"
  | Ty_domain -> "ty.domain"
  | Ty_channel -> "ty.channel"
  | Ty_state_slot -> "ty.state_slot"
  | Ty_send_fn -> "ty.send_fn"
  | Ty_code -> "ty.code"
  | Ty_type_id -> "ty.type_id"
  | Ty_task -> "ty.task"
  | Ty_async_mutex -> "ty.async_mutex"
  | Ty_async_queue -> "ty.async_queue"
  | Ty_async_promise -> "ty.async_promise"
  | Proof_decide -> "proof.decide"
  | Debug_todo -> "debug.todo"
  | Eff_div -> "eff.div"
  | Eff_local -> "eff.local"
  | Eff_thread -> "eff.thread"
  | Eff_live_state -> "eff.live_state"
  | Eff_unsafe -> "eff.unsafe"
  | Eff_ffi -> "eff.ffi"
  | Eff_meta -> "eff.meta"
  | Unsafe_pure -> "unsafe.pure"
  | Unsafe_io -> "unsafe.io"
  | Eff_mask -> "eff.mask"
  | Eff_mask_behind -> "eff.mask_behind"
  | Local_run -> "local.run"
  | Scope_run -> "scope.run"
  | Scope_on_exit -> "scope.on_exit"
  | Scope_on_abort -> "scope.on_abort"
  | Scope_uncancelable -> "scope.uncancelable"
  | Scope_adopt -> "scope.adopt"
  | Cont_try_resume_cps -> "cont.try_resume_cps"
  | Cell_new -> "cell.new"
  | Cell_get -> "cell.get"
  | Cell_set -> "cell.set"
  | Ref_new -> "ref.new"
  | Ref_get -> "ref.get"
  | Ref_set -> "ref.set"
  | Boundary_run -> "boundary.run"
  | Boundary_break -> "boundary.break"
  | Imm_bytes_build -> "imm_bytes.build"
  | Imm_bytes_length -> "imm_bytes.length"
  | Imm_bytes_get_cps -> "imm_bytes.get_cps"
  | Imm_bytes_to_utf8 -> "imm_bytes.to_utf8"
  | Mut_buf_length -> "mut_buf.length"
  | Mut_buf_get_cps -> "mut_buf.get_cps"
  | Mut_buf_set -> "mut_buf.set"
  | Imm_array_lit -> "imm_array.lit"
  | Imm_array_length -> "imm_array.length"
  | Imm_array_get_cps -> "imm_array.get_cps"
  | Imm_array_append -> "imm_array.append"
  | Imm_array_unsafe_at -> "imm_array.unsafe_at"
  | Imm_array_slice -> "imm_array.slice"
  | Mut_array_empty -> "mut_array.empty"
  | Mut_array_make -> "mut_array.make"
  | Mut_array_thaw -> "mut_array.thaw"
  | Mut_array_length -> "mut_array.length"
  | Mut_array_get_cps -> "mut_array.get_cps"
  | Mut_array_set -> "mut_array.set"
  | Mut_array_blit -> "mut_array.blit"
  | Mut_array_freeze_slice -> "mut_array.freeze_slice"
  | Thread_spawn -> "thread.spawn"
  | Thread_join -> "thread.join"
  | Thread_chan_bounded -> "thread.chan_bounded"
  | Thread_chan_send -> "thread.chan_send"
  | Thread_chan_recv -> "thread.chan_recv"
  | Lstate_get -> "lstate.get"
  | Lstate_set -> "lstate.set"
  | Send_fn_mk -> "send_fn.mk"
  | Async_both -> "async.both"
  | Async_all -> "async.all"
  | Async_race -> "async.race"
  | Async_spawn -> "async.spawn"
  | Async_spawn_daemon -> "async.spawn_daemon"
  | Async_task_await -> "async.task_await"
  | Async_task_poll -> "async.task_poll"
  | Async_task_cancel -> "async.task_cancel"
  | Async_mutex_new -> "async.mutex_new"
  | Async_mutex_with_lock -> "async.mutex_with_lock"
  | Async_queue_bounded -> "async.queue_bounded"
  | Async_queue_push -> "async.queue_push"
  | Async_queue_pop -> "async.queue_pop"
  | Async_promise_new -> "async.promise_new"
  | Async_promise_fulfill -> "async.promise_fulfill"
  | Async_promise_await -> "async.promise_await"
  | Async_run_test -> "async.run_test"
  | Nat_add -> "nat.add"
  | Nat_sub_sat -> "nat.sub_sat"
  | Nat_mul -> "nat.mul"
  | Nat_div_cps -> "nat.div_cps"
  | Nat_mod_cps -> "nat.mod_cps"
  | Nat_eq -> "nat.eq"
  | Nat_lt -> "nat.lt"
  | Nat_le -> "nat.le"
  | Nat_show -> "nat.show"
  | Nat_to_int_cps -> "nat.to_int_cps"
  | Int_add_wrap -> "int.add_wrap"
  | Int_sub_wrap -> "int.sub_wrap"
  | Int_mul_wrap -> "int.mul_wrap"
  | Int_neg_wrap -> "int.neg_wrap"
  | Int_div_cps -> "int.div_cps"
  | Int_mod_cps -> "int.mod_cps"
  | Int_eq -> "int.eq"
  | Int_lt -> "int.lt"
  | Int_le -> "int.le"
  | Int_bit_and -> "int.bit_and"
  | Int_bit_or -> "int.bit_or"
  | Int_bit_xor -> "int.bit_xor"
  | Int_bit_not -> "int.bit_not"
  | Int_shl -> "int.shl"
  | Int_lsr -> "int.lsr"
  | Int_asr -> "int.asr"
  | Int_to_nat_cps -> "int.to_nat_cps"
  | Int_to_flt -> "int.to_flt"
  | Int_show -> "int.show"
  | Flt_add -> "flt.add"
  | Flt_sub -> "flt.sub"
  | Flt_mul -> "flt.mul"
  | Flt_div -> "flt.div"
  | Flt_rem -> "flt.rem"
  | Flt_pow -> "flt.pow"
  | Flt_neg -> "flt.neg"
  | Flt_eq -> "flt.eq"
  | Flt_lt -> "flt.lt"
  | Flt_to_int_cps -> "flt.to_int_cps"
  | Flt_show -> "flt.show"
  | Chr_eq -> "chr.eq"
  | Chr_lt -> "chr.lt"
  | Chr_to_nat -> "chr.to_nat"
  | Chr_from_cps -> "chr.from_cps"
  | Chr_to_utf8 -> "chr.to_utf8"
  | Str_concat -> "str.concat"
  | Str_byte_len -> "str.byte_len"
  | Str_decode_utf8_cps -> "str.decode_utf8_cps"
  | Str_slice_bytes_cps -> "str.slice_bytes_cps"
  | Str_to_imm_bytes -> "str.to_imm_bytes"
  | Str_eq -> "str.eq"
  | Str_lt -> "str.lt"
  | Bytes_create -> "bytes.create"
  | Bytes_length -> "bytes.length"
  | Bytes_get_cps -> "bytes.get_cps"
  | Bytes_set -> "bytes.set"
  | Trait_send -> "trait.send"
  | Trait_has_field -> "trait.has_field"
  | Trait_typerep -> "trait.typerep"
  | Trait_comptime_val -> "trait.comptime_val"
  | Meta_comptime -> "meta.comptime"
  | Meta_reify_code -> "meta.reify_code"
  | Any_pack -> "any.pack"
  | Any_downcast -> "any.downcast"
  | Send_any_pack -> "send_any.pack"
  | Send_any_downcast -> "send_any.downcast"

let of_string s =
  match s with
  | "ty.unit" -> Some Ty_unit
  | "ty.void" -> Some Ty_void
  | "ty.bool" -> Some Ty_bool
  | "ty.nat" -> Some Ty_nat
  | "ty.int" -> Some Ty_int
  | "ty.float" -> Some Ty_float
  | "ty.char" -> Some Ty_char
  | "ty.string" -> Some Ty_string
  | "ty.imm_bytes" -> Some Ty_imm_bytes
  | "ty.bytes" -> Some Ty_bytes
  | "ty.any_box" -> Some Ty_any_box
  | "ty.send_any_box" -> Some Ty_send_any_box
  | "ty.region" -> Some Ty_region
  | "ty.scope" -> Some Ty_scope
  | "ty.cell" -> Some Ty_cell
  | "ty.ref" -> Some Ty_ref
  | "ty.mut_buf" -> Some Ty_mut_buf
  | "ty.boundary" -> Some Ty_boundary
  | "ty.array" -> Some Ty_array
  | "ty.mut_array" -> Some Ty_mut_array
  | "ty.raw_cont" -> Some Ty_raw_cont
  | "ty.continuation" -> Some Ty_continuation
  | "ty.domain" -> Some Ty_domain
  | "ty.channel" -> Some Ty_channel
  | "ty.state_slot" -> Some Ty_state_slot
  | "ty.send_fn" -> Some Ty_send_fn
  | "ty.code" -> Some Ty_code
  | "ty.type_id" -> Some Ty_type_id
  | "ty.task" -> Some Ty_task
  | "ty.async_mutex" -> Some Ty_async_mutex
  | "ty.async_queue" -> Some Ty_async_queue
  | "ty.async_promise" -> Some Ty_async_promise
  | "proof.decide" -> Some Proof_decide
  | "debug.todo" -> Some Debug_todo
  | "eff.div" -> Some Eff_div
  | "eff.local" -> Some Eff_local
  | "eff.thread" -> Some Eff_thread
  | "eff.live_state" -> Some Eff_live_state
  | "eff.unsafe" -> Some Eff_unsafe
  | "eff.ffi" -> Some Eff_ffi
  | "eff.meta" -> Some Eff_meta
  | "unsafe.pure" -> Some Unsafe_pure
  | "unsafe.io" -> Some Unsafe_io
  | "eff.mask" -> Some Eff_mask
  | "eff.mask_behind" -> Some Eff_mask_behind
  | "local.run" -> Some Local_run
  | "scope.run" -> Some Scope_run
  | "scope.on_exit" -> Some Scope_on_exit
  | "scope.on_abort" -> Some Scope_on_abort
  | "scope.uncancelable" -> Some Scope_uncancelable
  | "scope.adopt" -> Some Scope_adopt
  | "cont.try_resume_cps" -> Some Cont_try_resume_cps
  | "cell.new" -> Some Cell_new
  | "cell.get" -> Some Cell_get
  | "cell.set" -> Some Cell_set
  | "ref.new" -> Some Ref_new
  | "ref.get" -> Some Ref_get
  | "ref.set" -> Some Ref_set
  | "boundary.run" -> Some Boundary_run
  | "boundary.break" -> Some Boundary_break
  | "imm_bytes.build" -> Some Imm_bytes_build
  | "imm_bytes.length" -> Some Imm_bytes_length
  | "imm_bytes.get_cps" -> Some Imm_bytes_get_cps
  | "imm_bytes.to_utf8" -> Some Imm_bytes_to_utf8
  | "mut_buf.length" -> Some Mut_buf_length
  | "mut_buf.get_cps" -> Some Mut_buf_get_cps
  | "mut_buf.set" -> Some Mut_buf_set
  | "imm_array.lit" -> Some Imm_array_lit
  | "imm_array.length" -> Some Imm_array_length
  | "imm_array.get_cps" -> Some Imm_array_get_cps
  | "imm_array.append" -> Some Imm_array_append
  | "imm_array.unsafe_at" -> Some Imm_array_unsafe_at
  | "imm_array.slice" -> Some Imm_array_slice
  | "mut_array.empty" -> Some Mut_array_empty
  | "mut_array.make" -> Some Mut_array_make
  | "mut_array.thaw" -> Some Mut_array_thaw
  | "mut_array.length" -> Some Mut_array_length
  | "mut_array.get_cps" -> Some Mut_array_get_cps
  | "mut_array.set" -> Some Mut_array_set
  | "mut_array.blit" -> Some Mut_array_blit
  | "mut_array.freeze_slice" -> Some Mut_array_freeze_slice
  | "thread.spawn" -> Some Thread_spawn
  | "thread.join" -> Some Thread_join
  | "thread.chan_bounded" -> Some Thread_chan_bounded
  | "thread.chan_send" -> Some Thread_chan_send
  | "thread.chan_recv" -> Some Thread_chan_recv
  | "lstate.get" -> Some Lstate_get
  | "lstate.set" -> Some Lstate_set
  | "send_fn.mk" -> Some Send_fn_mk
  | "async.both" -> Some Async_both
  | "async.all" -> Some Async_all
  | "async.race" -> Some Async_race
  | "async.spawn" -> Some Async_spawn
  | "async.spawn_daemon" -> Some Async_spawn_daemon
  | "async.task_await" -> Some Async_task_await
  | "async.task_poll" -> Some Async_task_poll
  | "async.task_cancel" -> Some Async_task_cancel
  | "async.mutex_new" -> Some Async_mutex_new
  | "async.mutex_with_lock" -> Some Async_mutex_with_lock
  | "async.queue_bounded" -> Some Async_queue_bounded
  | "async.queue_push" -> Some Async_queue_push
  | "async.queue_pop" -> Some Async_queue_pop
  | "async.promise_new" -> Some Async_promise_new
  | "async.promise_fulfill" -> Some Async_promise_fulfill
  | "async.promise_await" -> Some Async_promise_await
  | "async.run_test" -> Some Async_run_test
  | "nat.add" -> Some Nat_add
  | "nat.sub_sat" -> Some Nat_sub_sat
  | "nat.mul" -> Some Nat_mul
  | "nat.div_cps" -> Some Nat_div_cps
  | "nat.mod_cps" -> Some Nat_mod_cps
  | "nat.eq" -> Some Nat_eq
  | "nat.lt" -> Some Nat_lt
  | "nat.le" -> Some Nat_le
  | "nat.show" -> Some Nat_show
  | "nat.to_int_cps" -> Some Nat_to_int_cps
  | "int.add_wrap" -> Some Int_add_wrap
  | "int.sub_wrap" -> Some Int_sub_wrap
  | "int.mul_wrap" -> Some Int_mul_wrap
  | "int.neg_wrap" -> Some Int_neg_wrap
  | "int.div_cps" -> Some Int_div_cps
  | "int.mod_cps" -> Some Int_mod_cps
  | "int.eq" -> Some Int_eq
  | "int.lt" -> Some Int_lt
  | "int.le" -> Some Int_le
  | "int.bit_and" -> Some Int_bit_and
  | "int.bit_or" -> Some Int_bit_or
  | "int.bit_xor" -> Some Int_bit_xor
  | "int.bit_not" -> Some Int_bit_not
  | "int.shl" -> Some Int_shl
  | "int.lsr" -> Some Int_lsr
  | "int.asr" -> Some Int_asr
  | "int.to_nat_cps" -> Some Int_to_nat_cps
  | "int.to_flt" -> Some Int_to_flt
  | "int.show" -> Some Int_show
  | "flt.add" -> Some Flt_add
  | "flt.sub" -> Some Flt_sub
  | "flt.mul" -> Some Flt_mul
  | "flt.div" -> Some Flt_div
  | "flt.rem" -> Some Flt_rem
  | "flt.pow" -> Some Flt_pow
  | "flt.neg" -> Some Flt_neg
  | "flt.eq" -> Some Flt_eq
  | "flt.lt" -> Some Flt_lt
  | "flt.to_int_cps" -> Some Flt_to_int_cps
  | "flt.show" -> Some Flt_show
  | "chr.eq" -> Some Chr_eq
  | "chr.lt" -> Some Chr_lt
  | "chr.to_nat" -> Some Chr_to_nat
  | "chr.from_cps" -> Some Chr_from_cps
  | "chr.to_utf8" -> Some Chr_to_utf8
  | "str.concat" -> Some Str_concat
  | "str.byte_len" -> Some Str_byte_len
  | "str.decode_utf8_cps" -> Some Str_decode_utf8_cps
  | "str.slice_bytes_cps" -> Some Str_slice_bytes_cps
  | "str.to_imm_bytes" -> Some Str_to_imm_bytes
  | "str.eq" -> Some Str_eq
  | "str.lt" -> Some Str_lt
  | "bytes.create" -> Some Bytes_create
  | "bytes.length" -> Some Bytes_length
  | "bytes.get_cps" -> Some Bytes_get_cps
  | "bytes.set" -> Some Bytes_set
  | "trait.send" -> Some Trait_send
  | "trait.has_field" -> Some Trait_has_field
  | "trait.typerep" -> Some Trait_typerep
  | "trait.comptime_val" -> Some Trait_comptime_val
  | "meta.comptime" -> Some Meta_comptime
  | "meta.reify_code" -> Some Meta_reify_code
  | "any.pack" -> Some Any_pack
  | "any.downcast" -> Some Any_downcast
  | "send_any.pack" -> Some Send_any_pack
  | "send_any.downcast" -> Some Send_any_downcast
  | _ -> None

let pp formatter t = Format.pp_print_string formatter (to_string t)

(* §2.3 rule 4: the six zero-slot physical effect markers. *)
let is_marker_effect = function
  | Eff_div | Eff_local | Eff_thread | Eff_live_state | Eff_unsafe | Eff_ffi -> true
  | _ -> false

(* §3.1: control/local-state/trust-gate primitives excluded from NbE δ-unfolding.
   Identifiers with these prefixes live outside the pure βδι fire triangle. *)
let is_fire_triangle_excluded = function
  | Local_run
  | Scope_run
  | Scope_on_exit
  | Scope_on_abort
  | Scope_uncancelable
  | Scope_adopt
  | Cell_new
  | Cell_get
  | Cell_set
  | Ref_new
  | Ref_get
  | Ref_set
  | Mut_buf_length
  | Mut_buf_get_cps
  | Mut_buf_set
  | Mut_array_empty
  | Mut_array_make
  | Mut_array_thaw
  | Mut_array_length
  | Mut_array_get_cps
  | Mut_array_set
  | Mut_array_blit
  | Mut_array_freeze_slice
  | Imm_bytes_build
  | Boundary_run
  | Boundary_break
  | Unsafe_pure
  | Unsafe_io
  | Debug_todo
  | Thread_spawn
  | Thread_join
  | Thread_chan_bounded
  | Thread_chan_send
  | Thread_chan_recv
  | Lstate_get
  | Lstate_set
  | Async_both
  | Async_all
  | Async_race
  | Async_spawn
  | Async_spawn_daemon
  | Async_task_await
  | Async_task_poll
  | Async_task_cancel
  | Async_mutex_new
  | Async_mutex_with_lock
  | Async_queue_bounded
  | Async_queue_push
  | Async_queue_pop
  | Async_promise_new
  | Async_promise_fulfill
  | Async_promise_await
  | Async_run_test
  | Bytes_create
  | Bytes_length
  | Bytes_get_cps
  | Bytes_set -> true
  | _ -> false

module Ordered = struct
  type nonrec t = t
  let compare = Stdlib.compare
end

module Map = Map.Make (Ordered)
module Set = Set.Make (Ordered)
