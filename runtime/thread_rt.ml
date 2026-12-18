(* Multi-core Domain spawn (Gate 1) and blocking bounded Channel (Gate 4). *)

type 'a domain = 'a Domain.t

type 'a channel = {
  capacity : int;
  created_epoch : int;
  lock : Stdlib.Mutex.t;
  not_empty : Stdlib.Condition.t;
  not_full : Stdlib.Condition.t;
  items : 'a Stdlib.Queue.t;
}

let check_channel_gate (ch : 'a channel) : unit =
  let ctx = Fiber_ctx.current () in
  let current = Atomic.get Kernel_state.schema_epoch in
  if ctx.birth_epoch <> ch.created_epoch || ctx.birth_epoch <> current then
    raise Kernel_state.Eff_stale_epoch_unwind

let bounded (capacity : int) : 'a channel =
  if capacity <= 0 then
    invalid_arg "Thread_rt.channel_bounded: capacity must be positive";
  {
    capacity;
    created_epoch = Atomic.get Kernel_state.schema_epoch;
    lock = Stdlib.Mutex.create ();
    not_empty = Stdlib.Condition.create ();
    not_full = Stdlib.Condition.create ();
    items = Stdlib.Queue.create ();
  }

let bounded_nat (capacity : Nat.t) : 'a channel =
  match Nat.to_int_opt capacity with
  | Some cap -> bounded cap
  | None -> invalid_arg "Thread_rt.channel_bounded: capacity out of range"

let channel_send (ch : 'a channel) (v : 'a) : unit =
  Stdlib.Mutex.lock ch.lock;
  Fun.protect
    ~finally:(fun () -> Stdlib.Mutex.unlock ch.lock)
    (fun () ->
      check_channel_gate ch;
      while Stdlib.Queue.length ch.items >= ch.capacity do
        Stdlib.Condition.wait ch.not_full ch.lock;
        check_channel_gate ch
      done;
      Stdlib.Queue.push v ch.items;
      Stdlib.Condition.signal ch.not_empty)

let channel_recv (ch : 'a channel) : 'a =
  Stdlib.Mutex.lock ch.lock;
  Fun.protect
    ~finally:(fun () -> Stdlib.Mutex.unlock ch.lock)
    (fun () ->
      check_channel_gate ch;
      while Stdlib.Queue.is_empty ch.items do
        Stdlib.Condition.wait ch.not_empty ch.lock;
        check_channel_gate ch
      done;
      let v = Stdlib.Queue.pop ch.items in
      Stdlib.Condition.signal ch.not_full;
      v)

let domain_spawn (f : unit -> 'a) : 'a Domain.t =
  let parent = Fiber_ctx.current () in
  let current = Atomic.get Kernel_state.schema_epoch in
  if parent.birth_epoch <> current then
    raise Kernel_state.Eff_stale_epoch_unwind;
  let inherited_epoch = parent.birth_epoch in
  Domain.spawn (fun () ->
      let previous = Fiber_ctx.get_current () in
      let child_ctx =
        Fiber_ctx.make ~birth_epoch:inherited_epoch ~fork_depth:0 ~evv:[] ()
      in
      Fiber_ctx.set_current child_ctx;
      Fun.protect ~finally:(fun () -> Fiber_ctx.set_current previous) f)

let domain_join (d : 'a Domain.t) : 'a = Domain.join d

let channel_bounded = bounded
let channel_bounded_nat = bounded_nat
let channel_bounded_int = bounded
let send = channel_send
let recv = channel_recv
let spawn = domain_spawn
let join = domain_join

module Domain = struct
  type 'a t = 'a domain

  let spawn = domain_spawn

  let join = domain_join
end

module Channel = struct
  type 'a t = 'a channel

  let bounded = bounded

  let bounded_nat = bounded_nat

  let send = channel_send

  let recv = channel_recv
end
