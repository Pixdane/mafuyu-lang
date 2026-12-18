(* Single-core cooperative Async scheduler bound to the current Domain. *)

exception DeadlockDetected

module Scope_key = struct
  type t = Scope_rt.scope

  let equal (a : t) (b : t) = a == b

  let hash (s : t) = Hashtbl.hash s.Scope_rt.scope_evv
end

module Scope_groups = Hashtbl.Make (Scope_key)

type step =
  | Step_done of Obj.t
  | Step_exn of exn * Printexc.raw_backtrace
  | Step_suspend of ((Obj.t, step) Effect.Deep.continuation * wait_req)

and wait_req =
  | Wait_yield
  | Wait_sleep of float
  | Wait_task of task_data
  | Wait_task_settled of task_data
  | Wait_promise of promise_data
  | Wait_mutex of mutex_data
  | Wait_queue_push of queue_data * Obj.t
  | Wait_queue_pop of queue_data

and task_data = {
  t_sched : scheduler;
  t_ctx : Fiber_ctx.fiber_ctx;
  t_thunk : unit -> Obj.t;
  mutable t_state : task_state;
  mutable t_cont : (Obj.t, step) Effect.Deep.continuation option;
  mutable t_wake : wake option;
  mutable t_awaiters : waiter list;
  mutable t_settle_waiters : waiter list;
  t_group : group option;
  mutable t_pending_cancel : exn option;
  mutable t_cancelling : bool;
  mutable t_cancel_exn : exn option;
}

and task_state =
  | Created
  | Ready
  | Running
  | Suspended
  | Done of Obj.t
  | Failed of exn * Printexc.raw_backtrace
  | Cancelled of exn

and wake =
  | Wake_value of Obj.t
  | Wake_exn of exn * Printexc.raw_backtrace option
  | Wake_cancel of exn

and waiter = { w_task : task_data; mutable w_active : bool }

and group = {
  mutable g_tasks : task_data list;
  mutable g_owner : task_data option;
  mutable g_failure : (exn * Printexc.raw_backtrace) option;
}

and timer_entry = {
  tm_deadline : float;
  tm_seq : int;
  tm_task : task_data;
  mutable tm_active : bool;
}

and timer_heap = {
  mutable h_data : timer_entry option array;
  mutable h_len : int;
}

and scheduler = {
  s_virtual : bool;
  mutable s_running : bool;
  s_ready : task_data Stdlib.Queue.t;
  s_timers : timer_heap;
  mutable s_now_ms : float;
  mutable s_seq : int;
  mutable s_current : task_data option;
  mutable s_all_tasks : task_data list;
  mutable s_saved_fiber : Fiber_ctx.fiber_ctx option;
  s_groups : group Scope_groups.t;
}

and promise_data = {
  mutable p_state : promise_state;
  mutable p_waiters : waiter list;
}

and promise_state = Promise_pending | Promise_fulfilled of Obj.t

and mutex_data = {
  mutable mu_locked : bool;
  mu_waiters : waiter Stdlib.Queue.t;
}

and queue_data = {
  qu_capacity : int;
  qu_items : Obj.t Stdlib.Queue.t;
  mutable qu_size : int;
  qu_pop_waiters : waiter Stdlib.Queue.t;
  qu_push_waiters : (waiter * Obj.t) Stdlib.Queue.t;
}

type 'a task = task_data

type mutex = mutex_data

type 'a promise = promise_data

type 'a queue = queue_data

type 'a bounded_queue = queue_data

type _ Effect.t += Suspend : wait_req -> Obj.t Effect.t

type domain_state = { mutable ds_sched : scheduler option }

let domain_state_key : domain_state Domain.DLS.key =
  Domain.DLS.new_key (fun () -> { ds_sched = None })

let current_scheduler_opt () = (Domain.DLS.get domain_state_key).ds_sched

let current_scheduler () =
  match current_scheduler_opt () with
  | Some sched -> sched
  | None -> failwith "Async: no active scheduler in this Domain"

let require_current_task () =
  let sched = current_scheduler () in
  match sched.s_current with
  | Some task -> (sched, task)
  | None -> failwith "Async: operation must run inside a task"

let next_id = Atomic.make 0

let fresh_id () = Atomic.fetch_and_add next_id 1

let queue_pop_opt (q : 'a Stdlib.Queue.t) : 'a option =
  try Some (Stdlib.Queue.pop q) with Stdlib.Queue.Empty -> None

let make_timer_heap () : timer_heap =
  { h_data = Array.make 16 None; h_len = 0 }

let make_scheduler (virtual_clock : bool) : scheduler =
  {
    s_virtual = virtual_clock;
    s_running = false;
    s_ready = Stdlib.Queue.create ();
    s_timers = make_timer_heap ();
    s_now_ms = 0.0;
    s_seq = 0;
    s_current = None;
    s_all_tasks = [];
    s_saved_fiber = None;
    s_groups = Scope_groups.create 16;
  }

let timer_less (a : timer_entry) (b : timer_entry) =
  a.tm_deadline < b.tm_deadline
  || (a.tm_deadline = b.tm_deadline && a.tm_seq < b.tm_seq)

let heap_sift_up data idx (entry : timer_entry) =
  let rec loop i =
    if i = 0 then data.(0) <- Some entry
    else
      let parent = (i - 1) / 2 in
      let p = Option.get data.(parent) in
      if timer_less entry p then (
        data.(i) <- Some p;
        loop parent)
      else data.(i) <- Some entry
  in
  loop idx

let heap_push (h : timer_heap) (entry : timer_entry) =
  let data =
    if h.h_len < Array.length h.h_data then h.h_data
    else
      let new_len = max 16 (Array.length h.h_data * 2) in
      let new_data = Array.make new_len None in
      Array.blit h.h_data 0 new_data 0 h.h_len;
      h.h_data <- new_data;
      new_data
  in
  let idx = h.h_len in
  h.h_len <- idx + 1;
  heap_sift_up data idx entry

let heap_peek (h : timer_heap) : timer_entry option =
  if h.h_len = 0 then None else h.h_data.(0)

let heap_pop (h : timer_heap) : timer_entry option =
  if h.h_len = 0 then None
  else
    let data = h.h_data in
    let top = Option.get data.(0) in
    let last_idx = h.h_len - 1 in
    h.h_len <- last_idx;
    (if last_idx = 0 then data.(0) <- None
     else
       let last = Option.get data.(last_idx) in
       data.(last_idx) <- None;
       let rec sift_down i =
         let left = (2 * i) + 1 in
         if left >= h.h_len then data.(i) <- Some last
         else
           let right = left + 1 in
           let child =
             if
               right < h.h_len
               && timer_less (Option.get data.(right)) (Option.get data.(left))
             then right
             else left
           in
           let c = Option.get data.(child) in
           if timer_less c last then (
             data.(i) <- Some c;
             sift_down child)
           else data.(i) <- Some last
       in
       sift_down 0);
    Some top

let next_active_timer (h : timer_heap) : timer_entry option =
  let rec loop () =
    match heap_peek h with
    | Some entry when not entry.tm_active ->
        ignore (heap_pop h);
        loop ()
    | other -> other
  in
  loop ()

let sched_now_ms (sched : scheduler) =
  if sched.s_virtual then sched.s_now_ms
  else Unix.gettimeofday () *. 1000.0

let is_terminal = function
  | Done _ | Failed _ | Cancelled _ -> true
  | Created | Ready | Running | Suspended -> false

let wake_of_terminal_state = function
  | Done v -> Wake_value v
  | Failed (exn, bt) -> Wake_exn (exn, Some bt)
  | Cancelled exn -> Wake_cancel exn
  | Created | Ready | Running | Suspended -> Wake_value (Obj.repr ())

let resume_task (task : task_data) (wake : wake) : unit =
  if task.t_state = Suspended then begin
    (match task.t_ctx.cancel_hook with
     | Some hook ->
         task.t_ctx.cancel_hook <- None;
         hook ()
     | None -> ());
    let wake =
      match task.t_pending_cancel with
      | Some exn when task.t_ctx.uncancelable = 0 && not task.t_cancelling ->
          task.t_pending_cancel <- None;
          task.t_cancelling <- true;
          task.t_cancel_exn <- Some exn;
          Wake_cancel exn
      | _ -> wake
    in
    task.t_wake <- Some wake;
    task.t_state <- Ready;
    Stdlib.Queue.push task task.t_sched.s_ready
  end
  else if task.t_state = Ready && task.t_cont <> None then begin
    match task.t_pending_cancel with
    | Some exn when task.t_ctx.uncancelable = 0 && not task.t_cancelling ->
        task.t_pending_cancel <- None;
        task.t_cancelling <- true;
        task.t_cancel_exn <- Some exn;
        task.t_wake <- Some (Wake_cancel exn)
    | _ ->
        (match (task.t_wake, wake) with
         | Some (Wake_exn _), _ | Some (Wake_cancel _), _ -> ()
         | _, Wake_exn _ -> task.t_wake <- Some wake
         | _ -> ())
  end

let make_waiter (task : task_data) : waiter =
  let w = { w_task = task; w_active = true } in
  task.t_ctx.cancel_hook <- Some (fun () -> w.w_active <- false);
  w

let wake_waiter (w : waiter) (wake : wake) : unit =
  if w.w_active then begin
    w.w_active <- false;
    let task = w.w_task in
    if task.t_state = Suspended then resume_task task wake
  end

let notify_completion (task : task_data) : unit =
  let wake = wake_of_terminal_state task.t_state in
  let awaiters = task.t_awaiters in
  task.t_awaiters <- [];
  List.iter
    (fun w -> if w.w_active then wake_waiter w wake)
    awaiters;
  let settles = task.t_settle_waiters in
  task.t_settle_waiters <- [];
  List.iter
    (fun w ->
      if w.w_active then wake_waiter w (Wake_value (Obj.repr ())))
    settles

let request_cancel_task ?(force = false) (task : task_data) (exn : exn) : unit =
  if is_terminal task.t_state || task.t_cancelling then ()
  else if task.t_pending_cancel <> None && not force then ()
  else
    match task.t_state with
    | Created | Ready when task.t_cont = None ->
        task.t_ctx.cancel_hook <- None;
        task.t_state <- Cancelled exn;
        task.t_sched.s_all_tasks <-
          List.filter (fun t -> t != task) task.t_sched.s_all_tasks;
        notify_completion task
    | Ready ->
        if force || task.t_ctx.uncancelable = 0 then begin
          task.t_pending_cancel <- None;
          task.t_cancelling <- true;
          task.t_cancel_exn <- Some exn;
          task.t_wake <- Some (Wake_cancel exn)
        end
        else task.t_pending_cancel <- Some exn
    | Suspended ->
        if force || task.t_ctx.uncancelable = 0 then begin
          task.t_pending_cancel <- None;
          task.t_cancelling <- true;
          task.t_cancel_exn <- Some exn;
          resume_task task (Wake_cancel exn)
        end
        else task.t_pending_cancel <- Some exn
    | Running -> task.t_pending_cancel <- Some exn
    | Created | Done _ | Failed _ | Cancelled _ -> ()

let deliver_exn (task : task_data) (exn : exn)
    (bt : Printexc.raw_backtrace option) : unit =
  if task.t_state = Suspended then resume_task task (Wake_exn (exn, bt))
  else if task.t_state = Ready && task.t_cont <> None then
    match task.t_wake with
    | Some (Wake_exn _) | Some (Wake_cancel _) -> ()
    | _ -> task.t_wake <- Some (Wake_exn (exn, bt))

let cancel_group (g : group) : unit =
  List.iter
    (fun task ->
      if not (is_terminal task.t_state) then
        request_cancel_task task Kernel_state.Eff_aborted_unwind)
    g.g_tasks

let group_child_failed (task : task_data) (exn : exn)
    (bt : Printexc.raw_backtrace) : unit =
  match task.t_group with
  | None -> ()
  | Some g ->
      if g.g_failure = None then begin
        g.g_failure <- Some (exn, bt);
        List.iter
          (fun other ->
            if other != task && not (is_terminal other.t_state) then
              request_cancel_task other Kernel_state.Eff_aborted_unwind)
          g.g_tasks;
        (match g.g_owner with
         | Some owner when owner != task && not (is_terminal owner.t_state) ->
             deliver_exn owner exn (Some bt)
         | _ -> ())
      end

let finish_task (task : task_data) (state : task_state) : unit =
  task.t_cont <- None;
  (match task.t_ctx.cancel_hook with
   | Some hook ->
       task.t_ctx.cancel_hook <- None;
       hook ()
   | None -> ());
  task.t_state <- state;
  task.t_sched.s_all_tasks <-
    List.filter (fun t -> t != task) task.t_sched.s_all_tasks;
  notify_completion task;
  match state with
  | Failed (exn, bt) -> group_child_failed task exn bt
  | Created | Ready | Running | Suspended | Done _ | Cancelled _ -> ()

let perform_suspend (req : wait_req) : Obj.t =
  ignore (require_current_task ());
  Effect.perform (Suspend req)

let register_wait (sched : scheduler) (task : task_data) (req : wait_req) : unit
    =
  match req with
  | Wait_yield ->
      task.t_wake <- Some (Wake_value (Obj.repr ()));
      task.t_state <- Ready;
      Stdlib.Queue.push task sched.s_ready
  | Wait_sleep ms ->
      if ms <= 0.0 then begin
        task.t_wake <- Some (Wake_value (Obj.repr ()));
        task.t_state <- Ready;
        Stdlib.Queue.push task sched.s_ready
      end
      else begin
        let deadline = sched_now_ms sched +. ms in
        sched.s_seq <- sched.s_seq + 1;
        let entry =
          {
            tm_deadline = deadline;
            tm_seq = sched.s_seq;
            tm_task = task;
            tm_active = true;
          }
        in
        heap_push sched.s_timers entry;
        task.t_ctx.cancel_hook <- Some (fun () -> entry.tm_active <- false);
        task.t_state <- Suspended
      end
  | Wait_task target ->
      let w = make_waiter task in
      task.t_state <- Suspended;
      if is_terminal target.t_state then
        wake_waiter w (wake_of_terminal_state target.t_state)
      else target.t_awaiters <- w :: target.t_awaiters
  | Wait_task_settled target ->
      let w = make_waiter task in
      task.t_state <- Suspended;
      if is_terminal target.t_state then
        wake_waiter w (Wake_value (Obj.repr ()))
      else target.t_settle_waiters <- w :: target.t_settle_waiters
  | Wait_promise promise -> (
      let w = make_waiter task in
      task.t_state <- Suspended;
      match promise.p_state with
      | Promise_fulfilled v -> wake_waiter w (Wake_value v)
      | Promise_pending -> promise.p_waiters <- w :: promise.p_waiters)
  | Wait_mutex mutex ->
      let w = make_waiter task in
      task.t_state <- Suspended;
      Stdlib.Queue.push w mutex.mu_waiters
  | Wait_queue_push (queue, v) ->
      let w = make_waiter task in
      task.t_state <- Suspended;
      Stdlib.Queue.push (w, v) queue.qu_push_waiters
  | Wait_queue_pop queue ->
      let w = make_waiter task in
      task.t_state <- Suspended;
      Stdlib.Queue.push w queue.qu_pop_waiters

let apply_step (sched : scheduler) (task : task_data) (step : step) : unit =
  match step with
  | Step_done v ->
      if task.t_cancelling then
        finish_task task
          (Cancelled
             (match task.t_cancel_exn with
              | Some exn -> exn
              | None -> Kernel_state.Eff_aborted_unwind))
      else
        (match task.t_pending_cancel with
         | Some exn when task.t_ctx.uncancelable = 0 ->
             task.t_pending_cancel <- None;
             finish_task task (Cancelled exn)
         | _ -> finish_task task (Done v))
  | Step_exn (exn, bt) ->
      if
        exn == Kernel_state.Eff_aborted_unwind
        || exn == Kernel_state.Eff_stale_epoch_unwind
      then finish_task task (Cancelled exn)
      else finish_task task (Failed (exn, bt))
  | Step_suspend (k, req) -> (
      task.t_cont <- Some k;
      match task.t_pending_cancel with
      | Some exn when task.t_ctx.uncancelable = 0 && not task.t_cancelling ->
          task.t_pending_cancel <- None;
          task.t_cancelling <- true;
          task.t_cancel_exn <- Some exn;
          task.t_wake <- Some (Wake_cancel exn);
          task.t_state <- Ready;
          Stdlib.Queue.push task sched.s_ready
      | _ -> register_wait sched task req)

let task_handler : (Obj.t, step) Effect.Deep.handler =
  {
    retc = (fun v -> Step_done v);
    exnc = (fun exn -> Step_exn (exn, Printexc.get_raw_backtrace ()));
    effc =
      (fun (type a) (eff : a Effect.t) ->
        match eff with
        | Suspend req ->
            Some
              (fun (k : (a, step) Effect.Deep.continuation) ->
                Step_suspend
                  ((k : (Obj.t, step) Effect.Deep.continuation), req))
        | _ -> None);
  }

let step_task (sched : scheduler) (task : task_data) : unit =
  if not (is_terminal task.t_state) then begin
    sched.s_current <- Some task;
    Fiber_ctx.set_current task.t_ctx;
    let step =
      match task.t_cont with
      | None ->
          task.t_state <- Running;
          Effect.Deep.match_with task.t_thunk () task_handler
      | Some k ->
          task.t_cont <- None;
          let wake =
            match task.t_wake with
            | Some wake ->
                task.t_wake <- None;
                wake
            | None -> Wake_value (Obj.repr ())
          in
          let wake =
            match task.t_pending_cancel with
            | Some exn
              when task.t_ctx.uncancelable = 0 && not task.t_cancelling ->
                task.t_pending_cancel <- None;
                task.t_cancelling <- true;
                task.t_cancel_exn <- Some exn;
                Wake_cancel exn
            | _ -> wake
          in
          task.t_state <- Running;
          (match wake with
           | Wake_value v -> Effect.Deep.continue k v
           | Wake_exn (exn, bt) -> (
               match bt with
               | Some bt ->
                   Effect.Deep.discontinue_with_backtrace k exn bt
               | None -> Effect.Deep.discontinue k exn)
           | Wake_cancel exn ->
               task.t_cancel_exn <- Some exn;
               Effect.Deep.discontinue k exn)
    in
    apply_step sched task step;
    sched.s_current <- None;
    (match sched.s_saved_fiber with
     | Some ctx -> Fiber_ctx.set_current ctx
     | None -> ())
  end

let await_task_raw (task : task_data) : Obj.t =
  match task.t_state with
  | Done v -> v
  | Failed (exn, bt) -> Printexc.raise_with_backtrace exn bt
  | Cancelled exn -> raise exn
  | Created | Ready | Running | Suspended ->
      perform_suspend (Wait_task task)

let await_settled (task : task_data) : unit =
  match task.t_state with
  | Done _ | Failed _ | Cancelled _ -> ()
  | Created | Ready | Running | Suspended ->
      ignore (perform_suspend (Wait_task_settled task))

let task_await (task : 'a task) : 'a = Obj.obj (await_task_raw task)

let task_poll (task : 'a task) : 'a option =
  match task.t_state with
  | Done v -> Some (Obj.obj v)
  | Failed (exn, bt) -> Printexc.raise_with_backtrace exn bt
  | Cancelled _ -> None
  | Created | Ready | Running | Suspended -> None

let task_cancel (task : 'a task) : unit =
  if not (is_terminal task.t_state) then begin
    request_cancel_task task Kernel_state.Eff_aborted_unwind;
    match task.t_sched.s_current with
    | Some current when current == task -> ()
    | _ -> await_settled task
  end

let yield () : unit = ignore (perform_suspend Wait_yield)

let sleep_ms (ms : float) : unit =
  if ms <= 0.0 then yield () else ignore (perform_suspend (Wait_sleep ms))

let sleep_seconds (seconds : float) : unit = sleep_ms (seconds *. 1000.0)

let now_ms () : float = sched_now_ms (current_scheduler ())

let promise_new () : 'a promise =
  { p_state = Promise_pending; p_waiters = [] }

let promise_fulfill (promise : 'a promise) (value : 'a) : bool =
  match promise.p_state with
  | Promise_fulfilled _ -> false
  | Promise_pending ->
      let boxed = Obj.repr value in
      promise.p_state <- Promise_fulfilled boxed;
      let waiters = promise.p_waiters in
      promise.p_waiters <- [];
      List.iter
        (fun w -> if w.w_active then wake_waiter w (Wake_value boxed))
        waiters;
      true

let promise_await (promise : 'a promise) : 'a =
  match promise.p_state with
  | Promise_fulfilled boxed -> Obj.obj boxed
  | Promise_pending ->
      Obj.obj (perform_suspend (Wait_promise promise))

let mutex_new () : mutex = { mu_locked = false; mu_waiters = Stdlib.Queue.create () }

let rec mutex_lock (m : mutex) : unit =
  if not m.mu_locked then m.mu_locked <- true
  else begin
    ignore (perform_suspend (Wait_mutex m));
    mutex_lock m
  end

let mutex_unlock (m : mutex) : unit =
  if m.mu_locked then begin
    m.mu_locked <- false;
    let rec wake_one () =
      match queue_pop_opt m.mu_waiters with
      | None -> ()
      | Some w ->
          if w.w_active then wake_waiter w (Wake_value (Obj.repr ()))
          else wake_one ()
    in
    wake_one ()
  end

let mutex_with_lock (m : mutex) (f : unit -> 'a) : 'a =
  mutex_lock m;
  Fun.protect ~finally:(fun () -> mutex_unlock m) f

let make_queue (capacity : int) : 'a bounded_queue =
  if capacity < 0 then
    invalid_arg "Async.queue_bounded: capacity must be non-negative";
  {
    qu_capacity = capacity;
    qu_items = Stdlib.Queue.create ();
    qu_size = 0;
    qu_pop_waiters = Stdlib.Queue.create ();
    qu_push_waiters = Stdlib.Queue.create ();
  }

let queue_bounded (capacity : int) : 'a bounded_queue = make_queue capacity

let queue_bounded_nat (capacity : Nat.t) : 'a bounded_queue =
  match Nat.to_int_opt capacity with
  | Some cap -> make_queue cap
  | None -> invalid_arg "Async.queue_bounded: capacity out of range"

let rec wake_one_pop (q : queue_data) : unit =
  if q.qu_size > 0 then
    match queue_pop_opt q.qu_pop_waiters with
    | None -> ()
    | Some w ->
        if w.w_active then begin
          let v = Stdlib.Queue.pop q.qu_items in
          q.qu_size <- q.qu_size - 1;
          wake_waiter w (Wake_value v);
          wake_one_push_retry q;
          wake_one_pop q
        end
        else wake_one_pop q

and wake_one_push_retry (q : queue_data) : unit =
  match queue_pop_opt q.qu_push_waiters with
  | None -> ()
  | Some (w, _) ->
      if w.w_active then wake_waiter w (Wake_value (Obj.repr ()))
      else wake_one_push_retry q

let rec dequeue_active_pair (q : (waiter * Obj.t) Stdlib.Queue.t) :
    (waiter * Obj.t) option =
  match queue_pop_opt q with
  | None -> None
  | Some (w, v) ->
      if w.w_active then Some (w, v) else dequeue_active_pair q

let rec dequeue_active_waiter (q : waiter Stdlib.Queue.t) : waiter option =
  match queue_pop_opt q with
  | None -> None
  | Some w ->
      if w.w_active then Some w else dequeue_active_waiter q

let rec queue_push (q : 'a bounded_queue) (v : 'a) : unit =
  if q.qu_capacity = 0 then
    match dequeue_active_waiter q.qu_pop_waiters with
    | Some pw -> wake_waiter pw (Wake_value (Obj.repr v))
    | None -> ignore (perform_suspend (Wait_queue_push (q, Obj.repr v)))
  else if q.qu_size < q.qu_capacity then begin
    Stdlib.Queue.push (Obj.repr v) q.qu_items;
    q.qu_size <- q.qu_size + 1;
    wake_one_pop q
  end
  else begin
    ignore (perform_suspend (Wait_queue_push (q, Obj.repr v)));
    queue_push q v
  end

let queue_pop (q : 'a bounded_queue) : 'a =
  if q.qu_size > 0 then begin
    let v = Obj.obj (Stdlib.Queue.pop q.qu_items) in
    q.qu_size <- q.qu_size - 1;
    wake_one_push_retry q;
    v
  end
  else if q.qu_capacity = 0 then
    match dequeue_active_pair q.qu_push_waiters with
    | Some (pw, v) ->
        wake_waiter pw (Wake_value (Obj.repr ()));
        Obj.obj v
    | None -> Obj.obj (perform_suspend (Wait_queue_pop q))
  else Obj.obj (perform_suspend (Wait_queue_pop q))

let queue_length (q : 'a bounded_queue) : Nat.t = Nat.of_int q.qu_size

let get_or_create_group (sched : scheduler) (sc : Scope_rt.scope) : group =
  match Scope_groups.find_opt sched.s_groups sc with
  | Some g -> g
  | None ->
      let g =
        { g_tasks = []; g_owner = sched.s_current; g_failure = None }
      in
      Scope_groups.add sched.s_groups sc g;
      Scope_rt.on_exit sc (fun () -> Scope_groups.remove sched.s_groups sc);
      g

let spawn_common (sc : Scope_rt.scope) ~(daemon : bool) (f : unit -> 'a) :
    'a task =
  if not sc.Scope_rt.active then
    invalid_arg "Async.spawn: scope is not active";
  let parent_ctx = Fiber_ctx.current () in
  let sched = current_scheduler () in
  let group = get_or_create_group sched sc in
  let child_ctx =
    Fiber_ctx.make ~birth_epoch:parent_ctx.birth_epoch
      ~fork_depth:(parent_ctx.fork_depth + 1) ~evv:sc.Scope_rt.scope_evv ()
  in
  let task =
    {
      t_sched = sched;
      t_ctx = child_ctx;
      t_thunk = (fun () -> Obj.repr (f ()));
      t_state = Ready;
      t_cont = None;
      t_wake = None;
      t_awaiters = [];
      t_settle_waiters = [];
      t_group = Some group;
      t_pending_cancel = None;
      t_cancelling = false;
      t_cancel_exn = None;
    }
  in
  group.g_tasks <- task :: group.g_tasks;
  sched.s_all_tasks <- task :: sched.s_all_tasks;
  Stdlib.Queue.push task sched.s_ready;
  let reap_task () =
    await_settled task;
    match task.t_state with
    | Failed (exn, bt) -> (
        match task.t_group with
        | Some g -> (
            match g.g_failure with
            | Some (gexn, _) when gexn == exn -> ()
            | _ -> Printexc.raise_with_backtrace exn bt)
        | None -> Printexc.raise_with_backtrace exn bt)
    | Cancelled _ | Done _ | Created | Ready | Running | Suspended -> ()
  in
  Scope_rt.on_exit sc
    (if daemon then
       fun () ->
         request_cancel_task task Kernel_state.Eff_aborted_unwind;
         reap_task ()
     else reap_task);
  Scope_rt.on_abort sc (fun () -> cancel_group group);
  task

let spawn (sc : Scope_rt.scope) (f : unit -> 'a) : 'a task =
  spawn_common sc ~daemon:false f

let spawn_daemon (sc : Scope_rt.scope) (f : unit -> 'a) : unit =
  ignore (spawn_common sc ~daemon:true f)

let both (f : unit -> 'a) (g : unit -> 'b) : 'a * 'b =
  Scope_rt.run (fun sc ->
      let ta = spawn sc f in
      let tb = spawn sc g in
      let a = task_await ta in
      let b = task_await tb in
      (a, b))

let all (fs : (unit -> 'a) array) : 'a array =
  Scope_rt.run (fun sc ->
      let tasks = Array.map (fun f -> spawn sc f) fs in
      Array.map (fun task -> task_await task) tasks)

let race (f : unit -> 'a) (g : unit -> 'a) : 'a =
  Scope_rt.run (fun sc ->
      let winner_promise : (int * Obj.t) promise = promise_new () in
      let wrap idx fn () =
        let value = fn () in
        ignore (promise_fulfill winner_promise (idx, Obj.repr value));
        value
      in
      let ta = spawn sc (wrap 0 f) in
      let tb = spawn sc (wrap 1 g) in
      let idx, boxed = promise_await winner_promise in
      let winner, loser = if idx = 0 then (ta, tb) else (tb, ta) in
      request_cancel_task loser Kernel_state.Eff_aborted_unwind;
      await_settled loser;
      await_settled winner;
      (match winner.t_state with
       | Failed (exn, bt) -> Printexc.raise_with_backtrace exn bt
       | Cancelled exn -> raise exn
       | Done _ | Created | Ready | Running | Suspended -> ());
      Obj.obj boxed)

let sweep_stale_epoch (new_epoch : int) : unit =
  match current_scheduler_opt () with
  | None -> ()
  | Some sched ->
      let stale =
        List.filter
          (fun task ->
            task.t_state = Suspended
            && task.t_ctx.birth_epoch < new_epoch)
          sched.s_all_tasks
      in
      List.iter
        (fun task -> request_cancel_task ~force:true task
            Kernel_state.Eff_stale_epoch_unwind)
        stale

let trigger_due_timers (sched : scheduler) (now : float) : unit =
  let rec loop () =
    match next_active_timer sched.s_timers with
    | Some entry when entry.tm_deadline <= now ->
        ignore (heap_pop sched.s_timers);
        entry.tm_active <- false;
        let task = entry.tm_task in
        if task.t_state = Suspended then resume_task task (Wake_value (Obj.repr ()));
        loop ()
    | _ -> ()
  in
  loop ()

let run_with ~(virtual_clock : bool) (f : unit -> 'a) : 'a =
  let dom = Domain.DLS.get domain_state_key in
  (match dom.ds_sched with
   | Some sched when sched.s_running ->
       failwith "Async.run: nested Async.run is not supported"
   | _ -> ());
  let sched = make_scheduler virtual_clock in
  sched.s_running <- true;
  let previous_fiber = Fiber_ctx.get_current () in
  sched.s_saved_fiber <- Some previous_fiber;
  let root_ctx =
    Fiber_ctx.make
      ~birth_epoch:(Atomic.get Kernel_state.schema_epoch)
      ~fork_depth:0 ~evv:previous_fiber.evv ()
  in
  let root =
    {
      t_sched = sched;
      t_ctx = root_ctx;
      t_thunk = (fun () -> Obj.repr (f ()));
      t_state = Ready;
      t_cont = None;
      t_wake = None;
      t_awaiters = [];
      t_settle_waiters = [];
      t_group = None;
      t_pending_cancel = None;
      t_cancelling = false;
      t_cancel_exn = None;
    }
  in
  sched.s_all_tasks <- [root];
  Stdlib.Queue.push root sched.s_ready;
  let previous_sched = dom.ds_sched in
  dom.ds_sched <- Some sched;
  Fun.protect
    ~finally:(fun () ->
      dom.ds_sched <- previous_sched;
      Fiber_ctx.set_current previous_fiber)
    (fun () ->
      let rec loop () =
        match root.t_state with
        | Done value -> Obj.obj value
        | Failed (exn, bt) -> Printexc.raise_with_backtrace exn bt
        | Cancelled exn -> raise exn
        | Created | Ready | Running | Suspended -> (
            match queue_pop_opt sched.s_ready with
            | Some task ->
                step_task sched task;
                loop ()
            | None -> (
                match next_active_timer sched.s_timers with
                | Some entry ->
                    if virtual_clock then begin
                      let next_time = max sched.s_now_ms entry.tm_deadline in
                      sched.s_now_ms <- next_time;
                      trigger_due_timers sched next_time
                    end
                    else begin
                      let now = sched_now_ms sched in
                      let delay = entry.tm_deadline -. now in
                      if delay > 0.0 then
                        (try
                           ignore (Unix.select [] [] [] (delay /. 1000.0))
                         with Unix.Unix_error (Unix.EINTR, _, _) -> ());
                      let now = sched_now_ms sched in
                      trigger_due_timers sched now
                    end;
                    loop ()
                | None -> raise DeadlockDetected))
      in
      loop ())

let run (f : unit -> 'a) : 'a = run_with ~virtual_clock:false f

let run_test (f : unit -> 'a) : 'a = run_with ~virtual_clock:true f

module Task = struct
  type 'a t = 'a task

  let await = task_await

  let poll = task_poll

  let cancel = task_cancel
end

module Mutex = struct
  type t = mutex

  let create = mutex_new

  let lock = mutex_lock

  let unlock = mutex_unlock

  let with_lock = mutex_with_lock
end

module Promise = struct
  type 'a t = 'a promise

  let create = promise_new

  let fulfill = promise_fulfill

  let await = promise_await
end

module Bounded_queue = struct
  type 'a t = 'a bounded_queue

  let create = queue_bounded

  let create_nat = queue_bounded_nat

  let push = queue_push

  let pop = queue_pop

  let length = queue_length
end

module Queue = Bounded_queue
