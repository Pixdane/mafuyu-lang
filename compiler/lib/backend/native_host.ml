(** Host services used by native (OCaml) code emitted from {!Anf}.

    The native backend emits a self-contained OCaml module that registers an installer
    with {!register_unit}. The installer receives the freshly created {!World.t} and calls
    the helpers below; every helper delegates to the very same runtime operations that
    {!Eval} uses, so a compiled program observes identical values and errors.

    Application is the only place where the compiled code cannot reuse the interpreter
    directly: [call1] performs native tail calls for ordinary closures and method stubs,
    which keeps deep tail recursion on a constant native stack. *)

type slots = (string * string, Value.value option ref) Hashtbl.t
(** Dictionary slots shared with {!Eval}; a slot stays [None] only while the module's
    first initialization step is still in progress. *)

let create_slots () : slots = Hashtbl.create 64

(* -------------------------------------------------------------------------- *)
(* Installer registry                                                         *)
(* -------------------------------------------------------------------------- *)

let units : (World.t -> unit) list ref = ref []
let register_unit installer = units := installer :: !units

let take_units () =
  let ordered = List.rev !units in
  units := [];
  ordered

let printer = ref print_string
let set_printer print = printer := print
let runtime_error span message = raise (Eval.Runtime_error (span, message))
let fail span message = raise (Eval.Runtime_error (span, message))

(* -------------------------------------------------------------------------- *)
(* Installation                                                               *)
(* -------------------------------------------------------------------------- *)

let install_primitive world _slots (global : string * string) primitive =
  let table =
    Eval.primitives ~print:!printer ~call:(fun fn argument ->
        Eval.apply_value world fn argument
    )
  in
  match Hashtbl.find_opt table primitive with
  | Some value -> World.bind_global world global value
  | None ->
      runtime_error (Span.initial "")
        (Printf.sprintf "unknown runtime primitive %s" primitive)

let allocate_slot slots (global : string * string) =
  Hashtbl.replace slots global (ref None)

let assign_slot slots (global : string * string) value =
  match Hashtbl.find_opt slots global with
  | Some slot -> slot := Some value
  | None -> runtime_error (Span.initial "") "unallocated dictionary slot"

let resolve world slots span ((module_name, name) : string * string) =
  match Hashtbl.find_opt slots (module_name, name) with
  | Some slot -> (
      match !slot with
      | Some value -> value
      | None ->
          runtime_error span
            (Printf.sprintf "dictionary slot %s.%s read before initialization" module_name
               name
            )
    )
  | None -> (
      match World.global world (module_name, name) with
      | Some value -> value
      | None -> runtime_error span (Printf.sprintf "unbound global %s.%s" module_name name)
    )

let bind_global world (global : string * string) value =
  World.bind_global world global value

let register_dispatch world id entries =
  World.register_dispatch_entries world.World.dispatch ~id entries

let constructor (constructor : Decision_ir.constructor) =
  if constructor.arity = 0 then Value.variant constructor.tag Value.VUnit
  else
    Value.VNative
      (Eval.Constructor { constructor; remaining = constructor.arity; arguments = [] })

(* -------------------------------------------------------------------------- *)
(* Application                                                                *)
(* -------------------------------------------------------------------------- *)

let rec call1 world fn argument =
  match fn with
  | Value.VFun1 fn -> fn argument (* Tail call: native code reuses its frame. *)
  | Value.VFun2 fn -> Value.VFun1 (fun second -> fn argument second)
  | Value.VFun3 fn -> Value.VFun2 (fun second third -> fn argument second third)
  | Value.VFun4 fn ->
      Value.VFun3 (fun second third fourth -> fn argument second third fourth)
  | Value.VMethod_stub { slot; captures; globals } ->
      let implementation =
        match Hashtbl.find_opt globals slot with
        | Some value -> value
        | None ->
            runtime_error (Span.initial "")
              (Printf.sprintf "method slot %s.%s is not bound" (fst slot) (snd slot))
      in
      let method_value =
        Array.fold_left
          (fun fn capture ->
            let capture =
              match capture with Value.VSelf cell -> !cell | value -> value
            in
            call1 world fn capture
          )
          implementation captures
      in
      call1 world method_value argument
  | _ -> Eval.apply_value world fn argument

let make_dict world supers methods =
  Value.make_dict (Array.map (fun fn () -> call1 world fn Value.VUnit) supers) methods

let method_stub world (slot : string * string) captures =
  Value.VMethod_stub { slot; captures; globals = world.World.globals }

let truthy span value = Eval.truthy span value
let test_value _span test value = Eval.test_passes test value
let project_value span projection value = Eval.project span projection value
let negate span value = Eval.negate span value

let dispatch world id reps evidence values =
  let reps = Array.map (fun value -> Value.as_typerep "open dispatch" value) reps in
  let handler, locals =
    World.dispatch_entry world.World.dispatch (Span.initial "") id reps
  in
  let fn =
    match World.global world handler with
    | Some value -> value
    | None ->
        runtime_error (Span.initial "")
          (Printf.sprintf "unbound dispatch handler %s.%s" (fst handler) (snd handler))
  in
  let arguments = Array.to_list locals @ Array.to_list evidence @ Array.to_list values in
  match arguments with
  | [] -> fn
  | first :: rest ->
      List.fold_left
        (fun fn argument -> call1 world fn argument)
        (call1 world fn first) rest

let memo_get_or_set world table view_slot (view_global : string * string) argument =
  match Hashtbl.find_opt table view_slot with
  | Some value -> value
  | None ->
      let fn =
        match World.global world view_global with
        | Some value -> value
        | None ->
            runtime_error (Span.initial "")
              (Printf.sprintf "unbound global %s.%s" (fst view_global) (snd view_global))
      in
      let value = call1 world fn argument in
      Hashtbl.replace table view_slot value;
      value
