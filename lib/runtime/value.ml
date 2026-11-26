(** Runtime values for the layer-1 interpreter.

    Every compound node that carries a mutable [uid] is created through a smart
    constructor that explicitly stores [uid = 0]. Copies produced by record or variant
    operations are built as fresh nodes; functional record update syntax on a [value]
    record is never used. Identifiers are never assigned during normal execution: only a
    future safepoint may install a non-zero [uid] (see LANGUAGE_DESIGN.md §7.2). *)

type 'a once_cell = 'a option Atomic.t * (unit -> 'a)
(** A lock-free, idempotently published single-assignment slot. The thunk may run more
    than once when domains race, but only the first successfully published result is
    observable. *)

let make_once thunk = (Atomic.make None, thunk)

let force_once (cell, thunk) =
  match Atomic.get cell with
  | Some value -> value
  | None -> (
      let value = thunk () in
      if Atomic.compare_and_set cell None (Some value) then value
      else match Atomic.get cell with Some published -> published | None -> assert false
    )

(** Injective four-node runtime type representation.

    Nodes are interned in a weak table behind a mutex, so two domains that describe the
    same closed type observe the very same node and therefore the same [id]. Identity is
    purely structural: [RCon] compares stamps only (the printed name is carried but never
    part of identity), while compound nodes compare their children's [id]s. Arrays held by
    a node are copied both on construction and on every [desc] read, so no caller can
    corrupt an intern key. *)
module TypeRep : sig
  type con = { stamp : int; name : string }

  type desc =
    | RCon of con
    | RApp of t * t
    | RRowType of (string * t) array
      (* UTF-8 byte order, stable; an outer shadow precedes the slot it shadows. *)
    | RRowProto of t array
  (* Strictly ascending by [id], duplicate free. *)

  and t
  (* Abstract: the record and, crucially, the arrays used as weak-table keys are
         reachable only through [id] and the copying [desc] accessor. *)

  val id : t -> int
  val desc : t -> desc
  val equal : t -> t -> bool
  val compare : t -> t -> int
  val show : t -> string
  val con : stamp:int -> name:string -> t
  val app : t -> t -> t
  val row_type : (string * t) array -> t
  val row_proto : t array -> t
end = struct
  type con = { stamp : int; name : string }

  type desc =
    | RCon of con
    | RApp of t * t
    | RRowType of (string * t) array
    | RRowProto of t array

  and t = { id : int; desc : desc }

  module Key = struct
    type nonrec t = t

    let hash_string text =
      let hash = ref 1 in
      String.iter (fun character -> hash := (!hash * 65599) + Char.code character) text;
      !hash

    let hash (rep : t) =
      match rep.desc with
      | RCon con -> (con.stamp * 65599) + 2
      | RApp (function_, argument) -> (((function_.id * 65599) + argument.id) * 65599) + 3
      | RRowType fields ->
          Array.fold_left
            (fun hash (label, field) ->
              (((hash * 65599) + hash_string label) * 65599) + field.id
            )
            4 fields
      | RRowProto elements ->
          Array.fold_left (fun hash element -> (hash * 65599) + element.id) 5 elements

    let equal (left : t) (right : t) =
      match (left.desc, right.desc) with
      | RCon left, RCon right -> left.stamp = right.stamp
      | RApp (left_function, left_argument), RApp (right_function, right_argument) ->
          left_function.id = right_function.id && left_argument.id = right_argument.id
      | RRowType left, RRowType right ->
          Array.length left = Array.length right
          && Array.for_all2
               (fun (left_label, left_field) (right_label, right_field) ->
                 String.equal left_label right_label && left_field.id = right_field.id
               )
               left right
      | RRowProto left, RRowProto right ->
          Array.length left = Array.length right
          && Array.for_all2 (fun left right -> left.id = right.id) left right
      | RCon _, _ | RApp _, _ | RRowType _, _ | RRowProto _, _ -> false
  end

  module Table = Weak.Make (Key)

  let table : Table.t = Table.create 1024
  let mutex = Mutex.create ()
  let next_id = Atomic.make 1

  let intern desc =
    Mutex.lock mutex;
    Fun.protect
      ~finally:(fun () -> Mutex.unlock mutex)
      (fun () ->
        let candidate = { id = 0; desc } in
        match Table.find_opt table candidate with
        | Some rep -> rep
        | None ->
            let rep = { id = Atomic.fetch_and_add next_id 1; desc } in
            Table.add table rep;
            rep
      )

  let id rep = rep.id

  let desc rep =
    match rep.desc with
    | RCon _ as node -> node
    | RApp _ as node -> node
    | RRowType fields -> RRowType (Array.copy fields)
    | RRowProto elements -> RRowProto (Array.copy elements)

  let equal left right = left.id = right.id
  let compare left right = Int.compare left.id right.id

  let rec show rep =
    match rep.desc with
    | RCon con -> con.name
    | RApp (function_, argument) ->
        Printf.sprintf "(%s %s)" (show function_) (show argument)
    | RRowType fields ->
        if Array.length fields = 0 then "{}"
        else
          let parts =
            Array.to_list
              (Array.map (fun (label, field) -> label ^ " : " ^ show field) fields)
          in
          "{ " ^ String.concat ", " parts ^ " }"
    | RRowProto elements ->
        if Array.length elements = 0 then "{}"
        else "{ " ^ String.concat ", " (Array.to_list (Array.map show elements)) ^ " }"

  let con ~stamp ~name = intern (RCon { stamp; name })
  let app function_ argument = intern (RApp (function_, argument))

  let row_type entries =
    let fields = Array.copy entries in
    Array.stable_sort (fun (left, _) (right, _) -> String.compare left right) fields;
    intern (RRowType fields)

  let row_proto entries =
    let elements = Array.copy entries in
    Array.stable_sort (fun left right -> Int.compare left.id right.id) elements;
    let length = Array.length elements in
    let unique =
      if length = 0 then elements
      else
        let buffer = Array.make length elements.(0) in
        let count = ref 1 in
        for index = 1 to length - 1 do
          if elements.(index).id <> elements.(!count - 1).id then begin
            buffer.(!count) <- elements.(index);
            incr count
          end
        done;
        Array.sub buffer 0 !count
    in
    intern (RRowProto unique)
end

type value =
  | VUnit
  | VBool of bool
  | VInt of int
  | VFloat of float
  | VString of string
  | VTuple of { mutable uid : int; elems : value array }
  | VArray of value array
  | VRef of value ref
  | VRec of { mutable uid : int; fields : (int * value) array }
  | VVariant of { mutable uid : int; tag : int; payload : value }
  | VPolyVar of { mutable uid : int; sym : int; depth : int; payload : value }
  | VFun1 of (value -> value)
  | VFun2 of (value -> value -> value)
  | VFun3 of (value -> value -> value -> value)
  | VFun4 of (value -> value -> value -> value -> value)
  | VFunN of (value array -> value)
  | VDict of { supers : value once_cell array; methods : value array }
  | VSelf of value ref
  | VMethod_stub of {
      slot : string * string;
      captures : value array;
      globals : (string * string, value) Hashtbl.t;
    }
  | VRowDict of (int * value) array
  | VProtoEntry of TypeRep.t * value
    (* Internal anchor for a protocol dictionary entry. The ground protocol witness stays
       strongly reachable exactly as long as the entry does, so weak interning can never
       hand out a fresh [TypeRep.id] for the same protocol after a GC. Never produced by
       surface expressions; [proto_dict_find] unwraps it. *)
  | VOnce of value once_cell
    (* Internal lazy dictionary evidence. Never produced by surface expressions other
       than the evidence-lowering nodes; forcing it yields the wrapped dictionary. *)
  | VTypeRep of TypeRep.t
  | VAny of {
      mutable uid : int;
      rep : TypeRep.t;
      dicts : (int * value) array;
      payload : value;
    }
  | VSet of { mutable uid : int; ord : value; elems : value list }
  | VMap of { mutable uid : int; ord : value; entries : (value * value) list }
  | VNative of exn

type t = value

exception Error of string
(** Raised by runtime primitives when a value does not support the requested operation. *)

(** Smart constructors for every [uid]-carrying node always start a fresh identity. *)

let tuple elems = VTuple { uid = 0; elems }

let compare_field_name (left, _) (right, _) =
  String.compare (Symbol.name_of_id left) (Symbol.name_of_id right)

let sorted_fields entries =
  let fields = Array.map (fun (sym, value) -> (Symbol.id sym, value)) entries in
  Array.stable_sort compare_field_name fields;
  fields

let record entries = VRec { uid = 0; fields = sorted_fields entries }
let variant tag payload = VVariant { uid = 0; tag; payload }
let poly sym payload = VPolyVar { uid = 0; sym = Symbol.id sym; depth = 0; payload }

(** A [VAny] row is keyed by ground protocol [TypeRep.id] and stored strictly ascending.
    Canonical typed protocol arrays are stored verbatim: same-row repacking must share the
    original [VAny.dicts] array (LANGUAGE_DESIGN.md §5.2), and every entry is already a
    [VProtoEntry] anchoring its witness. Only non-canonical arrays (direct kernel or
    diagnostic construction) are defensively sorted into a fresh array. *)
let canonical_proto_entries entries =
  let length = Array.length entries in
  let rec ascending index =
    index >= length
    || (fst entries.(index - 1) < fst entries.(index) && ascending (index + 1))
  in
  if length = 0 || ascending 1 then entries
  else begin
    let copy = Array.copy entries in
    Array.stable_sort (fun (left, _) (right, _) -> Int.compare left right) copy;
    Array.iteri
      (fun index (identifier, _) ->
        if index > 0 && identifier = fst copy.(index - 1) then
          raise (Error "duplicate protocol dictionary entry")
      )
      copy;
    copy
  end

let any rep dicts payload =
  VAny { uid = 0; rep; dicts = canonical_proto_entries dicts; payload }

let set ord elems = VSet { uid = 0; ord; elems }
let map ord entries = VMap { uid = 0; ord; entries }

(** All [once_cell] superclass slots are built without forcing their thunks; the
    caller-supplied methods are already fully evaluated method values. *)
let make_dict supers methods = VDict { supers = Array.map make_once supers; methods }

let dict_with supers methods = VDict { supers; methods }
let once thunk = VOnce (make_once thunk)

(** Force any chain of internal lazy cells. Surface dictionary projection nodes may
    receive an explicitly lazy evidence expression in addition to the implicit [once_cell]
    used by [VDict.supers], so flattening here keeps both forms safe. *)
let rec force_lazy = function
  | VOnce cell -> force_lazy (force_once cell)
  | value -> value

let force_cell value = match value with VOnce _ -> force_lazy value | value -> value
(* Evidence lowering may reach an already-materialized value when an argument
         was forced at its binding site; forcing it again is the identity. *)

let dict_super dict index =
  match force_lazy dict with
  | VDict { supers; _ } ->
      if index < 0 || index >= Array.length supers then
        raise (Error (Printf.sprintf "superclass slot %d is out of bounds" index));
      force_lazy (force_once supers.(index))
  | _ -> raise (Error "superclass projection on a non-dictionary value")

let dict_method dict index =
  match force_lazy dict with
  | VDict { methods; _ } ->
      if index < 0 || index >= Array.length methods then
        raise (Error (Printf.sprintf "method slot %d is out of bounds" index));
      methods.(index)
  | _ -> raise (Error "method projection on a non-dictionary value")

let row_dict_empty = VRowDict [||]

let row_dict_entries value =
  match force_lazy value with
  | VRowDict entries -> entries
  | _ -> raise (Error "expected a row dictionary")

let row_field_name (name, _) = Symbol.name_of_id name

(** Stable UTF-8 insertion. Entries with equal labels keep the newly supplied field first,
    so an outer shadow always precedes the slots it shadows. *)
let row_dict_extend symbol entry tail =
  let entries = row_dict_entries tail in
  let name = Symbol.text symbol in
  let length = Array.length entries in
  let rec lower lo hi =
    if lo = hi then lo
    else
      let mid = lo + ((hi - lo) / 2) in
      if String.compare (row_field_name entries.(mid)) name < 0 then lower (mid + 1) hi
      else lower lo mid
  in
  let index = lower 0 length in
  let result = Array.make (length + 1) (Symbol.id symbol, entry) in
  Array.blit entries 0 result 0 index;
  result.(index) <- (Symbol.id symbol, entry);
  Array.blit entries index result (index + 1) (length - index);
  VRowDict result

let row_dict_field_index symbol entries =
  let target = Symbol.id symbol in
  let rec find index =
    if index >= Array.length entries then
      raise
        (Error (Printf.sprintf "row dictionary has no field '%s'" (Symbol.text symbol)))
    else if fst entries.(index) = target then index
    else find (index + 1)
  in
  find 0

(** First (outermost) dictionary for a label. *)
let row_dict_field symbol row =
  let entries = row_dict_entries row in
  snd entries.(row_dict_field_index symbol entries)

(** Remove only the outermost slot for a label, keeping inner shadows. *)
let row_dict_rest symbol row =
  let entries = row_dict_entries row in
  let index = row_dict_field_index symbol entries in
  let length = Array.length entries in
  let result = Array.make (length - 1) entries.(0) in
  Array.blit entries 0 result 0 index;
  Array.blit entries index result (index + 1) (length - index - 1);
  VRowDict result

(* -------------------------------------------------------------------------- *)
(* Protocol rows and type evidence                                            *)
(* -------------------------------------------------------------------------- *)

(** Protocol dictionaries are keyed by the ground protocol constructor's [TypeRep.id].
    They are the runtime shape of [Impls t r] and of [VAny.dicts]; both must stay strictly
    ascending by key so that a [RRowProto] and its dictionary array share one index. *)
let proto_dict_empty = VRowDict [||]

let proto_entry_index key entries =
  let rec lower low high =
    if low = high then low
    else
      let middle = low + ((high - low) / 2) in
      if fst entries.(middle) < key then lower (middle + 1) high else lower low middle
  in
  lower 0 (Array.length entries)

let proto_dict_extend proto_rep entry dict =
  let entries = row_dict_entries dict in
  let key = TypeRep.id proto_rep in
  let anchored = VProtoEntry (proto_rep, entry) in
  let index = proto_entry_index key entries in
  let length = Array.length entries in
  if index < length && fst entries.(index) = key then begin
    (* Re-inserting an existing protocol keeps the row a set. *)
    let result = Array.copy entries in
    result.(index) <- (key, anchored);
    VRowDict result
  end
  else
    let result = Array.make (length + 1) (key, anchored) in
    Array.blit entries 0 result 0 index;
    result.(index) <- (key, anchored);
    Array.blit entries index result (index + 1) (length - index);
    VRowDict result

(** Entries inserted through {!proto_dict_extend} carry a hidden witness anchor so the
    weak-interned protocol representation cannot be collected while the entry lives. Raw
    entries remain readable for direct-kernel constructions. *)
let unwrap_proto_entry = function VProtoEntry (_, entry) -> entry | entry -> entry

let proto_dict_find proto_rep dict =
  let entries = row_dict_entries dict in
  let key = TypeRep.id proto_rep in
  let index = proto_entry_index key entries in
  if index < Array.length entries && fst entries.(index) = key then
    unwrap_proto_entry (snd entries.(index))
  else
    raise
      (Error
         (Printf.sprintf "protocol dictionary has no entry for %s" (TypeRep.show proto_rep)
         )
      )

let proto_dict_remove proto_rep dict =
  let entries = row_dict_entries dict in
  let key = TypeRep.id proto_rep in
  let index = proto_entry_index key entries in
  let length = Array.length entries in
  if index >= length || fst entries.(index) <> key then
    raise
      (Error
         (Printf.sprintf "protocol dictionary has no entry for %s" (TypeRep.show proto_rep)
         )
      );
  let result = Array.make (length - 1) entries.(0) in
  Array.blit entries 0 result 0 index;
  Array.blit entries (index + 1) result index (length - index - 1);
  VRowDict result

let as_typerep name value =
  match value with VTypeRep rep -> rep | _ -> raise (Error (name ^ " expects a TypeRep"))

let typerep_con stamp name = VTypeRep (TypeRep.con ~stamp ~name)

let typerep_app function_ argument =
  let function_ = as_typerep "type application" function_ in
  let argument = as_typerep "type application" argument in
  VTypeRep (TypeRep.app function_ argument)

let typerep_row_type entries =
  let entries =
    Array.map (fun (label, rep) -> (label, as_typerep "row type" rep)) entries
  in
  VTypeRep (TypeRep.row_type entries)

let typerep_row_proto entries =
  VTypeRep (TypeRep.row_proto (Array.map (as_typerep "protocol row") entries))

(* A row extension prepends the freshly written slot, so with equal UTF-8 labels an
   outer shadow sorts before the slot it shadows. *)
let typerep_row_type_extend label field tail =
  let field = as_typerep "row extension" field in
  let tail = as_typerep "row extension" tail in
  match TypeRep.desc tail with
  | TypeRep.RRowType fields ->
      VTypeRep (TypeRep.row_type (Array.append [| (Symbol.text label, field) |] fields))
  | _ -> raise (Error "row extension expects a row type representation")

let typerep_row_proto_extend proto tail =
  let proto = as_typerep "protocol row extension" proto in
  let tail = as_typerep "protocol row extension" tail in
  match TypeRep.desc tail with
  | TypeRep.RRowProto elements ->
      VTypeRep (TypeRep.row_proto (Array.append [| proto |] elements))
  | _ -> raise (Error "protocol row extension expects a protocol row representation")

let typerep_app_fun value =
  match TypeRep.desc (as_typerep "type application projection" value) with
  | TypeRep.RApp (function_, _) -> VTypeRep function_
  | _ -> raise (Error "type application projection expects an applied type")

let typerep_app_arg value =
  match TypeRep.desc (as_typerep "type application projection" value) with
  | TypeRep.RApp (_, argument) -> VTypeRep argument
  | _ -> raise (Error "type application projection expects an applied type")

let typerep_row_item index value =
  match TypeRep.desc (as_typerep "row item projection" value) with
  | TypeRep.RRowType fields ->
      if index < 0 || index >= Array.length fields then
        raise (Error "row item index is out of bounds")
      else VTypeRep (snd fields.(index))
  | TypeRep.RRowProto elements ->
      if index < 0 || index >= Array.length elements then
        raise (Error "protocol row item index is out of bounds")
      else VTypeRep elements.(index)
  | _ -> raise (Error "row item projection expects a row representation")

let typerep_row_type_field label value =
  match TypeRep.desc (as_typerep "row field projection" value) with
  | TypeRep.RRowType fields ->
      let name = Symbol.text label in
      let rec find index =
        if index >= Array.length fields then
          raise (Error (Printf.sprintf "row type has no field '%s'" name))
        else if String.equal (fst fields.(index)) name then VTypeRep (snd fields.(index))
        else find (index + 1)
      in
      find 0
  | _ -> raise (Error "row field projection expects a row type representation")

let typerep_row_type_rest label value =
  match TypeRep.desc (as_typerep "row rest projection" value) with
  | TypeRep.RRowType fields ->
      let name = Symbol.text label in
      let rec find index =
        if index >= Array.length fields then
          raise (Error (Printf.sprintf "row type has no field '%s'" name))
        else if String.equal (fst fields.(index)) name then index
        else find (index + 1)
      in
      let index = find 0 in
      let remaining =
        Array.make (Array.length fields - 1) (fst fields.(0), snd fields.(0))
      in
      Array.blit fields 0 remaining 0 index;
      Array.blit fields (index + 1) remaining index (Array.length fields - index - 1);
      VTypeRep (TypeRep.row_type remaining)
  | _ -> raise (Error "row rest projection expects a row type representation")

let typerep_row_proto_remove proto row =
  let proto = as_typerep "protocol row removal" proto in
  let row = as_typerep "protocol row removal" row in
  match TypeRep.desc row with
  | TypeRep.RRowProto elements ->
      let key = TypeRep.id proto in
      let rec find index =
        if index >= Array.length elements then
          raise
            (Error (Printf.sprintf "protocol row has no entry for %s" (TypeRep.show proto))
            )
        else if TypeRep.id elements.(index) = key then index
        else find (index + 1)
      in
      let index = find 0 in
      let remaining = Array.make (Array.length elements - 1) elements.(0) in
      Array.blit elements 0 remaining 0 index;
      Array.blit elements (index + 1) remaining index (Array.length elements - index - 1);
      VTypeRep (TypeRep.row_proto remaining)
  | _ -> raise (Error "protocol row removal expects a protocol row representation")

let typerep_same left right =
  TypeRep.equal
    (as_typerep "type representation comparison" left)
    (as_typerep "type representation comparison" right)

let any_rep value =
  match force_lazy value with
  | VAny { rep; _ } -> VTypeRep rep
  | _ -> raise (Error "Any representation projection expects an Any value")

let any_dicts value =
  match force_lazy value with
  | VAny { dicts; _ } -> VRowDict dicts
  | _ -> raise (Error "Any dictionary projection expects an Any value")

let any_payload value =
  match force_lazy value with
  | VAny { payload; _ } -> payload
  | _ -> raise (Error "Any payload projection expects an Any value")

(** [RowFields P r => RowFields S r]: project every slot's dictionary to superclass slot
    [index]. The mapped row dictionary itself is built lazily by its caller when it is
    placed into a [once_cell]. *)
let row_dict_super index row =
  let entries = row_dict_entries row in
  VRowDict (Array.map (fun (symbol, dict) -> (symbol, dict_super dict index)) entries)

(** Locate the canonical [(UTF-8 label, depth)] slot of a polymorphic variant. *)
let row_dict_variant_id symbol_id depth row =
  let entries = row_dict_entries row in
  let length = Array.length entries in
  let rec first index =
    if index >= length then
      raise
        (Error
           (Printf.sprintf "row dictionary has no field '%s'" (Symbol.name_of_id symbol_id)
           )
        )
    else if fst entries.(index) = symbol_id then index
    else first (index + 1)
  in
  let first = first 0 in
  let index = first + depth in
  if depth < 0 || index >= length || fst entries.(index) <> symbol_id then
    raise
      (Error
         (Printf.sprintf "row dictionary has no depth %d slot for '%s'" depth
            (Symbol.name_of_id symbol_id)
         )
      );
  (index, snd entries.(index))

let row_dict_variant symbol depth row = row_dict_variant_id (Symbol.id symbol) depth row

let field_index fields sym =
  let name = Symbol.text sym in
  let length = Array.length fields in
  let rec lower lo hi =
    if lo = hi then lo
    else
      let mid = lo + ((hi - lo) / 2) in
      let candidate = Symbol.name_of_id (fst fields.(mid)) in
      if String.compare candidate name < 0 then lower (mid + 1) hi else lower lo mid
  in
  let index = lower 0 length in
  if index < length && fst fields.(index) = Symbol.id sym then index
  else raise (Error (Printf.sprintf "record has no field '%s'" name))

let field_at record_ sym depth =
  match record_ with
  | VRec { fields; _ } ->
      let outer = field_index fields sym in
      if depth = 0 then snd fields.(outer)
      else if
        depth > 0
        && depth < Array.length fields - outer
        && fst fields.(outer + depth) = Symbol.id sym
      then snd fields.(outer + depth)
      else
        raise
          (Error (Printf.sprintf "record has no slot %d for '%s'" depth (Symbol.text sym)))
  | _ -> raise (Error "field access on a non-record value")

let field record_ sym = field_at record_ sym 0

(** Shadowing extension: freshly supplied fields precede base fields with the same name.
    Names stay in stable UTF-8 byte order, and equal names keep source order. *)
let extend record_ entries =
  match record_ with
  | VRec { fields; _ } ->
      let fresh = sorted_fields entries in
      let n = Array.length fresh and m = Array.length fields in
      if n = 0 then VRec { uid = 0; fields }
      else if m = 0 then VRec { uid = 0; fields = fresh }
      else
        let merged = Array.make (n + m) fresh.(0) in
        let rec merge i j out =
          if i = n then Array.blit fields j merged out (m - j)
          else if j = m then Array.blit fresh i merged out (n - i)
          else if compare_field_name fresh.(i) fields.(j) <= 0 then begin
            merged.(out) <- fresh.(i);
            merge (i + 1) j (out + 1)
          end
          else begin
            merged.(out) <- fields.(j);
            merge i (j + 1) (out + 1)
          end
        in
        merge 0 0 0;
        VRec { uid = 0; fields = merged }
  | _ -> raise (Error "row extension on a non-record value")

(** Overwrite the outermost slot for each named field, preserving the row shape. *)
let update record_ entries =
  match record_ with
  | VRec { fields; _ } ->
      let result = Array.copy fields in
      Array.iter
        (fun (sym, value) ->
          let index = field_index fields sym in
          result.(index) <- (Symbol.id sym, value)
        )
        entries;
      VRec { uid = 0; fields = result }
  | _ -> raise (Error "row update on a non-record value")

(** Peel the outermost slot with the given name, leaving inner shadowing slots intact. *)
let remove record_ sym =
  match record_ with
  | VRec { fields; _ } ->
      let index = field_index fields sym in
      let length = Array.length fields in
      let remaining = Array.make (length - 1) fields.(0) in
      Array.blit fields 0 remaining 0 index;
      Array.blit fields (index + 1) remaining index (length - index - 1);
      VRec { uid = 0; fields = remaining }
  | _ -> raise (Error "row removal on a non-record value")

let remove_fields record_ labels =
  match labels with
  | [] -> record_
  | [ label ] -> remove record_ label
  | _ -> (
      match record_ with
      | VRec { fields; _ } ->
          let length = Array.length fields and count = List.length labels in
          if count > length then raise (Error "record has too few fields to peel");
          let compare left right =
            String.compare (Symbol.text left) (Symbol.text right)
          in
          let remaining = Array.make (length - count) fields.(0) in
          let rec copy from out = function
            | [] -> Array.blit fields from remaining out (length - from)
            | label :: labels ->
                let index = max from (field_index fields label) in
                if index >= length || fst fields.(index) <> Symbol.id label then
                  raise
                    (Error
                       (Printf.sprintf "record has too few slots for '%s'"
                          (Symbol.text label)
                       )
                    );
                let kept = index - from in
                Array.blit fields from remaining out kept;
                copy (index + 1) (out + kept) labels
          in
          copy 0 0 (List.sort compare labels);
          VRec { uid = 0; fields = remaining }
      | _ -> raise (Error "row removal on a non-record value")
    )

let poly_matches sym = function
  | VPolyVar { sym = actual; depth = 0; _ } -> actual = Symbol.id sym
  | _ -> false

(** The caller has already failed the exact outer tag test, so a matching outer shadow is
    decremented and everything else passes through unchanged. *)
let peel sym value =
  match value with
  | VPolyVar { sym = actual; depth; payload; _ } when actual = Symbol.id sym && depth > 0
    ->
      VPolyVar { uid = 0; sym = actual; depth = depth - 1; payload }
  | _ -> value

(** Re-inject an outer shadow for the given label, or pass the value through unchanged. *)
let inject sym value =
  match value with
  | VPolyVar { sym = actual; depth; payload; _ } when actual = Symbol.id sym ->
      VPolyVar { uid = 0; sym = actual; depth = depth + 1; payload }
  | _ -> value

let literal = function
  | Core_ast.L_unit -> VUnit
  | Core_ast.L_bool value -> VBool value
  | Core_ast.L_int text -> (
      try VInt (int_of_string text)
      with Failure _ ->
        raise (Error (Printf.sprintf "integer literal out of range: %s" text))
    )
  | Core_ast.L_float text -> (
      try VFloat (float_of_string text)
      with Failure _ -> raise (Error (Printf.sprintf "invalid float literal: %s" text))
    )
  | Core_ast.L_string text -> VString text

(** Read the mutable identity of a compound node; scalar and leaf nodes report [0]. *)
let uid = function
  | VTuple { uid; _ } -> uid
  | VSet { uid; _ } -> uid
  | VMap { uid; _ } -> uid
  | VRec { uid; _ } -> uid
  | VVariant { uid; _ } -> uid
  | VPolyVar { uid; _ } -> uid
  | VAny { uid; _ } -> uid
  | _ -> 0

(** Install an identity on a compound node. Tests use this to prove that every operation
    returns a fresh [uid = 0] node instead of inheriting an assigned identity. *)
let set_uid value identity =
  match value with
  | VTuple node -> node.uid <- identity
  | VSet node -> node.uid <- identity
  | VMap node -> node.uid <- identity
  | VRec node -> node.uid <- identity
  | VVariant node -> node.uid <- identity
  | VPolyVar node -> node.uid <- identity
  | VAny node -> node.uid <- identity
  | _ -> ()

let show_float number =
  if Float.is_integer number && Float.abs number < 1e16 then Printf.sprintf "%.1f" number
  else string_of_float number

let rec show_payload buffer payload =
  match payload with
  | VUnit -> ()
  | payload ->
      Buffer.add_char buffer '(';
      show_into buffer payload;
      Buffer.add_char buffer ')'

and show_into buffer = function
  | VUnit -> Buffer.add_string buffer "()"
  | VBool flag -> Buffer.add_string buffer (if flag then "true" else "false")
  | VInt number -> Buffer.add_string buffer (string_of_int number)
  | VFloat number -> Buffer.add_string buffer (show_float number)
  | VString text -> Buffer.add_string buffer text
  | VTuple { elems; _ } ->
      Buffer.add_char buffer '(';
      Array.iteri
        (fun index elem ->
          if index > 0 then Buffer.add_string buffer ", ";
          show_into buffer elem
        )
        elems;
      Buffer.add_char buffer ')'
  | VArray elems ->
      Buffer.add_char buffer '[';
      Array.iteri
        (fun index elem ->
          if index > 0 then Buffer.add_string buffer ", ";
          show_into buffer elem
        )
        elems;
      Buffer.add_char buffer ']'
  | VRef _ -> Buffer.add_string buffer "<ref>"
  | VRec { fields; _ } ->
      Buffer.add_string buffer "#{";
      if Array.length fields > 0 then Buffer.add_char buffer ' ';
      Array.iteri
        (fun index (name, value) ->
          if index > 0 then Buffer.add_string buffer ", ";
          Buffer.add_string buffer (Symbol.name_of_id name);
          Buffer.add_string buffer " = ";
          show_into buffer value
        )
        fields;
      if Array.length fields > 0 then Buffer.add_char buffer ' ';
      Buffer.add_char buffer '}'
  | VVariant { tag; payload; _ } ->
      Buffer.add_string buffer (Symbol.name_of_id tag);
      show_payload buffer payload
  | VPolyVar { sym; payload; _ } ->
      Buffer.add_char buffer '`';
      Buffer.add_string buffer (Symbol.name_of_id sym);
      show_payload buffer payload
  | VFun1 _ | VFun2 _ | VFun3 _ | VFun4 _ | VFunN _ -> Buffer.add_string buffer "<fun>"
  | VSet { elems; _ } ->
      Buffer.add_string buffer "set[";
      List.iteri
        (fun index element ->
          if index > 0 then Buffer.add_string buffer ", ";
          show_into buffer element
        )
        elems;
      Buffer.add_string buffer "]"
  | VMap { entries; _ } ->
      Buffer.add_string buffer "map[";
      List.iteri
        (fun index (key, value) ->
          if index > 0 then Buffer.add_string buffer ", ";
          show_into buffer key;
          Buffer.add_string buffer " => ";
          show_into buffer value
        )
        entries;
      Buffer.add_string buffer "]"
  | VSelf _ -> Buffer.add_string buffer "<self>"
  | VMethod_stub _ -> Buffer.add_string buffer "<method>"
  | VDict _ -> Buffer.add_string buffer "<dict>"
  | VRowDict _ -> Buffer.add_string buffer "<rowdict>"
  | VProtoEntry (_, entry) -> show_into buffer entry
  | VOnce _ -> Buffer.add_string buffer "<once>"
  | VTypeRep rep -> Buffer.add_string buffer (TypeRep.show rep)
  | VAny _ -> Buffer.add_string buffer "<any>"
  | VNative _ -> Buffer.add_string buffer "<fun>"

let show value =
  let buffer = Buffer.create 32 in
  show_into buffer value;
  Buffer.contents buffer
