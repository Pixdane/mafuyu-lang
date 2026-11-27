(** Root migration across a world swap: type stamps are remapped, dictionaries are rebuilt
    so their stateless method stubs resolve in the new world, and persistent containers
    are traversed structurally. *)

let map_stamp mapping stamp =
  match Hashtbl.find_opt mapping stamp with
  | Some replacement -> replacement
  | None -> stamp

let rec typerep mapping representation =
  let con (con : Value.TypeRep.con) =
    Value.TypeRep.con ~stamp:(map_stamp mapping con.stamp) ~name:con.name
  in
  match Value.TypeRep.desc representation with
  | Value.TypeRep.RCon info -> con info
  | Value.TypeRep.RApp (function_, argument) ->
      Value.TypeRep.app (typerep mapping function_) (typerep mapping argument)
  | Value.TypeRep.RRowType fields ->
      Value.TypeRep.row_type
        (Array.map (fun (label, field) -> (label, typerep mapping field)) fields)
  | Value.TypeRep.RRowProto elements ->
      Value.TypeRep.row_proto (Array.map (typerep mapping) elements)

let contains_stamp stamps representation =
  let rec go representation =
    match Value.TypeRep.desc representation with
    | Value.TypeRep.RCon info -> Hashtbl.mem stamps info.stamp
    | Value.TypeRep.RApp (function_, argument) -> go function_ || go argument
    | Value.TypeRep.RRowType fields -> Array.exists (fun (_, field) -> go field) fields
    | Value.TypeRep.RRowProto elements -> Array.exists go elements
  in
  go representation

let value ?memo ?compare_values ?on_collision mapping world root =
  let memo : (int, Value.value) Hashtbl.t =
    match memo with Some memo -> memo | None -> Hashtbl.create 32
  in
  let rebuild_set ord elems =
    match compare_values with
    | None -> Value.set ord elems
    | Some cmp ->
        let sorted = List.sort (cmp ord) elems in
        let rec check = function
          | [] | [ _ ] -> ()
          | left :: (right :: _ as rest) ->
              if cmp ord left right = 0 then Option.iter (fun f -> f ()) on_collision
              else check rest
        in
        check sorted;
        Value.set ord sorted
  in
  let rebuild_map ord entries =
    match compare_values with
    | None -> Value.map ord entries
    | Some cmp ->
        let sorted = List.sort (fun (k1, _) (k2, _) -> cmp ord k1 k2) entries in
        let rec check = function
          | [] | [ _ ] -> ()
          | (left, _) :: ((right, _) :: _ as rest) ->
              if cmp ord left right = 0 then Option.iter (fun f -> f ()) on_collision
              else check rest
        in
        check sorted;
        Value.map ord sorted
  in
  let remember old fresh =
    let identity = Value.uid old in
    let identity = if identity = 0 then World.fresh_safepoint_id () else identity in
    Value.set_uid old identity;
    Hashtbl.replace memo identity fresh;
    fresh
  in
  let rec go ?self value =
    let value = Value.force_lazy value in
    let existing =
      match Value.uid value with 0 -> None | identity -> Hashtbl.find_opt memo identity
    in
    match existing with
    | Some migrated -> migrated
    | None -> (
        match value with
        | Value.VMethod_stub stub ->
            Value.VMethod_stub
              {
                slot = stub.slot;
                captures = Array.map (go ?self) stub.captures;
                globals = world.World.globals;
              }
        | Value.VDict { supers; methods } ->
            let new_self = ref Value.VUnit in
            let methods = Array.map (go ~self:new_self) methods in
            let dict = Value.dict_with supers methods in
            new_self := dict;
            dict
        | Value.VSet { ord; elems; _ } ->
            let ord = go ord in
            let elems = List.map go elems in
            remember value (rebuild_set ord elems)
        | Value.VMap { ord; entries; _ } ->
            let ord = go ord in
            let entries = List.map (fun (key, value) -> (go key, go value)) entries in
            remember value (rebuild_map ord entries)
        | Value.VTuple { elems; _ } -> remember value (Value.tuple (Array.map go elems))
        | Value.VArray elems -> Value.VArray (Array.map go elems)
        | Value.VRec { fields; _ } ->
            remember value
              (Value.VRec
                 {
                   uid = 0;
                   fields = Array.map (fun (name, value) -> (name, go value)) fields;
                 }
              )
        | Value.VVariant { tag; payload; _ } ->
            remember value (Value.variant tag (go payload))
        | Value.VPolyVar { sym; depth; payload; _ } ->
            remember value (Value.VPolyVar { uid = 0; sym; depth; payload = go payload })
        | Value.VAny { rep; dicts; payload; _ } ->
            let dicts =
              Array.map
                (fun (slot, dict) ->
                  let dict = go dict in
                  let slot =
                    match dict with
                    | Value.VProtoEntry (new_rep, _) -> Value.TypeRep.id new_rep
                    | _ -> slot
                  in
                  (slot, dict)
                )
                dicts
            in
            Array.sort (fun (left, _) (right, _) -> Int.compare left right) dicts;
            remember value (Value.any (typerep mapping rep) dicts (go payload))
        | Value.VRef cell -> Value.VRef (ref (go !cell))
        | Value.VRowDict entries ->
            Value.VRowDict (Array.map (fun (name, value) -> (name, go value)) entries)
        | Value.VProtoEntry (rep, value) ->
            Value.VProtoEntry (typerep mapping rep, go value)
        | Value.VTypeRep rep -> Value.VTypeRep (typerep mapping rep)
        | Value.VSelf cell -> (
            match self with
            | Some new_self -> Value.VSelf new_self
            | None -> Value.VSelf cell
          )
        | ( Value.VUnit | Value.VBool _ | Value.VInt _ | Value.VFloat _ | Value.VString _
          | Value.VFun1 _ | Value.VFun2 _ | Value.VFun3 _ | Value.VFun4 _ | Value.VFunN _
          | Value.VNative _ | Value.VOnce _ ) as other ->
            other
      )
  in
  go root
