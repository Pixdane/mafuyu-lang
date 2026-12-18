(* Layer 4 §4: editor-agnostic JSON-RPC 2.0 session protocol.

   Implements all nine methods / notifications:
     kernel/evalDef, kernel/reloadModule, kernel/restartEntry,
     kernel/evalExpr, kernel/inspectState, kernel/resetState,
     kernel/setTrace, kernel/suspended (S -> C), kernel/invokeRestart.

   Both a programmatic [handle_request : t -> string -> string] entry point
   (for tests) and a stdio framing loop ([serve_stdio]) are provided. *)

open Json_codec

type t = {
  kernel : Live_kernel.t;
  mutable notify : (string -> unit) option;
}

let suspension_notification_json (v : Restart_mgr.view) : Json_codec.t =
  let frame (fi : Sym_cell.frame_info) =
    Object
      [
        ("sym", String (Symbol.qualified fi.Sym_cell.fi_sym));
        ("pc", int fi.Sym_cell.fi_pc);
        ("span", String (Sym_cell.format_span fi.Sym_cell.fi_span));
      ]
  in
  let restart (rd : Restart_mgr.restart_desc) =
    Object
      ([
         ("id", String rd.Restart_mgr.id);
         ("kind", String (Restart_mgr.kind_string rd.Restart_mgr.kind));
         ("enabled", Bool rd.Restart_mgr.enabled);
       ]
      @
      match rd.Restart_mgr.expected_type with
      | Some ty -> [ ("expectedType", String ty) ]
      | None -> [])
  in
  Object
    [
      ("jsonrpc", String "2.0");
      ("method", String "kernel/suspended");
      ( "params",
        Object
          [
            ("suspensionId", int v.Restart_mgr.suspension_id);
            ("birthEpoch", int v.Restart_mgr.birth_epoch);
            ("schemaEpoch", int v.Restart_mgr.schema_epoch);
            ("reason", String v.Restart_mgr.reason);
            ("stack", Array (List.map frame v.Restart_mgr.stack));
            ("restarts", Array (List.map restart v.Restart_mgr.restarts));
          ] );
    ]

let notification_wire_string (v : Restart_mgr.view) : string =
  Json_codec.to_string (suspension_notification_json v)

let emit_notification (p : t) (line : string) : unit =
  match p.notify with Some f -> f line | None -> ()

let create ?(notify : (string -> unit) option) (kernel : Live_kernel.t) : t =
  let p = { kernel; notify } in
  Live_kernel.set_suspended_handler kernel
    (Some (fun v -> emit_notification p (notification_wire_string v)));
  p

(* ------------------------------------------------------------------ *)
(* JSON encoding helpers                                               *)
(* ------------------------------------------------------------------ *)

let diagnostic_json (d : Diagnostic.t) : Json_codec.t =
  Object
    [
      ("stage", String (Diagnostic.stage_name d.Diagnostic.stage));
      ("span", String (Sym_cell.format_span d.Diagnostic.span));
      ("message", String d.Diagnostic.message);
    ]

let update_result_json (r : Live_kernel.update_result) : Json_codec.t =
  Object
    [
      ("committed", Bool r.Live_kernel.committed);
      ("updated", Array (List.map (fun s -> String s) r.Live_kernel.updated));
      ("stale", Array (List.map diagnostic_json r.Live_kernel.stale));
      ("errors", Array (List.map diagnostic_json r.Live_kernel.errors));
      ("schemaEpoch", int r.Live_kernel.schema_epoch);
    ]

let slots_json (views : State_store.slot_view list) : Json_codec.t =
  Array
    (List.map
       (fun (sv : State_store.slot_view) ->
         Object
           [
             ("stateSym", String sv.State_store.state_sym);
             ("stateName", String sv.State_store.state_name);
             ( "modulePath",
               Array (List.map (fun s -> String s) sv.State_store.module_path) );
             ("typeRepr", String sv.State_store.type_repr);
             ("valueRepr", String sv.State_store.value_repr);
             ("contractHash", String sv.State_store.contract_hash);
             ("schemaEpoch", int sv.State_store.schema_epoch);
           ])
       views)

(* ------------------------------------------------------------------ *)
(* JSON-RPC envelope                                                   *)
(* ------------------------------------------------------------------ *)

let response_ok id result =
  Object
    [ ("jsonrpc", String "2.0"); ("id", id); ("result", result) ]

let response_error ?data id code message =
  let error_members =
    [ ("code", int code); ("message", String message) ]
    @ match data with Some d -> [ ("data", d) ] | None -> []
  in
  Object
    [
      ("jsonrpc", String "2.0");
      ("id", id);
      ("error", Object error_members);
    ]

let invalid_params message = Error (-32602, message, None)
let app_error message = Error (-32000, message, None)

let params_object = function
  | Object members -> Ok members
  | Null -> Ok []
  | _ -> invalid_params "params must be an object"

let member key members = List.assoc_opt key members

let req_string members key =
  match member key members with
  | Some (String s) -> Ok s
  | Some _ -> invalid_params ("missing or invalid string parameter '" ^ key ^ "'")
  | None -> invalid_params ("missing required parameter '" ^ key ^ "'")

let opt_string members key =
  match member key members with
  | None | Some Null -> Ok None
  | Some (String s) -> Ok (Some s)
  | Some _ -> invalid_params ("invalid string parameter '" ^ key ^ "'")

let string_array_of_json key = function
  | Array xs ->
      let rec go acc = function
        | [] -> Ok (List.rev acc)
        | String s :: rest -> go (s :: acc) rest
        | _ :: _ -> invalid_params ("parameter '" ^ key ^ "' must be an array of strings")
      in
      go [] xs
  | _ -> invalid_params ("parameter '" ^ key ^ "' must be an array of strings")

let req_string_array members key =
  match member key members with
  | None -> invalid_params ("missing required parameter '" ^ key ^ "'")
  | Some v -> string_array_of_json key v

let opt_string_array members key =
  match member key members with
  | None | Some Null -> Ok None
  | Some v -> (
      match string_array_of_json key v with
      | Ok xs -> Ok (Some xs)
      | Error _ as e -> e)

let req_bool members key =
  match member key members with
  | Some (Bool b) -> Ok b
  | Some _ -> invalid_params ("missing or invalid boolean parameter '" ^ key ^ "'")
  | None -> invalid_params ("missing required parameter '" ^ key ^ "'")

let req_int members key =
  match member key members with
  | Some v -> (
      match as_int v with
      | Some n -> Ok n
      | None -> invalid_params ("parameter '" ^ key ^ "' must be an integer"))
  | None -> invalid_params ("missing required parameter '" ^ key ^ "'")

let ( let* ) r f = match r with Ok v -> f v | Error e -> Error e

(* ------------------------------------------------------------------ *)
(* Method dispatch                                                     *)
(* ------------------------------------------------------------------ *)

type rpc_error = int * string * Json_codec.t option

let dispatch_method (p : t) (method_name : string) (params : Json_codec.t) :
    (Json_codec.t, rpc_error) result =
  let k = p.kernel in
  match method_name with
  | "kernel/evalDef" ->
      let* members = params_object params in
      let* file = req_string members "file" in
      let* def_name = req_string members "defName" in
      let* source = req_string members "source" in
      let r = Live_kernel.eval_def k ~file ~def_name ~source in
      Ok (update_result_json r)
  | "kernel/reloadModule" ->
      let* members = params_object params in
      let* file = req_string members "file" in
      let* source = req_string members "source" in
      let r = Live_kernel.reload_module k ~file ~source in
      Ok (update_result_json r)
  | "kernel/restartEntry" ->
      let* members = params_object params in
      let* file = req_string members "file" in
      let* args = opt_string_array members "args" in
      let args_list = Option.value args ~default:[] in
      (match Live_kernel.restart_entry k ~file ~args:args_list () with
      | Live_kernel.Entry_completed _ ->
          Ok
            (Object
               [
                 ("started", Bool true);
                 ("suspended", Bool false);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Live_kernel.Entry_suspended record ->
          Ok
            (Object
               [
                 ("started", Bool true);
                 ("suspended", Bool true);
                 ("suspensionId", int record.Restart_mgr.r_id);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Live_kernel.Entry_error diags ->
          let msg =
            match diags with
            | d :: _ -> d.Diagnostic.message
            | [] -> "entry failed"
          in
          Error (-32000, msg, Some (Array (List.map diagnostic_json diags))))
  | "kernel/evalExpr" ->
      let* members = params_object params in
      let* module_path = req_string_array members "modulePath" in
      let* expr_source = req_string members "exprSource" in
      (match Live_kernel.eval_expr k ~module_path ~expr_source with
      | Live_kernel.Expr_value { value_repr; type_repr } ->
          Ok
            (Object
               [ ("valueRepr", String value_repr); ("typeRepr", String type_repr) ])
      | Live_kernel.Expr_suspended record ->
          Ok
            (Object
               [
                 ( "valueRepr",
                   String
                     (Printf.sprintf "<suspended:%d>" record.Restart_mgr.r_id) );
                 ("typeRepr", String "");
               ])
      | Live_kernel.Expr_error d ->
          Error (-32000, d.Diagnostic.message, Some (diagnostic_json d)))
  | "kernel/inspectState" ->
      let* members = params_object params in
      let* module_path = opt_string_array members "modulePath" in
      let* state_name = opt_string members "stateName" in
      let views = Live_kernel.inspect_state k ?module_path ?state_name () in
      Ok
        (Object
           [
             ("states", slots_json views);
             ("schemaEpoch", int (Live_kernel.current_epoch ()));
           ])
  | "kernel/resetState" ->
      let* members = params_object params in
      let* state_sym = req_string members "stateSym" in
      (match Live_kernel.reset_state_by_name k state_sym with
      | Ok (sym, value) ->
          let value_repr =
            match State_store.find_slot k.Live_kernel.store sym with
            | Some slot ->
                Live_kernel.render_value k value slot.State_store.slot_type
            | None -> State_store.generic_value_repr value
          in
          Ok
            (Object
               [
                 ("stateSym", String (Symbol.qualified sym));
                 ("stateName", String sym.Symbol.orig_name);
                 ("valueRepr", String value_repr);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Error d -> Error (-32000, d.Diagnostic.message, Some (diagnostic_json d)))
  | "kernel/setTrace" ->
      let* members = params_object params in
      let* target_sym = req_string members "targetSym" in
      let* enabled = req_bool members "enabled" in
      (match Live_kernel.set_trace_by_name k target_sym enabled with
      | Ok sym ->
          Ok
            (Object
               [
                 ("targetSym", String (Symbol.qualified sym));
                 ("enabled", Bool enabled);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Error d -> Error (-32000, d.Diagnostic.message, Some (diagnostic_json d)))
  | "kernel/suspended" ->
      invalid_params "kernel/suspended is a server-to-client notification"
  | "kernel/invokeRestart" ->
      let* members = params_object params in
      let* suspension_id = req_int members "suspensionId" in
      let* restart_id = req_string members "restartId" in
      let* arg_expr = opt_string members "argExpr" in
      (match
         Live_kernel.invoke_restart k ~suspension_id ~restart_id ?arg_expr ()
       with
      | Live_kernel.Restart_done _ ->
          Ok
            (Object
               [
                 ("ok", Bool true);
                 ("suspended", Bool false);
                 ("suspensionId", int suspension_id);
                 ("restartId", String restart_id);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Live_kernel.Restart_aborted ->
          Ok
            (Object
               [
                 ("ok", Bool true);
                 ("aborted", Bool true);
                 ("suspended", Bool false);
                 ("suspensionId", int suspension_id);
                 ("restartId", String restart_id);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Live_kernel.Restart_suspended record ->
          Ok
            (Object
               [
                 ("ok", Bool true);
                 ("suspended", Bool true);
                 ("suspensionId", int record.Restart_mgr.r_id);
                 ("restartId", String restart_id);
                 ("schemaEpoch", int (Live_kernel.current_epoch ()));
               ])
      | Live_kernel.Restart_failed d ->
          Error (-32000, d.Diagnostic.message, Some (diagnostic_json d))
      | Live_kernel.Restart_rejected msg -> app_error msg)
  | _ -> Error (-32601, "Method not found: " ^ method_name, None)

(* ------------------------------------------------------------------ *)
(* Request handling                                                    *)
(* ------------------------------------------------------------------ *)

let handle_request (p : t) (input : string) : string =
  match Json_codec.parse input with
  | Error msg -> Json_codec.to_string (response_error Null (-32700) msg)
  | Ok (Object members) ->
      let id = Option.value (member "id" members) ~default:Null in
      let has_id = Option.is_some (member "id" members) in
      let jsonrpc_ok =
        match member "jsonrpc" members with
        | Some (String "2.0") -> true
        | _ -> false
      in
      let method_name =
        match member "method" members with
        | Some (String s) -> Some s
        | _ -> None
      in
      let result =
        if not jsonrpc_ok then Error (-32600, "Invalid Request: jsonrpc must be \"2.0\"", None)
        else
          match method_name with
          | None -> Error (-32600, "Invalid Request: missing method", None)
          | Some method_name ->
              let params =
                Option.value (member "params" members) ~default:(Object [])
              in
              (try dispatch_method p method_name params with exn ->
                 Error
                   ( -32603,
                     "Internal error: " ^ Printexc.to_string exn,
                     None ))
      in
      if has_id then
        match result with
        | Ok result_value ->
            Json_codec.to_string (response_ok id result_value)
        | Error (code, message, data) ->
            Json_codec.to_string (response_error ?data id code message)
      else ""
  | Ok (Array _) ->
      Json_codec.to_string
        (response_error Null (-32600)
           "Invalid Request: batch processing is not required by the kernel protocol")
  | Ok _ ->
      Json_codec.to_string
        (response_error Null (-32600) "Invalid Request: expected a JSON object")

(* ------------------------------------------------------------------ *)
(* stdio server loop                                                   *)
(* ------------------------------------------------------------------ *)

let starts_with ~prefix s =
  let lp = String.length prefix in
  String.length s >= lp && String.sub s 0 lp = prefix

let ltrim s = String.trim s

let parse_content_length line =
  let line = ltrim line in
  let prefix = "Content-Length:" in
  if starts_with ~prefix line then
    let rest = String.sub line (String.length prefix) (String.length line - String.length prefix) in
    int_of_string_opt (String.trim rest)
  else None

let serve_stdio ?(in_channel = stdin) ?(out_channel = stdout) (p : t) : unit =
  let old_notify = p.notify in
  let write_line s =
    output_string out_channel s;
    output_char out_channel '\n';
    flush out_channel
  in
  p.notify <- Some write_line;
  let write_framed s =
    Printf.fprintf out_channel "Content-Length: %d\r\n\r\n%s" (String.length s) s;
    flush out_channel
  in
  let rec loop () =
    match input_line in_channel with
    | exception End_of_file -> ()
    | line ->
        if String.trim line = "" then loop ()
        else (
          match parse_content_length line with
          | Some len ->
              (* consume remaining headers up to the blank line *)
              let rec consume_headers () =
                match input_line in_channel with
                | exception End_of_file -> ()
                | h when String.trim h = "" -> ()
                | _ -> consume_headers ()
              in
              consume_headers ();
              let body = really_input_string in_channel len in
              let response = handle_request p body in
              if String.length response > 0 then write_framed response;
              loop ()
          | None ->
              let response = handle_request p line in
              if String.length response > 0 then write_line response;
              loop ())
  in
  Fun.protect ~finally:(fun () -> p.notify <- old_notify) loop
