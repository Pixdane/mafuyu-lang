(* Layer 4 interactive REPL backed by the Live Kernel.

   This module is intentionally independent of the front-end/elaborator:
   [run] receives an already-constructed [Live_kernel.t] together with a
   line reader and an output writer, so it can be driven by an interactive
   terminal, a pipe, or a test harness without pulling Layer 1-2 into
   [mafuyu_rpc]. *)

let repl_file = "<repl>"

let write_line write s =
  write s;
  write "\n"

let format_diag (d : Diagnostic.t) = Format.asprintf "%a" Diagnostic.pp d

let format_span (sp : Span.t) = Format.asprintf "%a" Span.pp sp

let starts_with ~prefix s =
  let lp = String.length prefix in
  String.length s >= lp && String.sub s 0 lp = prefix

let ends_with ~suffix s =
  let ls = String.length suffix in
  String.length s >= ls
  && String.sub s (String.length s - ls) ls = suffix

let split_first s =
  let s = String.trim s in
  let n = String.length s in
  let rec find i =
    if i >= n then n
    else match s.[i] with ' ' | '\t' -> i | _ -> find (i + 1)
  in
  let i = find 0 in
  if i >= n then (s, "")
  else (String.sub s 0 i, String.trim (String.sub s (i + 1) (n - i - 1)))

let unquote s =
  let s = String.trim s in
  let n = String.length s in
  if n >= 2 && s.[0] = '"' && s.[n - 1] = '"' then
    String.sub s 1 (n - 2)
  else s

let valid_restarts_text = "restart syntax: :restart <susp-id> <retry|supply <expr>|abort>"

let format_restart (i : int) (rd : Restart_mgr.restart_desc) : string =
  let expected =
    match rd.Restart_mgr.expected_type with
    | Some ty when String.length ty > 0 -> " expected=" ^ ty
    | _ -> ""
  in
  Printf.sprintf "  [%d] %s (%s)%s" i rd.Restart_mgr.id
    (if rd.Restart_mgr.enabled then "enabled" else "disabled")
    expected

let frame_text (fr : Sym_cell.frame_info) : string =
  Printf.sprintf "    at %s (%s)" (Symbol.qualified fr.Sym_cell.fi_sym)
    (format_span fr.Sym_cell.fi_span)

let suspension_report (k : Live_kernel.t) (record : Restart_mgr.record) :
    string =
  let view = Live_kernel.suspension_view k record in
  let buf = Buffer.create 256 in
  let line s =
    Buffer.add_string buf s;
    Buffer.add_char buf '\n'
  in
  let where =
    match view.Restart_mgr.stack with
    | top :: _ -> format_span top.Sym_cell.fi_span
    | [] -> "<unknown location>"
  in
  line
    (Printf.sprintf "Suspended #%d (%s) at %s"
       view.Restart_mgr.suspension_id view.Restart_mgr.reason where);
  if String.length view.Restart_mgr.detail > 0 then
    line ("  message: " ^ view.Restart_mgr.detail);
  line
    (Printf.sprintf "  birthEpoch=%d schemaEpoch=%d"
       view.Restart_mgr.birth_epoch view.Restart_mgr.schema_epoch);
  (match view.Restart_mgr.stack with
  | [] -> ()
  | frames ->
      line "  stack:";
      List.iter (fun fr -> line (frame_text fr)) frames);
  line "  restarts:";
  List.iteri
    (fun i rd -> line (format_restart (i + 1) rd))
    view.Restart_mgr.restarts;
  line
    (Printf.sprintf
       "  use :restart %d retry | supply <expr> | abort to resume"
       view.Restart_mgr.suspension_id);
  Buffer.contents buf

let active_suspensions (k : Live_kernel.t) : Restart_mgr.record list =
  Restart_mgr.active_suspensions k.Live_kernel.restarts
  |> List.sort (fun a b -> Int.compare a.Restart_mgr.r_id b.Restart_mgr.r_id)

let report_update (write : string -> unit) (r : Live_kernel.update_result) :
    unit =
  if r.Live_kernel.committed then
    let updated =
      match r.Live_kernel.updated with
      | [] -> "(no changes)"
      | names -> String.concat ", " names
    in
    write_line write
      (Printf.sprintf "committed: updated %s (schemaEpoch=%d)" updated
         r.Live_kernel.schema_epoch)
  else begin
    write_line write "rejected:";
    List.iter
      (fun (d : Diagnostic.t) -> write_line write ("  " ^ format_diag d))
      r.Live_kernel.errors
  end;
  List.iter
    (fun (d : Diagnostic.t) -> write_line write ("warning: " ^ format_diag d))
    r.Live_kernel.stale

let help_text =
  String.concat "\n"
    [
      ":help                         Show this help";
      ":quit, :q                     Exit the REPL";
      ":reload <file>                Reload a module file in the live kernel";
      ":state                        List #[state] slots";
      ":reset <name>                 Reset a #[state] slot to its initial value";
      ":restarts                     List active suspensions and restarts";
      ":restart <susp-id> <action>   retry | supply <expr> | abort";
      ":trace <on|off> <sym>         Toggle tracing for a definition";
    ]

(* ------------------------------------------------------------------ *)
(* Input classification                                                *)
(* ------------------------------------------------------------------ *)

let is_ident_start = function
  | 'a' .. 'z' | 'A' .. 'Z' | '_' -> true
  | _ -> false

let is_ident_cont = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
  | _ -> false

let strip_let_prefix s =
  let t = String.trim s in
  if starts_with ~prefix:"let rec " t then
    (String.trim (String.sub t 8 (String.length t - 8)), true)
  else if starts_with ~prefix:"let " t then
    (String.trim (String.sub t 4 (String.length t - 4)), true)
  else (t, false)

(* Find a top-level [=] that is not part of an operator such as [:=],
   [+=], [==], [<=] or [=>].  Strings and nested delimiter groups are
   skipped so record literals and block expressions do not look like
   definitions. *)
let top_level_equals (s : string) : int option =
  let n = String.length s in
  let depth = ref 0 in
  let result = ref None in
  let i = ref 0 in
  let skip_string quote =
    incr i;
    let closed = ref false in
    while !i < n && not !closed do
      let c = s.[!i] in
      if c = '\\' then i := !i + 2
      else if c = quote then (closed := true; incr i)
      else if c = '\n' then incr i
      else incr i
    done
  in
  let is_op_char = function
    | '=' | '<' | '>' | '!' | '+' | '-' | '*' | '/' | ':' | '&' | '|' | '%' | '^'
    | '~' ->
        true
    | _ -> false
  in
  while !i < n && !result = None do
    let c = s.[!i] in
    if c = '"' then skip_string '"'
    else if c = '\'' && (!i = 0 || not (is_ident_cont s.[!i - 1])) then
      skip_string '\''
    else if c = '/' && !i + 1 < n && s.[!i + 1] = '/' then i := n
    else begin
      (match c with
      | '(' | '[' | '{' -> incr depth
      | ')' | ']' | '}' -> if !depth > 0 then decr depth
      | _ -> ());
      if c = '=' && !depth = 0 then begin
        let prev_op = !i > 0 && is_op_char s.[!i - 1] in
        let next_bad =
          !i + 1 < n && (s.[!i + 1] = '=' || s.[!i + 1] = '>')
        in
        if (not prev_op) && not next_bad then result := Some !i
      end;
      incr i
    end
  done;
  !result

let extract_def_name (lhs : string) : string option =
  let s = String.trim lhs in
  let n = String.length s in
  if n = 0 then None
  else if s.[0] = '(' then
    match String.index_opt s ')' with
    | Some j when j > 1 -> Some (String.trim (String.sub s 1 (j - 1)))
    | _ -> None
  else if not (is_ident_start s.[0]) then None
  else
    let read_ident i =
      let rec go k = if k < n && is_ident_cont s.[k] then go (k + 1) else k in
      go i
    in
    let rec segments i last =
      let j = read_ident i in
      if j = i then last
      else
        let last =
          if last = "" then String.sub s i (j - i)
          else last ^ "." ^ String.sub s i (j - i)
        in
        if j < n && s.[j] = '.' then
          let k = j + 1 in
          if k < n && is_ident_start s.[k] then segments k last else last
        else last
    in
    let full = segments 0 "" in
    if full = "" then None
    else
      let name =
        match String.rindex_opt full '.' with
        | Some k -> String.sub full (k + 1) (String.length full - k - 1)
        | None -> full
      in
      if
        List.mem name
          [ "if"; "then"; "else"; "match"; "handle"; "forall"; "let" ]
      then None
      else Some name

let definition_of_line (line : string) : (string * string) option =
  let t = String.trim line in
  if t = "" then None
  else
    let body, had_let = strip_let_prefix t in
    if String.length body = 0 then None
    else
      match top_level_equals body with
      | None -> None
      | Some idx ->
          let lhs = String.sub body 0 idx in
          let rhs = String.sub body (idx + 1) (String.length body - idx - 1) in
          if String.length (String.trim rhs) = 0 then None
          else if String.contains lhs ';' then None
          else if had_let && String.contains lhs ',' then None
          else (
            match extract_def_name lhs with
            | Some name -> Some (name, body)
            | None -> None)

(* ------------------------------------------------------------------ *)
(* Meta commands                                                       *)
(* ------------------------------------------------------------------ *)

let meta_help write =
  List.iter (write_line write) (String.split_on_char '\n' help_text)

let meta_state k write =
  let views = Live_kernel.inspect_state k () in
  match views with
  | [] -> write_line write "No #[state] slots."
  | views ->
      List.iter
        (fun (sv : State_store.slot_view) ->
          let contract = sv.State_store.contract_hash in
          let contract =
            if String.length contract > 12 then String.sub contract 0 12 ^ "…"
            else contract
          in
          write_line write
            (Printf.sprintf "  %s : %s = %s  [contract %s, epoch %d]"
               sv.State_store.state_sym sv.State_store.type_repr
               sv.State_store.value_repr contract sv.State_store.schema_epoch))
        views

let meta_reset k arg write =
  let name = unquote arg in
  if name = "" then write_line write "usage: :reset <name>"
  else
    match Live_kernel.reset_state_by_name k name with
    | Error d -> write_line write (format_diag d)
    | Ok (sym, value) ->
        let rendered =
          match State_store.find_slot k.Live_kernel.store sym with
          | Some slot -> Live_kernel.render_value k value slot.State_store.slot_type
          | None -> Live_kernel.render_value k value None
        in
        write_line write
          (Printf.sprintf "reset %s = %s" (Symbol.qualified sym) rendered)

let meta_restarts k write =
  match active_suspensions k with
  | [] -> write_line write "No active suspensions."
  | records ->
      List.iter
        (fun record -> write (suspension_report k record))
        records

let meta_restart k arg write =
  let id_str, rest = split_first arg in
  let action, action_arg = split_first rest in
  match int_of_string_opt id_str with
  | None -> write_line write valid_restarts_text
  | Some suspension_id ->
      let restart_from_index idx =
        match List.find_opt (fun r -> r.Restart_mgr.r_id = suspension_id) (active_suspensions k) with
        | None -> None
        | Some record -> (
            let view = Live_kernel.suspension_view k record in
            let descs = view.Restart_mgr.restarts in
            match List.nth_opt descs (idx - 1) with
            | None -> None
            | Some rd -> (
                match rd.Restart_mgr.kind with
                | Restart_mgr.RetryDef -> Some ("RetryDef", None)
                | Restart_mgr.AbortTask -> Some ("AbortTask", None)
                | Restart_mgr.SupplyValue ->
                    Some
                      ( "SupplyValue",
                        if String.length (String.trim action_arg) = 0 then None
                        else Some (String.trim action_arg) )))
      in
      let request =
        match String.lowercase_ascii action with
        | "retry" | "retrydef" | "retry_def" -> Some ("RetryDef", None)
        | "abort" | "aborttask" | "abort_task" -> Some ("AbortTask", None)
        | "supply" | "supplyvalue" | "supply_value" ->
            let value = String.trim action_arg in
            if value = "" then None else Some ("SupplyValue", Some value)
        | _ -> (
            match int_of_string_opt action with
            | Some idx -> restart_from_index idx
            | None -> None)
      in
      (match request with
      | None -> write_line write valid_restarts_text
      | Some (restart_id, arg_expr) -> (
          let outcome =
            match arg_expr with
            | None ->
                Live_kernel.invoke_restart k ~suspension_id ~restart_id ()
            | Some expr ->
                Live_kernel.invoke_restart k ~suspension_id ~restart_id
                  ~arg_expr:expr ()
          in
          match outcome with
          | Live_kernel.Restart_done value ->
              write_line write
                (Printf.sprintf "resumed #%d -> %s" suspension_id
                   (Live_kernel.render_value k value None))
          | Live_kernel.Restart_aborted ->
              write_line write
                (Printf.sprintf "aborted #%d" suspension_id)
          | Live_kernel.Restart_suspended record ->
              write (suspension_report k record)
          | Live_kernel.Restart_failed d ->
              write_line write ("restart failed: " ^ format_diag d)
          | Live_kernel.Restart_rejected msg ->
              write_line write ("restart rejected: " ^ msg)))

let meta_trace k arg write =
  let mode, sym_name = split_first arg in
  let sym_name = String.trim sym_name in
  let enabled =
    match String.lowercase_ascii mode with
    | "on" | "true" | "1" -> Some true
    | "off" | "false" | "0" -> Some false
    | _ -> None
  in
  match (enabled, sym_name) with
  | Some enabled, sym when sym <> "" -> (
      match Live_kernel.set_trace_by_name k sym enabled with
      | Ok target ->
          write_line write
            (Printf.sprintf "trace %s %s"
               (if enabled then "on" else "off")
               (Symbol.qualified target))
      | Error d -> write_line write (format_diag d))
  | _ -> write_line write "usage: :trace <on|off> <symbol>"

let meta_reload k arg write =
  let file = unquote arg in
  if file = "" then write_line write "usage: :reload <file>"
  else
    match
      In_channel.with_open_bin file In_channel.input_all
    with
    | exception Sys_error msg -> write_line write ("reload failed: " ^ msg)
    | source ->
        let result = Live_kernel.reload_module k ~file ~source in
        report_update write result

let meta_command k cmd arg write =
  match String.lowercase_ascii cmd with
  | ":help" | ":h" | ":?" -> meta_help write
  | ":state" -> meta_state k write
  | ":reset" -> meta_reset k arg write
  | ":restarts" -> meta_restarts k write
  | ":restart" -> meta_restart k arg write
  | ":trace" -> meta_trace k arg write
  | ":reload" -> meta_reload k arg write
  | other ->
      write_line write
        (Printf.sprintf "unknown command %s (type :help for commands)" other)

(* ------------------------------------------------------------------ *)
(* Evaluation                                                          *)
(* ------------------------------------------------------------------ *)

let eval_def k line name source write =
  ignore line;
  let result = Live_kernel.eval_def k ~file:repl_file ~def_name:name ~source in
  if result.Live_kernel.committed then begin
    let updated =
      match result.Live_kernel.updated with
      | [] -> name
      | names -> String.concat ", " names
    in
    write_line write
      (Printf.sprintf "defined %s (updated %s, schemaEpoch=%d)" name updated
         result.Live_kernel.schema_epoch);
    List.iter
      (fun (d : Diagnostic.t) -> write_line write ("warning: " ^ format_diag d))
      result.Live_kernel.stale
  end
  else begin
    write_line write "definition rejected:";
    List.iter
      (fun (d : Diagnostic.t) -> write_line write ("  " ^ format_diag d))
      result.Live_kernel.errors
  end

let eval_expr k ~module_path line write =
  match Live_kernel.eval_expr k ~module_path ~expr_source:line with
  | Live_kernel.Expr_value { value_repr; type_repr } ->
      if String.length type_repr > 0 then
        write_line write
          (Printf.sprintf "- : %s = %s" type_repr value_repr)
      else write_line write (Printf.sprintf "- = %s" value_repr)
  | Live_kernel.Expr_suspended record ->
      write (suspension_report k record)
  | Live_kernel.Expr_error d -> write_line write (format_diag d)

(* ------------------------------------------------------------------ *)
(* Input continuation and main loop                                    *)
(* ------------------------------------------------------------------ *)

let delimiter_balance (s : string) : int =
  let n = String.length s in
  let depth = ref 0 in
  let i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if c = '"' then begin
      incr i;
      while !i < n && s.[!i] <> '"' do
        if s.[!i] = '\\' then i := !i + 2 else incr i
      done;
      if !i < n then incr i
    end
    else if c = '/' && !i + 1 < n && s.[!i + 1] = '/' then
      while !i < n && s.[!i] <> '\n' do
        incr i
      done
    else begin
      (match c with
      | '(' | '[' | '{' -> incr depth
      | ')' | ']' | '}' -> if !depth > 0 then decr depth
      | _ -> ());
      incr i
    end
  done;
  !depth

let looks_like_signature (s : string) : bool =
  let t = String.trim s in
  if t = "" || starts_with ~prefix:":" t then false
  else if top_level_equals t <> None then false
  else
    match String.index_opt t ':' with
    | None -> false
    | Some idx ->
        let lhs = String.trim (String.sub t 0 idx) in
        lhs <> ""
        && is_ident_start lhs.[0]
        && not (String.contains lhs ' ')
        && not (String.contains lhs '(')

let needs_continuation (acc : string) : bool =
  let t = String.trim acc in
  if t = "" then false
  else if delimiter_balance acc > 0 then true
  else if looks_like_signature t then true
  else if
    ends_with ~suffix:"=" t || ends_with ~suffix:"->" t
    || ends_with ~suffix:"~>" t || ends_with ~suffix:"then" t
    || ends_with ~suffix:"else" t
  then true
  else false

let trace_event_text (sym : Symbol.t) (ev : Sym_cell.trace_event) : string =
  let name = Symbol.qualified sym in
  match ev with
  | Sym_cell.Trace_call args ->
      Printf.sprintf "trace %s: call (%d arg%s)" name (Array.length args)
        (if Array.length args = 1 then "" else "s")
  | Sym_cell.Trace_tail_call args ->
      Printf.sprintf "trace %s: tail-call (%d arg%s)" name (Array.length args)
        (if Array.length args = 1 then "" else "s")
  | Sym_cell.Trace_return { duration_ms; _ } ->
      Printf.sprintf "trace %s: return (%.3f ms)" name duration_ms
  | Sym_cell.Trace_raise { exn; duration_ms } ->
      Printf.sprintf "trace %s: raise %s (%.3f ms)" name
        (Printexc.to_string exn) duration_ms

let run ?(prompt = "mafuyu> ") ?(continuation_prompt = "  ...> ")
    ?(module_path = []) ?(enable_meta = true) ~(kernel : Live_kernel.t)
    ~(read_line : string -> string option) ~(write : string -> unit) () : unit =
  Live_kernel.set_trace_listener kernel
    (Some (fun sym ev -> write_line write (trace_event_text sym ev)));
  let read line_prompt =
    match read_line line_prompt with
    | Some line -> Some line
    | None -> None
    | exception End_of_file -> None
    | exception Sys.Break -> None
  in
  let rec read_complete accum =
    match read (if accum = "" then prompt else continuation_prompt) with
    | None ->
        if String.trim accum = "" then None else Some accum
    | Some line ->
        let accum =
          if accum = "" then line else accum ^ "\n" ^ line
        in
        if String.trim accum = "" then read_complete ""
        else if needs_continuation accum then read_complete accum
        else Some accum
  in
  let rec loop () =
    match read_complete "" with
    | None -> ()
    | Some raw ->
        let line = String.trim raw in
        if line = "" then loop ()
        else if line.[0] = ':' && enable_meta then begin
          let cmd, arg = split_first line in
          if String.lowercase_ascii cmd = ":quit"
             || String.lowercase_ascii cmd = ":q"
          then ()
          else begin
            meta_command kernel cmd arg write;
            loop ()
          end
        end
        else begin
          (match definition_of_line line with
          | Some (name, source) -> eval_def kernel line name source write
          | None -> eval_expr kernel ~module_path line write);
          loop ()
        end
  in
  loop ()
