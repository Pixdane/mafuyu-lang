# Layer 3 规范：保时机 `0` 擦除、词法切片 `evv`、`Anf_ir` 与双模后端

> **所属模块**：`compiler/lib/lower/`、`compiler/lib/vm/`、`compiler/lib/ocaml_backend/`、`runtime/`
> **上游输入**：已通过 Layer 2 可信基（6 项 `Core_lint` 规则）核验的 `Core_ir.modul`
> **下游输出**：`Anf_ir.modul` → ① Live 字节码/寄存器 VM 映像（`mafuyu live` / `repl`）**或** ② 原生 OCaml 5 代码与二进制（`mafuyu build`）

---

## 1. 保参数个数与求值时机的 `0` 数量擦除（`Erase`）

1. **函数擦除绝不提前触发副作用或破坏调用元数**：
   - Layer 2 `Core_lint` 第 2 条已静态保证：**任何 `b.qty = QZero` 的函数类型 `CPi (b, eff, ret)` 其自身箭头效应行恒为空 `eff = ∅`**（即 `CLam (b, body)` 的直接函数体 `body` 必然纯且停机——要么产出纯值，要么返回内层接收 `QOmega` 参数的 `CLam` 闭包）；
   - 因此，`Erase` 将 `CLam (b, body)`（`b.qty = QZero`）直接抹去参数头降级为 `erase body`，将 `CApp (f, QZero, _)` 降级为 `erase f`：
     - 对于 `{0 n : Nat} -> Unit -[Io]-> Unit`（定义体 `fn () -> Io.println "hi"`），擦除外层 `{0 n : Nat}` 后精确保留运行期闭包 `fun () -> Io.println "hi"`：**仅构造不调用时打印 `0` 次，调用两次 `f @1 (); f @2 ()` 时精确打印 `2` 次**！
     - 同时 Layer 2 `sub_ty` 强制校验 `b1.qty = b2.qty`，确保擦除后所有子类型兼容函数的运行期参数个数 100% 相等。
2. **数据布局与 `Nat` 大数降级**：
   - 名义 `struct` / `enum` 移除全部 `QZero` 字段与构造子索引实参；非自递归、无 GADT 收窄且恰好剩 1 个 `QOmega` 字段的类型标记 `Unboxed_single`；
   - `Nat` 直接映射为 `Runtime.Nat.t`（非负 `Z.t`）：`Zero` → `Z.zero`，`Succ e` → `Z.succ (erase e)`，`Nat` 上的构造子 `CMatch` 降级为 `Z.equal scrut Z.zero` 分支与 `Z.pred scrut`。

---

## 2. 词法切片 Fiber-Local `evv` 与双模式单次续延协议

### 2.1 纤程上下文结构（含创建时刻固化的 `birth_epoch`）
`mafuyu_runtime` 在每个 `Domain` 的局部存储中维护当前活跃纤程上下文 `fiber_ctx`：

```ocaml
(* runtime/fiber_ctx.ml *)
type handler_repr =
  | Tail_ops    of (Obj.t array -> Obj.t) array
  | Deep_prompt of int

and ev_entry = {
  eff_sym    : int;                       (* Effect 声明的唯一 Symbol.id *)
  handler    : handler_repr;
  parent_evv : ev_entry list;             (* CHandle 安装点捕获的外层词法 evv *)
}

type world_snapshot = (int * Digest.t * (Obj.t -> Obj.t)) list  (* 抽象表示持久化代码修订映射 Symbol.Map.t *)

type fiber_ctx = {
  birth_epoch             : int;                    (* 纤程创建时刻从 Kernel.schema_epoch 读取并永久固化！ *)
  mutable unwinding_world : world_snapshot option;  (* Some world = 当前正在执行某 ADefer 析构块及其传递调用 *)
  mutable evv             : ev_entry list;          (* 表头为最内层 Handler *)
}
```

### 2.2 尾恢复词法 `parent_evv` 切换（`under`）与 `primRunState` 快路径
1. **尾恢复 Handler（全操作均为 `No_ctl`）**：不安装 `Effect.Deep` 栈帧，捕获安装时 `let outer = ctx.evv` 构造 `Tail_ops` 压栈运行 `body`；当内层 `CPerform` 命中该条目时，**临时置 `ctx.evv <- entry.parent_evv` 执行操作闭包，退出时经 `Fun.protect` 恢复调用者 `ctx.evv`**（杜绝操作体内部 `perform` 误中内层同名处理器）。
2. **`CMask`（`maskEff`）**：在回调执行期间临时从 `ctx.evv` 剥去首个 `eff_sym` 匹配项，退出时恢复。
3. **`Core.Prim.primRunState`**：在宿主栈分配不逃逸 `let st = ref init`，安装读写 `st` 的 `State` `Tail_ops` 条目运行 `body ()` 后返回 `(res, !st)`。

### 2.3 双模式 `ctl` 降级与显式状态转换的一等 `Continuation`
对应 `Core_ir.ctl_mode` 的两种模式：
1. **模式 A：词法作用域仿射恢复 `Ctl_scoped (resume_var, _)`**（表面语法：`ctl op x resume = body`）
   - Layer 2 `Core_lint` 第 6 条已静态证明 `resume_var` 不进入闭包、不逃逸且每条分支至多调用一次；
   - 运行时捕获原生续延 `k` 与证据增量切片 `evv_slice`，分配局部原子标记 `let consumed = Atomic.make false`，将 `resume_var` 绑定为局部函数（**严禁将状态转换放入 `assert (...)` 内，以防 `ocamlopt -noassert` 构建跳过求值导致退出时二次取消！**）：
     ```text
     fun v ->
       let ok = Atomic.compare_and_set consumed false true in
       if not ok then Runtime.Bug.trap "Ctl_scoped resume invoked twice";
       with_spliced_evv evv_slice (fun () -> Effect.Deep.continue k v)
     ```
   - **统一取消辅助原语 `cancel_raw_k` 与哨兵异常接住契约（防止 `Fun.Finally_raised` 吞没返回值！）**：
     OCaml 5 的 `Effect.Deep.discontinue k sentinel_exn` 在展开完被挂起栈 `k` 上的全部 `Fun.protect`（`ADefer`）后，会将 `sentinel_exn` 重新抛回 `discontinue` 调用者。因此运行时统一通过以下原语发起取消：
     ```text
     let cancel_raw_k evv_slice raw_k sentinel_exn =
       with_spliced_evv evv_slice (fun () ->
         try Effect.Deep.discontinue raw_k sentinel_exn with
         | exn when exn == sentinel_exn -> ()   (* 本次取消正常跑完，接住哨兵异常以保留外层返回值 42 / True / Err ContStaleEpoch *)
         | defer_exn -> Kernel_log.record_defer_failure defer_exn
       )
     ```
     同时，挂起栈上每一层 `ADefer { cleanup; body }` 在退栈运行 `cleanup` 时独立捕获 `cleanup` 自身抛出的异常（如被闸门 3 拦截的跨代 `StateSlot` 写入或 `Def_stale` 调用）：记录结构化诊断后**继续向外层传播原 `sentinel_exn`**，确保单个 `defer` 失败绝不阻断其余外层文件句柄/套接字的释放！
   - **异常与过期退出全覆盖的 `Fun.protect ~finally` 自动取消**：求值 `op_body` 包裹在 `Fun.protect ~finally` 中——无论 `op_body` 正常返回（如不调 `resume` 直接返回 `42`），还是因异常退栈，`finally` 均无条件执行 `if Atomic.compare_and_set consumed false true then cancel_raw_k evv_slice k Eff_aborted_unwind`，既保证被放弃续延 `k` 上的 `defer` 恰好执行一次，又保证调用者正常收到 `op_body` 的返回值 `42`！
2. **模式 B：脱离自动作用域的一等句柄 `Ctl_detached (k_var, _)`**（表面语法：`ctl op x (k : Continuation e a b) = body`）
   - 捕获原生续延 `k` 时不注册退出自动取消，直接构造一等句柄赋给 `k_var`：
     `{ raw_k = k; evv_slice; birth_epoch = ctx.birth_epoch; state = Atomic.make Active }`
   - 配套 `Core.Prim` 底层 CPS 原语与 `Effect.Continuation` 标准包装强制携带不可进 `QZero` 的标记效应 **`OneShot`**，并对二次消费与跨代际过期给出完全确定性的结果值：
     ```haskell
     // Effect.Continuation 标准库表面签名（底层转发至 Core.Prim.primContTryResume / contCancel）
     pub val tryResume : {0 e : Effects} -> {0 a : Type} -> {0 b : Type}
                      -> Continuation e a b -> a -[OneShot | e]-> Result ContErr b

     pub val cancel    : {0 e : Effects} -> {0 a : Type} -> {0 b : Type}
                      -> Continuation e a b -[OneShot | e]-> Bool
     ```
   - **`tryResume cont v`（`primContTryResume`）精确执行语义**：
     1. 执行 `Atomic.compare_and_set cont.state Active Consumed`——若失败，立即返回 `Err ContAlreadyConsumed`（绝不抛未声明异常）；
     2. 校验 `cont.birth_epoch == Atomic.get Kernel.schema_epoch && ctx.birth_epoch == cont.birth_epoch`——若不等，调用 **`cancel_raw_k cont.evv_slice cont.raw_k Eff_stale_epoch_unwind`** 清理资源并接住本次哨兵异常，随后返回 `Err ContStaleEpoch`；
     3. 否则在 `Fun.protect` 下将 `cont.evv_slice` 拼回 `ctx.evv` 首部，执行 `Ok (Effect.Deep.continue cont.raw_k v)`。
   - **`contCancel cont` 精确执行语义**：`Atomic.compare_and_set cont.state Active Consumed` 失败则返回 `False`；成功则调用 **`cancel_raw_k cont.evv_slice cont.raw_k Eff_aborted_unwind`** 执行 `defer` 析构并接住哨兵异常，随后返回 `True`。

---

## 3. 严格从左到右效应 ANF（`Anf_ir` — 完整 OCaml 类型契约）

```ocaml
(* compiler/lib/lower/anf_ir.ml *)
type anf_atom =
  | AVar    of Symbol.t
  | ALit    of literal
  | AGlobal of Symbol.t * Digest.t          (* 固化编译时刻目标符号 expected_abi_hash *)

type anf_ctl_kind =
  | Anf_no_ctl
  | Anf_ctl_scoped   of Symbol.t            (* 绑定局部单次恢复函数 *)
  | Anf_ctl_detached of Symbol.t            (* 绑定一等 Continuation 句柄 *)

type anf_expr =
  | AReturn of anf_atom
  | ALet    of Symbol.t * anf_comp * anf_expr
  | AJoin   of { label : Symbol.t; params : Symbol.t list; join_body : anf_expr; rest : anf_expr }
  | AJump   of Symbol.t * anf_atom list
  | ASwitch of { scrut : anf_atom; cases : (int * anf_expr) list; default : anf_expr option }
  | ADefer  of { cleanup : anf_expr; body : anf_expr }

and anf_comp =
  | CAtom        of anf_atom
  | CCall        of { fn : anf_atom; args : anf_atom list; is_tail : bool }
  | CMakeTuple   of anf_atom list
  | CMakeStruct  of Symbol.t * anf_atom list
  | CMakeCtor    of { ctor : Symbol.t; tag : int; unboxed : bool; args : anf_atom list }
  | CField       of { target : anf_atom; idx : int; unboxed : bool }
  | CPerform     of { eff_sym : Symbol.t; op_idx : int; args : anf_atom list }
  | CHandle      of anf_handler_spec
  | CMask        of { eff_sym : Symbol.t; body_fn : Symbol.t; captures : anf_atom list }
  | CIntrinsic   of Intrinsic_id.t * anf_atom list
  | CExtOcaml    of { raw_code : string; args : anf_atom list }

and anf_handler_spec = {
  eff_sym   : Symbol.t;
  has_ctl   : bool;
  body_expr : anf_expr;
  ret_var   : Symbol.t;
  ret_expr  : anf_expr;
  ops       : anf_handler_op list;
}

and anf_handler_op = {
  op_idx   : int;
  ctl_kind : anf_ctl_kind;
  params   : Symbol.t list;
  op_body  : anf_expr;
}

type anf_fun_decl = {
  sym      : Symbol.t;
  abi_hash : Digest.t;
  params   : Symbol.t list;
  body     : anf_expr;
}

type modul = {
  module_path : string list;
  funs        : anf_fun_decl list;
  states      : (Symbol.t * Digest.t * anf_expr) list; (* (state_sym, type_contract_hash, init_expr) *)
}
```

---

## 4. 双模执行后端实现契约

### 4.1 后端 A：Live 寄存器字节码 VM 与缓存 `.cmxs` FFI 桥接（`mafuyu live` / `repl`）
- **亚毫秒增量编译与常数栈尾调**：单定义 `Anf_ir` → 局部寄存器窗口字节码耗时 `< 0.5 ms`；`TAILCALL_SYM` 与 `TAILCALL_CLOSURE` 原地复用当前寄存器栈帧，保证 100,000+ 层直接与相互尾递归零栈增长。
- **全路径代际校验与每帧 `ADefer` 不可变代码修订分派 `CALL_SYM (cell, expected_abi_hash, args)`**：
  - 内核维护全局最新持久化函数式映射 `Kernel.current_world : def_version Symbol.Map.t Atomic.t`（每次提交 $O(\log N)$ 更新树根）。**每次进入 `ADefer { cleanup; body }` 注册析构块时，$O(1)$ 读取单字指针 `let captured_world = Atomic.get Kernel.current_world`**；当 `finally` 执行 `cleanup` 时，若处于退栈取消/过期析构或正常析构遇到签名/代际变化，将 `ctx.unwinding_world` 置为 `Some captured_world`（退出恢复原值）。
  - 配合主协调器发布写序（先 `Atomic.set Kernel.schema_epoch (E + 1)`，再更新 `cell.version` 与 `current_world`），`CALL_SYM` 执行：
    1. **当 `ctx.unwinding_world = Some world`（正在执行 `defer` 析构块及其传递调用！）**：直接从登记时刻固化的持久化映射 `Symbol.Map.find_opt cell.sym world` 取出当时的 `ver_captured`——即便在登记 `defer release fd` 与推进 `schema_epoch` 之间，`release` 曾在同一代际内经 `reloadModule` 修改过参数签名（`h1 -> h2`），`world` 中保留的仍是与调用点 `expected_abi_hash = h1` 完全匹配的旧版 `release@h1` 及其传递辅助函数！若 `ver_captured.status = Def_valid && ver_captured.abi_hash == expected_abi_hash` 则调用 `ver_captured.code args`（使 `fd` 恰好关闭一次）；若登记时该符号本就处于 `Def_stale`，记录诊断并跳过当前 `defer` 继续执行外层 `defer`；
    2. **当 `ctx.unwinding_world = None`（常规正向执行）**：先读 `let ver = Atomic.get cell.version`，紧接读 `let cur_ep = Atomic.get Kernel.schema_epoch`——若 `ctx.birth_epoch < cur_ep`，立即抛 `Eff_stale_epoch_unwind` 转入退栈析构；若代际相等且 `ver.abi_hash == expected_abi_hash` 则直调 `ver.code args`，否则触发 `StaleFrameCall` 挂起。
- **双层 FFI 桥接（`Ffi_bridge`）**：`stdlib/` 内置 `extern` 原语静态链接进 `mafuyu_runtime` 符号表；用户工程声明的 `extern` 项按全部 `[ocaml| ... |]` 源码片段与 `#![ocaml_dep(...)]` 的内容摘要单独编译为单个缓存动态插件 `.cmxs` 经 `Dynlink.loadfile` 加载——只要 `extern` 块未改动，常规 Mafuyu 定义热更新 **0 次触发外部 `ocamlopt`**。

### 4.2 后端 B：OCaml 5 原生代码生成器（`mafuyu build`）
1. **原生类型 1:1 直映**：`Unit` (`unit`), `Bool` (`bool`), `Nat` (`Runtime.Nat.t`), `Int` (`int`), `Float` (`float`), `Char` (`Uchar.t`), `String` (`string`), `ImmBytes` (`string`), `Bytes` (`bytes`), `AnyBox`/`SendAnyBox` (`Runtime.Any_box.t`)、多元组、`option`、`list`、`result`、名义记录/变体及单字段 `[@@unboxed]`（生产静态构建中 `schema_epoch` 恒为编译期常量 `0`，省略热更哈希比对开销）。
2. **受控擦除边界**：GADT 收窄分支、未包装内嵌 Rank-N 槽位与不变容器内的高阶类型参数局部经 `Runtime.Erased_boundary`（单文件 20 行）配对转换，生成 `.ml` 100% 通过 `ocamlopt` 类型检查。
