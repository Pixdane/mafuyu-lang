# Layer 3 规范：保时机 `0` 擦除、四档 `handle`、`Scope` / `Async` 运行时与双模后端

> **所属模块**：`compiler/lib/lower/`、`compiler/lib/vm/`、`compiler/lib/ocaml_backend/`、`runtime/`
> **上游输入**：已通过 Layer 2 可信基（6 项 `Core_lint` 规则）核验的 `Core_ir.modul`
> **下游输出**：`Anf_ir.modul` → ① Live 字节码/寄存器 VM 映像（`mafuyu live` / `repl`）**或** ② 原生 OCaml 5 代码与二进制（`mafuyu build`）

---

## 1. 保参数个数与求值时机的 `0` 数量擦除（`Erase`）

1. **函数擦除绝不提前触发副作用或破坏调用元数**：
   - Layer 2 `Core_lint` 第 2 条已静态保证：**任何 `b.qty = QZero`（含 `forall` 隐式量化与显式 `(0 pf : P) ->`）的函数类型 `CPi (b, eff, ret)` 其自身箭头效应行恒为空 `eff = ∅`**；
   - `Erase` 将 `CLam (b, body)`（`b.qty = QZero`）直接抹去参数头降级为 `erase body`，将 `CApp (f, QZero, _)` 降级为 `erase f`：
     - 对于 `forall (n : Nat). Unit ->[Console] Unit`（定义体 `\ () -> Console.println "hi"`），擦除外层 `forall` 后精确保留运行期闭包 `fun () -> Console.println "hi"`：**仅构造不调用时打印 `0` 次，调用两次 `f @1 (); f @2 ()` 时精确打印 `2` 次**；
     - `Unsafe.pure thunk` 与 `Unsafe.io thunk` 在擦除 6 类零槽物理标记后直接内联降级为对 `thunk ()` 的零开销原位调用。
2. **数据布局与 `Nat` 大数降级**：
   - 名义 `struct` / `enum` 移除全部 `QZero` 字段与构造子索引实参；非自递归、无 GADT 收窄且恰好剩 1 个 `QOmega` 字段的类型标记 `Unboxed_single`；
   - `Nat` 映射为 `Runtime.Nat.t`（非负 `Z.t`）：`Zero` → `Z.zero`，`Succ e` → `Z.succ (erase e)`。

---

## 2. 词法切片 `evv`、平铺四档 `handle`、`Scope` 析构与 `Async` 结构化并发协议

### 2.1 纤程上下文结构（含 `birth_epoch`、不可取消护盾与底层取消唤醒钩子）
`mafuyu_runtime` 在每个 `Domain` 的局部存储中维护当前活跃纤程指针 `current_fiber : fiber_ctx ref`：

```ocaml
(* runtime/fiber_ctx.ml *)
type handler_repr =
  | Tail_ops     of (Obj.t array -> Obj.t) array
  | Abort_prompt of int
  | Deep_prompt  of { prompt_id : int; fork_depth : int }

and ev_entry = {
  eff_sym    : int;                       (* Effect 声明的唯一 Symbol.id *)
  handler    : handler_repr;
  parent_evv : ev_entry list;             (* CHandle 束安装点统一捕获的词法外层 evv *)
}

type world_snapshot = (int * Digest.t * (Obj.t -> Obj.t)) list

type fiber_ctx = {
  birth_epoch             : int;                    (* 纤程创建时刻从 Kernel.schema_epoch 读取并永久固化 *)
  fork_depth              : int;                    (* 当前所处 Async 并发分叉层深，严防跨调度器撕裂外层 ctl *)
  mutable uncancelable    : int;                    (* > 0 时处于 Scope 清理或原子资源获取不可取消保护罩内 *)
  mutable cancel_hook     : (unit -> unit) option;  (* 挂起于 I/O Poller 或定时器堆时的微秒级立即摘除钩子 *)
  mutable unwinding_world : world_snapshot option;  (* Some world = 当前正在执行某 Scope 清理项及其传递调用 *)
  mutable evv             : ev_entry list;          (* 表头为最内层环境代数效应 Handler（6 类物理标记占 0 槽！） *)
}
```

### 2.2 位置遮罩 `CMask(skip)` 与原生多效应平铺 `CHandle` 四档降级
1. **位置遮罩 `CMask { skip; eff_sym; ... }`**：在回调执行期间从 `ctx.evv` 中定位并临时剥去第 `skip` 个（`0` 为栈顶首个，`1` 为紧随其后的次外层）匹配 `eff_sym` 的条目，退出时经 `Fun.protect` 恢复。
2. **原生多效应平铺束共享 `parent_evv` 与出口 `ret_expr`**：
   - 安装 `CHandle` 时先记录 `let outer = ctx.evv`，将 `handlers` 中所有被消除效应的 `ev_entry` 统一设 `parent_evv = outer` 后一次性压入 `ctx.evv`（保证同一平铺 `handle` 块内的不同效应分支体均在 `outer` 环境中执行，绝不互相意外拦截）；
   - 当 `body_expr` 正常返回 `v` 时，切回 `outer` 执行一次 `let ret_var = v in ret_expr` 完成 `BodyTy -> AnsTy` 变换。
3. **按每个 `eff_sym` 独立降级的四档快路径**：
   - **Tier 1：`HTier_tail_ops`（尾恢复虚表直调，0 纤程分配、0 栈切换，兼容任意 `ret_expr`）**：
     - 将每个 `KTail` 分支的末尾调用 `k arg` 直接剥离降级为求值并返回 `arg : op_ret` 的普通闭包放入 `Tail_ops` 数组；
     - 内层 `CPerform` 命中时，在当前物理栈上临时置 `ctx.evv <- entry.parent_evv` 直调该闭包拿到 `arg` 原地继续执行 `body_expr`，待 `body_expr` 正常结束时统一过一次 `ret_expr`（使 `Reader + Fail + return Ok` 平铺组合保持 0 纤程分配！）。
   - **Tier 2：`HTier_abort`（纯中止退栈哨兵 + 默认零签名成本 `.mf` 堆栈追踪，0 纤程捕获）**：
     - 压入 `Abort_prompt prompt_id`；`CPerform` 抛出携带目标 `prompt_id` 的轻量退栈异常 `Eff_abort (prompt_id, op_idx, args)`：在 VM 后端直接惰性关联当前寄存器帧 `pc -> Span` 映射表，在 OCaml 5 原生后端配合 `Ocaml_emit` 输出的 `# <line> "<file.mf>"` 行号指令将原始返回 PC 压入 Domain 预分配零堆开销缓冲 `Printexc.raw_backtrace`（仅在顶层未捕获报错、`Restart_mgr` 挂起或调用 `Fail.catchTrace` 时按需解码为精确 `.mf` 源码行列栈，**业务函数签名 0 `CallSite` 约束污染**）；
     - 退栈沿途自动触发所有内层 `Scope.run` 的 `Always` 与 `On_abort` 清理链，直达目标 `CHandle` 帧（跳过 `ret_expr`）切回 `outer` 执行对应中止分支。
   - **Tier 3：`HTier_ctl_scoped`（词法仿射单次续体 + 未恢复自动取消）**：
     - 安装 `Effect.Deep.match_with`（记录当前 `ctx.fork_depth`）；捕获 `raw_k` 与 `evv_slice`，分配 `consumed = Atomic.make false`；
     - 分支体包裹于 `Fun.protect ~finally`：若分支退出时 `Atomic.compare_and_set consumed false true` 成功，自动调用 `cancel_raw_k evv_slice raw_k Eff_aborted_unwind` 析构挂起栈。
   - **Tier 4：`HTier_ctl_detached`（经 `Scope.adopt` 词法收养的一等 `Continuation`）**：
     - 构造原始续体盒传给唯一合法出口 `Scope.adopt sc raw_cont`；`Scope.adopt` 在 `sc.cleanups` 注册 `Always` 清理项（出 `Scope` 未恢复则自动 `cancel_raw_k`）；
     - `Continuation.tryResume cont v` 经 `Atomic.compare_and_set` 与 `birth_epoch` 核验后恢复续体（跨代过期则自动取消并返回 `None`）。

### 2.3 `Scope` 资源管家、`Local.run` 零指令擦除与连续容器物理表示
1. **`Scope s e` 32 字节可变记录、不可取消护盾与双重故障（Double-Fault）铁律**：
   - `Scope.onExit`（`Always`）与 `Scope.onAbort`（`On_abort`）在注册时刻捕获 `Atomic.get Kernel.current_world` 压入 `sc.cleanups`；
   - **`Scope.run` 退栈四步铁律**：
     1. 主体结束或异常退栈瞬间置 `sc.active <- false`，记录主结果 `outcome : (Obj.t, exn) result`；
     2. 递增 **`ctx.uncancelable <- ctx.uncancelable + 1` 开启不可取消护盾**（确保清理期间即使调用了异步 `Sqlite.exec db "ROLLBACK"` 或网络挥手，也绝不会被外层超时取消信号半途掐断！），退出清理后在 `finally` 中递减；
     3. 按 **LIFO 逆序**遍历 `sc.cleanups`（`outcome = Ok _` 时跳过 `On_abort`），每条清理在切回 `sc.scope_evv` 与 `Some item.world` 的独立 `try/with` 中隔离执行，单条抛错绝不跳过后续外层资源释放；
     4. **主故障优先（Primary Outcome Wins）**：退栈途中次生清理故障记入 `Kernel.log_cleanup_fault` 并继续重抛原始 `primary_exn`；正常返回但清理失败则抛出首个清理异常。
2. **`Local.run` 零指令擦除与 `Local s` 原语物理下降**：
   - **`Local.run \: body` 零指令内联**：`Erase` 抹除 `forall s.` 与零槽标记 `Local s` 后，`Lower_anf` 将直接应用 `Local.run (\() -> body)` 原位展开为裸 `body`（**0 栈帧、0 闭包分配、0 运行期指令**）；
   - **`Cell.new` / `Ref.new` 与字典内联**：编译为原生单槽可变引用 `ref`；具体类型上的 `*c`、`c := v`、`c += d` 经字典特化内联为单条原生内存读写指令；
   - **`Boundary.run`（及 `Loop.forEach ... break`）**：分配线程局部单调递增 `id` 并通过 `raise_notrace (Boundary_break (id, v))` 短路跳出，**0 纤程分配**；
   - **`ImmBytes.build`**：`Bytes.create` + 正常出口 $O(1)$ `Bytes.unsafe_to_string` 零拷贝冻结为 `Send` 安全的 `ImmBytes`。
3. **连续不可变 `Array a`、零开销同构 `Vec n a`、`MutVec` 与对齐 SIMD 数值缓冲物理布局**：
   - **`Array a` 与 `Vec n a` 100% 物理指针同构**：`Array a` 直接对应紧致无冗余容量的原生 `'a array`（在 OCaml 5 下 `Array Float` 自动享有 `Double_array_tag` 连续 64 位非装箱双精度数组布局）；单 `QOmega` 字段名义结构体（如 `Vec n a = { raw : Array a, 0 sizeOk : ... }`）在 `Erase` 擦除全部 `QZero` 证明字段后直接执行 Newtype 解箱（Unboxed Single-Field Representation），运行期与底层 `Array a` 共享同一物理指针，**0 额外包装头、1 次解引用直达元素**；
   - **`MutArray s a` 原语支撑纯 `.mf` `MutVec` / `MutMap`**：`MutVec s a` 在纯标准库中由 `{ buf : Cell s (MutArray s a), len : Cell s Nat }` 实现——空 `MutVec.new ()` 绑定零长 `mutArrayEmpty ()`，延迟至首次 `push` 时按首元素物理表示调用 `mutArrayMake` 分配底层数组（完美保留 `Float` 非装箱标签），在分代 GC 年轻代经 `mutArrayBlit` 按 2 倍几何扩容；`freeze ()` 调用 `mutArrayFreezeSlice` 紧致裁剪（`off = 0 && len = cap` 时 $O(1)$ 原地移交所有权，否则 `Array.sub` 裁剪尾部空闲槽位），杜绝向长寿数据结构或 `#[state]` 泄漏冗余容量；
   - **对齐非装箱数值/科学计算缓冲（`FlatArray a` / `Tensor shape a` & `MutTensor s shape a`）**：底层绑定 32/64 字节对齐的 `Bigarray`（`No_scan_tag`，GC 标记阶段零扫描开销）；QTT 依赖维度 `shape` 在编译期静态证毕等长与索引合法性以彻底消除内层循环越界分支，不可变输入与 `Local s` 可变输出天然构成静态 `noalias`，双后端（`ocamlopt` 原生编译与 `mafuyu live` 字节码 VM）共享同一套 C-SIMD（ARM NEON / Apple Accelerate / AVX2）与 BLAS 原语微内核。

### 2.4 单核 `Async` 结构化并发调度器与防吞取消协议
1. **单 `Domain` 绑定事件循环（零隐式跨核迁移 + Share-Nothing 多核正交）**：
   - 每个启用 `Async` 的 `Domain` 维护本地无锁双端就绪队列 `run_queue`、最小堆定时器轮 `timer_heap` 与 OS 多路复用轮询器（macOS `kqueue` / Linux `epoll` / 通用 `poll`）；当 `Async` 调度器激活时，`Net.*` 与 `Clock.sleep` 自动通过非阻塞 fd / 定时器挂起当前纤程并注册 `ctx.cancel_hook`；
   - `Async` 纤程**严格钉死在创建它的当前 `Domain` 内**（因此同核纤程免 `Send` 安全共享 `Cell s`、`Sqlite s`、`LiveState` 与普通闭包）；多核服务端通过 `Domain.spawn` 在 $N$ 个核上各自运行独立的 `Async` 循环（Thread-per-Core）。
2. **`Scope` 挂载子纤程的 LIFO 协同收割与连坐取消**：
   - `Async.spawn sc thunk` 与 `Async.spawnDaemon sc thunk` 创建继承 `sc.scope_evv`、`parent.birth_epoch` 且 `fork_depth = parent.fork_depth + 1` 的子纤程，并向 `sc.cleanups` 压入纤程管理钩子：
     - **正常退出 `Scope.run`**：`spawnDaemon` 守护纤程立即触发取消退栈；普通 `spawn` 工作纤程自动挂起等待其执行完毕；
     - **异常退栈或任一子纤程未捕获抛错（Shutdown-on-Failure）**：立即对同 `sc` 下所有存活兄弟纤程执行取消（先调用其 `ctx.cancel_hook` 从 `kqueue`/定时器堆微秒级摘除，再在 `uncancelable = 0` 挂起点注入 `cancel_raw_k ... Eff_aborted_unwind`），待所有子纤程按各自内部 `Scope` 清理完毕后再按 `sc` 的 **LIFO 逆序**关闭早先打开的数据库/文件资源，并在父纤程重抛首个故障！
3. **取消信号与业务 `Fail` 物理隔离 + 跨分叉 `ctl` 栈段守卫**：
   - 取消使用专属退栈哨兵 `Eff_aborted_unwind`（非 `Fail` 代数效应），因此用户编写的 `Fail.catch` / `Fail.toResult` / `handle` **绝不可能误捕获并吞没取消信号**，同时沿途所有 `Scope.onAbort` 与 `onExit` 100% 正常触发；
   - **栈段交叉防撕裂**：子纤程完全透明继承外层 `Tail_ops` 服务并通过连坐机制传播外层 `Abort_prompt`（`Fail`），但若子纤程试图越过 `Async` 分叉屏障去捕获 `prompt.fork_depth < ctx.fork_depth` 的外层 `Deep_prompt` 续体，运行时立即拦截报错（子纤程自身内部局部开启任意 `Yield`/`Pull`/四档 `handle` 则 `fork_depth` 相等，100% 自由运行）。

---

## 3. 严格从左到右效应 ANF 与立即 `handle` 内联（`Anf_ir`）

- **立即应用零闭包融合（Immediate `handle` + `\:` Fusion）**：当 `Lower_anf` 遇到直接应用 `(handle | ...) (\: body)` 或管道 `(\: body) |> (handle | ...)` 时，同步 $\beta$-内联外层运行器与内层无参闭包为原位 `Anf_ir.CHandle` 节点，**零闭包堆分配**。

```ocaml
(* compiler/lib/lower/anf_ir.ml *)
type anf_atom =
  | AVar    of Symbol.t
  | ALit    of literal
  | AGlobal of Symbol.t * Digest.t

type anf_handler_tier =
  | Anf_tier_tail_ops
  | Anf_tier_abort
  | Anf_tier_ctl_scoped
  | Anf_tier_ctl_detached

type anf_k_kind =
  | Anf_k_unused
  | Anf_k_tail     of Symbol.t
  | Anf_k_scoped   of Symbol.t
  | Anf_k_detached of Symbol.t

type anf_expr =
  | AReturn of anf_atom
  | ALet    of Symbol.t * anf_comp * anf_expr
  | AJoin   of { label : Symbol.t; params : Symbol.t list; join_body : anf_expr; rest : anf_expr }
  | AJump   of Symbol.t * anf_atom list
  | ASwitch of { scrut : anf_atom; cases : (int * anf_expr) list; default : anf_expr option }

and anf_comp =
  | CAtom        of anf_atom
  | CCall        of { fn : anf_atom; args : anf_atom list; is_tail : bool }
  | CMakeTuple   of anf_atom list
  | CMakeStruct  of Symbol.t * anf_atom list
  | CMakeCtor    of { ctor : Symbol.t; tag : int; unboxed : bool; args : anf_atom list }
  | CField       of { target : anf_atom; idx : int; unboxed : bool }
  | CPerform     of { eff_sym : Symbol.t; op_idx : int; args : anf_atom list }
  | CHandle      of anf_handler_bundle
  | CMask        of { skip : int; eff_sym : Symbol.t; body_fn : Symbol.t; captures : anf_atom list }
  | CIntrinsic   of Intrinsic_id.t * anf_atom list
  | CExtOcaml    of { raw_code : string; args : anf_atom list }

and anf_handler_bundle = {
  handlers  : anf_eff_handler list;
  body_expr : anf_expr;
  ret_var   : Symbol.t;
  ret_expr  : anf_expr;
}

and anf_eff_handler = {
  tier    : anf_handler_tier;
  eff_sym : Symbol.t;
  ops     : anf_handler_op list;
}

and anf_handler_op = {
  op_idx  : int;
  k_kind  : anf_k_kind;
  params  : Symbol.t list;
  op_body : anf_expr;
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
  states      : (Symbol.t * Digest.t * anf_expr) list;
}
```

---

## 4. 双模执行后端实现契约

### 4.1 后端 A：Live 寄存器字节码 VM 与缓存 `.cmxs` FFI 桥接（`mafuyu live` / `repl`）
- **亚毫秒增量编译与常数栈尾调**：单定义 `Anf_ir` → 寄存器字节码 `< 0.5 ms`；尾调用原地复用寄存器帧。
- **全路径代际校验与 `Scope` 清理帧快照分派 `CALL_SYM (cell, expected_abi_hash, args)`**：
  - `ctx.unwinding_world = Some world` 时从注册时刻快照 `world` 分派原签名代码修订，使底层资源恰好关闭一次；
  - `ctx.unwinding_world = None` 时核验 `ctx.birth_epoch == Atomic.get Kernel.schema_epoch`（过期立即抛 `Eff_stale_epoch_unwind` 退栈析构）及 `ver.abi_hash == expected_abi_hash`（失配触发 `StaleFrameCall` 原地挂起）。
- **双层 FFI 桥接（`Ffi_bridge`）**：内置原语静态链接，用户 `[ocaml| ... |]` 按摘要缓存为 `.cmxs` 插件，常规热更 0 次调用 `ocamlopt`。
- **交互式开发占位原语 `todo msg`（`Debug_todo`）**：在 `mafuyu live` / `repl` 模式下求值到 `todo msg` 时**不终止进程**，而是携带编译器静态固化的 `.mf` 调用点 `Span` 与当前帧栈直接挂起进入 Layer 4 `Restart_mgr`（开放热修代码后的 `RetryDef` 与现场注入返回值的 `SupplyValue`）；在 `mafuyu build` 生产构建中默认报编译警告（`--deny-todo` 下拒绝构建），运行时触达则打印精确 `.mf` 源码位置与调用栈后安全退出。

### 4.2 后端 B：OCaml 5 原生代码生成器（`mafuyu build`）
1. **原生类型 1:1 直映**：基础标量、`Runtime.Nat.t`、`ImmBytes` (`string`)、`Bytes` (`bytes`)、多元组、名义记录/变体及单字段 `[@@unboxed]`（静态构建中 `schema_epoch` 恒为常量 `0`）。
2. **受控擦除边界**：GADT 收窄分支与内嵌 Rank-N 槽位局部经 20 行 `Runtime.Erased_boundary` 配对转换，生成 `.ml` 100% 通过 `ocamlopt` 类型检查。
