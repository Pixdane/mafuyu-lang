# Layer 4 规范：Common Lisp 级 Live Kernel、并发代际隔离与会话协议

> **所属模块**：`compiler/lib/kernel/`、`compiler/lib/rpc/`
> **上游基础**：扩展 Layer 1 的 `Dep_dag.t` 为可变双边增量图 `Live_graph.t`，配合 `mafuyu_runtime` 的纤程 `birth_epoch` 与 `Effect.Deep` 挂起器
> **核心目标**：在不为全语言每个堆对象附加 `uid` 头的前提下，严格保证热更新后旧代码与旧值（含旧布局、未满足新精化的旧值或依赖旧编译期展开方程的在途栈帧）绝不会被当作新契约使用。

---

## 1. 全契约版本快照、双边依赖图与宿主安全点并发模型

### 1.1 融合布局、精化与透明定义方程的版本快照 `def_version`
每个名义类型 `T` 定义全契约摘要：
$$\text{type\_contract\_hash}(T) = \text{Digest}\bigl(\text{layout\_hash}(T),\; \text{reverifiable\_hash}(T),\; \text{non\_reverifiable\_hash}(T)\bigr)$$

```ocaml
(* compiler/lib/vm/sym_cell.ml *)
type def_status =
  | Def_valid
  | Def_stale of Diagnostic.t

type def_version = {
  abi_hash          : Digest.t;        (* Digest(sig_hash, 签名传递引用的全部名义类型 type_contract_hash) *)
  sig_hash          : Digest.t;        (* 规范化 Core_ir 类型签名摘要 *)
  definitional_hash : Digest.t;        (* 规范化 Core_ir 定义体摘要，供 NbE 展开与 comptime 求值追踪 *)
  is_total          : bool;
  status            : def_status;
  code              : vm_callable;     (* 与当前快照严格绑定的字节码入口或 StaleDef 触发桩 *)
}

type sym_cell = {
  sym        : Symbol.t;
  version    : def_version Atomic.t;  (* 单次 Atomic.get 快照读取，消除跨 Domain TOCTOU *)
  trace_hook : trace_cfg option Atomic.t;
}
```

### 1.2 双边增量依赖图（`Live_graph`）
1. **`RuntimeCall` 边（`A -> B`）**：`B` 的运行期代码经 `CALL_SYM` 调用或引用 `A`；
2. **`CompileTime` 边（`A => B`）**：① `A` 是类型/`Trait`/`Effect`/构造子且被 `B` 引用；② `A` 是透明纯全函数（`-[]->`）且在 `B` 的类型检查或 `QZero` 证明推演期被 `Nbe` 展开求值（如 `Vec.head (Vec.replicate (limit ()) x)` 中展开 `limit`）；③ `A` 在编译 `B` 时经 `comptime (...)`、`$(...)` 或 `#[derive]` 在编译期纯沙箱 VM 中被求值调用（若该求值发生在类型签名或 `0` 精化位置，同步加入 `epoch_unfolded_defs`）。

### 1.3 单定义更新事务与互递归 SCC 两路门禁（`evalDef`）
在临时快照中运行 Layer 1–2 并重算目标所在强连通分量（SCC）的 `Totality`：
- **情形 ①a（违背显式全函数签名或下游编译期类型索引 → 整笔拒绝）**：若 `val f : Nat -> Nat` 写死闭合 `->`（或存在下游 `Vec (f 3) Int`），将 `f n = 0` 热改为 `f n = g n` 形成不递减互递归环时，事务整笔拒绝并丢弃临时快照，旧版 `f`、`g` 保持 100% 可运行；
- **情形 ①b（无全函数承诺且无编译期类型索引依赖 → 升级 `~>` 提交）**：推断签名合法更新为 `Nat ~> Nat`（`abi_hash` 改变），沿 `RuntimeCall` 边增量重检下游（通过者发新版，失败者置为 `Def_stale` 错误桩）。

### 1.4 宿主 I/O 安全点与跨 `Domain` 五道代际闸门（`birth_epoch` & `schema_epoch`）
1. **支持运行中服务热更新的宿主 I/O 安全点（Host Safepoints）**：
   - 在 `mafuyu live` 模式下，主协调器 `Domain` 运行协作式事件循环：**主纤程除空闲等待或挂起于 `Restart_mgr` 外，凡阻塞于任何第二档宿主能力效应操作（`Io.*`、`Fs.*`、`Net.accept`/`read`/`write`、`Clock.sleep`）以及运行时代际管道协作阻塞原语（`Channel.send`/`Channel.recv`）时，均构成合法的静止提交安全点（Quiescent Safepoint）**！
   - 因此正在运行长连接循环的服务无需停机即可即时接收并提交 `evalDef` / `reloadModule`：若本次更新未推进 `schema_epoch`（如热修路由逻辑或处理函数），服务纤程在下一次连接唤醒执行 `CALL_SYM` 时即刻无感切入新版字节码且完整保留 `state`！
2. **`Kernel.schema_epoch` 的精确推进条件与粘性展开集 `epoch_unfolded_defs`（拦截单次与多次提交的在途旧证明失效！）**：
   `Live_graph` 额外维护当前代际内的单调累积集合 **`epoch_unfolded_defs : Symbol.Set.t`**，凡在本代际内曾作为 `CompileTime`（NbE 展开或宏求值）被依赖过的定义符号均加入该集（**在同代际内即便某次提交删去了最后一条 `limit => work` 边，只要 `schema_epoch` 尚未推进，`limit` 仍保留在 `epoch_unfolded_defs` 中，直至代际推进令所有旧栈帧失效后才重置为新图的活跃 `CompileTime` 源集！**）。
   当提交事务满足以下**任一**条件时，**必须在发布任何新 `cell.version` 之前，先原子递增 `Atomic.set Kernel.schema_epoch (E + 1)`**：
   - **条件 A**：任何名义类型的 `type_contract_hash` 发生改变（物理布局增删改，或精化契约变化）；
   - **条件 B（拦截单步及两步提交下的在途旧证明失效）**：任何属于 `epoch_unfolded_defs` 的定义 $A$，其 `definitional_hash` 发生改变！
     - *覆盖单步与两步提交反例*：设代际 $E$ 下旧 `work@v1` 展开了 `limit () = 1`（`limit ∈ epoch_unfolded_defs`），一工作 `Domain` 正在运行 `work@v1` 尚未调用 `limit`。即便分两次提交——第 1 次先改写 `work@v2` 不再引用 `limit`（未推进代际，`work@v1` 仍在运行，但 `limit` 粘性保留于 `epoch_unfolded_defs`），第 2 次再将 `limit ()` 改为 `0`——第 2 次提交仍命中条件 B 先将 `schema_epoch` 推至 $E + 1$，使运行中的 `work@v1` 在 `CALL_SYM limit` 处被闸门 2 确定性拦截！
     - *明确工程代价边界*：因修改 `epoch_unfolded_defs` 中函数的定义体会推进 `schema_epoch` 并析构在途纤程，「亚毫秒无重启热更」精确适用于**带效应业务函数与未在类型层/`0` 精化中被 `Nbe` 展开的纯函数**；修改已被类型索引或精化谓词展开过的纯辅助函数将安全触发代际切换与 `kernel/restartEntry`。
3. **每帧 `defer` 持久化代码修订表（`captured_world`）与五道隔离闸门**：
   - **`birth_epoch` 管状态隔离、`captured_world` 管析构代码版本（解耦代际与同代签名修改！）**：内核维护持久化映射 `Kernel.current_world : def_version Symbol.Map.t Atomic.t`；每个 `ADefer` 帧在登记时刻 $O(1)$ 捕获当时的不可变树根指针 `captured_world`（无需引用计数表，析构帧退出后由 OCaml GC 自动回收无引用旧字节码）。即便在登记 `defer release fd` 之后、`schema_epoch` 推进之前，`release` 在同一代际内修改过函数签名，退栈析构时仍凭 `captured_world` 精准命中原签名 `release` 及其传递调用；若某条 `defer` 因访问过期 `StateSlot` 或调用本就 `Def_stale` 的函数而失败，内核记录诊断后**继续执行栈上其余外层 `defer`**，绝不泄漏外层资源！
   - 唯有顶层 RPC 新发起的入口评估纤程（`evalExpr`、`restartEntry`）从当前 `Atomic.get Kernel.schema_epoch` 取号；
   - **闸门 1（`Domain.spawn` 继承父代际，禁止刷新旧闭包！）**：无论 `unwinding_world` 是否激活，均强制核验 `parent_ctx.birth_epoch == Atomic.get Kernel.schema_epoch`（不等则拒绝派生并展开父纤程），子纤程严格继承 `child_ctx.birth_epoch = parent_ctx.birth_epoch`；
   - **闸门 2（`CALL_SYM` 正向代际拦截与析构 `captured_world` 分派）**：正向执行（`unwinding_world = None`）在 `ctx.birth_epoch < cur_epoch` 时立即抛 `Eff_stale_epoch_unwind`；析构阶段（`unwinding_world = Some world`）固定从 `world` 查找匹配 `expected_abi_hash` 的旧代码修订，确保底层资源**恰好关闭一次**；
   - **闸门 3（`StateSlot` 读写全态硬守卫）**：`Kernel.get`/`set`/`modify` **即便在 `unwinding_world = Some _` 期间也无条件核验 `ctx.birth_epoch == Atomic.get Kernel.schema_epoch`**（失配时终止当前单条 `defer`、记录诊断并继续执行外层 `defer`），严禁旧代析构向新代 `State_store` 写回旧值；
   - **闸门 4（`Channel` 收发全态硬守卫）**：`Channel.send`/`recv` 无条件核验 `ctx.birth_epoch == chan.created_epoch == Atomic.get Kernel.schema_epoch`；
   - **闸门 5（续延恢复与 Restart 守卫）**：`birth_epoch <> Atomic.get Kernel.schema_epoch` 时，`Continuation.tryResume` 返回 `Err ContStaleEpoch`，`Restart_mgr` 仅允许 `AbortTask`。
   - **长生命周期 `run` 纤程的显式契约后果**：一旦某次更新推进了 `schema_epoch`，所有既有在途纤程（包括尚未触碰被改类型的长驻 `run` 服务纤程）在下一次宿主安全点唤醒或访问 `StateSlot` 时均按过期纤程经 `defer` 安全析构退出，而 `State_store` 中所有状态槽保持已完成迁移的新值；客户端随后调用 `kernel/restartEntry` 即可在新 `schema_epoch` 下基于保留状态无缝拉起新版 `run` 服务。

---

## 2. Restart 恢复动作的静态类型前置条件（`Restart_mgr`）

1. **`RetryDef`**：仅当 `suspension.birth_epoch == Atomic.get Kernel.schema_epoch` 且原因为 `StaleDef` / `StaleFrameCall` 时评估；单次读取 `let ver = Atomic.get callee_cell.version`，要求 `ver.status = Def_valid && Digest.equal ver.abi_hash callsite.expected_abi_hash` 方可重调 `ver.code` 并恢复。
2. **`SupplyValue`**：仅当 `suspension.birth_epoch == Atomic.get Kernel.schema_epoch` 且挂起点具备闭合具体返回类型（或携带运行期 `TypeRep` 见证）时启用。
3. **`AbortTask`**：始终启用，调用 `cancel_raw_k`（拼回 `evv_slice`、在每帧各自 `captured_world` 下运行 `defer` 并接住本次 `Task_aborted` 哨兵异常）逆序执行全部析构块。

---

## 3. `state` 准入边界与精化分类演进（`State_store`）

1. **`StateValue` 静态准入**：允许闭合一阶不可变数据（标量、`Nat`、`String`、`ImmBytes`、多元组、名义一阶 `struct`/`enum`、`Data.Json.Json` 及实现 `Rebuildable` 的 `Set`/`Map`）；**静态禁止 `CPi`、`Ref`、`Bytes`、`Array`、`Continuation`、`AnyBox` 与 `SendAnyBox`**。
2. **`RuntimeReverifiable` vs `NonReverifiable` 四分支演进**：
   - 三项哈希均未变：$O(1)$ 保留原值，`schema_epoch` 不变；
   - `non_reverifiable_hash` 改变：推进 `schema_epoch`，无显式 `migrate` 时禁止自动复用，触发 `MigrationPrompt`；
   - 仅 `reverifiable_hash` 改变：推进 `schema_epoch`，无显式 `migrate` 时运行新版 `check_invariants`（失败则触发 `MigrationPrompt`）；
   - `layout_hash` 改变：推进 `schema_epoch`，按「显式 `migrate` → 自动同名字段/默认值/构造子迁移 + `check_invariants` → `MigrationPrompt`」升级状态槽，`Set`/`Map` 经 `Rebuildable.fromListRebuild` 重建并验键冲突。

---

## 4. 编辑器无关 JSON-RPC 2.0 会话协议全表（共 9 项方法/通知）

| RPC 方法 / 通知 | 方向 | 请求参数 Schema | 响应结果 / 行为契约 |
| :--- | :---: | :--- | :--- |
| `kernel/evalDef` | C → S | `{ file: string, defName: string, source: string }` | 快照重检 SCC 与受影响图；返回 `{ committed: bool, updated: string[], stale: Diagnostic[], errors: Diagnostic[], schemaEpoch: int }` |
| `kernel/reloadModule` | C → S | `{ file: string, source: string }` | 增量比对整模块声明，按 §3 升级 `state` 与 `schema_epoch`（不隐式重跑 `run`） |
| `kernel/restartEntry` | C → S | `{ file: string, args?: string[] }` | 若存在旧入口纤程则先触发安全取消析构，随后以当前最新 `schema_epoch` 与已保留/迁移的 `State_store` 启动模块 `run` 入口纤程 |
| `kernel/evalExpr` | C → S | `{ modulePath: string[], exprSource: string }` | 以最新 `schema_epoch` 创建评估纤程在目标模块作用域求值，返回 `{ valueRepr: string, typeRepr: string }` |
| `kernel/inspectState` | C → S | `{ modulePath?: string[], stateName?: string }` | 列出存活 `state` 槽结构化视图、`contractHash` 与当前 `schemaEpoch` |
| `kernel/resetState` | C → S | `{ stateSym: string }` | 重新求值该 `state` 最新 `init_expr` 覆盖当前槽值 |
| `kernel/setTrace` | C → S | `{ targetSym: string, enabled: bool }` | 原子切换 `SymCell.trace_hook` 无侵入追踪调用与耗时 |
| `kernel/suspended` | S → C | `{ suspensionId: int, birthEpoch: int, schemaEpoch: int, reason: string, stack: Frame[], restarts: RestartDesc[] }` | 异步通知某纤程原地挂起；每个 `RestartDesc` 含 `{ id, kind, enabled: bool, expectedType?: string }` |
| `kernel/invokeRestart` | C → S | `{ suspensionId: int, restartId: string, argExpr?: string }` | 校验 `birthEpoch == schemaEpoch` 与 §2 类型条件后执行选定恢复或 `AbortTask` |
