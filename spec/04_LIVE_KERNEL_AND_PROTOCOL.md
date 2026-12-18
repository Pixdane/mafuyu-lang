# Layer 4 规范：Common Lisp 级 Live Kernel、并发代际隔离与会话协议

> **所属模块**：`compiler/lib/kernel/`、`compiler/lib/rpc/`
> **上游基础**：扩展 Layer 1 的 `Dep_dag.t` 为可变双边增量图 `Live_graph.t`，配合 `mafuyu_runtime` 的纤程 `birth_epoch`、`Scope` 清理帧快照、`Async` 单核调度器与 `Effect.Deep` 挂起器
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
2. **`CompileTime` 边（`A => B`）**：① `A` 是类型/`Trait`/`Effect`/构造子且被 `B` 引用；② `A` 是满足 `Core_env.delta_eligible` 的结构化透明纯全函数（`->[]`）且在 `B` 的类型检查或 `QZero` 证明推演期被 `Nbe` $\delta$-展开求值；③ `A` 在编译 `B` 时经 `comptime (...)`、`$(...)` 或 `#[derive]` 在编译期纯沙箱字节码求值器中被调用（若位于类型签名或 `0` 精化位置，同步加入 `epoch_unfolded_defs`）。

### 1.3 单定义更新事务与互递归 SCC 两路门禁（`evalDef`）
在临时快照中运行 Layer 1–2 并重算目标所在强连通分量（SCC）的 `Totality`：
- **情形 ①a（违背显式全函数签名或下游编译期类型索引 → 整笔拒绝）**：若 `f : Nat -> Nat` 显式声明全函数箭头 `->`（或存在下游类型索引 `Vec (f 3) Int`），热改为不递减循环时整笔拒绝，旧版保持可运行；
- **情形 ①b（无全函数承诺且无编译期类型索引依赖 → 升级 `~>` 提交）**：推断签名平滑更新为 `Nat ~> Nat`，沿 `RuntimeCall` 边增量重检下游。

### 1.4 六大受管系统效应安全点、`LiveState` 隔离与五道跨代闸门
1. **六大受管虚拟化系统效应与 `Thread` 通道静默安全点（Quiescent Safepoints）**：
   - 在 `mafuyu live` 模式下，主协调器 `Domain` 运行协作式事件循环：**当主核 `Async` 调度器本轮就绪队列排空进入 `kqueue`/`poll` 等待事件，或单纤程阻塞于六大受管系统效应（`Console`、`Fs`、`Net`、`Clock`、`Env`、`Async`）及受管并发通道（`Channel.send`/`recv`）时，均构成合法的静默提交安全点**（非受管 `Unsafe` / `FFI` 外部调用内部不含安全点）；
   - 不推进 `schema_epoch` 的业务逻辑热更在 `< 0.5 ms` 内原子切换 `SymCell`，**主核上挂起的成千上万条 `Async` 在途网络连接 0 断连无缝切换至新逻辑**；
   - **`LiveState` 主核专属与跨挂起点纪律**：顶层 `#[state]` 读写携带 `LiveState` 标记，`SendFn` / `Domain.spawn` 静态禁止捕获 `LiveState`（保证仅主核无锁访问与迁移 `#[state]`）；同核多 `Async` 纤程若需跨越 I/O 挂起点执行读-改-写事务，应先完成 I/O 再一次性更新 `#[state]` 或使用 `Async.Mutex.withLock`。
2. **`Kernel.schema_epoch` 的精确推进条件与粘性展开集 `epoch_unfolded_defs`**：
   当任何名义类型的 `type_contract_hash` 改变，或属于单调粘性集合 `epoch_unfolded_defs` 的定义其 `definitional_hash` 改变时，在发布新 `cell.version` 前先原子递增 `Atomic.set Kernel.schema_epoch (E + 1)`。
3. **`Scope` 清理帧 `world_snapshot`、`Async` 挂起队列清扫与五道跨代闸门**：
   - **主动清扫旧代 `Async` 挂起纤程**：当 `schema_epoch` 推进至 `E + 1` 时，调度器主动遍历 I/O 等待表与定时器堆中所有 `birth_epoch < E + 1` 的挂起纤程，立即触发其 `cancel_hook` 并执行 `cancel_raw_k ... Eff_stale_epoch_unwind` 安全释放旧连接句柄，严防僵尸连接滞留；
   - **闸门 1（`Domain.spawn` 继承父代际）**：核验 `parent_ctx.birth_epoch == Atomic.get Kernel.schema_epoch` 并令子核继承 `birth_epoch`；
   - **闸门 2（`CALL_SYM` 正向代际拦截与 `Scope` `item.world` 分派）**：正向执行遇跨代立即抛 `Eff_stale_epoch_unwind`；`Scope` 清理期（含不可取消护盾下执行的异步清理）从 `item.world` 查找匹配 `expected_abi_hash` 的原修订；
   - **闸门 3（`#[state]` 全态硬守卫）**：`StateSlot.get`/`set`/`modify` 即便在清理期也无条件核验 `ctx.birth_epoch == Atomic.get Kernel.schema_epoch`，严禁旧代清理向新代 `State_store` 写脏数据；
   - **闸门 4（`Channel` 全态硬守卫）**：`Channel.send`/`recv` 无条件核验 `ctx.birth_epoch == chan.created_epoch == Atomic.get Kernel.schema_epoch`；
   - **闸门 5（脱离续体恢复与 Restart 守卫）**：跨代时 `Continuation.tryResume` 自动取消残余续体栈并返回 `None`，`Restart_mgr` 仅开放 `AbortTask`。

---

## 2. Restart 恢复动作的静态类型前置条件（`Restart_mgr`）
1. **`RetryDef`**：仅当 `birth_epoch == schema_epoch`（原因为 `StaleDef`、`StaleFrameCall` 或交互式占位挂起 `TodoReached`）且新定义 `Def_valid`、`abi_hash` 匹配时启用（支持边运行边热补 `todo` 分支后原地继续执行！）。
2. **`SupplyValue`**：仅当 `birth_epoch == schema_epoch` 且挂起点返回类型闭合具体（或具 `TypeRep`）时启用。
3. **`AbortTask`**：始终启用，经 `cancel_raw_k` 按 LIFO 逆序触发挂起纤程栈上全部 `Scope` 的 `On_abort` 与 `Always` 清理链。

---

## 3. `#[state]` 准入边界与 `#[migrate(T)]` 精化分类演进（`State_store`）
1. **`StateValue` 静态准入**：仅限闭合一阶不可变数据（标量、`Nat`、`String`、`ImmBytes`、元素递归满足 `StateValue` 的不可变 `Array` / `Vec n` / `List` / 多元组 / 一阶 `struct` / `enum`、非装箱数值 `FlatArray` / `Tensor`、`Json` 及实现 `Rebuildable` 的持久化 `Set` / `Map`）；**静态禁止函数闭包、`Slice`（防止持留大底数组切片泄漏）、一切以 `Region` 索引的 `Local s` 局部可变/生命周期句柄（`Cell`、`Ref`、`MutBuf`、`MutArray`、`MutVec`、`MutMap`、`MutSet`、`MutTensor`、`Scope`、`Boundary`、`Task`、`Continuation`）、`Bytes`、`Async.Mutex`/`Queue`/`Promise`、`Domain`、`Channel`、`AnyBox` 与 `SendAnyBox`**。
2. **四分支演进**：哈希未变 $O(1)$ 保留；`non_reverifiable_hash` 变需显式 `#[migrate(T)]`；仅 `reverifiable_hash` 变自动重验 `check_invariants`；`layout_hash` 变按「显式 `#[migrate(T)]` → 同名字段/默认值自动迁移 + `check_invariants` → `MigrationPrompt`」升级。

---

## 4. 编辑器无关 JSON-RPC 2.0 会话协议全表（共 9 项方法/通知）

| RPC 方法 / 通知 | 方向 | 请求参数 Schema | 响应结果 / 行为契约 |
| :--- | :---: | :--- | :--- |
| `kernel/evalDef` | C → S | `{ file: string, defName: string, source: string }` | 快照重检 SCC 与受影响图；返回 `{ committed: bool, updated: string[], stale: Diagnostic[], errors: Diagnostic[], schemaEpoch: int }` |
| `kernel/reloadModule` | C → S | `{ file: string, source: string }` | 增量比对整模块声明，按 §3 升级 `#[state]` 与 `schema_epoch`（不隐式重跑 `run`） |
| `kernel/restartEntry` | C → S | `{ file: string, args?: string[] }` | 若存在旧入口纤程则先触发安全取消析构，随后以最新 `schema_epoch` 与已迁移 `State_store` 启动 `run` 入口纤程 |
| `kernel/evalExpr` | C → S | `{ modulePath: string[], exprSource: string }` | 以最新 `schema_epoch` 创建评估纤程在目标模块作用域求值，返回 `{ valueRepr: string, typeRepr: string }` |
| `kernel/inspectState` | C → S | `{ modulePath?: string[], stateName?: string }` | 列出存活 `#[state]` 槽结构化视图、`contractHash` 与当前 `schemaEpoch` |
| `kernel/resetState` | C → S | `{ stateSym: string }` | 重新求值该 `#[state]` 最新 `init_expr` 覆盖当前槽值 |
| `kernel/setTrace` | C → S | `{ targetSym: string, enabled: bool }` | 原子切换 `SymCell.trace_hook` 无侵入追踪调用与耗时 |
| `kernel/suspended` | S → C | `{ suspensionId: int, birthEpoch: int, schemaEpoch: int, reason: string, stack: Frame[], restarts: RestartDesc[] }` | 异步通知某纤程原地挂起；每个 `RestartDesc` 含 `{ id, kind, enabled: bool, expectedType?: string }` |
| `kernel/invokeRestart` | C → S | `{ suspensionId: int, restartId: string, argExpr?: string }` | 校验 `birthEpoch == schemaEpoch` 与 §2 类型条件后执行选定恢复或 `AbortTask` |
