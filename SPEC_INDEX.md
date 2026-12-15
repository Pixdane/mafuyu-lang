# Mafuyu v2 分层实现总纲（Agent Handoff Master Spec）

> **唯一权威规范源**：本文件（`SPEC_INDEX.md`）与 `spec/` 目录下的五份分层规范及实测文法 `spec/mafuyu_v2.mly` 构成 Mafuyu v2 的唯一权威设计源。早期过渡草稿已移除；第一代实现与历史反例归档于 `../archive/` 与 `../mafuyu/`。

---

## 一、 全局单向编译与运行管线（Strict Pass Pipeline）

```mermaid
flowchart TD
    Src[".mf 源码文件"] --> L1["Layer 1: Sedlex Lexer + Menhir --strict LR(1) Parser<br/>(Surface_ast)"]
    L1 --> R1["Layer 1: Script_wrap + Renamer + Auto-Implicits + Dep_dag<br/>(Resolved_ast + 全局唯一 Symbol.t)"]
    R1 --> E2["Layer 2: 双向 QTT 推演器 + 常数偏移 NbE + HKT 脊柱合一 + 代入稳定效应行 + LYG 模式编译<br/>(显式有类型 Core_ir)"]
    E2 --> LINT["Layer 2 可信计算基: Core_lint + Nbe + Positivity + Totality + Decide<br/>(核验类型、前束宇宙、{0, ω} 擦除边界、分离的正性/型变与 CMatch 穷尽见证)"]
    LINT --> ER["Layer 3: 保求值时机 {0} 擦除 + 严格从左到右效应 ANF<br/>(Anf_ir)"]
    ER --> VM["Layer 3A: Live 寄存器字节码 VM + 词法切片 Fiber-Local evv<br/>(mafuyu live / repl, 单 Atomic.t 版本快照 + 纤程 birth_epoch)"]
    ER --> ML["Layer 3B: OCaml 5 代码生成器 + 词法切片 Fiber-Local evv<br/>(mafuyu build -> ocamlopt 原生类型 + 受控擦除边界)"]
    VM <--> K4["Layer 4: Live Kernel 协调器、schema_epoch 全契约守卫、state 迁移与 JSON-RPC"]
```

---

## 二、 分层规范文档导航

| 规范文件 | 负责层级与目录 | 上游输入契约 | 下游输出契约 |
| :--- | :--- | :--- | :--- |
| [spec/01_SYNTAX_AND_FRONTEND.md](spec/01_SYNTAX_AND_FRONTEND.md)<br>+ [spec/mafuyu_v2.mly](spec/mafuyu_v2.mly) | **Layer 1：词法、实测 LR(1) 文法与 `Renamer`**<br>`compiler/lib/syntax/`、`compiler/lib/resolve/` | UTF-8 源码文本 | `literal`、`Surface_ast`、`Symbol.t`、`Resolved_ast.modul`、`Dep_dag.t` |
| [spec/02_CORE_IR_AND_TYPING.md](spec/02_CORE_IR_AND_TYPING.md) | **Layer 2：QTT 核心、代入稳定效应行与可信基**<br>`compiler/lib/core/`、`compiler/lib/elab/` | `Resolved_ast.modul` + `Dep_dag.t` | 经 `Core_lint`（6 项规则）+ `Positivity` + `Totality` 校验的 `Core_ir.modul` |
| [spec/03_LOWERING_AND_BACKENDS.md](spec/03_LOWERING_AND_BACKENDS.md) | **Layer 3：保时机 `0` 擦除、词法 `evv` 与双后端**<br>`compiler/lib/lower/`、`compiler/lib/vm/`、`compiler/lib/ocaml_backend/` | `Core_ir.modul` | `Anf_ir.modul` → Live VM 映像 **或** OCaml 5 `.ml` / 原生二进制 |
| [spec/04_LIVE_KERNEL_AND_PROTOCOL.md](spec/04_LIVE_KERNEL_AND_PROTOCOL.md) | **Layer 4：活内核并发模型、`schema_epoch` 与 RPC**<br>`compiler/lib/kernel/`、`compiler/lib/rpc/` | 增量编辑与会话 RPC 事件 | 单 `Atomic.t` `def_version`、宿主 I/O 安全点、五道代际闸门与 9 项 RPC |
| [spec/05_INTRINSICS_AND_STDLIB.md](spec/05_INTRINSICS_AND_STDLIB.md) | **Layer 5：打洞原语、`Lang_item`、纯标准库与元编程**<br>`compiler/lib/intrinsics/`、`stdlib/` | `Intrinsic_id` & `Lang_item` | `Core.Prim`、`Core.Prelude`、`Trait 1` `FAM`、`Data.*`、`Effect.*`、`Code a` 与构造式 `Meta` |

---

## 三、 代码仓目录结构（OCaml 5 + Dune 3.20）

```text
v2/
├── SPEC_INDEX.md
├── spec/
│   ├── mafuyu_v2.mly              # 经 menhir --table --strict 零冲突与 35 条探针实测的权威文法
│   ├── 01_SYNTAX_AND_FRONTEND.md
│   ├── 02_CORE_IR_AND_TYPING.md
│   ├── 03_LOWERING_AND_BACKENDS.md
│   ├── 04_LIVE_KERNEL_AND_PROTOCOL.md
│   └── 05_INTRINSICS_AND_STDLIB.md
├── runtime/                       # mafuyu_runtime（Zarith Nat、词法 evv、Continuation、Channel、Erased_boundary）
├── compiler/
│   ├── lib/
│   │   ├── common/                # Span, Literal, Symbol, Diagnostic, Dep_dag
│   │   ├── syntax/                # Lexer (sedlex), Parser (menhir --strict), Surface_ast, Pprint
│   │   ├── resolve/               # Script_wrap, Renamer, Resolved_ast
│   │   ├── core/                  # Core_ir, Core_lint, Nbe, Intrinsic_id, Lang_item
│   │   ├── elab/                  # Unify, Eff_infer, Pattern_elab, Positivity, Totality, Trait_db, Decide, Elaborate
│   │   ├── lower/                 # Erase, Anf_ir, Anf
│   │   ├── vm/                    # Bytecode, Vm_eval, Sym_cell, Ffi_bridge
│   │   ├── ocaml_backend/         # Ocaml_emit, Build_driver
│   │   ├── kernel/                # Live_graph, State_store, Migrate_engine, Restart_mgr
│   │   └── rpc/                   # Live_protocol, Repl
│   ├── bin/                       # mafuyu {run, eval, build, test, live, repl, fmt, expand}
│   └── test/                      # 正负验收判例、CoreLint 自检测试与 VM/Native 预期值一致差分 Fuzz
└── stdlib/
    ├── Core/                      # Prim.mf -> Types.mf -> (Data.*) -> Prelude.mf, Meta.mf
    ├── Data/                      # Option, Result, List, String, Validation, Set, Map, ImmBytes, AnyBox, Json
    ├── Effect/                    # State, Reader, Writer, Fail, Abort, Scope
    └── Sys/                       # Io, Fs, Env, Net, Clock, Domain, Channel, Cli
```

---

## 四、 核心健全性与工程红线（可信计算基 TCB 与边界纪律）

1. **完整可信计算基（TCB）与关键不变量**：
   内存安全与擦除健全性由 **`Core_lint`**、**`Nbe`**（常数偏移规范型规约器）、**`Positivity`**（独立维护「子类型型变 `variance`」与「归纳严格正性 `positivity`」两套摘要，双重逆变 `(a -> Bool) -> Bool` 虽协变但非严格正）、**`Totality`**（归纳传递子项递减，未通过者强制携带 `Div`）、**`Decide`**（无界 `Nat` 分支合取 QF-LIA）及 **`Erase`** 共同保障。
2. **保替换效应行与保时机 `QZero` 擦除**：
   - 子效应判据必须对开放尾变量的任意合法行替换保持成立：共享开放尾 `e` 时严禁在右侧凭空插入代数效应（`[| e] <= [State String | e]` 必拒，须显式写 `maskEff`）；
   - 函数子类型严格要求 `b1.qty = b2.qty`；`QZero` 绑定箭头自身禁止携带任何计算效应（`b.qty = QZero ==> eff = ∅`），运行期效应必须挂在 `QOmega` 参数箭头（如 `{0 n : Nat} -> Unit -[Io]-> Unit`）上，确保擦除既不破坏参数个数也不提前触发副作用。
3. **动态容器隔离与跨 Domain 全契约代际守卫**：
   - `AnyBox` 非 `Send` 且禁入 `state`；跨线程动态装箱必须使用静态要求 `Send a` 的 `SendAnyBox`（且 `TypeRep` 排除可变 `Bytes`）；`TypeId` 内嵌类型的完整 `type_contract_hash`；
   - 每个纤程在创建时刻固化不可变 `birth_epoch`（`Domain.spawn` 校验父代际并令子纤程继承父 `birth_epoch`）；任何名义类型的物理布局/精化契约变更，**或被 `Nbe` 在编译期展开过的纯全函数定义方程变更**，均递增全局 `schema_epoch`，在 `CALL_SYM`、`StateSlot` 读写、`Channel` 收发、`Domain.spawn` 与续延恢复五处统一拦截旧代际值与失效证明栈帧。

---

## 五、 分阶段交付里程碑与正/负必测门禁（M0 → M5）

- **Milestone 0（前端、实测 LR(1) 文法与 `Renamer` — 已具备派发条件）**：基于 [spec/mafuyu_v2.mly](spec/mafuyu_v2.mly) 构建解析器、`Pprint`、`Script_wrap`、`Renamer` 与 `Dep_dag`。
  - *正例门禁*：无前导 `|` 多分支枚举、`else let ...` / `else fn ...` / `else let* ...`、`if c then x else y; z` 解析为 `(if ...); z`、23 个关键字作显式字段名 `{ in = 1, state = 2 }`、`foldl (+) 0 xs`、`let [rec] f x = ... in`、模块级可选 `let rec`、`2 ** -1`、`handle e with State Int { ... }`、`| [x]-> e`、`x - [1]` 全部正确解析，`[s|...|]` / `[sql|...|]` 准确提取标签名，且从零预编译摘要冷启动按无环 DAG（`Core.Prim` → `Core.Types` → `Data.*` → `Core.Prelude` → 用户模块）解析消解 `xs.map f` 无导入环报错。
  - *负例门禁*：首层/嵌套层 `let T = A | B in ...`、裸关键字字段缩写 `{ state }`、紧贴 `x -[1]`、算术内联无括号 `1 + if ...` 均被语法层拒绝；未绑定 `UIDENT` 在 `Renamer` 立即报错。
- **Milestone 1（QTT 依赖核心、代入稳定效应行、分离正性与可信基）**：落地 Layer 2 全套推演与 `Core_lint` 6 项核验。
  - *正例门禁*：① `append : Vec m a -> Vec n a -> Vec (m + n) a`、代入回归例 `65 + n ≡ Succ (64 + n)` 及含守卫 `CJoin` 的编译期规约 `guardFn False === "miss"`（`Refl`）通过；② 同一 `Option` 容器（及抽象 `Functor f =>` 参数）可同时对纯回调（结果效应 `[]`）与 `Io` 回调（结果效应 `[Io]`）调用 `map`；③ 全称多态 `State.modify`、`withStdoutAudit`、`withIsolatedAudit`、`Float` 除余 `5.0 % 2.0 == 1.0`（效应 `[]`）、依赖投影 `p.xs : Vec p.n Int` 及去掉 M5 `#[derive]` 后的 [05 §5 全景示例](spec/05_INTRINSICS_AND_STDLIB.md) 整段通过 `Core_lint`；④ 带守卫且后备行调用词法 `resume` 的 `ctl` 子句、`List T` 归纳嵌套、`RoseTree` 互递归 `Eq`/`Ord`/`Show`、`Functor`/`Applicative`/`Monad : (Type -> Type) -> Trait 1` 及 `v : Void` 空匹配通过。
  - *负例必拒*：① 开放行 `[| e] <= [State String | e]`、裸 `State.modify`、以及抽象变量 `maskEff @h body` 被拒；② 带 `#[fundep("a -> e")]` 的 `DivMod` 上重复声明 `impl DivMod Float []` 与 `impl DivMod Float [Io]`、或声明输出行未受输入决定的 `impl DivMod MyNum e` 均被拒绝；③ `(0 n : Nat) -[Io]-> Unit` 及 `(0 n : Nat) -> Nat <= (n : Nat) -> Nat` 被拒；④ `D a = { run : (a -> Bool) -> Bool }; Bad = | Mk (D Bad)` 被拒；⑤ 外层 `ctl` 内嵌 `Tick` 操作子句或内嵌 `Ctl_detached` 的 `body`/`ret_body` 引用词法 `resume` 被拒；⑥ 擦除字段或依赖字段的三参数 `HasField` 及 `-5 : Nat` 被拒；⑦ 高阶发散 `coerce bogus`、`Vec Zero a` 空匹配、`Knot`、`Int` 上 `x < x + 1` 全部被拒。
- **Milestone 2（保时机 `0` 擦除、词法 `evv`、双模式 `ctl` 与 Live VM）**：落地 `Erase`、`Anf`、`parent_evv` 词法切换、`primRunState` 与 `Continuation`。
  - *必测门禁*：① `{0 n : Nat} -> Unit -[Io]-> Unit` 仅构造不调用打印 `0` 次，调用两次打印 `2` 次；② `{ b = tick "b", a = tick "a" }` 输出 `"ba"`，对位点调用 `(makeT ()).use (makeArg ())`（其中 `T.use : Int -> T -> Unit`）严格按源码序先求值接收者输出 `"RA"`，左偏 `Some 1 <|> sideEffect ()` 不预求值右支；③ 外层 `State Int` → 中间 `Audit` → 内层 `State String` 调用 `Audit.record` 更新外层整数；④ 词法 `ctl` 子句不调用 `resume` 直接返回 `42`（被放弃续延挂有 `defer`）时，底层资源恰好关闭一次**且调用者正常收到返回值 `42`**（`cancel_raw_k` 捕获本次 `Eff_aborted_unwind` 哨兵而不触发 `Fun.Finally_raised`），默认构建与 `-noassert` 构建一致。
- **Milestone 3（OCaml 5 原生后端、`SendAnyBox` 隔离与差分 Fuzz）**：落地 `Ocaml_emit`、`mafuyu build`、`Send`/`SendFn`/`SendAnyBox` 与 `extern` 沙箱。
  - *必测门禁*：VM vs Native `QCheck` 差分 Fuzz 全绿；*负例必拒*：用户 `extern` 漏写 `PrimIo` 报错、`mafuyu eval` 调 `PrimIo` 被拒、`Bytes` 及普通 `AnyBox` 跨 `Domain.spawn` 捕获被拒、`SendAnyBox` 装箱 `Bytes` 被拒。
- **Milestone 4（Live Kernel 宿主 I/O 安全点、`CALL_SYM` 代际校验与粘性 `epoch_unfolded_defs`）**：落地 `Live_graph`、单 `Atomic.t` `SymCell`、`State_store` 与 9 项 RPC（含 `kernel/restartEntry`）。
  - *必测门禁*：①a/①b 互递归环拒绝/升级双门禁通过；② 主纤程阻塞于 `Net`/`Io`/`Channel` 宿主安全点时，`evalDef` 亚毫秒热更兼容逻辑并在下一次唤醒即时生效；③ `limit () = 1` 曾在旧 `work` 类型检查中展开，无论旧 `work` 挂起还是正在工作 `Domain` 上持续运行，也无论单次提交还是分两次提交（先删 `limit => work` 边、再改 `limit () = 0`），旧 `work` 在 `CALL_SYM` 处均被确定性拦截；④ 旧任务登记 `defer release fd` 后挂起，**期间先经 `reloadModule` 修改 `release` 的参数签名（同代际内未推进 epoch），再修改无关类型推进 `schema_epoch`**，执行 `AbortTask` 时析构帧凭登记时刻捕获的持久化代码修订表 `captured_world` 准确调回原签名旧版 `release` 使资源**恰好关闭一次**，同时严禁向新代 `StateSlot` 写回旧值；⑤ 状态槽 `port = 80`、旧帧持 `{ port = 8080 }` 时收紧 `port <= 1024` 阻止旧帧写回。
- **Milestone 5（直接 `comptime` 常量固化 + 两层元编程 `Code a` / `Meta` 与自举 `#[derive]`）**：落地免 `Lift` 的编译期值固化 `comptime expr`（`ComptimeVal` + `reifyCode`）、`[|...|]`、QuasiQuote、构造式 `Meta` AST API 与标准库自举 `#[derive(Eq, Ord, Show, Json, CliInput)]`（对嵌套归纳类型自动生成互递归辅助组）。
  - *必测门禁*：① 内部使用 `~>` 循环与 `runLocalRef` 局部可变数组的 `comptime (buildCrcTable 256)` 在编译期直接固化为 `eff = ∅` 的静态纯常量且修改算法触发增量重算；② `fn x -> comptime (x + 1)` 引用运行期局部变量、或 `comptime (hostPid ())` 含 `PrimIo` 均在编译期被静态拒绝。
