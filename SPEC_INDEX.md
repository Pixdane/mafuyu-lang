# Mafuyu v2 分层实现总纲（Agent Handoff Master Spec）

> **唯一权威规范源**：本文件（`SPEC_INDEX.md`）与 `spec/` 目录下的五份分层规范及实测零冲突文法 [spec/mafuyu_v2.mly](spec/mafuyu_v2.mly) 构成 Mafuyu v2 的唯一权威设计源（已完整合龙「11 硬保留字 + 7 个 Unicode 同义词 + 大括号/缩进可选 + `forall`/`->[...]` 签名体系」与「黄金三角 Effect 2.0 + `Async`/`Thread` 双层并发架构」）。早期过渡草稿已移除；第一代实现与历史反例归档于 `../archive/` 与 `../mafuyu/`。

---

## 一、 全局单向编译与运行管线（Strict Pass Pipeline）

```mermaid
flowchart TD
    Src[".mf 源码文件"] --> L1["Layer 1: Sedlex Lexer (含 7 个 Unicode 词法同义词) + 确定性布局后置遍 + Menhir --strict LR(1) Parser<br/>(11 硬保留字 + 2 软关键字 -> Surface_ast)"]
    L1 --> R1["Layer 1: Script_wrap + Renamer + 强校验 Annotation + 前缀锚定 forall / Auto-Implicits + Dep_dag<br/>(Resolved_ast + 全局唯一 Symbol.t)"]
    R1 --> E2["Layer 2: 双向 QTT 推演器 + 火三角分离 NbE + HKT 合一 + 二元效应行开行拓宽 + LYG 模式编译<br/>(显式有类型 Core_ir + 原生多效应平铺 CHandle 四档标定)"]
    E2 --> LINT["Layer 2 可信计算基: Core_lint + Nbe + Positivity (含 SEffect/STrait 与逆变 Scope) + Totality + Decide<br/>(核验类型、前束宇宙、{0, ω} 擦除边界、zip_longest 效应并、异参 CMask、Scope.adopt 唯一脱离与 CMatch 穷尽)"]
    LINT --> ER["Layer 3: 保求值时机 {0} 擦除 + 严格从左到右效应 ANF (含 handle + \\: 零闭包融合)<br/>(Anf_ir)"]
    ER --> VM["Layer 3A: Live 寄存器字节码 VM + 平铺四档 handle 降级 + Scope 不可取消护盾 + 单核 Async 调度器<br/>(mafuyu live / repl, 单 Atomic.t 版本快照 + 纤程 birth_epoch)"]
    ER --> ML["Layer 3B: OCaml 5 代码生成器 + 词法切片 Fiber-Local evv<br/>(mafuyu build -> ocamlopt 原生类型 + 受控擦除边界)"]
    VM <--> K4["Layer 4: Live Kernel 协调器、六大系统效应静默安全点、跨代挂起纤程清扫与 JSON-RPC"]
```

---

## 二、 分层规范文档导航

| 规范文件 | 负责层级与目录 | 上游输入契约 | 下游输出契约 |
| :--- | :--- | :--- | :--- |
| [spec/01_SYNTAX_AND_FRONTEND.md](spec/01_SYNTAX_AND_FRONTEND.md)<br>+ [spec/mafuyu_v2.mly](spec/mafuyu_v2.mly) | **Layer 1：词法布局、实测 LR(1) 文法与 `Renamer`**<br>`compiler/lib/syntax/`、`compiler/lib/resolve/` | UTF-8 源码文本 | `literal`、`Surface_ast`、`Symbol.t`、`Resolved_ast.modul`、`Dep_dag.t` |
| [spec/02_CORE_IR_AND_TYPING.md](spec/02_CORE_IR_AND_TYPING.md) | **Layer 2：QTT 核心、二元效应行与可信基**<br>`compiler/lib/core/`、`compiler/lib/elab/` | `Resolved_ast.modul` + `Dep_dag.t` | 经 `Core_lint`（6 项规则）+ `Positivity` + `Totality` 校验的 `Core_ir.modul` |
| [spec/03_LOWERING_AND_BACKENDS.md](spec/03_LOWERING_AND_BACKENDS.md) | **Layer 3：保时机 `0` 擦除、平铺四档 `handle`、`Scope`/`Async` 与双后端**<br>`compiler/lib/lower/`、`compiler/lib/vm/`、`compiler/lib/ocaml_backend/` | `Core_ir.modul` | `Anf_ir.modul` → Live VM 映像 **或** OCaml 5 `.ml` / 原生二进制 |
| [spec/04_LIVE_KERNEL_AND_PROTOCOL.md](spec/04_LIVE_KERNEL_AND_PROTOCOL.md) | **Layer 4：活内核并发模型、`schema_epoch` 与 RPC**<br>`compiler/lib/kernel/`、`compiler/lib/rpc/` | 增量编辑与会话 RPC 事件 | 单 `Atomic.t` `def_version`、静默安全点、五道代际闸门与 9 项 RPC |
| [spec/05_INTRINSICS_AND_STDLIB.md](spec/05_INTRINSICS_AND_STDLIB.md) | **Layer 5：打洞原语、黄金三角标准库、`Async`/`Thread` 与元编程**<br>`compiler/lib/core/`、`stdlib/` | `Intrinsic_id` & `Lang_item` | `Core.Prim`、`Core.Prelude`、`FAM`、`Data.{Array,MutVec,Vec,View,Map,...}`、`Numeric.Tensor`、`Control.{Local,Scope,Cell,Loop,Boundary,Fail,Reader,Par}`、`Sys.*`、`Meta` |

---

## 三、 代码仓目录结构（OCaml 5 + Dune）

```text
v2/
├── SPEC_INDEX.md
├── spec/
│   ├── mafuyu_v2.mly              # 经 menhir --table --explain --strict 零冲突实测通过的权威文法
│   ├── 01_SYNTAX_AND_FRONTEND.md
│   ├── 02_CORE_IR_AND_TYPING.md
│   ├── 03_LOWERING_AND_BACKENDS.md
│   ├── 04_LIVE_KERNEL_AND_PROTOCOL.md
│   └── 05_INTRINSICS_AND_STDLIB.md
├── runtime/                       # mafuyu_runtime（Zarith Nat、词法 evv、Scope 清理链、Async 单核轮询器、Domain/Channel、Erased_boundary）
├── compiler/
│   ├── lib/
│   │   ├── common/                # Span, Literal, Symbol, Diagnostic, Dep_dag
│   │   ├── syntax/                # Lexer + Layout (sedlex), Parser (menhir --strict), Surface_ast, Pprint
│   │   ├── resolve/               # Script_wrap, Renamer (强校验 Annotation + forall 前缀锚定 + 伴生表), Resolved_ast
│   │   ├── core/                  # Core_ir, Core_lint, Nbe, Intrinsic_id, Lang_item
│   │   ├── elab/                  # Unify, Eff_infer, Elab_control, Pattern_elab, Positivity, Totality, Trait_db, Decide, Elaborate
│   │   ├── lower/                 # Erase, Anf_ir, Lower_anf
│   │   ├── vm/                    # Bytecode, Vm_eval, Sym_cell, Ffi_bridge
│   │   ├── ocaml_backend/         # Ocaml_emit, Build_driver
│   │   ├── kernel/                # Live_graph, State_store, Migrate_engine, Restart_mgr
│   │   └── rpc/                   # Live_protocol, Repl
│   ├── bin/                       # mafuyu {run, eval, build, test, live, repl, fmt, expand}
│   └── test/                      # 正负验收判例、CoreLint 自检测试与 VM/Native 预期值一致差分 Fuzz
└── stdlib/
    ├── Core/                      # Prim.mf -> Types.mf -> (Data.* / Control.*) -> Prelude.mf, Unsafe.mf, Effect.mf, Meta.mf
    ├── Data/                      # Array, MutVec, Slice, Vec, View, Option, Result, List, String, Validation, Set, Map, TreeMap, MutMap, MutSet, ImmBytes, AnyBox, Rebuildable, Json
    ├── Numeric/                   # FlatArray, Tensor（32/64 字节对齐无装箱 Bigarray + QTT 形状免越界 SIMD/BLAS 内核）
    ├── Control/                   # Local, Scope, Cell, Loop, Boundary, Fail, Reader, Stream, Par
    └── Sys/                       # Console, Fs, Env, Net, Clock, Async, Thread, Cli
```

---

## 四、 核心健全性与工程红线（可信计算基 TCB 与边界纪律）

1. **完整可信计算基（TCB）与火三角分离不变量**：
   内存安全与擦除健全性由 **`Core_lint`**、**`Nbe`**（`delta_eligible` 严格限定于纯结构化 $\beta\delta\iota$ 子集，将含 `CHandle`/`CMask`/`Local`/`Scope`/`Cell`/`Mut*`/`Unsafe` 的纯函数保持为刚性全局中性头，闭项计算交由限步 `comptime` VM）、**`Positivity`**（覆盖 `SType`/`SEffect`/`STrait` 的严格正性检查，并登记 `Array`/`Continuation`/`Scope` 等内置不透明原语极性）、**`Totality`**（对称四箭头 `->`/`~>`/`->[E]`/`~>[E]`、分层无闭包 $\text{no\_local\_closure}(s, \tau)$ `Cell.new`/`MutArray.*` 与树状 `Async` 免 `Div`、`Ref.new`/`Loop.run`/`Promise`/`Queue` 诚实带 `Div`）、**`Decide`**（无界 `Nat` 分支合取 QF-LIA）及 **`Erase`** 共同保障。
2. **二元效应行、参数化 `Local s` 词法吸附、原生平铺 `CHandle` 与保时机 `QZero` 擦除**：
   - 效应行分解为 6 类零槽物理标记集 $\mathcal{M} = \{\text{Div}, \text{Local } s, \text{Thread}, \text{LiveState}, \text{Unsafe}, \text{FFI}\}$（全量集合单调包含，支持内外嵌套 `[Local s_in, Local s_out]` 并存与未决 `Local ?s` 最内层词法吸附）与环境代数效应栈 $\mathcal{A}$（按位 `zip_longest` 前缀并、开行拓宽、支持异参同构造头的 `CMask(skip)` 位置遮罩）；
   - `CHandle` 原生承载多效应平铺束，共享单一词法外层 `parent_evv` 与出口变换 `ret_body`，且 `HTier_tail_ops` 不受 `ret_body` 是否恒等限制；
   - `forall` 绑定固定为 `QZero`（100% 省略 `0`），`QZero` 绑定箭头自身禁止携带任何计算效应（`b.qty = QZero ==> eff = ∅`）。
3. **双层并发（单核 `Async` + 多核 `Thread`/`Par`）、`Unsafe` 双闸门与跨 Domain 代际守卫**：
   - 单核 `Async` 纤程严格钉死当前 `Domain`（免 `Send`、绑定 `Scope` LIFO 先停子纤程后关资源、取消哨兵与 `Fail` 物理隔离防误吞、清理期自动开启不可取消保护罩）；多核 `Thread` / `Par` 经 `Send` + `SendFn` 静态根除数据竞争并按连续切片分块工作窃取，二者正交构成 Share-Nothing Thread-per-Core 架构；
   - 所有裸 `extern` 与 `Bytes` 强制携带 `Unsafe`，仅能经 `Unsafe.pure` 或 `Unsafe.io`（降级为 `FFI`）消解；`LiveState`、`Local s` 与 `Unsafe` 静态禁入 `SendFn`。

---

## 五、 分阶段交付里程碑与正/负必测门禁（M0 → M5）

- **Milestone 0（11 硬保留字 + 7 Unicode 同义词前端、词法布局后置遍、实测 LR(1) 文法与 `Renamer`）**：基于 [spec/mafuyu_v2.mly](spec/mafuyu_v2.mly) 构建 `Lexer` + `Layout`、`Parser`、`Pprint`、`Script_wrap`、`Renamer` 及 `Dep_dag`。
  - *正例门禁*：大括号与缩进块等价、`\:` / `λ:` 三态、7 个 Unicode 同义词（`∀s.Scope s e`、`f ∘ g`、`≤ ≥ ≡ ≠`、`λx ->`）、紧贴解引用 `*x`/`*state.count`/`vec.push *x` 与一等赋值 `:=`/`+=`/`-=`/`*=`、统一序列切片模式 `[h, ..t]`/`[..init, last]`、前缀锚定 `forall` + 剩余变量自动泛化、`->[...]` / `~>[...]` 与省 `Unit` 前缀箭头、`..e` / `..TxEffs` 效应包展开、`SendFn (...)` / `Continuation s (...)` 包裹箭头糖、平铺多效应 `handle`、11 硬保留字作显式字段名 `{ let = 1, handle = 2, forall = 3 }` 及 `x - [1]` / `x-[1]` 减法接容器无冲突解析全部通过。
  - *负例门禁*：硬保留字作变量 `let forall = 1` 或裸缩写 `{ handle, }`、旧式 `{ cfg with port = 9090 }`、模糊占位符 `(_ + 1)`、未知或错位 `#[attr]`、未绑定 `UIDENT` 均被静态拒绝。
- **Milestone 1（QTT 依赖核心、二元效应行、原生平铺 `CHandle` 与可信基）**：落地 Layer 2 全套推演与 `Core_lint` 6 项核验。
  - *正例门禁*：① 物理指针同构 `Vec n a` 双向字面量 `[1, 2, 3] : Vec 3 Int` 与 `vecAppend`、`65 + n ≡ Succ (64 + n)` 通过；② `FAM` 容器多态映射与开行拓宽管道通过；③ 逆变 `Scope s [Fs, Console]` 传入 `Scope s [Fs]`、`Local.run \:` 免句柄 `Cell.new`/`MutVec`/`+=` 纯全函数累加、异参 `Effect.maskBehind @(Yield b)` 流转换 `Stream.map` 与 [05 §5 全景示例](spec/05_INTRINSICS_AND_STDLIB.md) 全段通过 `Core_lint`。
  - *负例必拒*：① `[..e] <= [Reader String, ..e]` 与抽象遮罩 `Effect.mask @h` 被拒；② 负自引用 `Effect` 及经逆变 `Scope` 偷渡的负出现被 `Positivity` 拒绝；③ 内层短命 `Reader` 清理闭包误挂外层 `Scope` 被拒；④ 脱离续体 `k` 未经 `sc.adopt k` 裸逃逸被 `Core_lint` 拒绝；⑤ `(0 n : Nat) ->[Console] Unit` 被拒。
- **Milestone 2（保时机 `0` 擦除、平铺四档 `handle`、`Scope` 护盾、`Async` 调度器与 Live VM）**：落地 `Erase`、`Lower_anf`、四档平铺 `CHandle`、`Scope` 与单核 `Async`（含 `Async.runTest`）。
  - *必测门禁*：① `forall (n : Nat). Unit ->[Console] Unit` 仅构造不调用打印 `0` 次；② `runWithCfg`（`Reader + Fail + return Ok`）中 `Reader` 保持 Tier 1 零纤程快路径；③ `Scope.run` LIFO 保证 `Async.spawn` 子纤程先于外层 `Sqlite s` 停止且清理期异步回滚不受外层超时取消打断，`Fail.catch` 绝不误吞 `Async.race` 取消哨兵；④ `Async.runTest` 0.1ms 虚拟时钟跑完 30s 超时竞速并在 `Promise` 互等时精准报 `DeadlockDetected`。
- **Milestone 3（OCaml 5 原生后端、`Unsafe` 双闸门、`Par` 分块并行与 SIMD 数值内核）**：落地 `Ocaml_emit`、`mafuyu build`、`Unsafe.pure`/`Unsafe.io`、`Send`/`SendFn`/`Par.map` 与对齐 `Bigarray` `Tensor` SIMD 微内核。
  - *必测门禁*：VM vs Native `QCheck` 差分 Fuzz 全绿；子 `Domain` 内独立运行 `Async` 循环通过；*负例必拒*：`Task s a`/`Async.Queue`/`LiveState`/`Local s`/`Unsafe`/`Bytes`/`Slice`/`AnyBox` 跨 `SendFn.mk` 捕获被拒。
- **Milestone 4（Live Kernel 六大系统效应安全点、主动清扫旧代挂起纤程与五道闸门）**：落地 `Live_graph`、`epoch_unfolded_defs`、`State_store` 与 9 项 RPC。
  - *必测门禁*：主核挂起百条 `Async` 连接时 `evalDef` 亚毫秒零断连热更；推进 `schema_epoch` 时主动清扫旧代挂起纤程并凭 `item.world` 恰好释放旧句柄一次，闸门 3 严禁旧代清理写回新代 `#[state]`。
- **Milestone 5（直接 `comptime` 常量固化 + 两层元编程 `Code a` / `Meta` 与自举 `#[derive]`）**：落地 `comptime expr`、`[|...|]`、QuasiQuote、构造式 `Meta` 与自举 `#[derive(Eq, Ord, Show, Json, CliInput)]`。
