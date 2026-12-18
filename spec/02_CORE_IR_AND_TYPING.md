# Layer 2 规范：QTT 依赖内核 `Core_ir`、可信核验基与双向推演器

> **所属模块**：`compiler/lib/core/`、`compiler/lib/elab/`
> **上游输入**：`Resolved_ast.modul` + `Dep_dag.t` + 已编译上游模块接口摘要
> **下游输出**：经可信计算基（`Core_lint` + `Nbe` + `Positivity` + `Totality` + `Decide`）100% 核验通过的 `Core_ir.modul`

---

## 1. 显式有类型内核表示（`Core_ir` — 完整 OCaml 类型契约）

```ocaml
type qty = QZero | QOmega

(** 前束宇宙层级表达式：默认 `Type` = LConst 0，`Type k` = LConst k，`forall (u : Level).` 绑定 LVar u *)
type level =
  | LConst of int
  | LVar   of Symbol.t
  | LSucc  of level
  | LMax   of level * level

type sort =
  | SType   of level              (* SType l1 <: SType l2 当 l1 <= l2 *)
  | STrait  of level              (* STrait l <: SType l *)
  | SEffect
  | SEffects
  | SLevel                        (* 仅允许出现在 QZero 前束 CPi 绑定中 *)

type binder_info = BExplicit | BImplicit | BDict

type impossibility_witness =
  | WDisjoint_ctor                (* NbE 刚性构造子头直接冲突，如 Succ m =?= Zero *)
  | WDecide_contra                (* Nat 线性算术不可满足矛盾，由 Core_lint 调 Decide 独立复核 *)

type binder = {
  var  : Symbol.t;
  qty  : qty;
  info : binder_info;
  ty   : tm;
}

and eff_row = {
  eff_items : tm list;            (* 每项种类为 SEffect：包含 6 类零槽物理标记与环境代数效应 CTyCon *)
  eff_tail  : Symbol.t option;    (* None = 闭合效应行；Some r = 开放行尾变量 r : SEffects *)
}

(** `handle` 按单个被消除 Effect 自动判定的四档快路径 *)
and handler_tier =
  | HTier_tail_ops                (* 所有操作分支在严格尾位置直接调用 `k expr`（或 KUnused），0 纤程分配 *)
  | HTier_abort                   (* 所有操作分支均未使用 `k`（出现次数 = 0，如 Fail.toResult），0 纤程分配 *)
  | HTier_ctl_scoped              (* 至少一分支非尾调用 `k`，每条路径直接调用 `k` <= 1 次且不逃逸 *)
  | HTier_ctl_detached            (* 至少一分支通过唯一合法通道 `Scope.adopt sc k` 收养续体 *)

(** 单个操作分支内续体参数 `k` 的静态使用形态 *)
and op_cont_mode =
  | KUnused                       (* 分支未使用 `k` *)
  | KTail     of Symbol.t * tm    (* 严格尾位置调用 `k : OpRet ->[..e] AnsTy` *)
  | KScoped   of Symbol.t * tm    (* 词法仿射续体 `k : OpRet ->[..e] AnsTy`（至多调用 1 次） *)
  | KDetached of Symbol.t * tm    (* 原始单次续体 `k : RawCont e OpRet AnsTy`，仅限传给 `Scope.adopt` *)

and tm =
  | CVar        of Symbol.t
  | CGlobal     of Symbol.t * level list
  | CSort       of sort
  | CEffRow     of eff_row
  | CLit        of literal
  (* 依赖函数类型：当 binder.qty = QZero 时，Core_lint 强制要求 eff_row 为严格空行 []！ *)
  | CPi         of binder * eff_row * tm
  | CLam        of binder * tm
  | CApp        of tm * qty * tm
  | CLet        of { var : Symbol.t; qty : qty; ty : tm; rhs : tm; body : tm }
  | CLetRec     of (Symbol.t * tm * tm) list * tm
  (* 二等尾位置跳转点（GHC Core 式 Join Points）：专供守卫模式回退共享，不产生闭包且兼容 KScoped 仿射计数 *)
  | CJoin       of { label : Symbol.t; params : (Symbol.t * qty * tm) list;
                     join_ty : tm; join_eff : eff_row; join_body : tm; rest : tm }
  | CJump       of Symbol.t * tm list
  | CTupleTy    of tm list
  | CTuple      of tm list
  | CTupleProj  of tm * int
  | CTyCon      of Symbol.t * level list * tm list
  | CDataCon    of Symbol.t * tm list * tm list
  | CStruct     of Symbol.t * tm list * tm list
  | CProj       of { target : tm; struct_sym : Symbol.t; field_idx : int }
  | CMatch      of { scrut : tm; scrut_ty : tm; motive : tm;
                     branches : c_branch list;
                     impossible_ctors : (Symbol.t * impossibility_witness) list }
  | CMatchLit   of { scrut : tm; ty : tm; cases : (literal * tm) list; default : tm }
  | CPerform    of { eff_sym : Symbol.t; eff_args : tm list; op_idx : int; args : tm list }
  (* 原生多效应平铺处理器束：共享同一词法外层 parent_evv 与同一出口变换 ret_body : body_ty -> ans_ty *)
  | CHandle     of { handlers : c_eff_handler list;
                     body : tm; body_ty : tm; ans_ty : tm;
                     ret_var : Symbol.t; ret_body : tm }
  (* 显式位置遮罩：skip = 0 对应 Effect.mask @E；skip = 1 对应 Effect.maskBehind @E *)
  | CMask       of { skip : int; eff_sym : Symbol.t; eff_args : tm list; body : tm }
  | CIntrinsic  of Intrinsic_id.t * level list * tm list

and c_branch = {
  ctor_sym   : Symbol.t;
  bound_vars : (Symbol.t * qty * tm) list;
  rhs        : tm;
}

and c_eff_handler = {
  tier     : handler_tier;
  eff_sym  : Symbol.t;
  eff_args : tm list;
  ops      : c_handler_op list;
}

and c_handler_op = {
  op_idx : int;
  params : (Symbol.t * tm) list;
  k_mode : op_cont_mode;
  body   : tm;
}
```

---

## 2. 逻辑一致性与内存安全可信基（`Totality` + `Positivity` + `Core_lint`）

### 2.1 对称四箭头、`Div` 推断协同与词法 `Local` / `Scope` / `Async` 停机边界（`Totality`）
1. **对称四箭头与 `Div` 自动推断三规则**：
   - `a -> b`（`a ->[] b`）与 `a ->[E, ..e] b` 为必停机全函数（`Add`、`Sub`、`Mul`、`Num`、`Eq`、`Ord`、`Show` 统一采用 `->`）；`a ~> b`（`a ->[Div] b`）与 `a ~>[E, ..e] b`（`a ->[E, Div, ..e] b`）为可能发散函数；
   - **未写类型签名时**：编译器对定义所在强连通分量（SCC）运行尺度变化停机检查（Size-Change Termination）；证出停机自动推为 `->` / `->[E]`，证不出自动推为 `~>` / `~>[E]`；
   - **显式标注 `->` / `->[E]` 但未过停机检查**：直接报编译期错误（定位未严格递减的递归调用点或含 `Div` 的子调用）；
   - **显式标注 `~>` / `~>[E]` 但函数体实际可停机**：由子效应包含 `[] <= [Div]` 合法放行，且对外严格保留签名声明的 `~>`。
2. **传递子项递减与不透明字典边界**：
   - `Totality` 追踪模式匹配建立的传递严格语法子项关系（`z < y < x`），但不穿透不透明高阶函数或 Trait 字典方法调用；嵌套归纳类型实现全函数 `Eq`/`Ord`/`Show` 时采用遍历容器脊柱的互递归辅助函数组。
3. **词法 `Local s` 族（免嵌套分层存储判据）与 `Async` 并发族的精确 `Div` 边界**：
   - **免 `Div` 全函数原语（$s \notin \text{FV}(\tau_{\text{elem}})$ 分层无环定理）**：
     - 两个词法消解入口 `Local.run : (forall s. ->[Local s, ..e] a) ->[e] a`（纯内存零指令沙箱）与 `Scope.run : (forall s. Scope s e ->[Local s, ..e] a) ->[e] a`（带运行时 LIFO 资源/并发监管器）**本身均为全函数 `->`（不强制引出 `Div`）**；
     - 平铺局部可变分配原语 `Cell.new`、`MutArray.empty`、`MutArray.make`、`MutArray.thaw` 在 `Elaborate` 与 `Core_lint` 中静态校验 **分层无闭包侧条件 $\text{no\_local\_closure}(s, \text{zonk } \tau)$**：递归剥离同区域内置纯值容器壳 `Cell s τ'`、`MutArray s τ'`、`MutBuf s` 后，要求内层载荷类型满足 $s \notin \text{FV}(\tau')$（既原生放行外层泛型 `b`、纯函数 `Int -> Int` 以及标准库用纯 `.mf` 组合 `Cell s (MutArray s a)` 实现的 `MutVec`/`MutMap`/`MutSet`，又严密拦截 `CPi` 自引用闭包与存在量化 GADT 伪装壳 `Hidden s`，零 Trait 约束、免嵌套且不引出 `Div`）；
     - `MutBuf s`（仅存标量字节）、`Boundary.run`（基于单次异常跳出，驱动有限序列 `Loop.forEach ... break`）以及树状结构化并发（`Async.both`、`Async.all`、`Async.race`、`Async.spawn` + `Task.await`）同样严格有向无环，保持全函数 `->`；
   - **必带 `Div`（`~>`）原语**：允许 $s \in \text{FV}(a)$ 以在当前作用域内任意构造自引用闭包或有环可变图的 `Ref.new : a ~>[Local s] Ref s a`、无界命令式循环 `Loop.run` / `Loop.withContinue`，以及可形成相互等待环的同核同步原语等待端（`Async.Promise.await`、`Async.Queue.pop`、`Async.Mutex.withLock`）强制携带 `Div`（`~>`）。

### 2.2 严格分离「子类型型变」与「归纳/效应严格正性」（`Positivity`）
模块接口摘要对每个名义构造器参数独立记录两项极性：
1. **`variance : Covariant | Contravariant | Invariant | Irrelevant`**（供 §3.3 `sub_ty` 使用）：
   - 穿过 `CPi` 参数左侧翻转极性；同时出现在正负两侧、可变引用、Trait 约束或 GADT 索引中为 `Invariant`；
   - **内置不透明原语类型的型变与严格正性登记**：
     - `Array a`：对 `a` 为 `(Covariant, StrictlyPositive)`（支撑玫瑰树 `Tree a = Node a (Array (Tree a))` 与 `Json` 归纳定义）；
     - `Scope s e`：对第 1 参数 `Region` 为 `(Invariant, NonStrictlyPositive)`，对第 2 参数 `Effects` 为 **`(Contravariant, NonStrictlyPositive)`**（$E_1 \preceq E_2 \implies \text{Scope } s \, E_2 \preceq \text{Scope } s \, E_1$，既支持宽环境 `Scope s [Fs, Console]` 直接传入 `Scope s [Fs]`，又静态拦截将依赖内层短命效应的清理闭包误挂到外层 `Scope`）；
     - `Continuation s ek a b` 与 `SendFn ek a b`：对结果 `b`（及 `ek`）为 `(Covariant, StrictlyPositive)`（支撑 `Pull s a r e` 归纳流游标），对输入 `a` 为 `(Contravariant, NonStrictlyPositive)`，对 `s` 为 `(Invariant, NonStrictlyPositive)`；
     - 其余可变槽与句柄原语（`Cell`、`Ref`、`MutArray`、`MutBuf`、`Boundary`、`RawCont`、`Domain`、`Channel`、`StateSlot`）：全部参数登记为 `(Invariant, NonStrictlyPositive)`。
2. **`positivity : StrictlyPositive | NonStrictlyPositive | Unused`**（供互递归定义合法性检查使用，**无双重否定抵消**）：
   - 参数一旦出现在任何 `CPi` 的参数类型 `binder.ty` 内、任何 `CPi` 的效应行 `eff_row` 内、或外部构造器的 `NonStrictlyPositive`（含 `Scope` 逆变 `Effects` 参数槽）位置，永久标记为 **`NonStrictlyPositive`**。
3. **覆盖 `SEffect` 与 `STrait` 的正性判定铁律**：
   - 互递归 SCC 严格正性检查同时覆盖 `SType`（`struct` / `enum`）、**`SEffect`** 与 **`STrait`**，静态拒绝 `Loop : Effect = { omega : Unit -> (->[Loop] Void) }` 等负自引用效应，封堵免 `let rec` 伪造纯 Y-组合子证出 `Void` 的通道。

### 2.3 `Core_lint` 的 6 项独立核验规则
1. **未决项零残留**：`Core_ir` 严禁含推演元变量或 `Hole`。
2. **QTT `{0, ω}` 纪律与 `QZero` 箭头零效应铁律**：
   - `QOmega` 运行期位置严禁引用 `QZero` 变量；`Effect` 声明中的所有操作参数律必须为 `QOmega`；
   - 一切类型位置、`CApp (f, QZero, arg)` 的 `arg`、`CLet { qty = QZero; rhs; ... }` 的 `rhs`、`CDataCon` 索引实参及模块级无参值定义右值，综合效应行必须严格为空 `eff = ∅`，**且在 `mode = Type`（一切类型与 `QZero` 擦除证明位置）中严禁出现交互式占位原语 `CIntrinsic (Debug_todo, ...)`**（杜绝以 `todo` 伪造擦除证明并被 `Erase` 静默抹除）；
   - **`QZero` 箭头纯度硬约束**：任何 `CPi (b, eff, ret)` 若 `b.qty = QZero`（如 `forall` 绑定或显式 `(0 pf : P) ->`），其自身箭头效应行 **`eff` 必须严格为空 `eff_items = [] && eff_tail = None`**（带擦除前置参数的效应函数必须后接至少一个 `QOmega` 参数，如 `forall (u : Level) (a : Type u). err ->[Fail err] a`）。
3. **前束分层累积宇宙校验**：
   - `CSort (SType l)` 属 `CSort (SType (LSucc l))`；`SLevel` 仅限前束 `QZero` 绑定；
   - `CPi (b, _, ret)` 属 `SType (LMax (l1, l2))`；名义结构体/`Trait`/`Effect` 成员字段类型层级满足 $l_{\text{field}} \le l_{\text{out}}$。
4. **二元效应行代数 $\mathcal{E} = (\mathcal{M}, \mathcal{A}, \text{tail})$、原生平铺 `CHandle` 与异参 `CMask(skip)` 判据**：
   将内部效应行分解为 **6 类零槽物理标记集** $\mathcal{M} \subseteq \{\text{Div}, \text{Local } s, \text{Thread}, \text{LiveState}, \text{Unsafe}, \text{FFI}\}$（其中 $\text{Local } s$ 按区域参数 $s$ 区分，同一效应行允许并存嵌套作用域标记 $\{\text{Local } s_{\text{in}}, \text{Local } s_{\text{out}}\}$）与 **环境代数效应栈** $\mathcal{A}$（异名构造子可交换，同名构造子保持从内到外的有序栈 $\pi_S(\mathcal{E}) = [S\,\vec{\tau}_0, S\,\vec{\tau}_1, \dots]$）：
   - **标记集全量单调包含**：无论闭尾或开尾，$\mathcal{E}_{\text{sub}} \preceq \mathcal{E}_{\text{sup}}$ 首先要求对全部 6 类标记执行 `List.for_all` 包含检查 $\mathcal{M}(\mathcal{E}_{\text{sub}}) \subseteq \mathcal{M}(\mathcal{E}_{\text{sup}})$（使 `[..e] <= [Local s, Div, ..e]` 与 `[Local s_out] <= [Local s_in, Local s_out]` 天然成立）；
   - **代数栈闭合子行（$\text{tail}(\mathcal{E}_{\text{sub}}) = \text{None}$）**：对每个 $S \notin \mathcal{M}$，$\pi_S(\mathcal{E}_{\text{sub}})$ 在 NbE 定义相等下是 $\pi_S(\mathcal{E}_{\text{sup}})$ 的前缀；
   - **代数栈开放子行（$\text{tail}(\mathcal{E}_{\text{sub}}) = \text{Some } r$）**：要求 $\text{tail}(\mathcal{E}_{\text{sup}}) = \text{Some } r$，且对每个 $S \notin \mathcal{M}$，$\pi_S(\mathcal{E}_{\text{sub}})$ 与 $\pi_S(\mathcal{E}_{\text{sup}})$ 长度相等且逐位定义相等（拒绝 `[..e] <= [Reader String, ..e]`）；
   - **顺序效应并（`row_union`）按位 `zip_longest`**：标记集取并集 $\mathcal{M}_1 \cup \mathcal{M}_2$，非标记栈对每个构造子 $S$ 按栈顶至栈底位置执行 **`zip_longest` 前缀对齐判等**（保留深层后缀，绝不误去重压扁 `[Reader Int, Reader Int]`，也不误合一异参栈层）；
   - **原生多效应平铺 `CHandle` 核验**：
     - `handlers` 非空，所有 `h_i.eff_sym` 互不相同且均非标记效应（$h_i.\text{eff\_sym} \notin \mathcal{M}$），每个 `h_i` 无遗漏覆盖该 `Effect` 声明的全部操作；
     - 核验 `body`（类型 `body_ty`）时，在安装点外层效应行 `outer.row` 栈顶同时压入全部 `CTyCon (h_i.eff_sym, [], h_i.eff_args)`；核验 `ret_body`（绑定 `ret_var : body_ty`，产出 `ans_ty`）以及**所有 `h_i.ops` 分支**（统一产出 `ans_ty`）时，均使用未压入任何 `h_i` 的同一个词法外层效应行 `outer.row`（平级分支互不拦截）；
   - **`CMask { skip; eff_sym; eff_args; body }` 异参位置遮罩判据**：
     - 要求 $skip \in \{0, 1\}$ 且 `eff_sym` 为静态已知的具体非标记名义 `Effect`（$eff\_sym \notin \mathcal{M}$）；
     - 外层效应行的 $\pi_{eff\_sym}(\text{ctx.row})$ 深度必须 $> skip$，且第 `skip` 个槽位元素必须与 `CTyCon (eff_sym, [], eff_args)` 定义相等（当 `skip = 1` 时，第 `0` 个槽位仅需同属构造头 `eff_sym` 而不要求类型实参相同——从而原生支撑 `Stream.map` 在 `[Yield a, Yield b, ..e]` 中保留第 `0` 层 `Yield a` 并遮罩第 `1` 层 `Yield b`！）。
5. **`CMatch` 穷尽性与不可达分支见证复核**：遗漏分支须由 `WDisjoint_ctor` 或 `Decide` 独立验证矛盾（`Void` 空匹配 `match v { | }` 合法通过）。
6. **`CHandle` 按效应独立四档纪律、二等 `CJoin` 兼容与 `Scope.adopt` 唯一脱离核验**：
   - **`CJoin` / `CJump` 二等尾调约束**：进入任何 `CLam`、`CLetRec`、`CHandle`（操作分支或含 `HTier_ctl_detached` 的主体/`ret_body`）时清空标签环境 $\Delta$；
   - 对 `CHandle.handlers` 中每一个单效应组 `h_i` 的 `tier` 独立复核：
     1. `HTier_abort`：`h_i.ops` 所有分支均为 `KUnused`；
     2. `HTier_tail_ops`：**不限制 `CHandle.ret_body` 是否恒等**！要求 `h_i.ops` 所有分支为 `KTail (k, _)`（或混有 `KUnused`）：其中 `KTail` 分支沿所有控制流叶子路径仅在严格尾位置以 `CApp (CVar k, QOmega, arg)` 出现且 `arg` 内不含 `k`（运行期原地向 `CPerform` 返回 `arg : op_ret`，待 `body` 正常结束时由外层统一执行一次 `ret_body` 完成 `body_ty -> ans_ty` 变换，使 `runWithCfg` 等平铺 `Reader + Fail + return Ok` 组合 100% 保持零纤程快路径！）；
     3. `HTier_ctl_scoped`：分支为 `KScoped`/`KTail`/`KUnused`，对每个 `KScoped (k, _)` 核验 `affine_count k Δ_cnt body <= 1` 且未进入任何闭包、递归或内嵌 `Detached` 区域；
     4. `HTier_ctl_detached`：对 `KDetached (k, _)`，`CVar k` 在整个分支体内的**唯一合法出现形态**是作为 `CIntrinsic (Scope_adopt, _, [sc; CVar k])` 的续体实参且仿射计数 `<= 1`。

---

## 3. NbE-`comptime` 火三角分离、Miller/HKT 合一与效应行推演

### 3.1 带燃料归一化、火三角分离与无阈值常数偏移 `Nat` 范式（`Nbe`）
`Nbe` 设置确定性归约燃料上限 **`max_nbe_steps = 50_000`**：
1. **`NbE` 与 `comptime` 火三角分离（`Core_env.delta_eligible`）**：
   - 一个顶层 `CGlobal`（或 `rhs` 满足 `eff = ∅` 的局部透明 `CLet`）可在类型等价检查中 $\delta$-展开，**当且仅当**它对当前模块透明可见、综合效应行为严格空集 `->[]`，**且其定义体属于纯结构化 $\beta\delta\iota$ 子集（不含 `CHandle`、`CMask`、`Local.*`、`Scope.*`、`Cell.*`、`Mut*`、`ImmBytes.build`、`Boundary.*`、`Unsafe.*` 及 `Debug_todo` 原语节点）**；
   - 不可变数组长度纯归约方程：`Nbe` 对定长数组字面量原语与拼接原语直接执行结构长度归约 $\text{immArrayLength}(\text{Imm\_array\_lit}\;[T; e_1, \dots, e_k]) \to k$ 与 $\text{immArrayLength}(\text{immArrayAppend}\;xs\;ys) \to \text{immArrayLength}(xs) + \text{immArrayLength}(ys)$；
   - 含有上述控制/局部状态/信任门原语的纯函数在 `NbE` 中保持为**刚性全局中性头 `VNeutral (HGlobal sym, spine)`**（绝不退化为丢弃环境的裸语法 `VStuck` 比较），闭项编译期求值统一交由限步纯沙箱 `comptime` VM 执行（触达原生 `.cmxs` `extern` 硬拦截）。
2. **无阈值的「常数偏移 + 中性项」`Nat` 范式（`VNat of Z.t * neutral option`）**：`Succ`、`natAdd`、`natSubSat` 在偏移表示上 $O(1)$ 折叠与比对。

### 3.2 Miller 模式合一、延后队列、HKT 脊柱拆解与宇宙求解（`Unify` — 零回溯）
名义构造头单射拆解、Miller 模式唯一赋解与作用域剪枝、非模式项确定性延后、HKT 名义构造子从右向左脊柱拆解（支撑 `FAM` 零注解推导）及宇宙层级最小常数默认化。

### 3.3 双向子类型、开行拓宽与一等平铺 `handle` 推演（`Eff_infer` & `Elab_control`）
1. **`..` 效应行展开与一等效应行字面量**：
   - `->[ ... ]` / `~>[ ... ]` 与期望种类为 `SEffects` 的方括号 `[ ... ]` 中：每个 `REff_spread expr`（`..e` 或 `..WebEffs Err`）按种类 `SEffects` 推演并展平拼接进当前 `eff_row`（最多允许 1 个未决开放行尾变量）；单小写变量简写 `->[e]`（当 `e` 未绑定为 `SEffect` 时）自动视为 `->[..e]`；其余 `REff_single expr` 按种类 `SEffect` 推演。
2. **开行拓宽（Open-Row Widening）与参数化 `Local s` 最内层词法吸附**：
   - `sub_eff [] [.. ?e]` 直接成功且保持 `?e` 开放不封口；
   - **嵌套 `Local` 保序并集（`join_eff_row`）**：无参标记（`Div`/`Thread`/`LiveState`/`Unsafe`/`FFI`）按构造头幂等去重；参数化标记 `Local s1` 与 `Local s2` **仅在两者参数定义相等或其中之一为可合一灵活元变量且另一方非冲突刚性变量时合并**——当两者为不同刚性作用域变量 `s_in ≠ s_out` 时并存保留 `[Local s_in, Local s_out]`，绝不强制合一内外层作用域；
   - **未决 `Local ?s` 作用域感知最内层词法吸附（`sub_eff_row act exp`）**：`Local.run` 与 `Scope.run` 始终将新作用域标记压在 `exp` 头部（`[Local s_in, Local s_out, ..]`）。当 `act` 含参数为未决元变量的 `Local ?s` 时，无论 `exp` 为闭合行还是灵活开尾行，若 `exp` 显式含至少一个 `Local`，优先将 `?s` 与 `exp` 中**满足 `s_k ∈ scope(?s)` 的最左侧（最内层词法块）** `Local s_k` 合一（`?s := s_k`：不逃逸内层时吸附至 `s_in`；返回给外层局部块时因外层返回元变量作用域已剪除 `s_in`，自动合法晋升至 `s_out`，同时仍 100% 阻断逃出最外层 `Local.run`！）；若外层无活跃 `Local` 且 `exp` 具有灵活尾 `?e`，则将 `Local ?s` 原样透传并入 `?e`（使顶层免句柄辅助函数自动泛化为 `forall s. ... ->[Local s] ...`）；
   - 闭合非空行 `act` 对灵活未决尾 `exp`（含尾元变量 `?e`）时，对已匹配头先完成参数合一后，剥离已覆盖项并将非空残余赋解 **`?e := residue @ [.. ?e_next]`**；声明组泛化收尾前将无约束自由尾元变量默认闭合为 `[]`。
3. **一等平铺 `handle` 的操作元数判定、原生多效应成束与自动四档推演（`Elab_control`）**：
   - 分支 `| Eff.op p_1 ... p_m k -> rhs` 的模式数必须等于 `op` 的显式 `QOmega` 参数数 $m_{\text{decl}}$ 加末尾 1 个续体模式 `k`；
   - 按父 `Effect` 构造子 `eff_sym` 分组（每组必须完备覆盖全部操作，禁止同一块重复消除同名 `eff_sym`；省略 `| return x ->` 时自动补齐恒等返回 `| return x -> x`）；
   - 直接推演产出单节点原生多效应 `CLam (thunk : Unit ->[E_1..E_n, ..e] BodyTy, CHandle { handlers = [h_1; ...; h_n]; body = CApp (thunk, ()); ... })`，并对每个 `h_i` 独立标定 `HTier_abort` / `HTier_tail_ops` / `HTier_ctl_scoped` / `HTier_ctl_detached`。

### 3.4 `Decide` 算术消解、`..` 展平/消重与源码序重证 `= decide`
`Decide` 执行至多 64 路布尔拆解与 `Nat` QF-LIA（将刚性中性 `Nat` 项如 `immArrayLength xs.raw` 视为非负原子变量 $\ge 0$，并自动采集作用域内 `QZero` 等式假设与可见 `QZero` 结构体精化字段如 `xs.sizeOk`）；记录构造与 `{ ..s, field = v }` 更新按源码序求值后重调 `Decide` 合成 `0` 精化证明。

---

## 4. 依赖模式编译、双向多态序列与全局相干 `Trait_db`（`elab/`）
1. **双向多态 `[...]` 容器字面量与零中间分配构造**：
   - **`Infer` 模式（无期望类型或期望类型为未决元变量）**：`[e_1, ..es, e_k]` 默认推演为一维连续不可变数组 **`Array a`**（无 `..` 时直接下降为变长定长分配原语 `Imm_array_lit`；含 `..` 展开时按连续定长段与展开段下降为 `immArrayAppend` 拼接，使 `NbE` 精确保留静态长度之和）；
   - **`Check` 模式（已知具体期望容器类型）**：直接按目标容器原语零中间 `List` 分配构造：
     - `Array a` / `Slice a`：直接构造底层连续不可变 `Array a`（`Slice a` 包装全区间零拷贝视图）；
     - `Vec n a`：构造 `raw : Array a` 并调用 `Decide` / `Nbe.conv` 静态核验字面量静态展开长度与索引类型 `n` 命题相等（长度不符直接在字面量 `Span` 报错）；
     - `List a`：直接展开为 `Cons` / `Nil` 链；
     - 其他实现 `FromArrayLit c elem` Trait 的容器（如 `Set a`、元素为 `(k, v)` 的 `Map k v`、`FlatArray a`）：直接喂入连续数组切片批量瞬态构建。
2. **依赖模式矩阵与统一序列切片模式 `[p_1, ..rest, p_m]`（`Pattern_elab`）**：
   - LYG 列特化 + `WDisjoint_ctor`/`WDecide_contra` 不可达剪枝 + `x @ pat` 整体别名绑定 + **或模式（`p1 | p2` / 多行并联 `|`，要求各分支绑定相同变量集且不导出局部 GADT 类型等式）与守卫（`if guard`）统一经二等 `CJoin` 标签共享右值（0 代码膨胀、0 闭包分配，且与 `KScoped` 仿射续体计数 100% 兼容）**；
   - **统一序列切片模式 `RPat_slice { prefix; rest; suffix }`**（总固定元素数 $k = |\text{prefix}| + |\text{suffix}|$，至多 1 个 `..`）：
     - 对 `Array a` / `Slice a`：编译为长度判据 `len == k`（无 `..`）或 `len >= k`（有 `..`）+ $O(1)$ 索引读取前后缀 + `Slice` 零拷贝子区间绑定 `rest : Slice a`；
     - 对 `Vec n a`：结合 `Decide` 静态核验/精化长度约束（无 `..` 时核验或消解 $n \equiv k$；有 `..rest` 时在 $n \ge k$ 分支将 `rest` 类型精确精化为零拷贝 `Slice a` 或 `Vec (n - k) a`，对静态满足 $n < k$ 的分支直接以 `WDecide_contra` 判为不可达免写冗余通配符！）；
     - 对 `List a`：前缀固定元素走 `Cons` 拆解（无后缀 `..tail` 时 $O(|\text{prefix}|)$ 零分配绑定尾部 `tail : List a`）。
3. **全局相干 `Trait_db`**：局部 `=>` 字典优先于全局唯一无重叠 `impl`；`#[fundep]` 校验覆盖条件与决定侧判重；强制首锚点孤儿规则与 Paterson 终止条件。
4. **紧贴 `.` 点调用三步消解与封闭 `HasField`**：① 可见字段投影（`QZero` 字段仅允许在 `QZero` 擦除上下文中投影，`QOmega` 上下文严禁读取） → ② 两层伴生表对位插入（非原子接收者在 $p > 0$ 时先 `CLet` 求值） → ③ 唯一可见 `Trait` 方法回退。
