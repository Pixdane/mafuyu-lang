# Layer 2 规范：QTT 依赖内核 `Core_ir`、可信核验基与双向推演器

> **所属模块**：`compiler/lib/core/`、`compiler/lib/elab/`
> **上游输入**：`Resolved_ast.modul` + `Dep_dag.t` + 已编译上游模块接口摘要
> **下游输出**：经可信计算基（`Core_lint` + `Nbe` + `Positivity` + `Totality` + `Decide`）100% 核验通过的 `Core_ir.modul`

---

## 1. 显式有类型内核表示（`Core_ir` — 完整 OCaml 类型契约）

```ocaml
type qty = QZero | QOmega

(** 前束宇宙层级表达式：默认 `Type` = LConst 0，`Type k` = LConst k，`{0 u : Level}` 绑定 LVar u *)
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
  eff_items : tm list;            (* 每项种类为 SEffect，形如 CTyCon (eff_sym, lvls, eff_args) *)
  eff_tail  : Symbol.t option;    (* None = 闭合效应行；Some r = 开放行尾变量 r : SEffects *)
}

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
  (* 二等尾位置跳转点（GHC Core 式 Join Points）：专供守卫模式回退共享，不产生闭包且兼容 Ctl_scoped 仿射分支计数 *)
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
  | CHandle     of { body : tm; eff_sym : Symbol.t; eff_args : tm list;
                     ret_var : Symbol.t; ret_body : tm; ops : c_handler_op list }
  | CMask       of { eff_sym : Symbol.t; eff_args : tm list; body : tm }
  | CDefer      of { cleanup : tm; body : tm }
  | CIntrinsic  of Intrinsic_id.t * level list * tm list

and c_branch = {
  ctor_sym   : Symbol.t;
  bound_vars : (Symbol.t * qty * tm) list;
  rhs        : tm;
}

and c_handler_op = {
  op_idx   : int;
  ctl_mode : ctl_mode;
  params   : (Symbol.t * tm) list;
  body     : tm;
}

(** 双模式 ctl 绑定（归入同一互递归类型组，引用 tm） *)
and ctl_mode =
  | No_ctl                                      (* 尾恢复操作：原地闭包调用 + parent_evv 切换 *)
  | Ctl_scoped   of Symbol.t * tm               (* `ctl op x resume = ...`：resume : op_ret -[| e]-> ans，静态校验至多调用一次且不逃逸 *)
  | Ctl_detached of Symbol.t * tm               (* `ctl op x (k : Continuation e op_ret ans) = ...`：脱离自动析构的一等句柄 *)
```

---

## 2. 逻辑一致性与内存安全可信基（`Totality` + `Positivity` + `Core_lint`）

### 2.1 `Div` 效应行与嵌套归纳的互递归规则（`Totality`）
1. **双箭头分工**：`a -> b`（`a -[]-> b`）为纯全函数（`Num`、`Eq`、`Ord`、`Show` 统一采用 `->`，既保证算术/比较可进入 `QZero` 精化，又使 `.show` 不向业务函数注入 `Div`）；`a ~> b`（`a -[Div]-> b`）为可能发散的一般递归函数。
2. **传递子项递减与不透明字典边界**：
   - `Totality` 追踪模式匹配建立的传递严格语法子项关系（`z < y < x`），但**不穿透不透明高阶函数或 Trait 字典方法调用**；
   - 因此，嵌套归纳类型如 `let RoseTree a = | Rose a (List (RoseTree a))` 实现全函数 `Eq`/`Ord`/`Show` 时，不能将递归函数直接传给 `Eq.eq @(List ...)` 或 `List.map`，而须编写（且标准库 `#[derive(Eq, Ord, Show)]` 自动生成）直接遍历容器脊柱的**互递归辅助函数组**（如 `eqRose` 与 `eqForest`），由传递子项关系 `child < children < node` 100% 通过全函数检查。
3. **`primRunState` 与 `runLocalRef`**：`Core.Prim.primRunState` 签名直接固定于具体 `Core.Prim.State s`（绝不接受任意 `Effect` 参数，防止伪造消除 `Div` 或 `PrimIo`），在 `e = []` 时同构于纯状态传递；`runLocalRef` 消除区域 `RefEff h` 时强制携带 `Div` 阻断无递归 Landin's Knot。

### 2.2 严格分离「子类型型变」与「归纳严格正性」（`Positivity`）
**协变不等于严格正性**——例如 `let D a = { run : (a -> Bool) -> Bool }` 中 `a` 经两次逆变处于协变位置，但代入 `Bad = | Mk (D Bad)` 会产生幂集基数悖论（$|2^{2^{\text{Bad}}}| > |\text{Bad}|$）。因此模块接口摘要对每个名义构造器参数独立记录两项互不替代的极性：
1. **`variance : Covariant | Contravariant | Invariant | Irrelevant`**（供 §3.3 `sub_ty` 子类型转换使用）：穿过 `CPi` 参数左侧时对极性做正负翻转（两次翻转恢复 `Covariant`；同时出现在正负两侧、可变引用、Trait 约束或 GADT 索引中则为 `Invariant`）。
2. **`positivity : StrictlyPositive | NonStrictlyPositive | Unused`**（供归纳递归定义合法性检查使用，**无双重否定抵消**）：参数一旦出现在**任何** `CPi` 的参数类型 `binder.ty` 内、**任何** `CPi` 的效应行 `eff_row` 内、或外部构造器的 `NonStrictlyPositive` 参数槽位内，即永久标记为 **`NonStrictlyPositive`**！
3. **正性判定铁律**：对互递归类型组 $\mathcal{T} = \{T_1, \dots, T_k\}$ 的所有构造子/字段类型检查，$T_i \in \mathcal{T}$ 仅允许出现在外部构造器的 `StrictlyPositive` 或 `Unused` 槽位中——因此 `List T` 合法通过，而 `D T` 与 `Knot = { f : Unit -[State Knot]-> Void }` 均被静态拒绝！

### 2.3 `Core_lint` 的 6 项独立核验规则
1. **未决项零残留**：`Core_ir` 严禁含推演元变量或 `Hole`。
2. **QTT `{0, ω}` 纪律与 `QZero` 绑定零效应铁律（保参数个数与求值时机）**：
   - `QOmega` 运行期位置严禁引用 `QZero` 变量；
   - 一切类型位置、`CApp (f, QZero, arg)` 的 `arg`、`CLet { qty = QZero; rhs; ... }` 的 `rhs`、`CDataCon` 索引实参及模块级值绑定右值，综合效应行必须严格为空 `eff = ∅`；
   - **`QZero` 箭头纯度硬约束**：任何 `CPi (b, eff, ret)` 若 `b.qty = QZero`，其自身箭头效应行 **`eff` 必须严格为空 `eff_items = [] && eff_tail = None`**（静态拒绝 `(0 n : Nat) -[Io]-> Unit` 与 `(0 n : Nat) ~> Unit`；带擦除前置参数的效应函数必须后接至少一个 `QOmega` 参数，如 `{0 n : Nat} -> Unit -[Io]-> Unit`，从而保证 Layer 3 抹去 `QZero` 参数头时绝不会把调用期副作用提前至函数构造期！）。
3. **前束分层累积宇宙校验**：
   - `CSort (SType l)` 属 `CSort (SType (LSucc l))`；`SLevel` 仅限前束 `QZero` 绑定；
   - `CPi (b, _, ret)`（`b.ty : SType l1, ret : SType l2`）属 `SType (LMax (l1, l2))`；归纳或 Trait 结构体 `T : ... -> SType/STrait l_out` 的每个成员字段类型层级必须满足代数不等式 $l_{\text{field}} \le l_{\text{out}}$（故量化 `a, b : Type 0` 的 `Functor`、`Applicative`、`Monad` 必须声明为 `... -> Trait 1`）。
4. **对行替换保持稳定的子效应判据（$\mathcal{E}_{\text{sub}} \preceq \mathcal{E}_{\text{sup}}$）**：
   设无参零槽位标记效应集为 $\mathcal{M} = \{\text{Div}, \text{PrimIo}, \text{KernelState}, \text{OneShot}\}$（运行期不入 `evv`），其余为代数/带参效应。判据必须保证对尾变量的任意合法地面行替换 $\sigma$ 仍有 $\sigma(\mathcal{E}_{\text{sub}}) \preceq \sigma(\mathcal{E}_{\text{sup}})$：
   - **情形 A（$\text{eff\_tail}(\mathcal{E}_{\text{sub}}) = \text{None}$，闭合子行）**：对每个 $M \in \mathcal{M}$ 若 $M \in \mathcal{E}_{\text{sub}}$ 则 $M \in \mathcal{E}_{\text{sup}}$；对每个 $S \notin \mathcal{M}$，$\pi_S(\mathcal{E}_{\text{sub}})$ 在 NbE 定义相等下是 $\pi_S(\mathcal{E}_{\text{sup}})$ 的**前缀**；
   - **情形 B（$\text{eff\_tail}(\mathcal{E}_{\text{sub}}) = \text{Some } r$，开放子行）**：必须满足 $\text{eff\_tail}(\mathcal{E}_{\text{sup}}) = \text{Some } r$（同一刚性尾变量 $r$），对 $M \in \mathcal{M}$ 满足单调包含，**且对每一个非标记效应 $S \notin \mathcal{M}$，$\pi_S(\mathcal{E}_{\text{sub}})$ 与 $\pi_S(\mathcal{E}_{\text{sup}})$ 长度必须完全相等且逐项定义相等**！（直接拒绝 `[| e] <= [State String | e]`，因代入 `e = [State Int]` 会破坏首处理器类型一致性；在 `[State String | e]` 内调用 `Unit -[| e]-> a` 回调必须显式包裹 `CMask` / `maskEff @(State String)`）；
   - **`CHandle` 与 `CMask`（`maskEff`）静态具体效应头约束**：`CHandle` 核验 `body` 时压入 1 份目标效应，核验 `ops` 与 `ret_body` 时使用安装点外层允许行；**`maskEff @E body` 在推演为 `CMask` 时，弱头归一化 `E` 后必须得到静态已知的非标记名义效应构造头 `CTyCon (eff_sym, _, eff_args)`（$eff\_sym \notin \mathcal{M}$），静态拒绝对抽象效应类型变量写 `maskEff @h body` 或将 `maskEff` 作为未实例化一等函数值传递**！
5. **`CMatch` 穷尽性与不可达分支见证复核**：枚举 `EnumSym` 全部构造子，遗漏分支必须在 `impossible_ctors` 中由 NbE 刚性冲突或 `Decide` 独立验证矛盾（`Void` 空匹配通过；`Vec Zero a` 空匹配因缺 `VNil` 必拒）。
6. **词法 `Ctl_scoped` 续延变量的静态仿射、二等 `CJoin` 兼容与全路径不逃逸核验**：
   - **`CJoin` / `CJump` 二等尾调约束**：`Core_lint` 维护独立于值上下文 $\Gamma$ 的二等标签环境 $\Delta$；进入任何 `CLam`、`CLetRec`、`CHandle`（操作子句或含 `Ctl_detached` 的主体/`ret_body`）或 `CDefer.cleanup` 时清空 $\Delta$，且 `CJump (lbl, args)` 仅允许出现在对应 `CJoin` 的 `rest` 尾位置（在 Layer 3 零开销 1:1 降级为 `Anf_ir.AJoin` / `AJump`）。
   - 对 `c_handler_op` 中标记为 `Ctl_scoped (resume_var, _)` 的分支体 `body`，定义精确使用计数函数 `affine_count resume_var Δ_cnt tm -> int` 并要求顶层结果 $\le 1$：
     1. **可重入/延迟闭包与可分离栈全边界（强制 `count == 0`）**：在以下任一子项内部，`resume_var` 出现次数必须严格为 `0`：① `CLam` 函数体；② `CLetRec` 递归右值；③ 内嵌 `CHandle` 的任何操作子句 `c_handler_op.body`；④ **含任何 `Ctl_detached` 操作的内嵌 `CHandle` 的 `body` 以及 `ret_body`（`return` 子句！）**——彻底阻断 `return _ = resume ()` 随被 `park` 的 detached 续延帧逃出外层 `ctl` 作用域并在外层自动取消后触发二次恢复；⑤ `CDefer.cleanup` 析构体及任何 `QZero`/类型子项；
     2. **禁止裸值逃逸**：`CVar resume_var` 仅允许作为 `CApp (CVar resume_var, QOmega, arg)` 的直接被调函数出现（计数 `1 + count(arg)`）；
     3. **`CJoin` 分支计数与互斥极大/顺序加和**：核验 `CJoin` 时先算 `jb = count(join_body)` 记入 `Δ_cnt[label := jb]` 再核验 `rest`，在尾位置 `CJump (label, args)` 处计数为 `sum(args) + Δ_cnt[label]`（使带 `if` 守卫的模式匹配后备分支合法调用 `resume` 而无需复制代码！）；在 `CMatch` / `CMatchLit` 上计数为 `count(scrut) + max_i count(branch_i)`；在其余顺序复合节点上为各子项计数之**和**，一旦 $> 1$ 立即拒绝。

---

## 3. 完整 NbE、Miller/HKT 合一、宇宙求解与效应行推演算法

### 3.1 通用带燃料求值归一化与无阈值常数偏移 `Nat` 范式（`Nbe`）
`Nbe` 属于可信计算基，将语法项 `tm` 求值至语义域 `value = VNeutral of head * spine | VLam ... | VPi ... | VDataCon ... | VStruct ... | VTuple ... | VLit ... | VNat of Z.t * neutral option`，设置确定性归约燃料上限 **`max_nbe_steps = 50_000`**（超限报清晰的类型归一化超时诊断）：
1. **通用 $\beta\delta\iota$ 展开与中性头边界**：
   - **$\delta$-展开条件**：仅展开当前可见的透明纯全定义（非 `pub opaque` 跨模块抽象定义、非 `extern`、且效应行为严格空集 `-[]->` 的 `CGlobal`），每次展开向 `Live_graph` 登记一条 `CompileTime` 依赖边；模块外的 `pub opaque` 定义与一切 `extern` 均保持为刚性 `VNeutral` 头部；
   - **$\beta / \iota$ 与二等 `CJoin` / `CJump` 规约**：支持函数应用 `CApp (CLam ..., arg)`、结构体字段投影 `CProj (CStruct ..., idx)`、多元组投影 `CTupleProj (CTuple ..., idx)`、已知构造子 `CDataCon` 上的 `CMatch` 分支选择、闭合字面量上的 `CMatchLit` 以及 `Bool`/`String` 纯原语常量折叠；**对二等跳转点 `CJoin { label; params; join_body; rest; ... }`，求值环境维护局部标签闭包表 $\rho_{\text{join}}$，将 `label -> (params, join_body, ρ)` 记入 $\rho_{\text{join}}$ 后求值 `rest`，遇到 `CJump (label, args)` 时先求值 `args` 再代入 `ρ` 绑定 `params` 求值 `join_body`**（确保带 `if` 守卫的全函数在编译期类型层可完整规约，如 `guardFn False === "miss"` 直接规约为 `Refl`！）；`CPi` 相等比对（`conv`）同步核验 `b1.qty = b2.qty`。
2. **无阈值的「常数偏移 + 中性项」`Nat` 范式**：
   将所有 `Nat` 语义值统一表示为 **`VNat of Z.t * neutral option`**（`None` 表示闭合自然数 $k \ge 0$；`Some u` 表示 $k + u$，其中 `VNat (0, Some u)` 即裸中性项 $u$）：
   - `Zero` / `CLit (LNat k)` $\mapsto$ `VNat (k, None)`；中性项 `u : Nat` $\mapsto$ `VNat (Z.zero, Some u)`；`Succ (VNat (k, base))` $\mapsto$ **`VNat (Z.succ k, base)`**（$O(1)$ 时间与空间，永不分配多层嵌套 `Succ`）；
   - `natAdd (VNat (k1, None)) (VNat (k2, base2))` $\mapsto$ **`VNat (Z.add k1 k2, base2)`**（使 `65 + n` 与 `Succ (64 + n)` 均在 $O(1)$ 步规约为 `VNat (65, Some n)`）；
   - `natAdd (VNat (k1, Some u1)) v2` $\mapsto$ **`VNat (k1, Some (NApp_nat_add (u1, v2)))`**（使 `natAdd (Succ k) n` 与 `Succ (natAdd k n)` 代入 `k := 64` 前后恒保持同一语义值）；
   - `natSubSat (VNat (k1, None)) (VNat (k2, None))` $\mapsto$ `VNat (Z.max Z.zero (Z.sub k1 k2), None)`；`natSubSat (VNat (k1, Some u)) (VNat (k2, None))` 在 $k_1 \ge k_2$ 时规约为 `VNat (Z.sub k1 k2, Some u)`，在 $k_1 < k_2$ 时规约为 `VNat (Z.zero, Some (NApp_nat_sub_sat (u, VNat (Z.sub k2 k1, None))))`；
   - `conv (VNat (k1, b1)) (VNat (k2, b2))` 直接判定 `Z.equal k1 k2 && conv_neutral_opt b1 b2`。

### 3.2 Miller 模式合一、延后队列、HKT 脊柱拆解与宇宙求解（`Unify` — 零回溯）
推演期引入携带局部绑定上下文望远镜的元变量 `?M[x_1 .. x_k]`：
1. **名义构造头单射拆解**：`CTyCon (S, lv1, args1) =?= CTyCon (S, lv2, args2)`（名义 `struct`/`enum`/`Trait`/`Effect` 均单射）校验层级相等并逐参递归合一；`CTupleTy` 同理按元数逐分量合一。
2. **Miller 模式片段唯一赋解与剪枝（Pruning）**：
   对方程 `?M y_1 ... y_k =?= rhs`，当实参脊柱 `y_1 ... y_k` 归一化后为**互异局部绑定刚性变量**，且 `rhs` 经 occurs-check 不含 `?M`、自由变量满足作用域包含 `FV(rhs) ⊆ {y_1 .. y_k}`（对 `rhs` 中出现的其他未决元变量越界参数执行标准 Pruning 剪除）时，唯一赋解 `?M := \y_1 .. y_k -> quote rhs`，并立即**唤醒延后队列 `postponed_eqs` 中所有依赖 `?M` 的挂起约束**。
3. **非模式项确定性延后（Postponement）**：若实参含重复变量、非变量复合项，或双边卡在尚未确定的函数规约（如 `(?m + n) =?= Succ k`）上，绝不回溯猜测，将该等式挂入 `postponed_eqs`；当前顶层声明组推演结束时若 `postponed_eqs` 仍非空，按源码 `Span` 报精确的「无法唯一推导隐式类型/索引，请使用 `@Type` 显式指定」诊断。
4. **HKT 名义构造子脊柱近似（支撑 `FAM` 容器推导）**：
   种类形如 `K_1 -> ... -> SType l` 的高阶类型元变量 `?F`（如 `Functor` / `Monad` 的容器变量）限制仅实例化为名义类型构造器 `CTyCon` 的部分应用（`CTupleTy` 与 `CPi` 无部分应用头语法，不参与 HKT 实例化）。遇到 `?F τ_1 ... τ_k =?= CTyCon (Head, lvls, [σ_1; ...; σ_n])`（$n \ge k \ge 1$）时，直接执行确定性从右向左脊柱拆解：`?F := CTyCon (Head, lvls, [σ_1; ...; σ_{n-k}])` 且逐一合一 `τ_i =?= σ_{n-k+i}`（例如 `?m ?a =?= Result Err Int` 立即唯一解出 `?m := Result Err, ?a := Int`）。
5. **宇宙层级推断与最小常数默认化**：
   表面裸 `Type`/`Trait` 解析为 `LConst 0`；Auto-Implicits 无标注隐式参数 `{0 a : ?T}` 分配 `?T : SType ?lvl` 并收集不等式 $l_1 \le l_2$；声明组推演收尾时，对无刚性 `LVar` 上界的 `?lvl` 取常数下界最大值 $\max(0, c_1, \dots, c_m)$（默认落入 `Type 0`），再逐项核验含刚性 `LVar` 的代数不等式 $\max_i (u_i + k_i) \le \max_j (v_j + m_j)$。

### 3.3 双向子类型（保持 `qty`）与效应行推演算法（`Eff_infer`）
1. **表面效应行扁平化与一等效应行字面量**：若 `-[ ... ]->` 头部出现种类为 `SEffects` 的行变量（如 `-[e]->`），直接展开拼接进外层 `eff_row`（与标准 `-[| e]->` 等价，展平后至多含一个开放尾变量）；同时，当双向检查的期望种类为 `SEffects` 时，方括号表达式 `[E_1, ..., E_n]`（含空方括号 `[]`）直接推演为一等效应行项 `CEffRow`（如 `impl DivMod Float []` 中的 `[]` 推演为空闭合效应行）。
2. **按 `eff_sym` 定界的 Leijen 行合一（`unify_eff`）**：异名效应通过开放行尾自由交换；同名效应强制将双侧**首个**同名项参数合一后递归，禁止跨越内层同名处理器。
3. **结构化子类型检查 `sub_ty actual_ty expected_ty`**：
   - **函数类型保持 `qty`**：对 `CPi (b1, eff1, ret1)` 与 `CPi (b2, eff2, ret2)`，首先强制校验 **`b1.qty = b2.qty`**，再递归检查 `sub_ty b2.ty b1.ty`、`sub_eff eff1 eff2` 与 `sub_ty ret1 ret2`；
   - **名义构造器按 `variance` 分发**：对 `CTyCon (T, lv1, args1)` 与 `CTyCon (T, lv2, args2)`，按 §2.2 的 `variance` 逐参分发（`Covariant` 协变、`Contravariant` 逆变、`Invariant`/`Irrelevant` 对称合一）；
   - **`sub_eff eff_act eff_exp` 代入安全四分支**：
     1. `eff_exp` 为裸未决行元变量 `[ | ?e ]`：直接相等赋解 `?e := eff_act`；
     2. `eff_act` 为闭合空行 `[]`：直接成功；
     3. `eff_act` 为闭合行（`eff_tail = None`）且 `eff_exp` 含未决尾 `?r`：将未对齐项并入 `?r`；若 `eff_act` 自身携带开放尾且 `eff_exp` 含未决尾 `?r2`，剥去标记集 $\mathcal{M}$ 后对非标记代数效应行执行对称 `unify_eff`；
     4. 双方均为刚性行：按 §2.3 第 4 条情形 A/B 严格核验。
4. **局部未决效应行默认化与显式函数依赖改进（Improvement）**：先对声明了 `#[fundep(...)]` 的契约目标，当决定侧输入参数已确定时唯一匹配实例头并立即将决定出的输出实参合一（如 `DivMod Float ?e` 命中 `impl DivMod Float []` 直接改进赋解 `?e := []`）；随后将未进入外层泛化签名的剩余无约束 `?e : SEffects` 确定性默认赋为 `[]`。

### 3.4 `Decide` 算术消解、`..` 展平/消重与源码序求值
1. **`Decide` 布尔路径拆解与 `Nat` QF-LIA**：
   先执行 `Nbe` 归一化，若双边 `conv` 相等直接发 `Refl`；否则对目标及局部上下文中的布尔 `if-then-else`（`Bool` 上的 `CMatch`）做有限路径拆解（上限 `64` 条合取分支），将每条分支上的 `natEq`、`natLe`、`natLt` 线性约束（饱和减法按分段约束编码）与构造子单射/判异闭包送入 Fourier–Motzkin + 整数紧缩求解器（63 位回绕 `Int` 严禁进入 LIA）。
2. **结构体 `..Base` 展平、契约 `..Super` 菱形消重与源码序 `CLet`**：
   - 名义 `struct` 中的 `..Base` 在类型定义期按声明序将 `Base` 字段平铺入当前结构体（同名且定义相等类型的字段允许后声明默认值覆盖先声明默认值；同名异类型直接报错），并在 `Sub` 伴生空间自动生成分配构造新 `Base` 记录的转换函数 `Sub.toBase : Sub -> Base`；
   - `Trait` 中的 `..Super` 按规范化契约头 `(trait_sym, args)` 对菱形超类路径消重，共享同一子字典槽位（超类向上转型为单次 `CProj`）；
   - **源码序求值与构造/更新点重证 `= decide`**：推演结构体字面量 `{ b = e_b, a = e_a }` 或更新 `{ s with port = new_p }` 时，**必须先按源码书写顺序生成 `CLet` 求值显式给出的字段**，随后按声明序求值未给出的默认字段，**并在每个构造点与更新点将最新字段值代入所有带 `= decide` 的 `QZero` 精化字段重新调用 `Decide` 合成证明**，最后排齐装入 `CStruct`。

---

## 4. 依赖模式编译、全局相干 `Trait_db` 与紧贴点调用（`elab/`）

### 4.1 Layer 2 依赖模式矩阵编译（`Pattern_elab` — LYG + 索引剪枝）
`Pattern_elab` 在完整保留依赖索引的 Layer 2 上下文中，将表层多列嵌套模式矩阵 `([p_1 .. p_n], guard_opt, rhs)` 编译为单次求值受检值的嵌套单层 `Core_ir.CMatch` / `CMatchLit`：
1. **列特化与依赖索引精化**：选定非通配首列受检变量 `x : CTyCon (EnumSym, lvls, idx_args)`，枚举 `EnumSym` 的全部声明构造子 $K_i$：
   - 将 $K_i$ 的返回索引模板与 `idx_args` 在刚性上下文中合一：若产生刚性构造子冲突则记录 `(K_i, WDisjoint_ctor)` 剪枝；若线性算术不可满足则记录 `(K_i, WDecide_contra)` 剪枝；
   - 对可达构造子 $K_i$，将解出的局部类型/索引等式代入剩余模式列类型与返回动机 `motive` 中递归编译子矩阵；若存在某可达构造子子矩阵为空，立即报精确的未覆盖构造子模式诊断！
2. **守卫（`if guard`）经二等 `CJoin` 无重复求值降级**：含 `if guard` 的分支先将后续剩余模式行编译为外包二等跳转点 `CJoin { label = fallback_lbl; params = []; join_body = compiled_rest_rows; rest = ... }`，再将守卫编译为对 `guard : Bool` 的内层 `CMatch`——`True` 分支进入当前 `rhs`，`False` 分支执行尾跳转 `CJump (fallback_lbl, [])`（既保证受检值与外层构造子绝不重复拆包，又避免产生 `CLam` 闭包，与 §2.3 第 6 条词法 `Ctl_scoped` 仿射计数 100% 兼容！）。

### 4.2 全局相干 `Trait_db` 搜索、多参首锚点孤儿规则与终止条件
1. **局部优先两级搜索**：求解目标 `Trait τ_1 ... τ_n` 时：① 优先匹配当前词法环境中的局部给定字典（来自外层 `=>` 参数或 GADT 分支拆包）；② 局部未命中时在全局可达 `impl` 表中匹配唯一实例头并递归求解前提约束。
2. **零重叠实例、显式 `#[fundep]` 函数依赖覆盖校验与透明别名禁重定义**：
   - 先将所有透明类型别名完全展开；每个 `impl` 锚点展开后顶层必须为名义 `struct`/`enum`、基础打洞原语类型、多元组或函数箭头；同一 `Trait` 的任意两条全局 `impl` 实例头在重命名变量后严禁可合一；
   - **显式 `#[fundep("in_1 .. in_m -> out_1 .. out_n")]` 契约级函数依赖**（如 `#[fundep("a -> e")] pub val DivMod a e`；而 `FAM` 在成员调用处量化 `{0 e : Effects}`，使同一 `Option` 或抽象 `Functor f =>` 参数既能映射纯回调得 `[]`、又能映射 `Io` 回调得 `[Io]`！）：凡携带 `#[fundep]` 的 `Trait` 同时强制两项检查：
     1. **覆盖条件（Coverage）**：每条 `impl` 中输出参数自由变量必须受输入参数自由变量（及前提函数依赖闭包）严格覆盖 $\text{FV}(\text{out}) \subseteq \text{FV}_{\text{det}}(\text{in})$——直接静态拒绝输出效应未受输入决定的 `impl DivMod MyNum e`！
     2. **输入唯一判重**：重叠检查仅比对决定侧输入参数槽位 `(in_1 .. in_m)` 的可合一性——直接静态拒绝同时声明 `impl DivMod Float []` 与 `impl DivMod Float [Io]`，同时保留无 `#[fundep]` 多参契约如 `Pow Float Float` 与 `Pow Float Nat` 的合法共存。
3. **无跨模块碰撞的孤儿规则**：
   - 单参 `Trait T`：`impl` 必须位于 `Trait` 定义模块或 `T` 顶层名义构造头所在模块；
   - 多参 `Trait T_1 ... T_n`：若 `impl` 不在 `Trait` 定义模块内，**首参数 `T_1` 的顶层名义构造头必须定义在当前模块**（例如 `Data.Set` 定义了 `Set`，故可在 `Data.Set` 内合法编写 `impl Rebuildable (Set a) a`）。
4. **Paterson 结构终止与超类装配**：每个 `impl Q_1 => ... => Head` 的前提约束 $Q_j$ 必须满足自由变量受头部覆盖（$\text{FV}(Q_j) \subseteq \text{FV}(\text{Head})$）且类型构造器语法规模严格小于 `Head`（保证字典搜索有限步停机）；构造某 `impl` 字典时，在剔除当前自身实例后的环境中独立求解其 `..Super` 槽位填入头部下标。

### 4.3 Lean 4 式紧贴 `.` 点调用三步消解与 `QOmega` `HasField`
对表面点访问/调用 `x.foo arg_1 ... arg_k`（先综合 `x` 类型并弱头规约为 `tx`）：
1. **步骤 1（名义结构体 / `Trait` 依赖字段投影）**：若 `tx = CTyCon (T_sym, _, _)` 为可见字段 `foo : FT`（下标 `i`）的 `struct` 或 `Trait`（若处于 `QOmega` 位置且 `foo` 为 `QZero` 擦除字段，立即报错）：
   - 当 `FT` 依赖同结构体前置字段 $f_j$（如 `Packet = { n : Nat, xs : Vec n Int }` 中的 `xs`）时：若接收者 `x` 效应行为空 `-[]->`，直接将 `FT` 中的 $f_j$ 代换为 `CProj { target = x; struct_sym = T_sym; field_idx = j }`（使 `p.xs` 精确获得类型 `Vec p.n Int`！）；若 `x` 含非空效应，则先生成 `CLet (tmp, x, ...)` 并校验局部 `tmp` 不逃出外层综合类型；
   - 对投影结果依次应用 `arg_1 ... arg_k`。
2. **步骤 2（两层伴生命名空间对位插入与接收者源码序先求值）**：否则按 Layer 1 §3.2 规则合并定义处 `def_companions(T_sym)` 与当前调用模块已导入的 `imported_companions(C, T_sym)` 查找 `foo`（多源重名在调用点报歧义）：若唯一命中 `S_foo`，实例化前置隐式 `{0 ...}` 与 `=>` 字典参数后，扫描其显式运行期（`BExplicit`, `QOmega`）参数链，定位**首个弱头归一化后顶层类型构造头等于 `T_sym` 的显式参数位置 $p \ge 0$**：
   - 当 $p = 0$ 或接收者 `x` 已是原子变量/字面量时，重写为 `(S_foo) arg_1 ... arg_p x arg_{p+1} ... arg_k`；
   - **当 $p > 0$ 且 `x` 为非原子表达式时，必须先生成 `CLet` 绑定接收者再插入第 $p$ 槽位**：
     `CLet { var = recv_tmp; qty = QOmega; ty = tx; rhs = x; body = (S_foo) arg_1 ... arg_p (CVar recv_tmp) arg_{p+1} ... arg_k }`
     （确保对 `T.use : Int -> T -> Unit`，表达式 `(makeT ()).use (makeArg ())` 严格按源码从左到右顺序先求值 `makeT ()` 再求值 `makeArg ()`！）；
   - **标准库方法形参约定**：纯属性读取不带尾 `Unit`（如 `String.trim : String -> String`，写 `s.trim`）；触发副作用的操作显式接收尾 `Unit`（如 `File.close : File -> Unit -[Fs]-> Unit`、`File.readAll : File -> Unit -[Fs]-> String`，使 `f.close ()` 重写为 `File.close f ()`、`(f.readAll ()).trim` 重写为 `String.trim (File.readAll f ())`，类型与效应执行时机 100% 自洽！）。
3. **步骤 3（唯一可见 `Trait` 方法回退）**：若步骤 1、2 均未命中，在当前作用域可见的全部 `Trait` 中筛选含方法名 `foo` 且对接收者类型 `tx` 能成功消解实例字典的候选：恰好命中 1 个则重写为该 `Trait` 方法调用；命中 0 个报未知成员 `foo`，命中 $\ge 2$ 个报歧义并列出候选 `Trait` 限定名。
4. **三参数 `HasField R "f" A` 封闭合成规则（限非依赖 `QOmega` 字段！）**：当且仅当 `R` 弱头规约为对当前模块可见、数量为 **`QOmega`（运行期保留）**、**且字段类型 `FT` 不依赖 `R` 的其他字段（$\text{FV}(\text{FT}) \cap \text{fields}(R) = \emptyset$）**的名义 `struct` 时，合一 `A =?= FT` 并合成投影闭包 `fn r -> CProj { target = r; struct_sym; field_idx }`；**对 `QZero` 擦除字段或类型依赖接收者自身字段的成员（如 `Packet = { n : Nat, xs : Vec n Int }` 中的 `"xs"`，仅支持步骤 1 直接投影 `p.xs`）静态拒绝合成三参数 `HasField`**！

