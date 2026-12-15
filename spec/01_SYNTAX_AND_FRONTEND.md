# Layer 1 规范：词法、实测零冲突 LR(1) 语法与 `Renamer` 名称消解

> **所属模块**：`compiler/lib/common/`、`compiler/lib/syntax/`、`compiler/lib/resolve/`
> **配套权威机器文法**：[mafuyu_v2.mly](mafuyu_v2.mly)（已经 `menhir 20260209 --table --strict --infer` 零冲突验证及 35 条正负探针 CST 实测通过）
> **上游输入**：UTF-8 `.mf` 源码文本与包根目录上下文
> **下游输出**：`Resolved_ast.modul`（所有绑定收敛为全局唯一卫生 `Symbol.t`，零未定义辅助类型）+ 初始依赖图 `Dep_dag.t`

---

## 1. 词法分析规范（`Lexer` — 基于 `sedlex` UTF-8）

### 1.1 空白与注释（释放一等运算符 `(*)` 与 `(**)`）
- **空白**：空格、`\t`、`\r`、`\n` 均为空白分隔符；**全语言无缩进敏感规则**。
- **注释**：`// ...` 行注释与可嵌套块注释 `/* ... */`（未闭合报带 `Span` 的词法错误；不使用 `(* ... *)`，故乘法 `(*)` 与幂 `(**)` 无需加空格直接合法切分）。

### 1.2 标识符、上下文 `ZERO_KW`、紧贴 `.` 与最大匹配边界
1. **大小写标识符与孔位**：
   - `UIDENT`：`[A-Z][a-zA-Z0-9_]*`；
   - `LIDENT`：`[a-z_][a-zA-Z0-9_']*`（单独 `_` 为 `UNDERSCORE`；命中小写保留字表发射对应关键字 Token）；
   - `HOLE`：`?[a-zA-Z0-9_]*`（`??` 按最长匹配优先切分为 `OP_COALESCE`）。
2. **`ZERO_KW` 的精确上下文词法契约（1-Token 前瞻）**：
   维护词法括号栈（记录未闭合的 `(`, `{`, `[` 类型），十进制单字符词素 `"0"` 发射 `ZERO_KW` **当且仅当同时满足**：
   1. 紧邻的前一个非空白/注释 Token 为 `LPAREN`、`LBRACE`，**或**栈顶未闭合括号为 `LBRACE` 时的 `COMMA`；
   2. 紧邻的后一个非空白/注释 Token 为 `LIDENT`。
   其余一切位置的 `"0"`（包括 `foldl (+) 0 xs`、`(0 : Nat)`、`(0, 1)`、`[0, xs]`、`{ x = 0 }`）均发射 `INT "0"`。
3. **`.` 的四路紧贴消歧规则**：
   - `..` 连续双点发射 `DOTDOT`；
   - 定义闭合原子 Token 集为 `{ LIDENT, UIDENT, INT, FLOAT, CHAR, STRING, HOLE, RPAREN, RBRACK, RBRACE, CODE_QUOTE_CLOSE, QQ_CLOSE, QUASI_RAW, DOT_LIDENT, DOT_UIDENT, DOT_INT }`。当 `.` 紧接闭合原子 Token 之后（左侧零空白/注释）时：
     - 紧跟 `{` → `DOT_LBRACE`（`import Data.Set.{ Set }`）；
     - 紧跟 `[a-z_][a-zA-Z0-9_']*` → `DOT_LIDENT of string`（注意：**不查关键字表**，故 `r.in`、`conn.state`、`x.val` 均合法切分为 `DOT_LIDENT`！）；
     - 紧跟 `[A-Z][a-zA-Z0-9_]*` → `DOT_UIDENT of string`；
     - 紧跟 `[0-9]+` → 单次消费一段十进制数字发射 `DOT_INT of int`（使 `t.0.1` 精确切分为 `LIDENT "t"`, `DOT_INT 0`, `DOT_INT 1`）；
   - 其余位置的 `.`（如两侧空白 `f . g`）发射 `OP_COMPOSE`。
4. **注解、显式实例化与箭头定界（含 `-[` 空格注意事项）**：
   - `#![` → `HASH_BANG_LBRACK`；`#[` → `HASH_LBRACK`；`@{` → `AT_LBRACE`；其余 `@` → `AT`；
   - `->` → `ARROW`（纯全函数 `-[]->`）；`~>` → `TILDE_ARROW`（一般递归函数 `-[Div]->`）；`=>` → `FAT_ARROW`；
   - **`-[` 最大匹配规则**：连续字符 `-[` 始终切分为 `EFF_ARROW_OPEN`（闭合端直接复用普通 `RBRACK` `]` 加 `ARROW` `->`，不设组合 `]->` Token，故列表模式 `| [x]-> e` 绝不误切）。**注意**：在列表字面量前书写二元减号或一元负号时**必须加空格**（写为 `x - [1]` 或 `- [1, 2]`；紧贴的 `x -[1]` 会被切分为效应箭头起始并在语法层报错）。
   - `let*`、`let+`、`let!` → `LET_OP of string`；`and+` → `AND_OP of string`。
5. **字面量与 QuasiQuote**：
   - `INT`、`FLOAT`、`CHAR`（21 位 Unicode 标量值）、`STRING`（UTF-8，无隐式插值）；
   - `[| ... |]` 发射 `CODE_QUOTE_OPEN ... CODE_QUOTE_CLOSE`（内部 `$(...)` 切入 `SPLICE_OPEN ... RPAREN`）；
   - `[tag| ... |]` / `[tag|| ... ||]`：当 `tag` 为 `"r"` 或 `"ocaml"` 或竖线重数 $k \ge 2$ 时原样扫描发射 `QUASI_RAW (tag, content)`；当 $k = 1$ 且非 `"r"`/`"ocaml"`（如 `[s|...|]`、`[sql|...|]`）时发射携带标签名的 `QQ_OPEN_INTERP tag ... QQ_CLOSE`（含 `STRING` 片段与 `SPLICE_OPEN expr RPAREN` 插值）。

### 1.3 保留关键字（共 23 个）与全关键字显式字段名豁免
- **模块与声明关键字（11 个）**：`import`、`as`、`pub`、`opaque`、`mod`、`val`、`let`、`impl`、`state`、`migrate`、`extern`
- **表达式与控制关键字（12 个）**：`rec`、`in`、`fn`、`match`、`handle`、`with`、`ctl`、`return`、`defer`、`if`、`then`、`else`
- **全关键字字段名豁免（对齐外部 JSON / 协议结构）**：文法非终结符 `field_ident` 同时接受 `LIDENT` 与全部 23 个保留字，配合 `DOT_LIDENT` 不查关键字表，使得 `{ in : Int, val : String, state : Phase }`、`{ in = 1, return = "ok" }`、`{ r with in = 2 }`、`r.in` 与显式绑定模式 `{ in = x, state = s, .. }` 100% 无冲突合法！同时，同名缩写（Punning）产生式严格限定为 `LIDENT`，在语法层直接拒绝 `{ state }` 或 `{ in }` 等裸关键字缩写。

---

## 2. 优先级层级与语法契约（对齐 [mafuyu_v2.mly](mafuyu_v2.mly)）

### 2.1 12 档分层优先级与开放右分支规则
1. `postfix_expr`（最高，左结合）：`x.foo`、`M.Sub`、`t.0`（调用结果继续点访问写 `(f.readAll ()).trim`）。
2. `call_expr` / `app_expr`（左结合）：`f x`、`f @T`、`f @{k = v}`、一等运算符 `(op)`（如 `foldl (+) 0 xs`）、`match ...`、免括号带参 `handle e with State Int { ... }`。
3. `pow_expr`（右结合）：` . `、`**`（右接 `unary_expr`，支持 `2 ** -1`）。
4. `unary_expr`（前缀）：`-x`。
5. `bin_tier7`（左结合）：`*`、`/`、`%`。
6. `bin_tier6`（左结合）：`+`、`-`（算术表达式内嵌 `if` 须加括号 `1 + (if c then 2 else 3)`）。
7. `fapp_expr`（左结合）：`<$>`、`<*>`、`<*`、`*>`。
8. `bin_tier5`（右结合）：`::`、`++`。
9. `bin_tier4`（无结合）：`==`、`!=`、`<`、`<=`、`>`、`>=`、`===`。
10. 短路逻辑与回退（右结合）：`&&` ＞ `||` ＞（`??`、`<|>`）。
11. 管道与箭头：左 `|>` ＞ 右 ` $ ` ＞ 右结合箭头 `->`、`~>`、`=>`、`-[...]->`。
12. 语句序列与开放控制尾：
    - **`if` 与 `;` 及开放尾的精确结合**：`step_expr` 中的 `if c then e1 else e2` 优先级高于 `;`，故 `if c then x else y; z` 严格解析为 `(if c then x else y); z`；同时 `open_if_expr` 允许 `else` 后无缝直接书写 `let [rec] ... in`、`let* ... in`、`defer ... in`、`fn x -> ...` 或链式 `else if ...`（无需额外加括号）！
    - **中缀与前缀运算符统一名称消解规则**：短路布尔 `&&`/`||`、调用点惰性回退 `??`、调用点惰性择一 `<|>`、列表构造 `::`、命题相等 `===` 与前置一元 `-x` 分别在调用点经内置语法或 `Lang_item`（`bool_type`、`fallback_unwrap_or_else`、`alternative_alt`、`list_type`、`num_neg`）脱糖（其中 `e1 ?? e2` 与 `e1 <|> e2` 均在调用点将 `e2` 包装为 `fn () -> e2` 保证进入方法前不预求值 `e2`！）；**其余全部二元中缀运算符（`+`, `-`, `*`, `/`, `%`, `**`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `++`, `<$>`, `<*>`, `<*`, `*>`, `.`, `$`, `|>`）统一由 `Renamer` 按当前作用域内的同名运算符函数 `(op)` 解析为二元调用 `(op) lhs rhs`**（一等函数值 `(??)` 与 `(<|>)` 亦在 `Core.Prelude` 提供严格求值包装定义）。

### 2.2 模块隐式互递归、枚举边界与脚本包装
1. **模块级隐式互递归与可选 `let rec`**：模块顶层所有声明默认在其 `Dep_dag` 强连通分量（SCC）内互递归可见，无需书写 `rec`；同时语法兼容模块级 `let rec f x = ...`（与 `let f x = ...` 语义完全等价）。局部表达式中，`let x = e1 in e2` 为非递归绑定，`let rec f x = e1 in e2` 为递归函数绑定。
2. **多分支枚举免前导 `|`**：模块级大写绑定支持 `let Phase = Disconnected | Connecting | Authed`（单构造子枚举强制前导 `|` 如 `let UserId = | MkUserId Int`）；脚本与局部 `let ... in` 中严禁定义枚举（首层与嵌套层 `let T = A | B in ...` 均被语法拒绝）。
3. **脚本自动包装（`Script_wrap`）**：顶格表达式文件校验不含 `pub` 后包装为 `pub let run () = <expr>`；模块级无参值绑定 `let x = rhs` 强制要求纯全求值 `-[]->`。

---

## 3. 完整层间 AST 数据结构契约（零悬空辅助类型）

### 3.1 共享字面量、源码位置与 `Surface_ast`（`common/literal.ml` & `syntax/surface_ast.ml`）

```ocaml
(* compiler/lib/common/literal.ml — 跨 Layer 1/2/3 共用 *)
type literal =
  | LUnit
  | LBool   of bool
  | LNat    of Z.t                  (* 非负任意精度自然数字面量 *)
  | LInt    of int64                (* 63 位有符号范围 [-2^62, 2^62 - 1] 整数字面量 *)
  | LFloat  of float
  | LChar   of Uchar.t
  | LString of string

(* compiler/lib/syntax/surface_ast.ml *)
type s_attr_item = { attr_name : string; attr_args : s_expr list; attr_span : Span.t }

and s_brace_item =
  | SBrace_decl   of { attrs : s_attr_item list; is_zero : bool; names : string list; ty : s_expr; default : s_expr option }
  | SBrace_assign of string * s_expr
  | SBrace_pun    of string
  | SBrace_spread of s_expr

and s_expr = { sdesc : s_expr_desc; sspan : Span.t }
and s_expr_desc =
  | SIdent of [ `Lower of string | `Upper of string ]
  | SLit of literal | SHole of string option
  | STuple of s_expr list | SList of s_expr list
  | SArrow of [ `Pure | `Div | `Constraint | `Eff of s_expr list * string option ] * s_expr * s_expr
  | SApp of s_expr * [ `Pos of s_expr | `Type of s_expr | `Named of (string * s_expr) list ]
  | SDot of s_expr * [ `Field of string | `Upper of string | `Idx of int ]
  | SInfix of string * s_expr * s_expr | SUnaryNeg of s_expr
  | SLet of { is_rec : bool; lhs : s_let_lhs; ty : s_expr option; rhs : s_expr; body : s_expr }
  | SLetOp of { op : string; pat : s_pat; rhs : s_expr; ands : (string * s_pat * s_expr) list; body : s_expr }
  | SDefer of s_expr * s_expr | SSeq of s_expr * s_expr | SIf of s_expr * s_expr * s_expr
  | SFn of s_pat list * s_expr | SFnMatch of s_match_arm list
  | SMatch of s_expr * s_match_arm list
  | SHandle of s_expr * (string list * s_expr list) * (s_pat * s_expr) option * s_handler_op list
  | SBraceEmpty | SBraceUpdate of s_expr * (string list * s_expr) list | SBraceItems of s_brace_item list
  | SAscribe of s_expr * s_expr | SZeroBinder of string * s_expr
  | SCodeQuote of s_expr | SSplice of s_expr
  | SQuasiRaw of string * string | SQuasiInterp of string * [ `Str of string | `Splice of s_expr ] list

and s_let_lhs = SLhs_fun of string * s_pat list | SLhs_pat of s_pat
and s_pat = { spdesc : s_pat_desc; spspan : Span.t }
and s_pat_desc =
  | SPWild | SPVar of string | SPLit of literal | SPCtor of string list * s_pat list
  | SPTuple of s_pat list | SPList of s_pat list | SPCons of s_pat * s_pat
  | SPRecord of (string * s_pat option) list * bool | SPAscribe of s_pat * s_expr

and s_match_arm  = { spats : s_pat list; sguard : s_expr option; srhs : s_expr; sarm_span : Span.t }
and s_handler_op = { sop_name : string; sis_ctl : bool; sparams : s_pat list; sbody : s_expr; sop_span : Span.t }

type s_enum_ctor = { sctor_attrs : s_attr_item list; shead : s_expr; sret : s_expr option; sctor_span : Span.t }

type s_top_decl_kind =
  | STop_import  of { path : string list; alias : string option; items : string list option }
  | STop_val     of string * s_expr
  | STop_let     of { is_rec : bool; name : string; params : s_pat list; ty : s_expr option;
                      rhs : [ `Expr of s_expr | `Clauses of s_match_arm list | `Enum of s_enum_ctor list ] }
  | STop_extern  of string * string list * string
  | STop_impl    of s_expr * (string * s_pat list * s_expr * Span.t) list
  | STop_state   of string * s_expr option * s_expr
  | STop_migrate of string * s_pat * s_expr option * s_expr
  | STop_mod     of string * s_top_decl list option

and s_top_decl = {
  sattrs : s_attr_item list;
  svis   : [ `Private | `Pub | `PubOpaque ];
  skind  : s_top_decl_kind;
  sspan  : Span.t;
}
```

### 3.2 `Symbol.t`、伴生命名空间定义与 `Renamer` 的 7 项精确职责

```ocaml
(* compiler/lib/common/symbol.ml *)
type namespace =
  | Ns_def
  | Ns_local
  | Ns_ctor of t
  | Ns_type_var

and t = {
  id : int;
  orig_name : string;
  module_path : string list;
  hygiene_scope : int;
  ns : namespace;
}
```

1. **两遍模块扫描、`#![no_implicit_prelude]` 无环自举顺序与显式 `import` 边界**：
   - **无环标准库自举 DAG**：凡文件头携带 `#![no_implicit_prelude]` 的模块（以及 `Core.Prelude` 自身），`Renamer` **不注入隐式 `import Core.Prelude`**；标准库底层严格按单向无环拓扑编译：`Core.Prim`（零依赖）→ `Core.Types`（定义 `Option`/`Result`/`List`/`Ordering` 及核心 `Trait`）→ `Data.{Option,Result,List,String}`（均标 `#![no_implicit_prelude]`，仅导入 `Core.Prim` 与 `Core.Types` 实现伴生函数）→ `Core.Prelude`（统一 `pub import` 上述模块并定义中缀运算符）→ 普通模块（默认隐式注入 `import Core.Prelude`，100% 满足 `Dep_dag` 无导入环铁律！）；
   - 允许任何模块无需显式 `import` 直接以全限定根路径 `Core.Prim.xxx` 访问引导原语；**除 `Core.Prim` 与默认打开的 `Core.Prelude` 外，引用任何其他外部模块（如 `Sys.Kernel`、`Sys.Fs`、`Data.Set`）必须书写显式 `import`**；
   - 第 1 遍注册顶层声明并校验非 `#[intrinsic]` 的 `val` 必须紧邻同名 `let` 或 `extern`；第 2 遍消解所有表达式与签名。
2. **名义类型的「伴生命名空间」两层确定性构成与冲突归属规则**：
   为明确界定扩展可见性与冲突报错位置，名义类型/`Trait`/`Effect`/`pub opaque` 类型 `T`（定义于模块 `M_def`）的伴生查找分为**定义期固有表**与**调用点导入扩展集**两层：
   - **第一层：定义处固有伴生表 `def_companions(T)`（仅由定义模块 `M_def` 决定，重名冲突在编译 `M_def` 时报错）**：
     1. 语言内建伴生项：`enum` 构造子、`Trait` 方法、`Effect` 操作及含 `..Base` 结构体生成的 `Sub.toBase`；
     2. 同模块同名内联块：`M_def` 内声明的唯一同名内联模块 `mod T = { ... }` 的顶层声明；
     3. 尾名一致的定义模块自身：若 `M_def` 的末段模块名恰好等于 `T`（如 `Data.Set` 定义 `Set`），则 `M_def` 自身的全部顶层声明并入 `def_companions(T)`。
   - **第二层：调用点导入伴生扩展 `imported_companions(C, T)`（严格受调用模块 `C` 的导入表约束，重名冲突在调用点报错！）**：
     - 当调用模块 `C` 查找 `T.foo` 或 `x.foo`（`x : T`）时，除 `def_companions(T)`（跨模块过滤 `pub`）外，同时检索**已被 `C` 导入（含经 `Core.Prelude` 默认重导出或 `C` 显式 `import`）且末段模块名等于 `T` 的模块**中的 `pub` 顶层声明：
       - **标准库预导入对齐**：基础类型 `Option`、`Result`、`List` 定义于 `Core.Types`（不含 `#![no_implicit_prelude]` 环），伴生函数模块 `Data.Option`、`Data.Result`、`Data.List` 与 `Data.String` 仅依赖 `Core.Prim` + `Core.Types`，再由 `Core.Prelude` 统一 `pub import`——因此在任何默认开启 Prelude 的用户模块中无需额外导入即可直接写 `xs.map f`、`(f.readAll ()).trim`；而 `Effect.State` 需经 `import Effect.State` 导入后，其导出的 `modify`/`run` 方并入 `State.*` 伴生候选集（未导入的第三方模块绝不污染 `T`！）；
       - **多模块同名冲突在调用点报错**：若 `def_companions(T)` 与某已导入伴生模块 `X.T`、或两个同时被 `C` 导入的模块 `A.String` 与 `B.String` 均导出了同名 `foo`，定义模块本身不报错，在**实际书写 `s.foo` 或无前缀消歧的调用点**报 `Ambiguous companion member 'foo'` 并提示改写全限定调用 `A.String.foo s`！
3. **全覆盖自动隐式参数收集（Auto-Implicits）与未绑定大写名报错**：
   - 在以下**全部四类类型头部**中：① 独立 `val Name : Sig` 签名；② `impl` 实例头 `impl [Q =>] Trait T1 ... Tn`；③ `Trait` / `Effect` 成员类型签名；④ 枚举构造子返回类型标注——凡遇到未在当前词法作用域或导入表中绑定的 `LIDENT`，按首次出现从左到右顺序收集为 `Ns_type_var`，前置包裹为 `{0 x : _} ->` 隐式全称绑定，并注入对应 `let` 定义体或 `impl` 成员方法体的词法作用域；
   - **未绑定 `UIDENT` 铁律**：在任何非构造子延迟位置遇到未绑定大写标识符立即报 `Unbound identifier` 编译错误，绝不静默泛化。
4. **无限定构造子延迟消解**：模式与表达式中的无限定 `UIDENT`（非已知类型/模块名）记录可见同名构造子候选集，交由 Layer 2 按期望枚举伴生表或唯一可见构造子消解。
5. **内联 `mod` 词法继承**：同文件 `mod Sub = { ... }` 继承父模块私有词法环境，对外仅导出 `pub` 项。
6. **`#[test]` 条件剪除**：`include_tests = false` 时第 1 遍直接丢弃带 `#[test]` 的声明。
7. **输出 `Dep_dag.t`**：检查模块导入图无环，并对模块内定义按引用关系做 Tarjan SCC 拓扑分层。

### 3.3 `Resolved_ast` 完整自包含 OCaml 类型契约（`compiler/lib/resolve/resolved_ast.ml`）

```ocaml
type visibility = Vis_private | Vis_pub | Vis_pub_opaque
type binder_licit = Licit_explicit | Licit_implicit_zero | Licit_dict

type r_attr = {
  r_attr_name : string;
  r_attr_args : r_expr list;
  r_attr_span : Span.t;
}

and r_binder = {
  sym    : Symbol.t;
  qty    : [ `Zero | `Omega ];
  licit  : binder_licit;
  ty_opt : r_expr option;
  span   : Span.t;
}

and r_eff_row = {
  r_eff_items : r_expr list;
  r_eff_tail  : Symbol.t option;
}

and r_field_decl = {
  field_attrs     : r_attr list;                (* 支撑 #[lang("...")] 与 #[cli_help("...")] 字段级属性 *)
  field_name      : string;
  field_qty       : [ `Zero | `Omega ];
  field_implicits : r_binder list;              (* 支撑 Trait 多态成员如 map : {0 a b} -> ... *)
  field_ty        : r_expr;
  field_default   : r_expr option;
  field_span      : Span.t;
}

and r_brace_form =
  | RBrace_empty                                (* 空花括号 `{}`：空匹配体或空记录 *)
  | RBrace_type_decl of { embeds : r_expr list; fields : r_field_decl list }
  | RBrace_record_lit of { spreads : r_expr list; fields : (string * r_expr) list }
  | RBrace_record_upd of { base : r_expr; updates : (string list * r_expr) list }

and r_expr = {
  desc : r_expr_desc;
  span : Span.t;
}

and r_expr_desc =
  | RVar of Symbol.t
  | RUnqualified_ctor of string * Symbol.t list
  | RLit of literal
  | RHole of string option
  | RTuple of r_expr list
  | RList of r_expr list
  | RPi of r_binder * r_eff_row option * r_expr
  | RLam of r_pat list * r_expr
  | RApp of r_expr * [ `Positional of r_expr | `TypeApp of r_expr | `Named of (string * r_expr) list ]
  | RDot of r_expr * [ `Field of string | `TupleIdx of int ]
  | RLet of { is_rec : bool; pat : r_pat; ty_opt : r_expr option; rhs : r_expr; body : r_expr }
  | RLetOp of { let_op : Symbol.t; and_ops : (Symbol.t * r_pat * r_expr) list;
                pat : r_pat; rhs : r_expr; body : r_expr }
  | RSeq of r_expr * r_expr
  | RIf of r_expr * r_expr * r_expr
  | RMatch of r_expr * r_match_arm list
  | RHandle of { body : r_expr; eff_ctor : Symbol.t; eff_args : r_expr list;
                 ret_arm : (r_pat * r_expr) option; ops : r_handler_op list }
  | RDefer of { cleanup : r_expr; body : r_expr }
  | RBrace of r_brace_form
  | RCodeQuote of r_expr
  | RSplice of r_expr
  | RQuasiQuote of { quoter_tag : string; parts : [ `Text of string | `Splice of r_expr ] list }
  | RAscribe of r_expr * r_expr

and r_pat = { pdesc : r_pat_desc; pspan : Span.t }

and r_pat_desc =
  | RPat_wild
  | RPat_var of Symbol.t
  | RPat_lit of literal
  | RPat_ctor of Symbol.t * r_pat list
  | RPat_unqualified_ctor of string * Symbol.t list * r_pat list
  | RPat_tuple of r_pat list
  | RPat_list of r_pat list
  | RPat_cons of r_pat * r_pat
  | RPat_record of { fields : (string * r_pat) list; has_rest : bool }
  | RPat_ascribe of r_pat * r_expr

and r_match_arm = {
  pats     : r_pat list;
  guard    : r_expr option;
  rhs      : r_expr;
  arm_span : Span.t;
}

and r_handler_op = {
  op_name : string;
  is_ctl  : bool;
  params  : r_pat list;
  body    : r_expr;
  op_span : Span.t;
}

and r_rhs =
  | RRhs_expr    of r_expr
  | RRhs_clauses of r_match_arm list
  | RRhs_enum    of r_enum_ctor list

and r_enum_ctor = {
  ctor_sym   : Symbol.t;
  ctor_attrs : r_attr list;
  payload    : [ `Positional of r_expr list | `InlineRecord of r_field_decl list ];
  ret_ty_opt : r_expr option;
  ctor_span  : Span.t;
}

type resolved_def_kind =
  | RDef_let       of r_pat list * r_rhs
  | RDef_extern    of string
  | RDef_intrinsic of string
  | RDef_state     of r_expr
  | RDef_migrate   of { target_ty : Symbol.t; prev_param : Symbol.t; body : r_expr }

type resolved_def = {
  sym            : Symbol.t;
  vis            : visibility;
  attrs          : r_attr list;
  auto_implicits : r_binder list;
  sig_opt        : r_expr option;
  kind           : resolved_def_kind;
  span           : Span.t;
}

type resolved_impl = {
  impl_attrs     : r_attr list;
  impl_implicits : r_binder list;
  impl_head      : r_expr;
  impl_members   : (string * r_pat list * r_expr * Span.t) list;
  impl_span      : Span.t;
}

type modul = {
  module_path : string list;
  file_attrs  : r_attr list;
  imports     : Symbol.t list;
  defs        : resolved_def list;
  impls       : resolved_impl list;
  submodules  : modul list;
  dep_dag     : Dep_dag.t;
}
```
