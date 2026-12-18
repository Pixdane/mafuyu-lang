# Layer 1 规范：词法布局、实测零冲突 LR(1) 语法与 `Renamer` 名称消解

> **所属模块**：`compiler/lib/common/`、`compiler/lib/syntax/`、`compiler/lib/resolve/`
> **配套权威机器文法**：[mafuyu_v2.mly](mafuyu_v2.mly)（已经 `menhir 20260209 --table --explain --strict` 零 shift/reduce、零 reduce/reduce 冲突实测通过）
> **上游输入**：UTF-8 `.mf` 源码文本与包根目录上下文
> **下游输出**：`Resolved_ast.modul`（所有绑定收敛为全局唯一卫生 `Symbol.t`，强校验注解落位，零未定义辅助类型）+ 初始依赖图 `Dep_dag.t`

---

## 1. 词法分析与确定性布局后置遍规范（`Lexer` + `Layout`）

### 1.1 空白、注释与两阶段词法流水线
- **空白与行列追踪**：词法扫描器（基于 `sedlex` UTF-8）逐码点维护精确的 `(line, col)`（每行首字符 `col = 0`；制表符 `\t` 在缩进引导区报带 `Span` 的词法错误以杜绝混排歧义）。
- **注释**：`// ...` 行注释与可嵌套块注释 `/* ... */`（未闭合报带 `Span` 的词法错误；不使用 `(* ... *)`，故一等乘法运算符 `(*)` 与幂运算符 `(**)` 无需加空格即可直接合法切分）。
- **两阶段确定性切分**：
  1. **Pass 1（原始词法扫描 `scan_raw`）**：扫描出带精确 `(line, col, span)` 的原始 Token 流（同时将 7 个精选单字符 Unicode 词法同义词直接归一至对应 Token）；
  2. **Pass 2（词法布局与上下文软关键字后置遍 `apply_layout`）**：以纯词法栈机注入布局虚拟定界符（`TOP_SEP`、`DECL_SIG`、`DECL_DEF`、`INDENT_LBRACE`、`INDENT_PIPE_OPEN`、`INDENT_SEMI`、`INDENT_RBRACE`、`BRACE_PIPE`、`ARROW_INDENT`、`THUNK_INDENT`、`FORALL_DOT`）及上下文局部 Token（`KW_AS`、`KW_RETURN`、`ZERO_KW`），使下游 Menhir LR(1) 语法树保持 **0 shift/reduce、0 reduce/reduce** 冲突。

### 1.2 全语言 11 个硬保留字、2 个软关键字与 7 个 Unicode 词法同义词
- **全局硬保留字（共 11 个）**：
  `import`、`extern`、`impl`、`let`、`rec`、`if`、`then`、`else`、`match`、`handle`、`forall`
  - 原草案中的 `pub`、`opaque`、`mod`、`val`、`state`、`migrate`、`in`、`fn`、`with`、`ctl`、`defer`、`mask`、`async`、`await` 等全部保持为普通 `LIDENT`（业务代码可自由书写 `let state = ...`、`let mask = 0xFF` 及同名缩写 `{ state, val, in, with, mask }`）。
- **上下文局部软关键字（共 2 个，其余一切位置均为普通 `LIDENT`）**：
  - `KW_AS`（词素 `"as"`）：仅在 `import` 声明头部（从 `IMPORT` 起至同行末尾 / `DOT_LBRACE` / `TOP_SEP` 前）发射 `KW_AS`；
  - `KW_RETURN`（词素 `"return"`）：仅在 `handle` 分支容器（`F_IndentPipes { is_handle = true }` 或 `F_BracePipe { is_handle = true }`）顶层紧接 `BRACE_PIPE` 或 `PIPE` 之后发射 `KW_RETURN`。
- **全关键字显式字段名豁免（对齐外部 JSON / 协议结构）**：文法非终结符 `field_ident` / `kw_field` 同时接受 `LIDENT` 与全部 11 个硬保留字，配合 `DOT_LIDENT` 不查关键字表，使得 `{ import : Int, let : String, handle : Nat, forall : Bool }`、`{ let = 1, handle = 2 }`、`r.let`、`r.forall` 与记录模式 `{ let = x, .. }` 100% 无冲突合法；同时裸同名缩写严格限定为非保留字表达式（`{ let, }` 与 `{ user, match }` 在语法层直接拒绝）。
- **7 个纯词法 1:1 Unicode 同义词（ASCII 永远为一等公民，箭头保持双字符 ASCII）**：
  所有箭头（`->`、`~>`、`=>`、`->[`、`~>[`、`|>`）严格维持纯 ASCII 双字符形态以保证多行签名垂直对齐与编程字体原生连字体验；禁止引入 `×`（保持 `(A, B)` 在类型/值/模式三处的对称同构）及易混淆字形（如 `U+2212` `−`）。`scan_raw` 仅收录以下 7 个零歧义单字符同义映射：

| Unicode 字符 | 码点 | 等价 ASCII 词素 | 发射 Token | 词法补充特性 |
| :---: | :---: | :---: | :--- | :--- |
| `∀` | `U+2200` | `forall` | `FORALL` | 非字母属性，支持紧凑连写 `∀s. Scope s e` |
| `λ` | `U+03BB` | `\` | `BACKSLASH` | `λ:{` → `THUNK_LBRACE`；`λ:` → `THUNK_OPEN` / `THUNK_INDENT` |
| `∘` | `U+2218` | ` . ` | `OP_COMPOSE` | 无需两侧空白即可切分函数复合 `f ∘ g`，永不与 `.field` 粘连 |
| `≡` | `U+2261` | `===` | `OP_PROP_EQ` | 命题相等（`Equal`） |
| `≠` | `U+2260` | `!=` | `OP_NE` | 值不等 |
| `≤` | `U+2264` | `<=` | `OP_LE` | 小于等于 |
| `≥` | `U+2265` | `>=` | `OP_GE` | 大于等于 |

### 1.3 标识符、紧贴 `.`、`->[` / `~>[` 与最大匹配规则
1. **大小写标识符与孔位（严格 ASCII 字母开头，保障 `λ` 零冲突）**：
   - `UIDENT`：`[A-Z][a-zA-Z0-9_]*`；
   - `LIDENT`：`[a-z_][a-zA-Z0-9_']*`（单独 `_` 为 `UNDERSCORE`；紧接算子后缀 `[?!$&*+|^~%<>]+` 的 `"let"` 与 `"and"` 扫描为 `LET_OP`（如 `let*`、`let+`、`let?`）与 `AND_OP`（如 `and+`、`and*`），排除 `:`/`=`/`.`/`/` 以保障关键字字段 `{ let: T }`、`{ let= 1 }` 与紧贴注释零歧义；命中 11 个硬保留字发射对应关键字 Token）；
   - `HOLE`：`?[a-zA-Z0-9_]*`（`??` 按最长匹配优先切分为 `OP_COALESCE`）。
2. **`.` 的紧贴投影与跨行链式消歧规则**：
   - `..` 连续双点发射 `DOTDOT`（全语言统一承载结构体继承 `{ ..Base }`、Trait 超类 `{ ..Functor f }`、记录更新 `{ ..cfg, port = 80 }`、记录模式 `{ user, .. }` 以及效应行/列表展开 `[Fs, ..WebEffs, ..e]`）；
   - 定义闭合原子 Token 集为 `{ LIDENT, UIDENT, INT, FLOAT, CHAR, STRING, HOLE, UNDERSCORE, RPAREN, RBRACK, RBRACE, CODE_QUOTE_CLOSE, QQ_CLOSE, QUASI_RAW, DOT_LIDENT, DOT_UIDENT, DOT_INT }`。当 `.` 满足 **(a) 同行紧接闭合原子 Token 之后（左侧零空白）**，或 **(b) 闭合原子 Token 换行后作为新行首字符紧接右侧标识符/数字/`{`（右侧零空白，支持 `users\n  .filter _.active`）** 时：
     - 紧跟 `{` → `DOT_LBRACE`（`import Data.Set.{ Set }`）；
     - 紧跟 `[a-z_][a-zA-Z0-9_']*` → `DOT_LIDENT of string`（不查关键字表，并原生覆盖 `_.a.b` 紧贴点链投影简写）；
     - 紧跟 `[A-Z][a-zA-Z0-9_]*` → `DOT_UIDENT of string`；
     - 紧跟 `[0-9]+` → `DOT_INT of int`（使 `t.0.1` 与 `_.0` 精确切分）；
   - 其余位置的 `.`（如两侧带空白的函数复合 `f . g`）及 `∘` 发射 `OP_COMPOSE`。
3. **闭包引导符 `\`/`λ`、`\:`/`λ:`、紧贴解引用 `*x`、赋值算子与对称四箭头定界**：
   - `\:{` / `λ:{` → `THUNK_LBRACE`（显式大括号闭合无参 Thunk）；其余 `\:` / `λ:` → `THUNK_OPEN`（若后接换行缩进则在布局遍改写为 `THUNK_INDENT`）；单独 `\` / `λ` → `BACKSLASH`；
   - `#![` → `HASH_BANG_LBRACK`；`#[` → `HASH_LBRACK`；`@{` → `AT_LBRACE`；其余 `@` → `AT`；`!` → `OP_NOT`（`!=` 按最长匹配优先切分为 `OP_NE`）；
   - **紧贴前缀解引用 `*x`（`PREFIX_STAR`）与乘法 `*`（`OP_MUL`）消歧规则**：
     - `**`、`*=`、`*>`、`<*`、`/*`、`*/`、`let*`、`and*` 由最长匹配优先切分；
     - 复用上文规则 2 的同一闭合原子 Token 集：当单独的 `*` **左侧不紧贴闭合原子 Token**（即前接空白、行首、`(`、`[`、`{`、`,`、`;`、`=`、`!`、`-` 等），且**右侧零空白紧接表达式起始字符**（`[a-zA-Z0-9_?(\[{]`）时，扫描为前缀解引用 `PREFIX_STAR`（如 `*x`、`*state.count`、`*(getCell i)`、`vec.push *x`）；其余一切位置的 `*`（包括两侧带空白 `a * b`、紧贴乘法 `2*x`、一等算子 `(*)` 与跨行续写 `\n  * height`）均扫描为 `OP_MUL`；
     - 因为 `PREFIX_STAR` 是一元前缀而非二元续行算子，缩进块末行书写 `*acc` 返回解引用值时，规则 1.4.5 会正常注入 `INDENT_SEMI`，绝不误粘连至上一行末尾；
   - **赋值与复合赋值算子**：`:=` → `OP_ASSIGN`，`+=` → `OP_ADD_ASSIGN`，`-=` → `OP_SUB_ASSIGN`，`*=` → `OP_MUL_ASSIGN`，`++=` → `OP_CONCAT_ASSIGN`（均纳入 `op_name`，支持一等算子函数 `(:=)`、`(+=)`、`(-=)`、`(*=)`、`(++=)`）；
   - **一元按位取反 `~x`**：最长匹配优先切分 `~>[`（`TILDE_LBRACK`）与 `~>`（`TILDE_ARROW`）后，其余单独 `~` 发射 `OP_BIT_NOT`（词法消解至 `(~)`）；点前缀预留算子（`.+`, `.-`, `.*`, `./`, `.%`, `.**`, `.==`, `.!=`, `.<`, `.<=`, `.>`, `.>=`, `.&.`, `.^.`, `.|.`, `.~`, `..<`, `..=`）按最长匹配优先于紧贴投影 `.` 与空格复合 ` . ` 切分；
   - **`->[` 与 `~>[` 紧贴最大匹配规则**：连续紧贴字符 `->[` 切分为 `ARROW_LBRACK`，连续紧贴字符 `~>[` 切分为 `TILDE_LBRACK`，闭合端直接复用普通 `RBRACK` `]`；其余 `->` → `ARROW`，`~>` → `TILDE_ARROW`，`=>` → `FAT_ARROW`。
     - *优势*：彻底消除了旧式 `-[` 与列表减法 `x - [1]` / `x-[1]` 的词法冲突（闭包或匹配分支返回容器字面量时按常规风格留空格写 `\x -> [1]` 或换行即可）。
4. **字面量与 QuasiQuote**：
   - `INT`、`FLOAT`、`CHAR`（21 位 Unicode 标量值）、`STRING`（UTF-8，无隐式插值）；
   - `[| ... |]` 发射 `CODE_QUOTE_OPEN ... CODE_QUOTE_CLOSE`（内部 `$(...)` 切入 `SPLICE_OPEN ... RPAREN`）；
   - `[tag| ... |]` / `[tag|| ... ||]`：当 `tag` 为 `"r"` 或 `"ocaml"` 或竖线重数 $k \ge 2$ 时原样扫描发射 `QUASI_RAW (tag, content)`；当 $k = 1$ 且非 `"r"`/`"ocaml"`（如 `[s|...|]`、`[sql|...|]`）时发射 `QQ_OPEN_INTERP tag ... QQ_CLOSE`。

### 1.4 “大括号 / 缩进可选”确定性词法布局算法（`Layout` 后置遍）
显式大括号代码块 `{ stmt1; stmt2; res }` 与缩进块在 AST 与求值语义上 **100% 对称等价**——均为按顺序立即求值的表达式块，绝不暗中隐式包装闭包（唯有 `\`/`λ` 与 `\:`/`λ:` 显式制造闭包）。布局后置遍按以下确定性栈机规则变换 Token 流：

1. **`{` + `|` 组合融合（`BRACE_PIPE`）**：任意相邻的 `LBRACE` 与 `PIPE`（无论同行 `{ | ... }`、空匹配 `{ | }` 还是跨行 `{\n  | ...`）融合为单 Token `BRACE_PIPE`，彻底消除记录字面量被检值与匹配块之间的 LR(1) 冲突。
2. **`FORALL` 结束点 `FORALL_DOT` 归一化（兼容有无空格）**：遇到 `FORALL` 时记录相对于该位置的圆括号深度 `d = 0`；在回到 `d = 0` 时遇到的首个 `OP_COMPOSE`（`.`）改写为 `FORALL_DOT`；若用户在点号后未留空格（如 `forall a.a -> a` 或 `∀s.Scope s e`），在 `d = 0` 处将 `DOT_LIDENT x` / `DOT_UIDENT x` 拆分为 `FORALL_DOT` + `LIDENT x` / `UIDENT x`。
3. **第 0 列顶层分隔与方程/签名分类（`TOP_SEP`、`DECL_SIG`、`DECL_DEF`）**：
   - 当括号/布局栈为空、新行首词位于第 0 列（`col = 0`）且非续行起始符时，注入 `TOP_SEP`；
   - 对非关键字引导（非 `#[`、`#![`、`import`、`extern`、`impl`、`let`、`let*`、`if`、`match`、`handle`、`forall`）的第 0 列顶层项（或同行 `#[attr]` 紧随的顶层项），在括号深度 `0` 处向前扫描至下一个第 0 列顶层项边界：
     - 若存在深度 `0` 的 `EQ`（`=`），前置注入 `DECL_DEF`；
     - 否则若存在深度 `0` 的 `COLON`（`:`），前置注入 `DECL_SIG`；
     - 否则不注入前缀，直接按顶层脚本表达式 `stmt_item` 解析（交由 `Script_wrap` 包装）。
4. **引导符触发块与防越位黄金法则（Opener-Triggered Layout）**：
   设当前外层块基准列为 $c_{\text{parent}}$（顶层为 $0$，`F_IndentBlock(c)` 为 $c$，`F_Brace` 为首行对齐列或外层列）：
   - **普通表达式块引导符**（`=`、`:=`、`+=`、`-=`、`*=`、`++=`、`then`、`else` 及 `match`/`handle` 分支头部的 `->`）：若后接换行且下一词列号 $c_0 > c_{\text{parent}}$，注入 `INDENT_LBRACE` 并压入 `F_IndentBlock(c_0)`；
   - **有参缩进闭包**（`\params ->` 后的 `->`）：若后接换行且 $c_0 > c_{\text{parent}}$，将该 `ARROW` 改写为 `ARROW_INDENT` 并压入 `F_IndentBlock(c_0)`（产出退缩进自闭合的 `closed_indent_fn`）；
   - **无参缩进 Thunk**（`\:` / `λ:`）：若 `THUNK_OPEN` 后接换行且 $c_0 > c_{\text{parent}}$，改写为 `THUNK_INDENT` 并压入 `F_IndentBlock(c_0)`；
   - **竖线分支列引导**（`match ...`、`handle`、`\`/`λ` 或顶层大写类型定义 `T ... =` 后换行首词为 `PIPE` `|` 且 $c_0 \ge c_{\text{parent}}$）：前置注入 `INDENT_PIPE_OPEN` 并压入 `F_IndentPipes(c_0)`；
   - **防越位法则**：新块基准列仅要求 $c_0 > c_{\text{parent}}$（`PIPE` 分支列要求 $c_0 \ge c_{\text{parent}}$），**绝不要求**大于上一行末尾 `->` 或 `\:` 所在的字符列号。
5. **同列分号、深列续行、浅列闭合与括号交互**：
   - 在 `F_IndentBlock(c_0)`（以及多行显式 `{ ... }` 的 `F_Brace(align_col = Some c_0)`）内部遇到换行：
     - 若新行 `col < c_0`：连续弹出所有满足 `col < frame.col` 的 `F_IndentBlock`（及满足 `col < frame.col` 或 `col = frame.col && tok <> PIPE` 的 `F_IndentPipes`），每弹出一层发射一个 `INDENT_RBRACE`；
     - 若新行 `col = c_0`（且上一行末词非续行结尾符，新行首词非续行起始符 `|>`/`.`/`∘`/`else`/`then`/`and+`/`->`/`~>`/`->[`/`~>[`/`=>`/二元算子/右括号）：注入虚拟分隔符 `INDENT_SEMI`；
     - 若新行 `col > c_0`：视为空格柯里化调用或跨行表达式续写，**不注入 `INDENT_SEMI`，不开新块**。
   - 圆括号 `(...)` 与方括号 `[...]` 栈帧内部暂停自动注入 `INDENT_SEMI`；遇到显式右闭合括号 `)`/`]`/`}` 或 `EOF` 时，自动弹出在该括号内部开启的所有未闭合缩进帧并发射 `INDENT_RBRACE`。
6. **`ZERO_KW` 上下文后置识别（仅用于 `(0 x : T) ->` 与结构体 `0 field : T`）**：
   在完成布局注入后的 Token 流上维护括号栈，单字符十进制词素 `"0"` 改写为 `ZERO_KW` **当且仅当**：
   1. 前一个 Token 为 `LPAREN`、`LBRACE`，或栈顶未闭合花括号为 `Brace` 时的 `COMMA` / `INDENT_SEMI` / 属性闭合 `RBRACK`；
   2. 后一个 Token 为 `LIDENT`。
   其余一切位置的 `"0"` 保持为 `INT "0"`。

---

## 2. 四象限绑定体系、对称四箭头与表面语法契约（对齐 [mafuyu_v2.mly](mafuyu_v2.mly)）

### 2.1 QTT + Typeclass 四象限绑定矩阵与 `0` 省略三铁律
Mafuyu 将**调用点显隐性（Explicit / Implicit）**与**运行期物理数量（`0` 擦除 / `ω` 保留）**严格正交映射为四套互不重叠的专属语法：

| 调用点显隐性 $\times$ QTT 数量 | **`0`（编译期完全擦除 · 运行期 0 参数 / 0 字节）** | **`ω`（运行期物理保留 · 运行期 1 个真实参数）** |
| :--- | :--- | :--- |
| **隐式（调用点免传，闭包免写形参）** | **`forall` / `∀` 全称量化**（含未写 `forall` 的自由小写变量自动泛化）：<br>`forall s.`、`forall (u : Level) (a b : Type u).`<br>靠合一求解，可经 `@Type` 显式覆盖 | **`=>` Typeclass 约束**：<br>`Ord a =>`、`{ Applicative m, Ord b } =>`<br>靠全局相干 `Trait_db` 唯一搜索传入字典虚表 |
| **显式（调用点必传位置实参）** | **`(0 x : T) ->` 显式擦除见证**：<br>`(0 valid : (n > 0) === True) ->`<br>调用点手传 `decide` 或引理变量，Layer 3 擦除 | **`T ->` / `(x : T) ->` 普通与依赖值参数**：<br>`Int -> String`、`(n : Nat) -> Vec n Int` |

**`0` 省略与标注三铁律（零例外）**：
1. **`forall` 永远是 `0`，100% 省略 `0`**：`forall` 绑定的变量（以及顶层自动泛化的自由小写类型变量）固定为 `QZero`，语法上无需也不允许写 `0`，且当种类可由后续应用推导时可省略 `: Kind`（如 `(forall s. Scope s e ->[Local s, ..e] a) ->[e] a` 与 `(forall s. ->[Local s, ..e] a) ->[e] a`）；
2. **`->` / `~>` 参数与 `struct` 字段默认均为 `ω`，唯有需擦除时显式标 `0`**：位置参数 `(0 pf : P) ->` 与结构体证明字段 `{ 0 valid : P = decide }` 显式写前缀 `0`；
3. **类型表达式上下文天然处于 `0` 模式**：`:` 右侧、`forall` 种类标注、`->[...]` / `~>[...]` 效应行内部与 `@Type` 实参天然按编译期纯全函数 `eff = ∅` 核验并擦除。

### 2.2 21 档全量预定义/预留算子总表、紧贴解引用 `*x` 与对称四箭头

全语言采用 **Julia / Swift / Haskell 融合静态分层算子表**（100% 免 `import` 极速 LR(1) 解析，所有预留槽位零编译器打洞统一消解为词法一等函数 `(op)`，从高到低共 21 档）：

| 档位 | 语法层 | 结合性 | 核心启用算子（`Core.Prelude`） | 文法预留扩展槽位（供 `Data.Bits` / `Numeric` / `Range` / `Optics` / DSL 按需定义） |
| :---: | :--- | :---: | :--- | :--- |
| **1** | `postfix_expr` | 左 | `.field`, `.0`, `_.field` | — |
| **2** | `deref_expr` | 右前缀 | `*x`（`Deref.deref`，如 `*s.cnt`、`f *x`） | — |
| **3** | `call_expr` | 左 | `f x`, `f @T`, `f @{..}`, `\:` | — |
| **4** | `compose_expr` | 右 | `.`（两侧留白）/ `∘` | —（高于 `^.` 使 `s ^. l1 ∘ l2` 先复合透镜！） |
| **5** | `optic_expr` | 左 | — | `^.`（Lens 读取）、`^?`（Prism 预览） |
| **6** | `pow_expr` | 右（接 7） | `**`（支持 `2 ** -1` 与 `(s ^. x) ** 2`） | `.**`（张量逐元素幂广播） |
| **7** | `unary_expr` | 右前缀 | `-x`（`Neg.neg`）, `!x`（`(!)`） | `~x`（按位取反 `(~)`） |
| **8** | `bin_tier7` | 左 | `*`, `/`, `%` | `.*`, `./`, `.%`（广播乘除）；`*@`（矩阵/张量缩并）、`*^`, `^*`, `/^`（标量放缩）、`><`（叉积） |
| **9** | `bin_tier6` | 左 | `+`, `-` | `.+`, `.-`（广播加减） |
| **10** | `shift_expr` | 左 | — | `<<`（左移）, `>>`（算术右移）, `>>>`（逻辑右移） |
| **11** | `bitand_expr` | 左 | — | `.&.`（按位与，高于 `==` 根治 C `flags & m == 0` 陷阱！） |
| **12** | `bitxor_expr` | 左 | — | `.^.`（按位异或） |
| **13** | `bitor_expr` | 左 | — | `.|.`（按位或，使 `r << 16 .|. g << 8 .|. b` 免括号！） |
| **14** | `range_expr` | 无 | — | `..<`（半开区间 `0 ..< n - 1`）, `..=`（闭区间 `1 ..= n`） |
| **15** | `bin_tier5` | 右 | `::`（`Cons`）, `++`（`Semigroup`） | `<>`（紧拼）, `<+>`（带空拼接；高于 `<$>` 使 `f <$> xs ++ ys` 先拼后映射！） |
| **16** | `fapp_expr` | 左 | `<$>`, `<*>`, `<*`, `*>` | `<&>`（翻转 map）, `<$`, `$>`（函子常量替换） |
| **17** | `alt_expr` | 右 | `<\|>`（择一，`A <$> p <\|> B <$> q` 免括号） | — |
| **18** | `coalesce_expr` | 右 | `??`（高于 `==`/`&&`，对齐 Swift/Kotlin：`age ?? 0 >= 18` 与 `isAdmin ?? False && ok` 安全免括号！） | — |
| **19** | `bin_tier4` | 无 | `==`, `!=`(`≠`), `<`, `<=`(`≤`), `>`, `>=`(`≥`), `===`(`≡`) | `.==`, `.!=`, `.<`, `.<=`, `.>`, `.>=`（张量逐元素布尔掩码） |
| **20** | 布尔 / 更新 / 管道 / 四箭头 | 分层 | 右 `&&` ＞ 右 `\|\|` ＞ 左 `\|>` ＞ 右 `$` ＞ 右 `forall`/`=>`/四箭头 | `\|\|` 与 `\|>` 间：右 `<->` ＞ 右（`.~`, `%~`, `==>`，使 `w \|> l .~ 1` 顺畅链式更新！）；左管道同层：`>>=`, `>=>`；右 `$` 同层：`<\|`, `=<<`, `<=<` |
| **21** | 赋值 / `if` / 尾闭包 | 无 / 开放 | `:=`, `+=`, `-=`, `*=` + 可选省 `else` 的 `if` + 同行 `\x ->` / `\:` | `++=`（`Semigroup` 复合追加赋值 `(++=)`） |

- **对称四箭头、省 `Unit` 前缀块箭头与包裹糖（第 20 档最低右结合类型箭头层）**：
  - **有参对称四箭头**：`a -> b`（纯全函数）、`a ~> b`（纯可发散 `Div`）、`a ->[E1, ..e] b`（带效应全函数；单变量 `a ->[e] b` $\equiv$ `a ->[..e] b`）、`a ~>[E1, ..e] b`（带效应可发散）。
  - **省 `Unit` 前缀无参块箭头**：`-> b`、`~> b`、`->[E1, ..e] b`、`~>[E1, ..e] b` 直接脱糖为 `Unit -> ...`。
  - **`SendFn` 与 `Continuation` 包裹箭头糖**：`SendFn (A ->[E] B)` 与 `Continuation s (A ->[E] B)` 由 `Renamer` 无损重写为 `Core.Prim.SendFn [E] A B` 与 `Core.Prim.Continuation s [E] A B`。
- **零编译器打洞一等赋值族（`:=`、`+=`、`-=`、`*=`、`++=`）**：语法非结合（静态拒绝 `a := b := 1`），`Renamer` 统一解析为 `(:=) lhs rhs` 等一等函数调用；支持单行 `if ok then count += 1`、`xs.forEach \x -> sum += x` 与柯里化传递 `deltas.forEach ((+=) count)`。

### 2.3 顶层方程、`{ ... }` 边界、`FAM` 绑定算子与一等 `handle`
1. **顶层免 `let`/`val` 方程与局部 `let` 分工**：顶层第 0 列书写 `name : Sig` 与多子句 `name p1 .. pn [if guard] = rhs`；块内使用 `let` / `let rec`（无 `in`）；脚本文件由 `Script_wrap` 自动包装入口 `run ()`。
2. **名义结构体、记录、多约束与立即代码块共用 `{ ... }`**：
   - 结构体继承 `{ ..BaseCfg, ... }`、Trait 超类 `{ ..Applicative m }`、记录更新 `{ ..cfg, port = 9090 }`、记录模式 `{ user, .. }` 与效应行展开 `[Fs, ..e]` 五处统一使用 `..`；
   - 单字段记录同名缩写写 `{ user, }`，多字段写 `{ user, token }`；`=>` 左侧 `{ Applicative m, Ord b } =>` 承载并列 Trait 约束；无逗号单表达式 `{ expr }` 归立即代码块。
3. **`LET_OP` / `AND_OP` 纯数据容器 `FAM` 通道**：`let*` / `let+` / `and+` 严格专属于 `Option` / `Result` / `Validation` / `Parser` 等 `FAM` 一等数据容器（不设隐式劫持续体的 `let!`）。
4. **纯粹一等运行器 `handle`**：`handle` 后接 `|` 分支列永远产出一等函数 `(->[E1, .., En, ..e] BodyTy) ->[e] AnsTy`（省略 `| return x ->` 时默认恒等返回 `x`）。

---

## 3. 完整层间 AST 数据结构契约与强校验注解体系

### 3.1 共享字面量与 `Surface_ast`（`common/literal.ml` & `syntax/surface_ast.ml`）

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

and s_eff_item =
  | SEff_item   of s_expr                       (* 单效应项 `Fs` 或单变量简写 `e` *)
  | SEff_spread of s_expr                       (* 效应行展开 `..e` 或 `..WebEffs Err` *)

and s_arrow_flavor =
  | SArr_pure                                   (* `a -> b` / `-> b` *)
  | SArr_div                                    (* `a ~> b` / `~> b` *)
  | SArr_constraint                             (* `C => b` / `{ C1, C2 } => b` *)
  | SArr_eff     of s_eff_item list             (* `a ->[E, ..e] b` / `->[E, ..e] b` *)
  | SArr_eff_div of s_eff_item list             (* `a ~>[E, ..e] b` / `~>[E, ..e] b` *)

and s_forall_binder = string list * s_expr option * Span.t

and s_brace_item =
  | SBrace_decl   of { attrs : s_attr_item list; is_zero : bool; names : string list; ty : s_expr; default : s_expr option }
  | SBrace_assign of string list * s_expr
  | SBrace_spread of s_expr
  | SBrace_expr   of s_expr

and s_stmt =
  | SStmt_let    of { is_rec : bool; lhs : s_let_lhs; ty : s_expr option; rhs : s_expr; span : Span.t }
  | SStmt_let_op of { op : string; pat : s_pat; rhs : s_expr; ands : (string * s_pat * s_expr) list; span : Span.t }
  | SStmt_expr   of s_expr

and s_expr = { sdesc : s_expr_desc; sspan : Span.t }
and s_expr_desc =
  | SIdent of [ `Lower of string | `Upper of string ]
  | SLit of literal | SHole of string option
  | STuple of s_expr list
  | SBracket of [ `Item of s_expr | `Spread of s_expr ] list (* 多态容器字面量（默认 Array a）或一等效应行 `[E1, ..e]` *)
  | SForall of s_forall_binder list * s_expr    (* `forall s (u : Level). body` *)
  | SArrow of s_arrow_flavor * s_expr option * s_expr (* `dom = None` 表示省 `Unit` 前缀箭头 *)
  | SApp of s_expr * [ `Pos of s_expr | `Type of s_expr | `Named of (string * s_expr) list ]
  | SDot of s_expr * [ `Field of string | `Upper of string | `Idx of int ]
  | SProjChain of [ `Field of string | `Idx of int ] list
  | SInfix of string * s_expr * s_expr
  | SUnaryDeref of s_expr | SUnaryNeg of s_expr | SUnaryNot of s_expr | SUnaryBitNot of s_expr
  | SBlock of s_stmt list
  | SIf of s_expr * s_expr * s_expr option
  | SFn of s_pat list * s_expr | SFnMatch of s_match_arm list | SThunk of s_expr
  | SMatch of s_expr list * s_match_arm list
  | SHandle of { ret_arm : (s_pat * s_expr) option; ops : s_handler_op list }
  | SBraceEmpty | SBraceData of s_brace_item list
  | SAscribe of s_expr * s_expr | SZeroBinder of string * s_expr
  | SCodeQuote of s_expr | SSplice of s_expr
  | SQuasiRaw of string * string | SQuasiInterp of string * [ `Str of string | `Splice of s_expr ] list

and s_let_lhs = SLhs_fun of string * s_pat list | SLhs_pat of s_pat
and s_pat = { spdesc : s_pat_desc; spspan : Span.t }
and s_pat_desc =
  | SPWild | SPVar of string | SPLit of literal | SPCtor of string list * s_pat list
  | SPTuple of s_pat list
  | SPSlice of [ `Pat of s_pat | `Rest of s_pat option ] list (* 统一序列切片模式 `[a, b]`、`[h, ..t]`、`[..init, last]`（最多 1 个 `..`） *)
  | SPCons of s_pat * s_pat
  | SPRecord of (string * s_pat option) list * bool | SPAscribe of s_pat * s_expr
  | SPOr of s_pat * s_pat                       (* 或模式 `p1 | p2` *)
  | SPAs of string * s_pat                      (* 整体别名绑定 `x @ pat` *)

and s_match_arm  = { spat_alts : s_pat list list; sguard : s_expr option; srhs : s_expr; sarm_span : Span.t }
and s_handler_op = { sop_qual : string list; sop_name : string; sparams : s_pat list; sbody : s_expr; sop_span : Span.t }

type s_enum_ctor = { sctor_attrs : s_attr_item list; shead : s_expr; sret : s_expr option; sctor_span : Span.t }

type s_top_item_kind =
  | STop_import of { path : string list; alias : string option; items : string list option }
  | STop_sig    of { qname : string list; ty : s_expr }
  | STop_def    of { qname : string list; params : s_pat list; guard : s_expr option;
                     ty : s_expr option; rhs : [ `Expr of s_expr | `Enum of s_enum_ctor list ] }
  | STop_extern of { name : string; params : string list; ty : s_expr option; target : string }
  | STop_impl   of s_expr * (string * s_pat list * s_expr option * s_expr * Span.t) list
  | STop_stmt   of s_stmt

type s_top_item = {
  sattrs : s_attr_item list;
  skind  : s_top_item_kind;
  sspan  : Span.t;
}
```

### 3.2 去 `mod` 命名空间、编译期强校验 Annotation 表与 `Renamer` 7 项职责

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

#### 编译期强校验 Annotation 权威契约表
未知注解名、参数个数/形态不匹配、贴附于非法目标、或在存在独立前置签名时误贴在定义方程而非签名正上方，**一律在 `Renamer` 直接报带 `Span` 的编译错误**：

| 注解形式 | 合法目标位置 | 静态语义与可见性效果 |
| :--- | :--- | :--- |
| `#[private]` | 顶层值/函数、伴生方程、类型、`extern` | 将默认公开（`Vis_pub`）降为模块私有（`Vis_private`）；与 `#[opaque]` 互斥 |
| `#[opaque]` | 顶层类型声明 / 类型 `extern` | 导出类型名与种类（`Vis_pub_opaque`），跨模块隐藏构造子/字段并禁止跨模块 `Nbe` $\delta$-展开 |
| `#[export]` | `import` 声明 | 门面模块重导出被导入项（普通 `import` 默认私有） |
| `#![export(A, B, ...)]` | 文件头属性（`file_attr`） | 模块级显式导出白名单：未在列表中出现的顶层定义自动转为 `Vis_private` |
| `#[state]` | 顶层无参值定义 `name [: T] = init` | 声明 Live Kernel 热更新持久化状态槽（`RDef_state`，默认 `Vis_private`） |
| `#[migrate(TargetTy)]` | 顶层一元函数 `fnName old = body` | 注册跨代热更新状态迁移函数（`RDef_migrate`） |
| `#[derive(T1, ...)]` | 顶层名义结构体或枚举定义 | 自动合成指定标准 Trait（如 `Eq`、`Ord`、`Show`、`Json`、`CliInput`）的 `impl` 实例 |
| `#[fundep("a -> b")]` | 顶层 `Trait` 类型声明 | 声明多参数类型类函数依赖以驱动实例合一消歧 |
| `#[test]` | 顶层 `Unit -> ...` 函数定义 | 标记内联测试项；`include_tests = false` 时第 1 遍直接剪除 |
| `#![ocaml_dep("pkg")]` | 文件头属性 | 声明当前模块依赖的宿主 OCaml findlib 库 |
| `#![no_implicit_prelude]` | 文件头属性 | 禁止注入隐式 `import Core.Prelude`（专用于标准库底层无环自举） |
| `#[intrinsic("id")]` / `#[lang("id")]` / `#[cli_help("...")]` | 标准库/CLI 指定声明或字段 | 绑定编译器内置原语钩子或 CLI 帮助元数据 |

#### `Renamer` 的 7 项精确职责
1. **两遍模块扫描、无环自举 DAG 与前置签名配对**：底层模块按 `Core.Prim` → `Core.Types` → `Data.*` / `Control.*` → `Core.Prelude` 单向无环自举；普通模块默认隐式注入 `import Core.Prelude`。
2. **去 `mod` 后的两层确定性伴生命名空间规则（`1 文件 = 1 静态模块`）**：
   - 第一层 `def_companions(T)`：内建构造子/成员/`toBase` + 同文件点号伴生方程 `T.member` + 末段同名模块顶层声明；
   - 第二层 `imported_companions(C, T)`：调用方已导入且末段模块名等于 `T` 的公开顶层声明。
3. **前缀锚定 `forall` + 剩余自由变量自动泛化（Auto-Implicits）**：
   - `SForall (binders, body)` 直接折叠为 `RPi ({ qty = `Zero; licit = Licit_implicit_zero }, None, ...)`（支持局部 Rank-2 位置与顶层前束位置）；
   - 在顶层签名、`impl` 头、`Trait`/`Effect` 成员签名及枚举构造子返回类型中：**显式前束 `forall` 固定的绑定保持在最前（精确锚定 `@Type` 传参槽序），签名中其余未被任何外层或局部 `forall` / 依赖参数绑定的小写自由标识符（含 `->[e]` 与 `..e` 中的 `e`），仍按首次出现从左到右自动追加隐式 `QZero` 绑定并注入定义体作用域**（彻底消除 GHC 式“写一个 `forall` 被迫手抄全部类型变量”的样板惩罚）；
   - 非构造子位置遇到未绑定 `UIDENT` 立即报 `Unbound identifier`。
4. **无限定构造子延迟消解与 `handle` 操作归属消解**：`handle` 分支头 `Eff.op`（或唯一可见 `op`）消解至父 `Effect` 符号 `eff_ctor`，并将分支形参切分为前置操作参数 `params` 与末尾续体模式 `k_pat`。
5. **纯语法卫生脱糖**：
   - 省 `Unit` 前缀箭头 `SArrow (flav, None, ret)` $\Longrightarrow$ 补齐显式定义域 `Core.Prim.Unit`；
   - `SendFn (A ->[E] B)` / `Continuation s (A ->[E] B)`（含 `~>` 与省 `Unit` 前缀形式）$\Longrightarrow$ 重写为 `Core.Prim.SendFn [E] A B` / `Core.Prim.Continuation s [E] A B`；
   - `_.a.b` / `_.0` $\Longrightarrow$ `RLam ([RPat_var fresh], RDot (...))`；
   - `\:` / `λ:` `SThunk body` $\Longrightarrow$ `RLam ([RPat_lit LUnit], body)`；
   - `if cond then e1`（无 `else`）$\Longrightarrow$ `RIf (cond, e1, RLit LUnit)`；
   - `a ~> b` 与 `a ~>[E, ..e] b` 自动并入 `Core.Prim.Div` 标记；
   - **零打洞词法算子统一消解**：一元 `!e` / `~e` 消解为 `(!) e` / `(~) e`；惰性 `e1 ?? e2` / `e1 <|> e2` 脱糖为 `(??) e1 (\() -> e2)` / `(<|>) e1 (\() -> e2)`；除短路布尔 `&&`/`||`（降为 `RIf`）与列表 `::`（降为 `Cons`）外的全部中缀与赋值算子（含 `:=`、`+=`、`-=`、`*=`、`++=`）统一消解为词法一等函数调用 `(op) e1 e2`，仅保留与二元 `*`/`-` 同形的紧贴前缀 `*e` 和 `-e` 为 `RUnary (\`Deref | \`Neg, e)`。
6. **`#[test]` 条件剪除**与 **7. 输出无环模块图与定义级 Tarjan SCC `Dep_dag.t`**。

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

and r_eff_item =
  | REff_single of r_expr                       (* 单效应项或单变量简写 `->[e]` *)
  | REff_spread of r_expr                       (* `..e` 或 `..WebEffs Err` *)

and r_eff_row = r_eff_item list

and r_field_decl = {
  field_attrs     : r_attr list;
  field_name      : string;
  field_qty       : [ `Zero | `Omega ];
  field_implicits : r_binder list;
  field_ty        : r_expr;
  field_default   : r_expr option;
  field_span      : Span.t;
}

and r_brace_form =
  | RBrace_empty
  | RBrace_type_decl  of { embeds : r_expr list; fields : r_field_decl list }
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
  | RBracket of [ `Item of r_expr | `Spread of r_expr ] list (* 双向多态容器字面量 `[x, ..xs]` *)
  | REffRow of r_eff_row
  | RPi of r_binder * r_eff_row option * r_expr
  | RLam of r_pat list * r_expr
  | RApp of r_expr * [ `Positional of r_expr | `TypeApp of r_expr | `Named of (string * r_expr) list ]
  | RDot of r_expr * [ `Field of string | `TupleIdx of int ]
  | RUnary of [ `Deref | `Neg ] * r_expr
  | RLet of { is_rec : bool; pat : r_pat; ty_opt : r_expr option; rhs : r_expr; body : r_expr }
  | RLetOp of { let_op : Symbol.t; and_ops : (Symbol.t * r_pat * r_expr) list;
                pat : r_pat; rhs : r_expr; body : r_expr }
  | RSeq of r_expr * r_expr
  | RIf of r_expr * r_expr * r_expr
  | RMatch of r_expr * r_match_arm list
  | RHandle of { ret_arm : (r_pat * r_expr) option; ops : r_handler_op list }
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
  | RPat_slice of { prefix : r_pat list; rest : [ `None | `Ignore | `Bind of r_pat ]; suffix : r_pat list }
  | RPat_cons of r_pat * r_pat
  | RPat_record of { fields : (string * r_pat) list; has_rest : bool }
  | RPat_ascribe of r_pat * r_expr
  | RPat_or of r_pat * r_pat                    (* 两分支必须绑定完全相同的变量名集合并共享同一 Symbol.t *)
  | RPat_as of Symbol.t * r_pat                 (* `x @ pat` 同时绑定整体值与内部子模式 *)

and r_match_arm = {
  pat_alts : r_pat list list;                   (* 单行或多行并联 `| p1, q1 | p2, q2 [if guard] -> rhs` *)
  guard    : r_expr option;
  rhs      : r_expr;
  arm_span : Span.t;
}

and r_handler_op = {
  eff_ctor : Symbol.t;
  op_name  : string;
  params   : r_pat list;
  k_pat    : r_pat;
  body     : r_expr;
  op_span  : Span.t;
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
  companion_of   : Symbol.t option;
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
  impl_members   : (string * r_pat list * r_expr option * r_expr * Span.t) list;
  impl_span      : Span.t;
}

type modul = {
  module_path : string list;
  file_attrs  : r_attr list;
  imports     : Symbol.t list;
  reexports   : Symbol.t list;
  defs        : resolved_def list;
  impls       : resolved_impl list;
  dep_dag     : Dep_dag.t;
}
```
