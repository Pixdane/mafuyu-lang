# Layer 5 规范：打洞原语、`Lang_item` 全表、纯标准库与两层元编程

> **所属模块**：`compiler/lib/core/intrinsic_id.ml`、`compiler/lib/core/lang_item.ml`、`stdlib/`
> **核心纪律**：除 `stdlib/Core/Prim.mf` 中标记 `#[intrinsic("...")]` 的引导原语与标记 `#[lang("...")]` 的 `Lang_item` 钩子外，编译器**严禁硬编码任何标准库模块名或符号名**。

---

## 1. 打洞原语全表（`stdlib/Core/Prim.mf`）与 `Lang_item` 注册表

### 1.1 `Core.Prim` 完整引导原语表（零反向依赖 `Core.Prelude`）

```haskell
#![no_implicit_prelude]
// [1] 基础标量、归纳 Nat、区域引用与分离的动态装箱类型（默认宇宙 Type = Type 0）
#[intrinsic("ty.unit")]          pub val Unit         : Type
#[intrinsic("ty.void")]          pub val Void         : Type
#[intrinsic("ty.bool"), lang("bool_type")]
pub val Bool : Type
let Bool = False | True

#[intrinsic("ty.nat"), lang("nat_type")]
pub val Nat : Type
let Nat =
  | #[lang("nat_zero")] Zero
  | #[lang("nat_succ")] Succ Nat

#[intrinsic("ty.int")]           pub val Int          : Type   // 63 位有符号二补数整数（模 2^63 回绕）
#[intrinsic("ty.float")]         pub val Float        : Type
#[intrinsic("ty.char")]          pub val Char         : Type   // 21 位 Unicode 标量值
#[intrinsic("ty.string")]        pub val String       : Type   // 不可变 UTF-8 字符串（Send）
#[intrinsic("ty.imm_bytes")]     pub val ImmBytes     : Type   // 不可变字节序列（Send）
#[intrinsic("ty.bytes")]         pub val Bytes        : Type   // OS 级可变字节缓冲区（非 Send，由 PrimIo 守护）
#[intrinsic("ty.any_box")]       pub val AnyBox       : Type   // 局部单线程动态箱（非 Send，禁入 state）
#[intrinsic("ty.send_any_box")]  pub val SendAnyBox   : Type   // 跨 Domain 动态箱（装箱强制校验 Send a，满足 Send，禁入 state）
#[intrinsic("ty.region")]        pub val Region       : Type
#[intrinsic("ty.ref")]           pub val Ref          : Region -> Type -> Type
#[intrinsic("ty.array")]         pub val Array        : Region -> Type -> Type
#[intrinsic("ty.state_slot")]    pub val StateSlot    : Type -> Type
#[intrinsic("ty.send_fn")]       pub val SendFn       : Effects -> Type -> Type -> Type
#[intrinsic("ty.code")]          pub val Code         : Type -> Type
#[intrinsic("ty.continuation")]  pub val Continuation : Effects -> Type -> Type -> Type
#[intrinsic("ty.type_id")]       pub val TypeId       : Type

// [2] 前束宇宙多态命题相等与可判定证明桩
pub val Equal : {0 u : Level} -> {0 a : Type u} -> a -> a -> Type u
let Equal = | Refl : Equal x x

pub val (===) : {0 u : Level} -> {0 a : Type u} -> a -> a -> Type u
let (===) x y = Equal x y

#[intrinsic("proof.decide")]
pub val decide : {0 u : Level} -> {0 goal : Type u} -> goal

// [3] 零运行期槽位的不可拦截标记效应（静态禁止用户编写 handle 捕获！）
#[intrinsic("eff.div")]          pub val Div         : Effect
#[intrinsic("eff.prim_io")]      pub val PrimIo      : Effect
#[intrinsic("eff.ref")]          pub val RefEff      : Region -> Effect
#[intrinsic("eff.kernel_state")] pub val KernelState : Effect
#[intrinsic("eff.oneshot")]      pub val OneShot     : Effect

// [4] 直接定型于 State s 的尾恢复快路径、区域消除、KernelState 槽与一等 Continuation 原语
#[lang("state_effect")]
pub val State : Type -> Effect
let State s = {
  get : Unit -> s,
  set : s -> Unit,
}

#[intrinsic("eff.run_state")]
pub val primRunState : {0 s : Type} -> {0 e : Effects} -> {0 a : Type}
                    -> s -> (Unit -[State s | e]-> a) -[| e]-> (a, s)

#[intrinsic("ref.run_local")]
pub val runLocalRef : {0 a : Type} -> {0 e : Effects}
                   -> ({0 h : Region} -> Unit -[RefEff h, Div | e]-> a) -[Div | e]-> a

// 注：maskEff 为内建特殊推演形式（编译为 Core_ir.CMask），调用点 `@e1` 归一化后必须为静态已知的具体非标记效应构造头（静态拒绝抽象变量 `maskEff @h`！）
#[intrinsic("eff.mask")]
pub val maskEff : {0 e1 : Effect} -> {0 r : Effects} -> {0 a : Type}
               -> (Unit -[| r]-> a) -[e1 | r]-> a

#[intrinsic("kstate.get")] pub val primStateGet : {0 a : Type} -> StateSlot a -[KernelState]-> a
#[intrinsic("kstate.set")] pub val primStateSet : {0 a : Type} -> StateSlot a -> a -[KernelState]-> Unit

pub val ContErr : Type
let ContErr = ContAlreadyConsumed | ContStaleEpoch

#[intrinsic("cont.try_resume")]
pub val primContTryResume : {0 e : Effects} -> {0 a : Type} -> {0 b : Type} -> {0 r : Type}
                         -> (ContErr -> r) -> (b -> r) -> Continuation e a b -> a -[OneShot | e]-> r

#[intrinsic("cont.cancel")]
pub val contCancel : {0 e : Effects} -> {0 a : Type} -> {0 b : Type}
                  -> Continuation e a b -[OneShot | e]-> Bool

// [5] 标量算术、比较、字符串与 Bytes 完整原语集（偏运算统一采用 CPS 消除对 Option 的反向依赖）
#[intrinsic("nat.add")]       pub val natAdd        : Nat -> Nat -> Nat
#[intrinsic("nat.sub_sat")]   pub val natSubSat     : Nat -> Nat -> Nat
#[intrinsic("nat.mul")]       pub val natMul        : Nat -> Nat -> Nat
#[intrinsic("nat.div_cps")]   pub val natDivCps     : {0 r : Type} -> r -> (Nat -> r) -> Nat -> Nat -> r
#[intrinsic("nat.mod_cps")]   pub val natModCps     : {0 r : Type} -> r -> (Nat -> r) -> Nat -> Nat -> r
#[intrinsic("nat.eq")]        pub val natEq         : Nat -> Nat -> Bool
#[intrinsic("nat.lt")]        pub val natLt         : Nat -> Nat -> Bool
#[intrinsic("nat.le")]        pub val natLe         : Nat -> Nat -> Bool

#[intrinsic("int.add_wrap")]  pub val intAddWrap    : Int -> Int -> Int
#[intrinsic("int.sub_wrap")]  pub val intSubWrap    : Int -> Int -> Int
#[intrinsic("int.mul_wrap")]  pub val intMulWrap    : Int -> Int -> Int
#[intrinsic("int.neg_wrap")]  pub val intNegWrap    : Int -> Int
#[intrinsic("int.div_cps")]   pub val intDivCps     : {0 r : Type} -> r -> r -> (Int -> r) -> Int -> Int -> r // (onDivZero, onMinIntNegOneOverflow, onOk)
#[intrinsic("int.mod_cps")]   pub val intModCps     : {0 r : Type} -> r -> r -> (Int -> r) -> Int -> Int -> r
#[intrinsic("int.eq")]        pub val intEq         : Int -> Int -> Bool
#[intrinsic("int.lt")]        pub val intLt         : Int -> Int -> Bool
#[intrinsic("int.le")]        pub val intLe         : Int -> Int -> Bool
#[intrinsic("int.show")]      pub val intShow       : Int -> String
#[intrinsic("nat.show")]      pub val natShow       : Nat -> String

#[intrinsic("flt.add")]       pub val floatAdd      : Float -> Float -> Float
#[intrinsic("flt.sub")]       pub val floatSub      : Float -> Float -> Float
#[intrinsic("flt.mul")]       pub val floatMul      : Float -> Float -> Float
#[intrinsic("flt.div")]       pub val floatDiv      : Float -> Float -> Float
#[intrinsic("flt.rem")]       pub val floatRem      : Float -> Float -> Float // IEEE 754 截断浮点余数（OCaml Float.rem，满足 5.0 % 2.0 == 1.0！）
#[intrinsic("flt.pow")]       pub val floatPow      : Float -> Float -> Float
#[intrinsic("flt.neg")]       pub val floatNeg      : Float -> Float
#[intrinsic("flt.eq")]        pub val floatEq       : Float -> Float -> Bool
#[intrinsic("flt.lt")]        pub val floatLt       : Float -> Float -> Bool

#[intrinsic("chr.eq")]        pub val charEq        : Char -> Char -> Bool
#[intrinsic("chr.lt")]        pub val charLt        : Char -> Char -> Bool
#[intrinsic("chr.to_nat")]    pub val charToNat     : Char -> Nat
#[intrinsic("chr.from_cps")]  pub val charFromNatCps: {0 r : Type} -> r -> (Char -> r) -> Nat -> r

#[intrinsic("str.concat")]    pub val strConcat     : String -> String -> String
#[intrinsic("str.length")]    pub val strLength     : String -> Nat
#[intrinsic("str.eq")]        pub val strEq         : String -> String -> Bool
#[intrinsic("str.lt")]        pub val strLt         : String -> String -> Bool

#[intrinsic("bytes.create")]  pub val bytesCreate   : Nat -> Char -[PrimIo]-> Bytes
#[intrinsic("bytes.length")]  pub val bytesLength   : Bytes -[PrimIo]-> Nat
#[intrinsic("bytes.get_cps")] pub val bytesGetCps   : {0 r : Type} -> r -> (Char -> r) -> Bytes -> Nat -[PrimIo]-> r
#[intrinsic("bytes.set")]     pub val bytesSet      : Bytes -> Nat -> Char -[PrimIo]-> Bool

// [6] 封闭自动合成 Trait、编译期直接求值固化与 AnyBox / SendAnyBox 原语
#[intrinsic("trait.send")]          pub val Send                : Type -> Trait
#[intrinsic("trait.has_field")]     pub val HasField            : Type -> String -> Type -> Trait
#[intrinsic("trait.typerep")]       pub val TypeRep             : Type -> Trait
#[intrinsic("trait.comptime_val")]  pub val ComptimeVal         : Type -> Trait
// 内建特殊推演形式：实参在编译期纯沙箱 VM 中允许以 [Div]（含一般循环与 runLocalRef 局部可变数组）求值，
// 跑出的运行期值由编译器直接固化为 eff = ∅ 的静态 Core_ir 常量，无需手写 Code a 或派生 Lift！
#[intrinsic("meta.comptime")]       pub val comptime            : {0 a : Type} -> ComptimeVal a => a -> a
#[intrinsic("meta.reify_code")]     pub val reifyCode           : {0 a : Type} -> ComptimeVal a => a -> Code a
#[intrinsic("any.pack")]            pub val anyPack             : {0 a : Type} -> TypeRep a => a -> AnyBox
#[intrinsic("any.downcast")]        pub val primAnyDowncast     : {0 a : Type} -> {0 r : Type} -> TypeRep a => r -> (a -> r) -> AnyBox -> r
#[intrinsic("send_any.pack")]       pub val sendAnyPack         : {0 a : Type} -> TypeRep a => Send a => a -> SendAnyBox
#[intrinsic("send_any.downcast")]   pub val primSendAnyDowncast : {0 a : Type} -> {0 r : Type} -> TypeRep a => r -> (a -> r) -> SendAnyBox -> r
```

### 1.2 `Lang_item` 注册表与中缀运算符统一解析规则
- **统一中缀消解与调用点短路保证**：
  - 短路布尔 `&&` / `||`（`bool_type`）、惰性回退 `e1 ?? e2`（`fallback_unwrap_or_else`，调用点脱糖为 `Fallback.unwrapOrElse e1 (fn () -> e2)`）、**惰性择一 `e1 <|> e2`（`alternative_alt`，调用点脱糖为 `Alternative.alt e1 (fn () -> e2)`，语言级保证进入 `alt` 前绝不预求值右操作数 `e2`；对左偏实例 `Option`/`Result`/`Parser`，左支成功时不调用 thunk）**、列表构造 `::`（`list_type`）、命题相等 `===` 及一元前缀 `-x`（`num_neg`）经内置语法或 `Lang_item` 脱糖；
  - **其余全部二元中缀运算符（`+`, `-`, `*`, `/`, `%`, `**`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `++`, `<$>`, `<*>`, `<*`, `*>`, `.`, `$`, `|>`）均由 `Renamer` 直接解析为当前词法作用域内的同名函数 `(op)`**（一等函数值 `(??)` 与 `(<|>)` 亦在 `Core.Prelude` 提供严格求值包装定义以供高阶组合子传入）。
- **`Lang_item` 钩子全集**：`bool_type`, `nat_type`, `nat_zero`, `nat_succ`, `option_type`, `result_type`, `list_type`, `from_nat`, `num_neg`, `fallback_unwrap_or_else`, `alternative_alt`, `string_concat`, `display_to_string`, `monad_bind`, `functor_map`, `applicative_both`, `state_effect`, `fail_effect`, `rebuildable_trait`, `cli_run_main`, `eq_derive`, `ord_derive`, `show_derive`, `json_derive`, `cli_input_derive`。

### 1.3 封闭 Trait 自动合成契约
1. **`Send T`**：放行标量、`Nat`、`String`、`ImmBytes`、`TypeId`、`Code`、`SendAnyBox`、`Channel` 及不含 `CPi` 且字段递归满足 `Send` 的名义 `struct`/`enum`；静态拒绝 `Bytes`、`AnyBox`、`Ref`、`Array`、`StateSlot`、`Continuation` 与普通闭包 `a -> b`。
2. **`TypeRep T`**：仅对 `Type 0` 内闭合且不含 `Bytes`、`CPi`、`Ref`、`Array`、`StateSlot`、`Continuation`、`AnyBox`、`SendAnyBox` 的一阶不可变数据类型自动合成；`TypeId` 内嵌 `type_contract_hash`。
3. **`HasField R "f" A`（仅限非依赖 `QOmega` 运行期字段！）**：仅当 `R` 为对当前模块可见、数量为 `QOmega`（运行期物理保留）、**且字段类型 `A` 不依赖 `R` 的其他字段（$\text{FV}(A) \cap \text{fields}(R) = \emptyset$）**的名义 `struct` 时自动合成读取投影；**对 `QZero` 擦除字段或类型依赖接收者字段的成员（如 `Packet = { n : Nat, xs : Vec n Int }` 中的 `"xs"`，仅支持直接点投影 `p.xs : Vec p.n Int`）静态拒绝合成三参数 `HasField`**。
4. **`ComptimeVal T`（免 `Lift` 编译器直接固化的值准入！）**：对 `Type 0` 内闭合的标量、`Nat`、`String`、`ImmBytes`、多元组，以及非 `extern` 名义 `struct`/`enum`（要求全部 `QOmega` 字段递归满足 `ComptimeVal`，且若含 `QZero` 字段则全部属于 `RuntimeReverifiable`，不含不可重证的存在见证）自动合成；**静态拒绝函数闭包 `CPi`、`Bytes`、`Ref`、`Array`、`StateSlot`、`Continuation`、`AnyBox`、`SendAnyBox`、`Code` 与一切 `extern` 宿主句柄类型**。

---

## 2. 三档效应分类、入口无重复白名单与 `SendFn` 并发安全契约

1. **第一档（不可拦截标记效应）**：`Div`, `PrimIo`, `RefEff h`, `KernelState`, `OneShot`（禁止用户 `handle`；非 `stdlib/Core/` 的 `extern` 签名必带 `PrimIo`；`Bytes` 由 `PrimIo` 守护）。
2. **第二档（可模拟宿主效应）**：`Io`, `Fs`, `Env`, `Net`, `Clock`（在 `mafuyu live` 主循环中同时作为静止提交安全点）。
3. **第三档（纯库效应）**：`State s`, `Reader r`, `Writer w`, `Fail err`, `Abort`, `Scope`。
4. **入口白名单（强制无重复项！）**：`mafuyu eval` 强制空行 `∅`；`mafuyu run`/`build` 的 `run : In -[E]-> Out` 要求 `E` 取自白名单集合 `{ Io, Fs, Env, Net, Clock, PrimIo, KernelState, Div, OneShot, Fail err }`（配 `Show err`），**且每个效应构造器在 `E` 中至多出现一次（严禁声明重复效应如 `[Io, Io]`，与 `Cli.runMain` 为每类宿主效应仅安装单层根处理器的运行时严格对齐）**；`mafuyu live`/`repl` 在根部拦截未捕获 `Fail` 原地挂起进入 `Restart_mgr`。
5. **`SendFn.mk` 捕获集静态检查与 `Domain.spawn` 独立 `evv` 隔离**：
   - 内置特殊构造形式 `SendFn.mk : (a -[HostEffs]-> b) -> SendFn HostEffs a b` **仅接受显式函数字面量 `fn x -> body` 或顶层全局符号**：推演器遍历 $\text{FV}(\text{body})$，强制校验每一个被捕获词法变量的类型满足 `Send`（阻断在普通闭包中暗藏 `Ref`/`Bytes`/`StateSlot` 跨线程逃逸），并校验 `HostEffs` 仅包含无局部状态的线程安全宿主/标记效应子集 `{ Io, Fs, Env, Net, Clock, PrimIo, Div, OneShot, Fail err }`（严禁含 `State`、`KernelState` 或 `RefEff`）；
   - `Domain.spawn` 在新 OS `Domain` 启动时安装全新的独立默认宿主 `evv`（绝不共享父线程局部 Handler 栈），并在 Live 模式下校验及继承父纤程 `birth_epoch`。

---

## 3. 纯标准库核心模块契约（分离 `Neg`、完整运算符与带 `maskEff` 的 `modify`）

### 3.1 无环引导分层：`stdlib/Core/Types.mf` → `Data.*` → `stdlib/Core/Prelude.mf`

为严格遵守模块导入图无环规则（`Dep_dag`），基础代数类型与核心契约置于 `Core.Types`（携带 `#![no_implicit_prelude]`），伴生模块 `Data.Option`、`Data.Result`、`Data.List`、`Data.String` 亦携带 `#![no_implicit_prelude]` 并仅单向导入 `Core.Prim` + `Core.Types`；最后由 `Core.Prelude` 统一重导出并定义全局运算符：

```haskell
#![no_implicit_prelude]
// === Stage 1: stdlib/Core/Types.mf ===
import Core.Prim.{ Bool, False, True, Nat, Float, String, natEq, natLt, natLe, floatDiv, floatRem }

#[lang("option_type")]
pub val Option : Type -> Type
let Option a = None | Some a

#[lang("result_type")]
pub val Result : Type -> Type -> Type
let Result e a = Err e | Ok a

#[lang("list_type")]
pub val List : Type -> Type
let List a = Nil | Cons a (List a)

pub val Ordering : Type
let Ordering = LT | EQ | GT

// ArithErr：除零触发 DivByZero；有符号整数 min_int / -1 除法溢出或显式 checked 算术溢出触发 IntOverflow！
pub val ArithErr : Type
let ArithErr = DivByZero | IntOverflow

pub val FromNat : Type -> Trait
let FromNat a = {
  #[lang("from_nat")] fromNat : Nat -> a,
}

// Num 仅含加、减（Nat 上为饱和减法）、乘；一元取负单独拆入 Neg（Nat 不实现 Neg，静态拒绝 `-5 : Nat`！）
pub val Num : Type -> Trait
let Num a = {
  ..FromNat a,
  add : a -> a -> a,
  sub : a -> a -> a,
  mul : a -> a -> a,
}

pub val Neg : Type -> Trait
let Neg a = {
  #[lang("num_neg")] neg : a -> a,
}

// DivMod 显式声明函数依赖 `#[fundep("a -> e")]`：校验每条实例 FV(e) ⊆ FV(a) 且仅按 `a` 判重！
#[fundep("a -> e")]
pub val DivMod : Type -> Effects -> Trait
let DivMod a e = {
  div : a -> a -[| e]-> a,
  rem : a -> a -[| e]-> a,
}

impl DivMod Float [] = {
  div x y = floatDiv x y,
  rem x y = floatRem x y,
}

pub val Pow : Type -> Type -> Trait
let Pow a b = {
  pow : a -> b -> a,
}

pub val Semigroup : Type -> Trait
let Semigroup a = {
  append : a -> a -> a,
}

pub val Eq : Type -> Trait
let Eq a = {
  eq  : a -> a -> Bool,
  neq : a -> a -> Bool = fn x y -> if eq x y then False else True,
}

pub val Ord : Type -> Trait
let Ord a = {
  ..Eq a,
  compare : a -> a -> Ordering,
  lt      : a -> a -> Bool = fn x y -> match compare x y with { | LT -> True  | _ -> False },
  le      : a -> a -> Bool = fn x y -> match compare x y with { | GT -> False | _ -> True  },
  gt      : a -> a -> Bool = fn x y -> match compare x y with { | GT -> True  | _ -> False },
  ge      : a -> a -> Bool = fn x y -> match compare x y with { | LT -> False | _ -> True  },
}

impl Eq Nat = { eq x y = natEq x y }
impl Ord Nat = {
  compare x y = if natEq x y then EQ else if natLt x y then LT else GT,
  lt x y      = natLt x y,
  le x y      = natLe x y,
  gt x y      = natLt y x,
  ge x y      = natLe y x,
}

pub val Show : Type -> Trait
let Show a = { show : a -> String }

pub val Display : Type -> Trait
let Display a = {
  #[lang("display_to_string")] display : a -> String,
}
impl Display String = { display s = s }

pub val Fallback : (Type -> Type) -> Trait 1
let Fallback f = {
  #[lang("fallback_unwrap_or_else")] unwrapOrElse : {0 a : Type} -> {0 e : Effects} -> f a -> (Unit -[| e]-> a) -[| e]-> a,
}

// 单参 FAM 体系（Trait 1）：回调效应行 `{0 e : Effects}` 在成员方法调用处量化！
// 同一容器（如 Option 或抽象 `Functor f =>` 参数）既可映射纯函数得 `[]`，又可映射 `Io` 函数得 `[Io]`！
pub val Functor : (Type -> Type) -> Trait 1
let Functor f = {
  map : {0 a : Type} -> {0 b : Type} -> {0 e : Effects} -> (a -[| e]-> b) -> f a -[| e]-> f b,
}

pub val Applicative : (Type -> Type) -> Trait 1
let Applicative f = {
  ..Functor f,
  pure : {0 a : Type} -> a -> f a,
  both : {0 a : Type} -> {0 b : Type} -> {0 e : Effects} -> f a -> f b -[| e]-> f (a, b),
}

pub val Alternative : (Type -> Type) -> Trait 1
let Alternative f = {
  ..Applicative f,
  empty                          : {0 a : Type} -> f a,
  #[lang("alternative_alt")] alt : {0 a : Type} -> {0 e : Effects} -> f a -> (Unit -[| e]-> f a) -[| e]-> f a,
}

pub val Monad : (Type -> Type) -> Trait 1
let Monad m = {
  ..Applicative m,
  bind : {0 a : Type} -> {0 b : Type} -> {0 e : Effects} -> m a -> (a -[| e]-> m b) -[| e]-> m b,
}
```

```haskell
#![no_implicit_prelude]
// === Stage 3: stdlib/Core/Prelude.mf（零循环单向汇聚 Core.Prim、Core.Types 与四个基础伴生模块） ===
pub import Core.Prim.{ Unit, Void, Bool, False, True, Nat, Zero, Succ, Int, Float, Char, String, Equal, Refl, (===), decide, Div, PrimIo, KernelState, OneShot, Send, HasField, TypeRep, ComptimeVal, comptime }
pub import Core.Types.{ Option, None, Some, Result, Err, Ok, List, Nil, Cons, Ordering, LT, EQ, GT, ArithErr, DivByZero, IntOverflow, FromNat, Num, Neg, DivMod, Pow, Semigroup, Eq, Ord, Show, Display, Fallback, Functor, Applicative, Alternative, Monad }
pub import Data.Option
pub import Data.Result
pub import Data.List
pub import Data.String

// 全部中缀与绑定运算符标准定义（中缀语法与 `(op)` 一等值统一绑定至此处！）
pub val (+)   : Num a => a -> a -> a                                       let (+) x y   = Num.add x y
pub val (-)   : Num a => a -> a -> a                                       let (-) x y   = Num.sub x y
pub val (*)   : Num a => a -> a -> a                                       let (*) x y   = Num.mul x y
pub val (/)   : {0 e : Effects} -> DivMod a e => a -> a -[| e]-> a         let (/) x y   = DivMod.div x y
pub val (%)   : {0 e : Effects} -> DivMod a e => a -> a -[| e]-> a         let (%) x y   = DivMod.rem x y
pub val (**)  : Pow a b => a -> b -> a                                     let (**) x y  = Pow.pow x y
pub val (++)  : Semigroup a => a -> a -> a                                 let (++) x y  = Semigroup.append x y
pub val (==)  : Eq a => a -> a -> Bool                                     let (==) x y  = Eq.eq x y
pub val (!=)  : Eq a => a -> a -> Bool                                     let (!=) x y  = Eq.neq x y
pub val (<)   : Ord a => a -> a -> Bool                                    let (<) x y   = Ord.lt x y
pub val (<=)  : Ord a => a -> a -> Bool                                    let (<=) x y  = Ord.le x y
pub val (>)   : Ord a => a -> a -> Bool                                    let (>) x y   = Ord.gt x y
pub val (>=)  : Ord a => a -> a -> Bool                                    let (>=) x y  = Ord.ge x y
pub val (<$>) : {0 e : Effects} -> Functor f => (a -[| e]-> b) -> f a -[| e]-> f b
let (<$>) f x = Functor.map f x
pub val (<*>) : {0 e : Effects} -> Applicative f => f (a -[| e]-> b) -> f a -[| e]-> f b
let (<*>) ff fx = Functor.map (fn pair -> (pair.0) (pair.1)) (Applicative.both ff fx)
pub val (<*)  : {0 e : Effects} -> Applicative f => f a -> f b -[| e]-> f a
let (<*) fa fb = Functor.map (fn pair -> pair.0) (Applicative.both fa fb)
pub val (*>)  : {0 e : Effects} -> Applicative f => f a -> f b -[| e]-> f b
let (*>) fa fb = Functor.map (fn pair -> pair.1) (Applicative.both fa fb)
pub val (??)  : {0 e : Effects} -> Fallback f => f a -> a -[| e]-> a
let (??) x y  = Fallback.unwrapOrElse x (fn () -> y)
pub val (<|>) : {0 e : Effects} -> Alternative f => f a -> f a -[| e]-> f a
let (<|>) x y = Alternative.alt x (fn () -> y)
pub val (.)   : {0 e : Effects} -> (b -[| e]-> c) -> (a -[| e]-> b) -> a -[| e]-> c
let (.) g f = fn x -> g (f x)
pub val ($)   : {0 e : Effects} -> (a -[| e]-> b) -> a -[| e]-> b
let ($) f x = f x
pub val (|>)  : {0 e : Effects} -> a -> (a -[| e]-> b) -[| e]-> b
let (|>) x f = f x

#[lang("monad_bind")]
pub val (let*) : {0 e : Effects} -> Monad m => m a -> (a -[| e]-> m b) -[| e]-> m b
let (let*) x k = Monad.bind x k

#[lang("functor_map")]
pub val (let+) : {0 e : Effects} -> Functor f => f a -> (a -[| e]-> b) -[| e]-> f b
let (let+) x k = Functor.map k x

#[lang("applicative_both")]
pub val (and+) : {0 e : Effects} -> Applicative f => f a -> f b -[| e]-> f (a, b)
let (and+) x y = Applicative.both x y
```

### 3.2 `Effect.State`、`Effect.Continuation`、`Sys.Kernel` 与 `Data.Rebuildable` / `Set`

```haskell
// === stdlib/Effect/State.mf ===
// 严格遵守 Core_lint 情形 B：先读取当前层状态，在 maskEff @(State s) 遮罩下调用纯/外层回调 f，再写回当前层！
pub import Core.Prim.{ State }

pub val modify : {0 s : Type} -> {0 e : Effects} -> (s -[| e]-> s) -[State s | e]-> Unit
let modify f =
  let cur = State.get () in
  let next = Core.Prim.maskEff @(State s) (fn () -> f cur) in
  State.set next

pub val run : {0 s : Type} -> {0 e : Effects} -> {0 a : Type} -> s -> (Unit -[State s | e]-> a) -[| e]-> (a, s)
let run init body = Core.Prim.primRunState init body

// === stdlib/Effect/Continuation.mf ===
pub val tryResume : {0 e : Effects} -> {0 a : Type} -> {0 b : Type}
                 -> Continuation e a b -> a -[OneShot | e]-> Result ContErr b
let tryResume cont v = Core.Prim.primContTryResume Err Ok cont v

pub val cancel : {0 e : Effects} -> {0 a : Type} -> {0 b : Type}
              -> Continuation e a b -[OneShot | e]-> Bool
let cancel cont = Core.Prim.contCancel cont

// === stdlib/Data/AnyBox.mf ===
pub val pack         : {0 a : Type} -> TypeRep a => a -> AnyBox               let pack x = Core.Prim.anyPack x
pub val downcast     : {0 a : Type} -> TypeRep a => AnyBox -> Option a        let downcast b = Core.Prim.primAnyDowncast None Some b
pub val packSend     : {0 a : Type} -> TypeRep a => Send a => a -> SendAnyBox let packSend x = Core.Prim.sendAnyPack x
pub val downcastSend : {0 a : Type} -> TypeRep a => SendAnyBox -> Option a    let downcastSend b = Core.Prim.primSendAnyDowncast None Some b

// === stdlib/Sys/Kernel.mf（KernelState 属无槽位标记集 M，[| e] <= [KernelState | e] 天然成立！） ===
pub val get : {0 a : Type} -> StateSlot a -[KernelState]-> a
let get slot = Core.Prim.primStateGet slot

pub val set : {0 a : Type} -> StateSlot a -> a -[KernelState]-> Unit
let set slot v = Core.Prim.primStateSet slot v

pub val modify : {0 a : Type} -> {0 e : Effects} -> StateSlot a -> (a -[| e]-> a) -[KernelState | e]-> Unit
let modify slot f =
  let cur = Core.Prim.primStateGet slot in
  Core.Prim.primStateSet slot (f cur)

// === stdlib/Data/Rebuildable.mf & stdlib/Data/Set.mf ===
#[lang("rebuildable_trait")]
pub val Rebuildable : Type -> Type -> Trait
let Rebuildable c elem = {
  toElements      : c -> List elem,
  fromListRebuild : List elem -> Result String c, // 发生新键相等冲突时返回 Err 触发 MigrationPrompt
}

pub opaque val Set : (a : Type) -> (ord : Ord a) => Type
let Set a = | MkSet (Tree a)

pub val union : (ord : Ord a) => Set a @{ord = ord} -> Set a @{ord = ord} -> Set a @{ord = ord}
let union s1 s2 = mergeTrees @{ord = ord} s1 s2

// === stdlib/Sys/Fs.mf（遵循标准库约定：纯属性无尾 Unit，副作用方法显式接收尾 Unit！） ===
pub val Fs : Effect
let Fs = {
  openFile : String -> File,
  readAll  : File -> String,
  close    : File -> Unit,
}

pub opaque val File : Type
extern File = [ocaml| Unix.file_descr |]

pub mod File = {
  pub val readAll : File -> Unit -[Fs]-> String
  let readAll f () = Fs.readAll f

  pub val close : File -> Unit -[Fs]-> Unit
  let close f () = Fs.close f
}

pub val open : String -[Fs]-> File
let open path = Fs.openFile path

// === stdlib/Sys/Domain.mf ===
pub opaque val Domain : Type -> Type
extern Domain a = [ocaml| 'a Mafuyu_runtime.Domain_rt.t |]

pub val spawn : {0 e : Effects} -> {0 b : Type} -> Send b => SendFn e Unit b -[PrimIo]-> Domain b
extern spawn = [ocaml| Mafuyu_runtime.Domain_rt.spawn |]

pub val join : {0 b : Type} -> Domain b -[PrimIo]-> b
extern join = [ocaml| Mafuyu_runtime.Domain_rt.join |]

// === stdlib/Sys/Channel.mf（末段模块名 Channel 与类型名一致，导出 create / send / recv，与 Layer 4 Channel.send/recv 完全对齐！） ===
pub opaque val Channel : Type -> Type
extern Channel a = [ocaml| 'a Mafuyu_runtime.Channel_rt.t |]

pub val create : {0 a : Type} -> Send a => Nat -[PrimIo]-> Channel a
extern create = [ocaml| Mafuyu_runtime.Channel_rt.create |]

pub val send : {0 a : Type} -> Send a => Channel a -> a -[PrimIo]-> Unit
extern send = [ocaml| Mafuyu_runtime.Channel_rt.send |]

pub val recv : {0 a : Type} -> Send a => Channel a -[PrimIo]-> a
extern recv = [ocaml| Mafuyu_runtime.Channel_rt.recv |]
```

---

## 4. 直接 `comptime` 值求值与两层元编程契约（Milestone 5 规范）

### 4.1 零样板直接编译期值计算：`comptime expr`（免 `Code a`、免手写 `Lift`）
当仅需在编译期预计算常量表、静态解析正则/配置结构而无需操作语法树时，直接书写普通调用 `comptime expr`（如 `let crcTable = comptime (buildCrcTable 256)`）：
1. **静态隔离与效应准入**：推演器将 `Core.Prim.comptime` 识别为内建特殊推演形式——要求 `expr` 的具体闭合类型 `a` 满足 `ComptimeVal a`，**不引用任何外层局部运行期（`QOmega`）变量**（写 `fn x -> comptime (x + 1)` 立即报编译期引用运行期变量错误），且在允许效应行为 **`[Div]`** 的上下文下检查 `expr`（允许内部自由使用一般递归 `~>` 与 `runLocalRef` 局部可变引用/数组加速制表，同时 100% 静态拒绝 `PrimIo`、`Io`、`Fs`、`Net`、`KernelState`、`State`、`OneShot` 等一切外部或未封闭效应！）；
2. **沙箱求值与编译器直接固化（Reification）**：在步数上限 `max_meta_steps = 200_000` 的编译期纯沙箱 Live VM 中执行降级后的 `expr`（超步数或触发未捕获 `Fail` 直接报带 `Span` 的编译错误），拿到运行期内存值 `v` 后，**编译器按具体类型 `a` 直接递归遍历 `v` 将其固化为 `Core_ir` 纯构造子/字面量树 `tm_const`**（对含 `RuntimeReverifiable` `0` 精化的结构体自动重调 `Decide` 合成证明，并送交 `Core_lint` 核验 `tm_const : a` 且对外效应严格为空 **`eff = ∅`**！）；
3. **增量热更与静态后端优化**：求值过程中调用的全部顶层函数自动向 `Live_graph` 写入 `CompileTime` 边（若 `comptime` 位于类型签名索引位置则同步写入 `epoch_unfolded_defs`）；在 `mafuyu build` 原生后端中，复合 `comptime` 常量直接提升为模块级只读静态绑定，运行期零重复构建开销。

### 4.2 第一层元编程：卫生有类型代码引用 `[| ... |]`（`Code a`）与 `reifyCode`
`[| expr |]` 分配新鲜 `hygiene_scope` 执行双向类型检查（需要把编译期算出的 `ComptimeVal a` 值嵌入代码模板时，直接调用 `$(Core.Prim.reifyCode val)` 复用同一固化器转为 `Code a`，无需手写 `Lift` 实例）；顶层 `$(macro_call)` 在禁 `PrimIo`/`KernelState`、限步 `max_meta_steps = 200_000` 的 VM 纯沙箱求值并登记 `CompileTime` 边。

### 4.3 第二层元编程：完整构造式 `Meta` AST（含效应箭头、全字面量与局部 `let`/`let*`）

```haskell
pub val Ident : Type
let Ident = | MkIdent { name : String, scope : Nat }

pub val ReflectedType : Type
let ReflectedType =
  | RTCon   { path : List String, args : List ReflectedType }
  | RTVar   { ident : Ident }
  | RTTuple (List ReflectedType)
  | RTArrow { qtyIsZero : Bool, eff : List ReflectedType, dom : ReflectedType, cod : ReflectedType }

pub val FieldInfo : Type
let FieldInfo = {
  name       : String,
  attrs      : List (String, List String),
  qtyIsZero  : Bool,
  fieldType  : ReflectedType,
  hasDefault : Bool,
}

pub val CtorInfo : Type
let CtorInfo = {
  name   : String,
  attrs  : List (String, List String),
  fields : List FieldInfo,
  isGadt : Bool,
}

pub val TypeInfo : Type
let TypeInfo =
  | StructInfo    { path : List String, typeParams : List Ident, fields : List FieldInfo }
  | EnumInfo      { path : List String, typeParams : List Ident, ctors  : List CtorInfo }
  | PrimitiveInfo { name : String }
  | OpaqueInfo    { path : List String }

pub val RawPat : Type
let RawPat =
  | RPWild
  | RPVar     Ident
  | RPLitBool Bool
  | RPLitNat  Nat
  | RPLitStr  String
  | RPCtor    (List String) (List RawPat)
  | RPTuple   (List RawPat)
  | RPRecord  (List (String, RawPat)) Bool

pub val RawExpr : Type
let RawExpr =
  | REVar      Ident
  | REGlobal   (List String)
  | RELitBool  Bool
  | RELitNat   Nat
  | RELitInt   Int
  | RELitFloat Float
  | RELitChar  Char
  | RELitStr   String
  | REApp      RawExpr RawExpr
  | RELam      (List RawPat) RawExpr
  | RELet      RawPat RawExpr RawExpr
  | RELetOp    String RawPat RawExpr RawExpr      // 支撑 Json / CliInput 派生生成 `let* field = ... in` 校验链！
  | RESeq      RawExpr RawExpr
  | REIf       RawExpr RawExpr RawExpr
  | REMatch    RawExpr (List (List RawPat, RawExpr))
  | REStruct   (List (String, RawExpr))

pub val RawMemberImpl : Type
let RawMemberImpl = {
  memberName : String,
  params     : List RawPat,
  body       : RawExpr,
}

pub val RawDecl : Type
let RawDecl =
  | RDHelperLet { fnName : Ident, sigType : ReflectedType, arms : List (List RawPat, RawExpr) }
  | RDImpl      { constraints : List ReflectedType, traitHead : ReflectedType, members : List RawMemberImpl }

#[intrinsic("eff.meta")]
pub val Meta : Effect
let Meta = {
  reflect    : ReflectedType -> TypeInfo,
  emitDecl   : RawDecl -> Unit,
  fail       : {0 a : Type} -> String -> a,
  freshIdent : String -> Ident,
}
```

---

## 5. 全景交叉验证示例（全称量化 `withStdoutAudit` 与 `run` 均严格通过 `Core_lint`）

```haskell
#![ocaml_dep("unix")]
import Sys.Fs
import Sys.Io
import Sys.Kernel
import Data.Set.{ Set }

// 1. 名义结构体：Ord Nat 直接规约为 natLe 原子，decide 在编译期证明，State_store 生成 check_invariants
pub val BaseCfg : Type
let BaseCfg = {
  host : String = "127.0.0.1",
  port : Nat    = 8080,
  0 validPort : (port >= 1 && port <= 65535) === True = decide,
}

#[derive(Eq, Show, CliInput)]
pub val AppCfg : Type
let AppCfg = {
  ..BaseCfg,
  workers : Nat = 4,
}

// 2. 多分支枚举免前导 `|`；单构造子枚举带前导 `|`
pub val Phase : Type
let Phase = Disconnected | Connecting | Authed

pub val Conn : Phase -> Type
let Conn p =
  | Disconnected                                 : Conn Disconnected
  | Connecting { retry : Nat = 0 }               : Conn Connecting
  | Authed     { user : String, token : String } : Conn Authed

// 3. 依赖长度向量：常数偏移 VNat 范式保证 (Succ m) + n 定义等于 Succ (m + n)
pub val Vec : Nat -> Type -> Type
let Vec n a =
  | VNil  : Vec Zero a
  | VCons : a -> Vec m a -> Vec (Succ m) a

pub val append : Vec m a -> Vec n a -> Vec (m + n) a
let append
  | VNil,         ys -> ys
  | VCons x rest, ys -> VCons x (append rest ys)

// 4. 词法作用域尾恢复 Handler（对照展示日常共享 `Io` 版与严格遮罩隔离版）：
pub val Audit : Effect
let Audit = {
  record : String -> Unit,
}

// 4a. 常规推荐写法：回调 `body` 与 `Audit` 共享外层同一个 `Io` 处理器，回调内可自由调用 `Io.println` 且外层仅需单层 `Io`！
pub val withStdoutAudit : {0 e : Effects} -> {0 a : Type} -> (Unit -[Audit, Io | e]-> a) -[Io | e]-> a
let withStdoutAudit body =
  handle body () with Audit {
    record msg = Io.println [s|[AUDIT] $(msg)|],
  }

// 4b. 严格效应隔离写法：当回调被约束为不含包装器内部 `Io` 的 `Unit -[Audit | e]-> a` 时，经 `maskEff @Io` 精确剥去 `Io` 层！
pub val withIsolatedAudit : {0 e : Effects} -> {0 a : Type} -> (Unit -[Audit | e]-> a) -[Io | e]-> a
let withIsolatedAudit body =
  handle (Core.Prim.maskEff @Io body) with Audit {
    record msg = Io.println [s|[AUDIT] $(msg)|],
  }

// 5. 用户 extern 显式声明 PrimIo
pub val hostPid : Unit -[PrimIo]-> Int
extern hostPid = [ocaml| Unix.getpid |]

// 6. 活内核一阶 state + 效应精确闭合的入口 run
state bootCount : Nat = 0

pub val run : AppCfg -[Fs, Io, PrimIo, KernelState]-> String
let run cfg =
  Kernel.modify bootCount (fn n -> n + 1);
  withStdoutAudit fn () ->
    let f = Fs.open "motd.txt" in
    defer f.close () in
    let banner = (f.readAll ()).trim in
    if cfg.workers > 1 then Audit.record cfg.host else ();
    let user = match Conn.Authed { user = "admin", token = "ok" } with {
      | Authed { user, .. } -> user
    } in
    [s|PID=$((hostPid ()).show) | user=$(user) | $(banner)|]
```
