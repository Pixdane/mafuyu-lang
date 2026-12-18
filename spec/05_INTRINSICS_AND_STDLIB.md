# Layer 5 规范：打洞原语、黄金三角标准库、`Async`/`Thread` 并发与两层元编程

> **所属模块**：`compiler/lib/core/intrinsic_id.ml`、`compiler/lib/core/lang_item.ml`、`stdlib/`
> **核心纪律**：除 `stdlib/` 中标记 `#[intrinsic("...")]` 的引导原语（集中于 `Core/Prim.mf` 与 `Core/Meta.mf`）及标记 `#[lang("...")]` 的最小化 `Lang_item` 钩子外，编译器**严禁硬编码任何标准库模块名或符号名**。全文件所有代码均严格符合 [mafuyu_v2.mly](mafuyu_v2.mly) 11 硬保留字文法。

---

## 1. 打洞原语全表（`stdlib/Core/Prim.mf`）与 `Lang_item` 注册表

### 1.1 `Core.Prim` 完整引导原语表（零反向依赖 `Core.Prelude`）

```haskell
#![no_implicit_prelude]

// [1] 基础标量、归纳 Nat、词法 Region 句柄族、受管多核与动态装箱类型（默认宇宙 Type = Type 0）
#[intrinsic("ty.unit")]
Unit : Type

#[intrinsic("ty.void")]
Void : Type

#[intrinsic("ty.bool"), lang("bool_type")]
Bool : Type
Bool = False | True

#[intrinsic("ty.nat"), lang("nat_type")]
Nat : Type
Nat =
  | #[lang("nat_zero")] Zero
  | #[lang("nat_succ")] Succ Nat

#[intrinsic("ty.int")]                    Int          : Type   // 63 位有符号二补数整数（模 2^63 回绕）
#[intrinsic("ty.float")]                  Float        : Type
#[intrinsic("ty.char")]                   Char         : Type   // 21 位 Unicode 标量值
#[intrinsic("ty.string")]                 String       : Type   // 不可变 UTF-8 字符串（Send）
#[intrinsic("ty.imm_bytes")]              ImmBytes     : Type   // 零拷贝冻结不可变字节序列（Send）
#[intrinsic("ty.bytes")]                  Bytes        : Type   // 非受管可变字节缓冲区（非 Send，由 Unsafe 守护）
#[intrinsic("ty.any_box")]                AnyBox       : Type   // 单线程动态箱（非 Send，禁入 #[state]）
#[intrinsic("ty.send_any_box")]           SendAnyBox   : Type   // 跨 Domain 动态箱（装箱校验 Send a，禁入 #[state]）
#[intrinsic("ty.region")]                 Region       : Type
#[intrinsic("ty.scope"), opaque]          Scope        : Region -> Effects -> Type  // 对 Region 不变，对 Effects 逆变
#[intrinsic("ty.cell"), opaque]           Cell         : Region -> Type -> Type     // 分层无闭包局部可变槽（no_local_closure(s, a)，免 Div）
#[intrinsic("ty.ref"), opaque]            Ref          : Region -> Type -> Type     // 动态有环高阶引用槽（允许 s ∈ FV(a)，new 带 ~>）
#[intrinsic("ty.mut_buf"), opaque]        MutBuf       : Region -> Type
#[intrinsic("ty.boundary"), opaque]       Boundary     : Region -> Type -> Type
#[intrinsic("ty.array"), lang("array_type")] Array     : Type -> Type               // 默认一维连续紧致不可变数组（元素满足 Send 时为 Send）
#[intrinsic("ty.mut_array"), opaque]      MutArray     : Region -> Type -> Type     // 定长局部原地可变数组（支撑纯 .mf 实现 MutVec / MutMap / MutSet）
#[intrinsic("ty.raw_cont"), opaque]       RawCont      : Effects -> Type -> Type -> Type
#[intrinsic("ty.continuation"), opaque]   Continuation : Region -> Effects -> Type -> Type -> Type
#[intrinsic("ty.domain"), opaque]         Domain       : Type -> Type               // 非 Send（所有权句柄），禁入 #[state]
#[intrinsic("ty.channel"), opaque]        Channel      : Type -> Type               // Send（跨核安全通道），禁入 #[state]
#[intrinsic("ty.state_slot")]             StateSlot    : Type -> Type
#[intrinsic("ty.send_fn")]                SendFn       : Effects -> Type -> Type -> Type
#[intrinsic("ty.code")]                   Code         : Type -> Type
#[intrinsic("ty.type_id")]                TypeId       : Type

// [2] 前束宇宙多态命题相等与可判定算术证明桩
Equal : forall (u : Level) (a : Type u). a -> a -> Type u
Equal a1 a2 = | Refl : Equal x x

(===) : forall (u : Level) (a : Type u). a -> a -> Type u
(===) x y = Equal x y

#[intrinsic("proof.decide")]
decide : forall (u : Level) (goal : Type u). goal

// 交互式占位原语：仅允许出现在 QOmega 运行期位置（Core_lint 静态禁止进入 mode = Type / QZero 证明位置）；
// 在 `mafuyu live` 模式下携带调用点 `.mf` Span 原地挂起至 Restart_mgr，支持热补代码后 RetryDef 接着运行！
#[intrinsic("debug.todo")]
todo : forall (u : Level) (a : Type u). String -> a

// [3] 六大零运行期槽位物理标记（占 0 个 evv 槽，静态禁止用户编写 handle 捕获！）
#[intrinsic("eff.div")]        Div       : Effect            // 一般递归/可能发散（即 `~>`）
#[intrinsic("eff.local")]      Local     : Region -> Effect  // QTT `0` 词法作用域局部非纯能力与防逃逸锁
#[intrinsic("eff.thread")]     Thread    : Effect            // 受管多核 Domain + Channel 硬件并行标记
#[intrinsic("eff.live_state")] LiveState : Effect            // 主协调纤程专属顶层 #[state] 读写标记
#[intrinsic("eff.unsafe")]     Unsafe    : Effect            // 裸 extern / 裸 Bytes 非受管信任边界
#[intrinsic("eff.ffi")]        FFI       : Effect            // 经 Unsafe.io 担保内存安全的宿主物理 I/O

// [4] 两扇唯一消解 Unsafe 的信任闸门（全工程审计检索 `Unsafe.` 即可定位全部可信基边界）
#[intrinsic("unsafe.pure")]
unsafePure : (->[Unsafe, ..e] a) ->[e] a

#[intrinsic("unsafe.io")]
unsafeIo : (->[Unsafe, ..e] a) ->[FFI, ..e] a

// [5] 显式位置遮罩（编译为 Core_ir.CMask { skip = 0 | 1 }；maskBehind 支持异参同构造头如 Yield a vs Yield b）
#[intrinsic("eff.mask")]
maskEff : forall (e1 : Effect). (->[r] a) ->[e1, ..r] a

#[intrinsic("eff.mask_behind")]
maskBehindEff : forall (e_masked : Effect) (e_top : Effect). (->[e_top, ..r] a) ->[e_top, e_masked, ..r] a

// [6] 词法 `Local` / `Scope`、`Cell` / `Ref`、不可变 `Array` 与 `MutArray` / `MutBuf` / `Boundary` 原语
// 纯内存局部过程式沙箱（Erase 后 0 运行期指令，全函数 `->`）
#[intrinsic("local.run")]
localRun : (forall s. ->[Local s, ..e] a) ->[e] a

// 带运行时 LIFO 资源析构/回滚与并发子任务监管器的扩展局部块（同时激活 Local s，全函数 `->`）
#[intrinsic("scope.run")]
scopeRun : (forall s. Scope s e ->[Local s, ..e] a) ->[e] a

#[intrinsic("scope.on_exit")]
scopeOnExit : Scope s e -> (->[Local s, ..e] Unit) ->[Local s] Unit

#[intrinsic("scope.on_abort")]
scopeOnAbort : Scope s e -> (->[Local s, ..e] Unit) ->[Local s] Unit

#[intrinsic("scope.uncancelable")]
scopeUncancelable : (->[e] a) ->[e] a

#[intrinsic("scope.adopt")]
scopeAdopt : Scope s e -> RawCont ek a b ->[Local s] Continuation s (a ->[..ek] b)

#[intrinsic("cont.try_resume_cps")]
contTryResumeCps : r -> (b -> r) -> Continuation s (a ->[..ek] b) -> a ->[Local s, ..ek] r

// 平铺无环局部单元（编译器静态核验 no_local_closure(s, a)，免嵌套回调、免句柄自动吸附 Local s 且无 Div！）
#[intrinsic("cell.new")]
cellNew : a ->[Local s] Cell s a

#[intrinsic("cell.get")]
cellGet : Cell s a ->[Local s] a

#[intrinsic("cell.set")]
cellSet : Cell s a -> a ->[Local s] Unit

// 允许 s ∈ FV(a)（可在当前作用域内构造自引用闭包/有环可变图），诚实携带 `~>` `Div`
#[intrinsic("ref.new")]
refNew : a ~>[Local s] Ref s a

#[intrinsic("ref.get")]
refGet : Ref s a ->[Local s] a

#[intrinsic("ref.set")]
refSet : Ref s a -> a ->[Local s] Unit

// 零拷贝原地冻结字节缓冲（仅存标量字节，无 `Div`，冻结后 `ImmBytes` 天然满足 `Send`）
#[intrinsic("imm_bytes.build")]
immBytesBuild  : Nat -> (forall s. MutBuf s ->[Local s, ..e] Unit) ->[e] ImmBytes
#[intrinsic("imm_bytes.length")]
immBytesLength : ImmBytes -> Nat
#[intrinsic("imm_bytes.get_cps")]
immBytesGetCps : r -> (Nat -> r) -> ImmBytes -> Nat -> r
#[intrinsic("mut_buf.length")]
mutBufLength   : MutBuf s ->[Local s] Nat
#[intrinsic("mut_buf.get_cps")]
mutBufGetCps   : r -> (Nat -> r) -> MutBuf s -> Nat ->[Local s] r
#[intrinsic("mut_buf.set")]
mutBufSet      : MutBuf s -> Nat -> Nat ->[Local s] Bool

// 一维连续不可变 `Array a` 与 `Local s` 原地可变 `MutArray s a`（静态核验 no_local_closure(s, a)，无 Div；MutVec/MutMap 均在其上以纯 .mf 实现）
#[intrinsic("imm_array.length")]
immArrayLength      : Array a -> Nat
#[intrinsic("imm_array.get_cps")]
immArrayGetCps      : r -> (a -> r) -> Array a -> Nat -> r
#[intrinsic("imm_array.append")]
immArrayAppend      : Array a -> Array a -> Array a
#[intrinsic("imm_array.unsafe_at")]
immArrayUnsafeAt    : (xs : Array a) -> (i : Nat) -> (0 _ : (i < immArrayLength xs) === True) -> a // 仅供 QTT 证毕边界后零分支读取

#[intrinsic("mut_array.empty")]
mutArrayEmpty       : Unit ->[Local s] MutArray s a
#[intrinsic("mut_array.make")]
mutArrayMake        : Nat -> a ->[Local s] MutArray s a
#[intrinsic("mut_array.thaw")]
mutArrayThaw        : Array a ->[Local s] MutArray s a
#[intrinsic("mut_array.length")]
mutArrayLength      : MutArray s a ->[Local s] Nat
#[intrinsic("mut_array.get_cps")]
mutArrayGetCps      : r -> (a -> r) -> MutArray s a -> Nat ->[Local s] r
#[intrinsic("mut_array.set")]
mutArraySet         : MutArray s a -> Nat -> a ->[Local s] Bool
#[intrinsic("mut_array.blit")]
mutArrayBlit        : MutArray s a -> Nat -> MutArray s a -> Nat -> Nat ->[Local s] Bool
#[intrinsic("mut_array.freeze_slice")]
mutArrayFreezeSlice : MutArray s a -> Nat -> Nat ->[Local s] Array a // off=0 && len=cap 时 O(1) 原地冻结，否则精确裁剪

#[intrinsic("boundary.run")]
boundaryRun   : (forall s. Boundary s a ->[Local s, ..e] a) ->[e] a
#[intrinsic("boundary.break")]
boundaryBreak : Boundary s a -> a ->[Local s] b

// [7] 受管多核 `Thread`（`Domain` + `Channel`）与主核 `LiveState` 槽原语
#[intrinsic("thread.spawn")]        domainSpawn    : Send b => SendFn (->[..e] b) ->[Thread] Domain b
#[intrinsic("thread.join")]         domainJoin     : Domain b ->[Thread] b
#[intrinsic("thread.chan_bounded")] channelBounded : Send a => Nat ->[Thread] Channel a
#[intrinsic("thread.chan_send")]    channelSend    : Send a => Channel a -> a ->[Thread] Unit
#[intrinsic("thread.chan_recv")]    channelRecv    : Send a => Channel a -> Unit ->[Thread] a

#[intrinsic("lstate.get")] primStateGet : StateSlot a ->[LiveState] a
#[intrinsic("lstate.set")] primStateSet : StateSlot a -> a ->[LiveState] Unit

// [8] 标量算术、比较、字符串与非受管 Bytes 原语集（偏运算采用 CPS 消除对 Option 的反向依赖）
#[intrinsic("nat.add")]        natAdd         : Nat -> Nat -> Nat
#[intrinsic("nat.sub_sat")]    natSubSat      : Nat -> Nat -> Nat
#[intrinsic("nat.mul")]        natMul         : Nat -> Nat -> Nat
#[intrinsic("nat.div_cps")]    natDivCps      : r -> (Nat -> r) -> Nat -> Nat -> r
#[intrinsic("nat.mod_cps")]    natModCps      : r -> (Nat -> r) -> Nat -> Nat -> r
#[intrinsic("nat.eq")]         natEq          : Nat -> Nat -> Bool
#[intrinsic("nat.lt")]         natLt          : Nat -> Nat -> Bool
#[intrinsic("nat.le")]         natLe          : Nat -> Nat -> Bool

#[intrinsic("int.add_wrap")]   intAddWrap     : Int -> Int -> Int
#[intrinsic("int.sub_wrap")]   intSubWrap     : Int -> Int -> Int
#[intrinsic("int.mul_wrap")]   intMulWrap     : Int -> Int -> Int
#[intrinsic("int.neg_wrap")]   intNegWrap     : Int -> Int
#[intrinsic("int.div_cps")]    intDivCps      : r -> r -> (Int -> r) -> Int -> Int -> r
#[intrinsic("int.mod_cps")]    intModCps      : r -> r -> (Int -> r) -> Int -> Int -> r
#[intrinsic("int.eq")]         intEq          : Int -> Int -> Bool
#[intrinsic("int.lt")]         intLt          : Int -> Int -> Bool
#[intrinsic("int.le")]         intLe          : Int -> Int -> Bool
#[intrinsic("int.bit_and")]    intBitAnd      : Int -> Int -> Int
#[intrinsic("int.bit_or")]     intBitOr       : Int -> Int -> Int
#[intrinsic("int.bit_xor")]    intBitXor      : Int -> Int -> Int
#[intrinsic("int.bit_not")]    intBitNot      : Int -> Int
#[intrinsic("int.shl")]        intShl         : Int -> Nat -> Int   // >= 63 位返回 0（全函数零陷阱）
#[intrinsic("int.lsr")]        intLsr         : Int -> Nat -> Int   // 63 位无符号逻辑右移
#[intrinsic("int.asr")]        intAsr         : Int -> Nat -> Int   // 算术带符号扩展右移
#[intrinsic("int.to_nat_cps")] intToNatCps    : r -> (Nat -> r) -> Int -> r
#[intrinsic("nat.to_int_cps")] natToIntCps    : r -> (Int -> r) -> Nat -> r
#[intrinsic("int.to_flt")]     intToFloat     : Int -> Float
#[intrinsic("flt.to_int_cps")] floatToIntCps  : r -> (Int -> r) -> Float -> r
#[intrinsic("int.show")]       intShow        : Int -> String
#[intrinsic("nat.show")]       natShow        : Nat -> String
#[intrinsic("flt.show")]       floatShow      : Float -> String

#[intrinsic("flt.add")]        floatAdd       : Float -> Float -> Float
#[intrinsic("flt.sub")]        floatSub       : Float -> Float -> Float
#[intrinsic("flt.mul")]        floatMul       : Float -> Float -> Float
#[intrinsic("flt.div")]        floatDiv       : Float -> Float -> Float
#[intrinsic("flt.rem")]        floatRem       : Float -> Float -> Float
#[intrinsic("flt.pow")]        floatPow       : Float -> Float -> Float
#[intrinsic("flt.neg")]        floatNeg       : Float -> Float
#[intrinsic("flt.eq")]         floatEq        : Float -> Float -> Bool
#[intrinsic("flt.lt")]         floatLt        : Float -> Float -> Bool

#[intrinsic("chr.eq")]         charEq         : Char -> Char -> Bool
#[intrinsic("chr.lt")]         charLt         : Char -> Char -> Bool
#[intrinsic("chr.to_nat")]     charToNat      : Char -> Nat
#[intrinsic("chr.from_cps")]   charFromNatCps : r -> (Char -> r) -> Nat -> r

#[intrinsic("str.concat"), lang("string_concat")] strConcat : String -> String -> String
#[intrinsic("str.byte_len")]        strByteLength      : String -> Nat
#[intrinsic("str.decode_utf8_cps")] strDecodeUtf8Cps   : r -> (Char -> Nat -> r) -> String -> Nat -> r // O(1) 游标解码 (ch, nextByteOff)
#[intrinsic("str.slice_bytes_cps")] strSliceBytesCps   : r -> (String -> r) -> String -> Nat -> Nat -> r // 校验 UTF-8 码点边界切片
#[intrinsic("str.to_imm_bytes")]    strToImmBytes      : String -> ImmBytes // O(1) 零拷贝视图转换
#[intrinsic("imm_bytes.to_utf8")]   immBytesToUtf8Cps  : r -> (String -> r) -> ImmBytes -> r
#[intrinsic("chr.to_utf8")]         charToUtf8         : Char -> String
#[intrinsic("str.eq")]              strEq              : String -> String -> Bool
#[intrinsic("str.lt")]              strLt              : String -> String -> Bool

#[intrinsic("bytes.create")]   bytesCreate    : Nat -> Char ->[Unsafe] Bytes
#[intrinsic("bytes.length")]   bytesLength    : Bytes ->[Unsafe] Nat
#[intrinsic("bytes.get_cps")]  bytesGetCps    : r -> (Char -> r) -> Bytes -> Nat ->[Unsafe] r
#[intrinsic("bytes.set")]      bytesSet       : Bytes -> Nat -> Char ->[Unsafe] Bool

// [9] 封闭自动合成 Trait、编译期直接求值固化与 AnyBox / SendAnyBox 原语
#[intrinsic("trait.send")]         Send                : Type -> Trait
#[intrinsic("trait.has_field")]    HasField            : Type -> String -> Type -> Trait
#[intrinsic("trait.typerep")]      TypeRep             : Type -> Trait
#[intrinsic("trait.comptime_val")] ComptimeVal         : Type -> Trait
#[intrinsic("meta.comptime")]      comptime            : ComptimeVal a => a -> a
#[intrinsic("meta.reify_code")]    reifyCode           : ComptimeVal a => a -> Code a
#[intrinsic("any.pack")]           anyPack             : TypeRep a => a -> AnyBox
#[intrinsic("any.downcast")]       primAnyDowncast     : TypeRep a => r -> (a -> r) -> AnyBox -> r
#[intrinsic("send_any.pack")]      sendAnyPack         : { TypeRep a, Send a } => a -> SendAnyBox
#[intrinsic("send_any.downcast")]  primSendAnyDowncast : TypeRep a => r -> (a -> r) -> SendAnyBox -> r
```

### 1.2 最小化 `Lang_item` 注册表与零打洞运算符消解规则
- **仅需 `Lang_item` 的语法桥接点**：短路布尔 `&&` / `||`（`bool_type`）、列表构造 `::`（`list_type`）、多态数组字面量构造（`array_type` / `from_array_lit`）、数值字面量重载（`nat_type` / `nat_zero` / `nat_succ` / `from_nat`）、插值字符串 `[s|...|]`（`string_concat` / `display_to_string`），以及与二元 `*`/`-` 共用字符的紧贴一元解引用 `*x`（`deref`）和一元取负 `-x`（`num_neg`）；
- **零编译器打洞词法消解规则**：
  - 一元逻辑取反 `!x`、一元按位取反 `~x`、`let*` / `let+` / `and+`（及用户自定义 `LET_OP` / `AND_OP`）直接由 `Renamer` 按词法作用域消解为同名一等算子 `(!)`、`(~)`、`(let*)`、`(let+)`、`(and+)`；
  - 惰性回退 `e1 ?? e2` 与惰性择一 `e1 <|> e2` 直接脱糖为词法作用域内的 `(??) e1 (\: e2)` 与 `(<|>) e1 (\: e2)`；
  - 其余全部核心及预留二元中缀运算符（含算术/比较 `+ - * / % ** == != < <= > >= ===`、科学计算广播与线性代数 `.+ .- .* ./ .% .** .== .!= .< .<= .> .>= *@ *^ ^* /^ ><`、位运算 `<< >> >>> .&. .^. .|.`、区间 `..< ..=`、组合与光学 `++ <> <+> <$> <&> <*> <* *> <$ $> . ^. ^? .~ %~ |> <| $ >>= =<< >=> <=< ==> <->`、**以及赋值族 `:= += -= *= ++=`**）均由 `Renamer` 100% 统一解析为 `(op) lhs rhs`。
- **极简 `Lang_item` 钩子全集（共 15 项 + 5 项自举派生钩子）**：
  - 核心类型与字面量：`bool_type`, `nat_type`, `nat_zero`, `nat_succ`, `list_type`, `array_type`, `from_array_lit`, `from_nat`；
  - 前缀与插值语法：`deref`, `num_neg`, `string_concat`, `display_to_string`；
  - 运行时与热更入口：`fail_effect`, `rebuildable_trait`, `cli_run_main`；
  - 自举 `#[derive]` 宏入口：`eq_derive`, `ord_derive`, `show_derive`, `json_derive`, `cli_input_derive`。

### 1.3 封闭 Trait 自动合成契约
1. **`Send T`**：放行标量、`Nat`、`String`、`ImmBytes`、元素满足 `Send` 的不可变 `Array` / `Vec n` / `FlatArray` / `Tensor`、`TypeId`、`Code`、`SendAnyBox`、`Channel`、`SendFn` 及不含 `CPi`/词法区域参数且字段递归满足 `Send` 的名义 `struct`/`enum`；**静态拒绝 `Bytes`、`Slice`、`AnyBox`、`Domain`、`Scope`、`Cell`、`Ref`、`MutBuf`、`MutArray`、`MutVec`、`MutMap`、`MutSet`、`MutTensor`、`Boundary`、`Task`、`Async.Mutex`/`Queue`/`Promise`、`StateSlot`、`Continuation`、任何以 `Region` 索引的句柄类型与普通闭包 `a -> b`**。
2. **`TypeRep T`**：仅对 `Type 0` 内闭合的一阶不可变纯数据类型（含不可变 `Array` / `Vec n`）自动合成；`TypeId` 内嵌 `type_contract_hash`。
3. **`HasField R "f" A`**：仅当 `R` 为当前模块可见、`QOmega` 且字段类型 `A` 不依赖 `R` 其他字段的名义 `struct` 时合成投影。
4. **`ComptimeVal T`**：对 `Type 0` 内闭合的标量、`Nat`、`String`、`ImmBytes`、不可变 `Array` / `Vec n`、多元组及全部 `QOmega` 字段满足 `ComptimeVal` 的非 `extern` 名义 `struct`/`enum` 自动合成。

---

## 2. 受管运行时三梯队、入口白名单与 `Async` / `SendFn` 并发隔离契约

1. **梯队 I（六大受管虚拟化系统 `Effect`）**：**`Console`、`Fs`、`Net`、`Clock`、`Env`、`Async`**（占 `evv` 槽，支持 `handle` 虚拟化与无侵入确定性单测；在 `mafuyu live` 主事件循环中同时构成静默热更安全点）。
2. **梯队 II（四大受管零槽物理标记）**：`Div`（`~>`）、`Local s`（QTT `0` 词法作用域局部非纯与防逃逸锁）、`Thread`（受管多核 `Domain` + `Channel`）、`LiveState`（主协调纤程专属 `#[state]` 读写）。
3. **梯队 III（两大非受管外部边界标记）**：
   - `Unsafe`：所有非 `stdlib/Core/` 的裸 `extern` 声明与 `Bytes` 原语强制携带 `[Unsafe]`，全语言仅能经 `Unsafe.pure`（纯算法洗净）或 `Unsafe.io`（降级为 `[FFI]`）消解；
   - `FFI`：经作者担保内存安全的宿主物理 I/O，静态禁止进入类型层、`comptime` 与纯沙箱 `mafuyu eval`。
4. **入口白名单（强制无重复项）**：
   - `mafuyu eval` 强制空行 `∅`（或纯 `Div`）；
   - `mafuyu run` / `live` / `build` 的入口 `run` 要求效应取自无重复白名单 **`{ Console, Fs, Net, Clock, Env, Async, Thread, LiveState, FFI, Div, Fail err }`**（配 `Show err`，**严禁残余裸 `Unsafe` 或未闭合 `Local s`**）。
5. **`SendFn.mk` 捕获集检查与 `Thread` × `Async` Thread-per-Core 组合**：
   - 内置特殊构造形式 `SendFn.mk : (a ->[..WorkerEffs] b) -> SendFn (a ->[..WorkerEffs] b)` 仅接受显式闭包 `\x -> body` 或顶层全局符号，强制校验 $\text{FV}(\text{body})$ 全部满足 `Send`，且 `WorkerEffs` 仅取自线程安全集 **`{ Console, Fs, Net, Clock, Env, Async, Thread, FFI, Div, Fail err }`**（**静态禁止 `LiveState`、`Local s`、`Unsafe`**）；
   - 因为 `SendFn` 允许 `Async`，每个通过 `Domain.spawn` 派生的 OS 核均可独立启动属于该核的无锁 `Async` 事件循环（Share-Nothing Thread-per-Core 架构）。

---

## 3. 黄金三角纯标准库核心模块契约（废除环境型 `State`，全面收敛词法 `Cell`）

### 3.1 无环引导分层：`Core.Types` → `Data.*` / `Control.*` → `Core.Prelude`

```haskell
#![no_implicit_prelude]
// === Stage 1: stdlib/Core/Types.mf ===
import Core.Prim.{
  Bool, False, True, Nat, Int, Float, String, Array, Cell, Ref, StateSlot, Local, LiveState,
  natEq, natLt, natLe, floatDiv, floatRem, cellGet, cellSet, refGet, refSet, primStateGet, primStateSet
}

Option : Type -> Type
Option a = None | Some a

Result : Type -> Type -> Type
Result e a = Err e | Ok a

#[lang("list_type")]
List : Type -> Type
List a = Nil | Cons a (List a)

Ordering : Type
Ordering = LT | EQ | GT

ArithErr : Type
ArithErr = DivByZero | IntOverflow

FromNat : Type -> Trait
FromNat a = {
  #[lang("from_nat")] fromNat : Nat -> a
}

// 细粒度单算子 Trait（解耦向量/时间差等无字面量类型，同时保持同构参数保障 `x + 1` 双向字面量推导）
Add : Type -> Trait
Add a = { add : a -> a -> a }

Sub : Type -> Trait
Sub a = { sub : a -> a -> a }

Mul : Type -> Trait
Mul a = { mul : a -> a -> a }

Num : Type -> Trait
Num a = {
  ..FromNat a
  ..Add a
  ..Sub a
  ..Mul a
}

Neg : Type -> Trait
Neg a = {
  #[lang("num_neg")] neg : a -> a
}

// 状态槽解引用与赋值双 Trait（靠 fundep 唯一关联值类型 a 与效应行 e，统一 Cell / Ref / StateSlot / 自定义 Lens！）
#[fundep("r -> a e")]
Deref : Type -> Type -> Effects -> Trait
Deref r a e = {
  #[lang("deref")] deref : r ->[..e] a
}

#[fundep("r -> a e")]
Assign : Type -> Type -> Effects -> Trait
Assign r a e = {
  assign : r -> a ->[..e] Unit
}

impl Deref (Cell s a) a [Local s]   = { deref c    = cellGet c }
impl Assign (Cell s a) a [Local s]  = { assign c v = cellSet c v }
impl Deref (Ref s a) a [Local s]    = { deref r    = refGet r }
impl Assign (Ref s a) a [Local s]   = { assign r v = refSet r v }
impl Deref (StateSlot a) a [LiveState]  = { deref s    = primStateGet s }
impl Assign (StateSlot a) a [LiveState] = { assign s v = primStateSet s v }

// Check 模式多态 `[...]` 容器字面量零中间列表构造 Trait
#[fundep("c -> elem")]
FromArrayLit : Type -> Type -> Trait
FromArrayLit c elem = {
  #[lang("from_array_lit")] fromArrayLit : Array elem -> c
}

Hash : Type -> Trait
Hash a = { hash : a -> Int }

#[fundep("a -> e")]
DivMod : Type -> Effects -> Trait
DivMod a e = {
  div : a -> a ->[..e] a
  rem : a -> a ->[..e] a
}

impl DivMod Float [] =
  div x y = floatDiv x y
  rem x y = floatRem x y

Pow : Type -> Type -> Trait
Pow a b = { pow : a -> b -> a }

Semigroup : Type -> Trait
Semigroup a = { append : a -> a -> a }

Eq : Type -> Trait
Eq a = {
  eq  : a -> a -> Bool
  neq : a -> a -> Bool = \x y -> if eq x y then False else True
}

Ord : Type -> Trait
Ord a = {
  ..Eq a
  compare : a -> a -> Ordering
  lt      : a -> a -> Bool = \x y -> match compare x y { | LT -> True  | _ -> False }
  le      : a -> a -> Bool = \x y -> match compare x y { | GT -> False | _ -> True  }
  gt      : a -> a -> Bool = \x y -> match compare x y { | GT -> True  | _ -> False }
  ge      : a -> a -> Bool = \x y -> match compare x y { | LT -> False | _ -> True  }
}

impl Eq Nat =
  eq x y = natEq x y

impl Ord Nat =
  compare x y = if natEq x y then EQ else if natLt x y then LT else GT
  lt x y      = natLt x y
  le x y      = natLe x y
  gt x y      = natLt y x
  ge x y      = natLe y x

Show : Type -> Trait
Show a = { show : a -> String }

Display : Type -> Trait
Display a = {
  #[lang("display_to_string")] display : a -> String
}

impl Display String =
  display s = s

Fallback : (Type -> Type) -> Trait 1
Fallback f = {
  unwrapOrElse : f a -> (->[e] a) ->[e] a
}

// 黄金三角第一极：单参 FAM 数据容器体系（Trait 1），回调效应行 `{0 e : Effects}` 在成员调用点自动量化
Functor : (Type -> Type) -> Trait 1
Functor f = {
  map : (a ->[e] b) -> f a ->[e] f b
}

Applicative : (Type -> Type) -> Trait 1
Applicative f = {
  ..Functor f
  pure : a -> f a
  both : f a -> f b ->[e] f (a, b)
}

Alternative : (Type -> Type) -> Trait 1
Alternative f = {
  ..Applicative f
  empty : f a
  alt   : f a -> (->[e] f a) ->[e] f a
}

Monad : (Type -> Type) -> Trait 1
Monad m = {
  ..Applicative m
  bind : m a -> (a ->[e] m b) ->[e] m b
}
```

```haskell
#![no_implicit_prelude]
// === Stage 3: stdlib/Core/Prelude.mf ===
#[export] import Core.Prim.{ Unit, Void, Bool, False, True, Nat, Zero, Succ, Int, Float, Char, String, ImmBytes, Array, MutArray, Region, Cell, Ref, StateSlot, SendFn, Equal, Refl, (===), decide, todo, Div, Local, Thread, LiveState, Unsafe, FFI, Send, HasField, TypeRep, ComptimeVal, comptime, primStateGet, primStateSet }
#[export] import Core.Types.{ Option, None, Some, Result, Err, Ok, List, Nil, Cons, Ordering, LT, EQ, GT, ArithErr, DivByZero, IntOverflow, FromNat, Add, Sub, Mul, Num, Neg, Deref, Assign, FromArrayLit, Hash, DivMod, Pow, Semigroup, Eq, Ord, Show, Display, Fallback, Functor, Applicative, Alternative, Monad }
#[export] import Data.Option
#[export] import Data.Result
#[export] import Data.Array
#[export] import Data.MutVec.{ MutVec }
#[export] import Data.Slice.{ Slice }
#[export] import Data.Vec.{ Vec }
#[export] import Data.List
#[export] import Data.String
#[export] import Control.Local

(!) : Bool -> Bool
(!) True  = False
(!) False = True

(+) : Add a => a -> a -> a
(+) x y = Add.add x y

(-) : Sub a => a -> a -> a
(-) x y = Sub.sub x y

(*) : Mul a => a -> a -> a
(*) x y = Mul.mul x y

// 零编译器打洞的一等赋值与复合赋值算子 + 通用状态槽组合子（对 Cell / Ref / StateSlot / 自定义 Lens 全通用）
(:=) : Assign r a e => r -> a ->[..e] Unit
(:=) r v = Assign.assign r v

(+=) : { Deref r a e, Assign r a e, Add a } => r -> a ->[..e] Unit
(+=) r delta = r := *r + delta

(-=) : { Deref r a e, Assign r a e, Sub a } => r -> a ->[..e] Unit
(-=) r delta = r := *r - delta

(*=) : { Deref r a e, Assign r a e, Mul a } => r -> a ->[..e] Unit
(*=) r factor = r := *r * factor

modify : { Deref r a e, Assign r a e } => r -> (a ->[..e2] a) ->[..e, ..e2] Unit
modify r f = r := f *r

replace : { Deref r a e, Assign r a e } => r -> a ->[..e] a
replace r newVal =
  let old = *r
  r := newVal
  old

swap : { Deref r1 a e1, Assign r1 a e1, Deref r2 a e2, Assign r2 a e2 }
     => r1 -> r2 ->[..e1, ..e2] Unit
swap r1 r2 =
  let tmp = *r1
  r1 := *r2
  r2 := tmp

(/) : DivMod a e => a -> a ->[..e] a
(/) x y = DivMod.div x y

(%) : DivMod a e => a -> a ->[..e] a
(%) x y = DivMod.rem x y

(**) : Pow a b => a -> b -> a
(**) x y = Pow.pow x y

(++) : Semigroup a => a -> a -> a
(++) x y = Semigroup.append x y

(==) : Eq a => a -> a -> Bool
(==) x y = Eq.eq x y

(!=) : Eq a => a -> a -> Bool
(!=) x y = Eq.neq x y

(<) : Ord a => a -> a -> Bool
(<) x y = Ord.lt x y

(<=) : Ord a => a -> a -> Bool
(<=) x y = Ord.le x y

(>) : Ord a => a -> a -> Bool
(>) x y = Ord.gt x y

(>=) : Ord a => a -> a -> Bool
(>=) x y = Ord.ge x y

(<$>) : Functor f => (a ->[e] b) -> f a ->[e] f b
(<$>) f x = Functor.map f x

(<*>) : Applicative f => f (a ->[e] b) -> f a ->[e] f b
(<*>) ff fx = Functor.map (\pair -> (pair.0) (pair.1)) (Applicative.both ff fx)

(<*) : Applicative f => f a -> f b ->[e] f a
(<*) fa fb = Functor.map _.0 (Applicative.both fa fb)

(*>) : Applicative f => f a -> f b ->[e] f b
(*>) fa fb = Functor.map _.1 (Applicative.both fa fb)

(??) : Fallback f => f a -> (->[e] a) ->[e] a
(??) x thunk = Fallback.unwrapOrElse x thunk

(<|>) : Alternative f => f a -> (->[e] f a) ->[e] f a
(<|>) x thunk = Alternative.alt x thunk

(.) : (b ->[e] c) -> (a ->[e] b) -> a ->[e] c
(.) g f = \x -> g (f x)

($) : (a ->[e] b) -> a ->[e] b
($) f x = f x

(|>) : a -> (a ->[e] b) ->[e] b
(|>) x f = f x

// StateSlot 伴生方法（与 `*slot` / `slot := v` / `slot += d` 互通共存）
StateSlot.get : StateSlot a -> Unit ->[LiveState] a
StateSlot.get slot () = primStateGet slot

StateSlot.set : StateSlot a -> a ->[LiveState] Unit
StateSlot.set slot v = primStateSet slot v

StateSlot.modify : StateSlot a -> (a ->[e] a) ->[LiveState, ..e] Unit
StateSlot.modify slot f = slot := f *slot

// 绑定算子零编译器打洞（纯词法消解至作用域内同名算子，严格归属 FAM 数据容器）
(let*) : Monad m => m a -> (a ->[e] m b) ->[e] m b
(let*) x k = Monad.bind x k

(let+) : Functor f => f a -> (a ->[e] b) ->[e] f b
(let+) x k = Functor.map k x

(and+) : Applicative f => f a -> f b ->[e] f (a, b)
(and+) x y = Applicative.both x y
```

### 3.2 `Core.Unsafe`、`Control.*`（`Local` / `Scope` / `Cell` / `Loop` / `Fail` / `Stream` / `Par`）与 `Sys.*`

```haskell
// === stdlib/Core/Unsafe.mf & stdlib/Core/Effect.mf ===
Unsafe.pure : (->[Unsafe, ..e] a) ->[e] a
Unsafe.pure thunk = Core.Prim.unsafePure thunk

Unsafe.io : (->[Unsafe, ..e] a) ->[FFI, ..e] a
Unsafe.io thunk = Core.Prim.unsafeIo thunk

Effect.mask : forall (e1 : Effect). (->[r] a) ->[e1, ..r] a
Effect.mask thunk = Core.Prim.maskEff @e1 thunk

// 前置 forall 将 `masked` 固定在第 1 个 `@Type` 槽位，`top`/`r`/`a` 自动泛化，天然支持 `Yield a` vs `Yield b`！
Effect.maskBehind : forall (masked : Effect). (->[top, ..r] a) ->[top, masked, ..r] a
Effect.maskBehind thunk = Core.Prim.maskBehindEff @masked thunk

// === stdlib/Control/Local.mf & stdlib/Control/Scope.mf（QTT `0` 零指令局部沙箱与 `ω` 逆变生命周期管家） ===
#[export] import Core.Prim.{ Local, Scope, RawCont, Continuation }

Local.run : (forall s. ->[Local s, ..e] a) ->[e] a
Local.run body = Core.Prim.localRun body

Scope.run : (forall s. Scope s e ->[Local s, ..e] a) ->[e] a
Scope.run body = Core.Prim.scopeRun body

Scope.onExit : Scope s e -> (->[Local s, ..e] Unit) ->[Local s] Unit
Scope.onExit sc cleanup = Core.Prim.scopeOnExit sc cleanup

Scope.onAbort : Scope s e -> (->[Local s, ..e] Unit) ->[Local s] Unit
Scope.onAbort sc rollback = Core.Prim.scopeOnAbort sc rollback

Scope.uncancelable : (->[e] a) ->[e] a
Scope.uncancelable body = Core.Prim.scopeUncancelable body

Scope.adopt : Scope s e -> RawCont ek a b ->[Local s] Continuation s (a ->[..ek] b)
Scope.adopt sc raw = Core.Prim.scopeAdopt sc raw

Continuation.tryResume : Continuation s (a ->[..ek] b) -> a ->[Local s, ..ek] Option b
Continuation.tryResume cont v = Core.Prim.contTryResumeCps None Some cont v

// === stdlib/Control/Cell.mf、`Boundary` 与 `Control/Loop.mf`（免句柄平铺状态与非局部跳出） ===
#[export] import Core.Prim.{ Cell, Ref, Boundary }

Cell.new : a ->[Local s] Cell s a                   // 编译器静态校验 no_local_closure(s, a)，免嵌套、免 Div！
Cell.new init = Core.Prim.cellNew init

Ref.new : a ~>[Local s] Ref s a                     // 允许 s ∈ FV(a) 构造自引用闭包图，诚实标 `~>`
Ref.new init = Core.Prim.refNew init

Boundary.run : (forall s. Boundary s a ->[Local s, ..e] a) ->[e] a
Boundary.run body = Core.Prim.boundaryRun body

Boundary.break : Boundary s a -> a ->[Local s] b
Boundary.break b v = Core.Prim.boundaryBreak b v

// 有限序列带提前 break 遍历：100% 纯 .mf 实现，Rank-2 `forall s.` 防 break 逃逸，`forall r.` 支持任意分支跳出，零 Div 污染！
Loop.forEach : Array a -> (forall s. a -> (forall r. Unit ->[Local s] r) ->[Local s, ..e] Unit) ->[e] Unit
Loop.forEach xs step = Boundary.run \b ->
  let brk = \() -> Boundary.break b ()
  Array.forEach xs \x -> step x brk

// 无界命令式循环（100% 纯 .mf 实现，直到调 break ans 返回结果 a；诚实携带 `~>` `Div`）
Loop.run : (forall s. (forall r. a ->[Local s] r) ~>[Local s, ..e] Unit) ~>[e] a
Loop.run body = Boundary.run \b ->
  let brk = \v -> Boundary.break b v
  let rec go () =
    body brk
    go ()
  go ()

// 带 break 与 continue 的无界循环（100% 纯 .mf 双层 Boundary 实现）
Loop.withContinue : (forall s. (forall r. a ->[Local s] r) -> (forall r. Unit ->[Local s] r) ~>[Local s, ..e] Unit) ~>[e] a
Loop.withContinue body = Boundary.run \bBreak ->
  let brk = \v -> Boundary.break bBreak v
  let rec go () =
    Boundary.run \bCont ->
      let cont = \() -> Boundary.break bCont ()
      body brk cont
    go ()
  go ()

// === stdlib/Control/Fail.mf & stdlib/Control/Reader.mf（黄金三角第三极 + FAM 桥接器） ===
#[lang("fail_effect")]
Fail : Type -> Effect
Fail err = {
  rawThrow : err -> Void
}

Fail.throw : forall (u : Level) (a : Type u). err ->[Fail err] a
Fail.throw e = match Fail.rawThrow e { | }

Fail.toResult : (->[Fail err, ..e] a) ->[e] Result err a
Fail.toResult = handle
  | Fail.rawThrow err _ -> Err err
  | return x            -> Ok x

Fail.catch : (->[Fail err, ..e] a) -> (err ->[e] a) ->[e] a
Fail.catch thunk onErr =
  match Fail.toResult thunk
    | Ok x  -> x
    | Err e -> onErr e

Fail.mapErr : (e1 ->[e] e2) -> (->[Fail e1, ..e] a) ->[Fail e2, ..e] a
Option.orFail : err -> Option a ->[Fail err] a
Result.orFail : Result err a ->[Fail err] a

Reader : Type -> Effect
Reader r = {
  ask : Unit -> r
}

Reader.run : r -> (->[Reader r, ..e] a) ->[e] a
Reader.run env = handle
  | Reader.ask () k -> k env

// === stdlib/Control/Stream.mf（Yield 零分配推送流 + Scope.adopt 安全拉取游标双模对偶） ===
Yield : Type -> Effect
Yield a = { yield : a -> Unit }

Pull : Region -> Type -> Type -> Effects -> Type
Pull s a r e = | PullDone r | PullStep a (Continuation s (->[..e] Pull s a r e))

Stream.toPull : Scope s e -> (->[Yield a, ..e] r) ->[Local s, ..e] Pull s a r e

// === stdlib/Sys/Console.mf & stdlib/Sys/Fs.mf ===
Console : Effect
Console = {
  print    : String -> Unit
  println  : String -> Unit
  readLine : Unit -> String
}

Console.mute : (->[Console, ..e] a) ->[e] a
Console.mute = handle
  | Console.print _ k    -> k ()
  | Console.println _ k  -> k ()
  | Console.readLine _ k -> k ""

#[opaque]
File : Region -> Type
extern File s = [ocaml| Unix.file_descr |]

Fs : Effect
Fs = {
  exists   : String -> Bool
  readText : String -> String
}

Clock : Effect
Clock = {
  now   : Unit -> Float
  sleep : Float -> Unit
}

// === stdlib/Sys/Async.mf（单核免 Send 结构化纤程并发：6 大受管系统效应之六） ===
#[opaque]
Task : Region -> Type -> Type

#[opaque]
Mutex : Type

#[opaque]
Queue : Type -> Type

#[opaque]
Promise : Type -> Type

Async : Effect
Async = {
  yield : Unit -> Unit
  // 底层纤程派生、竞速与等待操作由运行时单核调度器或 `Async.runTest` 确定性测试调度器实现
}

// 1. 高层结构化并发（全函数 `->`，任一分支报错立即连坐取消其余分支并跑完其 Scope 清理）
Async.both : (->[Async, ..e] a) -> (->[Async, ..e] b) ->[Async, ..e] (a, b)
Async.all  : Array (->[Async, ..e] a) ->[Async, ..e] Array a
Async.race : (->[Async, ..e] a) -> (->[Async, ..e] a) ->[Async, ..e] a

// 2. 挂载于 `Scope s` 的显式任务（LIFO 序静态保证先停完子纤程、后关更早打开的 db/file 句柄）
Async.spawn       : Scope s [Async, ..e] -> (->[Local s, Async, ..e] a) ->[Local s, Async] Task s a
Async.spawnDaemon : Scope s [Async, ..e] -> (~>[Local s, Async, ..e] Void) ->[Local s, Async] Unit
Task.await        : Task s a -> Unit ->[Local s, Async, ..e] a
Task.poll         : Task s a -> Unit ->[Local s, Async] Option a
Task.cancel       : Task s a -> Unit ->[Local s, Async] Unit

// 3. 同核纤程间协作原语（无需 Send！等待端诚实标 `~>` 阻断经 Promise 构造 Landin's Knot）
Mutex.new       : Unit ->[Async] Mutex
Mutex.withLock  : Mutex -> (->[Async, ..e] a) ~>[Async, ..e] a
Queue.bounded   : Nat ->[Async] Queue a
Queue.push      : Queue a -> a ~>[Async] Unit
Queue.pop       : Queue a -> Unit ~>[Async] a
Promise.new     : Unit ->[Async] Promise a
Promise.fulfill : Promise a -> a ->[Async] Bool
Promise.await   : Promise a -> Unit ~>[Async] a

// 4. 确定性虚拟时钟单测运行器（毫秒级无休眠测试超时、重试与并发竞态）
Async.runTest : (->[Async, Clock, ..e] a) ->[e] a

// === stdlib/Sys/Thread.mf & stdlib/Control/Par.mf（受管多核硬件并行 + 显式连续分块工作窃取） ===
#[export] import Core.Prim.{ Domain, Channel }

Domain.spawn : Send b => SendFn (->[..e] b) ->[Thread] Domain b
Domain.spawn f = Core.Prim.domainSpawn f

Domain.join : Domain b -> Unit ->[Thread] b
Domain.join d () = Core.Prim.domainJoin d

Channel.bounded : Send a => Nat ->[Thread] Channel a
Channel.bounded cap = Core.Prim.channelBounded cap

Channel.send : Send a => Channel a -> a ->[Thread] Unit
Channel.send ch v = Core.Prim.channelSend ch v

Channel.recv : Send a => Channel a -> Unit ->[Thread] a
Channel.recv ch () = Core.Prim.channelRecv ch ()

// 绝不在普通 Array.map 中暗中派生线程！显式并行要求 SendFn (a -> b)（纯全函数 `->[]` + 捕获集 Send）并按粒度阈值二分连续 Slice：
Par.map    : Send b => SendFn (a -> b) -> Slice a ->[Thread] Array b
Par.reduce : Send a => a -> SendFn (a -> a -> a) -> Slice a ->[Thread] a
```

### 3.3 数据容器、流融合视图与对齐 SIMD 科学计算分层标准库（`Data.*` & `Numeric.*`）

```haskell
// === 1. 一维连续不可变容器三剑客：Array a（默认）+ Slice a（O(1) 零拷贝视图）+ Vec n a（QTT 物理指针同构！） ===
Slice : Type -> Type
Slice a = {
  #[private] backing : Array a
  #[private] offset  : Nat
  len                : Nat
  0 validRange       : (offset + len <= Core.Prim.immArrayLength backing) === True
}

// Erase 擦除 `0 sizeOk` 后单字段 Newtype 解箱，运行期与底层 `Array a` 100% 同一物理指针（0 包装开销、免转换）！
Vec : Nat -> Type -> Type
Vec n a = {
  raw      : Array a
  0 sizeOk : Core.Prim.immArrayLength raw === n
}

// 依赖索引 O(1) 免边界分支直读（调用点传 `decide` 或上下文证明变量，Layer 3 完全擦除）
Vec.at : Vec n a -> (i : Nat) -> (0 inBounds : (i < n) === True) -> a
Vec.at v i inBounds = Core.Prim.immArrayUnsafeAt v.raw i (match v.sizeOk { | Refl -> inBounds })

// 100% 纯 .mf 实现的动态扩容局部向量（零编译器打洞！基于 Cell + MutArray，首元素惰性分配保留 Float 非装箱布局，2 倍扩容，紧致裁剪冻结）
MutVec : Region -> Type -> Type
MutVec s a = {
  #[private] buf : Cell s (MutArray s a)
  #[private] len : Cell s Nat
}

MutVec.new : Unit ->[Local s] MutVec s a
MutVec.new () = { buf = Cell.new (Core.Prim.mutArrayEmpty ()), len = Cell.new 0 }

MutVec.freeze : MutVec s a ->[Local s] Array a
MutVec.freeze v = Core.Prim.mutArrayFreezeSlice *v.buf 0 *v.len

// 原地构建入口与结构递归全函数 Array.tabulate（均 100% 纯 .mf 实现，零 Div！）
Array.build : (forall s. MutVec s a ->[Local s, ..e] Unit) ->[e] Array a
Array.build fill = Local.run \:
  let buf = MutVec.new ()
  fill buf
  MutVec.freeze buf

Array.tabulate : Nat -> (Nat ->[e] a) ->[e] Array a
Array.tabulate Zero     _ = []
Array.tabulate (Succ m) f = Local.run \:
  let buf = Core.Prim.mutArrayMake (Succ m) (f 0)
  let rec fill rem idx =
    match rem
      | Zero    -> ()
      | Succ r' ->
        let _ = Core.Prim.mutArraySet buf idx (f idx)
        fill r' (idx + 1)
  fill m 1
  Core.Prim.mutArrayFreezeSlice buf 0 (Succ m)

// === 2. 零中间分配拉取式流融合视图 `Data.View`（专用于纯函数 `->[]` 链式变换消分配） ===
View : Type -> Type
View.fromArray : Array a -> View a
View.fromSlice : Slice a -> View a
View.map       : (a -> b) -> View a -> View b       // 严格要求纯 `->`，保障重排与融合观测等价
View.filter    : (a -> Bool) -> View a -> View a
View.fold      : b -> (b -> a -> b) -> View a -> b  // 单遍寄存器紧密循环，0 中间数组分配
View.toArray   : View a -> Array a

// === 3. 持久化 32 叉 HAMT（Map / Set，内部 Transient 批量加速）与 Local s 平面开放寻址表（MutMap / MutSet） ===
#[lang("rebuildable_trait")]
Rebuildable : Type -> Type -> Trait
Rebuildable c elem = {
  toElements       : c -> Array elem
  fromArrayRebuild : Array elem -> Result String c
}

#[opaque] Map     : Type -> Type -> Type            // 32 叉 HAMT（Eq k + Hash k；fromArray / union 内部走 Local.run 瞬态原地构建）
#[opaque] Set     : Type -> Type                    // 32 叉 HAMT
#[opaque] TreeMap : Type -> Type -> Type            // 持久化平衡搜索树（Ord k，支持范围查询）
#[opaque] MutMap  : Region -> Type -> Type -> Type  // 连续槽位开放寻址可变哈希表（->[Local s]）
#[opaque] MutSet  : Region -> Type -> Type          // 连续槽位开放寻址可变集合（->[Local s]）

// === 4. 高性能数值与科学计算层（`Numeric.FlatArray` / `Numeric.Tensor`） ===
// 底层绑定 32/64 字节对齐无装箱 Bigarray（No_scan_tag 零 GC 扫描）；
// QTT 依赖维度 `shape : List Nat` 编译期静态消除维度与越界检查，`into!` 借 `Local s` 获静态 `noalias`，
// 双后端（Native + Live Bytecode VM）共享同一套 ARM NEON / Apple Accelerate / AVX2 C-SIMD 与 BLAS 内核！
#[opaque] FlatArray : Type -> Type
#[opaque] Tensor    : List Nat -> Type -> Type
#[opaque] MutTensor : Region -> List Nat -> Type -> Type

Tensor.vadd     : NumericScalar a => Tensor shape a -> Tensor shape a -> Tensor shape a
Tensor.fmaInto  : NumericScalar a => MutTensor s shape a -> Tensor shape a -> Tensor shape a -> Tensor shape a ->[Local s] Unit
Tensor.matmul   : NumericScalar a => Tensor [m, k] a -> Tensor [k, n] a -> Tensor [m, n] a
```

---

## 4. 直接 `comptime` 值求值与两层元编程契约（Milestone 5 规范）

### 4.1 零样板直接编译期值计算：`comptime expr`
1. **静态隔离与效应准入**：`Core.Prim.comptime` 要求 `expr` 的闭合类型满足 `ComptimeVal a`、不引用外层运行期 `QOmega` 变量，且仅允许效应行 `[Div]`（允许内部使用 `~>`、`Local.run`、`Cell.new`、`MutVec`、`ImmBytes.build`，100% 静态拒绝 `Unsafe`、`FFI`、六大系统效应、`Thread`、`LiveState`，且触达任何原生 `.cmxs` `extern` 硬拦截）。
2. **沙箱求值与常量固化**：在步数上限 `max_meta_steps = 200_000` 的编译期纯沙箱字节码 VM 中求值后直接固化为 `eff = ∅` 的 `Core_ir` 常量树，并向 `Live_graph` 登记 `CompileTime` 边。

### 4.2 第一层元编程：卫生代码引用 `[| ... |]`（`Code a`）与 `reifyCode`
`[| expr |]` 分配新鲜卫生作用域执行双向类型检查；`ComptimeVal a` 可经 `$(Core.Prim.reifyCode val)` 嵌入模板。

### 4.3 第二层元编程：完整构造式 `Meta` AST（符合 `QOmega` 效应操作参数纪律）

```haskell
Ident : Type
Ident = | MkIdent { name : String, scope : Nat }

ReflectedType : Type
ReflectedType =
  | RTCon   { path : List String, args : List ReflectedType }
  | RTVar   { ident : Ident }
  | RTTuple (List ReflectedType)
  | RTArrow { qtyIsZero : Bool, eff : List ReflectedType, dom : ReflectedType, cod : ReflectedType }

FieldInfo : Type
FieldInfo = {
  name       : String
  attrs      : List (String, List String)
  qtyIsZero  : Bool
  fieldType  : ReflectedType
  hasDefault : Bool
}

CtorInfo : Type
CtorInfo = {
  name   : String
  attrs  : List (String, List String)
  fields : List FieldInfo
  isGadt : Bool
}

TypeInfo : Type
TypeInfo =
  | StructInfo    { path : List String, typeParams : List Ident, fields : List FieldInfo }
  | EnumInfo      { path : List String, typeParams : List Ident, ctors  : List CtorInfo }
  | PrimitiveInfo { name : String }
  | OpaqueInfo    { path : List String }

RawPat : Type
RawPat =
  | RPWild
  | RPVar     Ident
  | RPLitBool Bool
  | RPLitNat  Nat
  | RPLitStr  String
  | RPCtor    (List String) (List RawPat)
  | RPTuple   (List RawPat)
  | RPRecord  (List (String, RawPat)) Bool

RawExpr : Type
RawExpr =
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
  | RELetOp    String RawPat RawExpr RawExpr
  | RESeq      RawExpr RawExpr
  | REIf       RawExpr RawExpr RawExpr
  | REMatch    RawExpr (List (List RawPat, RawExpr))
  | REStruct   (List (String, RawExpr))

RawMemberImpl : Type
RawMemberImpl = {
  memberName : String
  params     : List RawPat
  body       : RawExpr
}

RawDecl : Type
RawDecl =
  | RDHelperDef { fnName : Ident, sigType : ReflectedType, arms : List (List RawPat, RawExpr) }
  | RDImpl      { constraints : List ReflectedType, traitHead : ReflectedType, members : List RawMemberImpl }

#[intrinsic("eff.meta")]
Meta : Effect
Meta = {
  reflect    : ReflectedType -> TypeInfo
  emitDecl   : RawDecl -> Unit
  rawFail    : String -> Void
  freshIdent : String -> Ident
}

Meta.fail : forall (u : Level) (a : Type u). String ->[Meta] a
Meta.fail msg = match Meta.rawFail msg { | }
```

---

## 5. 全景交叉验证实战示例（11 硬保留字 + `forall`/`->[...]` + 黄金三角 Effect 2.0）

### 5.1 QTT 依赖向量、`Effect.maskBehind` 零缓冲流转换与 Unicode 同义词全景

```haskell
#![ocaml_dep("unix")]
import Sys.Console
import Core.Effect

// 1. 名义结构体与 `..BaseCfg` 派生：`0 validPort` 支持 `≤` / `≥` / `≡` Unicode 词法同义词
BaseCfg : Type
BaseCfg = {
  host : String = "127.0.0.1"
  port : Nat    = 8080
  0 validPort : (port ≥ 1 && port ≤ 65535) ≡ True = decide
}

#[derive(Eq, Show, CliInput)]
AppCfg : Type
AppCfg = {
  ..BaseCfg
  workers : Nat = 4
}

// 2. 物理指针同构依赖长度向量 `Vec n a`、双向字面量与统一序列切片模式 `[h, ..t]`
sampleVec : Vec 3 Int
sampleVec = [10, 20, 30]   // Check 模式编译期直接核验 3 ≡ 3 并零拷贝构造连续 Array！

dot3 : Vec 3 Float -> Vec 3 Float -> Float
dot3 [x1, x2, x3] [y1, y2, y3] = x1 * y1 + x2 * y2 + x3 * y3 // Decide 自动证毕长度 ≠ 3 分支不可达！

vecAppend : Vec m a -> Vec n a -> Vec (m + n) a
vecAppend xs ys =
  let raw = [..xs.raw, ..ys.raw]
  { raw, sizeOk = decide }

// 3. 零缓冲流变换器 Stream.map：验证异参 `Effect.maskBehind @(Yield b)`
Yield : Type -> Effect
Yield a = {
  yield : a -> Unit
}

Stream.map : (a ->[e] b) -> (->[Yield a, ..e] r) ->[Yield b, ..e] r
Stream.map f upstream =
  (handle
    | Yield.yield x k ->
      Yield.yield (f x)
      k ()
  ) \:
    Effect.maskBehind @(Yield b) upstream
```

### 5.2 `Local s` 过程式语法、`Scope.onAbort` 事务回滚、`Async` 结构化并发与平铺 `handle` 全景

```haskell
#![ocaml_dep("sqlite3")]
import Sys.Console
import Sys.Fs
import Sys.Async
import Sys.Clock
import Core.Unsafe
import Control.Scope.{ Scope }
import Control.Cell.{ Cell }
import Control.Fail.{ Fail }
import Control.Reader.{ Reader }

DbCfg : Type
DbCfg = {
  path       : String
  maxRetries : Nat = 3
  0 validCap : (maxRetries <= 10) === True = decide
}

AppErr : Type
AppErr =
  | ConfigMissing String
  | SqlFailed     String
  | SyncTimeout

// 效应包类型别名：直接通过 `..TxEffs` 在复杂签名中展开
TxEffs : Effects
TxEffs = [Reader DbCfg, Console, Fs, FFI, Async, Clock, Fail AppErr]

#[opaque]
Sqlite : Region -> Type
extern Sqlite s = [ocaml| Sqlite3.db |]

#[private]
extern rawOpen  : String ->[Unsafe] Sqlite s         = [ocaml| Sqlite3.db_open |]
#[private]
extern rawClose : Sqlite s ->[Unsafe] Unit           = [ocaml| fun db -> ignore (Sqlite3.db_close db) |]
#[private]
extern rawExec  : Sqlite s -> String ->[Unsafe] Bool = [ocaml| fun db q -> Sqlite3.exec db q = Sqlite3.Rc.OK |]

Sqlite.openIn : Scope s [FFI] -> String ->[FFI, Local s] Sqlite s
Sqlite.openIn sc path =
  Scope.uncancelable \:
    let db = Unsafe.io \: rawOpen path
    sc.onExit \: Unsafe.io \: rawClose db
    db

Sqlite.exec : Sqlite s -> String ->[FFI, Fail AppErr, Local s] Unit
Sqlite.exec db sql =
  let ok = Unsafe.io \: rawExec db sql
  if !ok then Fail.throw (SqlFailed sql)

// 平铺 1 层 Scope.run：兼顾心跳守护纤程、onAbort 不可取消回滚、免句柄 Cell.new / `+=` / `*count` 与 LIFO 析构！
importBatch : Array String ->[..TxEffs] Nat
importBatch statements =
  let cfg = Reader.ask ()
  if !Fs.exists cfg.path then Fail.throw (ConfigMissing cfg.path)
  Scope.run \sc ->
    let db = Sqlite.openIn sc cfg.path
    Async.spawnDaemon sc \:
      let rec loop () =
        Clock.sleep 5.0
        Console.println "[heartbeat] tx active"
        loop ()
      loop ()
    Sqlite.exec db "BEGIN TRANSACTION"
    sc.onAbort \:
      let _ = Unsafe.io \: rawExec db "ROLLBACK"
      Console.println "[rollback] transaction aborted cleanly"
    let count = Cell.new 0               // 自动吸附 ->[Local s]，免嵌套回调！
    statements.forEach \sql ->
      Sqlite.exec db sql
      count += 1                         // 零打洞一等 `(+=)` 算子
    Sqlite.exec db "COMMIT"
    *count

// 一等平铺 Handler：单块同时消除 Reader（Tier 1 0 纤程）与 Fail（Tier 2 0 纤程），兼容 return Ok x！
runWithCfg : DbCfg -> (->[Reader DbCfg, Fail AppErr, ..e] a) ->[e] Result AppErr a
runWithCfg cfg = handle
  | Reader.ask () k     -> k cfg
  | Fail.rawThrow err _ -> Err err
  | return x            -> Ok x

// Live Kernel 热更新持久化状态槽（同样实现 Deref + Assign，直接支持 `*totalImported` 与 `totalImported += n`！）
#[state]
totalImported : Nat = 0

syncWithTimeout : Array String ->[Console, Fs, FFI, Async, Clock, LiveState] Result AppErr Nat
syncWithTimeout batch =
  let cfg : DbCfg = { path = "app.db" }
  let res =
    \:
      Async.race
        \:{ importBatch batch }
        \:{ Clock.sleep 30.0; Fail.throw SyncTimeout }
    |> runWithCfg cfg
  match res
    | Ok n ->
      totalImported += n
      Ok n
    | Err e -> Err e
```
