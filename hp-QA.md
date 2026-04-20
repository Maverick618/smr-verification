# hp-QA：Hazard Pointers（HP）讲义答疑（面向零基础同学）

这份文件专门回答同学们在 [hp-Q.md](hp-Q.md) 里集中提出的问题。

阅读建议：按顺序读 1→6；每个问题都尽量给出“直觉解释 + 对应源码位置 + 为什么这么设计”。

---

## 1) `oblk_to_lit` 不懂：什么叫“把 option 包装成字面值”？

### 1.1 先说结论：就是把“可空指针”变成一个能放进堆里的值

在实现代码里（比如 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v) 和各种数据结构代码），堆里存的都是**语言里的值**（val / literal）。

但规范里我们常用 `option blk` 表示“可空指针”：

- `None`：空指针（NULL）
- `Some p`：指向块 `p`

问题是：`option blk` 是 Coq 里的数据结构，不是语言运行时的值。

所以需要一个编码函数：把 `option blk` **编码（encode）**成语言里的字面量（literal），这样它就能：

- 被存进内存（`a ↦ #(oblk_to_lit pa)`）
- 被读出来比较（`if: x = #NULL then ...`）

这就是“把 option 包装成字面值”。

### 1.2 它在源码里到底怎么做的？

`oblk_to_lit` 定义在 [theories/lang/lang.v](theories/lang/lang.v#L83-L95)：

- 先把 `option blk` 映射成 `option loc`（块地址变成“块+偏移”的位置，偏移为 0）。
- 再把 `option loc` + tag（这里 tag 取 0）组装成一个 `tagged_loc`。
- 最终得到一个 `LitLoc (...)` 这种字面量。

你可以把它理解成：

- `None` 被编码成 `NULL`
- `Some p` 被编码成某个“指针字面量”

并且这种编码是**可逆且能比较**的（文件里还有 `*_inj` 的证明，表示“编码不丢信息”）。

### 1.3 这和代码里的 `#NULL` 有什么关系？

在 [theories/lang/notation.v](theories/lang/notation.v#L13) 有：

- `NULL := (None &ₜ 0)`

所以：

- `#NULL` 是语言里的“空指针字面量”
- 在很多实现中，用 `#NULL` 就相当于“写入/读出 None”

因此当你看到：

- 规范里：`a ↦ #(oblk_to_lit pa)`
- 代码里：`a <- #NULL`

它们描述的是同一个现实：`a` 这个内存单元里放了一个“可空指针”。

---

## 2) `†p…(length lv)` 中的 `†` 和 `…` 是什么意思？

### 2.1 先说结论：`† l … n` 是“这段内存将来允许 free 的票据（权限）”

`† l … n` 是一个逻辑断言（资源），定义/记号在 [theories/lang/primitive_laws.v](theories/lang/primitive_laws.v#L121-L125)。

- `† l … n` 读作：“从位置 `l` 开始、长度为 `n` 的那段内存，将来可以被安全释放（free）。”
- 它是**权利/权限**：没有它，你就不能在逻辑里证明 `Free` 是安全的。

这非常像现实中的：

- 你手里有一张“释放这块内存”的票
- 没票就不能 free（否则可能 double-free 或 free 错大小）

### 2.2 `†` 是什么意思？`…` 又是什么意思？

- `†`：只是一个“像匕首一样的符号”，用来表示“可释放（freeable）能力”。
- `…`：只是记号的一部分，让它看起来像“从 l 开始的一段区间”。
  - 你可以读成“到……长度 n”。

所以 `†p…(length lv)` 可以直译为：

> `p` 这块内存（长度等于当前数组 `lv` 的长度）将来可以按这个长度去 free。

### 2.3 为什么 HP 的 `register` 需要它？

在 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L53-L57) 的 `hazard_domain_register'`：

- 你把 `p ↦∗ lv`（内存内容）交给域
- 同时也要把 `†p…(length lv)`（将来 free 的权限）交给域

原因很直观：

- HP 的回收（reclaim）最终会调用 `Free size ptr`
- 既然域要替你 free，它必须持有对应的 free 权限

这点在 README 的“paper vs Coq 差异”里也明确提到了：见 [README.md](README.md#L88-L96)。

---

## 3) `shield_acc` 和 `managed_acc` 有什么区别？为什么会有两种并发读写模式？

### 3.1 先说结论：它们对应论文里的两条不同“进入节点”的规则

在 [README.md](README.md#L72-L85) 的对应表里：

- `managed_acc'` 对应论文的 **Managed-Access**
- `shield_acc'` 对应论文的 **Protected-Access**（在 Coq 里更强，写成 fancy update 形式）

> 小提醒：README 表格里 `managed_acc'` 这一项在文本上有一个很小的拼写笔误（看起来像 `managed_acecss'`），以规范源码 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v) 里的实际定义名 `managed_acc'` 为准。

直觉上它们都是“进入节点内部读写字段”的入口，但**凭证不同**：

- `managed_acc`：你拿的是 `Managed γd p ... R`
- `shield_acc`：你拿的是 `Shield γd s (Validated p ...)`

### 3.2 `Managed` vs `Validated Shield`：两个层次的“为什么安全”

你可以把 HP 体系分成两件事：

1. **这块内存属于域管理，协议保证它不会被乱 free**（`Managed` 侧）
2. **此刻我这条线程正在保护它，所以回收线程不会释放它**（`Shield Validated` 侧）

在并发数据结构里最常见的模式是：

- 节点的 `Managed` 通常被放在数据结构的全局不变式里（你平时拿不到）
- 线程要访问节点时，先 `protect`，拿到一个 `Validated` 的 shield
- 然后用 `shield_acc` 安全进入节点

所以对“写客户端代码的人”来说：

- `shield_acc` 是你最常用、最直观的一条：**我正在保护，所以我能访问**。

那 `managed_acc` 为什么还要存在？

- 证明 HP 库内部性质、或者证明某些“管理态”规则时，需要直接从 `Managed` 进入。
- README 也说明了它是“Protect-Access，但针对 managed pointers”（见 [README.md](README.md#L102-L104)）。

### 3.3 为什么 `acc` 规格里都要求你“归还”（有个 Close/continuation）？

不论 `shield_acc` 还是 `managed_acc`，它们都像：

- 进入：暂时把 `p ↦∗ lv`（内存所有权）和 `R`（节点资源）交给你
- 退出：你必须把更新后的内容放回去（长度不变）

直觉：

- 这些资源本质上是放在某个“不变式/协议仓库”里的
- 你只是在临时借用
- 不归还就等于把系统的共享状态“偷走”了，后续线程无法再使用协议

---

## 4) `γd` 和 `γ_p` 反复出现：它们到底是什么？

### 4.1 一句话：它们是“逻辑世界的唯一标签（ghost name）”，运行时不存在

- `γd`：domain 的 ghost id
- `γ_p`：某个被管理块（指针/节点）的 ghost id

你可以把 ghost name 类比为：

- 证明里用的“抽象句柄/身份证号”
- 用来保证不同对象不会被混淆
- 不会出现在实际机器运行的内存里

### 4.2 为什么需要 `γd`？

因为同一个程序可能创建多个 HP 域（多个 domain），每个域各管各的 retired list / hazard slots。

`γd` 的作用是把以下断言都绑定到“同一个域”上：

- `IsHazardDomain γd d`
- `Managed γd p ...`
- `Shield γd s ...`

没有 `γd`，逻辑上可能出现“拿着 A 域的 shield 去保护 B 域的节点”的混乱。

### 4.3 为什么需要 `γ_p`？

`γ_p` 用来给每个被管理的块建立“逻辑身份”，并和客户端资源 `R p lv γ_p` 绑定。

在 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L125-L132) 有一个关键一致性规则：

- 如果 `Shield` 已经 `Validated p γ_p1 ...`
- 同时你又有 `Managed ... p γ_p2 ...`
- 那么可以推出 `γ_p1 = γ_p2`

直觉：

> shield 保护的就是“这个节点本身”，不会把身份搞错。

---

## 5) 所谓 HP 域（domain），这个“域”到底是个啥？

### 5.1 运行时（代码层面）：domain 就是一个结构体（这里用数组模拟）

看实现 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L17-L44)。它把 domain 做成一个长度为 2 的块：

- `dom[0]`：hazard bag（所有 slots 的集合）
- `dom[1]`：retired set（待回收节点的集合）

对应的常量：

- `domSize := 2`
- `domHBag := 0`
- `domRSet := 1`

创建域时：

- 分配 `dom`
- 初始化 `slot_bag_new()` 放进 `dom[0]`
- 初始化 `retired_list_new()` 放进 `dom[1]`

所以 domain 的“现实含义”就是：

> 一个管理器对象：里面保存了“所有线程的 hazard slots”以及“已 retire 等待回收的节点集合”。

### 5.2 逻辑层面（规范层面）：domain 对应抽象谓词 `IsHazardDomain γd d`

在规范里，domain 的内部结构被隐藏了：你不需要知道它用链表还是数组。

你只要拿着 `IsHazardDomain γd d`，就可以使用一组“域 API”的规范：

- new / register / retire / do_reclamation
- shield_new / protect / unset / drop

这是模块化验证想要的效果：数据结构只依赖规范，不依赖实现细节。

---

## 6) 为什么觉得“抽象层次复杂、论文和代码对不上”？怎么建立对应关系？

### 6.1 先给最可靠的对应表：README 已经写好了

建议同学们把 [README.md](README.md#L60-L106) 这一段当作“导航页”：

- [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v) 对应论文 **Fig. 2**（实现）
- [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v) 对应论文 **Fig. 5/10 + Appendix A**（规范）
- 其中还给出了 Paper 名称到 Coq 名称的一一对应表（HPInv/Managed/Protected 等）

这能解决 80% 的“对不上”的困扰。

### 6.2 论文里的 protect/unprotect/retire，对应代码里的哪些函数？

在论文引言对 HP 的口头解释里（见 [2023-oopsla-reclamation.pdf](2023-oopsla-reclamation.pdf) 的“Modular Implementation of Memory Reclamation”小节），HP 的三件套是：

- protect：发布 hazard slot
- unprotect：撤销保护
- retire：把节点加入待回收集合
- reclamation：扫描 hazard slots，决定是否 free

在代码里它们对应：

- protect：`shield_protect`（以及内部循环 `shield_protect_loop`）
- unprotect：`shield_unset`
- retire：`hazard_domain_retire`
- reclamation：`hazard_domain_do_reclamation` + `hazard_domain_do_reclamation_loop`

这些符号都在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v) 顶层定义。

### 6.3 为什么“看起来不一样”？常见原因有三个

1) **论文先讲简化版本**（每线程一个 slot），而实现用更通用版本（动态 slot，slot ID）。
   - 论文里也明确说过：简化是为了讲解；机械化里用了更一般版本。

2) **规范和实现分离**：你在 spec 里看到的是 `Managed`、`Shield(Validated)` 这种抽象谓词，不会直接出现“链表节点/数组字段”。

3) **Coq 需要额外约束来保证内存安全**：例如 `†p…n` 这种“free 权限”，论文伪代码通常不会写。

---

## 7) 如果你想继续深入：推荐的阅读路径（最少痛苦版）

1. 先读完 [tutorial-hp.md](tutorial-hp.md)（已经解释了 spec 的每条规则怎么读）
2. 再读 [tutorial-code_hazpter.md](tutorial-code_hazpter.md)（从数据布局到逐函数走读实现）
3. 最后再回到 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v) 对照：每个 API 的“代码做法” vs “规范承诺”

如果你们希望我再写一份“从 code 到 spec 的逐条对照表”（一行行指出实现里的线性化点对应 spec 的哪条 LAT/Hoare triple），也可以继续提需求。
