# tutorial-proof_hazpter：proof_hazptr.v 详细解析讲义（面向新手）

> 目标：让只懂基本离散数学、没学过 Iris/Coq 证明的人，也能“读懂” [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v) 在做什么——它如何把实现 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v) 证明满足规格 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v)。

本讲义**不要求你会写证明**；重点是：
- 文件整体架构与分层
- 核心不变式（invariant）表示什么现实含义
- 关键 ghost 状态（GhostQuadrants）为什么这么设计
- 每条 spec 的证明大概走什么路线，难点在哪里

---

## 0. 你需要的“最小背景”

### 0.1 这份证明要证明什么？
在 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v) 中，HP（Hazard Pointers）对外提供：
- Domain API：`hazard_domain_new/register/retire/do_reclamation`
- Shield API：`shield_new/set/protect/unset/drop`
- 三个抽象谓词：`IsHazardDomain`、`Managed`、`Shield`

`proof_hazptr.v` 的任务就是：
1) **定义**这些抽象谓词在 Iris 逻辑里到底是什么（由哪些 ghost 资源与不变式组成）；
2) **证明**实现代码（`code_hazptr.v`）满足这些规格。

### 0.2 证明文件依赖了什么模块？
开头的 `Require Import` 大致分三类：

1) Iris 逻辑与 ghost 基础设施
- `invariants`、`ghost_map`、`ghost_var`
- 本仓库的 `coP_ghost_map`、`ghost_vars`、`token2`（用于更复杂的 ghost 表示）

2) 规格与代码
- HP 的 spec：`hazptr.spec_hazptr`
- HP 的代码：`hazptr.code_hazptr`

3) HP 依赖的“内部数据结构”（slot-bag 与 retired-list）
- slot-bag：spec 在 [theories/spec_slot_bag_oloc.v](theories/spec_slot_bag_oloc.v)，code 在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v)，proof 在 [theories/proof_slot_bag_oloc.v](theories/proof_slot_bag_oloc.v)
- retired-list：spec 在 [theories/spec_retired_list.v](theories/spec_retired_list.v)，code 在 [theories/code_retired_list.v](theories/code_retired_list.v)，proof 在 [theories/proof_retired_list.v](theories/proof_retired_list.v)

你可以把 HP 视为：

- 运行时：`Domain = { hazard bag; retired list }`
- 逻辑上：`HazardDomain` 这个不变式把“运行时状态 + ghost 状态”绑在一起

---

## 1. proof_hazptr.v 的整体结构导航

按阅读友好度，推荐你把文件分成 5 段：

1) **Ghost 状态与不变式定义**
- `CC/CU/UC/UU` 四个“象限”
- `GhostQuadrants`、`InactiveShield`、`HazardDomain`、`IsHazardDomain`、`Managed`、`Shield`

2) **辅助引理（纯逻辑维护）**
- `ghost_quadrants_alloc/register/new_slot/activate/validate/set/invalidate/retire`
- `inactive_shield_*` 维护 `InactiveShield`

3) **Domain API 的证明**
- `hazard_domain_new_spec`
- `hazard_domain_register`
- `hazard_domain_retire_spec`
- `hazard_domain_do_reclamation_spec`

4) **Shield API 的证明**
- `shield_new_spec` / `shield_set_spec`
- `shield_validate`
- `shield_unset_spec` / `shield_drop_spec`
- `shield_protect_spec`（最关键、最像论文 hazard pointer 的“稳定性循环”）

5) **访问类 spec 的证明**
- `shield_acc`、`managed_acc`、互斥性/一致性（`managed_exclusive`、`shield_managed_agree`）

这份文件其实非常“工程化”：先把 ghost 状态设计好，再写一堆维护引理，最后证明每个 API。

---

## 2. 最关键的概念：HazardDomain 不变式到底是什么？

### 2.1 `HazardDomain` 把哪些东西绑在一起？
在 `HazardDomain ... (d hBag rSet : loc)` 中，出现了这类内容：

- **运行时真实堆**（program heap）
  - `SlotBag`：hazard slots 的物理结构（每个 slot 有 active flag 与 value）
  - `RetiredList`：待回收节点链表

- **逻辑 ghost 状态**（不可见、但用于证明）
  - `ghost_map_auth γinfo`：记录每个“受管理对象”的信息（地址、长度、以及相关 invariant 名称等）
  - `ghost_map_auth γdata`：把对象 id 关联到一个“客户端数据 ghost 名字”
  - `coP_ghost_map_auth γptrs`：把指针 `p : blk` 映射到对象 id（注意它是 coP 版本，用于支持 cancellation/invariant 技巧）
  - `GhostQuadrants ...`：核心一致性结构
  - `InactiveShield ...`：用于“未激活/未验证”盾牌的验证 flag 资源管理

- **与 free 相关的权限**
  - 对每个注册进域的 `p`，`HazardDomain` 里保留一份 `†(Loc.blk_to_loc p)…len`（freeable 权限）。
  - 这非常关键：`do_reclamation` 能 free 的正当性来自这里。

### 2.2 `IsHazardDomain` 的形状（对外接口）
`IsHazardDomain γz d` 不是把所有东西直接给用户，而是：
- 把域内部字段（hazard bag / retired set 的地址）变成 `↦□` 持久点到（persistent）
- 用 `inv hazptrInvN (HazardDomain ...)` 把内部状态封装进不变式

**直觉**：对外你只拿到“这是个合法域”的证明（抽象句柄），内部细节都在 invariant 里。

---

## 3. GhostQuadrants：为什么要搞 CC/CU/UC/UU 四块？

这段是 `proof_hazptr.v` 最“自研”的部分。文件里甚至画了象限表：

- 横轴：slot 在不在 `slist`（slot-bag 的 slot 列表）
- 纵轴：对象 id 在不在 `info`（注册信息表）

于是出现四个区域：

- **CC**：`i ∈ info` 且 `slot ∈ slist`
- **CU**：`i ∈ info` 且 `slot ∉ slist`
- **UC**：`i ∉ info` 且 `slot ∈ slist`
- **UU**：`i ∉ info` 且 `slot ∉ slist`

### 3.1 为什么要分象限？
HP 的核心难点是：
- 对象（Managed ptr）会动态注册（`register`）
- slot 也会动态增减/复用（`shield_new` acquire slot；drop 后 slot 可能变 inactive）

但我们的 ghost 表示（token、validation flag、reclaim flag）要“对所有 id × slot”都能谈。

**如果你只为“存在的 id × 存在的 slot”分配 ghost 状态**，每次扩容（新 id 或新 slot）都要重分配，证明会非常痛。

所以这里的策略是：
- 把“全空间（top）”上的 ghost 变量先分配出来（或可取出空值），然后
- 通过一系列维护引理，在四个象限之间“搬运”资源

这就是 `ghost_quadrants_*` 系列引理在做的事。

### 3.2 你应该怎么读 CC 里那段匹配？
`CC` 对每个对象 `i`、每个 slot index `si`，维护：
- `V`：这个 slot 是否“验证着 i”（Validated 语义）
- `R`：这个 slot 是否“正在 reclaim i”（Reclaiming 语义）
- 以及若 `V=false` 且 `R=false`，会持有一个 `stok γtok i si`（一个 token）

并且写了一个关键约束：
- `V=true` 时必须对应 slot 运行时确实 active 且 value = i 的 addr
- `R=true` ⇒ `U=true`（`U` 是“i 已 retire”一类的标记）
- `V=true` 与 `R=true` 不能同时发生（否则 `False`）

**直觉**：
- token 表示“这个 (i,slot) 组合的权限还没被任何一方消耗”。
- 验证（V=true）与回收（R=true）都需要从 token/相关资源里扣掉什么，因此它们互斥。

---

## 4. Shield 的三态在证明里如何体现？

在 spec 里 `Shield γd s st` 的 `st` 有三种：
- `Deactivated`
- `NotValidated p`
- `Validated p γ_p R size_i`

在 `proof_hazptr.v` 的定义里，`Shield` 会携带：
- 运行时 shield 结构：`s +ₗ shieldSlot ↦ #slot` 与 `†s…shieldSize`
- 该 shield 对应的 slot 的 `Slot` 断言（来自 slot-bag 的 spec）
- 以及与 state 对应的 ghost 资源：
  - Deactivated / NotValidated：持有 `(⊤,{[sid idx]}) ↦P2[γV] {#1/2} false`（“这个 slot 的 validation flag 是 false” 的半份）
  - Validated：持有 `Protected ...`（把“此 shield 正在保护的对象 i”的逻辑保护证据拿着）

你可以把 `shield_state` 看成：
- **运行时**：slot 里写没写指针（None/Some p）
- **逻辑上**：我们是否已经通过 `Managed` 的信息把它“验证为可达并受保护”

---

## 5. 关键 spec 证明怎么读（按 API）

下面我们用“证明在做什么”的角度讲，不强迫你理解每个 tactic。

### 5.1 `hazard_domain_new_spec`
对应：创建 domain，初始化 slot-bag 与 retired-list，并分配所有 ghost。

证明套路：
1) `wp_alloc` 分配运行时 domain 数组；
2) 调用 `slot_bag_new_spec` 与 `retired_list_new_spec` 建立它们各自的抽象断言；
3) 分配 `γinfo/γdata/γptrs` 三个 ghost map（都是空的）；
4) 调用 `ghost_quadrants_alloc` 创建 `GhostQuadrants` 的初始形态；
5) `inv_alloc` 把 `HazardDomain` 封装为 invariant；
6) 把 domain 字段点到变成 persistent（`pointsto_persist`），输出 `IsHazardDomain`。

学生读到这里的收获：**“IsHazardDomain 就是一个 inv + 两个只读字段指针”。**

### 5.2 `hazard_domain_register`
对应：把一块 `p ↦∗ lv` 的内存注册到域里，得到 `Managed γd p ... R`。

证明关键点：
- 必须证明 `p` 之前没注册过（否则会出现两份 `†p…len` 导致矛盾）
- 在 invariant 中插入：
  - `ptrs : blk ↦ positive` 的映射（把 p 映射到新 id i）
  - `info : i ↦ (addr=p, len, γc_i)` 的信息
  - `data : i ↦ γ_p` 的关联
- 建立一个 per-pointer 的 cancellable invariant（`coP_cinv_alloc`），把客户端资源 `R` 与 heap points-to 打包进去
- 更新 `GhostQuadrants`，把“新 id i”从 UC/UU 等区域搬到 CC/CU 区域，并吐出一些初始 token/flag 资源给 `Managed`

学生不必理解每个 ghost 结构，只要抓住：

> register 的效果是：把“运行时堆上的一块可 free 内存 + 客户端资源 R”封装为一个 `Managed`，以后所有保护/回收都围绕它的 id i 运转。

### 5.3 `shield_new_spec`
对应：从 hazard bag acquire 一个 slot，然后新建 shield 结构。

有两个分支：
- slot-bag 返回“新增 slot”（bag 扩容）
  - 需要调用 `ghost_quadrants_new_slot` 把新 slot 的 ghost 状态纳入系统
  - 需要用 `inactive_shield_insert` 扩充 `InactiveShield`
- slot-bag 返回“复用旧 slot”（之前 drop 过）
  - 需要 `ghost_quadrants_activate` 把该 slot 从 inactive 变 active
  - 需要 `inactive_shield_activate` 取出该 slot 的 validation flag 半份，交给新 shield

学生直觉：**shield_new 的证明主要在处理“slot 的动态创建/复用”，确保 ghost 与运行时一致。**

### 5.4 `shield_set_spec` / `shield_unset_spec` / `shield_drop_spec`
这三条本质都是：
- 改 slot-bag 里的 slot 值（set/unset），以及 drop 时把 slot inactive
- 同步维护 `GhostQuadrants` 与 `InactiveShield`

最重要的“读法”是：
- 如果 shield 之前是 `Validated`，你必须先做一次 `invalidate`（把“保护 i”的证明拆掉，归还 token/flags），否则无法安全覆盖 slot。

因此你会看到：
- `ghost_quadrants_invalidate`、`exchange_stok_get` 之类在 Validated 分支出现

### 5.5 `shield_validate`
这条不是运行时代码，而是逻辑动作：

> 你已经 set 了 slot = p，但还没证明 `p` 是 Managed 的那个地址；validate 把 `NotValidated p` 升级为 `Validated ...`。

证明上：
- 在 invariant 中查 `coP_ghost_map` 得到 `p ↦ i`
- 用 `ghost_quadrants_validate` 把 slot 的 `(i,idx)` 的 V flag 从 false 更新为 true，并拿到一个 `stok`（或相关 token）
- 再把 token 与对象的 per-pointer invariant 配合，得到 `Protected` 这类结构

学生直觉：**Validated 的本质是“我不仅写了 slot=p，还证明了它对应某个 Managed 对象 i”。**

### 5.6 `shield_protect_spec`（最关键）
`code_hazptr.v` 中 protect 是经典循环：
1) 读原子指针 `a` 得到 `pa1`
2) set shield slot = `pa1`
3) 再读 `a` 得到 `pa2`
4) 若 `pa1=pa2`，成功；否则重试

`proof_hazptr.v` 里用 LAT/AACC 风格证明：
- 第一次读 `a` 用 `AU`（原子更新协议）拿到当前 `a↦pa1` 与（若 pa1=Some p）一个 `Managed` 的 `▷` 版本
- set 之后第二次读 `a`：
  - 若相等，则可以 `shield_validate`，并在 commit 里交出 `Shield Validated ...`
  - 若不等，则 abort 回到循环

学生读这个 lemma 的要点：
- 这不是“普通 Hoare triple”证明，而是**把 protect 视作一个原子协议**：你要保证读到的值在 set 之后仍然一致。
- 证明结构与运行时代码结构几乎一一对应：`iLöb` 对应循环，`decide (pa1=pa2)` 对应 if 分支。

### 5.7 `hazard_domain_retire_spec`
对应：把 `Managed` 变成 `Retired`（入 retired list），并更新 ghost 使得 reclamation 线程可以处理。

关键点：
- `ghost_quadrants_retire` 把对象的 `U` 标记设为 true（“已 retire”）
- 保证 reclaim 之后 free 的合法性仍然由 invariant 管住

### 5.8 `hazard_domain_do_reclamation_spec`（最复杂）
对应：
1) `retired_list_pop_all` 把 retired set 的链表头一次性摘下来
2) snapshot hazard bag，得到 hazards 集合（`snap`）
3) 遍历 pop 下来的 retired nodes：
   - 若 `ptr ∈ snap`，把节点推回 retired list
   - 否则 safe free：释放对象内存 + drop retired node

证明结构在 `do_reclamation_spec` 的核心是：
- **snapshot 证明**：解释 `slot_bag_snapshot` 的逻辑含义（它与 `GhostQuadrants` 的 reclaim flag/tokens 如何对应）
- **逐节点分析**：对每个 retired node，分两种分支：hazard / non-hazard
  - hazard 分支：只需要 push 回去，逻辑资源继续保持
  - non-hazard 分支：
    1) 取出该对象的 `†p…len`（freeable）与 per-pointer invariant 里封装的 `p ↦∗ vl` 与客户端资源 `R`
    2) 执行 `Free`，然后从 `ptrs`/`info` 等 ghost map 删除该对象

学生读到这里最该记住的一句话是：

> “能 free”不是因为我们在运行时检查 `ptr ∉ hazards` 就够了；而是因为 ghost 设计保证：当 `ptr ∉ hazards` 时，我们能在不变式里拿到那份 `†ptr…len` 与堆权限，从而合法地执行 `Free`。

---

## 6. 学生常见卡点速查

### 6.1 为什么 `proof_hazptr.v` 里 tactic 很像在“跑程序”？
因为它在证明 toy language 的 Hoare 逻辑：
- `wp_lam/wp_load/wp_store/wp_alloc/wp_free` 是“把程序向前执行一步”的证明规则
- `iInv` 是“打开不变式，看里面有什么资源”
- `awp_apply`/`iAaccIntro` 常用于原子/可中断的操作（AACC/LAT 场景）

### 6.2 为什么 `shield_set_spec`/`shield_unset_spec`/`shield_drop_spec` 都要区分 Validated？
因为 Validated 意味着你手里有一个 `Protected` 证明；覆盖 slot 前必须把它“解掉”，否则你会在逻辑上同时声称
- 我保护着旧对象 i（Validated）
- 同时又把 slot 改成新值

这会破坏核心一致性，所以必须先 `invalidate`。

---

## 7. 建议的“带着问题读”路线（课堂友好）

1) 只读定义，不读证明：
- 找 `IsHazardDomain/Managed/Shield/HazardDomain/GhostQuadrants` 定义
- 把它们当成“抽象数据类型”，先理解“有哪些字段/资源”。

2) 先读最短的证明：
- `hazard_domain_new_spec`
- `shield_protect_spec`

3) 再读资源搬运套路：
- `hazard_domain_register`（id 的加入）
- `shield_new_spec`（slot 的加入/复用）

4) 最后再读 reclamation：
- `hazard_domain_do_reclamation_spec`

---

## 8. 本文件与其它文件的关系（总结）

- spec 在 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v)：给出接口与每条 spec
- code 在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v)：给出实现
- proof 在 [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v)：定义抽象谓词 + 证明实现满足 spec
- 封装在 [theories/hazptr/closed_proofs.v](theories/hazptr/closed_proofs.v)：把 code+proof 打包成可直接复用的 `hazard_pointer_impl Σ`

下一讲义（tutorial-closed_proofs）会解释“为什么要打包、怎么打包、怎么让 client 直接用”。
