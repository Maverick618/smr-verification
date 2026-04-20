# tutorial-proof_hazptr_pro：proof_hazptr.v 进阶讲义（Iris 基础班）

面向对象：已经具备一定 Iris 基础、希望真正读懂 [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v) 设计动机与证明工程结构的同学。

这份讲义重点覆盖：
- 你们提出的 5 个问题（逐条回答）
- `proof_hazptr.v` 中 ghost 体系的“全景图”
- Coq/Iris 语法语义（尤其是 `Context`、`Implicit Types`、`iProp`、big operators、`iMod/iInv` 等）
- 证明策略共性（避免陷入 2000+ 行细节）
- 关键案例（`new/register/protect/reclamation`）

---

## 0. 先给结论（回答你们的 5 个问题）

## Q1. 这些 ghost state 分别对应哪些辅助信息？

在 [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v) 里，核心 ghost 名字通常是：

- `γinfo`：`ghost_map`，记录对象 id（`positive`）到 `alloc * gname` 的映射
  - `alloc` 包含运行时地址和长度（`addr`,`len`）
  - 另一个 `gname`（常记作 `γc_i`）用于该对象的 cancellable invariant 相关资源
- `γdata`：`ghost_map`，记录对象 id 到“客户端数据 ghost 名字”`gname`
  - 用于把 `R`（客户端资源）封装到 `wrap_resource`
- `γptrs`：`coP_ghost_map`，记录运行时块地址 `blk` 到对象 id 的映射
  - 是“从运行时指针查逻辑 id”的关键桥梁
- `γU`：对象是否进入“可回收阶段”的布尔 ghost（更准确地说是退休/回收相关状态位）
- `γR`：二维 ghost 标志（对象 id × slot id），表示 reclaim 过程占用/检查相关状态
- `γV`：二维 ghost 标志（对象 id × slot id），表示 validation/protection 相关状态
- `γtok`：二维 token 资源（`token2`），用于在 `V/R` 状态切换时控制排他/可转移权限
- `γsb`：slot-bag 模块内部的 ghost 名字（来自 slot-bag 规格实例）

直觉上：
- `γinfo/γdata/γptrs` 像“索引系统”
- `γU/γR/γV/γtok` 像“协议状态机燃料”

---

## Q2. ghost state 和 gname 的区别与联系？

一句话：
- `gname` 是“地址/句柄（handle）”
- ghost state 是“该句柄下存储的逻辑资源内容”

类比：
- `gname` 像数据库 key
- ghost state 像 key 对应的数据

在 Iris 里你通常通过诸如 `own γ x`、`ghost_map_auth γ ...`、`i ↪[γ] v` 去持有/更新 ghost state。

所以关系是：
- 先“分配”得到新 `gname`
- 再用该 `gname` 访问和更新对应 ghost 资源

---

## Q3. `Implicit Types` 里那些 ghost 变量是什么意思？

在文件头部有：

- `Implicit Types (γsb γtok γinfo γdata γptrs γU γR γV : gname)`
- `Implicit Types (info : gmap positive (alloc * gname))` 等

这不是“定义新变量”，而是 **Coq 记号便利功能**：

> 以后在 lemma 参数里如果出现 `γsb` 这类名字，Coq 自动把它当成 `gname` 类型；`info` 自动当成那个 `gmap` 类型。

作用：减少重复写类型注解，让脚本更简洁。

语义上没有魔法：它只是“自动补全类型”。

---

## Q4. 四象限 `CC/CU/UC/UU` 在论文中有对应吗？

结论：
- 它们**主要是 mechanization（Coq 证明工程）中的辅助分解方法**。
- 论文通常给的是抽象规则与高层语义，不会展开到这种“按 `info` 与 `slist` 两轴划分全集”的 ghost 数据结构细节。

在文件里你能看到作者自己写了象限注释（二维表），说明这是证明工程中的组织方式。

为什么需要它？
- 因为对象集合（`info`）和 slot 集合（`slist`）都在动态变化
- 需要一个在“全集 top”上可稳定维护的资源分区表示
- 四象限使“插入新对象/新slot、激活、验证、失效、回收”这些更新有统一模板

---

## Q5. Iris 里 ghost 怎么运作？会自动跟随运行时更新吗？

关键点：
- **不会自动跟随。**
- ghost 更新是证明者显式执行的（`iMod ...` 调用某个更新引理/CMRA 更新规则）。

更完整地说：
1) 运行时执行一步（`wp_load/wp_store/wp_cas/...`）只改变程序状态；
2) 若你要维持不变式中的“逻辑解释”，你必须在证明里同步做 ghost 更新；
3) 这种同步通常发生在打开 invariant 后，通过 `iMod` 调用维护引理完成；
4) 然后再把 invariant 关回去。

所以 ghost 与运行时的关系是：
- 通过不变式和逻辑关系“绑定”
- 由证明步骤保证一致
- 不是 runtime 自动触发

---

## 1. proof_hazptr.v 的“系统架构图”

把这份文件拆成三层：

1) **模型层（定义）**
- `CC/CU/UC/UU`
- `GhostQuadrants`
- `InactiveShield`
- `HazardDomain` / `IsHazardDomain` / `Managed` / `Shield`

2) **维护层（ghost maintenance lemmas）**
- `ghost_quadrants_alloc/register/new_slot/activate/validate/set/invalidate/retire`
- `inactive_shield_*`

3) **规格证明层（API lemmas）**
- `hazard_domain_new_spec`
- `hazard_domain_register`
- `shield_*` 各条
- `hazard_domain_retire_spec`
- `hazard_domain_do_reclamation_spec`

阅读顺序应是：定义 → 维护引理 → API 证明。

---

## 2. Coq/Iris 语法速讲（按本文件出现频率）

## 2.1 `Section` / `Context` / typeclass 约束

在文件开头：
- `Section hazptr.` 开启局部作用域
- `Context { !heapGS Σ, !reclamationG Σ } (N : namespace).`

含义：
- 之后所有定义/lemma 都在“有堆语义 + reclamation ghost 支持 + namespace N”前提下成立。

`!C` 语法表示 typeclass instance 可从环境自动解析。

## 2.2 `Notation iProp := (iProp Σ)`

把 `iProp Σ` 简写为 `iProp`。这是 Iris 断言类型。

## 2.3 big operators

- `[∗ map] ...`：对 map 中每项做分离合取
- `[∗ list] ...`：对 list 中每项做分离合取

用途：批量描述一组 slot 或一组对象的资源。

## 2.4 `iIntros` / `iDestruct` / `iFrame`

- `iIntros`：引入前提或程序后置 continuation
- `iDestruct`：拆分断言（尤其是 `∗`、`∃`、big_sep 的删除）
- `iFrame`：自动把同名资源拼回去

## 2.5 `iInv` / `iMod` / `iModIntro`

这是并发证明核心：
- `iInv "Inv" as ...`：打开 invariant，取出内部资源
- `iMod (...) as ...`：做 fancy update / ghost 更新
- `iModIntro`：从更新模式返回普通模式

一般节奏：
1. 打开 invariant
2. 读写运行时状态 + 更新 ghost
3. 关闭 invariant
4. 继续 `wp`

## 2.6 `awp_apply` / `iAaccIntro`

用于原子操作规格（AACC/LAT 风格）。
你会在 `shield_protect_spec`、slot-bag 操作等看到它们。

---

## 3. Ghost 体系逐项细讲（结合本文件定义）

## 3.1 `HazardDomain`：总不变式容器

`HazardDomain ...` 里绑定了三类东西：

1) 运行时结构
- `sbs.(SlotBag) γsb hBag sbvmap slist`
- `rls.(RetiredList) rSet rs`

2) 索引 ghost
- `ghost_map_auth γinfo info`
- `ghost_map_auth γdata data`
- `coP_ghost_map_auth γptrs ptrs`

3) 协议 ghost
- `GhostQuadrants ...`
- `InactiveShield ...`
- 以及每个注册指针的 free 权限 `†(Loc.blk_to_loc p)…len`

这个定义是理解全文件的锚点。

## 3.2 `IsHazardDomain`：对外句柄

`IsHazardDomain` 把内部复杂状态“封装成”
- 两个持久字段点到（domain 里 hBag/rSet）
- 一个 invariant `inv hazptrInvN (...)`

所以用户看不到内部 ghost 细节，只能通过规格操作它。

## 3.3 `Managed` 与 `Shield`

- `Managed`: 绑定对象 id、data ghost 名字、以及 `ManagedBase ... (wrap_resource ...)`
- `Shield`: 持有 shield 物理结构 + slot + 状态相关 ghost

`Shield` 的三态编码要点：
- `Deactivated` / `NotValidated`: 都持有某个 `γV` false 片段
- `Validated`: 额外持有 `Protected ...`，并把“除了当前 i 的其余部分”表示为 `(⊤∖{i}, {sid idx}) ↦P2 ... false`

这让“validate/invalidate”能在局部更新中精确搬运资源。

---

## 4. 四象限设计：为什么是 CC/CU/UC/UU

你可以把它看成二维网格：
- 行：对象 id 是否在 `info` 中
- 列：slot id 是否在 `slist` 中

四个区域的作用：
- `CC`：当前有效对象 × 当前有效slot（最关键，保护/回收逻辑主要在这里）
- `CU`：对象有效，但 slot 已不在当前列表（“右边尾部”）
- `UC`：slot有效，但对象不在 info（“下边尾部”）
- `UU`：两边都不在（“背景库存”）

它本质是一个“资源库存分区”技巧：
- 新对象注册：从 `UC/UU` 向 `CC/CU` 搬资源
- 新slot加入：从 `CU/UU` 向 `CC/UC` 搬资源
- validate/invalidate/set/retire：在 `CC` 内或跨象限更新 flag/token

这就是 `ghost_quadrants_*` 一组引理存在的意义。

---

## 5. 证明策略共性（比逐行更有用）

## 5.1 模式 A：打开 invariant 做“同步更新”

最常见模板：
1. `iInv` 打开 `HazardDomain`
2. 拿到运行时与 ghost 状态
3. 调用某个维护引理（`ghost_quadrants_*` / `inactive_shield_*`）
4. 更新后 `iSplit` 关回 invariant
5. 返回函数后置

这个模板贯穿 `shield_set_spec`、`shield_unset_spec`、`shield_drop_spec`、`retire_spec` 等。

## 5.2 模式 B：双层资源一致性检查

常见步骤：
- 先通过 `coP_ghost_map_lookup` 或 `ghost_map_lookup` 找到对象 id
- 再用 `HInfo` 一类纯条件连接到运行时地址
- 最后 `encode_agree` 保证不同断言里的 `γz` 确实同一个编码包

这确保“运行时 ptr”与“逻辑对象 id”不会错配。

## 5.3 模式 C：Validated 分支先 invalidate

在 `shield_set/unset/drop` 对 `Validated` 分支：
- 先 `ghost_quadrants_invalidate`
- 再 `ghost_quadrants_set`

这是为了先撤销旧保护，再写入新状态，避免逻辑矛盾。

## 5.4 模式 D：reclamation 的两分支循环

在 `hazard_domain_do_reclamation_spec`：
- 若 retired ptr 在 snapshot 中：push 回 retired list
- 否则：
  - 从 invariant 中取出 freeable 与数据
  - 允许 `Free`
  - 删除 ghost 索引项（`coP_ghost_map_delete` 等）

这对应 HP 的核心语义：仅在无人保护时回收。

---

## 6. 关键案例深读（抽样）

## 6.1 `hazard_domain_new_spec`

这是“初始化总线”：
- 分配运行时 domain
- 初始化 slot-bag 与 retired-list
- 分配 `γinfo/γdata/γptrs` + `ghost_quadrants_alloc` + `inactive_shield_alloc`
- 构造 `HazardDomain` 并 `inv_alloc`

如果这条看懂，后面都可视为“在该 invariant 上做维护”。

## 6.2 `hazard_domain_register`

这条体现“从裸内存到 Managed”的核心转换：
- 先证明 `p` 尚未注册（用 `†p` 与 Reg 中信息排异）
- 插入 `ptrs`、`info`、`data`
- 创建 per-pointer cancellable invariant
- 更新象限状态并构造 `Managed`

它是整份文件里“索引层 + 协议层 + 资源层”交汇最典型的证明。

## 6.3 `shield_protect_spec`

结构紧贴代码循环：
- 先读 `pa1`
- set shield
- 再读 `pa2`
- 相等分支做 `shield_validate` 并 commit
- 不等分支 abort + 递归

这是 LAT/AACC 思想在代码证明中的教科书实现。

## 6.4 `hazard_domain_do_reclamation_spec`

难点在于 snapshot 与循环不变式：
- `SnapshotLoopInv_r` / `AddIfActivePost_r` 精确刻画“已经检查/尚未检查的 slot 区间”上的 `γR` 与 token 分布
- 循环推进时，每一步要在 invariant 内消费/返还对应片段

这部分你们有 Iris 基础的话，建议重点看“range/sids 分解 + big_sepL_sids_range_1/2”这类技术。

---

## 7. 运行时状态与 ghost 绑定：再强调一次

很多同学会问：
- “我执行了 `slot_set`，ghost 会自动变吗？”

答案：不会。

在证明里必须显式做：
- 执行程序步（`wp_*`）
- 在 invariant 打开状态下证明 ghost 更新合法（`iMod` 调维护引理）
- 关闭 invariant

因此，Iris 的可靠性不是“自动同步”，而是“每一步都由证明保证同步”。

---

## 8. 本文件中常见 Coq 语法注释（速查）

- `Implicit Types (...)`：后续同名变量自动推断类型
- `Local Ltac exfr := ...`：本地 tactic 宏（这里主要用于 `iExists` + `iFrame`）
- `Set Printing Projections.`：打印 record 投影时更详细
- `have ...`：来自 ssreflect 风格的中间断言语法
- `case (decide (...))` / `destruct (decide ...)`：可判定命题分支
- `rewrite ...`：等式重写（常配合 set、list、ghost 分解引理）

---

## 9. 给“想继续深挖”的同学的阅读任务

建议按这个顺序做精读：
1. 只读定义：`HazardDomain`、`IsHazardDomain`、`Managed`、`Shield`
2. 精读三个维护引理：
   - `ghost_quadrants_register`
   - `ghost_quadrants_validate`
   - `ghost_quadrants_invalidate`
3. 精读两个 API 证明：
   - `shield_protect_spec`
   - `hazard_domain_do_reclamation_spec`
4. 对照 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v) 把每条后置写成自然语言

做到这一步，你们就已经具备“读懂大型 Iris 证明工程”的核心能力了。

---

## 10. 与论文的关系（避免误会）

- 论文提供抽象规则与高层安全论证。
- `proof_hazptr.v` 里的 `CC/CU/UC/UU`、复杂 `sids_range`、token 拆分等，属于 mechanization 细节。

所以“论文里没看到这四象限”是正常现象。
它们是为了让 Coq 中的动态集合更新可证明、可组合，而不是额外算法语义。
