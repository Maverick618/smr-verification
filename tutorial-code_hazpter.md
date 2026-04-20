# tutorial-code_hazpter：`code_hazptr.v` 完全解析（面向零基础同学）

文件名里写的是 `hazpter`（按课程要求命名），但你要解析的实现源码实际是：

- HP 实现： [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v)
- 依赖 1（hazard slots 的容器）： [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v)
- 依赖 2（retired 链表/集合）： [theories/code_retired_list.v](theories/code_retired_list.v)
- 关键记号（比如 `#NULL`、`+ₗ`、`CAS`）： [theories/lang/notation.v](theories/lang/notation.v)

目标：读完本讲义后，你应该能做到：

1. 不看证明，也能**逐行读懂** `code_hazptr.v` 的每个函数在干什么。
2. 明白它和论文里 HP 的 `protect/unprotect/retire/reclaim` 的对应关系。
3. 能解释：为什么 protect 要“写一次 hazard 再读一次指针”，为什么 reclamation 要“先 snapshot hazards 再 free”。

---

## 0. 先把语言记号认全（只列会在代码里出现的）

你在这些 `.v` 里看到的不是 Coq 函数运行，而是“玩具语言”的程序。

### 0.1 最常见的语句形态

- `λ: "x" "y", e`：匿名函数（lambda）
- `rec: "f" "x" := e`：递归函数
- `let: "x" := e1 in e2`：绑定
- `e1 ;; e2`：顺序执行（先做 `e1` 再做 `e2`）

### 0.2 堆操作与原子操作

- `AllocN #n #v`：分配长度为 `n` 的连续内存块，每格初始化为 `v`
- `Free "size" "ptr"`：释放从 `ptr` 开始、长度为 `size` 的内存块
- `!e`：读（load）
- `e1 <- e2`：写（store）
- `CAS l expected desired`：CAS（只返回是否成功）
- `Xchg l v`：原子交换（把 `l` 写成 `v` 并返回旧值）

### 0.3 指针与 NULL

在 [theories/lang/notation.v](theories/lang/notation.v#L13) 里：

- `NULL := (None &ₜ 0)`
- `#NULL`：空指针字面量

代码里大量用 `#NULL` 表示“空/结束”。

### 0.4 偏移访问 `+ₗ`

如果 `p` 是一块内存的基址（块），`p +ₗ #i` 表示第 `i` 个字段/单元。

这正是本仓库里实现“结构体/数组”的方式：

- 先约定一个结构体的字段编号（0、1、2…）
- 用 `p +ₗ #fieldIndex` 访问

---

## 1. 三个依赖模块各在干什么？（先建立全局地图）

在开始读 HP 主文件之前，先明确三块模块：

1) Slot bag（hazard slots 的集合）
- 提供：`slot_bag_new`、`slot_bag_acquire_slot`、`slot_bag_snapshot`
- 你可以把它理解为：
  - 一个“可复用的 slot 池”，线程需要保护指针时就拿一个 slot
  - 回收线程需要扫描所有 slot，于是要 snapshot

2) Retired list（待回收节点集合）
- 提供：`retired_list_new`、`retired_list_push`、`retired_list_pop_all`
- 你可以把它理解为：
  - 一个无锁栈（Treiber stack）保存 retired 节点
  - pop_all 用 `Xchg` 一次性把整条链摘走，方便回收线程批处理

3) HP 主库（domain + shield）
- Domain 里装两样东西：hazard slots 和 retired set
- Shield 是线程手里的“保护手柄”：内部保存一个 slot 指针

现在开始逐个模块完全解析。

---

## 2. `code_retired_list.v` 完全解析：retired 节点与无锁集合

源码： [theories/code_retired_list.v](theories/code_retired_list.v)

### 2.1 数据结构布局

#### 2.1.1 RetiredNode（长度 4）

在 [theories/code_retired_list.v](theories/code_retired_list.v#L6-L12)：

- `rNodeSize := 4`
- 字段索引：
  - `rNodeNext := 0`：链表 next
  - `rNodePtr := 1`：要回收的指针 `ptr`
  - `rNodePtrSize := 2`：要 free 的大小 `size`
  - `rNodeEpoch := 3`：epoch（对 HP 来说不需要，所以会填 0）

你可以把 retired node 当成一个“回收任务”对象：里面记着“free 哪个指针、大小是多少”。

#### 2.1.2 RetiredSet / RetiredList（长度 1）

在 [theories/code_retired_list.v](theories/code_retired_list.v#L44-L47)：

- `rSetSize := 1`
- `rSetHead := 0`

也就是一个单字段结构体：head 指向一条链表。

### 2.2 函数逐个讲

#### 2.2.1 `retired_node_new(ptr, size, epoch)`

在 [theories/code_retired_list.v](theories/code_retired_list.v#L13-L20)：

- 分配一个 `rNode`（4 格）
- 初始化 next = NULL
- 写入 ptr / size / epoch
- 返回这个节点

#### 2.2.2 `retired_node_next/ptr/size/epoch`

在 [theories/code_retired_list.v](theories/code_retired_list.v#L22-L39)：

- 都是 `! (rNode +ₗ #field)` 这种读字段函数

#### 2.2.3 `retired_node_drop(rNode)`

在 [theories/code_retired_list.v](theories/code_retired_list.v#L41-L42)：

- `Free #rNodeSize "rNode"`
- 注意：它释放的是 retired node 自己（回收任务对象），不是被 retire 的实际业务节点。

#### 2.2.4 `retired_list_new()`

在 [theories/code_retired_list.v](theories/code_retired_list.v#L49-L53)：

- 分配 rSet（1 格），把 head 设为 NULL

#### 2.2.5 `retired_list_push(rSet, rNode)`：Treiber push

在 [theories/code_retired_list.v](theories/code_retired_list.v#L55-L62)：

逻辑上是经典无锁栈 push：

1. 读 head
2. 让 `rNode.next = head`
3. CAS(head, oldHead, rNode)
4. CAS 失败就重试

#### 2.2.6 `retired_list_pop_all(rSet)`：一次性摘走整条链

在 [theories/code_retired_list.v](theories/code_retired_list.v#L64-L65)：

- `Xchg (rSet +ₗ #rSetHead) #NULL`

直觉：

- 原子地把 head 设成 NULL
- 返回旧 head（即整条 retired 链表）

这一步对回收线程很友好：

- 回收线程拿到一条“离线链表”，可以顺序遍历处理
- 其他线程仍然可以继续 push 新的 retired 节点到空链表里

---

## 3. `code_slot_bag_oloc.v` 完全解析：hazard slots 的池与快照

源码： [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v)

这个模块做两件事：

- 管理大量可复用 slot
- 支持 snapshot（把当前所有活跃 slot 的 value 收集起来）

### 3.1 辅助结构：`seq_bag_*`（顺序 bag，用链表实现）

#### 3.1.1 布局

在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L5-L12)：

- `seq`（长度 1）：只有 head
- `seqNode`（长度 2）：next + value

它只是为了给 snapshot 存结果（hazards 列表）。

#### 3.1.2 `seq_bag_contains`

`seq_bag_contains` + loop 在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L25-L38)。

它做线性扫描：

- 从 head 开始遍历
- 看每个节点的 value 是否等于目标 ptr

回收线程用它判断“某个 retired ptr 是否正在被保护”。

### 3.2 Slot：真正的 hazard slot

#### 3.2.1 布局

在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L41-L45)：

- `slotSize := 3`
- 字段：
  - `slotNext := 0`
  - `slotActive := 1`（bool，是否活跃/被某个 shield 占用）
  - `slotValue := 2`（当前保护的指针，NULL 表示不保护）

#### 3.2.2 `slot_drop` 为什么不 free？

`slot_drop` 在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L62-L64) 只是把 `active` 写成 false。

直觉：

- slot 是长期存在的公共资源
- shield 释放时不销毁 slot，而是把 slot 标记为可复用
- 下次新的 shield 可以重新 acquire 同一个 slot

这就是“slot 池”的意义。

### 3.3 SlotBag：slot 的无锁链表池

#### 3.3.1 布局

在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L67-L69)：

- `slotBagSize := 1`
- `slotBagHead := 0`

head 指向 slot 链表。

#### 3.3.2 `slot_bag_acquire_slot`：拿一个活跃 slot（优先复用，不行就新建）

在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L93-L109)。

步骤：

1. 先尝试在链表里找 inactive slot（`active=false`）并用 CAS 抢占：
   - `CAS(slot.active, false, true)`
2. 如果找到了，直接返回它
3. 如果找不到，创建一个新 slot，然后把它 push 到 slotBag head（CAS 循环）

#### 3.3.3 `slot_bag_snapshot`：把所有活跃 slot 的 value 收集成一个 seq_bag

在 [theories/code_slot_bag_oloc.v](theories/code_slot_bag_oloc.v#L111-L134)。

它遍历 slot 链表：

- 如果 `slotActive` 为真：
  - 读出 `slotValue`
  - 把 value 加进 snapshot bag
- 否则跳过

最终得到一个 `snapshot`（顺序 bag），里面装着当前所有活跃 slot 的 value。

注意：这里没有“去重”，也不关心顺序。

回收线程只需要回答一个问题：

> 某个 ptr 是否出现在任何活跃 slot 的 value 里？

所以 seq_bag 就够用了。

---

## 4. `code_hazptr.v` 完全解析：domain、shield、protect、reclaim

源码： [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v)

文件顶部注释说它实现了一个“最小化的 Folly Hazptr.h”。

### 4.1 运行时对象与内存布局（先把结构体画出来）

#### 4.1.1 HazardDomain `dom`（长度 2）

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L17-L23)：

- `domSize := 2`
- `domHBag := 0`：hazard slot bag
- `domRSet := 1`：retired set

所以你可以把 `dom` 画成：

- `dom[0] = hBag : slotBag*`
- `dom[1] = rSet : retiredList*`

#### 4.1.2 Shield `shield`（长度 1）

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L25-L29)：

- `shieldSize := 1`
- `shieldSlot := 0`

shield 只有一个字段：保存一个 slot 指针。

### 4.2 域 API：new / retire / do_reclamation

#### 4.2.1 `hazard_domain_new()`：创建并初始化域

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L31-L36)：

1. `dom := AllocN #domSize #0`
2. `dom[0] <- slot_bag_new()`
3. `dom[1] <- retired_list_new()`
4. 返回 dom

直觉：

> 这一步搭好了 HP 的两大核心容器：hazards（所有保护槽）和 retired（待回收集合）。

#### 4.2.2 `hazard_domain_retire(dom, ptr, size)`：把节点加入 retired set

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L61-L67)：

1. `rSet := !(dom[1])`
2. `rNode := retired_node_new(ptr, size, #0)`  （HP 不用 epoch，填 0）
3. `retired_list_push(rSet, rNode)`

直觉：

> “我不再把这个节点放在数据结构里了，但还不能立刻 free；先登记到 retired set，等回收线程检查 hazards 后再决定是否 free。”

#### 4.2.3 `hazard_domain_do_reclamation(dom)`：做一轮回收

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L52-L59)。

它的结构很关键，建议你按 1→4 的顺序记住：

1) 取出 retired set：`rSet := !(dom[1])`

2) 摘走全部 retired 链：`rNode := retired_list_pop_all(rSet)`

- 这是一个“批处理入口”：回收线程拿到一条离线链表。

3) snapshot hazards：

- `hBag := !(dom[0])`
- `hazards := slot_bag_snapshot(hBag)`

这就是论文里说的“扫描所有保护槽”。

4) 遍历 retired 链，逐个决定：free 还是放回 rSet

- 调用 `hazard_domain_do_reclamation_loop(rSet, rNode, hazards)`

> 这一轮回收的结果：
> - 没人保护的 retired 节点被 free
> - 仍被保护的 retired 节点被重新 push 回 rSet，留待下次回收

#### 4.2.4 `hazard_domain_do_reclamation_loop`：逐个处理 retired node

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L38-L50)。

伪代码直译：

- 如果 `rNode == NULL`：结束
- 否则：
  1. `ptr := retired_node_ptr(rNode)`
  2. `next := retired_node_next(rNode)`
  3. 如果 `seq_bag_contains(hazards, ptr)`：
     - 把 `rNode` 重新 push 回 rSet（说明仍有人保护它）
     - 不 free
     否则：
     - `size := retired_node_size(rNode)`
     - `Free size ptr`
     - `retired_node_drop(rNode)`（释放回收任务对象本身）
  4. 递归处理 `next`

为什么要“放回 rSet”？

- 因为这轮回收时它还被保护，不能 free
- 但未来保护解除后，它就可以被回收

这就是 HP 的核心同步点：

> reclaim 只 free 那些“不在任何 hazard slot 中”的 retired ptr。

### 4.3 Shield API：new / set / protect / unset / drop

#### 4.3.1 `shield_new(dom)`：为线程创建一个 shield（拿到一个 slot）

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L72-L79)：

1. `bag := !(dom[0])`
2. `slot := slot_bag_acquire_slot(bag)`
3. `shield := AllocN #shieldSize #0`
4. `shield[0] <- slot`
5. 返回 shield

直觉：

> 线程创建 shield 时，会从 domain 的 slot 池中“占用一个 slot”。这个 slot 就是线程对外发布 hazard pointer 的地方。

#### 4.3.2 `shield_set(shield, ptr)`：把 ptr 写进 slot（发布保护值）

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L81-L85)：

- 读出 slot
- `slot_set(slot, ptr)`

注意：这里如果 `ptr` 是 `#NULL`，就相当于“不保护任何东西”。

#### 4.3.3 `shield_unset(shield)`：撤销保护

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L99-L103)：

- 读出 slot
- `slot_unset(slot)`（把 slotValue 写成 NULL）

这对应论文里的 `unprotect`。

#### 4.3.4 `shield_drop(shield)`：释放 shield（把 slot 归还给池）

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L105-L111)：

它做了三件事：

1. `slot_unset`：先清空保护值
2. `slot_drop`：把 active 设为 false（表示 slot 现在可复用）
3. `Free #shieldSize shield`：释放 shield 自己那 1 格内存

注意：它不会 free slot（slot 是池化的公共资源）。

#### 4.3.5 `shield_protect(shield, atomic)`：HP 的经典 protect（循环直到稳定）

这是整个 HP 实现最核心的一段。

在 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v#L87-L97)。

先看结构：

- `shield_protect`：先读一次 `ptr := !atomic`，再调用 loop
- `shield_protect_loop`：
  1) `shield_set(shield, ptr)`（发布 hazard）
  2) 再读一次 `ptr' := !atomic`
  3) 如果 `ptr = ptr'`：返回 ptr
  4) 否则：用新的 ptr' 重试

为什么要这样做？（这就是 HP 的关键同步技巧）

- 你担心的风险是：
  - 你读到一个指针 `ptr`，准备解引用它
  - 但在你发布 hazard 之前，别的线程可能把它从数据结构里摘掉并 retire，甚至回收
  - 这样你就可能 use-after-free

所以 protect 必须保证：

> “当我最终返回某个 ptr 时，我已经把它写进 hazard slot，并且这个 ptr 在 publish 前后保持一致。”

publish（写 hazard）+ reread（再读 atomic）这两步配合起来，让你能推理出：

- 如果指针在期间发生改变，你就重试，不会返回那个不稳定的值
- 如果它稳定，你返回时 hazard 已经发布，回收线程扫描 hazards 时会看到它，从而不会 free

这就是论文里那句核心话：

> protect() 通过把指针写进保护槽，阻止回收线程释放该指针。

（你可以对照 [2023-oopsla-reclamation.pdf](2023-oopsla-reclamation.pdf) 引言对 hazard pointers 的描述。）

---

## 5. 论文 ↔ 代码 ↔ 规范：如何对齐（解决“对不上”问题）

### 5.1 最权威的导航：README 已经给了图号

见 [README.md](README.md#L68-L71)：

- 实现（Fig. 2）：[theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v)
- 规范（Fig. 5/10 + Appendix A）：[theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v)

### 5.2 protect/unprotect/retire/reclaim 的四件套对应

- protect：`shield_protect`
- unprotect：`shield_unset`
- retire：`hazard_domain_retire`
- reclaim：`hazard_domain_do_reclamation`

### 5.3 为什么规范里出现 `Managed/Shield/IsHazardDomain`，但代码里看不到？

因为它们是抽象谓词（逻辑接口），实现细节被隐藏。

你在代码里看到的是：

- slot 链表
- retired 链表
- CAS/Xchg

你在规范里看到的是：

- `Managed`（“这块内存处于域管理中”）
- `Shield Validated`（“我当前正在保护并验证过这块内存”）
- `IsHazardDomain`（“这个 dom 是合法的域对象”）

它们之间的桥梁是：

- [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v) 证明了：
  - `code_hazptr.v` 的这些函数满足 `spec_hazptr.v` 的这些规格

也就是说：

> 规范是合同，代码是实现，proof 是“实现满足合同”的证明。

---

## 6. 你应该能做的自测题（强烈建议写出来）

### 自测 1：手工执行一次 `shield_protect_loop`

设 `atomic` 最开始是 `p1`，你第一次读到 `p1`。

- 情况 A：期间没有并发修改
  - 你会写 hazard=p1，再读还是 p1，于是返回 p1

- 情况 B：期间被别人改成 `p2`
  - 你写 hazard=p1，再读得到 p2（不相等），于是重试并最终返回 p2（同时 hazard 也会改写）

请你把两种情况按代码每行写出“此时 slotValue 是什么”。

### 自测 2：解释 `pop_all + snapshot` 的顺序为什么合理

在 reclaim 中：

1. 先 `retired_list_pop_all`
2. 再 `slot_bag_snapshot`

为什么不反过来？

提示：想想“新的 retired 进来”与“hazard 正在变化”对安全性的影响。

（结论：顺序影响性能与证明结构，但安全性关键在于“free 之前要检查 hazards”；这份实现选择了批处理 retired，再快照 hazards 的结构。）

### 自测 3：slot 为什么要有 `active` 字段？

为什么不直接让 slot 一直在链表里、只用 slotValue=NULL 表示空？

提示：想想“shield_drop 后 slot 是否还能被别人复用”，以及 snapshot 是否应该扫描已废弃 slot。

---

## 7. 下一步建议：把实现和规范对照起来（学习最有成就感）

如果你已经能读懂本文件，下一步建议：

1. 打开 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v)
2. 找到 `shield_protect_spec'` 和 `hazard_domain_do_reclamation_spec'`
3. 用自然语言写出：它们分别对应本文件哪段实现逻辑

如果你们希望我继续补一份“逐条对照表”（把实现中的关键步骤对应到 spec 的前置/后置资源变化），我也可以在下一轮写出来。
