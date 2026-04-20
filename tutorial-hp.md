# tutorial-hp：Hazard Pointers（HP）规范“从零到能用”的完全解析

面向对象：**完全没有形式化验证基础**、只学过一点离散数学/数理逻辑的同学。

你们已经能把项目编译起来，但卡在两件事上：

1. `lang` 看不懂（程序长什么样、`#()`、`!`、`+ₗ`、`CAS` 等到底是什么）。
2. HP 的“规范定义”看不懂（`{{{ P }}} e {{{ x, RET v; Q }}}`、`∗`、`-∗`、`={E}=∗`、`<<{…}>>` 等记号太多）。

这份讲义的目标是：

- 让你**不需要懂 Coq 证明脚本**，也能读懂 HP 的规范（spec），并能用规范去理解“客户端代码”如何安全地访问/回收内存。
- 让你知道**每条规范在说什么**、**为什么需要那样的前置条件**、**它保证了什么**、以及**典型使用模式**。

> 重要提醒：我们把“形式化的句子”翻译成“你熟悉的并发/指针直觉”。细节（掩码/不变式/原子三元组的形式定义）先不纠结，先把**读懂**作为第一目标。

---

## 0. 你需要先记住的三件事（最小心智模型）

### 0.1 这不是 C/Java：这是一个“玩具语言”

仓库里有一个类似 Iris `heap_lang` 的小语言（在 `theories/lang/` 里）。它不是你要写的代码，而是用来**建模程序**并在其上证明规范。

- 你可以把它当成：
  - 有堆（heap）、有指针、有 CAS，有并发 `Fork`。
  - 表达式的写法像 Coq 版的 ML。

### 0.2 规范不是“函数注释”，而是“可组合的安全合同”

在 Iris 里，规范通常像：

```coq
{{{ P }}}  e  @ E  {{{ x, RET v; Q }}}.
```

读法：

- 只要你在运行 `e` 之前满足资源条件 `P`（比如“我拥有某块内存”“我持有一个 token”），
- 那么 `e` 跑完返回 `v` 后，你会得到 `Q`（比如“我仍然拥有那块内存”“我得到新的 token”）。

### 0.3 HP 的核心承诺：**“被保护的指针不会被回收”**

Hazard Pointers 的直觉是：

- 线程先把它要用的指针写到一个“公开的 hazard slot”（这里叫 `Shield`）。
- 回收线程在真正释放内存前会检查：
  - **有没有任何线程的 shield 正在保护这个指针？**
- 如果有人在保护，就不能释放。

形式化世界里，这个承诺被拆成一组抽象谓词（`Managed`、`Shield`、`IsHazardDomain`）和它们的规范。

---

## 1. 先把 `lang` 看懂到“够用”（只学这 10 个记号）

你不需要读完整个 `theories/lang/lang.v`。你只要能看懂规范里出现的这些“程序片段”就够了。

### 1.1 值与字面量：`#()`、`#d`、`#p`

在 `theories/lang/notation.v` 里：

- `#()`：unit（类似 C 里的 `void` 返回、或 `()`）。
- `#d`：把一个 Coq 里的数据（整数/布尔/位置等）嵌进语言的字面量。
- `#p`：这里 `p` 往往是一个 `blk`（块地址），通过 coercion 自动当成“指针起点”。

### 1.2 地址：`blk` 与 `loc`，以及 `p +ₗ o`

在 `theories/lang/locations.v`：

- `blk`：一块内存的“块标识”（你可以类比 `malloc` 返回的块地址）。
- `loc = blk * Z`：块 + 偏移。
- `p +ₗ o`：在同一块内做偏移（`o` 是整数或 `nat`）。

> 直觉：`blk` 对应“数组/结构体的基址”，`loc` 对应“字段地址”。

### 1.3 读写堆：`!e` 与 `e1 <- e2`

- `!e`：读内存（load）。
- `e1 <- e2`：写内存（store）。

规范里经常出现 `!#(p +ₗ o)`：从块 `p` 的第 `o` 个单元读值。

### 1.4 CAS：`CmpXchg` 与 `CAS`

- `CmpXchg` 返回一对 `(旧值, 是否成功)`。
- `CAS l e1 e2` 是一个派生记号：只取成功标志（类似很多语言里 `bool CAS(ptr, expected, desired)`）。

### 1.5 “可空指针”：`option blk` 与 `oblk_to_lit`

规范里经常用 `option blk` 表示“可能为空的块指针”。

- `None`：空指针
- `Some p`：指向块 `p`

`oblk_to_lit` 是把 `option blk` 编码成语言里的字面量（例如把 `None` 也变成一个可放进内存的值）。

你会看到：

```coq
a ↦{dq} #(oblk_to_lit pa)
```

读法：地址 `a` 里存着一个“可能为空的块指针” `pa`。

---

## 2. Iris/分离逻辑记号速成（只学会读，不要求会证明）

规范里最常见的“逻辑积木”如下：

### 2.1 资源断言 `iProp`：把它当成“你手里拿着的权限/资源”

在 Iris 里，断言不只是 True/False，还能表达“我拥有一块内存”“我有一个 token”。

### 2.2 `P ∗ Q`：分离合取（资源能拆开）

- `P ∗ Q` 读作：“我同时拥有 `P` 和 `Q`，并且它们的资源**不冲突**。”
- 直觉上像：我同时拥有两把钥匙。

### 2.3 `P -∗ Q`：分离蕴含（给你 P，你就能得到 Q）

- `P -∗ Q` 读作：“如果你把 `P` 给我，我就能给你 `Q`。”
- 直觉上像“函数类型”或“可消费的承诺”。

### 2.4 `⌜φ⌝`：把普通数学命题塞进资源逻辑

- `⌜length lv = size_i⌝` 就是普通等式，只是被包装进 Iris 断言里。

### 2.5 `▷ P`：稍后再成立（“下一步”/“稍后”）

- 你可以粗略理解为：`P` 不是现在立刻能用，而是在程序往前走一步/或在不变式里才能用。
- 在并发里它常用于避免逻辑悖论。

### 2.6 `={E}=∗`：带掩码的更新（把它当成“在允许的规则下改变资源状态”）

- `P ={E}=∗ Q`：在允许的掩码 `E` 下，你可以把资源状态从 `P` 变成 `Q`。
- 初学阶段：你只要把它读成“这是一个合法的状态变化”。

> 掩码 `E`、`↑(mgmtN N)` 这些集合细节先不深究：它们在严谨上控制“哪些不变式允许被打开”。

---

## 3. HP 规范接口：三类抽象谓词（先把名字背下来）

HP 的规范在 `theories/hazptr/spec_hazptr.v`。

它不直接告诉你“实现里有数组/链表”，而是给一组**抽象谓词**，相当于接口：

### 3.1 `IsHazardDomain γd d`

- `d`：域对象（domain）在堆里的位置（可以理解成某个结构体指针）。
- `γd`：域的“幽灵名字”（ghost name），用来在逻辑里区分不同域。
- `IsHazardDomain γd d` 读作：`d` 真的是一个 HP 域，并且你可以用它的操作。

它通常是 **Persistent** 的：意思是它像“事实”，不会被消耗掉。

### 3.2 `Managed γd p γ_p size R`

- `p : blk`：被域管理的一块内存（块）。
- `size : nat`：这块内存的大小（多少个单元）。
- `R`：这块内存携带的“客户端资源/不变式”（你可以理解成“这块内存代表一个节点，节点满足某种结构性质”）。
- `γ_p`：与该块相关的幽灵名字（比如节点的逻辑标识）。

`Managed` 的直觉：

> 这块内存仍然属于 SMR 体系管理，不能被随便释放；并且它和客户端约定的资源 `R` 绑定。

### 3.3 `Shield γd s st`

- `s : loc`：shield 对象的位置（类似线程本地/域内分配的一个 slot）。
- `st`：shield 当前逻辑状态（见下一节）。

`Shield` 的直觉：

> “我手里有一个 shield，并且它现在保护着什么/不保护什么”。

---

## 4. `shield_state`：三态自动机（HP 规范真正的主角）

规范里定义：

- `Deactivated`：shield 现在不保护任何指针。
- `NotValidated p`：shield 里放了候选指针 `p`，但还没有证明它“可达/合法”，所以还不能用来安全访问。
- `Validated p γ_p R size`：已经验证 `p` 对应一个 `Managed` 块，并且 shield 现在**保护**该块；此时可以安全地“进入”这块内存去读写。

你可以把它画成状态机：

- `Deactivated` --(set Some p)--> `NotValidated p`
- `NotValidated p` --(validate)--> `Validated p ...`
- `Validated ...` --(unset)--> `Deactivated`
- 还有一个更“自动”的操作：`protect` 会读指针并在成功时直接给你 `Validated`。

---

## 5. 逐条拆解 HP 规范（你应该能把每条翻译成自然语言）

下面按 `spec_hazptr.v` 出现顺序解释。你阅读源码时可以对照这些解释。

### 5.1 `hazard_domain_new_spec`：创建域

规范原型（简化读法）：

- 前置：`True`（啥都不需要）
- 调用：`hazard_domain_new #()`
- 后置：返回 `d`，并给你 `IsHazardDomain γd d`

直觉：

> 创建一个 HP 域对象，之后所有注册/回收/保护都在这个域里发生。

### 5.2 `hazard_domain_register`：把一块内存交给域管理

规范大意：

- 你需要：
  - 域是合法的：`IsHazardDomain γd d`
  - 你真正拥有这块内存：`p ↦∗ lv`
  - 你拥有“可释放”权：`† p … (length lv)`
  - 你还要提供客户端资源 `R p lv γ_p`
- 结果：域给你一个 `Managed γd p γ_p (length lv) R`

把它翻译成“现实世界话术”：

> 你把一块 heap 内存（数组 `lv`）以及它的释放权交给域，域记录下来并开始管理它；你从此不再直接拿着 `p ↦∗ lv` 这种裸所有权，而是拿着 `Managed` 这种“被 SMR 管理的所有权”。

为什么需要 `† p … n`？

- `† p … n` 是“这块内存将来允许被 free”的能力（free token）。
- SMR 最终要回收内存，所以必须把释放权也交给域。

> 小结：`register` 是把“裸指针 + 裸内存所有权”升级成“受 SMR 保护的 Managed 资源”。

### 5.3 `shield_new_spec`：创建一个 shield

- 前置：域是合法的
- 后置：给你一个 `Shield γd s Deactivated`

直觉：

> shield 像“线程的 hazard slot”。你拿到它之后，可以用它来保护你将要访问的指针。

### 5.4 `shield_set_spec`：手动往 shield 里写一个候选指针

- 输入是一个“可能为空的块指针” `p : option blk`。
- 结果：
  - 如果 `p = None`：shield 变成 `Deactivated`
  - 如果 `p = Some p0`：shield 变成 `NotValidated p0`

直觉：

> 只是把指针写进 hazard slot，还没保证它安全。

### 5.5 `shield_validate`：把 NotValidated 变成 Validated

规范大意：

- 你需要同时拥有：
  - `Managed γd p γ_p size R`
  - `Shield γd s (NotValidated p)`
- 你得到：
  - `Managed ...`（还给你）
  - `Shield γd s (Validated p γ_p R size)`

直觉：

> 你证明了：shield 里那个候选指针 `p` 确实对应域管理的一块内存（而不是野指针）。完成验证后，shield 进入“真正保护”状态。

### 5.6 `shield_protect_spec`：最关键的一条（原子保护）

这是同学最容易卡住的地方，因为它用了逻辑原子三元组（LAT）记号：

```coq
<<{ ∀∀ (pa : option blk) γ_p size_i R,
    a ↦{dq} #(oblk_to_lit pa) ∗
    if pa is Some p then ▷ Managed γd p γ_p size_i R else True }>>
  shield_protect #s #a @ E,∅,↑(mgmtN N)
<<{ a ↦{dq} #(oblk_to_lit pa) ∗
    if pa is Some p then Managed ... ∗ Shield ... (Validated ...)
    else Shield ... Deactivated |
    RET #(oblk_to_lit pa) }>>.
```

先别怕，我们把它拆成“你熟悉的原子操作合同”。

#### 5.6.1 这条规格在说什么？

`shield_protect(s, a)` 做的事直觉上是：

1. 从地址 `a` 里读出一个（可能为空的）指针 `pa`。
2. 如果 `pa = None`：那没啥可保护的，把 shield 关掉（`Deactivated`），返回空。
3. 如果 `pa = Some p`：尝试把 `p` 变成“已保护 + 可安全访问”的状态，返回 `p`。

#### 5.6.2 为什么要用 `<<{…}>>`（逻辑原子三元组）？

因为这是并发场景：

- 别的线程可能同时在改 `a` 的值，或在 retire/reclaim。
- 我们需要表达：**尽管并发存在，这个操作在某个瞬间可以看作“原子地”发生**。

LAT 的好处是：它让你在证明客户端时，可以像写线性化点那样推理。

你可以把 `<<{ pre }>> e <<{ post }>>` 当成：

> “在某个原子瞬间，`e` 从 `pre` 变到 `post`，并返回值。”

#### 5.6.3 `∀∀ pa ...` 是什么意思？

这不是“你随便挑一个 `pa`”，而是：

> 线性化点那一刻，从 `a` 里读出来的到底是 `None` 还是 `Some p`，由并发环境决定。

所以规格用 `∀∀ pa` 表示：

- 这次原子读取到的值是某个 `pa`；
- 规格要对任何可能的 `pa` 都成立。

#### 5.6.4 前置条件（原子瞬间你必须有什么）

原子前置里有两部分：

1) `a ↦{dq} #(oblk_to_lit pa)`

- 你对内存单元 `a` 有读权限（`dq` 可能是部分权限）。
- 里面存着 `pa`。

2) 如果 `pa = Some p`，还要有 `▷ Managed γd p ... R`

直觉：

- 如果读到的是一个真实指针 `p`，那它必须是域管理下的节点。
- `▷`（later）是技术细节，初学可读作“在不变式/原子瞬间里可用”。

#### 5.6.5 后置条件（原子瞬间你保证得到什么）

后置同样分情况：

- 总是把 `a ↦{dq} ...` 还给你（读权限不丢）。
- 若 `pa = Some p`：
  - 你得到 `Managed γd p ... R`（说明 p 仍然是管理中的）
  - 你得到 `Shield γd s (Validated p ...)`（关键：shield 现在保护住它了）
- 若 `pa = None`：
  - 你得到 `Shield γd s Deactivated`

同时它返回值就是读出来的 `pa`（编码成字面量）。

#### 5.6.6 客户端应该怎么用 `shield_protect`？

典型模式（伪代码）：

```text
pa = shield_protect(s, &a)
if pa == None:
  return empty
else:
  // 此时 s 已经 Validated(pa)
  // 接下来用 shield_acc 进入并读写节点
  ...
```

关键心理：

> 只要你拿着 `Validated` 的 shield，你就能安全地访问那块内存；回收线程不会在你访问时把它 free 掉。

### 5.7 `shield_acc`：进入“被保护的内存”读写（带退出条件）

这条规格看起来像：

- 需要：`Shield ... (Validated p ...)`
- 得到：存在一个列表 `lv`（块内容），以及：
  - `p ↦∗ lv`：你现在拥有这块内存内容
  - `▷ R p lv γ_p`：客户端资源也交给你用
  - 还有一个“关闭函数”（continuation）：要求你把内存放回去，并且长度不变

直觉：

> `shield_acc` 让你在逻辑上“进入”节点内部。进入后你可以读/写字段；离开时必须把更新后的内存和资源放回去。

它为什么要强制 `length lv` 不变？

- 因为块大小 `size_i` 是注册时确定的。
- 你可以改字段值，但不能把块“变长/变短”。

> 这非常像：你进入临界区拿到了结构体的可变引用，但结构体的大小是固定的。

### 5.8 `managed_acc`：即使没有 shield，也能进入 Managed 内存（但注意并发协议）

`managed_acc` 类似 `shield_acc`，只是前置是 `Managed ...`。

初学阶段你可以理解为：

> 这给证明者更多工具；但对客户端来说，通常你会通过 `shield_protect` + `shield_acc` 来安全访问。

### 5.9 `managed_exclusive`：同一块内存不可能同时被“重复管理”

这条是逻辑健全性：

- `Managed γd p ...` 不能出现两份“不同参数”的副本。
- 否则会导致资源重复使用（类似 double-free 的逻辑版本）。

### 5.10 `shield_managed_agree`：shield 记住的幽灵名必须和 managed 一致

如果：

- `Shield ... (Validated p γ_p1 ...)`
- `Managed ... p γ_p2 ...`

那么规格保证：`γ_p1 = γ_p2`。

直觉：

> shield 保护的是“这个具体节点”，不会把 A 节点的保护当成 B 节点。

### 5.11 `shield_unset_spec`：取消保护

- 前置：你有某种 `Shield ... s_st`
- 后置：你得到 `Shield ... Deactivated`

直觉：

> 用完节点后，把 hazard slot 清空。

### 5.12 `shield_drop_spec`：销毁 shield

- 前置：你有 shield
- 后置：`True`（shield 资源被消耗掉）

直觉：

> 类似释放线程本地资源。

### 5.13 `hazard_domain_retire_spec`：把节点标记为“待回收”

- 前置：你必须持有 `Managed γd p ...`
- 后置：`True`（说明你把节点交给域去 retire 了）

直觉：

> 这一步相当于把节点从数据结构里摘出来后，交给 SMR 体系：未来某个时间点可能被 reclaim/free。

### 5.14 `hazard_domain_do_reclamation_spec`：触发一次回收尝试

- 前置：只要域合法
- 后置：`True`

直觉：

> 回收线程跑一轮扫描，把没有被任何 shield 保护的 retired 节点释放。

---

## 6. 把规范串成“你能写出来的使用流程”（HP 客户端模板）

下面是一个常见的“读指针 -> 保护 -> 访问 -> 取消保护”的模板（伪代码）：

```text
// 已知：a 是共享位置，里面存着 option blk
// 已知：有一个域 d 和一个 shield s

pa = shield_protect(s, &a)
if pa == None:
  shield_unset(s)        // 或者 protect 已经把它 Deactivated
  return None
else:
  // 现在 s 处于 Validated(pa)
  enter = shield_acc(s)  // 进入节点内存
  ... 读写字段/检查结构性质 ...
  exit(enter)            // 把资源和内存放回去
  shield_unset(s)
  return ...
```

这个模板对应的“安全直觉”是：

- **只有在 `Validated` 期间访问节点内存**。
- **访问结束及时 `unset`**。

---

## 7. 你现在应该能看懂的源码片段（阅读导航）

建议打开 `theories/hazptr/spec_hazptr.v`，按以下顺序读：

1. `shield_state`：先看三态（Deactivated/NotValidated/Validated）。
2. `hazard_domain_new_spec'`、`shield_new_spec'`：最简单的三元组。
3. `hazard_domain_register'`：看 `p ↦∗ lv` 与 `† p … n`。
4. `shield_set_spec'` + `shield_validate'`：看状态机怎么走。
5. `shield_protect_spec'`：对照本讲义第 5.6 节慢慢读。
6. `shield_acc'`：看“进入/退出”模式。

如果你读到 `@ E`、`↑(mgmtN N)`、`ptrN N p`：

- 初学阶段可以把它们当作“某种必须满足的并发协议标签”。
- 你真正需要用到它们的时候，往往是在证明里（本课程第一阶段不要求）。

---

## 8. 练习（确保你真的读懂了）

### 练习 1：把规格翻译成中文

请你用自己的话分别翻译：

- `shield_set_spec'`
- `shield_validate'`
- `hazard_domain_retire_spec'`

要求：写清楚“需要什么资源”“得到什么资源”“shield 状态怎么变”。

### 练习 2：画出 shield 状态机

画出 `Deactivated` / `NotValidated p` / `Validated p ...` 之间的迁移，标出触发函数：

- `shield_new`
- `shield_set`
- `shield_validate`
- `shield_protect`
- `shield_unset`
- `shield_drop`

### 练习 3：解释 `shield_acc` 为什么要“归还”

`shield_acc` 的后置里为什么有一个“把 `p ↦∗ lv'` 放回去”的要求？

提示：想想你如果不归还，会发生什么；以及并发下为什么必须把资源放回不变式。

### 练习 4（进阶）：`shield_protect` 的两种分支

当 `a` 里是 `None` 时，为什么规格只给你 `Shield ... Deactivated`，而不是 `Validated`？

当 `a` 里是 `Some p` 时，为什么规格除了给你 `Validated`，还要把 `Managed` 也给你？

---

## 9. 你接下来可能会问的问题（先给一句话答案）

- **Q：`Managed` 到底是什么“资源”？**
  - A：它是一个抽象断言，背后绑定了“这块内存还没被 free、回收协议在运行、客户端资源 R 仍然成立”等信息。

- **Q：为什么 `shield_protect` 要用 LAT，而不是普通 Hoare triple？**
  - A：因为它要在并发环境里提供“看起来像原子”的推理接口；LAT 允许你用线性化点的方式写客户端推理。

- **Q：`E`、`↑(mgmtN N)`、`ptrN N p` 到底是什么？**
  - A：它们是“允许打开哪些不变式”的控制参数；第一阶段先当作协议标签，不影响你理解 HP 的主流程。

---

## 10. 下一讲建议（如果你们愿意继续学）

如果这份讲义你能顺利读完，下一步最适合学的是：

1. 用 `spec_stack.v` / `spec_queue.v` 看一个数据结构规范如何“调用 HP 规范”。
2. 选一个最短的 proof（例如某个 helper lemma），感受“规范怎么被用来证明”。

如果你希望我继续写下一份讲义，请告诉我：你们这学期要验证的是“栈/队列/有序集合”中的哪一个，我会按同样的零基础风格，把它的 spec 也拆开讲。
