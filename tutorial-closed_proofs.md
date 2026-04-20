# tutorial-closed_proofs：closed_proofs.v 详细解析讲义（面向新手）

> 目标：让学生读懂 [theories/hazptr/closed_proofs.v](theories/hazptr/closed_proofs.v) 的“工程作用”——它不是算法实现，而是把“规格 + 代码 + 证明”封装成可复用的模块，供 [theories/hazptr/client.v](theories/hazptr/client.v) 等直接使用。

你可以把它当成一个“把证明结论导出成库接口”的文件：

- 之前：每个数据结构证明都要显式传一堆参数（namespace、HP 实现 record、ghost functors…）
- 现在：`closed_proofs.v` 把这些都**封装成 record 值**（例如 `hazard_pointer_impl Σ`、`treiber_impl Σ`），客户端只需要 `Require Import` 后就能用。

---

## 0. closed_proofs.v 在整个 hazptr 目录里的位置

hazptr 目录的常规三层：
- `spec_*.v`：接口与规格
- `code_*.v`：实现代码（toy language 的 `val`）
- `proof_*.v`：证明实现满足规格

而 `closed_proofs.v` 是第四层：

> **把 spec/code/proof “闭合（close）”成一个可以直接被 client 使用的实现包（implementation package）**。

它就像在常规编程语言里做依赖注入/模块打包：
- 你实现了一堆函数（code）
- 你证明了一堆性质（proof）
- 最后你把它们塞进一个 record，作为“已经验证过的库”输出

---

## 1. 开头的 import：为什么这么多 `Require Export`？

文件开头分两段：

### 1.1 HP 本体与内部 DS 的证明
- `proof_retired_list`、`proof_slot_bag_oloc`：HP 依赖的两个内部组件的证明
- `spec_hazptr code_hazptr proof_hazptr`：HP 的 spec、实现、证明

这保证 closed_proofs 里能组装出“完整的 HP 实现 record”。

### 1.2 “HP 作为底座”的客户端数据结构们
你会看到大量：

- `From smr.hazptr Require Export spec_counter code_counter proof_counter.`
- `... spec_stack code_treiber proof_treiber ...`
- `... spec_queue code_ms proof_ms ...`

这里使用 `Require Export` 的意义是：

> 任何文件只要 `Require Import smr.hazptr.closed_proofs`，就自动拥有这些模块的导出内容。

这对写 client 很方便：一个 import 即可使用“已封装好的 verified 模块集合”。

---

## 2. namespace 常量：hazptrN / treiberN / ... 是什么？

`hazptrN := nroot .@ "hazptr"` 这类定义是 Iris 中非常常见的工程习惯：
- 给每个组件一个固定的 namespace
- 组件内部开 invariant/ghost 状态时，会把名称挂到这个 namespace 下

**直觉**：它们类似“模块级全局名字空间”，避免不同组件的 invariants/ghost 名字打架。

同一个文件里定义了一堆：
- `hazptrN`：HP 的 namespace
- `treiberN`：Treiber stack 的 namespace
- `msqueueN`：MS queue 的 namespace
- ……

---

## 3. `hazptrG` 与 `hazptrΣ`：这不是算法，是“需要哪些 ghost 资源”

### 3.1 `hazptrG Σ` typeclass 的作用

```coq
Class hazptrG Σ := HazPtrG {
  hazptr_reclamationG :: reclamationG Σ;
  hazptr_slot_bag :: slot_bag_olocG Σ;
}.
```

解释：
- 任何想使用 HP 证明结论的地方，都需要其 ghost 依赖已经在 `Σ` 环境中可用
- 这通常用 typeclass 约束表达：`{!hazptrG Σ}`

`hazptrG` 里组合了两个子依赖：
- `reclamationG Σ`：与回收逻辑相关的 ghost
- `slot_bag_olocG Σ`：slot-bag 组件需要的 ghost

### 3.2 `hazptrΣ : gFunctors` 的作用

```coq
Definition hazptrΣ : gFunctors := #[reclamationΣ; slot_bag_olocΣ].
```

解释：
- `gFunctors` 描述“本模块需要的 ghost functor 列表”
- 它配合 `subG` 实例：如果大的 `Σ` 里包含 `hazptrΣ`，就能自动得到 `hazptrG Σ`

也就是这段：

```coq
Global Instance subG_hazptrΣ {Σ} : subG hazptrΣ Σ → hazptrG Σ.
```

学生直觉：**这相当于“模块依赖声明 + 自动装配”。**

---

## 4. 核心封装：hazard_pointer_code_impl 与 hazard_pointer_impl

这部分是文件的灵魂。

### 4.1 `hazard_pointer_code_impl`：把实现函数塞进 record

```coq
Definition hazard_pointer_code_impl : hazard_pointer_code := {| ... |}.
```

这里的字段来自 [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v) 里定义的 `hazard_pointer_code` record（只包含“有哪些函数”的签名）。

而赋值用到的是 [theories/hazptr/code_hazptr.v](theories/hazptr/code_hazptr.v) 里的实际实现：
- `hazard_domain_new`
- `shield_protect`
- ...

**重要：这个 record 只装代码，不装证明。**

### 4.2 `hazard_pointer_impl Σ`：把“抽象谓词 + 证明”也塞进 spec record

```coq
Definition hazard_pointer_impl Σ `{!heapGS Σ, !hazptrG Σ}
  : spec_hazptr.hazard_pointer_spec Σ hazptrN := {| ... |}.
```

它返回的是 `hazard_pointer_spec Σ N` 这种 record（在 spec 文件里定义）：里面通常包含三类字段：

1) `hazard_pointer_spec_code`：刚才的 `hazard_pointer_code_impl`
2) 抽象谓词实现：`IsHazardDomain`、`Managed`、`Shield`
3) 每个 API 的 spec 证明：`hazard_domain_new_spec`、`shield_protect_spec`、...

这些证明来自 [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v) 中的 lemma。

**这一步完成后，你就得到一个“可直接使用的 verified HP 模块”。**

---

## 5. 对每个数据结构都重复同一种封装模式

以 counter 为例：

### 5.1 先封装代码 record

```coq
Definition counter_code_impl : counter_code := {|
  counter_new := counter_new;
  counter_inc := (counter_inc hazard_pointer_code_impl);
|}.
```

注意这里的 `counter_inc` 需要 HP 的代码（因为 counter 的 increment 里可能 retire/free 某些节点）。

### 5.2 再封装证明得到的 spec record

```coq
Definition counter_impl Σ `{!heapGS Σ, !counterG Σ, !hazptrG Σ}
  : counter_spec Σ counterN hazptrN ... (hazard_pointer_impl Σ) := {| ... |}.
```

这告诉你：
- counter 的规格证明是“以 HP 规格实现 `(hazard_pointer_impl Σ)` 为底座”完成的
- 也就是说 counter 不是一个独立组件；它是“建立在 HP 回收机制之上的 verified 数据结构”

同理：
- `treiber_impl`（Treiber stack）
- `ms_impl`（MS queue）
- `rdcss_impl`
- `cldeque_impl`
- `harris_op_impl`（有序集合/哈里斯链表操作）

学生只要掌握这个模板，就能读懂后面一大段重复代码。

---

## 6. 读 closed_proofs.v 的正确方式（建议）

### 6.1 把它当“模块目录/工厂”，别当“算法实现”
你不会在这里看到循环、CAS、指针操作；那些在 `code_*.v`。

你在这里会看到：
- record 组装（`{| field := ... |}`）
- typeclass 约束（`{!heapGS Σ, !hazptrG Σ, ...}`）
- namespace/不相交条件（`N ## hazptrN`）

### 6.2 课堂可讲的核心收获
- `hazard_pointer_code_impl`：实现函数集合
- `hazard_pointer_impl Σ`：实现函数 + 抽象谓词 + 证明 = **verified HP 库**
- 每个数据结构都有 `*_code_impl` 与 `*_impl Σ` 两个层次：
  - 前者给 client 跑代码
  - 后者给 client 用规格/证明

---

## 7. 它与 client.v 的关系

[theories/hazptr/client.v](theories/hazptr/client.v) 一开始就：

```coq
From smr.hazptr Require Import closed_proofs.
```

然后就能直接写：
- `hazptr_code := hazard_pointer_code_impl`
- `hazptr := hazard_pointer_impl Σ`
- 以及 treiber/ms/counter 等组件

这就是 closed_proofs 的价值：**把“拼装 verified 组件”这一步标准化，client 只负责业务逻辑与组合。**

---

## 8. 总结：一句话描述 closed_proofs.v

- 如果 `proof_hazptr.v` 是“证明工地”，`code_hazptr.v` 是“程序实现”，`spec_hazptr.v` 是“接口合同”，
- 那么 `closed_proofs.v` 就是“把合同 + 工程验收报告 + 成品程序装箱打包，并贴上可复用的 API 标签”。

下一步如果学生要更深入：建议把 `client.v` 的 `client1_spec` 作为练习，体会“如何只用封装后的 spec record 来证明客户端程序”。
