# tutorials-demo

> 面向对象：软件工程/计科/网安大四学生（有系统与体系结构基础、形式化零基础）
>
> 目标：从“能跑通项目”到“看懂项目验证了什么、为什么可信”。

---

## 0. 先给结论：这个项目到底在做什么？

这个仓库把 **SMR（Safe Memory Reclamation，安全内存回收）** 的两类代表算法做了机械化验证：

- Hazard Pointers（HP）
- Epoch-Based RCU（EBR/RCU）

并进一步验证了这些 SMR 机制支撑下的并发数据结构（栈、队列、集合、双端队列、RDCSS 等）在并发环境中的安全与抽象行为规范。

项目自述与论文出处见 [README.md](README.md#L1-L12)、[README.md](README.md#L68-L193)。

---

## 1. Rocq/Iris 基础：你需要先理解哪些语法语义？

> 这一节只讲“够用版”，不展开元理论证明。

### 1.1 Rocq（Coq）最小语法语义包

1. **命题即类型（Curry-Howard）**
   - `Lemma/Theorem` 是命题，`Proof ... Qed` 是构造证明项。
2. **依赖类型与记录**
   - 项目中大量使用 `Record` 封装规范接口（如 `hazard_pointer_spec`、`rcu_base_spec`）。
3. **策略式证明（tactic）**
   - 你会看到 `iIntros`, `iMod`, `iFrame`, `wp_apply` 等（Iris Proof Mode 扩展）。

仓库内的规范接口入口：
- HP 总规范记录：[theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L176)
- RCU base 总规范记录：[theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L198)
- RCU simple 总规范记录：[theories/ebr/spec_rcu_simple.v](theories/ebr/spec_rcu_simple.v#L139)
- RCU traversal 总规范记录：[theories/ebr/spec_rcu_traversal.v](theories/ebr/spec_rcu_traversal.v#L267)

### 1.2 Iris 最小语义包（本项目真正核心）

1. **分离逻辑资源断言**：`P ∗ Q` 表示资源可分割地同时持有。
2. **不变式 `inv N P`**：在命名空间 `N` 下维护长期成立约束。
3. **fancy update**：`|={E1,E2}=> P` 表示在 mask（可开不变式集合）变化下更新资源。
4. **WP（Weakest Precondition）**：程序语义验证主入口。
5. **逻辑原子规范（LAT）**：把并发操作抽象成“逻辑上一瞬原子化”的规范。

本仓库对 Iris `atomic_wp` 做了改造：允许非空 inner mask，以支持 SMR 内部不变式（见 [theories/program_logic/atomic.v](theories/program_logic/atomic.v#L12-L24)、[README.md](README.md#L228-L230)）。

### 1.3 本项目程序语义模型（“验证对象语言”）

项目不是直接验证 C/Rust 源码，而是在 Iris 的 toy language（基于 HeapLang + λRust 改造）上验证：

- 块地址 `blk` 与偏移 `loc = blk * Z`：[theories/lang/locations.v](theories/lang/locations.v#L8-L20)
- 支持 prophecy、CAS、FAA、Fork 等并发原语：[theories/lang/lang.v](theories/lang/lang.v#L109-L140)
- 明确解释了求值顺序、prophecy 语义：[theories/lang/lang.v](theories/lang/lang.v#L10-L54)

这就是你要理解的第一个关键抽象：**代码验证在形式化中间语言上完成，不是直接在操作系统内核代码上做字节级证明。**

---

## 2. 项目整体如何构建（Build + 组织方式）

### 2.1 依赖与版本

- README 推荐：Coq 8.19.0 + Iris 开发版本，见 [README.md](README.md#L13-L33)
- opam 包声明：`coq-iris = 4.3.0`，见 [smr-verification.opam](smr-verification.opam#L18)
- 构建命令入口：`make -jN`，见 [README.md](README.md#L32-L33)、[smr-verification.opam](smr-verification.opam#L21)

### 2.2 Makefile 构建链路

- `make all` -> 先生成 `Makefile.coq`，再编译全部 `.v`：见 [Makefile](Makefile#L4-L6)、[Makefile](Makefile#L26-L27)
- `make builddep` 自动从 `.opam` 生成 builddep 并安装：见 [Makefile](Makefile#L33-L49)
- 代码风格检查（coq-lint）：见 [Makefile.coq.local](Makefile.coq.local#L4-L13)

### 2.3 编译单元顺序（理解项目结构最重要证据）

`_CoqProject` 给出了从语言层、逻辑层、SMR 层到客户端层的完整编译序：见 [_CoqProject](_CoqProject#L1-L206)。

可按四层理解：

1. **语言层**：`theories/lang/*`（语义）
2. **逻辑层**：`theories/algebra/*`, `theories/logic/*`, `theories/base_logic/*`
3. **SMR 规范与实现证明层**：`theories/hazptr/*`, `theories/ebr/*`
4. **应用层（并发数据结构 + client adequacy）**

---

## 3. 最终验证了什么？哪些性质？对应哪些定理？

## 3.1 验证对象范围

### A) Hazard Pointer 机制正确性

核心规范条目（语义层定义）：

- 域创建：`hazard_domain_new_spec'` [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L45)
- 注册受管对象：`hazard_domain_register'` [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L52)
- 保护流程核心：`shield_protect_spec'` [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L86)
- 退休与回收调用安全：`hazard_domain_retire_spec'` / `hazard_domain_do_reclamation_spec'` [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L147-L155)

对应实现证明（这些引理给出“代码满足规范”）：

- `hazard_domain_new_spec` [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v#L739)
- `hazard_domain_register` [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v#L772)
- `shield_protect_spec` [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v#L1184)
- `hazard_domain_retire_spec` [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v#L1278)
- `hazard_domain_do_reclamation_spec` [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v#L1971)

### B) EBR/RCU 机制正确性（base + traversal）

Base 规格关键项：

- `rcu_domain_new_spec'` [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L64)
- `rcu_domain_register'` [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L71)
- `guard_protect_node_info'` [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L105)
- `rcu_auth_guard_subset'` [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L117)
- `rcu_domain_retire_spec'` / `rcu_domain_do_reclamation_spec'` [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L179-L188)

对应实现证明：

- `rcu_domain_new_spec` [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1056)
- `rcu_domain_register` [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1092)
- `guard_activate_spec` [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1271)
- `guard_protect_node_info` [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1420)
- `rcu_auth_guard_subset` [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1531)
- `rcu_domain_retire_spec` / `rcu_domain_do_reclamation_spec` [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1790-L2372)

Traversal 扩展关键项（支持乐观遍历）：

- `guard_protect_rcu_points_to'` [theories/ebr/spec_rcu_traversal.v](theories/ebr/spec_rcu_traversal.v#L154)
- `rcu_points_to_update'` [theories/ebr/spec_rcu_traversal.v](theories/ebr/spec_rcu_traversal.v#L216)
- `managed_delete'` [theories/ebr/spec_rcu_traversal.v](theories/ebr/spec_rcu_traversal.v#L231)

对应证明：

- `guard_protect_managed` / `guard_protect_rcu_points_to` [theories/ebr/proof_rcu_traversal.v](theories/ebr/proof_rcu_traversal.v#L339-L364)
- `rcu_points_to_update` [theories/ebr/proof_rcu_traversal.v](theories/ebr/proof_rcu_traversal.v#L512)
- `managed_delete` / `deleted_clean` [theories/ebr/proof_rcu_traversal.v](theories/ebr/proof_rcu_traversal.v#L536-L557)

### C) 在 SMR 之上的并发数据结构规范

例如 HP 栈/队列/有序集合：

- 栈行为规范（push/pop 对抽象序列的影响）[theories/hazptr/spec_stack.v](theories/hazptr/spec_stack.v#L25-L45)
- 队列行为规范（FIFO 抽象）[theories/hazptr/spec_queue.v](theories/hazptr/spec_queue.v#L25-L45)
- 有序集合规范（lookup/insert/delete 逻辑语义）[theories/hazptr/spec_ordered_set.v](theories/hazptr/spec_ordered_set.v#L32-L62)

对应实现示例：Treiber 栈
- `tstack_new_spec`, `tstack_push_spec`, `tstack_pop_spec` [theories/hazptr/proof_treiber.v](theories/hazptr/proof_treiber.v#L88-L158)

### D) 最终“程序级安全”结论（adequacy）

HP 客户端 adequacy：
- `client1_adequate`, `client2_adequate`, `client3_adequate` [theories/hazptr/client.v](theories/hazptr/client.v#L226-L238)

RCU 客户端 adequacy：
- `client1_adequate`, `client2_adequate`, `client3_adequate` [theories/ebr/client.v](theories/ebr/client.v#L250-L262)

> 含义：从逻辑规范可推出可执行程序的 `adequate NotStuck ...` 结论（不会卡死到非法状态，并满足返回值后置条件）。

---

## 4. 关键公理/定理“表达了什么意义”（不展开证明细节）

1. `Managed`/`Shield`/`Guard` 一类谓词的意义：
   - 不是“内存里多了字段”，而是“逻辑上拥有了某类资源与权限”。
2. `*_register` 规则：
   - 把物理块资源（`p ↦∗ lv` + free 许可）挂接进 SMR 领域，成为可被协议保护/回收的对象。
3. `*_protect*` 规则：
   - 描述“读指针并建立保护关系”的瞬时原子化逻辑步骤。
4. `*_acc` 规则：
   - 描述“临时打开指针对应不变式读写，再按条件关闭”。
5. `*_retire_spec` 与 `*_do_reclamation_spec`：
   - 退休意味着“可延迟释放”；回收函数可在任意时机安全调用（不保证每次都释放成功）。

这些意义在 README 也有论文↔Coq 映射说明：[README.md](README.md#L72-L191)。

---

## 5. 完整验证流程（含“哪里是抽象”）

### Step 1：定义执行语义（抽象层）

- 使用 toy language（不是机器码）建模并发程序语义：[theories/lang/lang.v](theories/lang/lang.v#L8-L54)
- 用 `blk + offset` 表示可复用分配块：[theories/lang/locations.v](theories/lang/locations.v#L8-L40)

### Step 2：定义通用 SMR 接口谓词

- `DomainT`, `ManagedT`, 命名空间 `mgmtN/ptrN`：[theories/smr_common.v](theories/smr_common.v#L13-L30)

### Step 3：定义具体 SMR 规范（HP/RCU）

- HP：`spec_hazptr.v`
- RCU：`spec_rcu_base.v`, `spec_rcu_simple.v`, `spec_rcu_traversal.v`

### Step 4：实现证明（代码满足规范）

- HP 证明：[theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v)
- EBR/RCU base 证明：[theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v)
- traversal refinement 证明：[theories/ebr/proof_rcu_traversal.v](theories/ebr/proof_rcu_traversal.v)

### Step 5：数据结构复用 SMR 规范完成模块化证明

- 例如 `proof_treiber.v`, `proof_ms.v`, `proof_harris_*`。

### Step 6：closed proofs 组装与实例化

- HP 组装：`hazard_pointer_impl` 等 [theories/hazptr/closed_proofs.v](theories/hazptr/closed_proofs.v#L58-L128)
- RCU 组装：`rcu_base_impl` / `rcu_simple_impl` / `rcu_traversal_impl` [theories/ebr/closed_proofs.v](theories/ebr/closed_proofs.v#L82-L145)

### Step 7：client adequacy（最终“可执行程序性质”）

- `client*_adequate` 给出 end-to-end 结论，见上一节。

### 关键抽象点汇总（必须明确）

1. **语言抽象**：真实系统代码 -> Iris toy language。
2. **资源抽象**：真实锁/指针状态 -> 逻辑谓词（`Managed`/`Guard` 等）。
3. **原子化抽象**：复杂并发过程 -> LAT 规范一步表示。
4. **数据结构抽象**：物理节点图 -> 抽象序列/集合状态。

---

## 6. 资源代数（RA/CMRA）详细介绍（重点）

## 6.1 为什么需要 RA？

Iris 用 RA 来刻画“资源可组合/可拆分、何时冲突无效、何时可更新”。

可把一个资源模型看作三元组：

$$
(\mathcal{R}, \cdot, \mathsf{Valid})
$$

其中：

- $a \cdot b$：资源合并
- $\mathsf{Valid}(a)$：资源是否一致

并发证明中，核心是维护

$$
\mathsf{Valid}(a \cdot b)
$$

### 6.2 本项目定制 RA 总览

README 明确：该项目将“分数（正有理数）”替换为“非空 coPset”来做更细粒度、可扩展的份额控制：[README.md](README.md#L237-L243)。

#### (1) `coPset` / `coPneset_disj`

- 非空余有限集合结构与不相交并：[theories/algebra/coPset.v](theories/algebra/coPset.v#L128-L175)
- 直觉：把“份额”编码成集合，不相交即无冲突，可表达无限可分场景。

#### (2) `coP_auth`

- 定义 `●C`（权威）与 `◯C{E}`（片段）[theories/algebra/coP_auth.v](theories/algebra/coP_auth.v#L8-L25)
- 一致性引理 `coP_auth_agree` [theories/algebra/coP_auth.v](theories/algebra/coP_auth.v#L50-L60)
- 片段合并有效性要求集合不相交 `E1 ## E2` [theories/algebra/coP_auth.v](theories/algebra/coP_auth.v#L94-L113)

#### (3) `coP_gmap_view`

- gmap-view 的 coPset 版本：[theories/algebra/coP_gmap_view.v](theories/algebra/coP_gmap_view.v#L6-L10)
- 提供 `auth/frag` 关系、lookup 一致性、分配更新引理 [theories/algebra/coP_gmap_view.v](theories/algebra/coP_gmap_view.v#L125-L129), [theories/algebra/coP_gmap_view.v](theories/algebra/coP_gmap_view.v#L148-L156), [theories/algebra/coP_gmap_view.v](theories/algebra/coP_gmap_view.v#L249-L256)

#### (4) `token2`（二维 token RA）

- RA 定义：键是 `(positive * positive)` [theories/logic/token2.v](theories/logic/token2.v#L9-L15)
- “二维不相交性”用于表达“指针ID × 保护槽ID”的占有关系 [theories/logic/token2.v](theories/logic/token2.v#L49-L53), [theories/logic/token2.v](theories/logic/token2.v#L149-L167)

#### (5) `reclamation` 组合资源层

- 统一封装 `ManagedBase/Retired/ProtectedBase` 等中间谓词 [theories/logic/reclamation.v](theories/logic/reclamation.v#L127-L168)
- 是 HP 与 RCU 证明复用的公共骨架（README 也明确）[README.md](README.md#L231-L236)

> 教学建议：把这部分理解为“SMR 协议状态机的逻辑后端”。

---

## 7. 这个项目最核心的部分（主线学习清单）

若只保留“满足教学目标的最小主线”，建议先看：

1. 入口说明： [README.md](README.md)
2. 语言与WP语义： [theories/lang/lang.v](theories/lang/lang.v), [theories/program_logic/atomic.v](theories/program_logic/atomic.v)
3. SMR公共接口： [theories/smr_common.v](theories/smr_common.v)
4. 资源代数核心： [theories/algebra/coPset.v](theories/algebra/coPset.v), [theories/algebra/coP_auth.v](theories/algebra/coP_auth.v), [theories/logic/token2.v](theories/logic/token2.v), [theories/logic/reclamation.v](theories/logic/reclamation.v)
5. HP规范与实现证明： [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v), [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v), [theories/hazptr/closed_proofs.v](theories/hazptr/closed_proofs.v)
6. RCU规范与实现证明： [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v), [theories/ebr/spec_rcu_traversal.v](theories/ebr/spec_rcu_traversal.v), [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v), [theories/ebr/proof_rcu_traversal.v](theories/ebr/proof_rcu_traversal.v), [theories/ebr/closed_proofs.v](theories/ebr/closed_proofs.v)
7. 最终 adequacy： [theories/hazptr/client.v](theories/hazptr/client.v), [theories/ebr/client.v](theories/ebr/client.v)

### 补充阅读（第二优先级）

- `no_recl`（对照基线）[README.md](README.md#L210-L213)
- `diaframe`（自动化实验）[README.md](README.md#L194-L207)
- `sorted_list.v`, `helpers.v`, `epoch_history.v`, `node_link_history.v`

---

## 8. 给学生的“可执行验证流程”（按天推进）

### 第 1 天：跑通构建

- 按 README 构建步骤执行：[README.md](README.md#L21-L33)
- 遇到依赖问题先 `make builddep`：[Makefile](Makefile#L41-L49)

### 第 2~3 天：看懂 HP 规范

- 先读 `spec_hazptr.v` 的定义项，再看 `proof_hazptr.v` 同名引理。

### 第 4~5 天：看懂 RCU base + traversal

- 先 base，再 traversal，重点看 `guard_protect*` 与 `rcu_points_to_update` 这条线。

### 第 6 天：看一个数据结构端到端

- 例：Treiber stack 规范 + 证明：`spec_stack.v` + `proof_treiber.v`。

### 第 7 天：看 adequacy

- 客户端 `client*_adequate`，建立“逻辑规范 -> 可执行程序性质”闭环。

---

## 9. 严重逻辑错误自检（本说明书）

已做三轮一致性检查：

1. **规范名与文件名一致性**：逐项对照 `spec_*.v`、`proof_*.v` 行号。
2. **构建流程一致性**：README 与 Makefile/OPAM 交叉核对。
3. **性质层次一致性**：SMR机制性质、数据结构抽象性质、adequacy 程序性质分层表述，避免混淆“功能正确性”和“内存安全性”。

说明：本教程刻意不展开具体 Coq 证明脚本推导（符合你的要求第 4 条）。

---

## 10. 参考资料（出处）

### 项目内来源

- 项目总览、论文映射、目录说明： [README.md](README.md#L1-L255)
- 构建系统： [Makefile](Makefile#L4-L49), [_CoqProject](_CoqProject#L1-L206), [smr-verification.opam](smr-verification.opam#L18-L21)
- 语言模型： [theories/lang/locations.v](theories/lang/locations.v#L8-L40), [theories/lang/lang.v](theories/lang/lang.v#L8-L140)
- 原子规范扩展： [theories/program_logic/atomic.v](theories/program_logic/atomic.v#L12-L24)
- SMR 公共接口： [theories/smr_common.v](theories/smr_common.v#L13-L30)
- HP 规范/证明： [theories/hazptr/spec_hazptr.v](theories/hazptr/spec_hazptr.v#L45-L176), [theories/hazptr/proof_hazptr.v](theories/hazptr/proof_hazptr.v#L739-L1972)
- RCU 规范/证明： [theories/ebr/spec_rcu_base.v](theories/ebr/spec_rcu_base.v#L64-L198), [theories/ebr/spec_rcu_traversal.v](theories/ebr/spec_rcu_traversal.v#L154-L267), [theories/ebr/proof_ebr_rcu_base.v](theories/ebr/proof_ebr_rcu_base.v#L1056-L2372), [theories/ebr/proof_rcu_traversal.v](theories/ebr/proof_rcu_traversal.v#L339-L576)
- 资源代数： [theories/algebra/coPset.v](theories/algebra/coPset.v#L128-L175), [theories/algebra/coP_auth.v](theories/algebra/coP_auth.v#L8-L113), [theories/algebra/coP_gmap_view.v](theories/algebra/coP_gmap_view.v#L6-L256), [theories/logic/token2.v](theories/logic/token2.v#L9-L239), [theories/logic/reclamation.v](theories/logic/reclamation.v#L50-L168)
- adequacy 示例： [theories/hazptr/client.v](theories/hazptr/client.v#L226-L238), [theories/ebr/client.v](theories/ebr/client.v#L250-L262)

### 外部权威来源

1. Rocq/Coq 参考手册（语法与证明语言）
   - https://coq.inria.fr/documentation
2. Iris 官方仓库与文档（并发分离逻辑框架）
   - https://gitlab.mpi-sws.org/iris/iris
3. 论文（本项目对应）
   - OOPSLA 2023: https://doi.org/10.1145/3622827
   - PLDI 2025: https://doi.org/10.1145/3729247
4. λRust（本项目若干建模思想来源）
   - https://gitlab.mpi-sws.org/iris/lambda-rust

---

如果下一步你希望，我可以继续给这份文档再补一版“教学版作业清单”（每节配 3 个练习：阅读题、改写题、证明观察题）。
