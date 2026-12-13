# 化学开放猜想

> 中文译本，对应英文 [`Conjectures/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

`Conjectures/` 收录跨化学各分支的猜想路线的 Lean 4 陈述与形式化结果；进入 `statement_audited` 前须通过独立语义审查；已证猜想条目的公开语义审查记录待核定。形态参考 `google-deepmind/formal-conjectures`。

> **当前状态（`v0.2`，`Lean 4.36.0` / `Mathlib v4.36.0`）：** **2 项已验证形式化与 1 条已审开放陈述**——
> 1. [`ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean)（`M1-GAC-Conjecture`，`Kinetics`，经 [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean) 在 `standard_only` 公理下 `proved`，建立在由 [`openai/math`](https://github.com/openai/math) Family 149 / [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) 引入并在 FormalChem 中编译的 Apache-2.0 持久性模块之上，并致谢 [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) 报告的独立在先工作 [MIT]）；以及
> 2. [`Mohar/`](Mohar/README.md)（`Conjecture-Mohar-MedianEigenvalues`，`Structure`，`proved`，`standard_only`，套件含 52 个 Lean 4 模块，其中 8 个模块共登记 64 条已验证声明，覆盖所有整数 $d \ge 2$ 的 Mohar 中位特征值猜想、Acharya–Jiang–Zhang 猜想 6.4 的连通与非连通反例、非射影平面与 $d = 4$ 的定量谱间隙，以及面向猜想 6.2 的结构界与矩障碍）。
>
>
> 3. [`SquareLatticeSAW.lean`](SquareLatticeSAW.lean)（`CONJ-SquareLatticeSAW`，`PolymerAndSoftMatter`，`statement_audited`，`pending_proof`，已哈希锁定）：方晶格自回避行走的 Nienhuis 标度猜想，以实指数与强渐近形式陈述，附 $n = 0, 1, 2$ 处行走计数的健全性引理，并经独立审查确认该问题仍属开放。
>
> 下面的候选清单是尚未形式化的 `candidate` 材料，有待起草与语义审查；相关审查记录为待核定。

开放陈述的通用政策见 [`AI-POLICY.md`](../AI-POLICY.zh-CN.md)，生命周期词汇见 [`docs/zh-CN/architecture.md`](../docs/zh-CN/architecture.md)。

**什么不该放在这里。** 已有发表证明的定理属于**地基**而非开放问题，即使它还没被形式化。这类条目应放入 `ChemPaperLib/<Domain>/`（`kind: core_library`）；若重点是给外部一个可重新证明的最小陈述，则放入 [`ComparatorChallenges/`](../ComparatorChallenges/README.zh-CN.md)（`kind: comparator`）。`kind: conjecture` 标识猜想路线，`status` 记录形式化状态；已证明或反驳的条目可登记为 `proved`。

---

## 陈述标准

### 文件与命名

- 独立陈述通常写在 `Conjectures/<ProblemSlug>.lean`；需要域内辅助定义时写在 `Conjectures/<ProblemSlug>/Statement.lean`。套件可在各自模块中陈述并证明结果，`Conjectures/Mohar/` 即如此。
- 可导入 Mathlib 与 `ChemPaperLib` 中的稳定定义，依赖应尽量轻，以便外部读者直接看清断言。
- 开放猜想**绝不**作为 `axiom` 出现在 `ChemPaperLib/Megatheorems/`。

### 状态词汇

目录中的规范状态是 `planned`、`in_progress`、`statement_audited`、`proved`。本文件另用 **`candidate`**，仅作清单标签，表示尚未在 Lean 中起草、也未在任何地方登记的构想。候选要成为真实条目，需要干净的 Lean 4 陈述、显式 `ModelAssumptions`，以及确认问题仍开放的文献核查。

### 进入 `statement_audited` 之前

1. **显式假设。** 每个物理近似与正则性条件——质量作用动力学、有界性、光滑性、非退化性——都作为类型化假设出现。
2. **非空泛。** 条件允许时给出合理性检查：某个标准化学系统满足假设，或已知低维特例一致。
3. **独立语义审查。** 审查者确认 Lean 陈述与文献中的规范问题一致。
4. **目录登记。** 在 [`formalization.yaml`](../formalization.yaml) 中加入条目，`kind: conjecture`、`status: statement_audited`、`audited_declarations` 与 `semantic_audit_record`，并在 [`STATEMENTS.md`](../STATEMENTS.md) 中索引。
5. **外部主张。** 适用[上游政策](../ROADMAP.zh-CN.md)中的「上游评估与独立复现政策」一节，该页是权威表述，说明外部库、证明或预印本在什么条件下可被视为已验证、或可用于把条目提升为 `proved`。

完整的零 `sorry` 证明或反证会把条目提升为 `proved`，并列入 [`PROOFS.md`](../PROOFS.md)。

---

## 候选清单（`candidate`）

### `Kinetics` —— 化学反应网络理论

复平衡全局吸引子猜想**不在**此清单中：FormalChem 已对 `M1-B2`、`M1-GAC-Conjecture`、`M1-GAC-Comparator` 记录的假设集给出内核验证陈述。`marpaia/crnt-lean`（MIT）另行报告了对该猜想的 Lean 4 形式化，其中既有一般结论的声明，也有列出尚未完成证明路线的文档；本仓未复现、未审计，其覆盖范围按其自身说明记录。

因此这里的开放目标位于已验证模型之外：

- **弱可逆质量作用之外的持久性**（`candidate`）：非弱可逆、非复平衡或非质量作用网络的普遍持久性判据，包括既有持久性论证不适用的开放流入/流出系统。
- **非质量作用与侧向相互作用动力学的全局稳定性**（`candidate`）：超越复平衡质量作用的全局渐近稳定性，覆盖覆盖度依赖、Michaelis–Menten/Hill 与幂律网络。
- **多稳态与振荡阈值**（`candidate`）：区分单稳、多稳与持续振荡的锐利结构与参数判据。

### `Structure` —— 分子图与数学化学

- **Gutman 分子图能量极值**（`candidate`）：$E(G) = \sum_i |\lambda_i|$ 及相关谱描述量在分子树、苯环烃、富勒烯/立方图上的极值结论。
- **Clar 数与 Fries 数**（`candidate`）：苯环体系中最大不相交芳香六元环数与 Kekulé 结构交替环数之间的锐利不等式与极值刻画。
- **异构体计数与手性不变量**（`candidate`）：价态与环张力约束下立体异构体数的渐近与极值界。

### `QuantumChemistry` —— 电子结构与可表示性

- **Lieb–Oxford 最优交换关联界**（`candidate`）：收紧间接库仑相互作用能的普适常数 $C_{\mathrm{LO}}$。
- **纯态 $N$-可表示性的广义 Pauli 约束**（`candidate`）：自然轨道占据数不等式的刻画与 pinning/quasipinning 边界。
- **2-RDM 的 $N$-可表示性界**（`candidate`）：超越 $P$、$Q$、$G$ 正性的可处理代数与半定刻画。
- **密度泛函可表示性与普适泛函性质**（`candidate`）：$v$-可表示密度，以及精确 Levy–Lieb 泛函的导数不连续性。

### `Thermodynamics` 与 `StatisticalMechanics`

- **稳定性与耗散的锐利界**（`candidate`）：紧的热力学稳定性不等式、非平衡熵产生界，以及线性响应之外的热力学/动力学不确定性关系。
- **格气模型的相变与唯一性阈值**（`candidate`）：区分 Gibbs 测度唯一与共存的临界活度界。

### `MaterialsAndSolidState`

- **相图凸包复杂度**（`candidate`）：多组分体系中凸包面、共存单纯形与 hull 上方能量余量的组合界。

### `SurfaceAndCatalysis` 与 `Electrochemistry`

- **超越平均场的侧向相互作用分岔**（`candidate`）：带空间关联相互作用下的多稳态、滞回与振荡条件。
- **多中间体过电位界**（`candidate`）：吸附能标度关系约束下的结构性下界。

### `Biochemistry` —— 代谢与调控网络

- **生化网络的多稳态与振荡**（`candidate`）：多位点磷酸化级联中正稳态数的界，以及 Michaelis–Menten 与别构调控网络出现持续振荡的网络基序条件。
