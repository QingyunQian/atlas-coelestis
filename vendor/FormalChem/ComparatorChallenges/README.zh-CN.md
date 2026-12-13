# Comparator 挑战

> 中文译本，对应英文 [`ComparatorChallenges/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

面向 FormalChem 头条结论的最小导入、自包含 Lean 4 陈述目标，参考 `openai/math` 中的 comparator challenges。

> **当前状态：** 共八份挑战。一份已证——[`ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean)，登记条目 `M1-GAC-Comparator`，其声明为 `comparator_globalAttractor`，经 [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean) 在 `standard_only` 公理下 `proved`。另七份为 `statement_audited`：每份以一个已证见证对应一个尚未证明的一般命题，经独立审查并固定在 `scripts/statement_hashes.json` 中，一般命题本身在仓内尚无证明。

| 挑战 | 域 | 陈述要求什么 | Lean 声明 |
|---|---|---|---|
| [`CoulsonRushbrooke.lean`](CoulsonRushbrooke.lean) | `Structure` | 对对角块为零、跨部键级非负的二分 Hückel 矩阵，$P(-\lambda) = (-1)^{p+q}P(\lambda)$，且每个特征值 $\lambda$ 都有 $-\lambda$ 与之镜像 | `AlternantPairing`, `alternantPairing_witness` |
| [`OnsagerReciprocity.lean`](OnsagerReciprocity.lean) | `Thermodynamics` | 细致平衡处，线性化质量作用 Jacobian 经正对角加权后对称 | `Reciprocity`, `reciprocity_witness` |
| [`BrillouinStationarity.lean`](BrillouinStationarity.lean) | `QuantumChemistry` | 对对称的 $F$ 与正交占据投影 $P$，在任意反对称旋转生成元下的驻值性推出 $(1-P)FP = 0$ | `FockProjectorStationarity`, `fockProjectorStationarity_witness` |
| [`OneDIsingCorrelation.lean`](OneDIsingCorrelation.lean) | `StatisticalMechanics` | 有限开边界 Ising 链、至少一条键、均匀近邻耦合 $J$、外场为零且 $\beta > 0$ 时，对 $i \le j$ 有 $\langle\sigma_i\sigma_j\rangle = \tanh(\beta J)^{j-i}$ | `CorrelationDecay`, `correlationDecay_witness` |
| [`FloryHugginsSpinodal.lean`](FloryHugginsSpinodal.lean) | `PolymerAndSoftMatter` | 在单形上驻值且切空间 Hessian 正定，是严格局部极小的充分条件 | `SpinodalCriterion`, `spinodalCriterion_witness` |
| [`NernstPlanckEquilibrium.lean`](NernstPlanckEquilibrium.lean) | `Electrochemistry` | 在一维电池中，单一物种的零通量微分方程推出 Boltzmann 浓度分布 $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$ | `ZeroFluxEquilibrium`, `zeroFluxEquilibrium_witness` |
| [`GaleNikaidoInjectivity.lean`](GaleNikaidoInjectivity.lean) | `Kinetics` | 若速率常数严格为正，且质量作用速度场的 Jacobian 在整个正正交象限内均为 P-矩阵，则该场在该象限内单射 | `InjectivityCriterion`, `injectivityCriterion_witness` |

## 为什么要这个目录

大型形式化库会积累辅助模块、战术与领域抽象。它们便于证明，却不利于审计：想弄清"究竟断言了什么"的读者，不该被迫从库的内部反推。

因此，comparator 挑战是一个尽可能少机械装置的单文件陈述。审稿人可以直接读它，独立的证明者——人或自动工具——可以针对同一个 Lean 类型签名提交替代证明。

## 规范

每个挑战位于 `ComparatorChallenges/<ChallengeSlug>/`，或作为独立的 `ComparatorChallenges/<ChallengeSlug>.lean`。

1. **最小导入。** 只用 Lean core 与 Mathlib，以及（确实必要时的）零公理的、经审计的 `ChemPaperLib` 定义。不得含证明工程辅助、自定义战术或非标准公理。
2. **显式物理假设。** 每个经验或范围假设（质量作用、Butler–Volmer 动力学、位点守恒、平均场相互作用、理想溶液化学势）都以类型化参数或假设结构出现在挑战签名中。解答必须在完全相同的全称陈述上成立，不得加强假设或特化参数。
3. **零 `sorry` 解答。** 每个被主张的解答都在挑战陈述下零 `sorry` 编译，并通过 [`AI-POLICY.md`](../AI-POLICY.zh-CN.md) 要求的语义审查。挑战文件可以包含已证见证；一般命题的证明放在独立文件中。

`autoImplicit = false` 与 `relaxedAutoImplicit = false` 在 `lakefile.toml` 中全项目设置，所以挑战里的未绑定标识符会报错，而不是被悄悄泛化。

## 验证

声明与公理依赖在 Lean 4 内核中检查：

```bash
scripts/verify_axioms.sh --profile standard_only <ModuleName> <Decl1> [Decl2 ...]
```

对每个具名声明，脚本确认：

1. 它作为真正的 `theorem`（`ConstantInfo.thmInfo`）存在，而不是 `axiom`、`def` 或 `opaque`；
2. 其定义模块与 `<ModuleName>` 完全一致，防止用无关上游定理替换；
3. 其传递公理依赖不含 `sorryAx`，并落在 `{propext, Classical.choice, Quot.sound}` 之内；`megatheorems` 档位下则允许落在注册表活跃条目内。

仅陈述目标使用 `--check-statement`，它检查每个具名声明存在且定义于预期模块；它不做 Lean 签名比较。

## 与完整库的关系

挑战是从论文形式化写出的，而不是反过来：`M1-GAC-Comparator` 由论文套件中的 `ComparatorAdapter.lean` 消解，内核审计的正是该适配器。目录检查比较的是元数据与已登记定理集合——条目 ID、域、路径、状态、公理配置与声明——而不是两个 Lean 签名的定义等价性。真正的签名级比较仍在计划中；在此之前，想要最强保证的读者应直接对读两份陈述。

与外部 `comparator` 式检查工具的兼容——在不可信解答环境与可信陈述环境之间做定义性签名等价——是计划中的 CI 增项，见 [`ROADMAP.md`](../ROADMAP.zh-CN.md) 的基础设施部分。启用审计时，`proved` 条目接受定理类型与公理检查；对 `statement_audited` 条目，检查器构建模块并校验每个登记声明的存在性与所属模块。
