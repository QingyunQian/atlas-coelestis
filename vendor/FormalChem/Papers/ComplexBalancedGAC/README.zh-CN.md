# 复平衡全局吸引子猜想

> 中文译本，对应英文 [`Papers/ComplexBalancedGAC/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

复平衡质量作用反应网络的全局吸引子猜想及其证明所需的中间结果——持久性、边界排除，以及一个自包含的 comparator 接口。

**出处。**
- D. F. Anderson, *A proof of the Global Attractor Conjecture in the single linkage class case*, SIAM Journal on Applied Mathematics **71** (2011), 1487–1508 —— 单连接类情形。
- Wiuf (2026), Theorem 7.2（`thm:GAC`）与 Theorem 1.2（`thm:boundary`）—— 弱可逆情形，siphon 条件作为假设。形式化按来源记录作者、年份与定理标签；文献记录保留在来源中，不在本仓。

**目录条目。** `M1-B2` —— `proved`、`standard_only`、4 条定理。配套目标 `M1-GAC-Conjecture` 与 `M1-GAC-Comparator` 各通过适配器贡献一条定理。

## 定理映射

| 来源结论 | Lean 声明 |
|---|---|
| Anderson (2011)：单连接类的 GAC | `single_linkage_complex_balanced_gac` |
| Wiuf (2026) Thm 7.2：siphon 与 diamond 假设下的 GAC | `wiuf_2026_complex_balanced_gac` |
| Wiuf (2026) Thm 1.2：siphon 坐标**向量范数**的最终正下界 | `wiuf_2026_local_boundary_exclusion` |
| 如所陈述的一般复平衡 GAC | `general_complex_balanced_gac` |

全部声明位于 `Papers.ComplexBalancedGAC.Statement`。

两个适配器把同一断言暴露给陈述索引：

| 目标 | 文件 | 声明 |
|---|---|---|
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | `Conjectures.ComplexBalancedGAC`，经 `ComparatorAdapter.conjectures_complexBalancedGAC` |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | `ComparatorAdapter.comparator_globalAttractor`，针对最小导入陈述 |

## 假设

三条定理的假设集不同，不应读作同一结果的不同强度版本。

- **`general_complex_balanced_gac`** 只假设正速率、存在正复平衡见证、正初态。弱可逆与 persistence 不是假设：它们在证明内部由复平衡导出。这是三条中按陈述最强的一条。
- **`single_linkage_complex_balanced_gac`**（Anderson 2011）另外假设单连接类。见证 `c` 可以与 `x₀` 处于不同化学计量相容类；`ComplexBalancedGACAt` 的陈述让这一点显式。
- **`wiuf_2026_complex_balanced_gac`** 假设弱可逆，并对每个可实现 siphon 假设 `S0Subspace σ = SblindSubspace σ` 与 diamond 条件 `WiufDiamondCondition N σ`。`RealisableSiphon σ` 打包了非空性、siphon 性质，以及正相容类闭包中的精确零集见证。
- **`wiuf_2026_local_boundary_exclusion`** 是另一条关于单个 siphon 的定理。它假设正速率、弱可逆、非空 siphon、带正状态的全局前向解、补集上的极限 `b` 本身严格为正（沿轨迹的正性并不能给出这一点）、冻结值处嵌入网络的复平衡，以及 diamond 条件。结论是对 **`σ` 坐标向量范数**在充分大时刻的正下界，而不是每个坐标各自保持为正。

## 文件布局

| 文件 | 作用 |
|---|---|
| `Defs.lean` | 嵌入类化学计量、diamond 条件、GAC 谓词再导出 |
| `MassActionODE.lean` | 由复平衡得到全局正解的存在性 |
| `BalancedFlux.lean` | 复平衡态的通量恒等式 |
| `PositiveEquilibria.lean`、`StoichiometricClass.lean` | 正平衡与相容类结构 |
| `EntropyDissipation.lean` | Horn–Jackson 自由能与耗散 |
| `BoundedSpeedDescent.lean` | 有界速度下降与约束 |
| `PersistenceTransport.lean`、`NetworkNormalization.lean` | 持久性输运与网络规范化 |
| `SingleLinkageGAC.lean` | Anderson (2011) 单连接类论证 |
| `WiufBoundaryFiniteness.lean`、`WiufClassCoercivity.lean`、`WiufChetaevInequalities.lean`、`WiufFrozenBalance.lean`、`WiufExclusion.lean`、`WiufMainTheorem.lean` | Wiuf (2026) 边界排除与主定理 |
| `GeneralGAC.lean` | 一般复平衡情形 |
| `TopTier.lean` | 顶层陈述组装 |
| `ComparatorAdapter.lean` | 通向猜想与 comparator 目标的桥 |
| `Statement.lean` | 公开定理陈述 |

## 外部来源

持久性（persistence）装置建立在 vendored Apache-2.0 模块之上，改编自 `openai/math` 与 `BitMiracle-AI/detailed-balance-gac`，按 commit SHA 固定，作为 `GACPersistence` 编译并被 CI 扫描。内核审计覆盖本条目登记的四个声明，其传递公理集包含它们从该代码树中实际使用的一切；它不审计 vendored 文件中的每一条定理。见 [`vendor/openai-math-persistence/ATTRIBUTION.md`](../../vendor/openai-math-persistence/ATTRIBUTION.md)。

`marpaia/crnt-lean`（MIT）报告了对同一猜想的独立 Lean 4 形式化，其中既有一般结论的声明，也有列出尚未完成证明路线的文档。FormalChem 将其作为先行工作致谢，**未**在本仓复现或审计，本套件也不依赖它。

## 验证

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.Statement \
  Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac \
  Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac \
  Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion \
  Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

## 范围

`general_complex_balanced_gac` 在上述假设下证明了登记的有限质量作用网络猜想。超出这些假设的区制是各自独立的推广问题，不是同一陈述的未证情形；[`ROADMAP.md`](../../ROADMAP.zh-CN.md) 将其列为候选。
