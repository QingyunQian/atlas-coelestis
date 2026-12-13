# 亏零与亏一定理

> 中文译本，对应英文 [`Papers/DeficiencyTheory/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

Feinberg 亏零与亏一定理在 Lean 4 / Mathlib 上的形式化，复用 `ChemPaperLib.Kinetics` 与 `ChemPaperLib.Dynamics` 接口。

**出处。** M. Feinberg, *Chemical reaction network structure and the stability of complex isothermal reactors—I. The deficiency zero and the deficiency one theorems*, Chemical Engineering Science **42** (1987), 2229–2268.

**目录条目。** `M1-B1` —— `proved`、`standard_only`、8 条定理。

## 定理映射

| 来源结论 | Lean 声明 |
|---|---|
| 亏零且非弱可逆 ⇒ 无正平衡 | `dzt_not_weaklyReversible_no_posEquilibrium` |
| 亏零且非弱可逆 ⇒ 无正周期轨道 | `dzt_not_weaklyReversible_no_posPeriodic` |
| 亏零且弱可逆 ⇒ 每个正相容类恰有一个正平衡，且均为复平衡 | `dzt_weaklyReversible_existsUnique_complexBalanced` |
| 亏零且弱可逆 ⇒ 相容类内的局部渐近稳定性 | `dzt_weaklyReversible_locallyAsymptoticallyStable` |
| 亏零且弱可逆 ⇒ 无非常数正周期轨道 | `dzt_weaklyReversible_no_nonconstant_posPeriodic` |
| 在 `DeficiencyOneHypotheses` 下：网络中任一处存在正平衡 ⇒ 每个正相容类内唯一正平衡（同一组速率） | `d1t_existsUnique_of_exists_posEquilibrium` |
| 在 `DeficiencyOneHypotheses` 下：每个正相容类至多一个正平衡 | `d1t_atMostOne_posEquilibrium` |
| 在 `DeficiencyOneHypotheses` 下，弱可逆 ⇒ 每个正相容类恰有一个正平衡 | `d1t_weaklyReversible_existsUnique` |

全部声明位于 `Papers.DeficiencyTheory.Statement`。

## 假设

- **复合物互异的有限网络。** 经典反应图每个互异复合物向量一个顶点。核心库允许不同顶点标签携带相同向量，因此定理假设 `N.HasDistinctComplexes`。
- **正速率。** `PosRates k`：每个反应速率常数严格为正。
- **亏度。** $\delta = n - \ell - s$ 由核心库从复合物、连接类与化学计量秩算出。亏一定理假设 `DeficiencyOneHypotheses`：每个连接类亏度至多 1、各类亏度之和等于网络亏度、且每个连接类恰含一个终端强连接类。最后一个条件约束反应有向图的终端结构；它与连接类亏度等于 1 是相容的。
- **平行反应。** 平行反应通道可携带相互独立的正常数速率。

给定正速率，第一条亏一定理以一个正平衡的存在为前提，并断言每个正相容类内唯一。弱可逆时，最后一条定理保证每个正相容类内恰有一个正平衡。

这些结论不涉及任何热力学假设：它们是关于网络组合结构与速率常数正性的定理。

## 文件布局

| 文件 | 作用 |
|---|---|
| `Defs.lean` | 周期轨道谓词与亏一假设 |
| `Birch.lean` | 亏零组装所需的 Birch 型引理 |
| `DZTNoPosEq.lean` | 非弱可逆时无正平衡、无正周期轨道 |
| `DZTStability.lean` | 局部渐近稳定与非常数周期排除 |
| `DZTAssembly.lean` | 相容类内的唯一性与复平衡 |
| `D1TSingleLinkage.lean`、`D1TGluing.lean`、`D1TSignCompatibility.lean`、`D1TAssembly.lean` | 从单连接类构件组装亏一情形 |
| `DirectedLaplacian.lean` | 粘合论证使用的有向 Laplacian 装置 |
| `Statement.lean` | 公开定理陈述，每个来源结论一条 |

## 验证

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.DeficiencyTheory.Statement \
  Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium \
  Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic \
  Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced \
  Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable \
  Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic \
  Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium \
  Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium \
  Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

## 未形式化

本套件覆盖来源论文的等温质量作用结论：亏零与亏一假设下的存在性、唯一性、复平衡、局部稳定性与周期轨道排除。非等温反应器在来源中作为背景讨论，此处未形式化。FormalChem 提供的全局收敛结论在 `Papers/ComplexBalancedGAC`，针对复平衡区制。
