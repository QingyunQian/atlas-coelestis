# 非理想复平衡反应网络

> 中文译本，对应英文 [`Papers/NonIdealCRNT/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

形式化非质量作用反应网络的复平衡与广义 Horn–Jackson 自由能：活度带侧向相互作用的 Boltzmann 因子，因此平衡条件通过相互作用矩阵依赖组成。

**来源。** 本套件形式化一个标准模型，而非转写某一篇文献。活度为理想单项式乘以 $\exp\!\big(\sum_i y_{ci}(Gx)_i\big)$，$G$ 为相互作用矩阵；当 $G = 0$ 时退化为质量作用。构造复用 [`Papers/ComplexBalancedGAC`](../ComplexBalancedGAC/README.zh-CN.md) 的自由能接口与 [`Papers/FrumkinMultistationarity`](../FrumkinMultistationarity/README.zh-CN.md) 的单稳判据。

**目录条目。** `M4-A5` —— `proved`、`standard_only`、24 条定理。

## 定理映射

| 结论 | Lean 声明 |
|---|---|
| $G = 0$ 时非理想活度即理想单项式 | `nonIdealActivity_zero` |
| $G = 0$ 时非理想复平衡恰为理想复平衡 | `isNonIdealComplexBalanced_zero_iff` |
| $G = 0$ 时非理想向量场即质量作用场 | `nonIdealVF_zero` |
| 当 $G = 0$，且速率、复平衡见证与初态均为正时，得到理想 GAC 的结论：相容类内唯一正复平衡态、存在唯一且保持正性的全局前向解、并收敛到该状态 | `nonIdeal_reduces_to_ideal_gac` |
| 正半定 $G$ 下相互作用二次型非负 | `interQuad_nonneg` |
| 当 $a > 0$、$b \ge 0$ 时，标量 Horn–Jackson 项非负，且恰在 $b = a$ 时为零 | `hornJacksonTerm_nonneg`、`hornJacksonTerm_eq_zero_iff` |
| 当 $c$ 为正且 $x$ 非负时，Horn–Jackson 自由能恰在 $x = c$ 时为零 | `hornJacksonEnergy_eq_zero_iff` |
| 参考组成 $c$ 为正且 $G$ 为正半定时，广义自由能在 $x \ge 0$ 时非负，恰在 $x = c$ 时为零 | `generalizedFreeEnergy_nonneg`、`generalizedFreeEnergy_eq_zero_iff` |
| 当 $c$ 与 $x$ 均为正时，活度比为正；其对数是以复合物的化学计量系数加权的物种对数活度差之和 | `activityRatio_pos`、`log_activityRatio_eq` |
| 在 $G$ 对称且 $c$、$x$ 均为正时，给出广义自由能的方向导数 | `generalizedFreeEnergy_line` |
| Laplacian 分解为复合物流入减流出 | `laplacian_eq_inflow_sub_outflow` |
| 在正速率、正的非理想复平衡参考态与对称 $G$ 下，沿非理想 ODE 正解的自由能导数（含零时刻右导数）等于耗散表达式 | `dissipation_hasDerivAt`、`dissipation_hasDerivWithinAt_zero` |
| 在正速率、正的非理想复平衡参考态与正组成下，耗散表达式非正，且恰在每条反应两端的活度比相等时为零 | `dissipation_nonpos`、`dissipation_eq_zero_iff` |
| 在速率均为正且 $G$ 对称正半定时，每个正相容类至多有一个正的非理想复平衡态 | `nonIdealComplexBalanced_unique_pos` |
| $G = I$ 的交换网络复平衡见证（显式） | `nonIdealBalanced_witness_identity` |
| 正半定相互作用蕴含 Frumkin 单稳判据 | `frumkinMonostableMatrix_of_psd` |
| 两中间体方向的曲率及其恰在 $a = 4$ 之外变号 | `curvature_twoInterm_dir`、`curvature_twoInterm_dir_neg_iff` |
| 一个具有正平衡的非弱可逆网络，其同一相容类内有轨迹趋于零 | `nonWR_posEquilibrium_not_persistent` |

全部声明位于 `Papers.NonIdealCRNT.Statement`。

## 假设

- **相互作用模型。** 活度为理想单项式乘以 $\exp(\sum_i y_{ci}(Gx)_i)$。$G$ 是建模输入；对称性与正半定性是需要它们的结论的假设，不是定义的一部分。
- **自由能与耗散。** 广义自由能的非负性要求 $G$ 正半定、参考组成为正、状态非负；耗散结论要求正速率、正的非理想复平衡参考态与正组成；导数恒等式还要求 $G$ 对称，而符号与零值判据对任意 $G$ 成立。
- **唯一性。** `nonIdealComplexBalanced_unique_pos` 假设正速率、对称正半定 $G$、两个正的非理想复平衡状态，且二者之差落在化学计量子空间内，结论是二者相等；它本身不主张存在性。
- **Frumkin 桥。** 正半定性蕴含 Frumkin 单稳判据，反之不成立：`twoIntermG 1` 虽有一个负对角元，仍满足单稳阈值。$a > 4$ 时两中间体系统存在三稳态的双稳窗口（两个稳定结点、一个鞍点）。
- **反例。** 最后一条定理给出一个显式有限网络：正速率、非弱可逆，却在某相容类内存在正平衡，并给出轨迹说明持久性不成立。它是对某充分条件主张的反例，不是一般分类。

## 文件布局

| 文件 | 作用 |
|---|---|
| `Defs.lean` | 相互作用二次型、活度与活度对数、非理想复平衡、向量场 |
| `GeneralizedLyapunov.lean` | 广义 Horn–Jackson 自由能与耗散恒等式 |
| `Uniqueness.lean` | 正复平衡平衡点的唯一性 |
| `FrumkinBridge.lean` | 通向 Frumkin 单稳判据与两中间体曲率的桥 |
| `Counterexample.lean` | 无持久性的非弱可逆网络 |
| `Statement.lean` | 公开定理陈述 |

## 验证

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.NonIdealCRNT.Statement \
  Papers.NonIdealCRNT.nonIdeal_reduces_to_ideal_gac \
  Papers.NonIdealCRNT.generalizedFreeEnergy_eq_zero_iff \
  Papers.NonIdealCRNT.dissipation_nonpos \
  Papers.NonIdealCRNT.dissipation_eq_zero_iff \
  Papers.NonIdealCRNT.nonIdealComplexBalanced_unique_pos \
  Papers.NonIdealCRNT.frumkinMonostableMatrix_of_psd \
  Papers.NonIdealCRNT.nonWR_posEquilibrium_not_persistent
```

## 未形式化

本套件不证明非理想系统的全局收敛：给出的是自由能、其耗散与平衡态唯一性，而不是 LaSalle 型收敛论证。导数恒等式与唯一性结论要求 $G$ 对称；耗散表达式的符号与零值判据对任意 $G$ 成立。热力学环路律过滤与随组成变化的 $G$ 超出本套件范围。该陈述文件在 `scripts/statement_hashes.json` 中被哈希锁定。
