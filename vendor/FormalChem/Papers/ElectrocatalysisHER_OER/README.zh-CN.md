# HER / OER 电催化微动力学

> 中文译本，对应英文 [`Papers/ElectrocatalysisHER_OER/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

两个标准电催化表面机理的非平衡稳态形式化——Volmer–Heyrovsky–Tafel 析氢与四步析氧循环——含收敛性、熵产生与极化单调性。

**来源。** 本套件形式化的是标题所指的标准微动力学模型，而非转写某一篇文献。物种与反应序在 `Defs.lean` 中固定。

**目录条目。** `M1-A1` —— `proved`、`standard_only`、8 条定理。

## 定理映射

| 结论 | Lean 声明 |
|---|---|
| 两物种 VHT 状态归约为标量区间 ODE，提升映射恢复两个坐标 | `vht_2d_equiv_1d` |
| 内向通量条件下，区间 $[0,1]$ 内有唯一稳态且位于内部。从该区间内任一初值出发，全局前向解唯一，始终留在区间内，在 $t > 0$ 时位于内部，并指数收敛 | `vht_existsUnique_ness_and_exp_convergence` |
| 非零过电位、且参数组热力学一致（`p.ThermodynamicallyConsistent`）时：无细致平衡、熵产生严格为正、电流非零且符号正确 | `vht_ness_nonzero_current_of_overpotential` |
| 一组具体速率：违反 Wegscheider 循环条件，存在稳态，分步通量非零，非细致平衡，而净电流为零 | `vht_no_wegscheider_zero_current_counterexample` |
| VHT 稳态电流作为阴极驱动 $u = -f\eta$ 的函数可微、导数正、严格单调 | `vht_polarization_strictMono` |
| OER：正、逆反应速率均严格为正时，闭单纯形内唯一稳态且位于内部；任一闭单纯形初态都有唯一的全局前向解，在 $\chi^2$ 与 $L^1$ 下指数收敛 | `oer_existsUnique_steady_and_exp_convergence` |
| OER：所有转移系数落在 $[0,1]$ 时极化严格单调 | `oer_polarization_strictMono_of_alpha_mem_Icc` |
| OER：存在落在此区间外的转移系数时，某个电位处出现负微分电导 | `oer_polarization_ndc_of_alpha_not_mem_Icc` |

全部声明位于 `Papers.ElectrocatalysisHER_OER.Statement`。

## 假设

- **位点守恒。** 催化剂表面是闭合单纯形：覆盖度加空位之和为 1。`M1-Simplex` 提供单纯形恒等式，因此动力学是紧集上的流，而不是正卦限上的流。
- **正速率。** `VHTRates` 有六个实速率常数；严格正性是独立谓词 `VHTRates.Pos`，在需要处显式假设。
- **内向通量。** `VHTRates.Inward` 是标量归约拥有唯一内部稳态的显式条件。在定理对任意实速率量化时它是假设；对正速率它其实可推出，库中给出为 `VHTRates.Pos.inward`。
- **热力学一致性。** `VHTBVParams.ThermodynamicallyConsistent` 对速率比施加两个等式：`(kV0/kmV0) * (kT/kmT) = kH0/kmH0` 与 `(kV0/kmV0) * (kH0/kmH0) = 1`。它只约束速率常数，Butler–Volmer 形式的转移系数是另外的参数。
- **反例说明了什么、不说明什么。** 该速率组满足 `Pos`、违反循环条件 `(kV/kmV) * (kT/kmT) = kH/kmH`，存在分步通量为 `[1, -1, 1]` 的稳态且净电流为零。所以零净电流不蕴含细致平衡或循环一致性。它对反方向不置一词——速率常数一致并不因此强制电流为零——不能那样读。
- **转移系数。** OER 单调性以二分形式陈述：系数落在 $[0,1]$ 给出严格单调，落在区间外则在某电位产生负微分电导。

## 文件布局

| 文件 | 作用 |
|---|---|
| `Defs.lean` | 物种、反应序、速率结构、二维与标量向量场、单纯形提升 |
| `HER.lean` | Volmer–Heyrovsky–Tafel 归约、NESS 唯一性、收敛、电流符号、极化 |
| `OERConvergence.lean` | 四步 OER 稳态、$\chi^2$ 与 $L^1$ 收敛 |
| `OERKingAltman.lean` | 支撑 OER 分析的 King–Altman 归约 |
| `OERMonotonicity.lean` | OER 极化单调性与负微分电导情形 |
| `Statement.lean` | 公开定理陈述 |

## 验证

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisHER_OER.Statement \
  Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d \
  Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence \
  Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential \
  Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample \
  Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono \
  Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence \
  Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc \
  Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

## 未形式化

电位依赖的覆盖度-电流关系（极化单调性之外的）、多中间体标度关系界，以及 Tafel 渐近，均不在本套件内。见 [`docs/zh-CN/domains.md`](../../docs/zh-CN/domains.md) 中 `Electrochemistry` 的开放项。
