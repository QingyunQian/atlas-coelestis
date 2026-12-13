# Frumkin/Temkin 侧向相互作用表面网络

> 中文译本，对应英文 [`Papers/FrumkinMultistationarity/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

带平均场侧向吸附物相互作用的非质量作用表面动力学：网络何时单稳，以及在何处恰好进入多稳。

**来源。** 本套件形式化经典的 Frumkin/Temkin 平均场模型——活化能随周围覆盖度线性变化——而非转写某一篇文献。相互作用结构与两中间体网络在 `Defs.lean` 中固定。

**目录条目。** `M1-A2` —— `proved`、`standard_only`、11 条定理。

## 定理映射

| 结论 | Lean 声明 |
|---|---|
| 对称矩阵 $G$ 满足 `FrumkinMonostableMatrix G`，当且仅当对任意实向量 $b$，方程 `frumkinPhi G θ = b` 在约化开单形内存在唯一解 $\theta$ | `frumkin_monostable_iff` |
| 每种物种至少有一条通道的单稳网络：唯一开单形稳态及该稳态处的唯一电流，从闭单纯形出发全局收敛，且闭单纯形在其内不变 | `frumkin_network_global_convergence` |
| Jacobian 作用于 $v$ 得到沿 $v$ 的方向导数 | `twoIntermJac_is_derivative` |
| 在约化开单形上，两中间体循环亲和等于 $\log 9 + \eta$，仅在 $\eta = -\log 9$ 处为零 | `twoInterm_cycle_affinity` |
| 约化两中间体模型在匹配参数下就是 Frumkin 网络模型 | `twoInterm_network_identification` |
| 单稳阈值：`FrumkinMonostableMatrix (twoIntermG a)` 当且仅当 $a \le 4$ 时成立 | `twoInterm_matrix_threshold` |
| 开单形稳态由 $x = \theta_0$（$0 < x < 1$）满足折叠方程 $h_{\mathrm{fold}}(x) = \eta/2 - 3$ 参数化 | `twoInterm_steady_state_iff` |
| $0 \le a \le 4$：每个 $\eta$ 都有唯一的开单形稳态 | `twoInterm_monostable_of_le_four` |
| $0 \le a \le 4$：从闭单纯形出发全局收敛，闭单纯形不变，且每个开稳态都带同一稳态电流 | `twoInterm_global_convergence_of_le_four` |
| $a > 4$：存在 $\eta$ 的窗口，约化开单纯形内恰有三个稳态——两个稳定结点夹一个鞍点，即双稳——窗口两端为非退化鞍结分岔 | `twoInterm_tristable_window_of_gt_four` |
| $a = 6$、$\eta = 0$ 的具体见证：约化开单纯形内三个稳态，分支位置、电流区间与指标数据均给出 | `twoInterm_witness_a6_eta0` |

全部声明位于 `Papers.FrumkinMultistationarity.Statement`。

## 假设

- **平均场。** 侧向相互作用由对称相互作用矩阵 `G` 概括，不建模空间关联。`FrumkinAdsorptionNetwork` 把对称性作为字段。
- **位点守恒。** 状态空间是约化开（或闭）单纯形而非正卦限，因此每条轨迹都保持为合法覆盖度向量。
- **单稳判据。** `FrumkinMonostableMatrix` 是一个显式的二次加 $L^1$ 条件；双向定理表明它恰好是该模型类的正确条件。
- **两中间体归约。** 双稳结论针对参数 $(a, \eta)$ 下的两中间体网络，并由 `twoInterm_network_identification` 与一般 Frumkin 模型对应。Lean 声明保留历史名称 `twoInterm_tristable_window_of_gt_four`，数学内容是含三个稳态的双稳窗口。
- **非退化性。** 鞍结陈述包含非退化条件；退化折叠不在主张范围内。

## 文件布局

| 文件 | 作用 |
|---|---|
| `Defs.lean` | Frumkin 势、单稳谓词、网络结构、两中间体模型、折叠函数 |
| `Monostability.lean` | 单稳等价与全局收敛 |
| `Bifurcation.lean` | Jacobian、循环亲和、阈值、折叠参数化、三稳态窗口 |
| `WitnessA6Eta0.lean` | $a = 6$、$\eta = 0$ 的显式见证：三个稳态，其中中间一个是鞍点，即双稳 |
| `Statement.lean` | 公开定理陈述 |

## 验证

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.FrumkinMultistationarity.Statement \
  Papers.FrumkinMultistationarity.frumkin_monostable_iff \
  Papers.FrumkinMultistationarity.frumkin_network_global_convergence \
  Papers.FrumkinMultistationarity.twoIntermJac_is_derivative \
  Papers.FrumkinMultistationarity.twoInterm_cycle_affinity \
  Papers.FrumkinMultistationarity.twoInterm_network_identification \
  Papers.FrumkinMultistationarity.twoInterm_matrix_threshold \
  Papers.FrumkinMultistationarity.twoInterm_steady_state_iff \
  Papers.FrumkinMultistationarity.twoInterm_monostable_of_le_four \
  Papers.FrumkinMultistationarity.twoInterm_global_convergence_of_le_four \
  Papers.FrumkinMultistationarity.twoInterm_tristable_window_of_gt_four \
  Papers.FrumkinMultistationarity.twoInterm_witness_a6_eta0
```

## 未形式化

空间分辨或带关联的吸附物相互作用、滞回扫描动力学，以及两中间体归约之外的振荡阈值，均不在本套件内。$a > 4$ 的窗口是否延伸到更多中间体，是开放建模问题，不是已被证明的外推。
