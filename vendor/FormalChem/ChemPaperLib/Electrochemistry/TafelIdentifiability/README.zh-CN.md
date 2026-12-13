# Tafel 斜率机理可辨识性：假设台账、非唯一性与实验证据强度边界

[English](./README.md) | **中文（主报告）**

> **形式化验证范围**：Lean 4 + Mathlib · 10 个模块 · **239** 条公开定理 · 公理审计全部为 `standard_only`（`propext`, `Classical.choice`, `Quot.sound`）· 零 `sorry`

---

## 1. 核心问题与主要结论

在析氢（HER）、析氧（OER）、$\mathrm{CO_2}$ 还原（$\mathrm{CO_2RR}$）等电催化研究中，实验测得的 Tafel 斜率（常以室温经典标称值 **120 / 60 / 40 / 30 mV/dec** 报告）长期被用作指认反应机理与决速步（RDS）的主要依据。然而，这一映射在数学上并非单射：

- **同一 Tafel 斜率可由本质不同的微观动力学机理、覆盖度区间、横向相互作用乃至传质畸变严格产生**；在 298.15 K 下（采用 CODATA 2018 常数 $f = F/(RT)$），与表观传递系数 $\alpha_{\mathrm{app}} \in \{1/2,\, 1,\, 3/2,\, 2\}$ 对应的标称斜率约 **118.3 / 59.2 / 39.4 / 29.6 mV/dec**（精确值约 118.32 / 59.16 / 39.44 / 29.58 mV/dec，分别经由 [`Foundations.lean`](./Foundations.lean) 中的 `room_temp_tafel_120_bounds`、`room_temp_decadeVoltage_bounds`、`room_temp_tafel_40_bounds`、`room_temp_tafel_30_bounds` 给出严格区间界）。
- **核心问题**：从第一性原理微动力学出发，经典 Tafel 斜率究竟依赖哪些隐含假设？单凭 Tafel 斜率（甚至整张极化曲线曲面 $j(c,\eta)$）到底能证伪什么、不能证明什么？至少需要补充哪些正交实验观测量才能解除简并？

### 第一性原理推导原则与模型分层

本形式化库的动力学与导数定义均**不**硬编码任何 Tafel 斜率数值。表观传递系数 $\alpha_{\mathrm{app}}$、局部 Tafel 斜率 $b_{\mathrm{loc}}$ 与反应级数 $\nu_c$ 全部通过对由位点守恒和基元步骤速率方程解出的电流函数求精确对数导数（`HasDerivAt`）推导得到（`Main.lean` 中的 8 基准观测量记录仅作索引数据，其全部 40 个坐标均由 `benchmarkObservables_grounded` 证明等于底层微动力学极限或工作点值）。全库按物理建模层级明确划分为两类模型：

| 层级 | 模块 | 建模范式 | 物理含义与衔接保证 |
| :--- | :--- | :--- | :--- |
| **Tier A（全耦合稳态模型）** | [`VHModel.lean`](./VHModel.lean)、[`ECModel.lean`](./ECModel.lean)、[`VTModel.lean`](./VTModel.lean) | 从表面位点守恒与基元步骤速率平衡直接求解稳态覆盖度 $\theta_{\mathrm{ss}}(c,\eta)$ 与稳态电流 $j(c,\eta)$ | 不预设准平衡或低覆盖度近似；Volmer–Heyrovsky（VH）与电化学–化学（EC）模型包含完整可逆动力学及热力学自洽条件；Volmer–Tafel（VT）模型严格求解耦合二次位点平衡，并证明 $k_T \to 0^+$ 时严格收敛至准平衡极限。 |
| **Tier B（显式类型化条件模型）** | [`FrumkinModel.lean`](./FrumkinModel.lean)、[`MultistepModel.lean`](./MultistepModel.lean) | 在显式声明的准平衡（`FrumkinQEA`、`EffectiveTwoStatePreEquilibrium`、`ThreeStateCompetitivePreEquilibrium`）与 Brønsted–Evans–Polanyi（`BEPLateralModulation`）假设下推导速率与斜率 | 所有近似前提均作为显式类型化谓词呈现，不隐匿于公式中；Frumkin EC 在排斥/理想区间 $g \ge 0,\ \gamma, \gamma_1 \in [0,1]$ 内给出完整耦合非平衡稳态解的存在唯一性及 $k_c \to 0^+$ 收敛至准平衡的桥梁定理；多步模型给出三态竞争与二态简化之间的精确斜率误差恒等式与反例。 |

### 三项核心结论概览

1. **假设台账定量化**（[`AssumptionLedger.lean`](./AssumptionLedger.lean)）：将 120 / 60 / 40 / 30 mV/dec 背后的 12 条隐含物理假设编码为显式谓词，逐条给出充分误差界、热力学自洽正过电位窗口定理，以及逐一移除单条假设时的精确斜率偏移或弯曲机制。特别地，**理想 EC 的 60 mV/dec 与理想/耦合 VT 的 30 mV/dec 均不依赖对称能垒假设 $\beta = 1/2$**。
2. **三层非唯一性见证**（[`NonUniqueness.lean`](./NonUniqueness.lean)）：构建了从“全局二维极化曲面完全重合”（可逆 Volmer-RDS 与 Heyrovsky-饱和的对偶性）到“有限点精确三路碰撞”（120 / 60 / 40 mV/dec），再到“任意精度 $\varepsilon > 0$ 下全部四个经典斜率（120 / 60 / 40 / 30 mV/dec）均不可唯一辨识”的三层机器可验证反例体系。
3. **证伪边界与五观测量正交消歧**（[`EvidenceBounds.lean`](./EvidenceBounds.lean)、[`Main.lean`](./Main.lean)）：单一 Tafel 斜率虽然**不能唯一确认**任何机理，但可在明确模型域和逆反应修正预算 $U + n\delta/(1-\delta)$ 下**严格证伪**特定机理类（如 $\alpha_{\mathrm{app}} \ge 1$ 排除所有单步正向 Butler–Volmer 与理想不可逆 EC；$\alpha_{\mathrm{app}} \ge 2$ 排除所有理想不可逆第二步 VH 与有限覆盖度耦合 VT）。在 8 个基准机理区间上，由（标称 $\alpha_{\mathrm{app}}$、标称反应级数 $\nu_c$、高过电位 $\alpha_{\mathrm{app}}$ 极限、原位覆盖度 $\theta$、平衡吸附导数峰值）组成的五维观测量向量实现两两完全区分（`benchmark_five_observable_separation`），且每对简并态均存在精确的最小区分观测量（`benchmark_minimal_separating_observable`）。

---

## 2. 第一性原理微动力学架构

### 2.1 对数导数观测量与 298.15 K 标定（`Foundations.lean`）

在 [`Foundations.lean`](./Foundations.lean) 中，以逆电压标度 $f = F/(RT) > 0$（量纲为 $\mathrm{V}^{-1}$，无量纲的是乘积 $f\eta$）定义全部基础电化学观测量：

- **十倍电流电压标度**（`Foundations.decadeVoltage`）：$\Delta E_{\mathrm{dec}} = \ln(10)/f$；
- **表观传递系数**（`Foundations.apparentAlpha`）：
  $$\alpha_{\mathrm{app}}(f, j, \eta) := \frac{1}{f}\,\frac{j'(\eta)}{j(\eta)} = \frac{1}{f}\,\frac{\mathrm{d}\ln j}{\mathrm{d}\eta}$$
- **局部 Tafel 斜率**（`Foundations.localTafelSlope`）：
  $$b_{\mathrm{loc}}(f, j, \eta) := \frac{\ln 10}{f\,\alpha_{\mathrm{app}}(f, j, \eta)} = \frac{\Delta E_{\mathrm{dec}}}{\alpha_{\mathrm{app}}(f, j, \eta)}$$
  定理 `ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations.hasDerivAt_log10Current_eq_inv_localTafelSlope` 证明当 $j(\eta) > 0$ 且 $j'(\eta) > 0$ 时，$\mathrm{d}(\log_{10} j)/\mathrm{d}\eta = b_{\mathrm{loc}}^{-1}$，确认该定义与实验作图 $\eta$–$\log_{10} j$ 斜率完全一致。
- **表观反应级数**（`Foundations.reactionOrder`）：$\nu_c(j, c, \eta) := \frac{c}{j(c,\eta)}\,\frac{\partial j(c,\eta)}{\partial c}$。

基于 CODATA 2018 常数 $F = 96485.33212\ \mathrm{C\cdot mol^{-1}}$、$R = 8.314462618\ \mathrm{J\cdot mol^{-1}\cdot K^{-1}}$ 与 $T = 298.15\ \mathrm{K}$，库内以形式化不等式严格标定了四个经典 Tafel 值：

| 经典标称值 | 精确 $\alpha_{\mathrm{app}}$ | 精确比例关系（`Foundations`） | 298.15 K 严格证明区间（V/dec） | 近似值（mV/dec） |
| :--- | :--- | :--- | :--- | :--- |
| **120 mV/dec** | $1/2$ | $2\,\Delta E_{\mathrm{dec}}$（`cardinal_tafel_120`） | $(0.1182,\, 0.1184)$（`room_temp_tafel_120_bounds`） | **$\approx$ 118.3** |
| **60 mV/dec** | $1$ | $\Delta E_{\mathrm{dec}}$（`cardinal_tafel_60`） | $(0.0591,\, 0.0592)$（`room_temp_decadeVoltage_bounds`） | **$\approx$ 59.2** |
| **40 mV/dec** | $3/2$ | $\frac{2}{3}\,\Delta E_{\mathrm{dec}}$（`cardinal_tafel_40`） | $(0.0394,\, 0.0395)$（`room_temp_tafel_40_bounds`） | **$\approx$ 39.4** |
| **30 mV/dec** | $2$ | $\frac{1}{2}\,\Delta E_{\mathrm{dec}}$（`cardinal_tafel_30`） | $(0.02955,\, 0.02960)$（`room_temp_tafel_30_bounds`） | **$\approx$ 29.6** |

表中的 mV/dec 数值是 $\Delta E_{\mathrm{dec}}/\alpha_{\mathrm{app}}$ 的近似值：按上述 CODATA 2018 常数，精确十进制值约为 118.32 / 59.16 / 39.44 / 29.58 mV/dec；库内严格证明的是方括号中的 V/dec 区间。

[`Foundations.lean`](./Foundations.lean) 还建立了三条贯穿全库的通用微积分恒等式：

1. **逆反应膨胀恒等式**（`Foundations.apparentAlpha_reverse_correction`）：若可逆净电流可分解为 $j(\eta) = j_+(\eta)\big(1 - e^{-nf\eta}\big)$（$n > 0, \eta > 0$），则
   $$\alpha_{\mathrm{app}}(j) = \alpha_{\mathrm{app}}(j_+) + \frac{n e^{-nf\eta}}{1 - e^{-nf\eta}}$$
   逆反应项严格为正（`reverse_correction_pos`），系统性抬高 $\alpha_{\mathrm{app}}$（压低表观 Tafel 斜率），且当 $e^{-nf\eta} \le \varepsilon/(n+\varepsilon)$ 时误差不超过 $\varepsilon$（`reverse_correction_le_of_exp_le`）。
2. **Koutecký–Levich 传质衰减恒等式**（`Foundations.apparentAlpha_kouteckyLevich`、`apparentAlpha_kouteckyLevich_eq_ratio`）：对 $j_{\mathrm{KL}}(\eta) = j_k(\eta) j_L / (j_k(\eta) + j_L)$，有
   $$\alpha_{\mathrm{app}}(j_{\mathrm{KL}}) = \frac{j_L}{j_k(\eta) + j_L}\,\alpha_{\mathrm{app}}(j_k) = \left(1 - \frac{j_{\mathrm{KL}}(\eta)}{j_L}\right)\alpha_{\mathrm{app}}(j_k)$$
   传质限制严格压低 $\alpha_{\mathrm{app}}$（抬高表观 Tafel 斜率，见 `apparentAlpha_kouteckyLevich_lt`）；当 $j_k(\eta) \to +\infty$ 且 $\alpha_{\mathrm{app}}(j_k)$ 有界时，$\alpha_{\mathrm{app}}(j_{\mathrm{KL}}) \to 0$（`apparentAlpha_kouteckyLevich_tendsto_zero`）。
3. **恒电极电位与恒过电位反应级数偏移**（`Foundations.reactionOrder_overpotential_shift`）：当平衡电位随浓度按 Nernst 关系移动 $\Delta E_{\mathrm{eq}} = (s/f)\ln(c/c_{\mathrm{eq}})$ 时，在恒定真实过电位 $\eta_{\mathrm{true}}$（如 RHE 标度）下测得的反应级数与在恒定电极电位 $E$（如 SHE 标度）下测得的反应级数满足精确偏移关系：
   $$\nu_c\big|_{\text{恒 }\eta_{\mathrm{true}}} = \nu_c\big|_{\text{恒 }E} - s\,\alpha_{\mathrm{app}}$$

### 2.2 Tier A：全耦合稳态微动力学模型

#### 1) Volmer–Heyrovsky（VH）模型（[`VHModel.lean`](./VHModel.lean)）

两步串联电化学基元反应（$*$ 为空位，$\theta$ 为中间体覆盖度），各步速率常数遵循 Butler–Volmer 形式 $k_{i+}(\eta) = k_{i+}^0 e^{\beta_i f\eta}$、$k_{i-}(\eta) = k_{i-}^0 e^{-(1-\beta_i)f\eta}$（$0 < \beta_1, \beta_2 < 1$）：
$$r_1 = c k_{1+}(1-\theta) - k_{1-}\theta, \qquad r_2 = c k_{2+}\theta - k_{2-}(1-\theta)$$
由稳态速率平衡 $r_1 = r_2$ 唯一解得 $\theta_{\mathrm{ss}} = (c k_{1+} + k_{2-})/D_{\mathrm{rev}} \in (0,1)$（`vhSteadyTheta_mem_Ioo`、`vhSteadyTheta_unique`），其中 $D_{\mathrm{rev}} = c k_{1+} + k_{1-} + c k_{2+} + k_{2-}$。在热力学自洽条件 $c_{\mathrm{eq}}^2 k_{1+}^0 k_{2+}^0 = k_{1-}^0 k_{2-}^0$（`VHParams.ThermodynamicallyConsistent`）下，稳态电流在 $\eta = 0$ 处严格归零（`vhSteadyCurrent_eq_zero_at_eq`），并在 $\eta > 0$ 时分解出精确的 $2\mathrm{e}^-$ 逆反应因子 $1 - e^{-2f\eta}$（`vhSteadyCurrent_factor_backReaction`、`apparentAlpha_vhSteadyCurrent_of_consistent`）。

在第二步不可逆分支（$k_{2-} = 0$，记 $D_{\mathrm{irr}} = c k_{1+} + k_{1-} + c k_{2+}$）上，表观传递系数与反应级数具有**精确凸组合结构**（`apparentAlpha_vhIrrev2Current`、`reactionOrder_vhIrrev2Current`）：
$$\alpha_{\mathrm{app}}^{\mathrm{VH,irr2}} = \frac{c k_{1+}\,\beta_2 + k_{1-}\,(1 + \beta_2) + c k_{2+}\,\beta_1}{c k_{1+} + k_{1-} + c k_{2+}}, \qquad \nu_c^{\mathrm{VH,irr2}} = 1 + \frac{k_{1-}}{c k_{1+} + k_{1-} + c k_{2+}}$$
无论 $\beta_1$ 与 $\beta_2$ 是否相等，高过电位极限下两者（含可逆与不可逆分支）均收敛至 $\min(\beta_1, \beta_2)$（`apparentAlpha_vhIrrev2Current_tendsto_atTop`、`apparentAlpha_vhSteadyCurrent_tendsto_atTop`），且不可逆电流发散至 $+\infty$（`vhIrrev2Current_tendsto_atTop`）。

#### 2) 电化学–化学（EC）模型（[`ECModel.lean`](./ECModel.lean)）

可逆 $1\mathrm{e}^-$ 电子转移步接电位无关化学步：$r_1 = c k_{1+}(1-\theta) - k_{1-}\theta$，$r_2 = k_c\theta - k_{c-}(1-\theta)$。稳态覆盖度 $\theta_{\mathrm{ss}} = (c k_{1+} + k_{c-})/(c k_{1+} + k_{1-} + k_c + k_{c-})$ 唯一落于 $(0,1)$（`ecSteadyTheta_unique`、`ecSteadyTheta_mem_Ioo`）；在热力学自洽条件 $c_{\mathrm{eq}} k_{1+}^0 k_c = k_{1-}^0 k_{c-}$ 下分解出 $1 - e^{-f\eta}$ 因子（`ecSteadyCurrent_factor_backReaction`、`apparentAlpha_ecSteadyCurrent_of_consistent`）。

在化学步不可逆分支（$k_{c-} = 0$）上，电流 $j = k_c\theta_{\mathrm{irr2}}$，表观传递系数与反应级数同样呈现精确解析形式（`apparentAlpha_ecIrrev2Current`、`reactionOrder_ecIrrev2Current`）：
$$\alpha_{\mathrm{app}}^{\mathrm{EC,irr2}} = \frac{k_{1-} + k_c\beta_1}{c k_{1+} + k_{1-} + k_c}, \qquad \nu_c^{\mathrm{EC,irr2}} = 1 - \theta_{\mathrm{irr2}}$$
随过电位升高，$\alpha_{\mathrm{app}}^{\mathrm{EC,irr2}}$ 严格单调递减（`apparentAlpha_ecIrrev2Current_strictAnti`），电流趋于化学速率平台 $k_c$（`ecIrrev2Current_tendsto_plateau`），$\alpha_{\mathrm{app}} \to 0$（`apparentAlpha_ecIrrev2Current_tendsto_zero`）。

此外，[`ECModel.lean`](./ECModel.lean) 还证明了一条关键的实验区分引理——**工况覆盖度导数严格小于 $1/4$**（`ECModel.hasDerivAt_ecIrrev2Theta`、`ECModel.ecIrrev2Theta_deriv_peak_lt_quarter`）：
$$\frac{1}{f}\,\frac{\mathrm{d}\theta_{\mathrm{irr2}}}{\mathrm{d}\eta} = \theta(1-\theta)\,\frac{k_{1-} + k_c\beta_1}{k_{1-} + k_c} < \frac{1}{4}$$
即使完全不存在表面排斥（理想 Langmuir 表面），只要存在非零化学周转 $k_c > 0$，工况下覆盖度对电位的归一化导数峰值也严格小于 $1/4$。

#### 3) Volmer–Tafel（VT）模型（[`VTModel.lean`](./VTModel.lean)）

可逆 $1\mathrm{e}^-$ 吸附步接双分子化学复合步，稳态覆盖度满足耦合二次方程（`vtBalanceResidual`）：
$$c k_{1+}(\eta)(1-\theta) - k_{1-}(\eta)\theta - 2 k_T \theta^2 = 0$$
其唯一正解（`vtSteadyTheta_solves_balance`、`vtSteadyTheta_mem_Ioo`、`vtSteadyTheta_unique`）为
$$\theta_{\mathrm{ss}} = \frac{2a}{(a+b) + \sqrt{(a+b)^2 + 8 k_T a}}, \qquad a = c k_{1+}, \quad b = k_{1-}$$
通过隐函数微分（`hasDerivAt_vtSteadyTheta`），由 $j = 2 k_T \theta_{\mathrm{ss}}^2$ 直接导出精确表观传递系数（`apparentAlpha_vtSteadyCurrent`）：
$$\alpha_{\mathrm{app}}^{\mathrm{VT,ss}} = \frac{2\big[\beta_1 c k_{1+}(1-\theta_{\mathrm{ss}}) + (1-\beta_1)k_{1-}\theta_{\mathrm{ss}}\big]}{\theta_{\mathrm{ss}}\big(4 k_T \theta_{\mathrm{ss}} + c k_{1+} + k_{1-}\big)}$$
全耦合稳态解与 Langmuir 准平衡解 $\theta_{\mathrm{QE}} = \frac{c k_{1+}}{c k_{1+} + k_{1-}}$（`vtQETheta`）之间建立了严格的定量桥梁：
- 任意有限参数下 $\theta_{\mathrm{ss}} < \theta_{\mathrm{QE}}$（`vtSteadyTheta_lt_qe`），偏差上界为 $0 < \theta_{\mathrm{QE}} - \theta_{\mathrm{ss}} \le \frac{2 k_T}{c k_{1+} + k_{1-}}$（`vtSteadyTheta_qe_error_bound`）；
- 当 $k_T \to 0^+$ 时，$\theta_{\mathrm{ss}} \to \theta_{\mathrm{QE}}$ 且 $\alpha_{\mathrm{app}}^{\mathrm{VT,ss}} \to 2(1 - \theta_{\mathrm{QE}})$（`vtSteadyTheta_qe_tendsto`、`vtSteadyAlpha_qe_tendsto`）；
- 高过电位下 $\theta_{\mathrm{ss}} \to 1$，电流趋于化学复合平台 $2 k_T$，$\alpha_{\mathrm{app}}^{\mathrm{VT,ss}} \to 0$（`vtSteadyTheta_tendsto_one_atTop`、`vtSteadyCurrent_tendsto_plateau`、`apparentAlpha_vtSteadyCurrent_tendsto_zero`）。

### 2.3 Tier B：非理想 Frumkin–Temkin / BEP 与多步竞争模型

#### 1) Frumkin 吸附等温线、BEP 排斥锚定与耦合衔接（[`FrumkinModel.lean`](./FrumkinModel.lean)）

对于带横向相互作用系数 $g > -4$（$g > 0$ 为排斥，$g = 0$ 退化为 Langmuir，见 `frumkinTheta_eq_langmuir_of_g_zero`）的 Frumkin 势函数 $\Phi_g(\theta) = \ln\frac{\theta}{1-\theta} + g\theta$：

- **全局 $(4+g)^{-1}$-Lipschitz 逆映射**：由于 $\Phi_g'(\theta) = \frac{1}{\theta(1-\theta)} + g \ge 4 + g > 0$（`frumkinPhi_deriv_ge`），$\Phi_g$ 在 $(0,1)$ 上严格单调满射至 $\mathbb{R}$（`frumkinPhi_existsUnique`），其逆函数 $\Phi_g^{-1}$ 全局 $(4+g)^{-1}$-Lipschitz 连续（`frumkinPhiInv_lipschitz`），对应的平衡吸附覆盖度 $\theta_{\mathrm{F}}(c,\eta) = \Phi_g^{-1}(\ln(c K_0) + f\eta)$ 满足精确导数公式（`hasDerivAt_frumkinTheta_eta`、`hasDerivAt_frumkinTheta_c`）：
  $$\frac{1}{f}\,\frac{\partial \theta_{\mathrm{F}}}{\partial \eta} = c\,\frac{\partial \theta_{\mathrm{F}}}{\partial c} = \frac{\theta_{\mathrm{F}}(1-\theta_{\mathrm{F}})}{1 + g\theta_{\mathrm{F}}(1-\theta_{\mathrm{F}})} \le \frac{1}{4+g}$$
  且等号（平衡吸附峰）当且仅当 $\theta_{\mathrm{F}} = 1/2$ 时取得（`frumkin_equilibrium_deriv_peak`、`frumkin_equilibrium_deriv_peak_eq_iff_eta`）。
- **BEP 横向调制与排斥锚定恒等式**：设速率因子满足 `BEPLateralModulation`（$\exp(\gamma g \theta)$，$\gamma \in [0,1]$），定义有效活度 $a_{\mathrm{F}} = \theta_{\mathrm{F}} e^{\gamma g \theta_{\mathrm{F}}}$（`frumkinActivity`），其对数响应为 `frumkinResponse`:
  $$R_g(\theta) := \frac{(1-\theta) + \gamma g \theta(1-\theta)}{1 + g\theta(1-\theta)}$$
  三种机理的表观传递系数与反应级数由此统一表达为（`apparentAlpha_frumkinECCurrent`、`apparentAlpha_frumkinVTCurrent`、`apparentAlpha_frumkinVHCurrent` 及对应 `reactionOrder_*`）：
  - Frumkin EC：$\alpha = \nu_c = R_g(\theta_{\mathrm{F}})$；
  - Frumkin VT：$\alpha = \nu_c = 2 R_g(\theta_{\mathrm{F}})$；
  - Frumkin VH：$\alpha = \beta_2 + R_g(\theta_{\mathrm{F}})$，$\nu_c = 1 + R_g(\theta_{\mathrm{F}})$。

  与相同覆盖度 $\theta$ 处的理想 Langmuir 响应 $1-\theta$ 对比，**精确锚定恒等式**（`FrumkinModel.frumkin_matched_coverage_anchor`）揭示了排斥作用的物理本质：
  $$R_g(\theta) - (1-\theta) = \frac{g\theta(1-\theta)\big[\gamma - (1-\theta)\big]}{1 + g\theta(1-\theta)}$$
  当存在横向排斥（$g > 0$）时：
  - 若 $\theta < 1 - \gamma$，则 $\gamma - (1-\theta) < 0$，排斥将 $\alpha_{\mathrm{app}}$ **向下拉低**（Tafel 斜率变大）；
  - 若 $\theta > 1 - \gamma$，则 $\gamma - (1-\theta) > 0$，排斥将 $\alpha_{\mathrm{app}}$ **向上抬高**（Tafel 斜率变小）；
  - 仅在交叉点 $\theta = 1 - \gamma$ 处两者相等。

  这一“低覆盖下拉、高覆盖上抬”的双向压缩机制，正是大 $g$ 排斥表面在中等覆盖度窗口 $\theta \in [\delta, 1-\delta]$（Temkin 区间）内将 $\alpha_{\mathrm{app}}$ 钉扎在 $\gamma$（EC）、$2\gamma$（VT）与 $\beta_2 + \gamma$（VH）附近的数学根源（`frumkin_temkin_window`）；特别地，当 $\gamma = 1/2$ 且 $\theta = 1/2$ 时，不论 $g > -4$ 取何值，都有精确值 $\alpha_{\mathrm{EC}} = 1/2$、$\alpha_{\mathrm{VT}} = 1$、$\alpha_{\mathrm{VH}} = \beta_2 + 1/2$（`frumkin_alpha_half_coverage_symmetric`）。
- **耦合非平衡 Frumkin EC 的准平衡收敛桥**：[`FrumkinModel.lean`](./FrumkinModel.lean) 最后证明了带横向排斥 $g \ge 0$ 与 BEP 系数 $\gamma, \gamma_1 \in [0,1]$ 的耦合非平衡 EC 位点方程
  $$\frac{\theta}{1-\theta}e^{g\theta} + \frac{k_c}{k_{1-}}\,\frac{\theta}{1-\theta}e^{(1+\gamma-\gamma_1)g\theta} = c K_1$$
  在 $(0,1)$ 内存在唯一稳态根（`frumkin_coupled_ec_existsUnique`、`frumkinCoupledECTheta_spec`），且当 $k_c \to 0^+$ 时严格收敛至准平衡解 $\Phi_g^{-1}(\ln(c K_1))$（`frumkin_coupled_ec_tendsto_qe`）。

#### 2) 多步二态与三态竞争准平衡模型（[`MultistepModel.lean`](./MultistepModel.lean)）

对于经历 $n_p$ 个准平衡预电子转移（涉及 $m_p$ 分子溶液物种）生成终端中间体，再由 $q \ge 1$ 个该中间体参与决速步（$n_r \in \{0,1\}$ 个电子转移、$m_r$ 个溶液物种）的**有效二态模型**（`EffectiveTwoStatePreEquilibrium`），导出通式（`apparentAlpha_twoStateMultistep`、`reactionOrder_twoStateMultistep`）：
$$\alpha_{\mathrm{app}} = n_r\beta + q n_p (1 - \theta), \qquad \nu_c = m_r + q m_p (1 - \theta)$$
且严格满足化学计量上界 $\alpha_{\mathrm{app}} < q n_p + n_r$（`apparentAlpha_twoStateMultistep_lt_stoich`），高过电位下趋于 $n_r\beta$（`apparentAlpha_twoStateMultistep_tendsto_atTop`）。

当表面存在连续两个竞争吸附中间体 $*\rightleftharpoons X_1 \rightleftharpoons X_2$（`ThreeStateCompetitivePreEquilibrium`，平衡权重 $a = c K_{10} e^{f\eta}$、$b = c K_{20} e^{f\eta}$）时，其表观传递系数与忽略 $X_1$ 占位的有效二态模型之差满足**精确恒等式**（`threeState_vs_twoState_alpha_diff`）与上界（`threeState_vs_twoState_alpha_le`）：
$$\left|\alpha_{\mathrm{app}}^{\text{3-state}} - \left(n_r\beta + \frac{2q}{1+ab}\right)\right| = \frac{q\, a\, |ab - 1|}{(1+ab)(1+a+ab)} \le q\,\theta_1$$
然而，**零斜率误差并不意味着中间体 $X_1$ 覆盖度可忽略**：定理 `threeState_zero_slope_error_with_large_theta1` 证明当 $ab = 1$ 时两者斜率之差恒为 $0$，而 $\theta_1 \ge 1/2 \iff a \ge 2$；具体见证 `threeState_zero_slope_error_example` 在 $a = 4,\, b = 1/4$ 处实现 $\theta_1 = 2/3,\, \theta_2 = 1/6,\, \theta_V = 1/6$，此时中间体 $X_1$ 占据了三分之二活性位点，二态简化公式的 Tafel 斜率误差却严格为零。

---

## 3. 每一步假设台账

[`AssumptionLedger.lean`](./AssumptionLedger.lean) 将电化学教科书中常被隐含使用的 12 条动力学与热力学假设全部形式化为显式谓词。下表逐条给出每条假设的数学定义、所支撑的经典斜率、充分误差界定理，以及单条假设失效时的精确后果：

| # | Lean 谓词（`AssumptionLedger.*`） | 物理含义与数学条件 | 依赖该假设的经典斜率 | 充分界 / 自洽窗口定理（FQN） | 移除该假设时的失效模式与定理（FQN） |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `SymmetricBarrier β` | 电子转移对称能垒：$\beta = 1/2$ | **120**（Volmer / Heyrovsky 饱和）、**40**（VH）、**60**（Temkin-VH）；**理想 EC 60 与理想/耦合 VT 30 均不依赖** | `tafel_120_from_volmer_assumptions`、`tafel_120_from_heyrovsky_sat_assumptions`、`tafel_120_from_highCoverage_vh`、`tafel_40_from_vh_assumptions`、`tafel_60_from_temkin_vh_assumptions` | 单步正向 BV 偏离 $1/2$；等能垒 VH 的高/低电位极限分别偏移至 $\beta \neq 1/2$ 与 $1+\beta \neq 3/2$（`AssumptionLedger.drop_symmetricBarrier_shifts_singleStep_and_vh_limit`） |
| 2 | `IdealLangmuir g` | 无横向相互作用的理想 Langmuir 表面：$g = 0$ | **30**（理想 VT）、**40**（理想 VH）、**60**（理想 EC）的常规 Langmuir 推导；Temkin 60/120 需其反面 $g > 0$ | `idealLangmuir_reduces_frumkin_to_langmuir`（$g=0$ 时 Frumkin 退化为 Langmuir） | $g > 0$ 排斥下，同覆盖度对比中 VT 仅在 $\theta = 1-\gamma$ 处与理想值相等；$\theta < 1-\gamma$ 时 $\alpha < 2(1-\theta)$，$\theta > 1-\gamma$ 时 $\alpha > 2(1-\theta)$（`AssumptionLedger.drop_idealLangmuir_matched_coverage_vt`、`nonideal_repulsive_vt_matches_ideal_iff`） |
| 3 | `LowCoverageBound θ ε` | 中间体低覆盖度上界：$\theta_{\mathrm{QE}} \le \varepsilon$（此处受约束的是**准平衡覆盖度** $\theta_{\mathrm{QE}}$，并非稳态覆盖度） | **30**（理想 VT 与耦合 VT） | `tafel_30_from_vt_assumptions`（单一预算，误差 $\le 2\varepsilon$）；`tafel_30_from_vt_coupled_assumptions` 同时使用**两项独立条件**：$\theta_{\mathrm{QE}} \le \varepsilon$ 与周转/交换预算 $\dfrac{4 k_T}{c\,k_{1+} + k_{1-}} \le \tau$，其中 $\tau > 0$ 是约束稳态覆盖度相对 $\theta_{\mathrm{QE}}$ 偏离量的第二个给定容差（误差 $\le 2(\varepsilon+\tau)$） | 有限覆盖度直接使 VT 准平衡斜率向上弯曲：$2 - \alpha = 2\theta > 0$（`AssumptionLedger.drop_lowCoverage_bends_vt_qe`）；$\theta = 1/4$ 时弯曲至 40 mV/dec，$\theta = 1/2$ 时弯曲至 60 mV/dec |
| 4 | `HighCoverageBound θ ε` | 中间体高覆盖度（饱和）上界：$1 - \theta \le \varepsilon$ | **120**（Heyrovsky 饱和高覆盖度分支） | `tafel_120_from_highCoverage_vh`（$1-\theta_{\mathrm{irr2}} \le \varepsilon$ 且 $\beta_2 = 1/2 \implies \lvert \alpha - 1/2 \rvert \le \varepsilon$） | 离开高覆盖度区后，VH 不再维持 $\beta_2$ 极限，转为三项速率加权凸组合向 $1+\beta_2$（40 mV/dec）或 $\beta_1$ 过渡（`VHModel.apparentAlpha_vhIrrev2Current`） |
| 5 | `TemkinWindow g θ δ` | 排斥型 Frumkin 中等覆盖度窗口：$g > 0 \wedge \delta > 0 \wedge \delta \le \theta \le 1-\delta$ | **60**（Temkin-VT、Temkin-VH，配合 $\gamma = 1/2$）、**120**（Temkin-EC，配合 $\gamma = 1/2$） | `tafel_60_from_temkin_vt_assumptions`（误差 $\le \frac{2}{1+g\delta(1-\delta)}$）、`tafel_60_from_temkin_vh_assumptions`（误差 $\le \frac{1}{1+g\delta(1-\delta)}$）、`FrumkinModel.frumkin_temkin_window` | 离开中等覆盖度窗口趋向 $\theta \to 1$ 时，Temkin 钉扎失效：Frumkin EC/VT 的 $\alpha \to 0$（进入化学平台），Frumkin VH 的 $\alpha \to \beta_2$（`FrumkinModel.apparentAlpha_frumkinECCurrent_tendsto_zero`、`apparentAlpha_frumkinVTCurrent_tendsto_zero`、`apparentAlpha_frumkinVHCurrent_tendsto_beta`） |
| 6 | `VHLowCoverageWeight p c η ε` | VH 不可逆第二步模型中正向第一步权重有界：$\frac{c k_{1+}}{D_{\mathrm{irr}}} \le \varepsilon$（等价于 $\theta_{\mathrm{irr2}} \le \varepsilon$） | **40**（VH 准平衡低覆盖度区） | `tafel_40_from_vh_assumptions`（与 #7 联合，误差 $\le \varepsilon_1 + \frac{3}{2}\varepsilon_2$） | 权重增大使 $\alpha$ 严格低于 $1+\beta_2$，精确缺口见 `AssumptionLedger.drop_quasiEquilibrium_vh_gap` |
| 7 | `VHFastPreExchangeWeight p c η ε` | VH 不可逆第二步模型中第二步消耗相对快速预平衡足够小：$\frac{c k_{2+}}{D_{\mathrm{irr}}} \le \varepsilon$ | **40**（VH 准平衡低覆盖度区） | `tafel_40_from_vh_assumptions`（与 #6 联合，误差 $\le \varepsilon_1 + \frac{3}{2}\varepsilon_2$） | 破坏预平衡后，精确缺口 $(1+\beta_2) - \alpha = \frac{c k_{1+} + c k_{2+}(1+\beta_2-\beta_1)}{D_{\mathrm{irr}}} > 0$（`AssumptionLedger.drop_quasiEquilibrium_vh_gap`） |
| 8 | `VHVolmerDominance p c η ε` | VH 中 Volmer 步决速占优：$\frac{c k_{1+} + k_{1-}}{D_{\mathrm{irr}}} \le \varepsilon$（即 $c k_{2+}$ 主导分母） | **120**（低覆盖度 Volmer 决速） | `tafel_120_from_volmer_assumptions`（配合 $\beta_1=1/2$，误差 $\le \frac{3}{2}\varepsilon$） | 若 $k_{1-}$ 或 $c k_{1+}$ 不可忽略，$\alpha$ 偏离 $\beta_1$（分别向 $1+\beta_2$ 或 $\beta_2$ 混合，见 `VHModel.apparentAlpha_vhIrrev2Current`） |
| 9 | `VHHexSatDominance p c η ε` | VH 中 Heyrovsky 饱和占优：$\frac{k_{1-} + c k_{2+}}{D_{\mathrm{irr}}} \le \varepsilon$（即 $c k_{1+}$ 主导分母） | **120**（高覆盖度 Heyrovsky 饱和） | `tafel_120_from_heyrovsky_sat_assumptions`（配合 $\beta_2=1/2$，误差 $\le \varepsilon$） | 与 #4 在不可逆分支下代数等价；若 $k_{1-}$ 或 $c k_{2+}$ 不可忽略，$\alpha$ 偏离 $\beta_2$ |
| 10 | `ECQuasiEquilibriumLowCov p c η ε` | EC 中预平衡逆速率 $k_{1-}$ 主导：$\frac{c k_{1+} + k_c}{c k_{1+} + k_{1-} + k_c} \le \varepsilon$ | **60**（理想 EC 化学决速，**无需 $\beta_1 = 1/2$**） | `tafel_60_from_ec_assumptions`（误差 $\le \varepsilon$） | 随 $\eta$ 增大 $c k_{1+}$ 上升、$k_{1-}$ 衰减，$\alpha$ 严格单调下降至 $0$，斜率发散至化学平台（`ECModel.apparentAlpha_ecIrrev2Current_strictAnti`、`apparentAlpha_ecIrrev2Current_tendsto_zero`） |
| 11 | `NegligibleBackReaction n f η ε` | 总反应逆分支可忽略：$e^{-nf\eta} \le \frac{\varepsilon}{n + \varepsilon}$ | 全部四个经典斜率（在真实可逆正过电位区间内） | `backReaction_error_le_of_negligible`（误差 $\le \varepsilon$）；联合热力学自洽正过电位窗口定理 `consistent_window_ec_60`、`consistent_window_vh_40` | 逆反应严格抬高 $\alpha_{\mathrm{app}}$（压低表观 Tafel 斜率），精确增量 $\frac{n e^{-nf\eta}}{1-e^{-nf\eta}} > 0$（`AssumptionLedger.drop_irreversibleRDS_inflates_alpha`） |
| 12 | `SmallMassTransportFraction jk jL ε` | 传质阻力占比受控：$\frac{j_k}{j_k + j_L} \le \varepsilon$ | 全部四个经典斜率（避免扩散极限畸变） | `kouteckyLevich_relative_drop_of_smallMassTransport`（$\alpha$ 相对降幅 $\le \varepsilon$） | 传质限制严格压低 $\alpha_{\mathrm{app}}$（抬高表观 Tafel 斜率）：$\frac{\alpha_{\mathrm{KL}}}{\alpha_k} = 1 - \frac{j_{\mathrm{KL}}}{j_L} < 1$（`AssumptionLedger.drop_noMassTransport_deflates_alpha`），可把 80 mV/dec 动力学伪装成 120 mV/dec |

### 关键物理解读：无需 $\beta = 1/2$ 的经典斜率与正过电位自洽窗口

1. **哪些经典斜率不依赖对称能垒假设？**
   - 理想 EC 的 60 mV/dec（`tafel_60_from_ec_assumptions`）与理想/耦合 VT 的 30 mV/dec（`tafel_30_from_vt_assumptions`、`tafel_30_from_vt_coupled_assumptions`）的决速步均为非电化学步，其极限值 $\alpha = 1$ 与 $\alpha = 2$ 来自前驱 $1\mathrm{e}^-$ 准平衡的热力学 Nernst 因子 $e^{f\eta}$，**完全独立于电子转移对称因子 $\beta_1 \in (0,1)$**。
   - 相反，Volmer 决速 120 mV/dec、Heyrovsky 饱和 120 mV/dec 与 VH 40 mV/dec 均直接以 $\beta_1$ 或 $\beta_2$ 进入极限，因此**必须**假定 $\beta = 1/2$ 才能得到 120 / 40 mV/dec；一旦 $\beta \neq 1/2$（如 $\beta = 3/4$），VH 即可在非标准参数下精确命中 40 mV/dec（见第 4 节三路碰撞）。
2. **热力学自洽的正过电位观测窗口**（`AssumptionLedger.consistent_window_ec_60`、`consistent_window_vh_40`）：
   在教科书推导中，低覆盖度近似往往需要负向极限（$\eta \to -\infty$），而忽略逆反应又需要正向大过电位（$\eta \to +\infty$），两者表面看似矛盾。库内两项窗口定理在完整可逆、满足热力学自洽条件（`ThermodynamicallyConsistent cEq`）的 EC 与 VH 模型中严格构造了参数族，证明对于任意给定的正过电位区间 $[\eta_1, \eta_2]$（$0 < \eta_1 < \eta_2$）及任意逆反应预算 $\varepsilon_r > 0$（只要在窗口左端点 $\eta_1$ 处逆反应项小于 $\varepsilon_r$）与动力学预算 $\varepsilon_k > 0$，总存在热力学自洽参数使得在整个窗口 $[\eta_1, \eta_2]$ 上同时满足 $\theta_{\mathrm{ss}} < \varepsilon_k$、逆反应项 $< \varepsilon_r$ 且 $|\alpha_{\mathrm{app}} - \alpha^*| < \varepsilon_r + \varepsilon_k$（$\alpha^* = 1$ 或 $3/2$）。

---

## 4. 机理非唯一性三层见证

[`NonUniqueness.lean`](./NonUniqueness.lean) 与 [`Main.lean`](./Main.lean) 将 Tafel 斜率的机理简并现象按强度划分为三个层级，全部由 Lean 核验证：

### 第一层：全局二维极化曲面完全重合（可逆 VH 对偶性）

对任意 $f > 0$ 与速率对比度 $M > 1$，构造一对完全可逆、均在 $c_{\mathrm{eq}} = 1$ 处满足热力学自洽（`vhDualityVolmer_consistent`、`vhDualityHeyrovskySat_consistent`）的 VH 模型：

- **Volmer 决速低覆盖模型** `V = vhDualityVolmer f M`：$(k_{1+}^0, k_{1-}^0, k_{2+}^0, k_{2-}^0) = (1,\, \sqrt{M},\, M,\, \sqrt{M})$，$\beta_1 = \beta_2 = 1/2$；
- **Heyrovsky 饱和高覆盖模型** `H = vhDualityHeyrovskySat f M`：$(k_{1+}^0, k_{1-}^0, k_{2+}^0, k_{2-}^0) = (M,\, \sqrt{M},\, 1,\, \sqrt{M})$，$\beta_1 = \beta_2 = 1/2$。

交换 $k_{1+}^0 \leftrightarrow k_{2+}^0$ 使闭式稳态电流分子 $2(c^2 k_{1+}k_{2+} - k_{1-}k_{2-})$ 与分母 $c k_{1+} + k_{1-} + c k_{2+} + k_{2-}$ 恒等不变，从而由主定理 `ChemPaperLib.Electrochemistry.TafelIdentifiability.vh_duality_breaks_only_with_coverage`（聚合 `vhDuality_current_eq`、`vhDuality_apparentAlpha_eq`、`vhDuality_reactionOrder_eq`、`vhDuality_theta_sum_one`、`vhDuality_theta_strict_separation`，并结合高电位增长极限）严格证明：

- 对**全部** $c > 0$ 和**全部** $\eta \in \mathbb{R}$，电流函数 $j_V(c,\eta) \equiv j_H(c,\eta)$ 逐点重合（因而在物理正向分支 $j > 0$ 上，特别在 $c = 1,\ \eta > 0$ 处严格满足 $j_V = j_H > 0$ 且 $\alpha_{\mathrm{app},V} = \alpha_{\mathrm{app},H}$、$\nu_{c,V} = \nu_{c,H}$；而在 $j \le 0$ 处该等式仅为形式代数恒等）：
  $$j_V(c,\eta) \equiv j_H(c,\eta), \qquad \alpha_{\mathrm{app},V}(c,\eta) \equiv \alpha_{\mathrm{app},H}(c,\eta), \qquad \nu_{c,V}(c,\eta) \equiv \nu_{c,H}(c,\eta)$$
- 两者均具有高过电位电化学增长极限 $\alpha_{\mathrm{app}} \to 1/2$（120 mV/dec）且 $j \to +\infty$（`vhDuality_highEta_limits`）；
- 然而两者的稳态表面覆盖度在每一点 $(c > 0, \eta)$ 上严格互补并分居 $1/2$ 两侧：
  $$\theta_V(c,\eta) + \theta_H(c,\eta) = 1, \qquad \theta_V(c,\eta) < \frac{1}{2} < \theta_H(c,\eta)$$
  在 $c = 1, \eta \to +\infty$ 时分别趋于 $\frac{1}{M+1}$ 与 $\frac{M}{M+1}$。这意味着**任何只依赖 $j(c,\eta)$ 的纯电化学稳态极化实验（含任意电位扫描、任意浓度依赖反应级数与高电位极限）都从数学上无法区分这两种机理：在表列五项观测量（$\alpha_{\mathrm{app}}$、$\nu_c$、高过电位 $\alpha_{\mathrm{app}}$ 极限、工况覆盖度 $\theta$、平衡吸附导数峰高）中，唯有工况覆盖度不同**。表中两种机理的平衡吸附导数峰高同为 $1/4$，是因为 $c = 1$ 时两者的平衡等温线均为 Langmuir 型（$g = 0$）；由 `FrumkinModel.frumkin_equilibrium_deriv_peak_eq_iff_eta`，峰在 $\eta = -\ln(cK_0)/f$ 处取得，即 Volmer-RDS 扫描（$K_0 = 1/\sqrt{M}$）的峰位为 $+\ln(M)/(2f)$、Heyrovsky 饱和扫描（$K_0 = \sqrt{M}$）的峰位为 $-\ln(M)/(2f)$，故一旦可分辨第一步的平衡常数，峰**位**本身即可区分二者。

### 第二层：有限点上的精确多路碰撞

在明确、可解析核验的有限电位点上，库内构造了全部三个主要斜率（120 / 60 / 40 mV/dec）的精确三路碰撞与 30 mV/dec 的双路渐近碰撞：

| 目标斜率（精确 $\alpha_{\mathrm{app}}$） | 见证机理（严格分属不同 `MechanismClass`） | 构造参数与电位点 | 碰撞点覆盖度 | Lean 定理 FQN |
| :--- | :--- | :--- | :--- | :--- |
| **120 mV/dec**（$\alpha = 1/2$） | ① 单步正向 Butler–Volmer<br>② 排斥 Frumkin–Temkin EC<br>③ Koutecký–Levich 传质畸变 EC | ① $k_0 = 1, \beta = 1/2, \eta = 0$<br>② $g = 10, \gamma = 1/2, K_0 = 1, c = 1, \eta = 5/f$<br>③ 动力学 $\alpha_k = 3/4, j_k = 1/6$，极限电流 $j_L = 1/3$，故 $\alpha_{\mathrm{KL}} = \frac{2}{3}\cdot\frac{3}{4} = 1/2$ | ① 无吸附中间体<br>② $\theta = 1/2$<br>③ $\theta = 1/6$ | `NonUniqueness.exact_120_three_way_collision` |
| **60 mV/dec**（$\alpha = 1$） | ① 理想 Langmuir VT（中等覆盖度）<br>② 排斥 Frumkin–Temkin VT<br>③ 排斥 Frumkin–Temkin VH<br>（另：理想低覆盖 EC 任意逼近 $\alpha = 1$） | ① $K_0 = 1, c = 1, \eta = 0$<br>② $g = 10, \gamma = 1/2, \eta = 5/f$<br>③ $g = 10, \gamma = 1/2, \beta_2 = 1/2, \eta = 5/f$<br>（EC 取 $s = 4 + 2/\varepsilon$） | ① $\theta = 1/2$<br>② $\theta = 1/2$<br>③ $\theta = 1/2$<br>（EC：$\theta \to 0$） | `NonUniqueness.exact_60_three_way_collision`、`NonUniqueness.approx_60_ec_vs_temkinVT` |
| **40 mV/dec**（$\alpha = 3/2$） | ① 理想 Langmuir VT（中等覆盖度）<br>② 二态 $2\mathrm{e}^-$ 预平衡 + $1\mathrm{e}^-$ 电化学 RDS<br>③ 非对称能垒不可逆 VH | ① $K_0 = 1/3, c = 1, \eta = 0$<br>② $n_p = 2, n_r = 1, q = 1, \beta = 1/2, K = 1, \eta = 0$<br>③ $k_{1+}^0 = 1, k_{1-}^0 = 6, k_{2+}^0 = 1, \beta_1 = \beta_2 = 3/4, \eta = 0$（权重 $6/8 = 3/4$） | ① $\theta = 1/4$<br>② $\theta = 1/2$<br>③ $\theta = 1/8$ | `NonUniqueness.exact_40_three_way_collision` |
| **30 mV/dec**（$\alpha \to 2$） | ① 理想低覆盖 Volmer–Tafel（$q=2$ 双分子复合）<br>② 二态 $2\mathrm{e}^-$ 预平衡 + 单分子化学 RDS（$q=1$） | 两者取 $K = \min(\varepsilon/4, 1/4)$，$c = 1, \eta = 0$，均给出 $\alpha = 2(1 - \frac{K}{1+K})$ | 两者均满足 $\theta = \frac{K}{1+K} < \varepsilon/4$ | `NonUniqueness.approx_30_two_way_collision` |

`NonUniqueness.exact_collision_coverages` 独立验证上述四项解析覆盖度：Temkin 半覆盖 $\theta = 1/2$、Langmuir VT 半覆盖 $\theta(1) = 1/2$ 与四分之一覆盖 $\theta(1/3) = 1/4$、以及二态多步半覆盖 $\theta = 1/2$；其余碰撞点覆盖度（KL 见证 $\theta = 1/6$、VH-40 见证 $\theta_{\mathrm{irr2}} = 1/8$ 及 30 mV/dec 见证 $\theta = K/(1+K)$）分别直接由 `ecIrrev2Current_eq_kc_mul_theta`、`vhIrrev2Theta` 与 `approx_30_two_way_collision` 给出。

### 第三层：全部四个经典斜率的任意精度 $\varepsilon$-不可辨识总定理

汇总各层级见证，[`NonUniqueness.lean`](./NonUniqueness.lean) 证明了两项主不可辨识定理：

- **`NonUniqueness.cardinal_tafel_non_identifiable`**：对任意 $f > 0$、任意实验分辨精度 $\varepsilon > 0$ 以及全部四个经典目标 $\alpha^* \in \{1/2, 1, 3/2, 2\}$，均存在两个严格分属不同 `MechanismClass` 且电流严格为正的物理见证 $w_1, w_2$，同时满足 $|\alpha_{\mathrm{app}}(w_1) - \alpha^*| < \varepsilon$ 与 $|\alpha_{\mathrm{app}}(w_2) - \alpha^*| < \varepsilon$。
- **`NonUniqueness.localTafelSlope_not_unique_within_eps`**：将上述不可辨识性直接映射到电压/十倍电流标度下的局部 Tafel 斜率 $b_{\mathrm{loc}}$，证明对任意 $\varepsilon > 0$（单位 V/dec）与全部四个经典值 $\Delta E_{\mathrm{dec}}/\alpha^*$，同样存在不同机理类的双见证落入同一 $\varepsilon$ 邻域内。

---

## 5. 实验证据强度边界与正交消歧矩阵

### 5.1 单一 Tafel 斜率能够严格证伪什么？

尽管 Tafel 斜率不能**证实**唯一机理，但在给定明确模型域与逆反应控制前提下，它具有严格的**单向证伪能力**（[`EvidenceBounds.lean`](./EvidenceBounds.lean) 与 `ChemPaperLib.Electrochemistry.TafelIdentifiability.tafel_evidence_summary`）。下表汇总了库内全部形式化证伪界：

| 观测条件（以 $\alpha_{\mathrm{app}} = \Delta E_{\mathrm{dec}}/b_{\mathrm{loc}}$ 表述） | 被严格证伪的模型类（须处于对应模型域内） | 依赖的物理前提与边界说明 | Lean 定理 FQN |
| :--- | :--- | :--- | :--- |
| $\alpha_{\mathrm{app}} \ge 1$（$b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}} \approx 59.2\text{ mV/dec}$） | 所有单步正向 Butler–Volmer（$0 < \beta < 1$） | 无逆反应干扰；若存在先验界 $\beta \le \beta_{\max} < 1$，可收紧至 $\alpha_{\mathrm{app}} > \beta_{\max}$（单步 BV 斜率以其自身能垒因子为上界） | `EvidenceBounds.falsify_singleStepBVForward_of_alpha_ge_one`、`falsify_singleStepBVForward_of_slope_le_decadeVoltage`、`singleStepBVForward_alpha_bounds` |
| $\alpha_{\mathrm{app}} \ge 1$（$b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}} \approx 59.2\text{ mV/dec}$） | 所有理想不可逆化学步 EC | 无逆反应干扰；**阈值保持 $1$，不得用先验界 $\beta \le \beta_{\max}$ 收紧**：理想 EC 斜率从下方逼近 $1$，且不需要 `SymmetricBarrier`（在 `apparentAlpha_ecIrrev2Current` 中，$\beta_1$ 既进入显式项 $k_c\beta_1$ 也进入 $k_{1+}(\eta), k_{1-}(\eta)$，但并不能构成 $\alpha_{\mathrm{app}}$ 的上界）。例如 $\beta_1 = \beta_{\max} = 1/2$、$k_c = 1$、$c = 1$、$k_{1-}^0 = 4$ 的不可逆 EC 模型在 $\eta = 0$ 处 $\alpha_{\mathrm{app}} = 3/4$，本身完全合法；若按 $\alpha_{\mathrm{app}} > 1/2$ 排除即误判（由 `NonUniqueness.ecAlphaAtZero` 取 $s = 4$ 直接特化得到） | `EvidenceBounds.falsify_ecIrrev2_of_alpha_ge_one`、`ecIrrev2_alpha_strict_bounds`、`tafel_60_from_ec_assumptions` |
| $\alpha_{\mathrm{app}} \ge 1 + \beta_{\max}$（含 $\alpha_{\mathrm{app}} \ge 2$，$b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}}/2 \approx 29.6\text{ mV/dec}$） | 所有不可逆第二步 VH（若已知 $\beta_2 \le \beta_{\max}$，则由 $1+\beta_{\max}$ 排除；无先验界时由 $2$ 排除） | 无逆反应干扰；VH 在全参数域内严格满足 $\min(\beta_1,\beta_2) < \alpha_{\mathrm{app}} < 1 + \beta_2 < 2$ | `EvidenceBounds.vhIrrev2_alpha_strict_bounds`、`falsify_vhIrrev2_of_alpha_ge_two`、`falsify_vhIrrev2_of_prior_beta_bound` |
| $\alpha_{\mathrm{app}} \ge 2$（$b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}}/2 \approx 29.6\text{ mV/dec}$） | 所有有限覆盖度全耦合稳态 VT、所有理想准平衡 VT、所有排斥型（$g \ge 0$）Frumkin VT | 无逆反应干扰；三者在有限参数下均严格满足 $0 < \alpha_{\mathrm{app}} < 2$ | `EvidenceBounds.vtSteady_alpha_strict_bounds`、`falsify_vtSteady_of_alpha_ge_two`、`falsify_vtQE_of_alpha_ge_two`、`frumkinVT_nonneg_g_alpha_bounds` |
| $\alpha_{\mathrm{app}} \ge q n_p + n_r$ | 所有二态多步准平衡模型（决速步前 $n_p$ 个预转移电子、分子数 $q \ge 1$、决速步 $n_r \in \{0,1\}$） | 无逆反应干扰；给出从实测 $\alpha_{\mathrm{app}}$ 反推所需预转移电子数的严格化学计量下界 | `EvidenceBounds.twoStateMultistep_stoich_lower_bound` |
| $\alpha_{\mathrm{app}} \ge U + \dfrac{n\delta}{1-\delta}$ | 任何满足 $j = j_+(1-e^{-nf\eta})$、$\alpha_{\mathrm{app}}(j_+) < U$ 且 $e^{-nf\eta} \le \delta < 1$ 的**完全可逆**模型 | **可逆修正证伪阈值**：在低过电位区不可直接套用不可逆上界 $U$，必须加上逆反应最大膨胀预算 $\frac{n\delta}{1-\delta}$（可逆 EC 为 $1 + \frac{\delta}{1-\delta}$，可逆 VH 为 $2 + \frac{2\delta}{1-\delta}$） | `EvidenceBounds.reversible_falsification_with_backReaction_budget`、`falsify_reversible_of_alpha_ge_adjusted_bound`、`ecSteady_alpha_lt_backReaction_budget`、`vhSteady_alpha_lt_backReaction_budget` |

### 5.2 单一 Tafel 斜率不能证明什么？

1. **不能唯一确认任何单一机理或决速步**：由 `cardinal_tafel_non_identifiable` 与 `localTafelSlope_not_unique_within_eps`，全部四个经典 Tafel 值均存在严格分属不同机理类的有限精度见证。
2. **不能仅凭“理想二态斜率”推断前驱中间体覆盖度可忽略**：由 `MultistepModel.threeState_zero_slope_error_example`，三态竞争体系在 $X_1$ 覆盖度高达 $2/3$ 时仍可与二态简化公式给出完全相同的斜率。
3. **即便测得完整二维极化曲面 $j(c,\eta)$ 与全部浓度反应级数，仍无法区分对偶覆盖度机理**：由 `EvidenceBounds.equal_2d_currents_indistinguishable_by_alpha_and_order` 与 `vh_duality_breaks_only_with_coverage`，任何纯电流–电位–浓度观测量均无法打破可逆 Volmer-RDS 与 Heyrovsky-饱和的对偶性。

### 5.3 八个基准机理区间的五观测量正交消歧矩阵

在 [`Main.lean`](./Main.lean) 中，对 8 个典型基准机理区间（`BenchmarkRegime`），全部 5 项观测量均通过定理 `ChemPaperLib.Electrochemistry.TafelIdentifiability.benchmarkObservables_grounded` 严格锚定到对应的微动力学扫描函数（非手工填表），并由 `benchmark_five_observable_separation` 证明该五维观测量向量对任意两个不同基准区间两两不等（参数 $M > 1, g > 0$）：

| 基准机理区间（`BenchmarkRegime`） | 标称 $\alpha_{\mathrm{app}}$（298.15 K 斜率） | 标称反应级数 $\nu_c$（恒电极电位） | 高过电位极限 $\lim_{\eta\to+\infty}\alpha_{\mathrm{app}}$ | 标称原位覆盖度 $\theta_{\mathrm{nom}}$ | 平衡吸附导数峰 $\max_\eta \frac{1}{f}\frac{\mathrm{d}\theta_{\mathrm{eq}}}{\mathrm{d}\eta}$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `volmerRDSLow`（Volmer 决速低覆盖） | $1/2$（118.3 mV/dec） | $1$ | $1/2$（电化学增长） | $\dfrac{1}{M+1} < \dfrac{1}{2}$ | $1/4$ |
| `heyrovskySat`（Heyrovsky 饱和高覆盖） | $1/2$（118.3 mV/dec） | $1$ | $1/2$（电化学增长） | $\dfrac{M}{M+1} > \dfrac{1}{2}$ | $1/4$ |
| `temkinEC`（Temkin 排斥 EC） | $1/2$（118.3 mV/dec） | $1/2$ | $0$（化学平台） | $1/2$ | $\dfrac{1}{4+g} < \dfrac{1}{4}$ |
| `ecQELow`（理想 EC 低覆盖） | $1$（59.2 mV/dec） | $1$ | $0$（化学平台） | $0$ | $1/4$ |
| `temkinVT`（Temkin 排斥 VT） | $1$（59.2 mV/dec） | $1$ | $0$（化学平台） | $1/2$ | $\dfrac{1}{4+g} < \dfrac{1}{4}$ |
| `temkinVH`（Temkin 排斥 VH） | $1$（59.2 mV/dec） | $3/2$ | $1/2$（电化学增长） | $1/2$ | $\dfrac{1}{4+g} < \dfrac{1}{4}$ |
| `vhQELow`（VH 准平衡低覆盖） | $3/2$（39.4 mV/dec） | $2$ | $1/2$（电化学增长） | $0$ | $1/4$ |
| `vtQELow`（VT 准平衡低覆盖） | $2$（29.6 mV/dec） | $2$ | $0$（化学平台） | $0$ | $1/4$ |

由 `benchmark_minimal_separating_observable` 及三项专项消歧定理（`one_twenty_mV_degeneracy_resolution`、`sixty_mV_degeneracy_resolution`、`forty_mV_degeneracy_resolution`），各主要简并簇的**最小正交消歧方案**如下：

1. **120 mV/dec 三重简并**（`volmerRDSLow` vs `heyrovskySat` vs `temkinEC`）：
   - **第一步**：测量恒电极电位反应级数 $\nu_c$（或传质校正后的高过电位斜率趋势），将 `temkinEC`（$\nu_c = 1/2$，高电位化学平台 $\alpha \to 0$）与两个 VH 区间（$\nu_c = 1$，高电位电化学增长 $\alpha \to 1/2$）彻底分离（`reactionOrder_separates_temkinEC_from_vh_irrev2`、`one_twenty_mV_degeneracy_resolution`）；
   - **第二步**：**仅比较表列五项标称观测量时**，分离 `volmerRDSLow` 与 `heyrovskySat` 须借助原位表面覆盖度表征（如 operando 光谱、氢欠电位沉积/电荷积分等），判别 $\theta < 1/2$ 与 $\theta > 1/2$（`vh_duality_breaks_only_with_coverage`）；若超出五项汇总值，在 $c = 1$ 处两者的平衡吸附导数峰位（$+\ln(M)/(2f)$ vs $-\ln(M)/(2f)$，`FrumkinModel.frumkin_equilibrium_deriv_peak_eq_iff_eta`）同样可作区分。
2. **60 mV/dec 三重简并**（`ecQELow` vs `temkinVT` vs `temkinVH`）：
   - **第一步**：反应级数 $\nu_c$ 与高过电位行为将 `temkinVH`（$\nu_c = 3/2$，$\alpha_{\infty} = 1/2$）与其余两者（$\nu_c = 1$，$\alpha_{\infty} = 0$）分离（`reactionOrder_separates_temkinVH_from_ec_and_temkinVT`）；
   - **第二步**：**仅比较表列五项标称观测量时**，`ecQELow` 与 `temkinVT` 的标称 $\alpha_{\mathrm{app}}$、标称 $\nu_c$ 与高电位平台行为一致，须依靠原位覆盖度（$\theta \approx 0$ vs $\theta \approx 1/2$）或**平衡吸附微分峰**（Langmuir $1/4$ vs 排斥 Frumkin $1/(4+g) < 1/4$）区分（`sixty_mV_degeneracy_resolution`、`equilibrium_peak_separates_langmuir_from_repulsive_frumkin`）；而在有限电位下，下一条给出的有限电位反应级数扫描同样可直接区分二者。
   - **级数相等的适用范围**：$\nu_c$ 相等只是标称（极限）结论。`sixty_mV_degeneracy_resolution` 同时证明，在有限电位下理想 EC 的级数严格小于 $1$（对任意电位 $x$ 有 $\nu_c^{\mathrm{EC}}(x) < 1$），而半覆盖 Temkin VT 的级数恰等于 $1$（$\nu_c^{\mathrm{VT}} = 1$）；因此有限电位下的级数扫描本身即可区分二者，表中相等的 $\nu_c = 1$ 是两个标称极限值。
3. **40 mV/dec 简并**（VH 准平衡 vs 中等覆盖度 Langmuir VT）：
   - 在排除传质限制的前提下，向高过电位延伸扫描即可实现渐近分离：VH 保持电化学增长（$\alpha \to \min(\beta_1,\beta_2) > 0$，$j \to +\infty$），而 VT 进入双分子复合化学平台（$\alpha \to 0$，$j \to 2 k_T$）（`forty_mV_degeneracy_resolution`、`highEta_separates_chemical_from_electrochemical_rds`、`highEta_eventually_separates_kinetic_currents`）。

### 5.4 实验判读的三条关键注意事项（均已形式化证明）

1. **恒电极电位（SHE）与恒过电位（RHE）反应级数不可混用**：表中反应级数 $\nu_c$ 均定义于**恒定电极电位**（如 SHE / Ag/AgCl）。若实验在恒定真实过电位（如 RHE 标度，随 pH 同步平移平衡电位）下测定，按 `Foundations.reactionOrder_overpotential_shift`，观测级数会系统性偏移 $-s\alpha_{\mathrm{app}}$。例如对 $s = 1$ 的氢离子反应，恒电极电位 $\nu_c = 1, \alpha = 1$ 的 EC 体系在恒 RHE 电位下表观级数为 $0$；直接将 RHE 级数代入恒电极电位判据会导致误判。
2. **解读高过电位平台前必须完成传质校正**：由 `Foundations.apparentAlpha_kouteckyLevich_tendsto_zero`，即使真实动力学是高电位电化学增长机理（如 VH），一旦受到 Koutecký–Levich 扩散极限电流 $j_L$ 限制，表观 $\alpha_{\mathrm{app}}$ 同样趋于 $0$，呈现与化学决速步（EC / VT）完全相同的假平台。因此，运用 `highEta_separates_chemical_from_electrochemical_rds` 区分化学 RDS 与电化学 RDS 之前，必须先通过旋转圆盘电极（RDE）外推或气体扩散电极确认处于动力学控制区。
3. **区分“平衡吸附导数峰”与“工况周转覆盖度导数”**：用归一化覆盖度导数峰值 $1/(4+g)$ 诊断排斥性横向相互作用（`FrumkinModel.frumkin_equilibrium_deriv_peak`、`EvidenceBounds.equilibrium_peak_separates_langmuir_from_repulsive_frumkin`）的前提是测量**平衡吸附等温线**（无显著法拉第周转的吸附扫描，如慢速循环伏安或无催化周转的电化学吸附峰）。在存在法拉第周转的工况 EC 状态下，由 `ECModel.ecIrrev2Theta_deriv_peak_lt_quarter`，即使表面为完全理想的 Langmuir 表面（$g = 0$），工况归一化导数也严格小于 $1/4$；将工况覆盖度导数误作平衡峰会错误夸大排斥系数 $g$。

---

## 6. 文献溯源与模块验证清单

### 6.1 文献溯源与本形式化工作的边界划分

本库中的物理模型设定与若干核心电化学洞见源自以下经典文献，而本文所列全部 239 条定量不等式、精确恒等式、三层碰撞见证、正过电位自洽窗口与五观测量消歧定理均为在本 Lean 4 库中新近构造并经内核验证的形式化证明结果：

1. **Shinagawa, T., Garcia-Esparza, A. T. & Takanabe, K.** *Insight on Tafel slopes from a microkinetic analysis of aqueous electrocatalysis for energy conversion.* **Scientific Reports** 5, 13801 (2015).
   - *文献贡献*：系统剖析了 HER/OER 微动力学中覆盖度演化引起的 Tafel 斜率弯曲（如 30/40/60/120 mV/dec 随覆盖度的过渡）及高覆盖度 Heyrovsky 给出 120 mV/dec 的现象。
   - *本库形式化推进*：将全耦合 VH/EC/VT 稳态解、凸组合恒等式、精确 2D 可逆 VH 对偶定理（`vh_duality_breaks_only_with_coverage`）及正过电位自洽窗口（`consistent_window_ec_60`、`consistent_window_vh_40`）推进为严格机器证明，并补齐了无硬编码斜率的 12 条假设台账。
2. **Fletcher, S.** *Tafel slopes from first principles.* **Journal of Solid State Electrochemistry** 13, 537–549 (2009).
   - *文献贡献*：以第一性原理速率常数与基元步骤分析阐明了多步反应与耦合稳态机制下经典 Tafel 斜率的推导与适用边界。
   - *本库形式化推进*：以 Lean 4 实分析严格形式化了耦合二次 VT 隐函数求导与 $k_T \to 0^+$ 收敛桥、多步竞争三态对二态的精确误差恒等式及 $\theta_1 = 2/3$ 零斜率误差反例。
3. **Marshall, A. T. & Vaisson-Béthune, L.** *Avoid the quasi-equilibrium assumption when evaluating the electrocatalytic oxygen evolution reaction mechanism by Tafel slope analysis.* **Electrochemistry Communications** 61, 23–26 (2015).
   - *文献贡献*：指出在电催化动力学分析中盲目套用准平衡假设会掩盖稳态耦合与中间体竞争效应，导致斜率归属失真。
   - *本库形式化推进*：在 Tier A 与 Tier B 的严格区分下，定量刻画了偏离准平衡的精确缺口（`drop_quasiEquilibrium_vh_gap`、`vtSteadyTheta_qe_error_bound`、`tafel_30_from_vt_coupled_assumptions`），并证明了非平衡工况下 EC 覆盖度导数峰严格低于 $1/4$（`ecIrrev2Theta_deriv_peak_lt_quarter`）。
4. **Koper, M. T. M.** *Theory of multiple proton–electron transfer reactions and its implications for electrocatalysis.* **Chemical Science** 4, 2710–2723 (2013).
   - *文献贡献*：阐明了多步质子–电子耦合转移中的热力学与动力学关联、非对称传递系数以及电位标度对表观动力学参数的影响。
   - *本库形式化推进*：形式化了一般多步二态模型化学计量下界（`twoStateMultistep_stoich_lower_bound`）、非对称能垒引发的 40 mV/dec 碰撞（`exact_40_three_way_collision`）及恒电极电位与恒过电位反应级数精确偏移恒等式（`reactionOrder_overpotential_shift`）。
5. **Conway, B. E. & Salomon, M.** *Electrochemical reaction orders: Applications to the hydrogen- and oxygen-evolution reactions.* **Electrochimica Acta** 9, 1599–1615 (1964).
   - *文献贡献*：奠定了利用 Frumkin–Temkin 吸附等温线、横向排斥相互作用及反应级数联合诊断电催化机理的经典框架。
   - *本库形式化推进*：严格证明了 $g > -4$ 下 Frumkin 逆函数的全局 $(4+g)^{-1}$-Lipschitz 性质、BEP 排斥锚定恒等式（`frumkin_matched_coverage_anchor`）、Temkin 窗口定量误差界（`frumkin_temkin_window`）、耦合非平衡 Frumkin EC 收敛桥以及基于 5 项观测量的 8 区间完全分离定理（`benchmark_five_observable_separation`）。

### 6.2 10 模块验证清单与复现命令

全部 10 个模块均在零 `sorry`、零自定义公理的条件下通过 Lean 4 内核编译与公理审计（公理集合均为 Lean 标准三公理 `propext`、`Classical.choice`、`Quot.sound`）：

| # | 模块文件 | 分层 | 核心职责 | 公开已验证定理数 | 公理审计状态 |
| :--- | :--- | :--- | :--- | :---: | :--- |
| 1 | [`Foundations.lean`](./Foundations.lean) | 基础层 | 对数导数定义、298.15 K 标定、逆反应修正、Koutecký–Levich 传质、RHE/SHE 反应级数偏移 | 36 | `standard_only` |
| 2 | [`VHModel.lean`](./VHModel.lean) | Tier A | 全耦合可逆/不可逆 Volmer–Heyrovsky 稳态解、凸组合公式、高过电位极限 | 25 | `standard_only` |
| 3 | [`ECModel.lean`](./ECModel.lean) | Tier A | 全耦合可逆/不可逆 EC 稳态解、严格单调性、化学平台、工况覆盖度导数上界 $< 1/4$ | 23 | `standard_only` |
| 4 | [`VTModel.lean`](./VTModel.lean) | Tier A | 全耦合二次 Volmer–Tafel 稳态解、隐函数求导、$k_T \to 0^+$ 准平衡收敛桥 | 19 | `standard_only` |
| 5 | [`FrumkinModel.lean`](./FrumkinModel.lean) | Tier B | Frumkin 全局 $(4+g)^{-1}$-Lipschitz 逆映射、BEP 排斥锚定、Temkin 窗口、耦合 EC 收敛桥 | 46 | `standard_only` |
| 6 | [`MultistepModel.lean`](./MultistepModel.lean) | Tier B | 二态多步通式、三态竞争精确误差恒等式、$\theta_1 = 2/3$ 零斜率误差反例 | 18 | `standard_only` |
| 7 | [`AssumptionLedger.lean`](./AssumptionLedger.lean) | 综合层 | 12 条显式假设谓词、充分误差界、热力学自洽正过电位窗口、单假设移除失效定理 | 21 | `standard_only` |
| 8 | [`NonUniqueness.lean`](./NonUniqueness.lean) | 综合层 | 可逆 VH 2D 对偶性、120/60/40 mV/dec 精确三路碰撞、四经典斜率 $\varepsilon$-不可辨识总定理 | 18 | `standard_only` |
| 9 | [`EvidenceBounds.lean`](./EvidenceBounds.lean) | 综合层 | 不可逆与可逆修正证伪上界、2D 电流不可区分性、反应级数/高电位/覆盖度/平衡峰消歧定理 | 24 | `standard_only` |
| 10 | [`Main.lean`](./Main.lean) | 入口总汇 | 8 基准区间五观测量接地、全对分离定理、最小区分观测量定理、核心证据总结 | 9 | `standard_only` |
| | **合计** | | **完整 Tafel 斜率可辨识性形式化库** | **239** | **100% `standard_only`** |

**本地复现构建与公理审计命令**（在仓库根目录执行）：

```bash
# 1. 严格模式构建全部 10 个模块（零 warning、零 sorry）
lake --wfail build +ChemPaperLib.Electrochemistry.TafelIdentifiability.Main

# 2. 对入口模块（或任意子模块）中显式列出的公开定理执行 standard_only 内核公理审计
scripts/verify_axioms.sh --profile standard_only \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.Main \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.vh_duality_breaks_only_with_coverage \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.sixty_mV_degeneracy_resolution \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.forty_mV_degeneracy_resolution \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.one_twenty_mV_degeneracy_resolution \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.tafel_evidence_summary \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.modelAssumptions_bridge \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.benchmarkObservables_grounded \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.benchmark_five_observable_separation \
  ChemPaperLib.Electrochemistry.TafelIdentifiability.benchmark_minimal_separating_observable
```

> 注：`scripts/verify_axioms.sh --profile standard_only <Module> <Decl1> [Decl2 ...]` 按定义模块逐条核验显式传入的定理 FQN；对其余 9 个子模块的全部公开定理按同格式逐模块执行即可完整复现全部 239 条 `standard_only` 核验结果。

---

**署名**：由 `Gemini, Claude, GPT, Keqin Hu`（`Oasis Era`，`hkq@lvzhou.tech`）合作形式化与审阅，人类学术责任由 `Keqin Hu` 承担。随 FormalChem 以 Apache-2.0 许可发布。
