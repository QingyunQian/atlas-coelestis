# Tafel Slope Mechanism Identifiability: Assumption Ledger, Non-Uniqueness Atlas, and Experimental Evidence Strength

**English** | [中文主报告](./README.zh-CN.md)

> **Formal Verification Scope**: Lean 4 + Mathlib · 10 modules · **239** verified public theorems · `standard_only` kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) · zero `sorry`

---

## 1. Executive Question & Core Takeaways

Across hydrogen evolution (HER), oxygen evolution (OER), and $\mathrm{CO_2}$ reduction ($\mathrm{CO_2RR}$), measured Tafel slopes—commonly quoted by their nominal room-temperature cardinal values **120 / 60 / 40 / 30 mV/dec**—are routinely used to assign rate-determining steps (RDS) and reaction pathways. Mathematically, however, the map from microkinetic mechanism to Tafel slope is far from injective:

- **Distinct reaction mechanisms, surface-coverage regimes, lateral interactions, and mass-transport distortions rigorously produce identical Tafel slopes.** At $298.15\ \mathrm{K}$ (CODATA 2018 constants, $f = F/(RT)$), the cardinal slopes corresponding to apparent transfer coefficients $\alpha_{\mathrm{app}} \in \{1/2,\, 1,\, 3/2,\, 2\}$ are approximately **118.3 / 59.2 / 39.4 / 29.6 mV/dec** ($\approx 118.32 / 59.16 / 39.44 / 29.58\text{ mV/dec}$), formally bracketed in [`Foundations.lean`](./Foundations.lean) (`room_temp_tafel_120_bounds`, `room_temp_decadeVoltage_bounds`, `room_temp_tafel_40_bounds`, `room_temp_tafel_30_bounds`).
- **Central Question**: Derived strictly from first-principles microkinetics, exactly which hidden assumptions underlie each cardinal Tafel slope? What can a single Tafel slope (or even an entire 2D polarization surface $j(c,\eta)$) rigorously falsify, what can it never prove, and what minimal orthogonal measurements resolve each degeneracy?

### First-Principles Derivation Guarantee & Two-Tier Model Architecture

No Tafel slope is hardcoded in any kinetic or derivative definition in this library. Every apparent transfer coefficient $\alpha_{\mathrm{app}}$, local Tafel slope $b_{\mathrm{loc}}$, and reaction order $\nu_c$ is derived via Lean real-analysis differentiation (`HasDerivAt`) of steady-state current functions solved from site conservation and elementary kinetic rate laws (the 8-regime coordinate record in `Main.lean` serves solely as indexed data proved equal to the underlying microkinetic limits/operating points by `benchmarkObservables_grounded`). Models are explicitly separated into two tiers:

| Tier | Modules | Modeling Paradigm | Physical Scope & Rigorous Bridges |
| :--- | :--- | :--- | :--- |
| **Tier A (Fully Coupled Steady-State Models)** | [`VHModel.lean`](./VHModel.lean), [`ECModel.lean`](./ECModel.lean), [`VTModel.lean`](./VTModel.lean) | Steady-state coverage $\theta_{\mathrm{ss}}(c,\eta)$ and net current $j(c,\eta)$ solved directly from surface site conservation and elementary rate balance | No pre-assumed quasi-equilibrium or low-coverage limit. Volmer–Heyrovsky (VH) and electrochemical–chemical (EC) models include full reversibility and thermodynamic consistency; Volmer–Tafel (VT) solves the coupled quadratic site balance and proves exact convergence to the quasi-equilibrium limit as $k_T \to 0^+$. |
| **Tier B (Explicitly Typed Conditional Models)** | [`FrumkinModel.lean`](./FrumkinModel.lean), [`MultistepModel.lean`](./MultistepModel.lean) | Quasi-equilibrium (`FrumkinQEA`, `EffectiveTwoStatePreEquilibrium`, `ThreeStateCompetitivePreEquilibrium`) and Brønsted–Evans–Polanyi (`BEPLateralModulation`) assumptions carried as explicit typed predicates | Approximations are surfaced in theorem signatures rather than hidden in prose. On the repulsive/ideal domain $g \ge 0,\ \gamma, \gamma_1 \in [0,1]$, Frumkin EC includes existence/uniqueness of the coupled non-equilibrium steady state and convergence to Frumkin quasi-equilibrium as $k_c \to 0^+$; multistep competitive adsorption provides exact error identities and a zero-slope-error counterexample comparing 3-state vs. 2-state reductions. |

### Three Core Results

1. **Complete Assumption Ledger** ([`AssumptionLedger.lean`](./AssumptionLedger.lean)): Formalizes all **12** kinetic and thermodynamic assumption predicates behind the 120 / 60 / 40 / 30 mV/dec benchmarks, with explicit sufficiency bounds, thermodynamically consistent positive-overpotential window theorems, and single-assumption failure modes. Notably, **neither ideal EC 60 mV/dec nor ideal/coupled VT 30 mV/dec requires a symmetric barrier ($\beta = 1/2$)**.
2. **Three-Tier Non-Uniqueness Atlas** ([`NonUniqueness.lean`](./NonUniqueness.lean)): Establishes (i) a global 2D polarization-surface identity between thermodynamically consistent reversible Volmer-RDS and Heyrovsky-saturation regimes, (ii) exact finite-point 3-way collisions at 120, 60, and 40 mV/dec (plus a 2-way collision at 30 mV/dec), and (iii) $\varepsilon$-precision non-identifiability across all four cardinal slopes.
3. **Falsification Boundaries & Five-Observable Resolution** ([`EvidenceBounds.lean`](./EvidenceBounds.lean), [`Main.lean`](./Main.lean)): While a single Tafel slope **cannot confirm** any unique mechanism, it **rigorously falsifies** specific model classes within declared domains and back-reaction-adjusted thresholds $U + n\delta/(1-\delta)$. Across 8 benchmark regimes, a grounded 5-observable tuple (nominal $\alpha_{\mathrm{app}}$, nominal reaction order $\nu_c$, high-$\eta$ $\alpha_{\mathrm{app}}$ limit, operando coverage $\theta$, and equilibrium adsorption derivative peak) achieves complete pairwise separation (`benchmark_five_observable_separation`), with minimal separating observables identified for every degenerate cluster (`benchmark_minimal_separating_observable`).

---

## 2. First-Principles Microkinetic Architecture

### 2.1 Logarithmic-Derivative Observables & 298.15 K Calibration (`Foundations.lean`)

With the inverse-voltage scale $f = F/(RT) > 0$ (dimension $\mathrm{V}^{-1}$, so that $f\eta$ is the dimensionless overpotential), [`Foundations.lean`](./Foundations.lean) defines:

- **Decade voltage** (`Foundations.decadeVoltage`): $\Delta E_{\mathrm{dec}} = \ln(10)/f$;
- **Apparent transfer coefficient** (`Foundations.apparentAlpha`):
  $$\alpha_{\mathrm{app}}(f, j, \eta) := \frac{1}{f}\,\frac{j'(\eta)}{j(\eta)} = \frac{1}{f}\,\frac{\mathrm{d}\ln j}{\mathrm{d}\eta}$$
- **Local Tafel slope** (`Foundations.localTafelSlope`):
  $$b_{\mathrm{loc}}(f, j, \eta) := \frac{\ln 10}{f\,\alpha_{\mathrm{app}}(f, j, \eta)} = \frac{\Delta E_{\mathrm{dec}}}{\alpha_{\mathrm{app}}(f, j, \eta)}$$
  Theorem `ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations.hasDerivAt_log10Current_eq_inv_localTafelSlope` verifies $\mathrm{d}(\log_{10} j)/\mathrm{d}\eta = b_{\mathrm{loc}}^{-1}$ whenever $j(\eta) > 0$ and $j'(\eta) > 0$.
- **Reaction order** (`Foundations.reactionOrder`): $\nu_c(j, c, \eta) := \frac{c}{j(c,\eta)}\,\frac{\partial j(c,\eta)}{\partial c}$.

Using CODATA 2018 constants ($F = 96485.33212\ \mathrm{C\cdot mol^{-1}}$, $R = 8.314462618\ \mathrm{J\cdot mol^{-1}\cdot K^{-1}}$, $T = 298.15\ \mathrm{K}$), the four cardinal values are calibrated with machine-checked bounds:

| Textbook Label | Exact $\alpha_{\mathrm{app}}$ | Exact Scaling (`Foundations`) | Verified 298.15 K Bracket (V/dec) | Approximate Calibration (mV/dec) |
| :--- | :--- | :--- | :--- | :--- |
| **120 mV/dec** | $1/2$ | $2\,\Delta E_{\mathrm{dec}}$ (`cardinal_tafel_120`) | $(0.1182,\, 0.1184)$ (`room_temp_tafel_120_bounds`) | **$\approx$ 118.3** |
| **60 mV/dec** | $1$ | $\Delta E_{\mathrm{dec}}$ (`cardinal_tafel_60`) | $(0.0591,\, 0.0592)$ (`room_temp_decadeVoltage_bounds`) | **$\approx$ 59.2** |
| **40 mV/dec** | $3/2$ | $\frac{2}{3}\,\Delta E_{\mathrm{dec}}$ (`cardinal_tafel_40`) | $(0.0394,\, 0.0395)$ (`room_temp_tafel_40_bounds`) | **$\approx$ 39.4** |
| **30 mV/dec** | $2$ | $\frac{1}{2}\,\Delta E_{\mathrm{dec}}$ (`cardinal_tafel_30`) | $(0.02955,\, 0.02960)$ (`room_temp_tafel_30_bounds`) | **$\approx$ 29.6** |

The mV/dec entries are approximations of $\Delta E_{\mathrm{dec}}/\alpha_{\mathrm{app}}$; with the CODATA 2018 constants above the exact decimal values are about 118.32 / 59.16 / 39.44 / 29.58 mV/dec, and only the bracketed V/dec intervals are machine-checked.

Three general calculus identities in [`Foundations.lean`](./Foundations.lean) govern experimental distortions throughout the library:

1. **Reversible back-reaction inflation** (`Foundations.apparentAlpha_reverse_correction`): For any net current factoring as $j(\eta) = j_+(\eta)(1 - e^{-nf\eta})$ ($n > 0, \eta > 0$),
   $$\alpha_{\mathrm{app}}(j) = \alpha_{\mathrm{app}}(j_+) + \frac{n e^{-nf\eta}}{1 - e^{-nf\eta}}$$
   The additive back-reaction term is strictly positive (`reverse_correction_pos`), systematically inflating $\alpha_{\mathrm{app}}$ (lowering the apparent Tafel slope), and stays $\le \varepsilon$ whenever $e^{-nf\eta} \le \varepsilon/(n+\varepsilon)$ (`reverse_correction_le_of_exp_le`).
2. **Koutecký–Levich mass-transport attenuation** (`Foundations.apparentAlpha_kouteckyLevich`, `apparentAlpha_kouteckyLevich_eq_ratio`): For $j_{\mathrm{KL}}(\eta) = j_k(\eta) j_L/(j_k(\eta) + j_L)$,
   $$\alpha_{\mathrm{app}}(j_{\mathrm{KL}}) = \frac{j_L}{j_k(\eta) + j_L}\,\alpha_{\mathrm{app}}(j_k) = \left(1 - \frac{j_{\mathrm{KL}}(\eta)}{j_L}\right)\alpha_{\mathrm{app}}(j_k)$$
   Mass transport strictly deflates $\alpha_{\mathrm{app}}$ (`apparentAlpha_kouteckyLevich_lt`), driving $\alpha_{\mathrm{app}}(j_{\mathrm{KL}}) \to 0$ whenever $j_k \to +\infty$ with bounded $\alpha_{\mathrm{app}}(j_k)$ (`apparentAlpha_kouteckyLevich_tendsto_zero`).
3. **Constant electrode potential vs. constant overpotential reaction-order shift** (`Foundations.reactionOrder_overpotential_shift`): When Nernstian equilibrium shifts the electrode-potential coordinate by $-(s/f)\ln(c/c_{\mathrm{eq}})$ along a constant true-overpotential path (e.g., constant RHE vs. constant SHE),
   $$\nu_c\big|_{\text{const } \eta_{\mathrm{true}}} = \nu_c\big|_{\text{const } E} - s\,\alpha_{\mathrm{app}}$$

### 2.2 Tier A: Fully Coupled Steady-State Microkinetic Models

#### 1) Volmer–Heyrovsky (`VHModel.lean`)

Two sequential $1\mathrm{e}^-$ steps with Butler–Volmer rates $k_{i+}(\eta) = k_{i+}^0 e^{\beta_i f\eta}$ and $k_{i-}(\eta) = k_{i-}^0 e^{-(1-\beta_i)f\eta}$ ($0 < \beta_1, \beta_2 < 1$):
$$r_1 = c k_{1+}(1-\theta) - k_{1-}\theta, \qquad r_2 = c k_{2+}\theta - k_{2-}(1-\theta)$$
Rate balance $r_1 = r_2$ uniquely fixes $\theta_{\mathrm{ss}} = (c k_{1+} + k_{2-})/D_{\mathrm{rev}} \in (0,1)$ (`vhSteadyTheta_mem_Ioo`, `vhSteadyTheta_unique`), where $D_{\mathrm{rev}} = c k_{1+} + k_{1-} + c k_{2+} + k_{2-}$. Under thermodynamic consistency $c_{\mathrm{eq}}^2 k_{1+}^0 k_{2+}^0 = k_{1-}^0 k_{2-}^0$ (`VHParams.ThermodynamicallyConsistent`), $j_{\mathrm{ss}}(c_{\mathrm{eq}}, 0) = 0$ (`vhSteadyCurrent_eq_zero_at_eq`) and the current factors cleanly into the $2\mathrm{e}^-$ reverse factor $1 - e^{-2f\eta}$ (`vhSteadyCurrent_factor_backReaction`, `apparentAlpha_vhSteadyCurrent_of_consistent`).

On the irreversible-step-2 branch ($k_{2-} = 0$, $D_{\mathrm{irr}} = c k_{1+} + k_{1-} + c k_{2+}$), exact differentiation yields a **convex-combination identity** (`apparentAlpha_vhIrrev2Current`, `reactionOrder_vhIrrev2Current`):
$$\alpha_{\mathrm{app}}^{\mathrm{VH,irr2}} = \frac{c k_{1+}\,\beta_2 + k_{1-}\,(1 + \beta_2) + c k_{2+}\,\beta_1}{c k_{1+} + k_{1-} + c k_{2+}}, \qquad \nu_c^{\mathrm{VH,irr2}} = 1 + \frac{k_{1-}}{c k_{1+} + k_{1-} + c k_{2+}}$$
At high overpotential, both irreversible and thermodynamically consistent reversible VH branches converge to $\min(\beta_1, \beta_2)$ (`apparentAlpha_vhIrrev2Current_tendsto_atTop`, `apparentAlpha_vhSteadyCurrent_tendsto_atTop`), while $j_{\mathrm{irr2}} \to +\infty$ (`vhIrrev2Current_tendsto_atTop`).

#### 2) Electrochemical–Chemical (`ECModel.lean`)

A reversible $1\mathrm{e}^-$ adsorption step followed by a potential-independent chemical step: $r_1 = c k_{1+}(1-\theta) - k_{1-}\theta$ and $r_2 = k_c\theta - k_{c-}(1-\theta)$. Thermodynamic consistency $c_{\mathrm{eq}} k_{1+}^0 k_c = k_{1-}^0 k_{c-}$ yields $j_{\mathrm{ss}}(c_{\mathrm{eq}}, 0) = 0$ and the exact $1 - e^{-f\eta}$ back-reaction factorization (`ecSteadyCurrent_factor_backReaction`, `apparentAlpha_ecSteadyCurrent_of_consistent`).

On the irreversible-chemical branch ($k_{c-} = 0$, $j = k_c \theta_{\mathrm{irr2}}$), exact differentiation yields (`apparentAlpha_ecIrrev2Current`, `reactionOrder_ecIrrev2Current`):
$$\alpha_{\mathrm{app}}^{\mathrm{EC,irr2}} = \frac{k_{1-} + k_c\beta_1}{c k_{1+} + k_{1-} + k_c}, \qquad \nu_c^{\mathrm{EC,irr2}} = 1 - \theta_{\mathrm{irr2}}$$
Here $\alpha_{\mathrm{app}}^{\mathrm{EC,irr2}}$ is strictly antitone in $\eta$ (`apparentAlpha_ecIrrev2Current_strictAnti`), while $j \to k_c$ and $\alpha_{\mathrm{app}} \to 0$ as $\eta \to +\infty$ (`ecIrrev2Current_tendsto_plateau`, `apparentAlpha_ecIrrev2Current_tendsto_zero`). Furthermore, `ECModel.hasDerivAt_ecIrrev2Theta` and `ECModel.ecIrrev2Theta_deriv_peak_lt_quarter` prove that under operating turnover ($k_c > 0$),
$$\frac{1}{f}\,\frac{\mathrm{d}\theta_{\mathrm{irr2}}}{\mathrm{d}\eta} = \theta(1-\theta)\,\frac{k_{1-} + k_c\beta_1}{k_{1-} + k_c} < \frac{1}{4}$$
even for a strictly ideal Langmuir surface ($g = 0$).

#### 3) Volmer–Tafel (`VTModel.lean`)

Reversible $1\mathrm{e}^-$ discharge coupled to bimolecular chemical recombination satisfies the quadratic steady-state residual (`vtBalanceResidual`):
$$c k_{1+}(\eta)(1-\theta) - k_{1-}(\eta)\theta - 2 k_T \theta^2 = 0$$
Its unique root in $(0,1)$ (`vtSteadyTheta_solves_balance`, `vtSteadyTheta_mem_Ioo`, `vtSteadyTheta_unique`) is $\theta_{\mathrm{ss}} = 2a / \big[(a+b) + \sqrt{(a+b)^2 + 8 k_T a}\big]$ ($a = c k_{1+}$, $b = k_{1-}$). Implicit differentiation (`hasDerivAt_vtSteadyTheta`) gives the exact coupled apparent transfer coefficient (`apparentAlpha_vtSteadyCurrent`):
$$\alpha_{\mathrm{app}}^{\mathrm{VT,ss}} = \frac{2\big[\beta_1 c k_{1+}(1-\theta_{\mathrm{ss}}) + (1-\beta_1)k_{1-}\theta_{\mathrm{ss}}\big]}{\theta_{\mathrm{ss}}\big(4 k_T \theta_{\mathrm{ss}} + c k_{1+} + k_{1-}\big)}$$
Comparing against the Langmuir quasi-equilibrium coverage $\theta_{\mathrm{QE}} = a/(a+b)$ (`vtQETheta`), the module establishes a rigorous coupled-to-QE bridge:
- Strictly $\theta_{\mathrm{ss}} < \theta_{\mathrm{QE}}$ (`vtSteadyTheta_lt_qe`) with explicit bound $\theta_{\mathrm{QE}} - \theta_{\mathrm{ss}} \le \frac{2 k_T}{c k_{1+} + k_{1-}}$ (`vtSteadyTheta_qe_error_bound`);
- As $k_T \to 0^+$, $\theta_{\mathrm{ss}} \to \theta_{\mathrm{QE}}$ and $\alpha_{\mathrm{app}}^{\mathrm{VT,ss}} \to 2(1 - \theta_{\mathrm{QE}})$ (`vtSteadyTheta_qe_tendsto`, `vtSteadyAlpha_qe_tendsto`);
- As $\eta \to +\infty$, $\theta_{\mathrm{ss}} \to 1$, $j_{\mathrm{ss}} \to 2 k_T$, and $\alpha_{\mathrm{app}}^{\mathrm{VT,ss}} \to 0$ (`vtSteadyTheta_tendsto_one_atTop`, `vtSteadyCurrent_tendsto_plateau`, `apparentAlpha_vtSteadyCurrent_tendsto_zero`).

### 2.3 Tier B: Non-Ideal Frumkin–Temkin / BEP & Multistep Competitive Models

#### 1) Frumkin Isotherm, BEP Repulsion Anchoring & Coupled Bridge (`FrumkinModel.lean`)

For lateral interaction coefficient $g > -4$ ($g > 0$ repulsive; $g = 0$ recovers Langmuir via `frumkinTheta_eq_langmuir_of_g_zero`), the Frumkin chemical potential function $\Phi_g(\theta) = \ln(\theta/(1-\theta)) + g\theta$ has derivative $\Phi_g'(\theta) = \frac{1}{\theta(1-\theta)} + g \ge 4 + g > 0$ (`frumkinPhi_deriv_ge`), yielding:

- **Global $(4+g)^{-1}$-Lipschitz inverse**: $\Phi_g : (0,1) \to \mathbb{R}$ is strictly increasing and bijective (`frumkinPhi_existsUnique`), with globally $(4+g)^{-1}$-Lipschitz inverse $\Phi_g^{-1}$ (`frumkinPhiInv_lipschitz`). The equilibrium adsorption derivative peaks at $1/(4+g)$ if and only if $\theta = 1/2$ (`frumkin_equilibrium_deriv_peak`, `frumkin_equilibrium_deriv_peak_eq_iff_eta`):
  $$\frac{1}{f}\,\frac{\partial\theta_{\mathrm{F}}}{\partial\eta} = c\,\frac{\partial\theta_{\mathrm{F}}}{\partial c} = \frac{\theta_{\mathrm{F}}(1-\theta_{\mathrm{F}})}{1 + g\theta_{\mathrm{F}}(1-\theta_{\mathrm{F}})} \le \frac{1}{4+g}$$
- **BEP lateral modulation & repulsion anchoring identity**: Under `BEPLateralModulation` ($\exp(\gamma g \theta)$, $\gamma \in [0,1]$), the modulated adsorbate activity $a_{\mathrm{F}} = \theta_{\mathrm{F}} e^{\gamma g \theta_{\mathrm{F}}}$ has logarithmic response $R_g(\theta) = \frac{(1-\theta) + \gamma g\theta(1-\theta)}{1 + g\theta(1-\theta)}$ (`frumkinResponse`). This unifies all three Frumkin kinetics:
  - Frumkin EC: $\alpha = \nu_c = R_g(\theta_{\mathrm{F}})$ (`apparentAlpha_frumkinECCurrent`, `reactionOrder_frumkinECCurrent`);
  - Frumkin VT: $\alpha = \nu_c = 2 R_g(\theta_{\mathrm{F}})$ (`apparentAlpha_frumkinVTCurrent`, `reactionOrder_frumkinVTCurrent`);
  - Frumkin VH: $\alpha = \beta_2 + R_g(\theta_{\mathrm{F}})$, $\nu_c = 1 + R_g(\theta_{\mathrm{F}})$ (`apparentAlpha_frumkinVHCurrent`, `reactionOrder_frumkinVHCurrent`).

  Comparing against the ideal Langmuir response $1 - \theta$ at the **same** coverage yields the exact **repulsion anchoring identity** (`FrumkinModel.frumkin_matched_coverage_anchor`):
  $$R_g(\theta) - (1-\theta) = \frac{g\theta(1-\theta)\big[\gamma - (1-\theta)\big]}{1 + g\theta(1-\theta)}$$
  Thus repulsive interactions ($g > 0$) pull $\alpha_{\mathrm{app}}$ **down** whenever $\theta < 1 - \gamma$ and **up** whenever $\theta > 1 - \gamma$, pinning the response across the intermediate Temkin window $\theta \in [\delta, 1-\delta]$ near $\gamma$ (EC), $2\gamma$ (VT), and $\beta_2 + \gamma$ (VH) (`frumkin_temkin_window`). At symmetric half coverage ($\theta = 1/2, \gamma = 1/2$), the values $\alpha_{\mathrm{EC}} = 1/2$, $\alpha_{\mathrm{VT}} = 1$, and $\alpha_{\mathrm{VH}} = \beta_2 + 1/2$ hold identically for all $g > -4$ (`frumkin_alpha_half_coverage_symmetric`).
- **Coupled non-equilibrium Frumkin EC bridge**: For $g \ge 0$ and $\gamma, \gamma_1 \in [0,1]$, the coupled steady-state balance $\frac{\theta}{1-\theta}e^{g\theta} + \frac{k_c}{k_{1-}}\frac{\theta}{1-\theta}e^{(1+\gamma-\gamma_1)g\theta} = c K_1$ admits a unique root $\theta_{\mathrm{coupled}} \in (0,1)$ (`frumkin_coupled_ec_existsUnique`, `frumkinCoupledECTheta_spec`) that converges to $\Phi_g^{-1}(\ln(c K_1))$ as $k_c \to 0^+$ (`frumkin_coupled_ec_tendsto_qe`).

#### 2) Two-State vs. Three-State Competitive Multistep Pre-Equilibria (`MultistepModel.lean`)

For an effective two-state pre-equilibrium (`EffectiveTwoStatePreEquilibrium`) with $n_p$ pre-transferred electrons, $m_p$ solution species, $q \ge 1$ terminal adsorbates entering an RDS with $n_r \in \{0,1\}$ electrons and $m_r$ solution species (`apparentAlpha_twoStateMultistep`, `reactionOrder_twoStateMultistep`):
$$\alpha_{\mathrm{app}} = n_r\beta + q n_p(1 - \theta) < q n_p + n_r, \qquad \nu_c = m_r + q m_p(1 - \theta)$$
When a competing precursor intermediate $X_1$ occupies sites ($*\rightleftharpoons X_1 \rightleftharpoons X_2$, `ThreeStateCompetitivePreEquilibrium`, step weights $a = c K_{10} e^{f\eta}$ and $b = c K_{20} e^{f\eta}$), the exact deviation from the two-state approximation satisfies (`threeState_vs_twoState_alpha_diff`, `threeState_vs_twoState_alpha_le`):
$$\left|\alpha_{\mathrm{app}}^{\text{3-state}} - \left(n_r\beta + \frac{2q}{1+ab}\right)\right| = \frac{q\, a\, |ab - 1|}{(1+ab)(1+a+ab)} \le q\,\theta_1$$
Crucially, **zero slope discrepancy does not imply negligible precursor coverage**: at $ab = 1$, the slope difference vanishes identically while $\theta_1 \ge 1/2 \iff a \ge 2$ (`threeState_zero_slope_error_with_large_theta1`). The explicit counterexample `threeState_zero_slope_error_example` ($a = 4, b = 1/4$) achieves exact zero slope error with $\theta_1 = 2/3, \theta_2 = 1/6, \theta_V = 1/6$.

---

## 3. Complete Assumption Ledger

[`AssumptionLedger.lean`](./AssumptionLedger.lean) encodes all **12** typed assumption predicates underlying textbook Tafel analysis, pairing each with sufficiency bounds, thermodynamically consistent positive-overpotential window theorems, and single-assumption failure modes:

| # | Lean Predicate (`AssumptionLedger.*`) | Physical Meaning & Condition | Cardinal Slopes Requiring It | Sufficiency / Consistent-Window Theorems (FQN) | Single-Assumption Removal Failure Mode (FQN) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `SymmetricBarrier β` | Symmetric electron-transfer barrier: $\beta = 1/2$ | **120** (Volmer / Heyrovsky-sat), **40** (VH), **60** (Temkin-VH); **NOT required by ideal EC 60 or ideal/coupled VT 30** | `tafel_120_from_volmer_assumptions`, `tafel_120_from_heyrovsky_sat_assumptions`, `tafel_120_from_highCoverage_vh`, `tafel_40_from_vh_assumptions`, `tafel_60_from_temkin_vh_assumptions` | Single-step BV shifts off $1/2$; equal-barrier VH high/low-$\eta$ limits shift to $\beta \neq 1/2$ and $1+\beta \neq 3/2$ (`AssumptionLedger.drop_symmetricBarrier_shifts_singleStep_and_vh_limit`) |
| 2 | `IdealLangmuir g` | Zero lateral interaction: $g = 0$ | **30** (ideal VT), **40** (ideal VH), **60** (ideal EC); Temkin 60/120 require its negation ($g > 0$) | `idealLangmuir_reduces_frumkin_to_langmuir` ($g=0$ reduces Frumkin to Langmuir) | Under repulsion ($g > 0$), matched-coverage VT equals $2(1-\theta)$ iff $\theta = 1-\gamma$; otherwise $\alpha < 2(1-\theta)$ for $\theta < 1-\gamma$ and $\alpha > 2(1-\theta)$ for $\theta > 1-\gamma$ (`AssumptionLedger.drop_idealLangmuir_matched_coverage_vt`, `nonideal_repulsive_vt_matches_ideal_iff`) |
| 3 | `LowCoverageBound θ ε` | Dilute adsorbate coverage: $\theta_{\mathrm{QE}} \le \varepsilon$ (the bounded quantity is the **quasi-equilibrium** coverage $\theta_{\mathrm{QE}}$, not the steady-state coverage) | **30** (ideal VT and coupled VT) | `tafel_30_from_vt_assumptions` (single budget, error $\le 2\varepsilon$); `tafel_30_from_vt_coupled_assumptions` couples **two independent conditions**, $\theta_{\mathrm{QE}} \le \varepsilon$ **and** the turnover/exchange budget $\dfrac{4 k_T}{c\,k_{1+} + k_{1-}} \le \tau$, where $\tau > 0$ is a second prescribed tolerance bounding the steady-state departure from $\theta_{\mathrm{QE}}$ (error $\le 2(\varepsilon + \tau)$) | Finite coverage linearly bends VT QE downward: $2 - \alpha = 2\theta > 0$ (`AssumptionLedger.drop_lowCoverage_bends_vt_qe`), reaching 40 mV/dec at $\theta = 1/4$ and 60 mV/dec at $\theta = 1/2$ |
| 4 | `HighCoverageBound θ ε` | Saturated adsorbate coverage: $1 - \theta \le \varepsilon$ | **120** (Heyrovsky-saturation branch) | `tafel_120_from_highCoverage_vh` ($1 - \theta_{\mathrm{irr2}} \le \varepsilon \wedge \beta_2 = 1/2 \implies \lvert \alpha - 1/2 \rvert \le \varepsilon$) | Moving off saturation mixes $k_{1-}$ and $c k_{2+}$ weights into `VHModel.apparentAlpha_vhIrrev2Current`, bending toward $1+\beta_2$ or $\beta_1$ |
| 5 | `TemkinWindow g θ δ` | Repulsive intermediate-coverage window: $g > 0 \wedge \delta > 0 \wedge \delta \le \theta \le 1-\delta$ | **60** (Temkin-VT, Temkin-VH, with $\gamma=1/2$), **120** (Temkin-EC, with $\gamma=1/2$) | `tafel_60_from_temkin_vt_assumptions` ($\le \frac{2}{1+g\delta(1-\delta)}$), `tafel_60_from_temkin_vh_assumptions` ($\le \frac{1}{1+g\delta(1-\delta)}$), `FrumkinModel.frumkin_temkin_window` | Leaving the window as $\theta \to 1$ breaks Temkin pinning: Frumkin EC/VT collapse to $\alpha \to 0$ (plateau) and Frumkin VH relaxes to $\alpha \to \beta_2$ (`FrumkinModel.apparentAlpha_frumkinECCurrent_tendsto_zero`, `apparentAlpha_frumkinVTCurrent_tendsto_zero`, `apparentAlpha_frumkinVHCurrent_tendsto_beta`) |
| 6 | `VHLowCoverageWeight p c η ε` | Bounded step-1 forward weight in VH: $\frac{c k_{1+}}{D_{\mathrm{irr}}} \le \varepsilon$ ($= \theta_{\mathrm{irr2}}$) | **40** (VH QE low-coverage regime) | `tafel_40_from_vh_assumptions` (jointly with #7: error $\le \varepsilon_1 + \frac{3}{2}\varepsilon_2$) | Strict downward deficit below $1+\beta_2$ quantified by `AssumptionLedger.drop_quasiEquilibrium_vh_gap` |
| 7 | `VHFastPreExchangeWeight p c η ε` | Fast pre-equilibrium vs. step-2 turnover in VH: $\frac{c k_{2+}}{D_{\mathrm{irr}}} \le \varepsilon$ | **40** (VH QE low-coverage regime) | `tafel_40_from_vh_assumptions` (jointly with #6: error $\le \varepsilon_1 + \frac{3}{2}\varepsilon_2$) | Exact deficit $(1+\beta_2) - \alpha = \frac{c k_{1+} + c k_{2+}(1+\beta_2-\beta_1)}{D_{\mathrm{irr}}} > 0$ (`AssumptionLedger.drop_quasiEquilibrium_vh_gap`) |
| 8 | `VHVolmerDominance p c η ε` | Volmer-RDS weight dominance: $\frac{c k_{1+} + k_{1-}}{D_{\mathrm{irr}}} \le \varepsilon$ | **120** (Volmer-RDS low coverage) | `tafel_120_from_volmer_assumptions` (with $\beta_1 = 1/2$: error $\le \frac{3}{2}\varepsilon$) | Non-negligible $k_{1-}$ or $c k_{1+}$ shifts $\alpha$ away from $\beta_1$ toward $1+\beta_2$ or $\beta_2$ (`VHModel.apparentAlpha_vhIrrev2Current`) |
| 9 | `VHHexSatDominance p c η ε` | Heyrovsky-saturation weight dominance: $\frac{k_{1-} + c k_{2+}}{D_{\mathrm{irr}}} \le \varepsilon$ | **120** (Heyrovsky-RDS high coverage) | `tafel_120_from_heyrovsky_sat_assumptions` (with $\beta_2 = 1/2$: error $\le \varepsilon$) | Algebraically identical to $1 - \theta_{\mathrm{irr2}} \le \varepsilon$; relaxing it bends $\alpha$ away from $\beta_2$ |
| 10 | `ECQuasiEquilibriumLowCov p c η ε` | Reverse step-1 dominance in EC: $\frac{c k_{1+} + k_c}{c k_{1+} + k_{1-} + k_c} \le \varepsilon$ | **60** (ideal EC chemical RDS; **independent of $\beta_1$**) | `tafel_60_from_ec_assumptions` (error $\le \varepsilon$) | Increasing $\eta$ strictly lowers $\alpha \to 0$ as EC saturates into its chemical plateau (`ECModel.apparentAlpha_ecIrrev2Current_strictAnti`, `apparentAlpha_ecIrrev2Current_tendsto_zero`) |
| 11 | `NegligibleBackReaction n f η ε` | Bounded reverse branch: $e^{-nf\eta} \le \frac{\varepsilon}{n+\varepsilon}$ | All 4 cardinal slopes on reversible positive-$\eta$ branches | `backReaction_error_le_of_negligible` ($\le \varepsilon$); thermodynamically consistent positive-$\eta$ window theorems `consistent_window_ec_60` and `consistent_window_vh_40` | Back-reaction strictly inflates $\alpha_{\mathrm{app}}$ (lowers apparent Tafel slope) by $\frac{n e^{-nf\eta}}{1 - e^{-nf\eta}} > 0$ (`AssumptionLedger.drop_irreversibleRDS_inflates_alpha`) |
| 12 | `SmallMassTransportFraction jk jL ε` | Bounded transport resistance: $\frac{j_k}{j_k + j_L} \le \varepsilon$ | All 4 cardinal slopes (kinetic control) | `kouteckyLevich_relative_drop_of_smallMassTransport` (relative drop in $\alpha \le \varepsilon$) | Mass transport strictly deflates $\alpha_{\mathrm{app}}$ by factor $1 - j_{\mathrm{KL}}/j_L < 1$ (`AssumptionLedger.drop_noMassTransport_deflates_alpha`), inflating apparent slopes (e.g., 80 $\to$ 120 mV/dec) |

### Key Physical Highlights

- **Independence from $\beta = 1/2$**: Ideal EC 60 mV/dec (`tafel_60_from_ec_assumptions`) and ideal/coupled VT 30 mV/dec (`tafel_30_from_vt_assumptions`, `tafel_30_from_vt_coupled_assumptions`) have potential-independent chemical RDSs; their slopes originate purely from the Nernstian $e^{f\eta}$ pre-equilibrium factor and **do not require `SymmetricBarrier (β = 1/2)`**. By contrast, Volmer 120, Heyrovsky-saturation 120, and VH 40 mV/dec depend explicitly on $\beta_1$ or $\beta_2$.
- **Thermodynamically consistent positive-overpotential windows** (`consistent_window_ec_60`, `consistent_window_vh_40`): Resolving the apparent tension between low coverage ($\eta \to -\infty$) and negligible back-reaction ($\eta \to +\infty$), both theorems construct thermodynamically consistent reversible parameter families on any prescribed positive interval $[\eta_1, \eta_2]$ ($0 < \eta_1 < \eta_2$). The window is only accessible when the reverse-branch correction at its **left endpoint** is already below the back-reaction budget $\varepsilon_r$: the EC theorem requires $\frac{e^{-f\eta_1}}{1 - e^{-f\eta_1}} < \varepsilon_r$ and the VH theorem requires $\frac{2e^{-2f\eta_1}}{1 - e^{-2f\eta_1}} < \varepsilon_r$ (these are the `hbudget` hypotheses of `consistent_window_ec_60` and `consistent_window_vh_40`; the correction decreases monotonically in $\eta$, so the bound at $\eta_1$ controls the whole interval). Subject to that hypothesis, every $\eta \in [\eta_1, \eta_2]$ satisfies reverse correction $< \varepsilon_r$, steady coverage $< \varepsilon_k$, and $|\alpha_{\mathrm{app}} - \alpha^*| < \varepsilon_r + \varepsilon_k$ uniformly.

---

## 4. Mechanism Non-Uniqueness Atlas (Three Tiers)

[`NonUniqueness.lean`](./NonUniqueness.lean) and [`Main.lean`](./Main.lean) organize mechanism degeneracy into three progressively broader tiers:

### Tier 1: Global 2D Polarization-Surface Identity (Reversible VH Duality)

For any $f > 0$ and rate contrast ratio $M > 1$, construct two thermodynamically consistent reversible VH parameter sets at $c_{\mathrm{eq}} = 1$ (`vhDualityVolmer_consistent`, `vhDualityHeyrovskySat_consistent`):

- **Volmer-RDS low-coverage** `V = vhDualityVolmer f M`: $(k_{1+}^0, k_{1-}^0, k_{2+}^0, k_{2-}^0) = (1,\, \sqrt{M},\, M,\, \sqrt{M})$, $\beta_1 = \beta_2 = 1/2$;
- **Heyrovsky-saturation high-coverage** `H = vhDualityHeyrovskySat f M`: $(k_{1+}^0, k_{1-}^0, k_{2+}^0, k_{2-}^0) = (M,\, \sqrt{M},\, 1,\, \sqrt{M})$, $\beta_1 = \beta_2 = 1/2$.

Exchanging $k_{1+}^0 \leftrightarrow k_{2+}^0$ leaves both the closed-form numerator $2(c^2 k_{1+}k_{2+} - k_{1-}k_{2-})$ and denominator $c k_{1+} + k_{1-} + c k_{2+} + k_{2-}$ strictly invariant. Theorem `ChemPaperLib.Electrochemistry.TafelIdentifiability.vh_duality_breaks_only_with_coverage` (aggregating `vhDuality_current_eq`, `vhDuality_apparentAlpha_eq`, `vhDuality_reactionOrder_eq`, `vhDuality_theta_sum_one`, `vhDuality_theta_strict_separation`, together with high-$\eta$ electrochemical growth) proves that for **every** $c > 0$ and **every** $\eta \in \mathbb{R}$, the net current surfaces coincide identically (and on the physical positive-current branch—in particular for $c = 1,\ \eta > 0$, where $j_V = j_H > 0$ is explicitly certified—$\alpha_{\mathrm{app}}$ and $\nu_c$ coincide as well; where $j \le 0$ the $\alpha_{\mathrm{app}}$ equality is purely formal):
$$j_V(c,\eta) = j_H(c,\eta), \qquad \alpha_{\mathrm{app},V}(c,\eta) = \alpha_{\mathrm{app},H}(c,\eta), \qquad \nu_{c,V}(c,\eta) = \nu_{c,H}(c,\eta)$$
with identical high-$\eta$ `ElectrochemicalGrowth` limit $\alpha_{\mathrm{app}} \to 1/2$ (120 mV/dec), yet strictly complementary coverages separated across $1/2$:
$$\theta_V(c,\eta) + \theta_H(c,\eta) = 1, \qquad \theta_V(c,\eta) < \frac{1}{2} < \theta_H(c,\eta)$$
approaching $1/(M+1)$ vs. $M/(M+1)$ at $c = 1, \eta \to +\infty$. **No steady-state electrical measurement over $(c, \eta)$ can separate these two regimes: of the five tabulated observables ($\alpha_{\mathrm{app}}$, $\nu_c$, the high-$\eta$ $\alpha_{\mathrm{app}}$ limit, operating coverage $\theta$, and the equilibrium adsorption derivative peak height) only the operating coverage differs between the two regimes.** The five-observable table holds the peak *height* fixed at $1/4$ for both because at $c = 1$ both equilibrium isotherms are Langmuir-type ($g = 0$); by `FrumkinModel.frumkin_equilibrium_deriv_peak_eq_iff_eta` the peak is attained at $\eta = -\ln(cK_0)/f$, i.e. at $+\ln(M)/(2f)$ for the Volmer-RDS scan ($K_0 = 1/\sqrt{M}$) and at $-\ln(M)/(2f)$ for the Heyrovsky-saturation scan ($K_0 = \sqrt{M}$), so the peak *position* does differ once the equilibrium constant of the first step is resolved.

### Tier 2: Exact Finite-Point Multi-Way Collisions

| Cardinal Value (Exact $\alpha_{\mathrm{app}}$) | Colliding Distinct `MechanismClass` Witnesses | Explicit Parameters & Operating Point | Coverage at Collision | Lean Theorem FQN |
| :--- | :--- | :--- | :--- | :--- |
| **120 mV/dec** ($\alpha = 1/2$) | (1) Single-step forward Butler–Volmer<br>(2) Repulsive Frumkin–Temkin EC<br>(3) Koutecký–Levich distorted EC | (1) $k_0 = 1, \beta = 1/2, \eta = 0$<br>(2) $g = 10, \gamma = 1/2, K_0 = 1, c = 1, \eta = 5/f$<br>(3) Kinetic $\alpha_k = 3/4, j_k = 1/6$ with $j_L = 1/3 \implies \alpha_{\mathrm{KL}} = \frac{2}{3}\cdot\frac{3}{4} = \frac{1}{2}$ | (1) n/a<br>(2) $\theta = 1/2$<br>(3) $\theta = 1/6$ | `NonUniqueness.exact_120_three_way_collision` |
| **60 mV/dec** ($\alpha = 1$) | (1) Ideal Langmuir VT (intermediate $\theta$)<br>(2) Repulsive Frumkin–Temkin VT<br>(3) Repulsive Frumkin–Temkin VH<br>(+ ideal low-$\theta$ EC arbitrarily close to $1$) | (1) $K_0 = 1, c = 1, \eta = 0$<br>(2) $g = 10, \gamma = 1/2, \eta = 5/f$<br>(3) $g = 10, \gamma = 1/2, \beta_2 = 1/2, \eta = 5/f$<br>(EC: $s = 4 + 2/\varepsilon$) | (1) $\theta = 1/2$<br>(2) $\theta = 1/2$<br>(3) $\theta = 1/2$<br>(EC: $\theta \to 0$) | `NonUniqueness.exact_60_three_way_collision`, `NonUniqueness.approx_60_ec_vs_temkinVT` |
| **40 mV/dec** ($\alpha = 3/2$) | (1) Ideal Langmuir VT (intermediate $\theta$)<br>(2) Two-state $2\mathrm{e}^-$ pre-E + $1\mathrm{e}^-$ electrochem. RDS<br>(3) Non-half-$\beta$ irreversible VH | (1) $K_0 = 1/3, c = 1, \eta = 0$<br>(2) $n_p = 2, n_r = 1, q = 1, \beta = 1/2, K = 1, \eta = 0$<br>(3) $k_{1+}^0 = 1, k_{1-}^0 = 6, k_{2+}^0 = 1, \beta_1 = \beta_2 = 3/4, \eta = 0$ | (1) $\theta = 1/4$<br>(2) $\theta = 1/2$<br>(3) $\theta = 1/8$ | `NonUniqueness.exact_40_three_way_collision` |
| **30 mV/dec** ($\alpha \to 2$) | (1) Ideal low-$\theta$ Volmer–Tafel ($q = 2$)<br>(2) Two-state $2\mathrm{e}^-$ pre-E + unimolecular chemical RDS ($q = 1$) | $K = \min(\varepsilon/4, 1/4)$, $c = 1, \eta = 0$; both yield $\alpha = 2(1 - \frac{K}{1+K})$ | Both $\theta = \frac{K}{1+K} < \varepsilon/4$ | `NonUniqueness.approx_30_two_way_collision` |

Four analytical coverages are certified independently in `NonUniqueness.exact_collision_coverages` (`frumkinTheta = 1/2`, `vtQETheta` at $K_0 = 1$ equals $1/2$ and at $K_0 = 1/3$ equals $1/4$, and `twoStatePreTheta = 1/2`); the remaining collision coverages (KL EC $\theta = 1/6$, VH-40 $\theta_{\mathrm{irr2}} = 1/8$, and 30 mV/dec $\theta = K/(1+K)$) follow directly from `ecIrrev2Current_eq_kc_mul_theta`, `vhIrrev2Theta`, and `approx_30_two_way_collision`.

### Tier 3: Master $\varepsilon$-Precision Non-Identifiability Across All Four Cardinal Values

- **`NonUniqueness.cardinal_tafel_non_identifiable`**: For every $f > 0$, every experimental tolerance $\varepsilon > 0$, and every cardinal target $\alpha^* \in \{1/2, 1, 3/2, 2\}$, there exist two positive-current witnesses $w_1, w_2 : \text{MechanismWitness } f$ with strictly distinct `MechanismClass` such that $|\alpha_{\mathrm{app}}(w_i) - \alpha^*| < \varepsilon$.
- **`NonUniqueness.localTafelSlope_not_unique_within_eps`**: Transfers the identical $\varepsilon$-precision non-identifiability directly to the voltage-per-decade local Tafel slope $b_{\mathrm{loc}}$ around $\Delta E_{\mathrm{dec}}/\alpha^*$.

---

## 5. Experimental Evidence Strength & Orthogonal Degeneracy-Breaking Matrix

### 5.1 What a Single Tafel Slope CAN Rigorously Falsify

Within explicit model domains and back-reaction budgets, [`EvidenceBounds.lean`](./EvidenceBounds.lean) and `ChemPaperLib.Electrochemistry.TafelIdentifiability.tafel_evidence_summary` prove sharp one-way falsification rules:

| Observed Condition ($\alpha_{\mathrm{app}} = \Delta E_{\mathrm{dec}}/b_{\mathrm{loc}}$) | Rigorously Falsified Model Class | Domain / Adjustment Conditions | Lean Theorem FQN |
| :--- | :--- | :--- | :--- |
| $\alpha_{\mathrm{app}} \ge 1$ ($b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}} \approx 59.2\text{ mV/dec}$ at 298.15 K) | All single-step forward Butler–Volmer models ($0 < \beta < 1$) | Irreversible forward branch; given a prior $\beta \le \beta_{\max} < 1$ the threshold tightens to $\alpha_{\mathrm{app}} > \beta_{\max}$ (a single-step BV slope is bounded by its own barrier factor) | `EvidenceBounds.falsify_singleStepBVForward_of_alpha_ge_one`, `falsify_singleStepBVForward_of_slope_le_decadeVoltage`, `singleStepBVForward_alpha_bounds` |
| $\alpha_{\mathrm{app}} \ge 1$ ($b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}} \approx 59.2\text{ mV/dec}$ at 298.15 K) | All ideal irreversible-C EC models | Irreversible chemical RDS; **the threshold stays at $1$ and is not tightened by a prior $\beta \le \beta_{\max}$**, because the ideal EC slope approaches $1$ from below without requiring `SymmetricBarrier` (in `apparentAlpha_ecIrrev2Current`, $\beta_1$ enters both the explicit $k_c\beta_1$ term and the forward/backward rates $k_{1\pm}(\eta)$, yet $\alpha_{\mathrm{app}}$ can exceed $\beta_1$ and approach $1$) — e.g. a $\beta_1 = \beta_{\max} = 1/2$, $k_c = 1$, $c = 1$, $k_{1-}^0 = 4$ irreversible EC model has $\alpha_{\mathrm{app}} = 3/4$ at $\eta = 0$, a legitimate mechanism that the $\beta_{\max}$-tightened threshold $\alpha_{\mathrm{app}} > 1/2$ would wrongly exclude (directly from specializing `NonUniqueness.ecAlphaAtZero` at $s = 4$) | `EvidenceBounds.falsify_ecIrrev2_of_alpha_ge_one`, `ecIrrev2_alpha_strict_bounds`, `tafel_60_from_ec_assumptions` |
| $\alpha_{\mathrm{app}} \ge 1 + \beta_{\max}$ (and unconditionally $\alpha_{\mathrm{app}} \ge 2$, $b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}}/2 \approx 29.6\text{ mV/dec}$) | All ideal irreversible-step-2 VH models | Irreversible step 2; strict envelope $\min(\beta_1,\beta_2) < \alpha_{\mathrm{app}} < 1 + \beta_2 < 2$ | `EvidenceBounds.vhIrrev2_alpha_strict_bounds`, `falsify_vhIrrev2_of_alpha_ge_two`, `falsify_vhIrrev2_of_prior_beta_bound` |
| $\alpha_{\mathrm{app}} \ge 2$ ($b_{\mathrm{loc}} \le \Delta E_{\mathrm{dec}}/2 \approx 29.6\text{ mV/dec}$ at 298.15 K) | All finite-coverage coupled steady-state VT, ideal QE VT, and repulsive ($g \ge 0$) Frumkin VT models | Irreversible recombination step; strict bound $0 < \alpha_{\mathrm{app}} < 2$ | `EvidenceBounds.vtSteady_alpha_strict_bounds`, `falsify_vtSteady_of_alpha_ge_two`, `falsify_vtQE_of_alpha_ge_two`, `frumkinVT_nonneg_g_alpha_bounds` |
| $\alpha_{\mathrm{app}} \ge q n_p + n_r$ | Any two-state multistep QE model with stoichiometry $(q, n_p, n_r)$ | Irreversible RDS; provides a rigorous stoichiometric lower bound on pre-RDS electrons | `EvidenceBounds.twoStateMultistep_stoich_lower_bound` |
| $\alpha_{\mathrm{app}} \ge U + \dfrac{n\delta}{1-\delta}$ | Any **fully reversible** mechanism with $j = j_+(1-e^{-nf\eta})$, $\alpha_{\mathrm{app}}(j_+) < U$, and $e^{-nf\eta} \le \delta < 1$ | **Back-reaction-adjusted reversible falsification threshold**: near equilibrium one must add $n\delta/(1-\delta)$ to the irreversible upper bound $U$ (yielding $1 + \frac{\delta}{1-\delta}$ for reversible EC and $2 + \frac{2\delta}{1-\delta}$ for reversible VH) | `EvidenceBounds.reversible_falsification_with_backReaction_budget`, `falsify_reversible_of_alpha_ge_adjusted_bound`, `ecSteady_alpha_lt_backReaction_budget`, `vhSteady_alpha_lt_backReaction_budget` |

### 5.2 What a Single Tafel Slope (and Even Full 2D Polarization) CANNOT Prove

1. **No unique mechanism confirmation**: All four cardinal slopes are non-identifiable at arbitrary precision $\varepsilon > 0$ (`cardinal_tafel_non_identifiable`, `localTafelSlope_not_unique_within_eps`).
2. **No proof of negligible precursor coverage**: Observing an exact two-state Tafel slope is consistent with a competing precursor intermediate occupying $\theta_1 = 2/3$ of all active sites (`MultistepModel.threeState_zero_slope_error_example`).
3. **Even complete 2D $j(c,\eta)$ polarization surfaces + reaction orders cannot break coverage duality**: `EvidenceBounds.equal_2d_currents_indistinguishable_by_alpha_and_order` and `vh_duality_breaks_only_with_coverage` prove that Volmer-RDS and Heyrovsky-saturation remain identically indistinguishable under all electrical steady-state observables.

### 5.3 Five-Observable Pairwise Separation Across All 8 Benchmark Regimes

In [`Main.lean`](./Main.lean), every entry of the 8-regime observable table is formally grounded as an exact limit or evaluation of the underlying microkinetic scan (`ChemPaperLib.Electrochemistry.TafelIdentifiability.benchmarkObservables_grounded`), and `benchmark_five_observable_separation` proves that all 8 regimes have pairwise distinct 5-observable signatures for every $M > 1, g > 0$:

| `BenchmarkRegime` | `nominalAlpha` (298.15 K slope) | `nominalOrder` $\nu_c$ (const $E$) | `highEtaAlphaLimit` | `nominalCoverage` $\theta_{\mathrm{nom}}$ | `eqDerivPeak` $\max_\eta \frac{1}{f}\frac{\mathrm{d}\theta_{\mathrm{eq}}}{\mathrm{d}\eta}$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `volmerRDSLow` | $1/2$ (118.3 mV/dec) | $1$ | $1/2$ (Electrochem. growth) | $\dfrac{1}{M+1} < \dfrac{1}{2}$ | $1/4$ |
| `heyrovskySat` | $1/2$ (118.3 mV/dec) | $1$ | $1/2$ (Electrochem. growth) | $\dfrac{M}{M+1} > \dfrac{1}{2}$ | $1/4$ |
| `temkinEC` | $1/2$ (118.3 mV/dec) | $1/2$ | $0$ (Chemical plateau) | $1/2$ | $\dfrac{1}{4+g} < \dfrac{1}{4}$ |
| `ecQELow` | $1$ (59.2 mV/dec) | $1$ | $0$ (Chemical plateau) | $0$ | $1/4$ |
| `temkinVT` | $1$ (59.2 mV/dec) | $1$ | $0$ (Chemical plateau) | $1/2$ | $\dfrac{1}{4+g} < \dfrac{1}{4}$ |
| `temkinVH` | $1$ (59.2 mV/dec) | $3/2$ | $1/2$ (Electrochem. growth) | $1/2$ | $\dfrac{1}{4+g} < \dfrac{1}{4}$ |
| `vhQELow` | $3/2$ (39.4 mV/dec) | $2$ | $1/2$ (Electrochem. growth) | $0$ | $1/4$ |
| `vtQELow` | $2$ (29.6 mV/dec) | $2$ | $0$ (Chemical plateau) | $0$ | $1/4$ |

By `benchmark_minimal_separating_observable` and the targeted resolution theorems (`one_twenty_mV_degeneracy_resolution`, `sixty_mV_degeneracy_resolution`, `forty_mV_degeneracy_resolution`):

- **120 mV/dec triple (`volmerRDSLow`, `heyrovskySat`, `temkinEC`)**: Reaction order $\nu_c$ (and high-$\eta$ limit) separates `temkinEC` ($\nu_c = 1/2$, plateau $\alpha \to 0$) from the VH pair ($\nu_c = 1$, growth $\alpha \to 1/2$); **among the five tabulated nominal observables**, **operando coverage $\theta$** ($< 1/2$ vs. $> 1/2$) is the sole discriminator separating `volmerRDSLow` from `heyrovskySat` (outside those five summary values, the equilibrium adsorption derivative peak position at $c = 1$ also distinguishes them: $+\ln(M)/(2f)$ vs. $-\ln(M)/(2f)$ by `FrumkinModel.frumkin_equilibrium_deriv_peak_eq_iff_eta`).
- **60 mV/dec triple (`ecQELow`, `temkinVT`, `temkinVH`)**: Reaction order $\nu_c$ and high-$\eta$ limit separate `temkinVH` ($\nu_c = 3/2, \alpha_\infty = 1/2$) from `{ecQELow, temkinVT}` ($\nu_c = 1, \alpha_\infty = 0$); **operando coverage** ($0$ vs. $1/2$) or the **equilibrium adsorption derivative peak** ($1/4$ vs. $1/(4+g) < 1/4$) separates `ecQELow` from `temkinVT`. Equal reaction orders are a nominal (limiting) statement only: `sixty_mV_degeneracy_resolution` also proves that at finite potential the ideal EC order is strictly below $1$ for every potential, while the half-coverage Temkin VT order equals $1$ exactly, so a finite-potential order scan itself separates the two members of this cluster.
- **40 mV/dec collision (VH vs. intermediate-coverage VT)**: Mass-transport-corrected high-$\eta$ scans asymptotically separate electrochemical growth (`vhIrrev2Current`, $\alpha \to \min(\beta_1,\beta_2) > 0, j \to +\infty$) from chemical recombination plateau (`vtSteadyCurrent`, $\alpha \to 0, j \to 2 k_T$).

### 5.4 Three Proven Experimental Caveats

1. **Constant Electrode Potential (SHE) vs. Constant Overpotential (RHE) Reaction Orders**: All reaction orders in the table are evaluated at fixed electrode potential. Measuring at fixed true overpotential (e.g., on the RHE scale across pH) shifts the measured order by $-s\,\alpha_{\mathrm{app}}$ (`Foundations.reactionOrder_overpotential_shift`). Comparing RHE-scale orders against SHE-scale mechanistic criteria without applying this shift produces systematic misassignments.
2. **Mandatory Mass-Transport Correction Before High-$\eta$ Diagnostics**: By `Foundations.apparentAlpha_kouteckyLevich_tendsto_zero`, Koutecký–Levich diffusion limitation drives $\alpha_{\mathrm{app}} \to 0$ even for intrinsically electrochemical-growth kinetics (such as VH), mimicking a chemical plateau. High-$\eta$ separation (`EvidenceBounds.highEta_separates_chemical_from_electrochemical_rds`) is valid only on kinetically isolated (transport-corrected) currents.
3. **Equilibrium Adsorption Scan vs. Operating-State Coverage Derivative**: Diagnosing lateral repulsion $g > 0$ via the peak height $1/(4+g) < 1/4$ (`FrumkinModel.frumkin_equilibrium_deriv_peak`, `EvidenceBounds.equilibrium_peak_separates_langmuir_from_repulsive_frumkin`) requires an **equilibrium adsorption scan** (absent Faradaic turnover). Under operating EC turnover, `ECModel.ecIrrev2Theta_deriv_peak_lt_quarter` proves that $(1/f)\,\mathrm{d}\theta_{\mathrm{op}}/\mathrm{d}\eta < 1/4$ strictly *even when $g = 0$*; mistaking an operating-state coverage derivative for an equilibrium isotherm peak falsely attributes kinetic attenuation to lateral repulsion.

---

## 6. Literature Attribution & Module Verification Summary

### 6.1 Published Electrochemistry Insights vs. Machine-Verified Formalization

The microkinetic models and physical questions formalized here draw on five foundational electrochemistry works, cleanly distinguished from the 239 Lean 4 theorems constructed and machine-checked in this library:

1. **Shinagawa, T., Garcia-Esparza, A. T. & Takanabe, K.** *Insight on Tafel slopes from a microkinetic analysis of aqueous electrocatalysis for energy conversion.* **Scientific Reports** 5, 13801 (2015).
   - *Literature insight*: Coverage-dependent transitions across 30 / 40 / 60 / 120 mV/dec in HER/OER microkinetics and the emergence of 120 mV/dec under Heyrovsky saturation.
   - *Formalized contribution*: Machine-checked coupled steady-state VH/EC/VT derivations, exact convex-combination identities, the global 2D thermodynamically consistent reversible VH duality (`vh_duality_breaks_only_with_coverage`), consistent positive-$\eta$ windows (`consistent_window_ec_60`, `consistent_window_vh_40`), and the 12-predicate assumption ledger.
2. **Fletcher, S.** *Tafel slopes from first principles.* **Journal of Solid State Electrochemistry** 13, 537–549 (2009).
   - *Literature insight*: First-principles rate-constant derivation of multistep Tafel slopes and domain boundaries of classical approximations.
   - *Formalized contribution*: Implicit differentiation of the coupled quadratic VT steady state, quantitative $k_T \to 0^+$ QE convergence bridge, and exact 3-state vs. 2-state competitive slope-error identities including the $\theta_1 = 2/3$ zero-slope-error counterexample.
3. **Marshall, A. T. & Vaisson-Béthune, L.** *Avoid the quasi-equilibrium assumption when evaluating the electrocatalytic oxygen evolution reaction mechanism by Tafel slope analysis.* **Electrochemistry Communications** 61, 23–26 (2015).
   - *Literature insight*: Pitfalls of uncritically applying quasi-equilibrium assumptions in coupled electrocatalytic mechanisms.
   - *Formalized contribution*: Strict separation of Tier A (coupled) and Tier B (explicitly typed conditional) models, quantitative non-equilibrium gaps (`drop_quasiEquilibrium_vh_gap`, `vtSteadyTheta_qe_error_bound`, `tafel_30_from_vt_coupled_assumptions`), and the operating-state EC coverage-derivative bound $< 1/4$ (`ecIrrev2Theta_deriv_peak_lt_quarter`).
4. **Koper, M. T. M.** *Theory of multiple proton–electron transfer reactions and its implications for electrocatalysis.* **Chemical Science** 4, 2710–2723 (2013).
   - *Literature insight*: Coupling of thermodynamics and kinetics in multi-step proton–electron transfers, non-symmetric barriers, and potential-scale dependence of apparent kinetic observables.
   - *Formalized contribution*: General two-state stoichiometric falsification lower bound (`twoStateMultistep_stoich_lower_bound`), non-half-$\beta$ 40 mV/dec collision witness (`exact_40_three_way_collision`), and the exact constant-$E$ vs. constant-$\eta$ reaction-order shift (`reactionOrder_overpotential_shift`).
5. **Conway, B. E. & Salomon, M.** *Electrochemical reaction orders: Applications to the hydrogen- and oxygen-evolution reactions.* **Electrochimica Acta** 9, 1599–1615 (1964).
   - *Literature insight*: Frumkin–Temkin adsorption kinetics and combined reaction-order / Tafel-slope mechanistic diagnostics.
   - *Formalized contribution*: Global $(4+g)^{-1}$-Lipschitz Frumkin inverse for $g > -4$, BEP repulsion anchoring identity (`frumkin_matched_coverage_anchor`), quantitative Temkin-window bounds (`frumkin_temkin_window`), coupled non-equilibrium Frumkin EC convergence bridge, and grounded 5-observable separation of all 8 benchmark regimes (`benchmark_five_observable_separation`).

### 6.2 Ten-Module Inventory & Reproducible Verification

All 10 modules compile under Lean 4 with zero `sorry` and audit cleanly to Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| # | Module File | Tier | Role | Verified Public Theorems | Axiom Profile |
| :--- | :--- | :--- | :--- | :---: | :--- |
| 1 | [`Foundations.lean`](./Foundations.lean) | Core | Logarithmic derivatives, 298.15 K calibration, reverse correction, Koutecký–Levich, RHE/SHE order shift | 36 | `standard_only` |
| 2 | [`VHModel.lean`](./VHModel.lean) | Tier A | Coupled reversible/irreversible Volmer–Heyrovsky steady state, convex-combination $\alpha$, high-$\eta$ limits | 25 | `standard_only` |
| 3 | [`ECModel.lean`](./ECModel.lean) | Tier A | Coupled reversible/irreversible EC steady state, monotonicity, chemical plateau, operating $\mathrm{d}\theta/\mathrm{d}\eta < 1/4$ | 23 | `standard_only` |
| 4 | [`VTModel.lean`](./VTModel.lean) | Tier A | Coupled quadratic Volmer–Tafel steady state, implicit derivative, $k_T \to 0^+$ QE convergence bridge | 19 | `standard_only` |
| 5 | [`FrumkinModel.lean`](./FrumkinModel.lean) | Tier B | Global $(4+g)^{-1}$-Lipschitz Frumkin inverse, BEP repulsion anchoring, Temkin window, coupled EC bridge | 46 | `standard_only` |
| 6 | [`MultistepModel.lean`](./MultistepModel.lean) | Tier B | Two-state multistep formulas, three-state competitive error identity, $\theta_1 = 2/3$ zero-error counterexample | 18 | `standard_only` |
| 7 | [`AssumptionLedger.lean`](./AssumptionLedger.lean) | Synthesis | 12 typed assumption predicates, sufficiency bounds, consistent positive-$\eta$ windows, removal theorems | 21 | `standard_only` |
| 8 | [`NonUniqueness.lean`](./NonUniqueness.lean) | Synthesis | Reversible VH 2D duality, 120/60/40 mV/dec exact 3-way collisions, 4-cardinal $\varepsilon$-non-identifiability | 18 | `standard_only` |
| 9 | [`EvidenceBounds.lean`](./EvidenceBounds.lean) | Synthesis | Irreversible & reversible-adjusted falsification bounds, 2D indistinguishability, orthogonal separation lemmas | 24 | `standard_only` |
| 10 | [`Main.lean`](./Main.lean) | Entrypoint | Grounded 5-observable 8-regime separation, minimal separating observables, master evidence summary | 9 | `standard_only` |
| | **Total** | | **Complete Tafel Identifiability Formalization** | **239** | **100% `standard_only`** |

**Reproducible build and axiom-audit commands** (from repository root):

```bash
# 1. Strict build of all 10 modules (zero warnings, zero sorry)
lake --wfail build +ChemPaperLib.Electrochemistry.TafelIdentifiability.Main

# 2. Kernel axiom audit of explicitly listed public theorems in Main (or any submodule)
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

> Note: `scripts/verify_axioms.sh --profile standard_only <Module> <Decl1> [Decl2 ...]` audits explicitly named declarations defined in `<Module>`; running the same command per submodule over all public theorems reproduces the full 239-theorem `standard_only` audit.

---

**Attribution.** Formalized and reviewed by `Gemini, Claude, GPT, Keqin Hu` (`Oasis Era`, `hkq@lvzhou.tech`). Human academic responsibility rests with `Keqin Hu`. Released under Apache-2.0 as part of FormalChem.
