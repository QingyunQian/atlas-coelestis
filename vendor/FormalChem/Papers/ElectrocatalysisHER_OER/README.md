# HER / OER Electrocatalytic Microkinetics

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

Formalization of the non-equilibrium steady states of two standard electrocatalytic surface mechanisms—Volmer–Heyrovsky–Tafel hydrogen evolution and the four-step oxygen evolution cycle—including convergence, entropy production and polarization monotonicity.

**Source.** This suite formalizes the standard microkinetic models named in the title rather than transcribing one publication. The model definitions, species and reaction ordering are fixed in `Defs.lean`.

**Catalog entry.** `M1-A1` — `proved`, `standard_only`, 8 theorems.

## Theorem mapping

| Result | Lean declaration |
|---|---|
| Two-species VHT state reduces to a scalar interval ODE, with the lift recovering both coordinates | `vht_2d_equiv_1d` |
| Under inward flux: the unique steady state in $[0,1]$ is interior. Each initial value in $[0,1]$ has a unique global forward solution that stays in $[0,1]$, is interior for $t > 0$, and converges exponentially | `vht_existsUnique_ness_and_exp_convergence` |
| At nonzero overpotential, for a thermodynamically consistent parameter set (`p.ThermodynamicallyConsistent`): no detailed balance, strictly positive entropy production, nonzero current with the correct sign | `vht_ness_nonzero_current_of_overpotential` |
| A concrete rate set that violates the Wegscheider cycle condition, has a steady state, carries nonzero individual step fluxes, is not detailed balanced, and yet has zero net current | `vht_no_wegscheider_zero_current_counterexample` |
| VHT steady-state current, as a function of the cathodic drive $u = -f\eta$, is differentiable with positive derivative and strictly monotone | `vht_polarization_strictMono` |
| OER, with strictly positive forward and reverse rates: a unique steady state in the closed simplex, lying in its interior, and for each closed-simplex initial state a unique global forward solution with exponential decay in $\chi^2$ and $L^1$ | `oer_existsUnique_steady_and_exp_convergence` |
| OER: polarization strictly monotone when every transfer coefficient lies in $[0,1]$ | `oer_polarization_strictMono_of_alpha_mem_Icc` |
| OER: negative differential conductance at some potential when some transfer coefficient lies outside $[0,1]$ | `oer_polarization_ndc_of_alpha_not_mem_Icc` |

All declarations live in `Papers.ElectrocatalysisHER_OER.Statement`.

## Assumptions

- **Site conservation.** The catalyst surface is a closed simplex: coverages plus the vacant site sum to one. `M1-Simplex` supplies the simplex identities, so the dynamics is a flow on a compact set rather than on the positive orthant.
- **Positive rates.** `VHTRates` holds six real rate constants; strict positivity is the separate predicate `VHTRates.Pos` and is assumed explicitly wherever it is needed.
- **Inward flux.** `VHTRates.Inward` is the explicit condition for the scalar reduction to have a unique interior steady state. It is assumed where the theorem quantifies over arbitrary real rates; for positive rates it is in fact implied, as the library proves in `VHTRates.Pos.inward`.
- **Thermodynamic consistency.** `VHTBVParams.ThermodynamicallyConsistent` imposes two equalities on rate ratios, `(kV0/kmV0) * (kT/kmT) = kH0/kmH0` and `(kV0/kmV0) * (kH0/kmH0) = 1`. It constrains the rate constants only; transfer coefficients of the Butler–Volmer form are separate parameters.
- **What the counterexample shows, and does not.** The rate set satisfies `Pos`, violates the cycle condition `(kV/kmV) * (kT/kmT) = kH/kmH`, has a steady state with step fluxes `[1, -1, 1]` and zero net current. So a zero net current does not imply detailed balance or cycle consistency. It says nothing about the converse direction—consistency of the rate constants does not by itself force zero current—and must not be read that way.
- **Transfer coefficients.** OER monotonicity is stated as a dichotomy: transfer coefficients inside $[0,1]$ give strict monotonicity, and a coefficient outside that range produces negative differential conductance at some potential.

## File layout

| File | Role |
|---|---|
| `Defs.lean` | Species, reaction ordering, rate structures, 2D and scalar vector fields, simplex lift |
| `HER.lean` | Volmer–Heyrovsky–Tafel reduction, NESS uniqueness, convergence, current sign, polarization |
| `OERConvergence.lean` | Four-step OER steady state, convergence in $\chi^2$ and $L^1$ |
| `OERKingAltman.lean` | King–Altman reduction supporting the OER analysis |
| `OERMonotonicity.lean` | OER polarization monotonicity and the negative-differential-conductance case |
| `Statement.lean` | Public theorem statements |

## Verification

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

## Not formalized

Potential-dependent coverage–current relations beyond the polarization monotonicity statement, multi-intermediate scaling-relation bounds, and Tafel asymptotics are outside this suite. See the `Electrochemistry` open items in [`docs/domains.md`](../../docs/domains.md).
