# Frumkin/Temkin Lateral-Interaction Surface Networks

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

Formalization of non-mass-action surface kinetics with mean-field lateral adsorbate interactions: when the resulting network is monostable, and where exactly it becomes multistable.

**Source.** This suite formalizes the classical Frumkin/Temkin mean-field model—coverage-dependent activation energies linear in the surrounding coverage—rather than transcribing one publication. The interaction structure and the two-intermediate network are fixed in `Defs.lean`.

**Catalog entry.** `M1-A2` — `proved`, `standard_only`, 11 theorems.

## Theorem mapping

| Result | Lean declaration |
|---|---|
| For symmetric $G$, `FrumkinMonostableMatrix G` is equivalent to `frumkinPhi G θ = b` having a unique solution $\theta$ in the reduced open simplex for every real vector $b$ | `frumkin_monostable_iff` |
| For a monostable network with at least one channel per species: a unique open-simplex steady state and a unique current at it, global convergence from the closed simplex, and invariance of the closed simplex | `frumkin_network_global_convergence` |
| The Jacobian applied to $v$ gives the directional derivative along $v$ | `twoIntermJac_is_derivative` |
| On the reduced open simplex, the two-intermediate cycle affinity equals $\log 9 + \eta$ and vanishes only at $\eta = -\log 9$ | `twoInterm_cycle_affinity` |
| The reduced two-intermediate model is the Frumkin network model at matching parameters | `twoInterm_network_identification` |
| Monostability threshold: `FrumkinMonostableMatrix (twoIntermG a)` holds exactly when $a \le 4$ | `twoInterm_matrix_threshold` |
| Open-simplex steady states are parametrized by $x = \theta_0$ with $0 < x < 1$ satisfying the fold equation $h_{\mathrm{fold}}(x) = \eta/2 - 3$ | `twoInterm_steady_state_iff` |
| For $0 \le a \le 4$: a unique open-simplex steady state for every $\eta$ | `twoInterm_monostable_of_le_four` |
| For $0 \le a \le 4$: global convergence from the closed simplex, with the closed simplex invariant and every open steady state carrying the steady-state current | `twoInterm_global_convergence_of_le_four` |
| For $a > 4$: an explicit window of $\eta$ with exactly three steady states in the reduced open simplex—two stable nodes around a saddle, i.e. bistability—with nondegenerate saddle-node bifurcations at the window ends | `twoInterm_tristable_window_of_gt_four` |
| A concrete witness at $a = 6$, $\eta = 0$: three steady states in the reduced open simplex, with located branches, current intervals and index data | `twoInterm_witness_a6_eta0` |

All declarations live in `Papers.FrumkinMultistationarity.Statement`.

## Assumptions

- **Mean field.** Lateral interactions are summarized by a symmetric interaction matrix `G`; spatial correlation is not modelled. `FrumkinAdsorptionNetwork` carries the symmetry as a field.
- **Site conservation.** State space is the reduced open (or closed) simplex, not the positive orthant, so every trajectory stays a valid coverage vector.
- **Monostability criterion.** `FrumkinMonostableMatrix` is the explicit quadratic-plus-$L^1$ condition under which the equilibrium map is a bijection; the iff theorem shows it is exactly the right condition for this model class.
- **Two-intermediate reduction.** The bistability results concern the two-intermediate network at parameters $(a, \eta)$, identified with the general Frumkin model by `twoInterm_network_identification`. The Lean declaration keeps its historical name `twoInterm_tristable_window_of_gt_four`; the mathematical content is a bistable window with three steady states.
- **Nondegeneracy.** The saddle-node statements include nondegeneracy; a degenerate fold is not claimed.

## File layout

| File | Role |
|---|---|
| `Defs.lean` | Frumkin potential, monostability predicate, network structure, two-intermediate model, fold functions |
| `Monostability.lean` | Monostability equivalence and global convergence |
| `Bifurcation.lean` | Jacobian, cycle affinity, threshold, fold parametrization, three-steady-state window |
| `WitnessA6Eta0.lean` | Explicit three-steady-state witness at $a = 6$, $\eta = 0$ |
| `Statement.lean` | Public theorem statements |

## Verification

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

## Not formalized

Spatially resolved or correlated adsorbate interactions, hysteretic sweep dynamics and oscillation thresholds beyond the two-intermediate reduction are outside this suite. Whether the $a > 4$ window extends to more intermediates is an open modelling question, not a proved extrapolation.
