# Non-Ideal Complex-Balanced Networks

Formalization of complex balance and a generalized Horn–Jackson free energy for reaction networks whose rates are not mass action: activities carry a lateral-interaction Boltzmann factor, so the equilibrium condition depends on the composition through an interaction matrix.

**Source.** This suite formalizes a standard model rather than transcribing one publication. Activities are ideal monomials multiplied by $\exp\!\big(\sum_i y_{ci}(Gx)_i\big)$ for an interaction matrix $G$; at $G = 0$ the model reduces to mass action. The construction reuses the free-energy interface of [`Papers/ComplexBalancedGAC`](../ComplexBalancedGAC/README.md) and the monostability predicate of [`Papers/FrumkinMultistationarity`](../FrumkinMultistationarity/README.md).

**Catalog entry.** `M4-A5` — `proved`, `standard_only`, 24 theorems.

## Theorem mapping

| Result | Lean declaration |
|---|---|
| At $G = 0$ the non-ideal activity is the ideal monomial | `nonIdealActivity_zero` |
| At $G = 0$, non-ideal complex balance is exactly ideal complex balance | `isNonIdealComplexBalanced_zero_iff` |
| At $G = 0$ the non-ideal vector field is the mass-action field | `nonIdealVF_zero` |
| At $G = 0$, positive rates, a positive complex-balanced witness and a positive initial state give the ideal GAC conclusion: a unique positive complex-balanced state in the compatibility class, a global forward solution that is unique and stays positive, and convergence to that state | `nonIdeal_reduces_to_ideal_gac` |
| The interaction quadratic form is non-negative for positive semidefinite $G$ | `interQuad_nonneg` |
| For $a > 0$ and $b \ge 0$, the scalar Horn–Jackson term is non-negative, and is zero exactly when $b = a$ | `hornJacksonTerm_nonneg`, `hornJacksonTerm_eq_zero_iff` |
| For positive $c$ and nonnegative $x$, the Horn–Jackson energy is zero exactly when $x = c$ | `hornJacksonEnergy_eq_zero_iff` |
| For positive reference composition $c$ and positive semidefinite $G$, the generalized free energy is non-negative for $x \ge 0$ and vanishes exactly when $x = c$ | `generalizedFreeEnergy_nonneg`, `generalizedFreeEnergy_eq_zero_iff` |
| For positive $c$ and $x$, activity ratios are positive, and the logarithm of a ratio is the complex-weighted sum of species log-activity differences | `activityRatio_pos`, `log_activityRatio_eq` |
| The directional derivative of the generalized free energy, computed for symmetric $G$ and positive $c$ and $x$ | `generalizedFreeEnergy_line` |
| The Laplacian splits into complex inflow minus outflow | `laplacian_eq_inflow_sub_outflow` |
| For positive rates, a positive non-ideal complex-balanced reference and symmetric $G$, the free-energy derivative along positive solutions of the non-ideal ODE—including the right derivative at zero—equals the dissipation expression | `dissipation_hasDerivAt`, `dissipation_hasDerivWithinAt_zero` |
| For positive rates, a positive non-ideal complex-balanced reference and a positive composition, the dissipation expression is nonpositive and vanishes exactly when the activity ratios agree at both ends of every reaction | `dissipation_nonpos`, `dissipation_eq_zero_iff` |
| With positive rates and symmetric positive semidefinite $G$, each positive compatibility class contains at most one positive non-ideal complex-balanced equilibrium | `nonIdealComplexBalanced_unique_pos` |
| Explicit balanced exchange-network witness with $G = I$ | `nonIdealBalanced_witness_identity` |
| Positive semidefinite interactions imply the Frumkin monostability predicate | `frumkinMonostableMatrix_of_psd` |
| Curvature of the two-intermediate direction, and its sign flip exactly beyond $a = 4$ | `curvature_twoInterm_dir`, `curvature_twoInterm_dir_neg_iff` |
| A non-weakly-reversible network with a positive equilibrium and a trajectory in its compatibility class tending to zero | `nonWR_posEquilibrium_not_persistent` |

All declarations live in `Papers.NonIdealCRNT.Statement`.

## Assumptions

- **Interaction model.** Activities are ideal monomials times $\exp(\sum_i y_{ci}(Gx)_i)$. The matrix $G$ is a modelling input; symmetry and positive semidefiniteness are hypotheses of the results that need them, not built into the definition.
- **Free energy and dissipation.** Non-negativity of the generalized free energy assumes $G$ positive semidefinite, a positive reference composition and a non-negative state. Dissipation uses positive rates, a positive non-ideal complex-balanced reference and a positive composition; the derivative identities also require symmetric $G$, while the sign and zero criteria hold for arbitrary $G$.
- **Uniqueness.** `nonIdealComplexBalanced_unique_pos` assumes positive rates, symmetric positive semidefinite $G$, two positive non-ideal complex-balanced states, and that their difference lies in the stoichiometric subspace. It concludes equality; it does not by itself assert existence.
- **Frumkin bridge.** Positive semidefiniteness implies the Frumkin monostability predicate, and the converse fails: `twoIntermG 1` meets the monostability threshold despite a negative diagonal entry. For $a > 4$ the two-intermediate system has a bistable window with three equilibria, two stable nodes and one saddle.
- **Counterexample.** The last theorem is an explicit finite network with positive rates that is not weakly reversible yet has a positive equilibrium in a compatibility class, together with a trajectory showing that persistence fails. It is a counterexample to a sufficient-condition claim, not a general classification.

## File layout

| File | Role |
|---|---|
| `Defs.lean` | Interaction quadratic form, activity and activity log, non-ideal complex balance, vector field |
| `GeneralizedLyapunov.lean` | Generalized Horn–Jackson free energy and dissipation identities |
| `Uniqueness.lean` | Uniqueness of the positive complex-balanced equilibrium |
| `FrumkinBridge.lean` | Bridge to the Frumkin monostability predicate and two-intermediate curvature |
| `Counterexample.lean` | Non-weakly-reversible network without persistence |
| `Statement.lean` | Public theorem statements |

## Verification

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

## Not formalized

Global convergence for the non-ideal system is not proved here; the suite gives the free energy, its dissipation and uniqueness of the balanced state, not a LaSalle-type convergence argument. The derivative and uniqueness results require symmetric $G$; the algebraic dissipation sign and zero criterion hold for arbitrary $G$. Thermodynamic loop-law filtering and composition-dependent $G$ are outside the suite. The statement file is hash-locked in `scripts/statement_hashes.json`.
