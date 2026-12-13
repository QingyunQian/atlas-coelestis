import CoelestisStatements.PhaseTransformations.BraggWilliams

/-!
# CP-01 · Curie–Weiss mean-field model (statement)

**Theory.** This formalization specializes Weiss's 1907 molecular-field hypothesis to a two-state
Ising spin `σ = ±1`: each spin feels the external field `h` plus an internal field `J m`
proportional to the mean magnetization per spin `m`. With inverse temperature `β = 1/(k_B T)`,
the mean-field free energy
per spin is
`f(m) = −(J/2) m² − h m + β⁻¹ [((1 + m)/2) ln((1 + m)/2) + ((1 − m)/2) ln((1 − m)/2)]`,
for `m ∈ (−1, 1)`: an interaction energy, a Zeeman energy, and `−T` times the entropy of
independent spins with up-fraction `(1 + m)/2`. Its stationary points obey the self-consistency
equation `m = tanh(β(J m + h))`.

**Statements.**
* `f'(m) = −J m − h + β⁻¹ artanh m` on `(−1, 1)`; for `β > 0`, `f'(m) = 0` iff
  `m = tanh(β(J m + h))`;
* zero field (`h = 0`), `β > 0`: if `β J ≤ 1` the only solution is `m = 0`; a nonzero
  (spontaneously magnetized) solution exists iff `β J > 1`; for `J > 0` this reads
  `β > β_c = 1/J`, i.e. the critical point `β_c J = 1` (Curie temperature `k_B T_c = J`);
* in a field `h > 0`, `β > 0`, any `J`: a solution `m ∈ (0, 1)` exists;
* if `β J ≤ 1` there is at most one solution for every `h`, and for `β > 0` exactly one; for
  `h ≠ 0` it has the sign of `h` (`h m > 0`);
* the equation is odd under `(m, h) ↦ (−m, −h)`.

**Setting.** Real numbers; `J`, `h` and `β⁻¹ = k_B T` in a common energy unit (`J` already
includes the coordination number, `J = z J_pair` on a lattice). `β > 0`, `β J ≤ 1`, `β J > 1`,
`h > 0` and `m ∈ (−1, 1)` are explicit hypotheses where used; every solution of the
self-consistency equation automatically lies in `(−1, 1)`. `tanh`, `artanh`, `deriv` are
Mathlib's. The free energy reuses PT-05's `braggWilliamsFreeEnergy` (`k = 1`, `T_c = J`,
`T = β⁻¹`); the zero-field results are PT-05's Bragg–Williams results in Curie–Weiss variables
(`T_c/T = β J`).

**Not covered.** The derivation of mean-field theory from a lattice model, and its exactness for
the Ising model on the complete graph as `N → ∞` (the Curie–Weiss limit of CP-02); which
stationary point is the global minimizer of `f` (for `β J > 1`, `h ≠ 0` the equation can have
three solutions and the sign statement is not claimed there); the critical exponents
(`m ∼ (T_c − T)^{1/2}`, `χ ∼ |T − T_c|^{−1}`, `m ∼ h^{1/3}` at `T_c`); the Curie–Weiss law for the
susceptibility; the specific-heat jump.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Real Set Coelestis.PhaseTransformations

/-- Curie–Weiss (Weiss molecular-field) free energy per spin, as a function of the magnetization
per spin `m ∈ (−1, 1)`, with exchange `J`, external field `h` and inverse temperature `β`:
`f(m) = −(J/2) m² − h m + β⁻¹ [((1 + m)/2) ln((1 + m)/2) + ((1 − m)/2) ln((1 − m)/2)]`.
It is written as PT-05's Bragg–Williams free energy with `k = 1`, `T_c = J`, `T = β⁻¹`, minus
`h m`; `curieWeissFreeEnergy_eq` gives the explicit formula. -/
noncomputable def curieWeissFreeEnergy (J h β m : ℝ) : ℝ :=
  braggWilliamsFreeEnergy 1 J β⁻¹ m - h * m

/-- The Curie–Weiss critical inverse temperature `β_c = 1/J`. -/
noncomputable def curieWeissCriticalBeta (J : ℝ) : ℝ := J⁻¹

/-- The explicit form of the Curie–Weiss free energy per spin. -/
theorem curieWeissFreeEnergy_eq (J h β m : ℝ) :
    curieWeissFreeEnergy J h β m =
      -(J / 2) * m ^ 2 - h * m +
        β⁻¹ * ((1 + m) / 2 * log ((1 + m) / 2) + (1 - m) / 2 * log ((1 - m) / 2)) := by
  sorry

/-- First derivative: `f'(m) = −J m − h + β⁻¹ artanh m` on `(−1, 1)`. -/
theorem hasDerivAt_curieWeissFreeEnergy (J h β : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (curieWeissFreeEnergy J h β) (-J * m - h + β⁻¹ * artanh m) m := by
  sorry

/-- Stationarity is the self-consistency equation: for `β > 0` and `m ∈ (−1, 1)`,
`f'(m) = 0` iff `m = tanh(β(J m + h))`. -/
theorem curieWeiss_stationary_iff {J h β m : ℝ} (hβ : 0 < β) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    deriv (curieWeissFreeEnergy J h β) m = 0 ↔ m = tanh (β * (J * m + h)) := by
  sorry

/-- Above (or at) the critical temperature, zero field: for `β > 0` and `β J ≤ 1`, the only
solution of `m = tanh(β J m)` is `m = 0`. -/
theorem curieWeiss_zeroField_eq_zero {J β m : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1)
    (hm : m = tanh (β * (J * m))) : m = 0 := by
  sorry

/-- The self-consistency equation is odd under reversing magnetization and field together:
`m = tanh(β(J m + h))` iff `−m = tanh(β(J(−m) + (−h)))`. -/
theorem curieWeiss_selfConsistent_neg_iff {J h β m : ℝ} :
    m = tanh (β * (J * m + h)) ↔ -m = tanh (β * (J * -m + -h)) := by
  sorry

/-- Zero-field ordered solution: for `β > 0`, a solution `m > 0` of `m = tanh(β J m)` exists iff
`β J > 1`. -/
theorem curieWeiss_exists_pos_zeroField_iff {J β : ℝ} (hβ : 0 < β) :
    (∃ m, 0 < m ∧ m = tanh (β * (J * m))) ↔ 1 < β * J := by
  sorry

/-- Critical point `β_c J = 1`: for `β > 0`, a nonzero (spontaneously magnetized) solution of
`m = tanh(β J m)` exists iff `β J > 1`. -/
theorem curieWeiss_exists_ne_zero_zeroField_iff {J β : ℝ} (hβ : 0 < β) :
    (∃ m, m ≠ 0 ∧ m = tanh (β * (J * m))) ↔ 1 < β * J := by
  sorry

/-- The critical inverse temperature: for `J > 0` and `β > 0`, a nonzero solution of
`m = tanh(β J m)` exists iff `β > β_c = 1/J`. -/
theorem curieWeiss_exists_ne_zero_iff_criticalBeta_lt {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) :
    (∃ m, m ≠ 0 ∧ m = tanh (β * (J * m))) ↔ curieWeissCriticalBeta J < β := by
  sorry

/-- Magnetization in a field: for `β > 0` and `h > 0` (any exchange `J`), the self-consistency
equation `m = tanh(β(J m + h))` has a solution `m ∈ (0, 1)`. -/
theorem curieWeiss_exists_pos_of_field {J h β : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    ∃ m ∈ Ioo (0 : ℝ) 1, m = tanh (β * (J * m + h)) := by
  sorry

/-- Uniqueness for `β J ≤ 1`: if `β J ≤ 1`, the self-consistency equation `m = tanh(β(J m + h))`
has at most one solution, for every field `h`. -/
theorem curieWeiss_selfConsistent_unique {J h β m₁ m₂ : ℝ} (hβJ : β * J ≤ 1)
    (hm₁ : m₁ = tanh (β * (J * m₁ + h))) (hm₂ : m₂ = tanh (β * (J * m₂ + h))) : m₁ = m₂ := by
  sorry

/-- Existence and uniqueness for `β J ≤ 1`: for `β > 0` and `β J ≤ 1`, the self-consistency
equation `m = tanh(β(J m + h))` has exactly one solution, for every field `h`. -/
theorem curieWeiss_existsUnique {J h β : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1) :
    ∃! m, m = tanh (β * (J * m + h)) := by
  sorry

/-- The magnetization has the sign of the field when `β J ≤ 1`: for `β > 0`, `β J ≤ 1` and
`h ≠ 0`, every solution of `m = tanh(β(J m + h))` satisfies `h m > 0`. -/
theorem curieWeiss_field_mul_pos {J h β m : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1) (hh : h ≠ 0)
    (hm : m = tanh (β * (J * m + h))) : 0 < h * m := by
  sorry

end Coelestis.CriticalPhenomena
