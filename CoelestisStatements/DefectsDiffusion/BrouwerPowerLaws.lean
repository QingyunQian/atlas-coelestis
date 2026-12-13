import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# DD-13 · Kröger–Vink defect equilibria and Brouwer power laws (statement)

**Theory.** In an oxide `MO` the defect concentrations are fixed by mass-action laws for the
defect reactions, written in Kröger–Vink notation, together with charge neutrality. When one
positive and one negative species dominate the neutrality condition, the concentrations become
power laws in the oxygen partial pressure `p_O₂` (Brouwer approximation; Kröger and Vink 1956).

**Setting.** Ideal dilute defects, concentrations and pressure as positive reals, exponents as
`Real.rpow`. Species: doubly ionized oxygen vacancies `[V_O^••] = v`, electrons `n`, holes `p`,
and an optional fixed concentration `[A′] = A` of singly charged acceptors.
* Reduction `O_O^x ⇌ V_O^•• + 2e′ + ½O₂(g)`, mass action `v n² p_O₂^{1/2} = K_R`.
* Intrinsic electronic equilibrium `0 ⇌ e′ + h^•`, mass action `n p = K_i`.
* Full charge neutrality `n + [A′] = 2[V_O^••] + p` for a singly charged acceptor.

**Assumptions** (explicit hypotheses): `K_R > 0`, `p_O₂ > 0`, `n > 0`, and `[A′] > 0` in the
acceptor regime. The hole-concentration identities are algebraically valid for any real `K_i`;
the physical interpretation requires `K_i > 0`, which their signatures do not assume.
The mass-action laws are hypotheses. Full neutrality is **not** used: each
theorem instead takes the approximate (Brouwer) neutrality condition of its regime as a
hypothesis, and its conclusion is an exact consequence of that condition and the mass-action laws.
* Regime I (reduction, n-type): `n = 2[V_O^••]` (holes and acceptors neglected). Then
  `n = (2K_R)^{1/3} p_O₂^{−1/6}` and `[V_O^••] = (K_R/4)^{1/3} p_O₂^{−1/6}`, and these are the
  unique solutions with `n > 0`; with `n p = K_i`, `p = K_i (2K_R)^{−1/3} p_O₂^{+1/6}`.
* Acceptor-dominated regime: `[A′] = 2[V_O^••]` (electrons and holes neglected in neutrality).
  Then `[V_O^••] = [A′]/2` is constant, `n = (2K_R/[A′])^{1/2} p_O₂^{−1/4}` uniquely, and with
  `n p = K_i`, `p = K_i ([A′]/(2K_R))^{1/2} p_O₂^{+1/4}`.

Which regime applies is an assumption about which species dominate the neutrality condition at
the given `p_O₂`; it is not proved here, and the files do not show that the neglected terms are
small.

**Not covered here.** Activity coefficients and non-ideal (interacting) defects; defect
association and clustering; other defect species (oxygen interstitials, metal vacancies) and the
oxidation regime they produce; the temperature dependence of `K_R` and `K_i`; the full Brouwer
diagram, its crossovers between regimes and the solution of full neutrality.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/DefectsDiffusion/BrouwerPowerLaws.lean` under the same names.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- Regime I (reduction, `n = 2[V_O^••]`) electron concentration
`n = (2 K_R)^{1/3} p_O₂^{−1/6}`; `KR` is the reduction constant and `P` the oxygen partial
pressure. -/
noncomputable def reducedElectrons (KR P : ℝ) : ℝ :=
  (2 * KR) ^ ((1 : ℝ) / 3) * P ^ (-(1 : ℝ) / 6)

/-- Regime I oxygen-vacancy concentration `[V_O^••] = (K_R/4)^{1/3} p_O₂^{−1/6}`. -/
noncomputable def reducedVacancies (KR P : ℝ) : ℝ :=
  (KR / 4) ^ ((1 : ℝ) / 3) * P ^ (-(1 : ℝ) / 6)

/-- Regime I minority-hole concentration `p = K_i (2 K_R)^{−1/3} p_O₂^{+1/6}`; `Ki` is the
intrinsic electronic constant. -/
noncomputable def reducedHoles (KR Ki P : ℝ) : ℝ :=
  Ki * (2 * KR) ^ (-(1 : ℝ) / 3) * P ^ ((1 : ℝ) / 6)

/-- Acceptor-dominated regime (`[A′] = 2[V_O^••]`) electron concentration
`n = (2 K_R/[A′])^{1/2} p_O₂^{−1/4}`; `A` is the fixed acceptor concentration `[A′]`. -/
noncomputable def acceptorElectrons (KR A P : ℝ) : ℝ :=
  (2 * KR / A) ^ ((1 : ℝ) / 2) * P ^ (-(1 : ℝ) / 4)

/-- Acceptor-dominated regime hole concentration `p = K_i ([A′]/(2 K_R))^{1/2} p_O₂^{+1/4}`. -/
noncomputable def acceptorHoles (KR Ki A P : ℝ) : ℝ :=
  Ki * (A / (2 * KR)) ^ ((1 : ℝ) / 2) * P ^ ((1 : ℝ) / 4)

/-- The Regime I electron concentration is positive (so the closed form is an admissible
solution). -/
theorem reducedElectrons_pos {KR P : ℝ} (hKR : 0 < KR) (hP : 0 < P) :
    0 < reducedElectrons KR P := by
  sorry

/-- The Regime I vacancy concentration is positive. -/
theorem reducedVacancies_pos {KR P : ℝ} (hKR : 0 < KR) (hP : 0 < P) :
    0 < reducedVacancies KR P := by
  sorry

/-- The acceptor-regime electron concentration is positive. -/
theorem acceptorElectrons_pos {KR A P : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P) :
    0 < acceptorElectrons KR A P := by
  sorry

/-- **Regime I (reduction).** For `n > 0`, the reduction mass-action law
`[V_O^••] n² p_O₂^{1/2} = K_R` together with the approximate neutrality `n = 2[V_O^••]` holds
exactly when `n = (2K_R)^{1/3} p_O₂^{−1/6}` and `[V_O^••] = (K_R/4)^{1/3} p_O₂^{−1/6}`. -/
theorem reduced_regime_iff {KR P n v : ℝ} (hKR : 0 < KR) (hP : 0 < P) (hn : 0 < n) :
    (v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR ∧ n = 2 * v) ↔
      (n = reducedElectrons KR P ∧ v = reducedVacancies KR P) := by
  sorry

/-- **Regime I minority holes.** Adding the intrinsic equilibrium `n p = K_i` gives
`p = K_i (2K_R)^{−1/3} p_O₂^{+1/6}`. -/
theorem reduced_regime_holes {KR Ki P n v p : ℝ} (hKR : 0 < KR) (hP : 0 < P) (hn : 0 < n)
    (hMass : v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR) (hNeutral : n = 2 * v)
    (hIntrinsic : n * p = Ki) :
    p = reducedHoles KR Ki P := by
  sorry

/-- **Acceptor-dominated regime.** For `n > 0` and a fixed acceptor concentration `[A′] > 0`,
the mass-action law together with the approximate neutrality `[A′] = 2[V_O^••]` holds exactly
when `n = (2K_R/[A′])^{1/2} p_O₂^{−1/4}` and `[V_O^••] = [A′]/2`. -/
theorem acceptor_regime_iff {KR A P n v : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P)
    (hn : 0 < n) :
    (v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR ∧ A = 2 * v) ↔
      (n = acceptorElectrons KR A P ∧ v = A / 2) := by
  sorry

/-- **Acceptor-regime holes.** Adding `n p = K_i` gives `p = K_i ([A′]/(2K_R))^{1/2} p_O₂^{+1/4}`. -/
theorem acceptor_regime_holes {KR Ki A P n v p : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P)
    (hn : 0 < n) (hMass : v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR) (hNeutral : A = 2 * v)
    (hIntrinsic : n * p = Ki) :
    p = acceptorHoles KR Ki A P := by
  sorry

end Coelestis.DefectsDiffusion
