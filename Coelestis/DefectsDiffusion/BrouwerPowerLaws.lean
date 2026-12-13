import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# DD-13 · Kröger–Vink defect equilibria and Brouwer power laws (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/BrouwerPowerLaws.lean`, under the
same names. Catalogue id DD-13. The setting, the assumptions and what is not covered are as in the
statement file; in particular, which neutrality regime applies is a hypothesis about the dominant
species, not something proved.

**Proof sketch.** Regime I: substituting `v = n/2` into `v n² p_O₂^{1/2} = K_R` gives
`n³ p_O₂^{1/2} = 2K_R`. The closed form `N = (2K_R)^{1/3} p_O₂^{−1/6}` satisfies the same equation
(`(x^{1/3})³ = x` and `p_O₂^{−1/2} p_O₂^{1/2} = 1` via `Real.rpow_mul`, `Real.rpow_add`), so
`n³ = N³`, and injectivity of `x ↦ x³` on `x ≥ 0` gives `n = N`. Since `8^{1/3} = 2`,
`N = 2 (K_R/4)^{1/3} p_O₂^{−1/6}`, which gives `v = N/2`. The converse is the same computation.
Acceptor regime: `v = [A′]/2` turns the mass-action law into `n² p_O₂^{1/2} = 2K_R/[A′]`, solved
uniquely by the square root in the same way. In both regimes `p = K_i/n`, and the reciprocal is
rewritten with `Real.rpow_neg` and `Real.div_rpow`.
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

private lemma rpow_pow' {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (k : ℕ) : (x ^ r) ^ k = x ^ (r * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private lemma rpow_mul_rpow_cancel {P : ℝ} (hP : 0 < P) {r s : ℝ} (hrs : r + s = 0) :
    P ^ r * P ^ s = 1 := by
  rw [← Real.rpow_add hP, hrs, Real.rpow_zero]

/-- The Regime I electron concentration is positive (so the closed form is an admissible
solution). -/
theorem reducedElectrons_pos {KR P : ℝ} (hKR : 0 < KR) (hP : 0 < P) :
    0 < reducedElectrons KR P := by
  unfold reducedElectrons; positivity

/-- The Regime I vacancy concentration is positive. -/
theorem reducedVacancies_pos {KR P : ℝ} (hKR : 0 < KR) (hP : 0 < P) :
    0 < reducedVacancies KR P := by
  unfold reducedVacancies; positivity

/-- The acceptor-regime electron concentration is positive. -/
theorem acceptorElectrons_pos {KR A P : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P) :
    0 < acceptorElectrons KR A P := by
  unfold acceptorElectrons; positivity

private lemma reducedElectrons_cube {KR P : ℝ} (hKR : 0 < KR) (hP : 0 < P) :
    reducedElectrons KR P ^ 3 * P ^ ((1 : ℝ) / 2) = 2 * KR := by
  unfold reducedElectrons
  rw [mul_pow, rpow_pow' (by positivity), rpow_pow' hP.le, mul_assoc,
    rpow_mul_rpow_cancel hP (by norm_num)]
  norm_num

private lemma reducedElectrons_eq_two_mul {KR P : ℝ} (hKR : 0 < KR) :
    reducedElectrons KR P = 2 * reducedVacancies KR P := by
  unfold reducedElectrons reducedVacancies
  have h8 : (2 * KR) = 8 * (KR / 4) := by ring
  have h2 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8, Real.mul_rpow (by norm_num) (by positivity), h2]
  ring

/-- **Regime I (reduction).** For `n > 0`, the reduction mass-action law
`[V_O^••] n² p_O₂^{1/2} = K_R` together with the approximate neutrality `n = 2[V_O^••]` holds
exactly when `n = (2K_R)^{1/3} p_O₂^{−1/6}` and `[V_O^••] = (K_R/4)^{1/3} p_O₂^{−1/6}`. -/
theorem reduced_regime_iff {KR P n v : ℝ} (hKR : 0 < KR) (hP : 0 < P) (hn : 0 < n) :
    (v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR ∧ n = 2 * v) ↔
      (n = reducedElectrons KR P ∧ v = reducedVacancies KR P) := by
  constructor
  · rintro ⟨hMass, hNeutral⟩
    have hv : v = n / 2 := by linarith
    have hcube : n ^ 3 * P ^ ((1 : ℝ) / 2) = 2 * KR := by
      rw [← hMass, hv]; ring
    have hPpos : 0 < P ^ ((1 : ℝ) / 2) := by positivity
    have heq : n ^ 3 = reducedElectrons KR P ^ 3 := by
      have := (reducedElectrons_cube hKR hP).trans hcube.symm
      exact (mul_right_cancel₀ hPpos.ne' this).symm
    have hnE : n = reducedElectrons KR P :=
      (pow_left_inj₀ hn.le (reducedElectrons_pos hKR hP).le (by norm_num)).mp heq
    refine ⟨hnE, ?_⟩
    rw [hv, hnE, reducedElectrons_eq_two_mul hKR]; ring
  · rintro ⟨hnE, hvV⟩
    have hrel := reducedElectrons_eq_two_mul (P := P) hKR
    refine ⟨?_, by rw [hnE, hvV, hrel]⟩
    have hcube := reducedElectrons_cube hKR hP
    rw [hvV, hnE]
    rw [hrel] at hcube ⊢
    nlinarith [hcube]

/-- **Regime I minority holes.** Adding the intrinsic equilibrium `n p = K_i` gives
`p = K_i (2K_R)^{−1/3} p_O₂^{+1/6}`. -/
theorem reduced_regime_holes {KR Ki P n v p : ℝ} (hKR : 0 < KR) (hP : 0 < P) (hn : 0 < n)
    (hMass : v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR) (hNeutral : n = 2 * v)
    (hIntrinsic : n * p = Ki) :
    p = reducedHoles KR Ki P := by
  have hnE := ((reduced_regime_iff hKR hP hn).mp ⟨hMass, hNeutral⟩).1
  have hp : p = Ki / n := by field_simp; linarith
  rw [hp, hnE]
  unfold reducedElectrons reducedHoles
  rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, show (-(1 : ℝ) / 6) = -((1 : ℝ) / 6) by ring,
    Real.rpow_neg (x := 2 * KR) (by positivity), Real.rpow_neg (x := P) hP.le]
  field_simp

private lemma acceptorElectrons_sq {KR A P : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P) :
    acceptorElectrons KR A P ^ 2 * P ^ ((1 : ℝ) / 2) = 2 * KR / A := by
  unfold acceptorElectrons
  rw [mul_pow, rpow_pow' (by positivity), rpow_pow' hP.le, mul_assoc,
    rpow_mul_rpow_cancel hP (by norm_num)]
  norm_num

/-- **Acceptor-dominated regime.** For `n > 0` and a fixed acceptor concentration `[A′] > 0`,
the mass-action law together with the approximate neutrality `[A′] = 2[V_O^••]` holds exactly
when `n = (2K_R/[A′])^{1/2} p_O₂^{−1/4}` and `[V_O^••] = [A′]/2`. -/
theorem acceptor_regime_iff {KR A P n v : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P)
    (hn : 0 < n) :
    (v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR ∧ A = 2 * v) ↔
      (n = acceptorElectrons KR A P ∧ v = A / 2) := by
  have hsq := acceptorElectrons_sq hKR hA hP
  constructor
  · rintro ⟨hMass, hNeutral⟩
    have hv : v = A / 2 := by linarith
    have hPpos : 0 < P ^ ((1 : ℝ) / 2) := by positivity
    have hn2 : n ^ 2 * P ^ ((1 : ℝ) / 2) = 2 * KR / A := by
      rw [← hMass, hv]; field_simp
    have heq : n ^ 2 = acceptorElectrons KR A P ^ 2 :=
      mul_right_cancel₀ hPpos.ne' (hn2.trans hsq.symm)
    exact ⟨(pow_left_inj₀ hn.le (acceptorElectrons_pos hKR hA hP).le (by norm_num)).mp heq, hv⟩
  · rintro ⟨hnE, hvV⟩
    refine ⟨?_, by rw [hvV]; ring⟩
    rw [hnE, hvV, mul_assoc, hsq]
    field_simp

/-- **Acceptor-regime holes.** Adding `n p = K_i` gives `p = K_i ([A′]/(2K_R))^{1/2} p_O₂^{+1/4}`. -/
theorem acceptor_regime_holes {KR Ki A P n v p : ℝ} (hKR : 0 < KR) (hA : 0 < A) (hP : 0 < P)
    (hn : 0 < n) (hMass : v * n ^ 2 * P ^ ((1 : ℝ) / 2) = KR) (hNeutral : A = 2 * v)
    (hIntrinsic : n * p = Ki) :
    p = acceptorHoles KR Ki A P := by
  have hnE := ((acceptor_regime_iff hKR hA hP hn).mp ⟨hMass, hNeutral⟩).1
  have hp : p = Ki / n := by field_simp; linarith
  rw [hp, hnE]
  unfold acceptorElectrons acceptorHoles
  rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hP.le,
    Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity)]
  field_simp

end Coelestis.DefectsDiffusion
