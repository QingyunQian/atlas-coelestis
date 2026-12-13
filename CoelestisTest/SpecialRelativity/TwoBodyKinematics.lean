import Coelestis.SpecialRelativity.TwoBodyKinematics

/-!
# Tests for SR-13 · Two-body kinematics and threshold energies

Units with `c = 1`.

1. **The hypotheses can hold together** (fixed target): a projectile of mass `3` with energy `5`
   and momentum `4` along the first axis, `p_a = (5; 4, 0, 0)`, hits a target of mass `1` at rest.
   Elastic scattering into the same two particles satisfies all hypotheses of
   `threshold_of_conservation` and `threshold_energy_fixedTarget` (final masses `3`, `1`, `M = 4`).
2. **Known answer**: `s = m_a² + m_b² + 2 E_a m_b = 9 + 1 + 10 = 20`, which also equals
   `(5 + 1)² - 4² = 20` computed directly; the bound reads `16 ≤ 20`.
3. **The hypotheses can hold together** (centre-of-momentum frame): `M = 5` decaying into masses
   `3` and `0`, `p₁ = (17/5; 8/5, 0, 0)`, `p₂ = (8/5; -8/5, 0, 0)`.
4. **Known answers**: `E₁* = (25 + 9 - 0)/10 = 17/5` and `|p⃗*| = √(16 · 16)/10 = 8/5`.
5. **Known answer** (antiproton threshold): `p + p → p + p + p + p̄` has `M = 4 m_p`, so the lab
   threshold is `(16 - 1 - 1)/2 = 7` proton masses.
-/

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector

/-- Projectile of mass `3`, energy `5`, momentum `4` along the first axis. -/
def pa : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 5) ![4, 0, 0] μ

theorem pa_shell : ⟪pa, pa⟫ₘ = 3 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pa]; norm_num

theorem target_shell : ⟪fourMomentum 1 1 0, fourMomentum 1 1 0⟫ₘ = 1 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]
  simp [fourMomentum, energy_zero, momentum]

/-- The elastic final state: the projectile and the target, unchanged. -/
noncomputable def finalP : Fin 2 → Lorentz.Vector 3 := ![pa, fourMomentum 1 1 0]
/-- Final masses `3` and `1`. -/
def finalM : Fin 2 → ℝ := ![3, 1]

theorem final_shell : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
    ⟪finalP i, finalP i⟫ₘ = finalM i ^ 2 * 1 ^ 2 := by
  intro i _; fin_cases i
  · exact pa_shell
  · exact target_shell

theorem final_fut : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (finalP i).timeComponent := by
  intro i _; fin_cases i
  · simp [finalP, pa]
  · simp [finalP, fourMomentum, energy_zero]

theorem final_mass_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ finalM i := by
  intro i _; fin_cases i <;> simp [finalM]

theorem final_cons : pa + fourMomentum 1 1 0 = ∑ i, finalP i := by
  simp [Fin.sum_univ_two, finalP]

theorem final_total : ∑ i, finalM i = 4 := by
  simp [Fin.sum_univ_two, finalM]; norm_num

/-- Test 2: `s = 9 + 1 + 2 · 5 · 1 = 20` from the fixed-target formula. -/
example : mandelstamS pa (fourMomentum 1 1 0) = 20 := by
  rw [mandelstamS_fixedTarget one_pos pa_shell]; simp [pa]; norm_num

/-- Test 2: the same `s = 20` computed directly from `p_a + p_b = (6; 4, 0, 0)`. -/
example : mandelstamS pa (fourMomentum 1 1 0) = 20 := by
  rw [mandelstamS, minkowskiProduct_toCoord, Fin.sum_univ_three]
  simp [apply_add, pa, fourMomentum, energy_zero, momentum]; norm_num

/-- Test 1: all hypotheses of `threshold_of_conservation` hold; it gives `(3 + 1)² ≤ s`. -/
example : (∑ i, finalM i) ^ 2 * 1 ^ 2 ≤ mandelstamS pa (fourMomentum 1 1 0) :=
  threshold_of_conservation Finset.univ one_pos final_mass_nonneg final_shell final_fut final_cons

/-- Test 1: all hypotheses of `threshold_energy_fixedTarget` hold; the threshold
`(16 - 9 - 1)/2 = 3` lies below `E_a = 5`. -/
example : ((4 : ℝ) ^ 2 - 3 ^ 2 - 1 ^ 2) * 1 ^ 2 / (2 * 1) ≤ 1 * pa.timeComponent :=
  threshold_energy_fixedTarget Finset.univ one_pos one_pos final_mass_nonneg final_shell final_fut
    final_total pa_shell final_cons

/-- Test 5: the antiproton production threshold is `7 m_p` (`m_p = 1`). -/
example : ((4 : ℝ) ^ 2 - 1 ^ 2 - 1 ^ 2) * 1 ^ 2 / (2 * 1) = 7 := by norm_num

/-- Decay products of a mass-`5` particle at rest: mass `3` and a massless particle. -/
noncomputable def p₁ : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 17 / 5) ![8 / 5, 0, 0] μ
noncomputable def p₂ : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 8 / 5) ![-(8 / 5), 0, 0] μ

theorem p₁_shell : ⟪p₁, p₁⟫ₘ = 3 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [p₁]; norm_num

theorem p₂_shell : ⟪p₂, p₂⟫ₘ = 0 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [p₂]

theorem decay_cons : fourMomentum 5 1 0 = p₁ + p₂ := by
  apply Lorentz.Vector.ext_of_apply
  intro μ
  rcases μ with i | i
  · fin_cases i
    simp [apply_add, p₁, p₂, fourMomentum, energy_zero]; norm_num
  · fin_cases i <;> simp [apply_add, p₁, p₂, fourMomentum, momentum]

/-- Test 4: `twoBodyMomentum 5 3 0 = √256 / 10 = 8/5`. -/
theorem twoBodyMomentum_5_3_0 : twoBodyMomentum 5 3 0 = 8 / 5 := by
  rw [twoBodyMomentum, show ((5 : ℝ) ^ 2 - (3 + 0) ^ 2) * (5 ^ 2 - (3 - 0) ^ 2) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 3 + 4: `twoBody_energy` applies and gives `E₁* = 17/5`, matching `p₁⁰`. -/
example : (1 : ℝ) * p₁.timeComponent = (5 ^ 2 + 3 ^ 2 - 0 ^ 2) * 1 ^ 2 / (2 * 5) :=
  twoBody_energy one_pos (by norm_num) p₁_shell p₂_shell decay_cons

example : ((5 : ℝ) ^ 2 + 3 ^ 2 - 0 ^ 2) * 1 ^ 2 / (2 * 5) = 17 / 5 := by norm_num

/-- Test 3 + 4: `twoBody_momentum` applies; `|p⃗₁| = 8/5` both directly and from the formula. -/
example : ‖p₁.spatialPart‖ = 1 * twoBodyMomentum 5 3 0 :=
  (twoBody_momentum one_pos (by norm_num) p₁_shell p₂_shell decay_cons).2

example : ‖p₁.spatialPart‖ = 8 / 5 := by
  rw [(twoBody_momentum one_pos (by norm_num) p₁_shell p₂_shell decay_cons).2,
    twoBodyMomentum_5_3_0, one_mul]

/-- Test 3: the explicit decay is future-directed, so `exists_twoBody_iff` gives `3 + 0 ≤ 5`. -/
example : (3 : ℝ) + 0 ≤ 5 :=
  (exists_twoBody_iff one_pos (by norm_num) (by norm_num) le_rfl).1
    ⟨p₁, p₂, p₁_shell, p₂_shell, by simp [p₁]; norm_num, by simp [p₂]; norm_num, decay_cons⟩

/-- Below threshold: masses `3` and `3` cannot share `(5, 0⃗)`. -/
example : ¬ ∃ q₁ q₂ : Lorentz.Vector 3, ⟪q₁, q₁⟫ₘ = 3 ^ 2 * 1 ^ 2 ∧ ⟪q₂, q₂⟫ₘ = 3 ^ 2 * 1 ^ 2 ∧
    0 ≤ q₁.timeComponent ∧ 0 ≤ q₂.timeComponent ∧ fourMomentum 5 1 0 = q₁ + q₂ := by
  rw [exists_twoBody_iff one_pos (by norm_num) (by norm_num) (by norm_num)]; norm_num

end Coelestis.SpecialRelativity.Test
