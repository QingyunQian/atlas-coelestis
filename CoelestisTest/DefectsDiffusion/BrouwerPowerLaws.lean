import Coelestis.DefectsDiffusion.BrouwerPowerLaws

/-!
# Tests for DD-13 · Kröger–Vink defect equilibria and Brouwer power laws

1. **The hypotheses can hold together (Regime I)**: `K_R = 4`, `p_O₂ = 1`, `n = 2`,
   `[V_O^••] = 1`, `K_i = 2`, `p = 1` satisfy `v n² p_O₂^{1/2} = K_R`, `n = 2v` and `n p = K_i`,
   and the Regime I theorems apply.
2. **Known answer (Regime I)**: `n(K_R = 4, p_O₂ = 1) = 8^{1/3} = 2` and
   `[V_O^••] = 1^{1/3} = 1`; raising `p_O₂` to `64 = 2⁶` halves both (`p_O₂^{−1/6} = 1/2`), the
   `−1/6` power law.
3. **The hypotheses can hold together (acceptor regime)**: `K_R = 2`, `[A′] = 1`, `p_O₂ = 1`,
   `n = 2`, `[V_O^••] = 1/2`, `K_i = 2`, `p = 1`.
4. **Known answer (acceptor regime)**: `n(K_R = 2, [A′] = 1, p_O₂ = 16) = 4^{1/2} · 16^{−1/4} = 1`,
   and the holes `p = 2 · (1/4)^{1/2} · 16^{1/4} = 2`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

private lemma rpow_of_pow {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (r : ℝ) (hr : r * k = 1) :
    (b ^ k) ^ r = b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_comm, hr, Real.rpow_one]

private lemma rpow_of_pow_neg {b : ℝ} (hb : 0 < b) (k : ℕ) (r : ℝ) (hr : r * k = -1) :
    (b ^ k) ^ r = b⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, mul_comm, hr, Real.rpow_neg_one]

/-- Test 2: `n(4, 1) = 2`. -/
theorem reducedElectrons_four_one : reducedElectrons 4 1 = 2 := by
  unfold reducedElectrons
  rw [Real.one_rpow, show (2 * 4 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
    rpow_of_pow (by norm_num) 3 _ (by norm_num)]
  norm_num

/-- Test 2: `[V_O^••](4, 1) = 1`. -/
theorem reducedVacancies_four_one : reducedVacancies 4 1 = 1 := by
  unfold reducedVacancies
  norm_num

/-- Test 2: at `p_O₂ = 64` the electron concentration halves to `1`. -/
theorem reducedElectrons_four_sixtyfour : reducedElectrons 4 64 = 1 := by
  unfold reducedElectrons
  rw [show (2 * 4 : ℝ) = 2 ^ (3 : ℕ) by norm_num, rpow_of_pow (by norm_num) 3 _ (by norm_num),
    show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, rpow_of_pow_neg (by norm_num) 6 _ (by norm_num)]
  norm_num

/-- Test 1: the Regime I hypotheses hold together, and the theorems recover the closed forms. -/
example : (1 : ℝ) * 2 ^ 2 * (1 : ℝ) ^ ((1 : ℝ) / 2) = 4 ∧ (2 : ℝ) = 2 * 1 ∧ (2 : ℝ) * 1 = 2 ∧
    ((2 : ℝ) = reducedElectrons 4 1 ∧ (1 : ℝ) = reducedVacancies 4 1) ∧
    (1 : ℝ) = reducedHoles 4 2 1 := by
  have hMass : (1 : ℝ) * 2 ^ 2 * (1 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by norm_num
  have hNeutral : (2 : ℝ) = 2 * 1 := by norm_num
  have hIntrinsic : (2 : ℝ) * 1 = 2 := by norm_num
  exact ⟨hMass, hNeutral, hIntrinsic,
    (reduced_regime_iff (by norm_num) (by norm_num) (by norm_num)).mp ⟨hMass, hNeutral⟩,
    reduced_regime_holes (by norm_num) (by norm_num) (by norm_num) hMass hNeutral hIntrinsic⟩

/-- Test 4: `n(K_R = 2, [A′] = 1, p_O₂ = 16) = 1`. -/
theorem acceptorElectrons_two_one_sixteen : acceptorElectrons 2 1 16 = 1 := by
  unfold acceptorElectrons
  rw [show (2 * 2 / 1 : ℝ) = 2 ^ (2 : ℕ) by norm_num, rpow_of_pow (by norm_num) 2 _ (by norm_num),
    show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, rpow_of_pow_neg (by norm_num) 4 _ (by norm_num)]
  norm_num

/-- Test 4: the acceptor-regime holes at `K_i = 2`, `K_R = 2`, `[A′] = 1`, `p_O₂ = 16` are `2`. -/
theorem acceptorHoles_two_two_one_sixteen : acceptorHoles 2 2 1 16 = 2 := by
  unfold acceptorHoles
  rw [show (1 / (2 * 2) : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num,
    rpow_of_pow (by norm_num) 2 _ (by norm_num),
    show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, rpow_of_pow (by norm_num) 4 _ (by norm_num)]
  norm_num

/-- Test 3: the acceptor-regime hypotheses hold together, and the theorems recover the closed
forms. -/
example : (1 / 2 : ℝ) * 2 ^ 2 * (1 : ℝ) ^ ((1 : ℝ) / 2) = 2 ∧ (1 : ℝ) = 2 * (1 / 2) ∧
    ((2 : ℝ) = acceptorElectrons 2 1 1 ∧ (1 / 2 : ℝ) = 1 / 2) ∧
    (1 : ℝ) = acceptorHoles 2 2 1 1 := by
  have hMass : (1 / 2 : ℝ) * 2 ^ 2 * (1 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by norm_num
  have hNeutral : (1 : ℝ) = 2 * (1 / 2) := by norm_num
  have hIntrinsic : (2 : ℝ) * 1 = 2 := by norm_num
  exact ⟨hMass, hNeutral,
    (acceptor_regime_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
      ⟨hMass, hNeutral⟩,
    acceptor_regime_holes (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMass hNeutral
      hIntrinsic⟩

end Coelestis.DefectsDiffusion.Test
