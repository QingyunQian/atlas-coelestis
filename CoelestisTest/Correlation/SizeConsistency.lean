import Coelestis.Correlation.SizeConsistency

/-!
# Tests for CR-02 · Size inconsistency of truncated CI

1. **The hypotheses can hold together** (the statements are not vacuous): for every `g`, `Δ` the
   subsystem, dimer FCI and both CISD matrices are Hermitian, the configuration types are nonempty,
   and `g = 1 ≠ 0`.
2. **Known answers** for `g = 1`, `Δ = 2`: `E_CISD(A) = E_FCI(A) = 1 - √2 ≈ -0.414`,
   `E_FCI(A + A) = 2 - 2√2 ≈ -0.828`, `E_CISD(A + A) = 1 - √3 ≈ -0.732`; the CISD error of the dimer
   is `2√2 - √3 - 1 ≈ 0.096 > 0`, and it lies between `0.09` and `0.1`.
-/

namespace Coelestis.Correlation.Test

open Matrix

/-- Test 1a: every hypothesis of `cisd_not_size_consistent` is satisfiable, for every `g`, `Δ`. -/
example (g Δ : ℝ) :
    (truncCI (pairCI g Δ) pairRank 2).IsHermitian ∧ (pairCI g Δ).IsHermitian ∧
      (kronSum (pairCI g Δ) (pairCI g Δ)).IsHermitian ∧
      (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2).IsHermitian :=
  ⟨truncCI_isHermitian (pairCI_isHermitian g Δ) _ _, pairCI_isHermitian g Δ,
    kronSum_isHermitian (pairCI_isHermitian g Δ) (pairCI_isHermitian g Δ),
    truncCI_isHermitian (kronSum_isHermitian (pairCI_isHermitian g Δ) (pairCI_isHermitian g Δ))
      _ _⟩

/-- Test 1b: the hypotheses of `truncCI_eq_fci_of_rank_le` hold for the subsystem (both
configurations have rank `≤ 2`), and those of `kronSum_lowest_eigenvalue` for the dimer. -/
example : (∀ i, pairRank i ≤ 2) ∧ Nonempty (Fin 2) := ⟨by decide, ⟨0⟩⟩

/-- Test 1c: the CISD space of the dimer is nonempty (three configurations). -/
example : (rankLE dimerRank 2).card = 3 := by decide

/-- Test 2a: `E_CISD(A) = E_FCI(A) = 1 - √2` for `g = 1`, `Δ = 2`. -/
example (h : (truncCI (pairCI 1 2) pairRank 2).IsHermitian) :
    (⨅ i, h.eigenvalues i) = 1 - Real.sqrt 2 := by
  rw [pair_cisd_eq_fci 1 2 h (pairCI_isHermitian 1 2), pair_fci_energy 1 2 one_ne_zero]
  have : Real.sqrt (2 ^ 2 + 4 * 1 ^ 2) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [this]
  ring

/-- Test 2b: `E_FCI(A + A) = 2 - 2√2` for `g = 1`, `Δ = 2`. -/
example (h : (kronSum (pairCI 1 2) (pairCI 1 2)).IsHermitian) :
    (⨅ i, h.eigenvalues i) = 2 - 2 * Real.sqrt 2 := by
  rw [dimer_fci_energy 1 2 one_ne_zero]
  have : Real.sqrt (2 ^ 2 + 4 * 1 ^ 2) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [this]

/-- Test 2c: `E_CISD(A + A) = 1 - √3` for `g = 1`, `Δ = 2`. -/
example (h : (truncCI (kronSum (pairCI 1 2) (pairCI 1 2)) dimerRank 2).IsHermitian) :
    (⨅ i, h.eigenvalues i) = 1 - Real.sqrt 3 := by
  rw [dimer_cisd_energy 1 2 one_ne_zero]
  have : Real.sqrt (2 ^ 2 + 8 * 1 ^ 2) = 2 * Real.sqrt 3 := by
    rw [show (2 : ℝ) ^ 2 + 8 * 1 ^ 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [this]
  ring

/-- Test 2d: the dimer CISD error `E_CISD(A + A) - E_FCI(A + A) = 2√2 - √3 - 1` lies in
`(0.09, 0.1)`. -/
example : 0.09 < (1 - Real.sqrt 3) - (2 - 2 * Real.sqrt 2) ∧
    (1 - Real.sqrt 3) - (2 - 2 * Real.sqrt 2) < 0.1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2' := Real.sqrt_nonneg 2
  have h3' := Real.sqrt_nonneg 3
  -- √2 ∈ (1.4142, 1.4143), √3 ∈ (1.7320, 1.7321)
  have a1 : 1.4142 < Real.sqrt 2 := by nlinarith
  have a2 : Real.sqrt 2 < 1.4143 := by nlinarith
  have b1 : 1.7320 < Real.sqrt 3 := by nlinarith
  have b2 : Real.sqrt 3 < 1.7321 := by nlinarith
  constructor <;> linarith

end Coelestis.Correlation.Test
