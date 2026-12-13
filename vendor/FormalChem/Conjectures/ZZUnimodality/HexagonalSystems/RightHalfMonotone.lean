import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff

namespace ZZUnimodality
open Polynomial

theorem coeff_shift (p : ℕ[X]) (k : ℕ) :
    (p.comp (X + 1)).coeff k = ∑ j ∈ p.support, p.coeff j * j.choose k := by
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_add_one_pow, Nat.cast_id]

theorem weighted_shift_coeff_le (p : ℕ[X]) (k : ℕ) :
    (k + 1) * (p.comp (X + 1)).coeff (k + 1) ≤
      (p.natDegree - k) * (p.comp (X + 1)).coeff k := by
  rw [coeff_shift, coeff_shift, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ = p.coeff j * (j.choose (k + 1) * (k + 1)) := by ac_rfl
    _ = p.coeff j * (j.choose k * (j - k)) := by rw [Nat.choose_succ_right_eq]
    _ ≤ p.coeff j * (j.choose k * (p.natDegree - k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (le_natDegree_of_mem_supp _ hj) _))
    _ = _ := by ac_rfl

theorem right_half_antitone (p : ℕ[X]) (k : ℕ) (hk : p.natDegree ≤ 2*k+1) :
    (p.comp (X + 1)).coeff (k + 1) ≤ (p.comp (X + 1)).coeff k := by
  have h := (weighted_shift_coeff_le p k).trans (Nat.mul_le_mul_right _
    (show p.natDegree - k ≤ k + 1 by omega))
  exact Nat.le_of_mul_le_mul_left h (by omega)

end ZZUnimodality
