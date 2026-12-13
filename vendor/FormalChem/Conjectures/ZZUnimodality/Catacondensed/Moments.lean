import Conjectures.ZZUnimodality.ShiftedUnimodality.TiltedMoments
import Conjectures.ZZUnimodality.HexagonalSystems.RightHalfMonotone

namespace ZZCatacondensedUnimod
open Polynomial ZZUnimodalityProof

def mass (P : ℕ[X]) (t : ℝ) (i : ℕ) : ℝ := P.coeff i * t^i

theorem partition_sum (P : ℕ[X]) (t : ℝ) :
    Z t P = ∑ i ∈ P.support, mass P t i := by
  simp [Z, eval₂_eq_sum, sum_def, mass]

theorem first_sum (P : ℕ[X]) (t : ℝ) :
    first t P = ∑ i ∈ P.support, mass P t i * i := by
  unfold first
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [derivative_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | zero => simp [mass]
  | succ n => simp only [C_mul_X_pow_eq_monomial, derivative_monomial]; simp [Z, mass, pow_succ]; ring

theorem second_sum (P : ℕ[X]) (t : ℝ) :
    second t P = ∑ i ∈ P.support, mass P t i * (i:ℝ)^2 := by
  rw [second, first_sum]
  conv_lhs => enter [2,2]; rw [P.as_sum_support_C_mul_X_pow]
  rw [derivative_sum, derivative_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with _ | (_ | n)
  · simp [mass]
  · simp [mass, Z, derivative_mul]
  · simp only [C_mul_X_pow_eq_monomial, derivative_monomial]; simp [mass, Z, pow_succ]; ring

theorem partition_pos_of_ne_zero {P : ℕ[X]} (h : P ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < Z t P := by
  rw [partition_sum]
  apply Finset.sum_pos
  · intro i hi
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hi)) (pow_pos ht _)
  · exact support_nonempty.mpr h

theorem centered_sum (P : ℕ[X]) (t : ℝ) (hp : Z t P ≠ 0) :
    ∑ i ∈ P.support, mass P t i * ((i:ℝ)-mean t P)^2 = Z t P * variance t P := by
  calc
    _ = ∑ i ∈ P.support, (mass P t i*i^2 - mass P t i*i*(2*mean t P)
          + mass P t i*(mean t P)^2) := by
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← partition_sum, ← first_sum, ← second_sum]
      unfold variance mean
      field_simp
      ring

end ZZCatacondensedUnimod
