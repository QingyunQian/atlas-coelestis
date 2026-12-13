import Mathlib
import Math.Lorentz.Spinor
import Math.Lorentz.Minkowski
import Math.Lorentz.MatrixAnalysis
import Math.Lorentz.MatrixExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Exponential

open Complex Matrix Geometry Geometry.SpinorTopology Geometry.MatrixAnalysis
open scoped Matrix ComplexOrder

lemma isHerm_two_by_two (a d : ℝ) (c : ℂ) :
    (!![(a : ℂ), c; star c, (d : ℂ)]).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma complex_alg_id (a d : ℝ) (c v0 v1 : ℂ) :
    a * (a * normSq v0 + d * normSq v1 + 2 * (star v0 * c * v1).re) =
    normSq (a * v0 + c * v1) + (a * d - normSq c) * normSq v1 := by
  simp [normSq, add_mul, mul_add, mul_comm, mul_left_comm]
  ring

lemma posDef_two_by_two (a d : ℝ) (c : ℂ) (ha : 0 < a) (hdet : 0 < a * d - normSq c) :
    (!![(a : ℂ), c; star c, (d : ℂ)]).PosDef := by
  constructor
  · exact isHerm_two_by_two a d c
  · intro v hv
    have h_sum1 :
        v.sum (fun i xi => v.sum fun j xj => star xi * !![(a : ℂ), c; star c, (d : ℂ)] i j * xj) =
      ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * !![(a : ℂ), c; star c, (d : ℂ)] i j * (v j) := by
      rw [Finsupp.sum_fintype]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finsupp.sum_fintype]
        · intro j; simp
      · intro i; simp
    rw [h_sum1]
    have h_expand :
        (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * !![(a : ℂ), c; star c, (d : ℂ)] i j * (v j)) =
      ((a * normSq (v 0) + d * normSq (v 1) + 2 * (star (v 0) * c * v 1).re : ℝ) : ℂ) := by
      simp only [Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val',
        cons_val_fin_one,
        normSq, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Fin.isValue]
      apply Complex.ext
      · simp; ring
      · simp; ring
    rw [h_expand]
    have h_lt :
        (0 : ℂ) < ((a * normSq (v 0) + d * normSq (v 1) + 2 * (star (v 0) * c * v 1).re : ℝ) : ℂ) ↔
                (0 : ℝ) < a * normSq (v 0) + d * normSq (v 1) + 2 * (star (v 0) * c * v 1).re := by
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, rfl⟩
    rw [h_lt]
    have h_mul_a : 0 < a * (a * normSq (v 0) + d * normSq (v 1) + 2 * (star (v 0) * c * v 1).re) ↔
                   0 < a * normSq (v 0) + d * normSq (v 1) + 2 * (star (v 0) * c * v 1).re := by
      exact mul_pos_iff_of_pos_left ha
    rw [← h_mul_a]
    rw [complex_alg_id]
    have h_nonneg1 : 0 ≤ normSq (a * v 0 + c * v 1) := normSq_nonneg _
    have h_nonneg2 : 0 ≤ (a * d - normSq c) * normSq (v 1) :=
      mul_nonneg (le_of_lt hdet) (normSq_nonneg _)
    have h_sum_pos : 0 ≤ normSq (a * v 0 + c * v 1) + (a * d - normSq c) * normSq (v 1) :=
      add_nonneg h_nonneg1 h_nonneg2
    by_contra h_not_pos
    have h_zero : normSq (a * v 0 + c * v 1) + (a * d - normSq c) * normSq (v 1) = 0 :=
      le_antisymm (not_lt.mp h_not_pos) h_sum_pos
    have h_v1_zero : normSq (v 1) = 0 := by
      have h_nonneg3 : 0 ≤ normSq (a * v 0 + c * v 1) := normSq_nonneg _
      have h_zero2 : (a * d - normSq c) * normSq (v 1) ≤ 0 := by linarith
      have h_nonneg4 : 0 ≤ (a * d - normSq c) * normSq (v 1) :=
        mul_nonneg (le_of_lt hdet) (normSq_nonneg _)
      exact (mul_eq_zero.mp (le_antisymm h_zero2 h_nonneg4)).resolve_left (ne_of_gt hdet)
    have h_v1 : v 1 = 0 := normSq_eq_zero.mp h_v1_zero
    have h_v0_zero : normSq (a * v 0 + c * v 1) = 0 := by
      have h_nonneg3 : 0 ≤ (a * d - normSq c) * normSq (v 1) :=
        mul_nonneg (le_of_lt hdet) (normSq_nonneg _)
      have h_zero2 : normSq (a * v 0 + c * v 1) ≤ 0 := by linarith
      exact le_antisymm h_zero2 h_nonneg1
    have h_v0_eq : a * v 0 + c * v 1 = 0 := normSq_eq_zero.mp h_v0_zero
    rw [h_v1, mul_zero, add_zero] at h_v0_eq
    have h_v0 : v 0 = 0 := by
      have h_a_ne : (a : ℂ) ≠ 0 := by simp [ne_of_gt ha]
      exact mul_eq_zero.mp h_v0_eq |>.resolve_left h_a_ne
    have hv_zero : v = 0 := by
      ext i
      fin_cases i
      · exact h_v0
      · exact h_v1
    exact hv hv_zero

lemma posDef_vec_to_spinor (x : Fin 4 → ℝ) (hx : x ∈ forward_light_cone) :
    (vec_to_spinor (fun i => (x i : ℂ))).PosDef := by
  have h_t : 0 < x 0 := by
    rcases hx with ⟨h_pos, _⟩
    exact h_pos
  have h_normSq_I : normSq ((x 1 : ℂ) - (x 2 : ℂ) * I) = (x 1)^2 + (x 2)^2 := by
    simp [normSq]
    ring
  have h_norm : 0 < (x 0)^2 - (x 1)^2 - (x 2)^2 - (x 3)^2 := by
    rcases hx with ⟨_, h_norm_ineq⟩
    rw [minkowskiInner_explicit] at h_norm_ineq
    have h_sq1 : x 1 * x 1 = (x 1)^2 := by ring
    have h_sq2 : x 2 * x 2 = (x 2)^2 := by ring
    have h_sq3 : x 3 * x 3 = (x 3)^2 := by ring
    have h_sq0 : x 0 * x 0 = (x 0)^2 := by ring
    linarith
  have h_a : 0 < x 0 + x 3 := by
    have h1 : (x 3)^2 ≤ (x 1)^2 + (x 2)^2 + (x 3)^2 := by
      have h_sq1 : 0 ≤ (x 1)^2 := sq_nonneg (x 1)
      have h_sq2 : 0 ≤ (x 2)^2 := sq_nonneg (x 2)
      linarith
    have h2 : (x 3)^2 < (x 0)^2 := by linarith
    have h3 : - (x 0) < x 3 ∧ x 3 < x 0 := by
      have h_abs : |x 3| < |x 0| := by
        rw [← sq_lt_sq]
        exact h2
      have h_x0_abs : |x 0| = x 0 := abs_of_pos h_t
      rw [h_x0_abs] at h_abs
      rw [abs_lt] at h_abs
      exact h_abs
    linarith
  have h_det : 0 < (x 0 + x 3) * (x 0 - x 3) - normSq ((x 1 : ℂ) - (x 2 : ℂ) * I) := by
    rw [h_normSq_I]
    have h_diff : (x 0 + x 3) * (x 0 - x 3) = (x 0)^2 - (x 3)^2 := by ring
    rw [h_diff]
    linarith
  have h_matrix : vec_to_spinor (fun i => (x i : ℂ)) =
      !![((x 0 + x 3 : ℝ) : ℂ), (x 1 : ℂ) - (x 2 : ℂ) * I;
        star ((x 1 : ℂ) - (x 2 : ℂ) * I), ((x 0 - x 3 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [vec_to_spinor]
    · simp [vec_to_spinor]; ring
    · simp [vec_to_spinor]
    · simp [vec_to_spinor]; ring
  rw [h_matrix]
  exact posDef_two_by_two (x 0 + x 3) (x 0 - x 3) ((x 1 : ℂ) - (x 2 : ℂ) * I) h_a h_det

noncomputable def P_diag (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)]

lemma P_diag_inv (t : ℝ) : (P_diag t)⁻¹ = !![(Real.exp (-t) : ℂ), 0; 0, (Real.exp t : ℂ)] := by
  have h_det : (P_diag t).det ≠ 0 := by
    have h_det_calc : (P_diag t).det = cexp t * cexp (-t) := by
      simp [P_diag, Matrix.det_fin_two]
    rw [h_det_calc]
    have h0 : (t : ℂ) + (-t : ℂ) = 0 := by ring
    rw [← Complex.exp_add, h0, Complex.exp_zero]
    exact one_ne_zero
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [P_diag, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val', cons_val_fin_one, mul_zero, add_zero, Fin.zero_eta, Fin.isValue, one_apply_eq,
      ofReal_exp, ofReal_neg]
    have h0 : (t : ℂ) + (-t : ℂ) = 0 := by ring
    rw [← Complex.exp_add, h0, Complex.exp_zero]
  · simp [P_diag, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [P_diag, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [P_diag, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val', cons_val_fin_one, mul_zero, zero_add, Fin.mk_one, Fin.isValue, one_apply_eq,
      ofReal_exp, ofReal_neg]
    have h0 : (-t : ℂ) + (t : ℂ) = 0 := by ring
    rw [← Complex.exp_add, h0, Complex.exp_zero]

noncomputable def V_s_diag (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (-I / 2 : ℂ) •
      (P_diag (s * t) * U * (P_diag (s * t))⁻¹ - (P_diag (s * t))⁻¹ * U * P_diag (s * t)) +
  (1/2 : ℂ) • (P_diag (s * t) * V * (P_diag (s * t))⁻¹ + (P_diag (s * t))⁻¹ * V * P_diag (s * t))

lemma V_s_diag_zero (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    V_s_diag t U V 0 = V := by
  dsimp [V_s_diag]
  have h0 : 0 * t = 0 := MulZeroClass.zero_mul t
  rw [h0]
  have h_P0 : P_diag 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals {
      simp [P_diag]
    }
  rw [h_P0]
  have h_P0_inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv
    exact Matrix.mul_one 1
  rw [h_P0_inv]
  simp only [one_mul, mul_one, sub_self, smul_zero, one_div, smul_add, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma V_s_diag_00 (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    (V_s_diag t U V s) 0 0 = V 0 0 := by
  have hP00 : P_diag (s * t) 0 0 = (Real.exp (s * t) : ℂ) := rfl
  have hP01 : P_diag (s * t) 0 1 = 0 := rfl
  have hP10 : P_diag (s * t) 1 0 = 0 := rfl
  have hP11 : P_diag (s * t) 1 1 = (Real.exp (-(s * t)) : ℂ) := rfl
  have hI00 : (P_diag (s * t))⁻¹ 0 0 = (Real.exp (-(s * t)) : ℂ) := by rw [P_diag_inv]; rfl
  have hI01 : (P_diag (s * t))⁻¹ 0 1 = 0 := by rw [P_diag_inv]; rfl
  have hI10 : (P_diag (s * t))⁻¹ 1 0 = 0 := by rw [P_diag_inv]; rfl
  have hI11 : (P_diag (s * t))⁻¹ 1 1 = (Real.exp (s * t) : ℂ) := by rw [P_diag_inv]; rfl
  have hr : (Real.exp (s * t) : ℂ) * (Real.exp (-(s * t)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hr' : Real.exp (s * t) * Real.exp (-(s * t)) = 1 := by
      rw [← Real.exp_add]
      have h0 : s * t + -(s * t) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hr', Complex.ofReal_one]
  have hr2 : (Real.exp (-(s * t)) : ℂ) * (Real.exp (s * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hr' : Real.exp (-(s * t)) * Real.exp (s * t) = 1 := by
      rw [← Real.exp_add]
      have h0 : -(s * t) + s * t = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hr', Complex.ofReal_one]
  have h_PUP : (P_diag (s * t) * U * (P_diag (s * t))⁻¹) 0 0 = U 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP01, hI00, hI10,
      mul_zero, zero_mul, add_zero]
    calc
      (Real.exp (s * t) : ℂ) * U 0 0 * (Real.exp (-(s * t)) : ℂ)
        = U 0 0 * ((Real.exp (s * t) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = U 0 0 * 1 := by rw [hr]
      _ = U 0 0 := mul_one (U 0 0)
  have h_IUP : ((P_diag (s * t))⁻¹ * U * P_diag (s * t)) 0 0 = U 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI00, hI01, hP00, hP10,
      mul_zero, zero_mul, add_zero]
    calc
      (Real.exp (-(s * t)) : ℂ) * U 0 0 * (Real.exp (s * t) : ℂ)
        = U 0 0 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = U 0 0 * 1 := by rw [hr2]
      _ = U 0 0 := mul_one (U 0 0)
  have h_PVP : (P_diag (s * t) * V * (P_diag (s * t))⁻¹) 0 0 = V 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP01, hI00, hI10,
      mul_zero, zero_mul, add_zero]
    calc
      (Real.exp (s * t) : ℂ) * V 0 0 * (Real.exp (-(s * t)) : ℂ)
        = V 0 0 * ((Real.exp (s * t) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = V 0 0 * 1 := by rw [hr]
      _ = V 0 0 := mul_one (V 0 0)
  have h_IVP : ((P_diag (s * t))⁻¹ * V * P_diag (s * t)) 0 0 = V 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI00, hI01, hP00, hP10,
      mul_zero, zero_mul, add_zero]
    calc
      (Real.exp (-(s * t)) : ℂ) * V 0 0 * (Real.exp (s * t) : ℂ)
        = V 0 0 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = V 0 0 * 1 := by rw [hr2]
      _ = V 0 0 := mul_one (V 0 0)
  dsimp [V_s_diag]
  simp only [h_PUP, h_IUP, h_PVP, h_IVP]
  ring

lemma V_s_diag_11 (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    (V_s_diag t U V s) 1 1 = V 1 1 := by
  have hP00 : P_diag (s * t) 0 0 = (Real.exp (s * t) : ℂ) := rfl
  have hP01 : P_diag (s * t) 0 1 = 0 := rfl
  have hP10 : P_diag (s * t) 1 0 = 0 := rfl
  have hP11 : P_diag (s * t) 1 1 = (Real.exp (-(s * t)) : ℂ) := rfl
  have hI00 : (P_diag (s * t))⁻¹ 0 0 = (Real.exp (-(s * t)) : ℂ) := by rw [P_diag_inv]; rfl
  have hI01 : (P_diag (s * t))⁻¹ 0 1 = 0 := by rw [P_diag_inv]; rfl
  have hI10 : (P_diag (s * t))⁻¹ 1 0 = 0 := by rw [P_diag_inv]; rfl
  have hI11 : (P_diag (s * t))⁻¹ 1 1 = (Real.exp (s * t) : ℂ) := by rw [P_diag_inv]; rfl
  have hr : (Real.exp (s * t) : ℂ) * (Real.exp (-(s * t)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hr' : Real.exp (s * t) * Real.exp (-(s * t)) = 1 := by
      rw [← Real.exp_add]
      have h0 : s * t + -(s * t) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hr', Complex.ofReal_one]
  have hr2 : (Real.exp (-(s * t)) : ℂ) * (Real.exp (s * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hr' : Real.exp (-(s * t)) * Real.exp (s * t) = 1 := by
      rw [← Real.exp_add]
      have h0 : -(s * t) + s * t = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hr', Complex.ofReal_one]
  have h_PUP : (P_diag (s * t) * U * (P_diag (s * t))⁻¹) 1 1 = U 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP11, hP10, hI11, hI01,
      mul_zero, zero_mul, zero_add]
    calc
      _ = U 1 1 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = U 1 1 * 1 := by rw [hr2]
      _ = U 1 1 := mul_one (U 1 1)
  have h_IUP : ((P_diag (s * t))⁻¹ * U * P_diag (s * t)) 1 1 = U 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI11, hI10, hP11, hP01,
      mul_zero, zero_mul, zero_add]
    calc
      _ = U 1 1 * ((Real.exp (s * t) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = U 1 1 * 1 := by rw [hr]
      _ = U 1 1 := mul_one (U 1 1)
  have h_PVP : (P_diag (s * t) * V * (P_diag (s * t))⁻¹) 1 1 = V 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP11, hP10, hI11, hI01,
      mul_zero, zero_mul, zero_add]
    calc
      _ = V 1 1 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = V 1 1 * 1 := by rw [hr2]
      _ = V 1 1 := mul_one (V 1 1)
  have h_IVP : ((P_diag (s * t))⁻¹ * V * P_diag (s * t)) 1 1 = V 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI11, hI10, hP11, hP01,
      mul_zero, zero_mul, zero_add]
    calc
      _ = V 1 1 * ((Real.exp (s * t) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = V 1 1 * 1 := by rw [hr]
      _ = V 1 1 := mul_one (V 1 1)
  dsimp [V_s_diag]
  simp [h_PUP, h_IUP, h_PVP, h_IVP]
  ring

lemma V_s_diag_01 (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    (V_s_diag t U V s) 0 1 =
      ((Real.exp (2 * (s * t)) : ℂ)) * (-I / 2 * U 0 1 + 1 / 2 * V 0 1) +
      ((Real.exp (-(2 * (s * t))) : ℂ)) * (I / 2 * U 0 1 + 1 / 2 * V 0 1) := by
  have hP00 : P_diag (s * t) 0 0 = (Real.exp (s * t) : ℂ) := rfl
  have hP01 : P_diag (s * t) 0 1 = 0 := rfl
  have hP10 : P_diag (s * t) 1 0 = 0 := rfl
  have hP11 : P_diag (s * t) 1 1 = (Real.exp (-(s * t)) : ℂ) := rfl
  have hI00 : (P_diag (s * t))⁻¹ 0 0 = (Real.exp (-(s * t)) : ℂ) := by rw [P_diag_inv]; rfl
  have hI01 : (P_diag (s * t))⁻¹ 0 1 = 0 := by rw [P_diag_inv]; rfl
  have hI10 : (P_diag (s * t))⁻¹ 1 0 = 0 := by rw [P_diag_inv]; rfl
  have hI11 : (P_diag (s * t))⁻¹ 1 1 = (Real.exp (s * t) : ℂ) := by rw [P_diag_inv]; rfl
  have h_exp_2 :
      (Real.exp (s * t) : ℂ) * (Real.exp (s * t) : ℂ) = (Real.exp (2 * (s * t)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h : s * t + s * t = 2 * (s * t) := by ring
    rw [h]
  have h_exp_neg2 :
      (Real.exp (-(s * t)) : ℂ) * (Real.exp (-(s * t)) : ℂ) = (Real.exp (-(2 * (s * t))) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h : -(s * t) + -(s * t) = -(2 * (s * t)) := by ring
    rw [h]
  have h_PUP :
      (P_diag (s * t) * U * (P_diag (s * t))⁻¹) 0 1 = (Real.exp (2 * (s * t)) : ℂ) * U 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP01, hI01, hI11,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = U 0 1 * ((Real.exp (s * t) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = U 0 1 * (Real.exp (2 * (s * t)) : ℂ) := by rw [h_exp_2]
      _ = (Real.exp (2 * (s * t)) : ℂ) * U 0 1 := by ring
  have h_IUP :
      ((P_diag (s * t))⁻¹ * U * P_diag (s * t)) 0 1 = (Real.exp (-(2 * (s * t))) : ℂ) * U 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI00, hI01, hP01, hP11,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = U 0 1 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = U 0 1 * (Real.exp (-(2 * (s * t))) : ℂ) := by rw [h_exp_neg2]
      _ = (Real.exp (-(2 * (s * t))) : ℂ) * U 0 1 := by ring
  have h_PVP :
      (P_diag (s * t) * V * (P_diag (s * t))⁻¹) 0 1 = (Real.exp (2 * (s * t)) : ℂ) * V 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP01, hI01, hI11,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = V 0 1 * ((Real.exp (s * t) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = V 0 1 * (Real.exp (2 * (s * t)) : ℂ) := by rw [h_exp_2]
      _ = (Real.exp (2 * (s * t)) : ℂ) * V 0 1 := by ring
  have h_IVP :
      ((P_diag (s * t))⁻¹ * V * P_diag (s * t)) 0 1 = (Real.exp (-(2 * (s * t))) : ℂ) * V 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI00, hI01, hP01, hP11,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = V 0 1 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = V 0 1 * (Real.exp (-(2 * (s * t))) : ℂ) := by rw [h_exp_neg2]
      _ = (Real.exp (-(2 * (s * t))) : ℂ) * V 0 1 := by ring
  dsimp [V_s_diag]
  simp only [h_PUP, h_IUP, h_PVP, h_IVP]
  ring

lemma V_s_diag_10 (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    (V_s_diag t U V s) 1 0 =
      ((Real.exp (-(2 * (s * t))) : ℂ)) * (-I / 2 * U 1 0 + 1 / 2 * V 1 0) +
      ((Real.exp (2 * (s * t)) : ℂ)) * (I / 2 * U 1 0 + 1 / 2 * V 1 0) := by
  have hP00 : P_diag (s * t) 0 0 = (Real.exp (s * t) : ℂ) := rfl
  have hP01 : P_diag (s * t) 0 1 = 0 := rfl
  have hP10 : P_diag (s * t) 1 0 = 0 := rfl
  have hP11 : P_diag (s * t) 1 1 = (Real.exp (-(s * t)) : ℂ) := rfl
  have hI00 : (P_diag (s * t))⁻¹ 0 0 = (Real.exp (-(s * t)) : ℂ) := by rw [P_diag_inv]; rfl
  have hI01 : (P_diag (s * t))⁻¹ 0 1 = 0 := by rw [P_diag_inv]; rfl
  have hI10 : (P_diag (s * t))⁻¹ 1 0 = 0 := by rw [P_diag_inv]; rfl
  have hI11 : (P_diag (s * t))⁻¹ 1 1 = (Real.exp (s * t) : ℂ) := by rw [P_diag_inv]; rfl
  have h_exp_2 :
      (Real.exp (s * t) : ℂ) * (Real.exp (s * t) : ℂ) = (Real.exp (2 * (s * t)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h : s * t + s * t = 2 * (s * t) := by ring
    rw [h]
  have h_exp_neg2 :
      (Real.exp (-(s * t)) : ℂ) * (Real.exp (-(s * t)) : ℂ) = (Real.exp (-(2 * (s * t))) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h : -(s * t) + -(s * t) = -(2 * (s * t)) := by ring
    rw [h]
  have h_PUP :
      (P_diag (s * t) * U * (P_diag (s * t))⁻¹) 1 0 = (Real.exp (-(2 * (s * t))) : ℂ) * U 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP10, hP11, hI00, hI10,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = U 1 0 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = U 1 0 * (Real.exp (-(2 * (s * t))) : ℂ) := by rw [h_exp_neg2]
      _ = (Real.exp (-(2 * (s * t))) : ℂ) * U 1 0 := by ring
  have h_IUP :
      ((P_diag (s * t))⁻¹ * U * P_diag (s * t)) 1 0 = (Real.exp (2 * (s * t)) : ℂ) * U 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI10, hI11, hP00, hP10,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = U 1 0 * ((Real.exp (s * t) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = U 1 0 * (Real.exp (2 * (s * t)) : ℂ) := by rw [h_exp_2]
      _ = (Real.exp (2 * (s * t)) : ℂ) * U 1 0 := by ring
  have h_PVP :
      (P_diag (s * t) * V * (P_diag (s * t))⁻¹) 1 0 = (Real.exp (-(2 * (s * t))) : ℂ) * V 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP10, hP11, hI00, hI10,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = V 1 0 * ((Real.exp (-(s * t)) : ℂ) * (Real.exp (-(s * t)) : ℂ)) := by ring
      _ = V 1 0 * (Real.exp (-(2 * (s * t))) : ℂ) := by rw [h_exp_neg2]
      _ = (Real.exp (-(2 * (s * t))) : ℂ) * V 1 0 := by ring
  have h_IVP :
      ((P_diag (s * t))⁻¹ * V * P_diag (s * t)) 1 0 = (Real.exp (2 * (s * t)) : ℂ) * V 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hI10, hI11, hP00, hP10,
      mul_zero, zero_mul, add_zero, zero_add]
    calc
      _ = V 1 0 * ((Real.exp (s * t) : ℂ) * (Real.exp (s * t) : ℂ)) := by ring
      _ = V 1 0 * (Real.exp (2 * (s * t)) : ℂ) := by rw [h_exp_2]
      _ = (Real.exp (2 * (s * t)) : ℂ) * V 1 0 := by ring
  dsimp [V_s_diag]
  simp only [h_PUP, h_IUP, h_PVP, h_IVP]
  ring

lemma star_ofReal (x : ℝ) : star (x : ℂ) = (x : ℂ) := RCLike.conj_ofReal x

lemma V_s_diag_herm (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU_herm : U.IsHermitian) (hV_herm : V.IsHermitian) (s : ℝ) :
    (V_s_diag t U V s).IsHermitian := by
  dsimp [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j
  · change star ((V_s_diag t U V s) 0 0) = (V_s_diag t U V s) 0 0
    have h1 := V_s_diag_00 t U V s
    have h2 : star (V 0 0) = V 0 0 := by
      have := congr_fun (congr_fun hV_herm 0) 0
      exact this
    rw [h1, h2]
  · change star ((V_s_diag t U V s) 1 0) = (V_s_diag t U V s) 0 1
    have h1 := V_s_diag_01 t U V s
    have h2 := V_s_diag_10 t U V s
    rw [h1, h2]
    have hU_01 : star (U 0 1) = U 1 0 := congr_fun (congr_fun hU_herm 1) 0
    have hV_01 : star (V 0 1) = V 1 0 := congr_fun (congr_fun hV_herm 1) 0
    have hU_10 : star (U 1 0) = U 0 1 := congr_fun (congr_fun hU_herm 0) 1
    have hV_10 : star (V 1 0) = V 0 1 := congr_fun (congr_fun hV_herm 0) 1
    have h_star_I : star (I / 2 : ℂ) = -I / 2 := by simp
    have h_star_neg_I : star (-I / 2 : ℂ) = I / 2 := by simp
    have h_star_half : star (1 / 2 : ℂ) = 1 / 2 := by simp
    simp only [star_add, star_mul, hU_10, hV_10, h_star_I, h_star_neg_I, h_star_half, star_ofReal]
    ring
  · change star ((V_s_diag t U V s) 0 1) = (V_s_diag t U V s) 1 0
    have h1 := V_s_diag_10 t U V s
    have h2 := V_s_diag_01 t U V s
    rw [h1, h2]
    have hU_01 : star (U 0 1) = U 1 0 := congr_fun (congr_fun hU_herm 1) 0
    have hV_01 : star (V 0 1) = V 1 0 := congr_fun (congr_fun hV_herm 1) 0
    have hU_10 : star (U 1 0) = U 0 1 := congr_fun (congr_fun hU_herm 0) 1
    have hV_10 : star (V 1 0) = V 0 1 := congr_fun (congr_fun hV_herm 0) 1
    have h_star_I : star (I / 2 : ℂ) = -I / 2 := by simp
    have h_star_neg_I : star (-I / 2 : ℂ) = I / 2 := by simp
    have h_star_half : star (1 / 2 : ℂ) = 1 / 2 := by simp
    simp only [star_add, star_mul, hU_01, hV_01, h_star_I, h_star_neg_I, h_star_half, star_ofReal]
    ring
  · change star ((V_s_diag t U V s) 1 1) = (V_s_diag t U V s) 1 1
    have h1 := V_s_diag_11 t U V s
    have h2 : star (V 1 1) = V 1 1 := by
      have := congr_fun (congr_fun hV_herm 1) 1
      exact this
    rw [h1, h2]

lemma pos_re_of_pos {z : ℂ} (h : 0 < z) : 0 < z.re := by
  have h1 : 0 ≤ z := le_of_lt h
  have h2 : 0 ≠ z := ne_of_lt h
  rw [Complex.le_def] at h1
  rcases h1 with ⟨h_re, h_im⟩
  simp only [zero_re, zero_im] at h_re h_im
  have h_ne_zero : z.re ≠ 0 := by
    intro hc
    apply h2
    apply Complex.ext
    · simp only [zero_re]
      exact hc.symm
    · simp only [zero_im]
      exact h_im
  exact lt_of_le_of_ne h_re h_ne_zero.symm

lemma hermitian_diag_isReal {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (i : Fin 2) :
    M i i = ((M i i).re : ℂ) := by
  have h_eq : Mᴴ = M := hM
  have h : star (M i i) = M i i := by
    calc star (M i i) = Mᴴ i i := rfl
      _ = M i i := by rw [h_eq]
  apply Complex.ext
  · rfl
  · have h_im : -(M i i).im = (M i i).im := by
      have h2 := congr_arg Complex.im h
      exact h2
    have h_im2 : (M i i).im = 0 := by linarith
    simp [h_im2]

lemma pos_of_re_pos_and_im_zero (z : ℂ) (h1 : 0 < z.re) (h2 : z.im = 0) : 0 < z := by
  exact ⟨h1, h2.symm⟩

lemma expand_dotProduct_2x2 (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) =
    star (x 0) * M 0 0 * x 0 + star (x 0) * M 0 1 * x 1 +
    star (x 1) * M 1 0 * x 0 + star (x 1) * M 1 1 * x 1 := by
  dsimp [dotProduct, mulVec, vecMul]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

lemma quadratic_form_re_poly (a d : ℝ) (b : ℂ) (u v : ℂ) :
    a * ((a : ℂ) * u * star u + b * star u * v + star b * u * star v + (d : ℂ) * v * star v).re =
    normSq ((a : ℂ) * u + b * v) + (a * d - normSq b) * normSq v := by
  simp [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

lemma posdef_2x2_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) :
    M.PosDef ↔ 0 < (M 0 0).re ∧ 0 < (M 0 0 * M 1 1 - (M 0 1 * M 1 0)).re := by
  constructor
  · intro h
    have h1 : 0 < (M 0 0).re := by
      have := h.diag_pos (i := 0)
      exact pos_re_of_pos this
    have h2 : 0 < M.det.re := by
      have := h.det_pos
      exact pos_re_of_pos this
    have h3 : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
      simp [Matrix.det_fin_two]
    rw [h3] at h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    apply posDef_iff_dotProduct_mulVec.mpr
    refine ⟨hM, ?_⟩
    intro x hx
    have h_dot := expand_dotProduct_2x2 M x
    have hM00 : M 0 0 = ((M 0 0).re : ℂ) := hermitian_diag_isReal hM 0
    have hM11 : M 1 1 = ((M 1 1).re : ℂ) := hermitian_diag_isReal hM 1
    have hM10 : M 1 0 = star (M 0 1) := by
      have h_eq : Mᴴ = M := hM
      calc M 1 0 = Mᴴ 1 0 := by rw [h_eq]
        _ = star (M 0 1) := rfl
    have h_dot2 : star x ⬝ᵥ (M *ᵥ x) =
        ((M 0 0).re : ℂ) * x 0 * star (x 0) + M 0 1 * star (x 0) * x 1 +
        star (M 0 1) * x 0 * star (x 1) + ((M 1 1).re : ℂ) * x 1 * star (x 1) := by
      rw [h_dot, hM00, hM11, hM10]
      generalize hr00 : ((M 0 0).re : ℂ) = r00
      generalize hr11 : ((M 1 1).re : ℂ) = r11
      ring
    have h_re : (M 0 0).re * (star x ⬝ᵥ (M *ᵥ x)).re =
        normSq (((M 0 0).re : ℂ) * x 0 + M 0 1 * x 1) +
        ((M 0 0).re * (M 1 1).re - normSq (M 0 1)) * normSq (x 1) := by
      have h_dot3 : ((M 0 0).re : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) =
          ((M 0 0).re : ℂ) * (((M 0 0).re : ℂ) * x 0 * star (x 0) + M 0 1 * star (x 0) * x 1 +
          star (M 0 1) * x 0 * star (x 1) + ((M 1 1).re : ℂ) * x 1 * star (x 1)) := by
        rw [h_dot2]
      have h_re_eq : (((M 0 0).re : ℂ) * (star x ⬝ᵥ (M *ᵥ x))).re =
          (((M 0 0).re : ℂ) * (((M 0 0).re : ℂ) * x 0 * star (x 0) + M 0 1 * star (x 0) * x 1 +
          star (M 0 1) * x 0 * star (x 1) + ((M 1 1).re : ℂ) * x 1 * star (x 1))).re := by
        rw [h_dot3]
      have h_re_LHS :
          (((M 0 0).re : ℂ) * (star x ⬝ᵥ (M *ᵥ x))).re = (M 0 0).re * (star x ⬝ᵥ (M *ᵥ x)).re := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have h_re_RHS :
          (((M 0 0).re : ℂ) * (((M 0 0).re : ℂ) * x 0 * star (x 0) +
            M 0 1 * star (x 0) * x 1 + star (M 0 1) * x 0 * star (x 1) +
            ((M 1 1).re : ℂ) * x 1 * star (x 1))).re =
          (M 0 0).re * (((M 0 0).re : ℂ) * x 0 * star (x 0) +
            M 0 1 * star (x 0) * x 1 + star (M 0 1) * x 0 * star (x 1) +
            ((M 1 1).re : ℂ) * x 1 * star (x 1)).re := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rw [h_re_LHS, h_re_RHS] at h_re_eq
      rw [h_re_eq]
      exact quadratic_form_re_poly ((M 0 0).re) ((M 1 1).re) (M 0 1) (x 0) (x 1)
    have h_im : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
      rw [h_dot2]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, star_def, conj_re, conj_im,
        zero_mul, add_zero, sub_zero, mul_re]
      ring
    have h_det : (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = (M 0 0).re * (M 1 1).re - normSq (M 0 1) := by
      rw [hM00, hM11, hM10]
      simp only [normSq_apply, sub_re, mul_re, ofReal_re, ofReal_im, star_def, conj_re,
        conj_im, sub_zero, zero_mul]
      ring
    rw [h_det] at h2
    have h_RHS_pos :
        0 < normSq (((M 0 0).re : ℂ) * x 0 + M 0 1 * x 1) +
          ((M 0 0).re * (M 1 1).re - normSq (M 0 1)) * normSq (x 1) := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          funext i
          match i with
          | 0 => exact h0
          | 1 => exact hx1
        rw [hx1]
        simp only [mul_zero, add_zero, normSq_zero, mul_zero]
        have hn : 0 < normSq (x 0) := normSq_pos.mpr hx0
        have ha : 0 < (M 0 0).re ^ 2 := sq_pos_of_pos h1
        have eq1 : normSq (((M 0 0).re : ℂ) * x 0) = (M 0 0).re ^ 2 * normSq (x 0) := by
          calc normSq (((M 0 0).re : ℂ) * x 0) =
              normSq ((M 0 0).re : ℂ) * normSq (x 0) := normSq_mul _ _
            _ = (M 0 0).re ^ 2 * normSq (x 0) := by
              have h_sq : normSq ((M 0 0).re : ℂ) = (M 0 0).re ^ 2 := by simp [normSq_ofReal, sq]
              rw [h_sq]
        rw [eq1]
        exact mul_pos ha hn
      · have hn : 0 < normSq (x 1) := normSq_pos.mpr hx1
        have hp2 : 0 < ((M 0 0).re * (M 1 1).re - normSq (M 0 1)) * normSq (x 1) := mul_pos h2 hn
        have hp1 : 0 ≤ normSq (((M 0 0).re : ℂ) * x 0 + M 0 1 * x 1) := normSq_nonneg _
        exact add_pos_of_nonneg_of_pos hp1 hp2
    have h_LHS_pos : 0 < (M 0 0).re * (star x ⬝ᵥ (M *ᵥ x)).re := by
      rw [h_re]
      exact h_RHS_pos
    have h_re_pos : 0 < (star x ⬝ᵥ (M *ᵥ x)).re := pos_of_mul_pos_right h_LHS_pos (le_of_lt h1)
    exact pos_of_re_pos_and_im_zero _ h_re_pos h_im

lemma convex_exp_mul (c : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => Real.exp (c * s)) := by
  have hc : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  have h1 : ConvexOn ℝ Set.univ (fun s => Real.exp (c * s)) := by
    constructor
    · exact convex_univ
    · intro x _ y _ a b ha hb hab
      have h_exp := hc.2 (Set.mem_univ (c * x)) (Set.mem_univ (c * y)) ha hb hab
      change Real.exp (c * (a * x + b * y)) ≤ a * Real.exp (c * x) + b * Real.exp (c * y)
      have h_eq : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
      rw [h_eq]
      exact h_exp
  exact h1.subset (Set.subset_univ _) (convex_Icc (0 : ℝ) 1)

lemma convexOn_exp_comb (A B : ℂ) (k : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun (s : ℝ) => Complex.normSq (A * (Real.exp (2 * s * k) : ℂ) +
        B * (Real.exp (-2 * s * k) : ℂ))) := by
  have h_eq :
      (fun (s : ℝ) => Complex.normSq (A * (Real.exp (2 * s * k) : ℂ) +
        B * (Real.exp (-2 * s * k) : ℂ))) =
      fun s => Complex.normSq A * Real.exp (4 * k * s) +
        Complex.normSq B * Real.exp (-4 * k * s) + 2 * (A * star B).re := by
    ext s
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, star_def, Complex.conj_re,
      Complex.conj_im, sub_zero, mul_zero, zero_add]
    have e1 : Real.exp (2 * s * k) * Real.exp (2 * s * k) = Real.exp (4 * k * s) := by
      rw [←Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-2 * s * k) * Real.exp (-2 * s * k) = Real.exp (-4 * k * s) := by
      rw [←Real.exp_add]
      congr 1
      ring
    have e3 : Real.exp (2 * s * k) * Real.exp (-2 * s * k) = 1 := by
      rw [←Real.exp_add]
      have : 2 * s * k + -2 * s * k = 0 := by ring
      rw [this, Real.exp_zero]
    calc (A.re * Real.exp (2 * s * k) + B.re * Real.exp (-2 * s * k)) *
             (A.re * Real.exp (2 * s * k) + B.re * Real.exp (-2 * s * k)) +
         (A.im * Real.exp (2 * s * k) + B.im * Real.exp (-2 * s * k)) *
             (A.im * Real.exp (2 * s * k) + B.im * Real.exp (-2 * s * k))
       = (A.re * A.re + A.im * A.im) * (Real.exp (2 * s * k) * Real.exp (2 * s * k)) +
         (B.re * B.re + B.im * B.im) * (Real.exp (-2 * s * k) * Real.exp (-2 * s * k)) +
         2 * (A.re * B.re + A.im * B.im) * (Real.exp (2 * s * k) * Real.exp (-2 * s * k)) := by ring
     _ = (A.re * A.re + A.im * A.im) * Real.exp (4 * k * s) +
         (B.re * B.re + B.im * B.im) * Real.exp (-4 * k * s) +
         2 * (A.re * B.re + A.im * B.im) * 1 := by rw [e1, e2, e3]
     _ = (A.re * A.re + A.im * A.im) * Real.exp (4 * k * s) +
         (B.re * B.re + B.im * B.im) * Real.exp (-4 * k * s) +
         2 * (A.re * B.re - A.im * -B.im) := by ring
  rw [h_eq]
  have hc1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => Complex.normSq A * Real.exp (4 * k * s)) :=
    ConvexOn.smul (Complex.normSq_nonneg A) (convex_exp_mul (4 * k))
  have hc2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => Complex.normSq B * Real.exp (-4 * k * s)) :=
    ConvexOn.smul (Complex.normSq_nonneg B) (convex_exp_mul (-4 * k))
  have hc3 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => 2 * (A * star B).re) :=
    convexOn_const _ (convex_Icc (0 : ℝ) 1)
  have hc12 := ConvexOn.add hc1 hc2
  exact ConvexOn.add hc12 hc3

lemma concaveOn_min_endpoints {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, min (f 0) (f 1) ≤ f s := by
  intro s hs
  have h_s_eq : s = (1 - s) * 0 + s * 1 := by ring
  have h_0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h_1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h_sum : 1 - s + s = 1 := by ring
  have h_pos1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h_pos2 : 0 ≤ s := hs.1
  have h_conc := hf.2 h_0 h_1 h_pos1 h_pos2 h_sum
  have h_min0 : min (f 0) (f 1) ≤ f 0 := min_le_left _ _
  have h_min1 : min (f 0) (f 1) ≤ f 1 := min_le_right _ _
  calc min (f 0) (f 1) = (1 - s) * min (f 0) (f 1) + s * min (f 0) (f 1) := by ring
    _ ≤ (1 - s) * f 0 + s * f 1 := by gcongr
    _ ≤ f ((1 - s) * 0 + s * 1) := h_conc
    _ = f s := by rw [←h_s_eq]

private lemma hermitian_2x2_det_re (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) :
    (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1) := by
  have hM00 : M 0 0 = ((M 0 0).re : ℂ) := hermitian_diag_isReal hM 0
  have hM11 : M 1 1 = ((M 1 1).re : ℂ) := hermitian_diag_isReal hM 1
  have hM10 : M 1 0 = star (M 0 1) := by
    have h_eq : Mᴴ = M := hM
    calc M 1 0 = Mᴴ 1 0 := by rw [h_eq]
      _ = star (M 0 1) := rfl
  rw [hM00, hM11, hM10]
  simp only [normSq_apply, sub_re, mul_re, ofReal_re, ofReal_im, star_def, conj_re,
    conj_im, sub_zero, zero_mul]
  ring

private lemma posdef_2x2_det_pos_of_entries (M : Matrix (Fin 2) (Fin 2) ℂ) (a d c : ℂ)
    (hM : M.IsHermitian) (hPos : M.PosDef) (h00 : M 0 0 = a) (h11 : M 1 1 = d) (h01 : M 0 1 = c) :
    0 < a.re * d.re - Complex.normSq c := by
  have h := ((posdef_2x2_iff M hM).mp hPos).2
  rw [hermitian_2x2_det_re M hM, h00, h11, h01] at h
  exact h

private lemma posdef_2x2_of_entries (M : Matrix (Fin 2) (Fin 2) ℂ) (a d c : ℂ)
    (hM : M.IsHermitian) (h00 : M 0 0 = a) (h11 : M 1 1 = d) (h01 : M 0 1 = c)
    (ha : 0 < a.re) (hdet : 0 < a.re * d.re - Complex.normSq c) :
    M.PosDef := by
  rw [posdef_2x2_iff M hM, hermitian_2x2_det_re M hM, h00, h11, h01]
  exact ⟨ha, hdet⟩

private lemma V_s_diag_01_norm (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    V_s_diag t U V x 0 1 =
      (-I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (2 * x * t) : ℂ) +
        (I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (-2 * x * t) : ℂ) := by
  rw [V_s_diag_01 t U V x]
  have ha : 2 * (x * t) = 2 * x * t := by ring
  have hb : -(2 * x * t) = -2 * x * t := by ring
  rw [ha, hb]
  ring

private lemma V_s_diag_det_pos_at (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.IsHermitian) (hV : V.IsHermitian) (x : ℝ) (hVx : (V_s_diag t U V x).PosDef) :
    0 < (V 0 0).re * (V 1 1).re -
      Complex.normSq ((-I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (2 * x * t) : ℂ) +
        (I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (-2 * x * t) : ℂ)) :=
  posdef_2x2_det_pos_of_entries (V_s_diag t U V x) (V 0 0) (V 1 1) _
    (V_s_diag_herm t U V hU hV x) hVx
    (V_s_diag_00 t U V x) (V_s_diag_11 t U V x) (V_s_diag_01_norm t U V x)

lemma V_s_diag_posdef (t : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU_herm : U.IsHermitian) (hV_herm : V.IsHermitian)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hV0 : (V_s_diag t U V 0).PosDef)
    (hV1 : (V_s_diag t U V 1).PosDef) :
    (V_s_diag t U V s).PosDef := by
  have h00_pos : 0 < (V 0 0).re := by
    have h0 := ((posdef_2x2_iff _ (V_s_diag_herm t U V hU_herm hV_herm 0)).mp hV0).1
    rwa [V_s_diag_00] at h0
  have Hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ => (V 0 0).re * (V 1 1).re -
        Complex.normSq ((-I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (2 * x * t) : ℂ) +
          (I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (-2 * x * t) : ℂ))) :=
    ConcaveOn.sub (concaveOn_const _ (convex_Icc (0 : ℝ) 1))
      (convexOn_exp_comb (-I / 2 * U 0 1 + 1 / 2 * V 0 1) (I / 2 * U 0 1 + 1 / 2 * V 0 1) t)
  have hdet_pos : 0 < (V 0 0).re * (V 1 1).re -
      Complex.normSq ((-I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (2 * s * t) : ℂ) +
        (I / 2 * U 0 1 + 1 / 2 * V 0 1) * (Real.exp (-2 * s * t) : ℂ)) :=
    lt_of_lt_of_le
      (lt_min (V_s_diag_det_pos_at t U V hU_herm hV_herm 0 hV0)
        (V_s_diag_det_pos_at t U V hU_herm hV_herm 1 hV1))
      (concaveOn_min_endpoints Hc s ⟨hs0, hs1⟩)
  exact posdef_2x2_of_entries (V_s_diag t U V s) (V 0 0) (V 1 1) _
    (V_s_diag_herm t U V hU_herm hV_herm s)
    (V_s_diag_00 t U V s) (V_s_diag_11 t U V s) (V_s_diag_01_norm t U V s)
    h00_pos hdet_pos

lemma vec_to_spinor_eq_matrix (x : Fin 4 → ℝ) :
    vec_to_spinor (fun i => (x i : ℂ)) =
        !![((x 0 + x 3 : ℝ) : ℂ), (x 1 : ℂ) - (x 2 : ℂ) * I;
          star ((x 1 : ℂ) - (x 2 : ℂ) * I), ((x 0 - x 3 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [vec_to_spinor]
  · simp [vec_to_spinor]; ring
  · simp [vec_to_spinor]
  · simp [vec_to_spinor]; ring

lemma posDef_vec_to_spinor_iff (x : Fin 4 → ℝ) :
    (vec_to_spinor (fun i => (x i : ℂ))).PosDef ↔ x ∈ forward_light_cone := by
  constructor
  · intro h
    have h_herm : (vec_to_spinor (fun i => (x i : ℂ))).IsHermitian := by
      rw [vec_to_spinor_eq_matrix]
      exact isHerm_two_by_two (x 0 + x 3) (x 0 - x 3) ((x 1 : ℂ) - (x 2 : ℂ) * I)
    have h_iff := posdef_2x2_iff (vec_to_spinor (fun i => (x i : ℂ))) h_herm
    have h_pos := h_iff.mp h
    have h_pos1 := h_pos.1
    have h_pos2 := h_pos.2
    have h_eq : vec_to_spinor (fun i => (x i : ℂ)) =
        !![((x 0 + x 3 : ℝ) : ℂ), (x 1 : ℂ) - (x 2 : ℂ) * I;
          star ((x 1 : ℂ) - (x 2 : ℂ) * I), ((x 0 - x 3 : ℝ) : ℂ)] := vec_to_spinor_eq_matrix x
    have h00 : (vec_to_spinor (fun i => (x i : ℂ))) 0 0 = ((x 0 + x 3 : ℝ) : ℂ) := by rw [h_eq]; rfl
    have h11 : (vec_to_spinor (fun i => (x i : ℂ))) 1 1 = ((x 0 - x 3 : ℝ) : ℂ) := by rw [h_eq]; rfl
    have h01 : (vec_to_spinor (fun i => (x i : ℂ))) 0 1 = (x 1 : ℂ) - (x 2 : ℂ) * I := by
      rw [h_eq]; rfl
    have h10 : (vec_to_spinor (fun i => (x i : ℂ))) 1 0 = star ((x 1 : ℂ) - (x 2 : ℂ) * I) := by
      rw [h_eq]; rfl
    rw [h00] at h_pos1
    have h_re1 : (((x 0 + x 3 : ℝ) : ℂ)).re = x 0 + x 3 := by simp
    rw [h_re1] at h_pos1
    rw [h00, h11, h01, h10] at h_pos2
    have h_det_re :
        ((((x 0 + x 3 : ℝ) : ℂ)) * (((x 0 - x 3 : ℝ) : ℂ)) -
          ((x 1 : ℂ) - (x 2 : ℂ) * I) * star ((x 1 : ℂ) - (x 2 : ℂ) * I)).re =
        x 0 ^ 2 - x 3 ^ 2 - (x 1 ^ 2 + x 2 ^ 2) := by
      simp [sub_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [h_det_re] at h_pos2
    have h_pos_sq : 0 < x 0 ^ 2 - (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by linarith
    have h_x0_pos : 0 < x 0 := by
      have h_sq_ineq : x 3 ^ 2 < x 0 ^ 2 := by
        have h_sum_sq : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
        linarith
      have h_abs_ineq : |x 3| < |x 0| := by
        rw [← sq_lt_sq]
        exact h_sq_ineq
      by_contra hc
      have hc2 : x 0 ≤ 0 := not_lt.mp hc
      have hc3 : |x 0| = -x 0 := abs_of_nonpos hc2
      rw [hc3] at h_abs_ineq
      have h_abs3 : -x 3 ≤ |x 3| := neg_le_abs (x 3)
      have h_abs3_pos : x 3 ≤ |x 3| := le_abs_self (x 3)
      have h_bound : x 3 < -x 0 := lt_of_le_of_lt h_abs3_pos h_abs_ineq
      have hc4 : x 0 + x 3 < 0 := by linarith
      linarith
    have h_inner : minkowskiInner x x > 0 := by
      rw [minkowskiInner_explicit]
      have eq1 : x 1 * x 1 = x 1 ^ 2 := by ring
      have eq2 : x 2 * x 2 = x 2 ^ 2 := by ring
      have eq3 : x 3 * x 3 = x 3 ^ 2 := by ring
      have eq0 : x 0 * x 0 = x 0 ^ 2 := by ring
      rw [eq1, eq2, eq3, eq0]
      linarith
    exact ⟨h_x0_pos, h_inner⟩
  · exact posDef_vec_to_spinor x

noncomputable def tube_F_diag (c : ℝ) (_ : 0 < c) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  V_s_diag (Real.log c) X Y s

lemma tube_F_diag_posdef (c : ℝ) (hc : 0 < c) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) (hY : Y.PosDef)
    (hF1 : (tube_F_diag c hc X Y 1).PosDef)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (tube_F_diag c hc X Y s).PosDef := by
  dsimp [tube_F_diag] at *
  have hF0 : (V_s_diag (Real.log c) X Y 0).PosDef := by
    rw [V_s_diag_zero]
    exact hY
  exact V_s_diag_posdef (Real.log c) X Y hX hY.1 s hs0 hs1 hF0 hF1

lemma dot_mulVec_assoc (M P : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ ((P * M * Pᴴ) *ᵥ x) = star (Pᴴ *ᵥ x) ⬝ᵥ (M *ᵥ (Pᴴ *ᵥ x)) := by
  have hm1 : ((P * M * Pᴴ) *ᵥ x) = (P * (M * Pᴴ)) *ᵥ x := by rw [Matrix.mul_assoc]
  rw [hm1]
  rw [← Matrix.mulVec_mulVec x P (M * Pᴴ)]
  rw [← Matrix.mulVec_mulVec x M Pᴴ]
  have h1 : star x ⬝ᵥ P *ᵥ (M *ᵥ (Pᴴ *ᵥ x)) = (star x ᵥ* P) ⬝ᵥ (M *ᵥ (Pᴴ *ᵥ x)) :=
    Matrix.dotProduct_mulVec (star x) P (M *ᵥ (Pᴴ *ᵥ x))
  rw [h1]
  have h_star : star x ᵥ* P = star (Pᴴ *ᵥ x) := by
    have h := (Matrix.star_mulVec Pᴴ x).symm
    rw [conjTranspose_conjTranspose] at h
    exact h
  rw [h_star]

lemma conjTranspose_mul_triple (M P : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * M * Pᴴ)ᴴ = P * Mᴴ * Pᴴ := by
  have h1 : (P * M * Pᴴ)ᴴ = Pᴴᴴ * (P * M)ᴴ := conjTranspose_mul (P * M) Pᴴ
  have h2 : (P * M)ᴴ = Mᴴ * Pᴴ := conjTranspose_mul P M
  have h3 : Pᴴᴴ = P := conjTranspose_conjTranspose P
  rw [h1, h2, h3, Matrix.mul_assoc]

lemma posdef_congruence (M P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.det ≠ 0)
    (hM : M.PosDef) : (P * M * Pᴴ).PosDef := by
  have h_herm : (P * M * Pᴴ).IsHermitian := by
    dsimp [Matrix.IsHermitian]
    rw [conjTranspose_mul_triple]
    have h1 : Mᴴ = M := hM.1
    rw [h1]
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · exact h_herm
  · intro x hx
    rw [dot_mulVec_assoc M P x]
    have hM_dot := posDef_iff_dotProduct_mulVec.mp hM
    apply hM_dot.2
    intro h_zero
    have h_det : IsUnit Pᴴ.det := by
      rw [det_conjTranspose]
      exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hP)
    have h_inv : (Pᴴ)⁻¹ *ᵥ (Pᴴ *ᵥ x) = (Pᴴ)⁻¹ *ᵥ 0 := by rw [h_zero]
    rw [Matrix.mulVec_zero] at h_inv
    have h_inv2 : (Pᴴ)⁻¹ *ᵥ (Pᴴ *ᵥ x) = ((Pᴴ)⁻¹ * Pᴴ) *ᵥ x := by
      rw [← Matrix.mulVec_mulVec x (Pᴴ)⁻¹ Pᴴ]
    rw [h_inv2] at h_inv
    have h_inv3 : (Pᴴ)⁻¹ * Pᴴ = 1 := nonsing_inv_mul _ h_det
    rw [h_inv3, one_mulVec] at h_inv
    exact hx h_inv

noncomputable def tube_F_diag_c (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let u := (Complex.log c).re
  let v := (Complex.log c).im
  !![ (Real.cos (2 * s * v) : ℂ) * Y 0 0 + (Real.sin (2 * s * v) : ℂ) * X 0 0,
      (Real.cosh (2 * s * u) : ℂ) * Y 0 1 - I * (Real.sinh (2 * s * u) : ℂ) * X 0 1;
      (Real.cosh (2 * s * u) : ℂ) * Y 1 0 + I * (Real.sinh (2 * s * u) : ℂ) * X 1 0,
      (Real.cos (2 * s * v) : ℂ) * Y 1 1 - (Real.sin (2 * s * v) : ℂ) * X 1 1 ]

noncomputable def tube_F_jordan_c (b : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![ Y 0 0 - 2 * s * (star b * X 0 1).im - s^2 * ‖b‖^2 * Y 1 1, Y 0 1 - I * (s * b) * X 1 1;
      Y 1 0 + I * (s * star b) * X 1 1, Y 1 1 ]

lemma isHermitian_of_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : (starRingEnd ℂ) (A 0 0) = A 0 0)
    (h11 : (starRingEnd ℂ) (A 1 1) = A 1 1)
    (h01 : (starRingEnd ℂ) (A 0 1) = A 1 0) :
    A.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j
  · change star (A 0 0) = A 0 0
    exact h00
  · change star (A 1 0) = A 0 1
    have h : star (star (A 0 1)) = star (A 1 0) := congrArg star h01
    simp only [star_star] at h
    exact h.symm
  · change star (A 0 1) = A 1 0
    exact h01
  · change star (A 1 1) = A 1 1
    exact h11

lemma herm_diag_im_zero (Y : Matrix (Fin 2) (Fin 2) ℂ) (hy : Yᴴ = Y) (i : Fin 2) :
    (Y i i).im = 0 := by
  have h : star (Y i i) = Y i i := congr_fun (congr_fun hy i) i
  have h2 := (Complex.ext_iff.mp h).2
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

lemma sin_concave_aux (θ s : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * Real.sin θ ≤ Real.sin (s * θ) := by
  have h := (strictConcaveOn_sin_Icc.concaveOn).2 (x := θ) (y := 0) ⟨hθ0, hθ⟩
    ⟨le_refl _, Real.pi_pos.le⟩ hs0 (sub_nonneg.mpr hs1) (by ring)
  simpa [smul_eq_mul] using h

lemma sinusoid_interp (A B θ s : ℝ) :
    Real.sin θ * (A * Real.cos (s * θ) + B * Real.sin (s * θ)) =
      Real.sin ((1 - s) * θ) * A + Real.sin (s * θ) * (A * Real.cos θ + B * Real.sin θ) := by
  have h : (1 - s) * θ = θ - s * θ := by ring
  rw [h, Real.sin_sub]
  ring

lemma sinusoid_concave_pos (A B θ s : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi) (hA : 0 < A)
    (h1 : 0 < A * Real.cos θ + B * Real.sin θ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * A + s * (A * Real.cos θ + B * Real.sin θ) ≤
      A * Real.cos (s * θ) + B * Real.sin (s * θ) := by
  have hne : θ ≠ Real.pi := by
    rintro rfl
    simp at h1
    linarith
  have hlt : θ < Real.pi := lt_of_le_of_ne hθ hne
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hlt
  have e1 := sin_concave_aux θ (1 - s) hθ0.le hθ (by linarith) (by linarith)
  have e2 := sin_concave_aux θ s hθ0.le hθ hs0 hs1
  have hid := sinusoid_interp A B θ s
  have key : Real.sin θ * ((1 - s) * A + s * (A * Real.cos θ + B * Real.sin θ)) ≤
      Real.sin θ * (A * Real.cos (s * θ) + B * Real.sin (s * θ)) := by
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_right e1 hA.le, mul_le_mul_of_nonneg_right e2 h1.le]
  exact le_of_mul_le_mul_left key hsin

lemma sinusoid_concave (A B θ s : ℝ) (hθ : |θ| ≤ Real.pi) (hA : 0 < A)
    (h1 : 0 < A * Real.cos θ + B * Real.sin θ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * A + s * (A * Real.cos θ + B * Real.sin θ) ≤
      A * Real.cos (s * θ) + B * Real.sin (s * θ) := by
  rcases lt_trichotomy θ 0 with h | h | h
  · have := sinusoid_concave_pos A (-B) (-θ) s (by linarith) (by rw [abs_le] at hθ; linarith) hA
      (by simpa using h1) hs0 hs1
    have e1 : Real.cos (s * -θ) = Real.cos (s * θ) := by rw [mul_neg, Real.cos_neg]
    have e2 : Real.sin (s * -θ) = - Real.sin (s * θ) := by rw [mul_neg, Real.sin_neg]
    simp only [Real.cos_neg, Real.sin_neg, e1, e2] at this
    linarith
  · subst h
    have : (1 - s) * A + s * A = A := by ring
    simp
    linarith
  · exact sinusoid_concave_pos A B θ s h (by rw [abs_le] at hθ; linarith) hA h1 hs0 hs1

lemma sinh_convex_aux (τ s : ℝ) (hτ : 0 ≤ τ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.sinh (s * τ) ≤ s * Real.sinh τ := by
  have hc : ConvexOn ℝ (Set.Ici (0:ℝ)) Real.sinh := by
    apply convexOn_of_deriv2_nonneg (convex_Ici 0)
    · exact Real.continuous_sinh.continuousOn
    · exact Real.differentiable_sinh.differentiableOn
    · have : deriv Real.sinh = Real.cosh := Real.deriv_sinh
      rw [this]
      exact Real.differentiable_cosh.differentiableOn
    · intro x hx
      have h1 : deriv Real.sinh = Real.cosh := Real.deriv_sinh
      have h2 : deriv Real.cosh = Real.sinh := Real.deriv_cosh
      change 0 ≤ deriv (deriv Real.sinh) x
      rw [h1, h2]
      have hx' : 0 < x := by simpa using hx
      exact (Real.sinh_pos_iff.mpr hx').le
  have h := hc.2 (x := τ) (y := 0) (by simpa using hτ) (by simp) hs0 (sub_nonneg.mpr hs1) (by ring)
  have h' : Real.sinh (s * τ) ≤ s * Real.sinh τ := by
    simpa [smul_eq_mul] using h
  exact h'

lemma cosh_sinh_interp (τ s : ℝ) (y x : ℂ) :
    (Real.sinh τ : ℂ) * ((Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x) =
      (Real.sinh ((1 - s) * τ) : ℂ) * y +
      (Real.sinh (s * τ) : ℂ) * ((Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x) := by
  have h : (1 - s) * τ = τ - s * τ := by ring
  have e :
      Real.sinh ((1 - s) * τ) =
        Real.sinh τ * Real.cosh (s * τ) - Real.cosh τ * Real.sinh (s * τ) := by
    rw [h, Real.sinh_sub]
  have e' : (Real.sinh ((1 - s) * τ) : ℂ) =
        (Real.sinh τ : ℂ) * (Real.cosh (s * τ) : ℂ) -
          (Real.cosh τ : ℂ) * (Real.sinh (s * τ) : ℂ) := by
    exact_mod_cast e
  rw [e']
  ring

lemma cosh_sinh_norm_le_pos (τ s : ℝ) (hτ : 0 ≤ τ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y x : ℂ) :
    ‖(Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x‖ ≤
      (1 - s) * ‖y‖ + s * ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖ := by
  rcases eq_or_lt_of_le hτ with h | h
  · subst h
    simp
    nlinarith [norm_nonneg y]
  · have hsh : 0 < Real.sinh τ := Real.sinh_pos_iff.mpr h
    have hid := cosh_sinh_interp τ s y x
    have e1 : Real.sinh ((1 - s) * τ) ≤ (1 - s) * Real.sinh τ :=
      sinh_convex_aux τ (1 - s) hτ (by linarith) (by linarith)
    have e1' : 0 ≤ Real.sinh ((1 - s) * τ) := Real.sinh_nonneg_iff.mpr (by nlinarith)
    have e2 : Real.sinh (s * τ) ≤ s * Real.sinh τ := sinh_convex_aux τ s hτ hs0 hs1
    have e2' : 0 ≤ Real.sinh (s * τ) := Real.sinh_nonneg_iff.mpr (by nlinarith)
    have hn : Real.sinh τ * ‖(Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x‖ ≤
        Real.sinh ((1 - s) * τ) * ‖y‖ +
          Real.sinh (s * τ) * ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖ := by
      have := congrArg norm hid
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh] at this
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg e1', abs_of_nonneg e2']
    have hn2 : Real.sinh τ * ‖(Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x‖ ≤
        Real.sinh τ *
          ((1 - s) * ‖y‖ + s * ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖) := by
      refine hn.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right e1 (norm_nonneg y),
        mul_le_mul_of_nonneg_right e2
          (norm_nonneg ((Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x))]
    exact le_of_mul_le_mul_left hn2 hsh

lemma cosh_sinh_norm_le (τ s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y x : ℂ) :
    ‖(Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x‖ ≤
      (1 - s) * ‖y‖ + s * ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖ := by
  rcases le_total 0 τ with h | h
  · exact cosh_sinh_norm_le_pos τ s h hs0 hs1 y x
  · have := cosh_sinh_norm_le_pos (-τ) s (by linarith) hs0 hs1 y (-x)
    have e1 : s * -τ = -(s * τ) := by ring
    simp only [e1, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg] at this
    simpa using this

