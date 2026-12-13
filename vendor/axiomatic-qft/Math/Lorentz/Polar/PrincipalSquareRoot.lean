import Math.Lorentz.Minkowski
import Math.Lorentz.RealGivens
import Math.Lorentz.Spinor
import Math.Lorentz.PolarPlan
import Math.Lorentz.MatrixAnalysis
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Instances.Complex
import Mathlib.Analysis.Normed.Algebra.Exponential
import Math.Lorentz.Lightcone
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Geometry.PolarDecomposition
open Complex Matrix Geometry Geometry.SpinorTopology Geometry.RealGivens Geometry.MatrixAnalysis
open scoped Matrix ComplexOrder

lemma diag_matrix_sq (b : ℂ) (hb : b ≠ 0) :
    (diag_matrix b hb) * (diag_matrix b hb) = diag_matrix (b * b) (mul_ne_zero hb hb) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag_matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]

lemma jordan_matrix_sq (c : ℂ) :
    (jordan_matrix c) * (jordan_matrix c) = jordan_matrix (c + c) := by
  apply Subtype.ext
  ext i j
  change ((J_mat c) * (J_mat c)) i j = (J_mat (c + c)) i j
  dsimp [J_mat, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num

lemma sl2c_exists_sq_diag (P_c : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (ha : a ≠ 0) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      (P * P = P_c * diag_matrix a ha * P_c⁻¹ ∨ P * P = -(P_c * diag_matrix a ha * P_c⁻¹)) ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  have h_sqrt : ∃ b : ℂ, b * b = a := by
    have := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
    rcases this with ⟨b, hb⟩
    use b
    have hb2 : b * b = b ^ 2 := by ring
    rw [hb2]
    exact hb
  rcases h_sqrt with ⟨b, hb⟩
  have hb_ne : b ≠ 0 := by intro h; rw [h, mul_zero] at hb; exact ha hb.symm
  let P_diag : SpecialLinearGroup (Fin 2) ℂ := diag_matrix b hb_ne
  use P_c * P_diag * P_c⁻¹
  use P_c.val * Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val
  constructor
  · left
    calc
      (P_c * P_diag * P_c⁻¹) * (P_c * P_diag * P_c⁻¹)
        = P_c * (P_diag * P_diag) * P_c⁻¹ := by group
      _ = P_c * (diag_matrix (b * b) (mul_ne_zero hb_ne hb_ne)) * P_c⁻¹ := by
            rw [diag_matrix_sq b hb_ne]
      _ = P_c * (diag_matrix a ha) * P_c⁻¹ := by
            have h_b_sq : b * b = a := hb
            have h_eq : diag_matrix (b * b) (mul_ne_zero hb_ne hb_ne) = diag_matrix a ha := by
              ext i j
              dsimp [diag_matrix]
              rw [h_b_sq]
            rw [h_eq]
  · constructor
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
      have P_c_mul_inv : P_c.val * (P_c⁻¹).val = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have h_conj := exp_conj_matrix P_c.val
        (Matrix.diagonal ![Complex.log b, -Complex.log b]) (P_c⁻¹).val P_c_mul_inv P_c_inv_mul
      rw [h_conj]
      have h_exp_neg : cexp (-Complex.log b) = b⁻¹ := by rw [Complex.exp_neg, Complex.exp_log hb_ne]
      have h_exp_diag :
          NormedSpace.exp (Matrix.diagonal ![Complex.log b, -Complex.log b]) =
            Matrix.diagonal ![b, b⁻¹] := by
        rw [MatrixAnalysis.exp_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal, Matrix.of_apply, ← Complex.exp_eq_exp_ℂ,
            Complex.exp_log hb_ne, h_exp_neg]
      rw [h_exp_diag]
      ext i j
      dsimp [P_diag, diag_matrix]
      rfl
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
      have h_trace_conj :
          (P_c.val * Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val).trace =
            (Matrix.diagonal ![Complex.log b, -Complex.log b]).trace := by
        calc (P_c.val * Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val).trace
           = (P_c.val * (Matrix.diagonal ![Complex.log b, -Complex.log b] *
               (P_c⁻¹).val)).trace := by
               rw [Matrix.mul_assoc]
         _ = ((Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val) * P_c.val).trace :=
               Matrix.trace_mul_comm _ _
         _ = (Matrix.diagonal ![Complex.log b, -Complex.log b] *
               ((P_c⁻¹).val * P_c.val)).trace := by
               rw [Matrix.mul_assoc]
         _ = (Matrix.diagonal ![Complex.log b, -Complex.log b]).trace := by
               rw [P_c_inv_mul, Matrix.mul_one]
      rw [h_trace_conj]
      simp [Matrix.trace_diagonal, Fin.sum_univ_two]

lemma sl2c_exists_sq_jor1 (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      (P * P = P_c * jordan_matrix c * P_c⁻¹ ∨ P * P = -(P_c * jordan_matrix c * P_c⁻¹)) ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  let P_jor : SpecialLinearGroup (Fin 2) ℂ := jordan_matrix (c / 2)
  use P_c * P_jor * P_c⁻¹
  use P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val
  constructor
  · left
    calc
      (P_c * P_jor * P_c⁻¹) * (P_c * P_jor * P_c⁻¹)
        = P_c * (P_jor * P_jor) * P_c⁻¹ := by group
      _ = P_c * (jordan_matrix (c / 2 + c / 2)) * P_c⁻¹ := by rw [jordan_matrix_sq (c / 2)]
      _ = P_c * (jordan_matrix c) * P_c⁻¹ := by
            have h_eq : c / 2 + c / 2 = c := by ring
            rw [h_eq]
  · constructor
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
      have P_c_mul_inv : P_c.val * (P_c⁻¹).val = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have h_conj := exp_conj_matrix P_c.val (Matrix.of ![![0, c / 2], ![0, 0]])
        (P_c⁻¹).val P_c_mul_inv P_c_inv_mul
      rw [h_conj]
      have h_nilp : (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) ^ 3 = 0 := by
        rw [pow_succ, pow_succ, pow_one]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.zero_apply]
      have h_exp_jor :
          NormedSpace.exp (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) =
            jordan_matrix (c / 2) := by
        rw [exp_of_nilpotent3 _ h_nilp]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pow_two, jordan_matrix, J_mat, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons]
      rw [h_exp_jor]
      ext i j
      dsimp [P_jor, jordan_matrix]
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
      have h_trace_conj :
          (P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val).trace =
            (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ).trace := by
        calc (P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val).trace
           = (P_c.val * (Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val)).trace := by
               rw [Matrix.mul_assoc]
         _ = ((Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val) * P_c.val).trace :=
               Matrix.trace_mul_comm _ _
         _ = (Matrix.of ![![0, c / 2], ![0, 0]] * ((P_c⁻¹).val * P_c.val)).trace := by
               rw [Matrix.mul_assoc]
         _ = (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ).trace := by
               rw [P_c_inv_mul, Matrix.mul_one]
      rw [h_trace_conj]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]

lemma sl2c_exists_sq_jor_neg1 (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      (P * P = P_c * (diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹ ∨
       P * P = -(P_c * (diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹)) ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  let P_jor : SpecialLinearGroup (Fin 2) ℂ := jordan_matrix (c / 2)
  use P_c * P_jor * P_c⁻¹
  use P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val
  constructor
  · right
    calc
      (P_c * P_jor * P_c⁻¹) * (P_c * P_jor * P_c⁻¹)
        = P_c * (P_jor * P_jor) * P_c⁻¹ := by group
      _ = P_c * (jordan_matrix (c / 2 + c / 2)) * P_c⁻¹ := by rw [jordan_matrix_sq (c / 2)]
      _ = P_c * (jordan_matrix c) * P_c⁻¹ := by
            have h_eq : c / 2 + c / 2 = c := by ring
            rw [h_eq]
      _ = P_c * (- (diag_matrix (-1) (by norm_num) * jordan_matrix c)) * P_c⁻¹ := by
            have h_eq : jordan_matrix c = - (diag_matrix (-1) (by norm_num) * jordan_matrix c) := by
              apply Subtype.ext
              ext i j
              dsimp [jordan_matrix, diag_matrix, J_mat, Matrix.mul_apply]
              fin_cases i <;> fin_cases j <;> norm_num
            have h_eq2 : P_c * (jordan_matrix c) * P_c⁻¹ =
                P_c * (- (diag_matrix (-1) (by norm_num) * jordan_matrix c)) * P_c⁻¹ :=
              congrArg (fun X => P_c * X * P_c⁻¹) h_eq
            exact h_eq2
      _ = - (P_c * (diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹) := by
            have h_eq :
                P_c * -(diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹ =
                  - (P_c * (diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹) := by
              apply Subtype.ext
              simp
            rw [h_eq]
  · constructor
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
      have P_c_mul_inv : P_c.val * (P_c⁻¹).val = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have h_conj := exp_conj_matrix P_c.val (Matrix.of ![![0, c / 2], ![0, 0]])
        (P_c⁻¹).val P_c_mul_inv P_c_inv_mul
      rw [h_conj]
      have h_nilp : (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) ^ 3 = 0 := by
        rw [pow_succ, pow_succ, pow_one]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.zero_apply]
      have h_exp_jor :
          NormedSpace.exp (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) =
            jordan_matrix (c / 2) := by
        rw [exp_of_nilpotent3 _ h_nilp]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pow_two, jordan_matrix, J_mat, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons]
      rw [h_exp_jor]
      ext i j
      dsimp [P_jor, jordan_matrix]
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
      have h_trace_conj :
          (P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val).trace =
            (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ).trace := by
        calc (P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val).trace
           = (P_c.val * (Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val)).trace := by
               rw [Matrix.mul_assoc]
         _ = ((Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val) * P_c.val).trace :=
               Matrix.trace_mul_comm _ _
         _ = (Matrix.of ![![0, c / 2], ![0, 0]] * ((P_c⁻¹).val * P_c.val)).trace := by
               rw [Matrix.mul_assoc]
         _ = (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ).trace := by
               rw [P_c_inv_mul, Matrix.mul_one]
      rw [h_trace_conj]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]

lemma sl2c_exists_sq_or_neg_sq (C : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      (P * P = C ∨ P * P = -C) ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  have h_class := sl2c_classification C
  rcases h_class with ⟨P_c, a, ha, h_diag⟩ | ⟨P_c, ε, hε, c, h_jor⟩
  · have h_diag_case := sl2c_exists_sq_diag P_c a ha
    rcases h_diag_case with ⟨P, H, h_sq_eq, h_P_exp, h_H_tr⟩
    use P, H
    constructor
    · rcases h_sq_eq with h_pos | h_neg
      · left; rw [h_pos]; exact h_diag.symm
      · right; rw [h_neg]; exact congrArg (fun X => -X) h_diag.symm
    · exact ⟨h_P_exp, h_H_tr⟩
  · rcases hε with h1 | h_1
    · have h_jor_case := sl2c_exists_sq_jor1 P_c c
      rcases h_jor_case with ⟨P, H, h_sq_eq, h_P_exp, h_H_tr⟩
      use P, H
      constructor
      · rcases h_sq_eq with h_pos | h_neg
        · left
          rw [h_pos]
          subst h1
          have h_eq : diag_matrix 1 (by norm_num) = 1 := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [diag_matrix]
          have h_jor_rw :
              P_c * (diag_matrix 1 (by norm_num) * jordan_matrix c) * P_c⁻¹ =
                P_c * (jordan_matrix c) * P_c⁻¹ := by rw [h_eq, one_mul]
          rw [← h_jor_rw]
          exact h_jor.symm
        · right
          rw [h_neg]
          subst h1
          have h_eq : diag_matrix 1 (by norm_num) = 1 := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [diag_matrix]
          have h_jor_rw :
              P_c * (diag_matrix 1 (by norm_num) * jordan_matrix c) * P_c⁻¹ =
                P_c * (jordan_matrix c) * P_c⁻¹ := by rw [h_eq, one_mul]
          rw [← h_jor_rw]
          exact congrArg (fun X => -X) h_jor.symm
      · exact ⟨h_P_exp, h_H_tr⟩
    · have h_jor_neg_case := sl2c_exists_sq_jor_neg1 P_c c
      rcases h_jor_neg_case with ⟨P, H, h_sq_eq, h_P_exp, h_H_tr⟩
      use P, H
      constructor
      · rcases h_sq_eq with h_pos | h_neg
        · left; rw [h_pos]; subst h_1; exact h_jor.symm
        · right; rw [h_neg]; subst h_1; exact congrArg (fun X => -X) h_jor.symm
      · exact ⟨h_P_exp, h_H_tr⟩

lemma spinorPhi_neg_left (A B : SpecialLinearGroup (Fin 2) ℂ) :
    (spinorPhi (-A, B)).val = - (spinorPhi (A, B)).val := by
  ext i j
  change spinorPhi_matrix (-A) B i j = - (spinorPhi_matrix A B i j)
  rw [spinorPhi_matrix_apply, spinorPhi_matrix_apply]
  dsimp [spinor_action]
  fin_cases i <;> simp <;> ring

lemma spinorPhi_neg_neg (A B : SpecialLinearGroup (Fin 2) ℂ) :
    spinorPhi (-A, -B) = spinorPhi (A, B) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change spinorPhi_matrix (-A) (-B) i j = spinorPhi_matrix A B i j
  rw [spinorPhi_matrix_apply, spinorPhi_matrix_apply]
  dsimp [spinor_action]
  fin_cases i <;> simp

lemma sl2c_conj_neg (A : SpecialLinearGroup (Fin 2) ℂ) :
    sl2c_conj (-A) = -sl2c_conj A := by
  apply Subtype.ext
  ext i j
  simp [sl2c_conj]

lemma sl_inv_neg (A : SpecialLinearGroup (Fin 2) ℂ) : (-A)⁻¹ = -A⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])

lemma spinorPhi_neg_conj (P : SpecialLinearGroup (Fin 2) ℂ) :
    spinorPhi (-P, (sl2c_conj (-P))⁻¹) = spinorPhi (P, (sl2c_conj P)⁻¹) := by
  rw [sl2c_conj_neg, sl_inv_neg]
  exact spinorPhi_neg_neg _ _

noncomputable def sl2c_lie_to_lorentz_lie
    (H : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := H 0 0
  let b := H 0 1
  let c := H 1 0
  let x1 := ((b + c) / 2).re
  let y1 := ((b + c) / 2).im
  let x2 := (-(b - c) / 2).im
  let y2 := ((b - c) / 2).re
  let x3 := a.re
  let y3 := a.im
  !![ 0,  x1,  x2,  x3;
      x1,  0, -y3,  y2;
      x2,  y3,  0, -y1;
      x3, -y2,  y1,  0 ]

lemma sl2c_lie_to_lorentz_lie_mem (H : Matrix (Fin 2) (Fin 2) ℂ) :
    (sl2c_lie_to_lorentz_lie H)ᵀ * minkowskiMetricReal +
      minkowskiMetricReal * (sl2c_lie_to_lorentz_lie H) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [Matrix.mul_apply, Matrix.transpose, Fin.sum_univ_succ,
      sl2c_lie_to_lorentz_lie, minkowskiMetricReal]

noncomputable def sl2c_lie_to_lorentz_lie_alg
    (H : Matrix (Fin 2) (Fin 2) ℂ) : RealLorentzLieAlgebra :=
  ⟨sl2c_lie_to_lorentz_lie H, sl2c_lie_to_lorentz_lie_mem H⟩

noncomputable def cosh_w (w : ℂ) : ℂ := (Complex.exp w + Complex.exp (-w)) / 2
noncomputable def sinch_w (w : ℂ) : ℂ :=
  if w = 0 then 1 else (Complex.exp w - Complex.exp (-w)) / (2 * w)

lemma P_inv_conjTranspose_mul_u_ne_zero
    (P : SpecialLinearGroup (Fin 2) ℂ) : (P.val⁻¹)ᴴ *ᵥ ![0, 1] ≠ 0 := by
  intro h
  let P_val := P.val
  let P_inv := (P_val)⁻¹
  have h_det_P : P_val.det = 1 := P.property
  have h_P_isUnit : IsUnit P_val.det := by rw [h_det_P]; exact isUnit_one
  have h_v_P : P_valᴴ *ᵥ (P_invᴴ *ᵥ ![0, 1]) = ![0, 1] := by
    have h2 : P_valᴴ *ᵥ (P_invᴴ *ᵥ ![0, 1]) = (P_valᴴ * P_invᴴ) *ᵥ ![0, 1] :=
      Matrix.mulVec_mulVec _ _ _
    rw [h2]
    have h_mul : P_valᴴ * P_invᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ h_P_isUnit, Matrix.conjTranspose_one]
    rw [h_mul, Matrix.one_mulVec]
  have h_zero : P_valᴴ *ᵥ (P_invᴴ *ᵥ ![0, 1]) = 0 := by
    rw [h, Matrix.mulVec_zero]
  rw [h_zero] at h_v_P
  have h1 : (0 : ℂ) = (![0, 1] : Fin 2 → ℂ) 1 := congr_fun h_v_P 1
  simp at h1

lemma C_conjTranspose_mul_v (C : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (P : SpecialLinearGroup (Fin 2) ℂ)
    (hC : C = P.val * !![(-1 : ℂ), c; 0, -1] * (P.val)⁻¹) (v : Fin 2 → ℂ)
    (hv : v = (P.val⁻¹)ᴴ *ᵥ ![0, 1]) : Cᴴ *ᵥ v = -v := by
  let P_val := P.val
  let P_inv := (P_val)⁻¹
  have h_det_P : P_val.det = 1 := P.property
  have h_P_isUnit : IsUnit P_val.det := by rw [h_det_P]; exact isUnit_one
  have hCH : Cᴴ = P_invᴴ * !![(-1 : ℂ), c; 0, -1]ᴴ * P_valᴴ := by
    rw [hC, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h_PC : Cᴴ *ᵥ v = P_invᴴ *ᵥ (!![(-1 : ℂ), c; 0, -1]ᴴ *ᵥ ![0, 1]) := by
    rw [hCH, hv]
    have h1 : (P_invᴴ * !![(-1 : ℂ), c; 0, -1]ᴴ * P_valᴴ) *ᵥ (P_invᴴ *ᵥ ![0, 1]) =
              ((P_invᴴ * !![(-1 : ℂ), c; 0, -1]ᴴ * P_valᴴ) * P_invᴴ) *ᵥ ![0, 1] :=
                Matrix.mulVec_mulVec _ _ _
    rw [h1]
    have h_assoc : P_valᴴ * P_invᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ h_P_isUnit, Matrix.conjTranspose_one]
    have h_assoc2 :
        (P_invᴴ * !![(-1 : ℂ), c; 0, -1]ᴴ * P_valᴴ) * P_invᴴ =
          P_invᴴ * !![(-1 : ℂ), c; 0, -1]ᴴ := by
      rw [Matrix.mul_assoc, h_assoc, Matrix.mul_one]
    rw [h_assoc2]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  rw [h_PC]
  have h_uJ : !![(-1 : ℂ), c; 0, -1]ᴴ *ᵥ ![0, 1] = -![0, 1] := by
    ext i
    fin_cases i <;>
      simp [Matrix.conjTranspose, Matrix.transpose, Matrix.map_apply, mulVec, dotProduct]
  rw [h_uJ]
  have h_neg : P_invᴴ *ᵥ (-![0, 1]) = -(P_invᴴ *ᵥ ![0, 1]) := Matrix.mulVec_neg ![0, 1] P_invᴴ
  rw [h_neg, ← hv]

lemma star_v_mul_C (C : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (hvC : Cᴴ *ᵥ v = -v) :
    star v ᵥ* C = - star v := by
  have h_star : star (Cᴴ *ᵥ v) = star (-v) := by rw [hvC]
  rw [star_neg, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] at h_star
  exact h_star

lemma neg_two_star_v_X_v (C X : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (hvC : Cᴴ *ᵥ v = -v) (h_star_v_C : star v ᵥ* C = -star v) :
    star v ⬝ᵥ ( ( (1/2 : ℂ) • (C * X + X * Cᴴ) ) *ᵥ v) = - (star v ⬝ᵥ (X *ᵥ v)) := by
  have h1 : ((1/2 : ℂ) • (C * X + X * Cᴴ)) *ᵥ v = (1/2 : ℂ) • ((C * X + X * Cᴴ) *ᵥ v) :=
    Matrix.smul_mulVec _ _ _
  have h_mulW : star v ⬝ᵥ ( ( (1/2 : ℂ) • (C * X + X * Cᴴ) ) *ᵥ v) =
    (1/2 : ℂ) * ( star v ⬝ᵥ ((C * X) *ᵥ v) + star v ⬝ᵥ ((X * Cᴴ) *ᵥ v) ) := by
    rw [h1]
    have h2 : (C * X + X * Cᴴ) *ᵥ v = (C * X) *ᵥ v + (X * Cᴴ) *ᵥ v := Matrix.add_mulVec _ _ _
    rw [h2]
    have h3 : star v ⬝ᵥ ((1 / 2 : ℂ) • ((C * X) *ᵥ v + (X * Cᴴ) *ᵥ v)) =
        (1 / 2 : ℂ) * (star v ⬝ᵥ ((C * X) *ᵥ v + (X * Cᴴ) *ᵥ v)) := dotProduct_smul _ _ _
    rw [h3, dotProduct_add]
  have h_CX : star v ⬝ᵥ ((C * X) *ᵥ v) = - (star v ⬝ᵥ (X *ᵥ v)) := by
    have h2 : (C * X) *ᵥ v = C *ᵥ (X *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [h2, Matrix.dotProduct_mulVec, h_star_v_C, neg_dotProduct]
  have h_XC : star v ⬝ᵥ ((X * Cᴴ) *ᵥ v) = - (star v ⬝ᵥ (X *ᵥ v)) := by
    have h2 : (X * Cᴴ) *ᵥ v = X *ᵥ (Cᴴ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [h2, hvC, Matrix.mulVec_neg, dotProduct_neg]
  rw [h_CX, h_XC] at h_mulW
  have h_calc :
      (1 / 2 : ℂ) * (- (star v ⬝ᵥ (X *ᵥ v)) + - (star v ⬝ᵥ (X *ᵥ v))) = - (star v ⬝ᵥ (X *ᵥ v)) := by
    ring
  rw [h_calc] at h_mulW
  exact h_mulW

lemma neg_I_half_star_v_Y_v (C Y : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (hvC : Cᴴ *ᵥ v = -v) (h_star_v_C : star v ᵥ* C = -star v) :
    star v ⬝ᵥ ( ( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) ) *ᵥ v) = 0 := by
  have h1 : (( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) )) *ᵥ v =
    (-I / 2 : ℂ) • ((C * Y - Y * Cᴴ) *ᵥ v) := Matrix.smul_mulVec _ _ _
  have h_mulW : star v ⬝ᵥ ( ( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) ) *ᵥ v) =
    (-I / 2 : ℂ) * ( star v ⬝ᵥ ((C * Y) *ᵥ v) - star v ⬝ᵥ ((Y * Cᴴ) *ᵥ v) ) := by
    rw [h1]
    have h2 : (C * Y - Y * Cᴴ) *ᵥ v = (C * Y) *ᵥ v - (Y * Cᴴ) *ᵥ v := Matrix.sub_mulVec _ _ _
    rw [h2]
    have h3 : star v ⬝ᵥ ((-I / 2 : ℂ) • ((C * Y) *ᵥ v - (Y * Cᴴ) *ᵥ v)) =
        (-I / 2 : ℂ) * (star v ⬝ᵥ ((C * Y) *ᵥ v - (Y * Cᴴ) *ᵥ v)) := dotProduct_smul _ _ _
    rw [h3, dotProduct_sub]
  have h_CY : star v ⬝ᵥ ((C * Y) *ᵥ v) = - (star v ⬝ᵥ (Y *ᵥ v)) := by
    have h2 : (C * Y) *ᵥ v = C *ᵥ (Y *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [h2, Matrix.dotProduct_mulVec, h_star_v_C, neg_dotProduct]
  have h_YC : star v ⬝ᵥ ((Y * Cᴴ) *ᵥ v) = - (star v ⬝ᵥ (Y *ᵥ v)) := by
    have h2 : (Y * Cᴴ) *ᵥ v = Y *ᵥ (Cᴴ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [h2, hvC, Matrix.mulVec_neg, dotProduct_neg]
  rw [h_CY, h_YC] at h_mulW
  have h_calc : (-I / 2 : ℂ) * (- (star v ⬝ᵥ (Y *ᵥ v)) - - (star v ⬝ᵥ (Y *ᵥ v))) = 0 := by ring
  rw [h_calc] at h_mulW
  exact h_mulW

lemma no_tube_preserver_trace_neg_two_proof (C X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.PosDef) (_ : Y.IsHermitian) (c : ℂ) (P : SpecialLinearGroup (Fin 2) ℂ)
    (hC : C = P.val * !![(-1 : ℂ), c; 0, -1] * (P.val)⁻¹) :
    ¬ ( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) + (1/2 : ℂ) • (C * X + X * Cᴴ) ).PosDef := by
  intro hW
  let v := (P.val⁻¹)ᴴ *ᵥ ![0, 1]
  have hv_ne_zero : v ≠ 0 := P_inv_conjTranspose_mul_u_ne_zero P
  have hvC : Cᴴ *ᵥ v = -v := C_conjTranspose_mul_v C c P hC v rfl
  have h_star_v_C : star v ᵥ* C = -star v := star_v_mul_C C v hvC
  have h_W_pos := hW.dotProduct_mulVec_pos hv_ne_zero
  have h_X_pos := hX.dotProduct_mulVec_pos hv_ne_zero
  have h_eval_X : star v ⬝ᵥ ( ( (1/2 : ℂ) • (C * X + X * Cᴴ) ) *ᵥ v) = - (star v ⬝ᵥ (X *ᵥ v)) :=
    neg_two_star_v_X_v C X v hvC h_star_v_C
  have h_eval_Y : star v ⬝ᵥ ( ( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) ) *ᵥ v) = 0 :=
    neg_I_half_star_v_Y_v C Y v hvC h_star_v_C
  have h_W_split :
      star v ⬝ᵥ ( ( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) + (1/2 : ℂ) • (C * X + X * Cᴴ) ) *ᵥ v) =
        star v ⬝ᵥ ( ( (-I / 2 : ℂ) • (C * Y - Y * Cᴴ) ) *ᵥ v) +
          star v ⬝ᵥ ( ( (1/2 : ℂ) • (C * X + X * Cᴴ) ) *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [h_eval_Y, h_eval_X, zero_add] at h_W_split
  rw [h_W_split] at h_W_pos
  have h_contra : 0 < - (star v ⬝ᵥ X *ᵥ v) := h_W_pos
  have h_contra2 : star v ⬝ᵥ X *ᵥ v < 0 := neg_pos.mp h_contra
  have h_trans : (0 : ℂ) < 0 := LT.lt.trans h_X_pos h_contra2
  exact lt_irrefl 0 h_trans

lemma M11_eq_of_trace_neg_two (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.trace = -2) :
    M 1 1 = -2 - M 0 0 := by
  have h1 : M 0 0 + M 1 1 = M.trace := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have h2 : M 0 0 + M 1 1 = -2 := by rw [h1, h]
  calc M 1 1 = -M 0 0 + (M 0 0 + M 1 1) := by ring
    _ = -M 0 0 + -2 := by rw [h2]
    _ = -2 - M 0 0 := by ring

lemma M10_eq_of_det_one_trace_neg_two (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h_det : M.det = 1) (h_tr : M.trace = -2) (h01 : M 0 1 ≠ 0) :
    M 1 0 = (- (M 0 0)^2 - 2 * M 0 0 - 1) * (M 0 1)⁻¹ := by
  have h11 := M11_eq_of_trace_neg_two M h_tr
  have h1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := by simp [Matrix.det_fin_two]
  have h2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [h1, h_det]
  have h3 : M 0 1 * M 1 0 = M 0 0 * M 1 1 - 1 := by
    calc M 0 1 * M 1 0 = M 0 0 * M 1 1 - (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
      _ = M 0 0 * M 1 1 - 1 := by rw [h2]
  have h4 : M 0 1 * M 1 0 = - (M 0 0)^2 - 2 * M 0 0 - 1 := by
    calc M 0 1 * M 1 0 = M 0 0 * (-2 - M 0 0) - 1 := by rw [h3, h11]
      _ = - (M 0 0)^2 - 2 * M 0 0 - 1 := by ring
  calc M 1 0 = 1 * M 1 0 := by ring
    _ = ((M 0 1)⁻¹ * M 0 1) * M 1 0 := by rw [inv_mul_cancel₀ h01]
    _ = (M 0 1)⁻¹ * (M 0 1 * M 1 0) := by rw [mul_assoc]
    _ = (M 0 1)⁻¹ * (- (M 0 0)^2 - 2 * M 0 0 - 1) := by rw [h4]
    _ = (- (M 0 0)^2 - 2 * M 0 0 - 1) * (M 0 1)⁻¹ := by ring

lemma P_det_eq_one (M : Matrix (Fin 2) (Fin 2) ℂ) (h01 : M 0 1 ≠ 0) :
    !![M 0 1, 0; M 1 1 + 1, (M 0 1)⁻¹].det = 1 := by
  have h_mul : M 0 1 * (M 0 1)⁻¹ = 1 := mul_inv_cancel₀ h01
  calc !![M 0 1, 0; M 1 1 + 1, (M 0 1)⁻¹].det =
      M 0 1 * (M 0 1)⁻¹ - 0 * (M 1 1 + 1) := by simp [Matrix.det_fin_two]
    _ = M 0 1 * (M 0 1)⁻¹ := by ring
    _ = 1 := h_mul

lemma P_mul_J_eq_M_mul_P (M : Matrix (Fin 2) (Fin 2) ℂ) (h_det : M.det = 1)
    (h_tr : M.trace = -2) (h01 : M 0 1 ≠ 0) :
    M * !![M 0 1, 0; M 1 1 + 1, (M 0 1)⁻¹] =
      !![M 0 1, 0; M 1 1 + 1, (M 0 1)⁻¹] * !![(-1 : ℂ), (M 0 1)⁻¹; 0, -1] := by
  have h11 := M11_eq_of_trace_neg_two M h_tr
  have h10 := M10_eq_of_det_one_trace_neg_two M h_det h_tr h01
  ext i j
  fin_cases i <;> fin_cases j
  · have h_step : M 0 0 * M 0 1 + M 0 1 * (M 1 1 + 1) = -(M 0 1) := by rw [h11]; ring
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h_step]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · have h_step : M 1 0 * M 0 1 + M 1 1 * (M 1 1 + 1) =
        (- (M 0 0)^2 - 2 * M 0 0 - 1) * (M 0 1)⁻¹ * M 0 1 + (-2 - M 0 0) * (-2 - M 0 0 + 1) := by
      rw [h10, h11]
    have h_calc :
        (- (M 0 0)^2 - 2 * M 0 0 - 1) * (M 0 1)⁻¹ * M 0 1 + (-2 - M 0 0) * (-2 - M 0 0 + 1) =
          -1 + -M 1 1 := by
      have h_mul : (M 0 1)⁻¹ * M 0 1 = 1 := inv_mul_cancel₀ h01
      calc (- (M 0 0)^2 - 2 * M 0 0 - 1) * (M 0 1)⁻¹ * M 0 1 + (-2 - M 0 0) * (-2 - M 0 0 + 1)
        = (- (M 0 0)^2 - 2 * M 0 0 - 1) * ( (M 0 1)⁻¹ * M 0 1 ) +
            (-2 - M 0 0) * (-2 - M 0 0 + 1) := by ring
        _ = (- (M 0 0)^2 - 2 * M 0 0 - 1) * 1 + (-2 - M 0 0) * (-2 - M 0 0 + 1) := by rw [h_mul]
        _ = M 0 0 + 1 := by ring
        _ = - (-2 - M 0 0) - 1 := by ring
        _ = - M 1 1 - 1 := by rw [← h11]
        _ = -1 + - M 1 1 := by ring
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h_step, h_calc]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

lemma jordan_form_case1 (C : SpecialLinearGroup (Fin 2) ℂ)
    (h_tr : (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) (_ : C ≠ -1)
    (h01 : (C.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ),
      (C.val : Matrix (Fin 2) (Fin 2) ℂ) = P.val * !![(-1 : ℂ), c; 0, -1] * P.val⁻¹ := by
  let M := (C.val : Matrix (Fin 2) (Fin 2) ℂ)
  have h_det : M.det = 1 := C.property
  let P_val : Matrix (Fin 2) (Fin 2) ℂ := !![M 0 1, 0; M 1 1 + 1, (M 0 1)⁻¹]
  have hP_det : P_val.det = 1 := P_det_eq_one M h01
  let P : SpecialLinearGroup (Fin 2) ℂ := ⟨P_val, hP_det⟩
  let c : ℂ := (M 0 1)⁻¹
  use P, c
  have h_mul_P : M * P_val = P_val * !![(-1 : ℂ), c; 0, -1] := P_mul_J_eq_M_mul_P M h_det h_tr h01
  have h_unit : IsUnit P_val.det := by rw [hP_det]; exact isUnit_one
  calc (C.val : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
    _ = M * 1 := by rw [Matrix.mul_one]
    _ = M * (P_val * P_val⁻¹) := by rw [Matrix.mul_nonsing_inv P_val h_unit]
    _ = M * P_val * P_val⁻¹ := by rw [Matrix.mul_assoc]
    _ = P_val * !![(-1 : ℂ), c; 0, -1] * P_val⁻¹ := by rw [h_mul_P]

lemma jordan_form_case2 (C : SpecialLinearGroup (Fin 2) ℂ)
    (h_tr : (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) (h_ne : C ≠ -1)
    (h01 : (C.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ),
      (C.val : Matrix (Fin 2) (Fin 2) ℂ) = P.val * !![(-1 : ℂ), c; 0, -1] * P.val⁻¹ := by
  let M := (C.val : Matrix (Fin 2) (Fin 2) ℂ)
  have h01' : M 0 1 = 0 := h01
  have h_det : M.det = 1 := C.property
  have h11 := M11_eq_of_trace_neg_two M h_tr
  have h_det2 : M 0 0 * M 1 1 - 0 * M 1 0 = 1 := by
    calc M 0 0 * M 1 1 - 0 * M 1 0 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rw [h01']
      _ = M.det := by simp [Matrix.det_fin_two]
      _ = 1 := h_det
  have h_M00 : M 0 0 = -1 := by
    have h : M 0 0 * (-2 - M 0 0) - 0 * M 1 0 = 1 := by
      calc M 0 0 * (-2 - M 0 0) - 0 * M 1 0 = M 0 0 * M 1 1 - 0 * M 1 0 := by rw [h11]
        _ = 1 := h_det2
    have h2 : - (M 0 0)^2 - 2 * M 0 0 - 1 = 0 := by
      calc - (M 0 0)^2 - 2 * M 0 0 - 1 = M 0 0 * (-2 - M 0 0) - 0 * M 1 0 - 1 := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    have h3 : - (M 0 0 + 1)^2 = 0 := by
      calc - (M 0 0 + 1)^2 = - (M 0 0)^2 - 2 * M 0 0 - 1 := by ring
        _ = 0 := h2
    have h4 : (M 0 0 + 1)^2 = 0 := by
      calc (M 0 0 + 1)^2 = - (- (M 0 0 + 1)^2) := by ring
        _ = - 0 := by rw [h3]
        _ = 0 := by ring
    have h5 : M 0 0 + 1 = 0 := sq_eq_zero_iff.mp h4
    calc M 0 0 = (M 0 0 + 1) - 1 := by ring
      _ = 0 - 1 := by rw [h5]
      _ = -1 := by ring
  have h_M11_val : M 1 1 = -1 := by
    calc M 1 1 = -2 - M 0 0 := h11
      _ = -2 - (-1) := by rw [h_M00]
      _ = -1 := by ring
  have h10 : M 1 0 ≠ 0 := by
    intro h_10_eq_0
    have h_eq : C = -1 := by
      apply Subtype.ext
      change M = -1
      ext i j
      match i, j with
      | 0, 0 => simp [h_M00]
      | 0, 1 => simp [h01']
      | 1, 0 => simp [h_10_eq_0]
      | 1, 1 => simp [h_M11_val]
    exact h_ne h_eq
  let P_val : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
  have hP_val : P_val = !![0, Complex.I; Complex.I, 0] := rfl
  have hP_det : P_val.det = 1 := by
    calc P_val.det = P_val 0 0 * P_val 1 1 - P_val 0 1 * P_val 1 0 := by
           simp only [Matrix.det_fin_two]
      _ = 0 * 0 - Complex.I * Complex.I := by rw [hP_val]; rfl
      _ = 1 := by
        rw [Complex.I_mul_I]
        ring
  let P : SpecialLinearGroup (Fin 2) ℂ := ⟨P_val, hP_det⟩
  use P, M 1 0
  have h_mul : M * P_val = P_val * !![(-1 : ℂ), M 1 0; 0, -1] := by
    rw [hP_val]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h01']
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h_M00]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h_M11_val]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h_unit : IsUnit P_val.det := by rw [hP_det]; exact isUnit_one
  calc (C.val : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
    _ = M * 1 := by rw [Matrix.mul_one]
    _ = M * (P_val * P_val⁻¹) := by rw [Matrix.mul_nonsing_inv P_val h_unit]
    _ = M * P_val * P_val⁻¹ := by rw [Matrix.mul_assoc]
    _ = P_val * !![(-1 : ℂ), M 1 0; 0, -1] * P_val⁻¹ := by rw [h_mul]

lemma exists_jordan_form_of_trace_neg_two (C : SpecialLinearGroup (Fin 2) ℂ)
    (h_tr : (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) (h_ne : C ≠ -1) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ),
      (C.val : Matrix (Fin 2) (Fin 2) ℂ) = P.val * !![(-1 : ℂ), c; 0, -1] * P.val⁻¹ := by
  by_cases h01 : (C.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
  · exact jordan_form_case2 C h_tr h_ne h01
  · exact jordan_form_case1 C h_tr h_ne h01

lemma Lambda_mulVec (A B : SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → ℂ) :
    spinorPhi (A, B) • v = spinorPhi_matrix A B *ᵥ v := rfl

lemma vec_to_spinor_im (w : Fin 4 → ℂ) :
    vec_to_spinor (fun k => ((w k).im : ℂ)) =
      (-I / 2 : ℂ) • (vec_to_spinor w - (vec_to_spinor w)ᴴ) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals {
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Complex.ext_iff]
    try constructor
    all_goals ring
  }

lemma vec_to_spinor_re (w : Fin 4 → ℂ) :
    vec_to_spinor (fun k => ((w k).re : ℂ)) =
      (1 / 2 : ℂ) • (vec_to_spinor w + (vec_to_spinor w)ᴴ) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals {
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Complex.ext_iff]
    constructor
    all_goals ring
  }

lemma vec_to_spinor_to_vec (M : Matrix (Fin 2) (Fin 2) ℂ) :
    vec_to_spinor (spinor_to_vec M) = M := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [vec_to_spinor, spinor_to_vec, sigma_0, sigma_1, sigma_2, sigma_3]; ring
  · dsimp [vec_to_spinor, spinor_to_vec, sigma_0, sigma_1, sigma_2, sigma_3]
    have h2 : I ^ 2 = -1 := Complex.I_sq
    calc
      _ = M 0 1 * (1 / 2) + M 0 1 * (I ^ 2) * (-1 / 2) +
            M 1 0 * (1 / 2) + M 1 0 * (I ^ 2) * (1 / 2) := by ring
      _ = M 0 1 * (1 / 2) + M 0 1 * (-1) * (-1 / 2) +
            M 1 0 * (1 / 2) + M 1 0 * (-1) * (1 / 2) := by rw [h2]
      _ = M 0 1 := by ring
  · dsimp [vec_to_spinor, spinor_to_vec, sigma_0, sigma_1, sigma_2, sigma_3]
    have h2 : I ^ 2 = -1 := Complex.I_sq
    calc
      _ = M 0 1 * (1 / 2) + M 0 1 * (I ^ 2) * (1 / 2) +
            M 1 0 * (1 / 2) + M 1 0 * (I ^ 2) * (-1 / 2) := by ring
      _ = M 0 1 * (1 / 2) + M 0 1 * (-1) * (1 / 2) +
            M 1 0 * (1 / 2) + M 1 0 * (-1) * (-1 / 2) := by rw [h2]
      _ = M 1 0 := by ring
  · simp [vec_to_spinor, spinor_to_vec, sigma_0, sigma_1, sigma_2, sigma_3]; ring

lemma spinor_action_im (A B : SpecialLinearGroup (Fin 2) ℂ) (w : Fin 4 → ℂ) :
    vec_to_spinor (fun k => (((spinorPhi_matrix A B *ᵥ w) k).im : ℂ)) =
    (-I / 2 : ℂ) • (A.val * vec_to_spinor w * B.valᵀ - (A.val * vec_to_spinor w * B.valᵀ)ᴴ) := by
  rw [vec_to_spinor_im]
  have h_action : vec_to_spinor (spinorPhi_matrix A B *ᵥ w) = A.val * vec_to_spinor w * B.valᵀ := by
    rw [spinorPhi_matrix_mulVec A B w]
    simp [spinor_action, vec_to_spinor_right_inv]
  rw [h_action]

lemma sl2c_conj_eq_conjTranspose_transpose (B : SpecialLinearGroup (Fin 2) ℂ) :
    (sl2c_conj B).val = B.valᵀᴴ := by
  ext i j
  simp [sl2c_conj, Matrix.conjTranspose_apply, Matrix.map_apply]

lemma C_val_X (A B : SpecialLinearGroup (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * (sl2c_conj B)⁻¹).val * ((sl2c_conj B).val * V * B.valᵀ) = A.val * V * B.valᵀ := by
  have h1 : (A * (sl2c_conj B)⁻¹).val = A.val * ((sl2c_conj B)⁻¹).val := rfl
  rw [h1]
  have h_inv : ((sl2c_conj B)⁻¹).val * (sl2c_conj B).val = 1 := by
    have h2 : ((sl2c_conj B)⁻¹ * (sl2c_conj B)).val = 1 := by rw [inv_mul_cancel] ; rfl
    exact h2
  calc A.val * ((sl2c_conj B)⁻¹).val * ((sl2c_conj B).val * V * B.valᵀ)
    _ = A.val * (((sl2c_conj B)⁻¹).val * (sl2c_conj B).val) * V * B.valᵀ := by
          simp only [Matrix.mul_assoc]
    _ = A.val * 1 * V * B.valᵀ := by rw [h_inv]
    _ = A.val * V * B.valᵀ := by simp only [Matrix.mul_one]

lemma X_C_val_H (A B : SpecialLinearGroup (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    ((sl2c_conj B).val * V * B.valᵀ) * (A * (sl2c_conj B)⁻¹).valᴴ =
      (sl2c_conj B).val * V * A.valᴴ := by
  have h1 : (A * (sl2c_conj B)⁻¹).val = A.val * ((sl2c_conj B)⁻¹).val := rfl
  rw [h1, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  have h_inv : B.valᵀ * ((sl2c_conj B)⁻¹).valᴴ = 1 := by
    have h2 : ((sl2c_conj B)⁻¹).val = (B⁻¹).valᵀᴴ := by
      have h_map_inv : (sl2c_conj B)⁻¹.val = (sl2c_conj (B⁻¹)).val :=
        congrArg Subtype.val (sl2c_conj_inv B).symm
      rw [h_map_inv, sl2c_conj_eq_conjTranspose_transpose (B⁻¹)]
    rw [h2]
    have h3 : ((B⁻¹).valᵀᴴ)ᴴ = (B⁻¹).valᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [h3]
    have h4 : (B⁻¹.val * B.val)ᵀ = B.valᵀ * (B⁻¹).valᵀ := Matrix.transpose_mul _ _
    rw [← h4]
    have h5 : B⁻¹.val * B.val = 1 := by
      have h6 : (B⁻¹ * B).val = 1 := by rw [inv_mul_cancel] ; rfl
      exact h6
    rw [h5]
    exact Matrix.transpose_one
  have h_rw : B.valᵀ * (((sl2c_conj B)⁻¹).valᴴ * A.valᴴ) = A.valᴴ := by
    rw [← Matrix.mul_assoc]
    have h_inv' : (↑B)ᵀ * (↑(sl2c_conj B)⁻¹)ᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := h_inv
    rw [h_inv']
    rw [Matrix.one_mul]
  rw [h_rw]

lemma tube_preserver_posdef_spinor_exists (n : ℕ) (hn : 2 ≤ n)
    (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (hΛ : Λ • z ∈ forward_tube_n n)
    (C A B : SpecialLinearGroup (Fin 2) ℂ) (hΛ_eq : spinorPhi (A, B) = Λ)
    (hC_eq : C = A * (sl2c_conj B)⁻¹) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.IsHermitian ∧
      ( (-I / 2 : ℂ) • (C.val * Y - Y * C.valᴴ) +
        (1/2 : ℂ) • (C.val * X + X * C.valᴴ) ).PosDef := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hi : (⟨0, h0⟩ : Fin n).val + 1 < n := by omega
  let w := - (z ⟨0, h0⟩ - z ⟨1, h1⟩)
  have h_w_pos : (fun k => (w k).im) ∈ forward_light_cone := hz ⟨0, h0⟩ hi
  let U := vec_to_spinor (fun k => ((w k).re : ℂ))
  let V := vec_to_spinor (fun k => ((w k).im : ℂ))
  have h_V_posDef : V.PosDef := posDef_vec_to_spinor (fun k => (w k).im) h_w_pos
  let X := (sl2c_conj B).val * V * B.valᵀ
  let Y := (sl2c_conj B).val * U * B.valᵀ
  use X, Y
  have hX_pos : X.PosDef := by
    dsimp [X]
    have h_conj_transpose : B.valᵀ = ((sl2c_conj B).val)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, sl2c_conj, Matrix.map_apply]
    rw [h_conj_transpose]
    apply posdef_congruence
    · have h_det : (sl2c_conj B).val.det = 1 := (sl2c_conj B).property
      rw [h_det]
      norm_num
    · exact h_V_posDef
  have hY_herm : Y.IsHermitian := by
    dsimp [Y]
    rw [sl2c_conj_eq_conjTranspose_transpose B]
    have h_transpose_conj : B.valᵀ = (B.valᵀᴴ)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [h_transpose_conj]
    have hU : U.IsHermitian := by
      dsimp [U]
      ext i j
      fin_cases i <;> fin_cases j
      all_goals {
        simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.conjTranspose_apply]
      }
    exact Matrix.isHermitian_conjTranspose_mul_mul _ hU
  have h_eval : ( (-I / 2 : ℂ) • (C.val * Y - Y * C.valᴴ) +
      (1/2 : ℂ) • (C.val * X + X * C.valᴴ) ).PosDef := by
    have h_CY : C.val * Y = A.val * U * B.valᵀ := by
      dsimp [Y]
      rw [hC_eq]
      exact C_val_X A B U
    have h_CX : C.val * X = A.val * V * B.valᵀ := by
      dsimp [X]
      rw [hC_eq]
      exact C_val_X A B V
    have h_YCH : Y * C.valᴴ = (sl2c_conj B).val * U * A.valᴴ := by
      dsimp [Y]
      rw [hC_eq]
      exact X_C_val_H A B U
    have h_XCH : X * C.valᴴ = (sl2c_conj B).val * V * A.valᴴ := by
      dsimp [X]
      rw [hC_eq]
      exact X_C_val_H A B V
    have h_U_herm : Uᴴ = U := by
      dsimp [U]
      ext i j
      fin_cases i <;> fin_cases j
      all_goals {
        simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.conjTranspose_apply]
      }
    have h_V_herm : Vᴴ = V := by
      dsimp [V]
      ext i j
      fin_cases i <;> fin_cases j
      all_goals {
        simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.conjTranspose_apply]
      }
    have h_w_split : vec_to_spinor w = U + I • V := by
      dsimp [U, V]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3,
          Matrix.add_apply, Matrix.smul_apply, Complex.ext_iff]
      · ring
      · ring
    have h_YCH_eq : Y * C.valᴴ = (C.val * Y)ᴴ := by
      rw [h_YCH, h_CY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      have h_conj_B : (sl2c_conj B).val = B.valᵀᴴ := sl2c_conj_eq_conjTranspose_transpose B
      rw [h_conj_B, h_U_herm]
      simp [Matrix.mul_assoc]
    have h_XCH_eq : X * C.valᴴ = (C.val * X)ᴴ := by
      rw [h_XCH, h_CX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      have h_conj_B : (sl2c_conj B).val = B.valᵀᴴ := sl2c_conj_eq_conjTranspose_transpose B
      rw [h_conj_B, h_V_herm]
      simp [Matrix.mul_assoc]
    have h_alg : (-I / 2 : ℂ) • (C.val * Y - Y * C.valᴴ) +
        (1/2 : ℂ) • (C.val * X + X * C.valᴴ) =
        (-I / 2 : ℂ) • (A.val * vec_to_spinor w * B.valᵀ -
          (A.val * vec_to_spinor w * B.valᵀ)ᴴ) := by
      rw [h_YCH_eq, h_XCH_eq]
      rw [h_CY, h_CX]
      rw [h_w_split]
      have h_expand :
        A.val * (U + I • V) * B.valᵀ = A.val * U * B.valᵀ + I • (A.val * V * B.valᵀ) := by
        ext i j
        simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [h_expand]
      have h_conj_expand :
        (A.val * U * B.valᵀ + I • (A.val * V * B.valᵀ))ᴴ =
          (A.val * U * B.valᵀ)ᴴ - I • (A.val * V * B.valᵀ)ᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
        ext i j
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.conj_I]
        ring
      rw [h_conj_expand]
      have h_alg_step (x1 x2 y1 y2 : ℂ) :
          (-I / 2) * (x1 - x2) + (2⁻¹ * y1 + 2⁻¹ * y2) =
            (-I / 2) * (x1 + I * y1 - (x2 - I * y2)) := by
        calc
          (-I / 2) * (x1 - x2) + (2⁻¹ * y1 + 2⁻¹ * y2) =
            (-I / 2) * (x1 - x2) + (- (I * I) / 2) * (y1 + y2) := by rw [Complex.I_mul_I]; ring
          _ = (-I / 2) * (x1 + I * y1 - (x2 - I * y2)) := by ring
      ext i j
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, h_alg_step]
    rw [h_alg]
    have hw_im : vec_to_spinor (fun k => ((Λ • w) k).im) =
      (-I / 2 : ℂ) • (A.val * vec_to_spinor w * B.valᵀ - (A.val * vec_to_spinor w * B.valᵀ)ᴴ) := by
      rw [← hΛ_eq]
      exact spinor_action_im A B w
    rw [← hw_im]
    have h_Lambda_w : Λ • w = - ((Λ • z) ⟨0, h0⟩ - (Λ • z) ⟨1, h1⟩) := by
      have hw : w = z ⟨1, h1⟩ - z ⟨0, h0⟩ := by
        ext
        change (-(z ⟨0, h0⟩ - z ⟨1, h1⟩)) _ = _
        simp
      have h2 : spinorPhi_matrix A B *ᵥ (z ⟨1, h1⟩ - z ⟨0, h0⟩) =
          spinorPhi_matrix A B *ᵥ (z ⟨1, h1⟩) - spinorPhi_matrix A B *ᵥ (z ⟨0, h0⟩) :=
        Matrix.mulVec_sub (spinorPhi_matrix A B) (z ⟨1, h1⟩) (z ⟨0, h0⟩)
      ext k
      rw [← hΛ_eq, hw, Lambda_mulVec, h2]
      simp [Lambda_mulVec, Pi.sub_apply, Pi.neg_apply]
    have hw_tube : (fun k => ((Λ • w) k).im) ∈ forward_light_cone := by
      rw [h_Lambda_w]
      exact hΛ ⟨0, h0⟩ hi
    exact posDef_vec_to_spinor _ hw_tube
  exact ⟨hX_pos, hY_herm, h_eval⟩

lemma tube_preserver_trace_neq_neg_two (n : ℕ) (hn : 2 ≤ n) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (hΛ : Λ • z ∈ forward_tube_n n)
    (C : SpecialLinearGroup (Fin 2) ℂ) (hC : ∃ (A B : SpecialLinearGroup (Fin 2) ℂ),
      spinorPhi (A, B) = Λ ∧ C = A * (sl2c_conj B)⁻¹) :
    (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ -2 ∨ C = -1 := by
  by_cases h_trace : (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace = -2
  · right
    by_contra hC_ne
    have h_similar : ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ),
      (C.val : Matrix (Fin 2) (Fin 2) ℂ) = P.val * !![(-1 : ℂ), c; 0, -1] * (P.val)⁻¹ :=
      exists_jordan_form_of_trace_neg_two C h_trace hC_ne
    rcases h_similar with ⟨P, c, hC_sim⟩
    rcases hC with ⟨A, B, hΛ_eq, hC_eq⟩
    have hXY_exists : ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.IsHermitian ∧
      ( (-I / 2 : ℂ) • (C.val * Y - Y * C.valᴴ) + (1/2 : ℂ) • (C.val * X + X * C.valᴴ) ).PosDef :=
      tube_preserver_posdef_spinor_exists n hn Λ z hz hΛ C A B hΛ_eq hC_eq
    rcases hXY_exists with ⟨X, Y, hX_pos, hY_herm, hCXY_pos⟩
    have h_contra := no_tube_preserver_trace_neg_two_proof C.val X Y hX_pos hY_herm c P hC_sim
    exact h_contra hCXY_pos
  · left; exact h_trace

lemma sl2c_exists_principal_sq_diag (P_c : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (ha : a ≠ 0) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      P * P = P_c * diag_matrix a ha * P_c⁻¹ ∧
      0 ≤ (P.val : Matrix (Fin 2) (Fin 2) ℂ).trace.re ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  have h_sqrt : ∃ b : ℂ, b * b = a := by
    have := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
    rcases this with ⟨b, hb⟩
    use b
    have hb2 : b * b = b ^ 2 := by ring
    rw [hb2]
    exact hb
  rcases h_sqrt with ⟨b, hb⟩
  have hb_ne : b ≠ 0 := by intro h; rw [h, mul_zero] at hb; exact ha hb.symm
  by_cases h_re : 0 ≤ (b + b⁻¹).re
  · let P_diag : SpecialLinearGroup (Fin 2) ℂ := diag_matrix b hb_ne
    use P_c * P_diag * P_c⁻¹
    use P_c.val * Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val
    constructor
    · calc
        (P_c * P_diag * P_c⁻¹) * (P_c * P_diag * P_c⁻¹)
          = P_c * (P_diag * P_diag) * P_c⁻¹ := by group
        _ = P_c * (diag_matrix (b * b) (mul_ne_zero hb_ne hb_ne)) * P_c⁻¹ := by
              rw [diag_matrix_sq b hb_ne]
        _ = P_c * (diag_matrix a ha) * P_c⁻¹ := by
              have h_b_sq : b * b = a := hb
              have h_eq : diag_matrix (b * b) (mul_ne_zero hb_ne hb_ne) = diag_matrix a ha := by
                ext i j; dsimp [diag_matrix]; rw [h_b_sq]
              rw [h_eq]
    · constructor
      · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
        have h_trace_conj : (P_c * P_diag * P_c⁻¹).val.trace = P_diag.val.trace := by
          change (P_c.val * P_diag.val * (P_c⁻¹).val).trace = P_diag.val.trace
          calc (P_c.val * P_diag.val * (P_c⁻¹).val).trace
             = (P_c.val * (P_diag.val * (P_c⁻¹).val)).trace := by rw [Matrix.mul_assoc]
           _ = ((P_diag.val * (P_c⁻¹).val) * P_c.val).trace := Matrix.trace_mul_comm _ _
           _ = (P_diag.val * ((P_c⁻¹).val * P_c.val)).trace := by rw [Matrix.mul_assoc]
           _ = P_diag.val.trace := by rw [P_c_inv_mul, Matrix.mul_one]
        rw [h_trace_conj]
        have h_tr : P_diag.val.trace = b + b⁻¹ := by
          change (diag_matrix b hb_ne).val.trace = b + b⁻¹
          simp [diag_matrix]
        rw [h_tr]
        exact h_re
      · constructor
        · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
          have P_c_mul_inv : P_c.val * (P_c⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P_c)
          have h_conj := exp_conj_matrix P_c.val
            (Matrix.diagonal ![Complex.log b, -Complex.log b]) (P_c⁻¹).val P_c_mul_inv P_c_inv_mul
          rw [h_conj]
          have h_exp_neg : cexp (-Complex.log b) = b⁻¹ := by
            rw [Complex.exp_neg, Complex.exp_log hb_ne]
          have h_exp_diag :
              NormedSpace.exp (Matrix.diagonal ![Complex.log b, -Complex.log b]) =
                Matrix.diagonal ![b, b⁻¹] := by
            rw [MatrixAnalysis.exp_diagonal]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.diagonal, Matrix.of_apply, ← Complex.exp_eq_exp_ℂ,
                Complex.exp_log hb_ne, h_exp_neg]
          rw [h_exp_diag]
          ext i j
          dsimp [P_diag, diag_matrix]
          rfl
        · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
          have h_trace_conj :
              (P_c.val * Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val).trace =
                (Matrix.diagonal ![Complex.log b, -Complex.log b]).trace := by
            calc (P_c.val * Matrix.diagonal ![Complex.log b, -Complex.log b] * (P_c⁻¹).val).trace
               = (P_c.val * (Matrix.diagonal ![Complex.log b, -Complex.log b] *
               (P_c⁻¹).val)).trace := by rw [Matrix.mul_assoc]
             _ = ((Matrix.diagonal ![Complex.log b, -Complex.log b] *
                    (P_c⁻¹).val) * P_c.val).trace := Matrix.trace_mul_comm _ _
             _ = (Matrix.diagonal ![Complex.log b, -Complex.log b] *
               ((P_c⁻¹).val * P_c.val)).trace := by rw [Matrix.mul_assoc]
             _ = (Matrix.diagonal ![Complex.log b, -Complex.log b]).trace := by
                    rw [P_c_inv_mul, Matrix.mul_one]
          rw [h_trace_conj]
          simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  · let P_diag : SpecialLinearGroup (Fin 2) ℂ := diag_matrix (-b) (neg_ne_zero.mpr hb_ne)
    use P_c * P_diag * P_c⁻¹
    use P_c.val * Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)] * (P_c⁻¹).val
    constructor
    · calc
        (P_c * P_diag * P_c⁻¹) * (P_c * P_diag * P_c⁻¹)
          = P_c * (P_diag * P_diag) * P_c⁻¹ := by group
        _ = P_c * (diag_matrix ((-b) * (-b))
              (mul_ne_zero (neg_ne_zero.mpr hb_ne) (neg_ne_zero.mpr hb_ne))) * P_c⁻¹ := by
              rw [diag_matrix_sq (-b) (neg_ne_zero.mpr hb_ne)]
        _ = P_c * (diag_matrix a ha) * P_c⁻¹ := by
              have h_b_sq : (-b) * (-b) = a := by
                rw [show (-b) * (-b) = b * b by ring]
                exact hb
              have h_eq : diag_matrix ((-b) * (-b))
                  (mul_ne_zero (neg_ne_zero.mpr hb_ne) (neg_ne_zero.mpr hb_ne)) =
                    diag_matrix a ha := by
                ext i j; dsimp [diag_matrix]; rw [h_b_sq]
              rw [h_eq]
    · constructor
      · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
        have h_trace_conj : (P_c * P_diag * P_c⁻¹).val.trace = P_diag.val.trace := by
          change (P_c.val * P_diag.val * (P_c⁻¹).val).trace = P_diag.val.trace
          calc (P_c.val * P_diag.val * (P_c⁻¹).val).trace
             = (P_c.val * (P_diag.val * (P_c⁻¹).val)).trace := by rw [Matrix.mul_assoc]
           _ = ((P_diag.val * (P_c⁻¹).val) * P_c.val).trace := Matrix.trace_mul_comm _ _
           _ = (P_diag.val * ((P_c⁻¹).val * P_c.val)).trace := by rw [Matrix.mul_assoc]
           _ = P_diag.val.trace := by rw [P_c_inv_mul, Matrix.mul_one]
        rw [h_trace_conj]
        have h_tr : P_diag.val.trace = - (b + b⁻¹) := by
          change (diag_matrix (-b) (neg_ne_zero.mpr hb_ne)).val.trace = - (b + b⁻¹)
          have h_inv : (-b)⁻¹ = -b⁻¹ := inv_neg
          simp [diag_matrix, h_inv]
          ring
        rw [h_tr]
        have h_neg_re : (- (b + b⁻¹)).re = - (b + b⁻¹).re := Complex.neg_re (b + b⁻¹)
        rw [h_neg_re]
        linarith
      · constructor
        · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
          have P_c_mul_inv : P_c.val * (P_c⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P_c)
          have h_conj := exp_conj_matrix P_c.val
            (Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)]) (P_c⁻¹).val
            P_c_mul_inv P_c_inv_mul
          rw [h_conj]
          have hb_neg_ne : -b ≠ 0 := neg_ne_zero.mpr hb_ne
          have h_exp_neg : cexp (-Complex.log (-b)) = (-b)⁻¹ := by
            rw [Complex.exp_neg, Complex.exp_log hb_neg_ne]
          have h_exp_diag :
              NormedSpace.exp (Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)]) =
                Matrix.diagonal ![-b, (-b)⁻¹] := by
            rw [MatrixAnalysis.exp_diagonal]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.diagonal, Matrix.of_apply, ← Complex.exp_eq_exp_ℂ,
                Complex.exp_log hb_neg_ne, h_exp_neg]
          rw [h_exp_diag]
          ext i j
          dsimp [P_diag, diag_matrix]
          rfl
        · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
          have h_trace_conj :
              (P_c.val * Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)] *
                (P_c⁻¹).val).trace =
                (Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)]).trace := by
            calc (P_c.val * Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)] *
                  (P_c⁻¹).val).trace
               = (P_c.val * (Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)] *
                   (P_c⁻¹).val)).trace := by rw [Matrix.mul_assoc]
             _ = ((Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)] *
                   (P_c⁻¹).val) * P_c.val).trace := Matrix.trace_mul_comm _ _
             _ = (Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)] *
                   ((P_c⁻¹).val * P_c.val)).trace := by rw [Matrix.mul_assoc]
             _ = (Matrix.diagonal ![Complex.log (-b), -Complex.log (-b)]).trace := by
                   rw [P_c_inv_mul, Matrix.mul_one]
          rw [h_trace_conj]
          simp [Matrix.trace_diagonal, Fin.sum_univ_two]


end Geometry.PolarDecomposition
