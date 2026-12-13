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
import Math.Lorentz.Polar.PrincipalSquareRoot

namespace Geometry.PolarDecomposition
open Complex Matrix Geometry Geometry.SpinorTopology Geometry.RealGivens Geometry.MatrixAnalysis
open scoped Matrix ComplexOrder

lemma sl2c_exists_principal_sq_jor1 (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      P * P = P_c * jordan_matrix c * P_c⁻¹ ∧
      0 ≤ (P.val : Matrix (Fin 2) (Fin 2) ℂ).trace.re ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  let P_jor : SpecialLinearGroup (Fin 2) ℂ := jordan_matrix (c / 2)
  use P_c * P_jor * P_c⁻¹
  use P_c.val * Matrix.of ![![0, c / 2], ![0, 0]] * (P_c⁻¹).val
  constructor
  · calc (P_c * P_jor * P_c⁻¹) * (P_c * P_jor * P_c⁻¹)
        = P_c * (P_jor * P_jor) * P_c⁻¹ := by group
      _ = P_c * (jordan_matrix (c / 2 + c / 2)) * P_c⁻¹ := by rw [jordan_matrix_sq (c / 2)]
      _ = P_c * (jordan_matrix c) * P_c⁻¹ := by
            have h_eq : c / 2 + c / 2 = c := by ring
            rw [h_eq]
  · constructor
    · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
      have h_trace_conj : (P_c * P_jor * P_c⁻¹).val.trace = P_jor.val.trace := by
        change (P_c.val * P_jor.val * (P_c⁻¹).val).trace = P_jor.val.trace
        calc (P_c.val * P_jor.val * (P_c⁻¹).val).trace
           = (P_c.val * (P_jor.val * (P_c⁻¹).val)).trace := by rw [Matrix.mul_assoc]
         _ = ((P_jor.val * (P_c⁻¹).val) * P_c.val).trace := Matrix.trace_mul_comm _ _
         _ = (P_jor.val * ((P_c⁻¹).val * P_c.val)).trace := by rw [Matrix.mul_assoc]
         _ = P_jor.val.trace := by rw [P_c_inv_mul, Matrix.mul_one]
      rw [h_trace_conj]
      have h_tr : P_jor.val.trace = 2 := by
        change (jordan_matrix (c / 2)).val.trace = 2
        simp [jordan_matrix, J_mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      rw [h_tr]
      norm_num
    · constructor
      · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
        have P_c_mul_inv : P_c.val * (P_c⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P_c)
        have h_conj := exp_conj_matrix P_c.val (Matrix.of ![![0, c / 2], ![0, 0]])
          (P_c⁻¹).val P_c_mul_inv P_c_inv_mul
        rw [h_conj]
        have h_nilp : (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) ^ 3 = 0 := by
          rw [pow_succ, pow_succ, pow_one]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.zero_apply]
        have h_exp_jor :
            NormedSpace.exp (Matrix.of ![![0, c / 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) =
              jordan_matrix (c / 2) := by
          rw [exp_of_nilpotent3 _ h_nilp]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [pow_two, jordan_matrix, J_mat, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [h_exp_jor]
        ext i j
        dsimp [P_jor, jordan_matrix]
      · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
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
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma sl2c_exists_principal_sq_of_trace (C : SpecialLinearGroup (Fin 2) ℂ)
    (h_tr : (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ -2 ∨ C = -1) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      P * P = C ∧
      0 ≤ (P.val : Matrix (Fin 2) (Fin 2) ℂ).trace.re ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  by_cases h_C : C = -1
  · have h_principal := sl2c_exists_principal_sq_diag 1 (-1) (by norm_num)
    rcases h_principal with ⟨P, H, h_sq, h_re, h_exp, h_tr2⟩
    use P, H
    constructor
    · calc P * P = 1 * diag_matrix (-1) (by norm_num) * 1⁻¹ := h_sq
        _ = diag_matrix (-1) (by norm_num) := by group
        _ = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diag_matrix, Matrix.one_fin_two]
        _ = C := h_C.symm
    · exact ⟨h_re, h_exp, h_tr2⟩
  · have h_class := sl2c_classification C
    rcases h_class with ⟨P_c, a, ha, h_diag⟩ | ⟨P_c, ε, hε, c, h_jor⟩
    · have h_principal := sl2c_exists_principal_sq_diag P_c a ha
      rcases h_principal with ⟨P, H, h_sq, h_re, h_exp, h_tr2⟩
      use P, H
      constructor
      · rw [h_sq, h_diag]
      · exact ⟨h_re, h_exp, h_tr2⟩
    · have hε_copy := hε
      rcases hε_copy with h1 | h_1
      · have h_jor_case := sl2c_exists_principal_sq_jor1 P_c c
        rcases h_jor_case with ⟨P, H, h_sq, h_re, h_exp, h_tr2⟩
        use P, H
        constructor
        · calc P * P = P_c * jordan_matrix c * P_c⁻¹ := h_sq
            _ = P_c * (diag_matrix 1 (by norm_num) * jordan_matrix c) * P_c⁻¹ := by
              have h_one : diag_matrix 1 (by norm_num) = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;> simp [diag_matrix]
              rw [h_one, one_mul]
            _ = C := by
              have h_diag_eq : diag_matrix ε (by rcases hε with h | h <;> simp [h]) =
                  diag_matrix 1 (by norm_num) := by
                ext i j; dsimp [diag_matrix]; rw [h1]
              have h_jor2 : C = P_c * (diag_matrix 1 (by norm_num) * jordan_matrix c) * P_c⁻¹ := by
                calc C = P_c * (diag_matrix ε (by rcases hε with h | h <;> simp [h]) *
                         jordan_matrix c) * P_c⁻¹ := h_jor
                   _ = P_c * (diag_matrix 1 (by norm_num) * jordan_matrix c) * P_c⁻¹ := by
                         rw [h_diag_eq]
              exact h_jor2.symm
        · exact ⟨h_re, h_exp, h_tr2⟩
      · have P_c_inv_mul : (P_c⁻¹).val * P_c.val = 1 := congrArg Subtype.val (inv_mul_cancel P_c)
        have h_trace_C : (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
          have h_diag_eq : diag_matrix ε (by rcases hε with h | h <;> simp [h]) =
              diag_matrix (-1) (by norm_num) := by
            ext i j; dsimp [diag_matrix]; rw [h_1]
          have h_jor2 : C = P_c * (diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹ := by
            calc C = P_c * (diag_matrix ε (by rcases hε with h | h <;> simp [h]) *
                     jordan_matrix c) * P_c⁻¹ := h_jor
               _ = P_c * (diag_matrix (-1) (by norm_num) * jordan_matrix c) * P_c⁻¹ := by
                     rw [h_diag_eq]
          calc (C.val : Matrix (Fin 2) (Fin 2) ℂ).trace
             = (P_c.val * (diag_matrix (-1) (by norm_num) * jordan_matrix c).val *
                 (P_c⁻¹).val).trace := congrArg Matrix.trace (congrArg Subtype.val h_jor2)
           _ = (P_c.val * ((diag_matrix (-1) (by norm_num) * jordan_matrix c).val *
                 (P_c⁻¹).val)).trace := by rw [Matrix.mul_assoc]
           _ = ((diag_matrix (-1) (by norm_num) * jordan_matrix c).val *
                 (P_c⁻¹).val * P_c.val).trace := Matrix.trace_mul_comm _ _
           _ = ((diag_matrix (-1) (by norm_num) * jordan_matrix c).val *
                 ((P_c⁻¹).val * P_c.val)).trace := by rw [Matrix.mul_assoc]
           _ = ((diag_matrix (-1) (by norm_num) * jordan_matrix c).val :
                 Matrix (Fin 2) (Fin 2) ℂ).trace := by rw [P_c_inv_mul, Matrix.mul_one]
           _ = -2 := by
                 simp [diag_matrix, jordan_matrix, J_mat, Matrix.trace, Matrix.diag,
                   Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
                   Matrix.cons_val_zero, Matrix.cons_val_one,]; ring
        rcases h_tr with h_tr1 | h_tr2
        · exfalso; exact h_tr1 h_trace_C
        · exfalso; exact h_C h_tr2

lemma sl2c_exists_principal_sq_of_tube_preserver (n : ℕ) (hn : 2 ≤ n)
    (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (hΛ : Λ • z ∈ forward_tube_n n)
    (C : SpecialLinearGroup (Fin 2) ℂ)
    (hC : ∃ (A B : SpecialLinearGroup (Fin 2) ℂ), spinorPhi (A, B) = Λ ∧ C = A * (sl2c_conj B)⁻¹) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      P * P = C ∧
      0 ≤ (P.val : Matrix (Fin 2) (Fin 2) ℂ).trace.re ∧
      P.val = NormedSpace.exp H ∧
      H.trace = 0 := by
  have h_tr := tube_preserver_trace_neq_neg_two n hn Λ z hz hΛ C hC
  exact sl2c_exists_principal_sq_of_trace C h_tr

lemma spinorPhi_boost_is_exp_iM (P : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ M : RealLorentzLieAlgebra, spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M := by
  have h_S := spinorPhi_S_matrix_to_M P
  rcases h_S with ⟨M', hM', h_exp⟩
  let M_val : Matrix (Fin 4) (Fin 4) ℝ := 2 • M'
  have hM_val_mem : M_valᵀ * minkowskiMetricReal + minkowskiMetricReal * M_val = 0 := by
    change (2 • M')ᵀ * minkowskiMetricReal + minkowskiMetricReal * (2 • M') = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_add]
    rw [hM']
    exact smul_zero 2
  let M : RealLorentzLieAlgebra := ⟨M_val, hM_val_mem⟩
  use M
  ext i j
  have h_exp_eq :
      (exp_iM M).val.val = NormedSpace.exp (Complex.I • real_matrix_to_complex M_val) := rfl
  rw [h_exp_eq]
  have h_M_val : real_matrix_to_complex M_val = 2 • real_matrix_to_complex M' := by
    ext a b
    dsimp [M_val, real_matrix_to_complex]
    push_cast
    rfl
  rw [h_M_val]
  have h_smul_assoc : Complex.I • (2 • real_matrix_to_complex M') =
      ((2 * Complex.I) : ℂ) • real_matrix_to_complex M' := by
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h_smul_assoc]
  have h_M'_map : real_matrix_to_complex M' = Matrix.map M' (fun x => (x : ℂ)) := rfl
  rw [h_M'_map]
  exact congrFun (congrFun h_exp i) j

lemma sl2c_00_bound (a b c d : ℂ) (h : a * d - b * c = 1) :
    1 ≤ ((a * star a + b * star b + c * star c + d * star d) / 2).re := by
  have h_1 : 1 = (a * d - b * c).re := by rw [h]; rfl
  have h_2 : (a * d - b * c).re = a.re * d.re - a.im * d.im - (b.re * c.re - b.im * c.im) := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [h_2] at h_1
  have h_4 : 0 ≤ (a.re - d.re) ^ 2 := sq_nonneg (a.re - d.re)
  have h_5 : 0 ≤ (a.im + d.im) ^ 2 := sq_nonneg (a.im + d.im)
  have h_6 : 0 ≤ (b.re + c.re) ^ 2 := sq_nonneg (b.re + c.re)
  have h_7 : 0 ≤ (b.im - c.im) ^ 2 := sq_nonneg (b.im - c.im)
  have h_re : ((a * star a + b * star b + c * star c + d * star d) / 2).re =
    (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 +
     c.re ^ 2 + c.im ^ 2 + d.re ^ 2 + d.im ^ 2) / 2 := by
    simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h_re]
  nlinarith

lemma spinorPhi_is_proper_orthochronous (U : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (R : ProperOrthochronousLorentzGroup),
      real_to_complex_lorentz R = spinorPhi (U, sl2c_conj U) := by
  have h_real : Matrix.map (spinorPhi_matrix U (sl2c_conj U)) star =
      spinorPhi_matrix U (sl2c_conj U) := by
    have h := spinorPhi_conj U (sl2c_conj U)
    change Matrix.map (spinorPhi_matrix U (sl2c_conj U)) star =
      spinorPhi_matrix (sl2c_conj (sl2c_conj U)) (sl2c_conj U) at h
    rw [sl2c_conj_sl2c_conj] at h
    exact h
  have h_det : (spinorPhi_matrix U (sl2c_conj U)).det = 1 := by
    exact spinorPhi_matrix_det U (sl2c_conj U)
  have h_00 : 1 ≤ (spinorPhi_matrix U (sl2c_conj U) 0 0).re := by
    have h_00_apply : spinorPhi_matrix U (sl2c_conj U) 0 0 =
      (((U.val : Matrix (Fin 2) (Fin 2) ℂ) *
          vec_to_spinor (fun k ↦ if k = 0 then 1 else 0) * (sl2c_conj U).valᵀ) 0 0 +
       ((U.val : Matrix (Fin 2) (Fin 2) ℂ) *
          vec_to_spinor (fun k ↦ if k = 0 then 1 else 0) * (sl2c_conj U).valᵀ) 1 1) / 2 := by
      rw [spinorPhi_matrix_apply]
      dsimp [spinor_action]
    rw [h_00_apply]
    have h_vec : vec_to_spinor (fun k ↦ if k = 0 then (1:ℂ) else 0) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    rw [h_vec]
    have h_mul_one : (U.val : Matrix (Fin 2) (Fin 2) ℂ) * 1 = (U.val : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.mul_one _
    rw [h_mul_one]
    have h_det_U : U.val.det = 1 := U.property
    let a := U.val 0 0
    let b := U.val 0 1
    let c := U.val 1 0
    let d := U.val 1 1
    have h_det_eq : a * d - b * c = 1 := by
      change U.val 0 0 * U.val 1 1 - U.val 0 1 * U.val 1 0 = 1
      rw [←Matrix.det_fin_two]
      exact h_det_U
    have h_tr : (((U.val : Matrix (Fin 2) (Fin 2) ℂ) * (sl2c_conj U).valᵀ) 0 0 +
                 ((U.val : Matrix (Fin 2) (Fin 2) ℂ) * (sl2c_conj U).valᵀ) 1 1) =
                a * star a + b * star b + c * star c + d * star d := by
      dsimp [sl2c_conj, a, b, c, d]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      ring
    rw [h_tr]
    exact sl2c_00_bound a b c d h_det_eq
  let M_C := spinorPhi_matrix U (sl2c_conj U)
  let M_R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.map M_C Complex.re
  have h_M_C_eq : M_C = Matrix.map M_R (algebraMap ℝ ℂ) := by
    ext i j
    have h_star := congr_fun (congr_fun h_real i) j
    dsimp [M_C, M_R]
    apply Complex.ext
    · simp
    · simp
      have h_im : star (M_C i j) = M_C i j := h_star
      have : (star (M_C i j)).im = (M_C i j).im := congr_arg Complex.im h_im
      rw [Complex.star_def, Complex.conj_im] at this
      linarith
  have h_lorentz := spinorPhi_is_lorentz U (sl2c_conj U)
  have h_MR_lorentz : M_Rᵀ * minkowskiMetricReal * M_R = minkowskiMetricReal := by
    have h2 : Matrix.map minkowskiMetricReal (algebraMap ℝ ℂ) = minkowskiMetric := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [minkowskiMetric, minkowskiMetricReal, Matrix.map_apply]
    have h1 : Matrix.map (M_Rᵀ * minkowskiMetricReal * M_R) (algebraMap ℝ ℂ) =
        M_Cᵀ * minkowskiMetric * M_C := by
      have h_map1 : (M_Rᵀ * minkowskiMetricReal * M_R).map (algebraMap ℝ ℂ) =
        (M_Rᵀ * minkowskiMetricReal).map (algebraMap ℝ ℂ) * M_R.map (algebraMap ℝ ℂ) :=
          Matrix.map_mul
      have h_map2 : (M_Rᵀ * minkowskiMetricReal).map (algebraMap ℝ ℂ) =
        M_Rᵀ.map (algebraMap ℝ ℂ) * minkowskiMetricReal.map (algebraMap ℝ ℂ) := Matrix.map_mul
      rw [h_map1, h_map2]
      have h_map3 : M_Rᵀ.map (algebraMap ℝ ℂ) = (M_R.map (algebraMap ℝ ℂ))ᵀ := rfl
      rw [h_map3, ←h_M_C_eq, h2]
    have h3 : Matrix.map (M_Rᵀ * minkowskiMetricReal * M_R) (algebraMap ℝ ℂ) =
        Matrix.map minkowskiMetricReal (algebraMap ℝ ℂ) := by
      rw [h1, h_lorentz, ← h2]
    ext i j
    have h4 := congr_fun (congr_fun h3 i) j
    simp only [Matrix.map_apply] at h4
    exact Complex.ofReal_inj.mp h4
  have h_inv2 : (minkowskiMetricReal * M_Rᵀ * minkowskiMetricReal) * M_R = 1 := by
    calc (minkowskiMetricReal * M_Rᵀ * minkowskiMetricReal) * M_R
      _ = minkowskiMetricReal * (M_Rᵀ * minkowskiMetricReal * M_R) := by
            simp only [Matrix.mul_assoc]
      _ = minkowskiMetricReal * minkowskiMetricReal := by rw [h_MR_lorentz]
      _ = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [minkowskiMetricReal, Matrix.mul_apply, Fin.sum_univ_four]
  have h_inv : M_R * (minkowskiMetricReal * M_Rᵀ * minkowskiMetricReal) = 1 :=
    mul_eq_one_comm.mpr h_inv2
  let R_GL : Matrix.GeneralLinearGroup (Fin 4) ℝ := {
    val := M_R
    inv := minkowskiMetricReal * M_Rᵀ * minkowskiMetricReal
    val_inv := h_inv
    inv_val := h_inv2
  }
  have h_prop : R_GL ∈ ProperOrthochronousLorentzGroup := by
    have h_det_MC : RingHom.mapMatrix (algebraMap ℝ ℂ) M_R = M_C := h_M_C_eq.symm
    have h_det_map : (RingHom.mapMatrix (algebraMap ℝ ℂ) M_R).det = (algebraMap ℝ ℂ) M_R.det :=
      (RingHom.map_det (algebraMap ℝ ℂ) M_R).symm
    rw [h_det_MC, h_det] at h_det_map
    have h_det3 : M_R.det = 1 := Complex.ofReal_inj.mp h_det_map.symm
    have h_00_MC : (algebraMap ℝ ℂ) (M_R 0 0) = M_C 0 0 := by
      calc (algebraMap ℝ ℂ) (M_R 0 0)
        _ = (Matrix.map M_R (algebraMap ℝ ℂ)) 0 0 := by rfl
        _ = M_C 0 0 := by rw [h_M_C_eq]
    have h_00_R : M_R 0 0 = (M_C 0 0).re := by
      have h_re : ((algebraMap ℝ ℂ) (M_R 0 0)).re = (M_C 0 0).re := by rw [h_00_MC]
      exact h_re
    have h_00_pos : 0 < M_R 0 0 := by
      rw [h_00_R]
      linarith
    exact ⟨h_MR_lorentz, h_det3, h_00_pos⟩
  use ⟨R_GL, h_prop⟩
  apply Subtype.ext
  apply Units.ext
  change RingHom.mapMatrix (algebraMap ℝ ℂ) M_R = M_C
  exact h_M_C_eq.symm

lemma sscl_polar_decomp_of_tube_preserver (n : ℕ) (hn : 2 ≤ n)
    (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (hΛ : Λ • z ∈ forward_tube_n n) :
    ∃ (R : ProperOrthochronousLorentzGroup) (M : RealLorentzLieAlgebra)
      (P : SpecialLinearGroup (Fin 2) ℂ),
      0 ≤ (P.val : Matrix (Fin 2) (Fin 2) ℂ).trace.re ∧
      spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M ∧
      Λ.val = (exp_iM M * real_to_complex_lorentz R).val := by
  have h_surj := spinorPhi_surjective Λ
  rcases h_surj with ⟨⟨A, B⟩, h_AB⟩
  have h_C_def : ∃ (C : SpecialLinearGroup (Fin 2) ℂ), C = A * (sl2c_conj B)⁻¹ := ⟨_, rfl⟩
  rcases h_C_def with ⟨C, hC⟩
  have h_sq := sl2c_exists_principal_sq_of_tube_preserver n hn Λ z hz hΛ C ⟨A, B, h_AB, hC⟩
  rcases h_sq with ⟨P, H, h_sq_eq, h_P_tr, h_P_exp, h_H_tr⟩
  have h_pos : P * P = C := h_sq_eq
  let U : SpecialLinearGroup (Fin 2) ℂ := P⁻¹ * A
  have hA : A = P * U := by
    change A = P * (P⁻¹ * A)
    group
  have hB : B = (sl2c_conj P)⁻¹ * sl2c_conj U := by
    have h_P2 : P * P = A * (sl2c_conj B)⁻¹ := by rw [h_pos, hC]
    have h1 : P * P * sl2c_conj B = A := by
      calc P * P * sl2c_conj B
        _ = A * (sl2c_conj B)⁻¹ * sl2c_conj B := by rw [h_P2]
        _ = A := by group
    have h2 : sl2c_conj B = P⁻¹ * U := by
      calc sl2c_conj B
        _ = P⁻¹ * P⁻¹ * (P * P * sl2c_conj B) := by group
        _ = P⁻¹ * P⁻¹ * A := by rw [h1]
        _ = P⁻¹ * (P⁻¹ * A) := by rw [mul_assoc]
    have h3 : sl2c_conj (sl2c_conj B) = sl2c_conj (P⁻¹ * U) := by rw [h2]
    rw [sl2c_conj_sl2c_conj B] at h3
    rw [h3]
    rw [sl2c_conj_mul]
    rw [sl2c_conj_inv]
  have h_boost := spinorPhi_boost_is_exp_iM P
  have h_rot := spinorPhi_is_proper_orthochronous U
  rcases h_boost with ⟨M, hM_eq⟩
  rcases h_rot with ⟨R, hR_eq⟩
  use R, M, P
  constructor
  · exact h_P_tr
  · constructor
    · exact hM_eq
    · have h_A_B : spinorPhi (A, B) =
          spinorPhi (P * U, (sl2c_conj P)⁻¹ * sl2c_conj U) := by rw [hA, hB]
      have h_hom : spinorPhi (P * U, (sl2c_conj P)⁻¹ * sl2c_conj U) =
          spinorPhi (P, (sl2c_conj P)⁻¹) * spinorPhi (U, sl2c_conj U) :=
        map_mul spinorPhi (P, (sl2c_conj P)⁻¹) (U, sl2c_conj U)
      have h_subst : spinorPhi (A, B) = exp_iM M * real_to_complex_lorentz R := by
        rw [h_A_B, h_hom, hM_eq, ← hR_eq]
      have h_surj_eq : spinorPhi (A, B) = Λ := h_AB
      rw [h_surj_eq] at h_subst
      exact congrArg Subtype.val h_subst

lemma real_lorentz_action_im (R : ProperOrthochronousLorentzGroup) (v : Fin 4 → ℂ) :
    (fun k => ((real_to_complex_lorentz R • v) k).im) = R.val.val *ᵥ (fun k => (v k).im) := by
  ext k
  change (∑ j, (R.val.val k j : ℂ) * v j).im = ∑ j, R.val.val k j * (v j).im
  simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]

lemma real_lorentz_preserves_tube (n : ℕ) (R : ProperOrthochronousLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    (real_to_complex_lorentz R) • z ∈ forward_tube_n n := by
  dsimp [forward_tube_n] at hz ⊢
  intro i hi
  have hzi := hz i hi
  have h_im : (fun k =>
      -(((real_to_complex_lorentz R • z i) k).im -
        ((real_to_complex_lorentz R • z ⟨i.val + 1, hi⟩) k).im)) =
              R.val.val *ᵥ (fun k => -((z i k).im - (z ⟨i.val + 1, hi⟩ k).im)) := by
    ext k
    have h1 := congr_fun (real_lorentz_action_im R (z i)) k
    have h2 := congr_fun (real_lorentz_action_im R (z ⟨i.val + 1, hi⟩)) k
    rw [h1, h2]
    change - (∑ j, R.val.val k j * (z i j).im - ∑ j, R.val.val k j * (z ⟨i.val + 1, hi⟩ j).im) =
      ∑ j, R.val.val k j * -((z i j).im - (z ⟨i.val + 1, hi⟩ j).im)
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [h_im]
  exact real_lorentz_preserves_forward_cone R _ hzi

lemma forward_tube_n_iff_posDef_im_spinor (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    z ∈ forward_tube_n n ↔ ∀ (i : Fin n) (hi : i.val + 1 < n),
      (vec_to_spinor (fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im)).PosDef := by
  dsimp [forward_tube_n]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [← posDef_vec_to_spinor_iff]
  congr! 2

lemma exp_iM_preserves_tube_aux (n : ℕ) (M : RealLorentzLieAlgebra)
    (P : SpecialLinearGroup (Fin 2) ℂ)
    (hM : spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (h_end : exp_iM M • z ∈ forward_tube_n n)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hdec :
      (∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0),
        0 ≤ c.re ∧
        P.val = P_c.val * (diag_matrix c hc).val * P_c.val⁻¹ ∧
        ∃ L L_inv : Matrix (Fin 4) (Fin 4) ℝ,
          (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)) ∧
          (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)) ∧
          M.val = 2 • (L * M_D c * L_inv)) ∨
      (∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (a s_a : ℂ) (_ : s_a = 1 ∨ s_a = -1),
        P.val = P_c.val * !![s_a, a; 0, s_a] * P_c.val⁻¹ ∧
        ∃ L L_inv : Matrix (Fin 4) (Fin 4) ℝ,
          (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)) ∧
          (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)) ∧
          M.val = 2 • (L * M_J (s_a * a) * L_inv))) :
    exp_iM (s • M) • z ∈ forward_tube_n n := by
  rw [forward_tube_n_iff_posDef_im_spinor] at hz h_end ⊢
  intro i hi
  have h_z := hz i hi
  have h_z_end := h_end i hi
  have h_diff_end : (fun k => -(((exp_iM M • z) i - (exp_iM M • z) ⟨i.val + 1, hi⟩) k).im :
      Fin 4 → ℂ) = (fun k => -((exp_iM M • (fun k => z i k - z ⟨i.val + 1, hi⟩ k)) k).im :
      Fin 4 → ℂ) := by
    ext k
    have h_action : (exp_iM M • (fun k => z i k - z ⟨i.val + 1, hi⟩ k)) =
        (exp_iM M).val.val *ᵥ (z i - z ⟨i.val + 1, hi⟩) := rfl
    have h_action1 : (exp_iM M • z) i = (exp_iM M).val.val *ᵥ (z i) := rfl
    have h_action2 :
        (exp_iM M • z) ⟨i.val + 1, hi⟩ = (exp_iM M).val.val *ᵥ (z ⟨i.val + 1, hi⟩) := rfl
    rw [h_action, h_action1, h_action2]
    simp [Matrix.mulVec_sub]
  have h_diff_s : (fun k => -(((exp_iM (s • M) • z) i -
      (exp_iM (s • M) • z) ⟨i.val + 1, hi⟩) k).im : Fin 4 → ℂ) =
      (fun k => -((exp_iM (s • M) • (fun k => z i k - z ⟨i.val + 1, hi⟩ k)) k).im :
      Fin 4 → ℂ) := by
    ext k
    have h_action : (exp_iM (s • M) • (fun k => z i k - z ⟨i.val + 1, hi⟩ k)) =
        (exp_iM (s • M)).val.val *ᵥ (z i - z ⟨i.val + 1, hi⟩) := rfl
    have h_action1 : (exp_iM (s • M) • z) i = (exp_iM (s • M)).val.val *ᵥ (z i) := rfl
    have h_action2 :
        (exp_iM (s • M) • z) ⟨i.val + 1, hi⟩ =
          (exp_iM (s • M)).val.val *ᵥ (z ⟨i.val + 1, hi⟩) := rfl
    rw [h_action, h_action1, h_action2]
    simp [Matrix.mulVec_sub]
  rcases hdec with ⟨P_c, c, hc, hre, hP_eq, L, L_inv, hL, hL_inv, hM_eq⟩ |
    ⟨P_c, a, s_a, hs_a, hP_eq, L, L_inv, hL, hL_inv, hM_eq⟩
  · have h_action := exp_iM_action_eq_tube_F_diag_c M P P_c c hc hM hP_eq L L_inv hL hL_inv hM_eq
        (fun k => z i k - z ⟨i.val + 1, hi⟩ k) h_z s
    rcases h_action with ⟨X, Y, hX_herm, hY_pos, h_s, h_0, h_1⟩
    have hF1 : (tube_F_diag_c c X Y 1).PosDef := by
      apply posdef_congruence_inv _ P_c.val (ne_of_eq_of_ne P_c.property one_ne_zero)
      rw [← h_1, ← h_diff_end]
      exact h_z_end
    have hF_s_pos := tube_F_diag_c_posdef c X Y hX_herm hY_pos hF1
      (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi_div_two_iff.mpr hre) s hs0 hs1
    have h_goal : (P_c.val * tube_F_diag_c c X Y s * P_c.valᴴ).PosDef :=
      posdef_congruence _ P_c.val (ne_of_eq_of_ne P_c.property one_ne_zero) hF_s_pos
    rw [← h_s, ← h_diff_s] at h_goal
    exact h_goal
  · have h_action := exp_iM_action_eq_tube_F_jordan_c M P P_c a s_a hs_a hM hP_eq L L_inv hL hL_inv
        hM_eq (fun k => z i k - z ⟨i.val + 1, hi⟩ k) h_z s
    rcases h_action with ⟨X, Y, hX_herm, hY_pos, h_s, h_0, h_1⟩
    have hF1 : (tube_F_jordan_c (s_a * a) X Y 1).PosDef := by
      apply posdef_congruence_inv _ P_c.val (ne_of_eq_of_ne P_c.property one_ne_zero)
      rw [← h_1, ← h_diff_end]
      exact h_z_end
    have hF_s_pos := tube_F_jordan_c_posdef (s_a * a) X Y hX_herm hY_pos hF1 s hs0 hs1
    have h_goal : (P_c.val * tube_F_jordan_c (s_a * a) X Y s * P_c.valᴴ).PosDef :=
      posdef_congruence _ P_c.val (ne_of_eq_of_ne P_c.property one_ne_zero) hF_s_pos
    rw [← h_s, ← h_diff_s] at h_goal
    exact h_goal

lemma sl_inv_val_fin2 (Q : SpecialLinearGroup (Fin 2) ℂ) :
    ((Q⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, Matrix.SpecialLinearGroup.det_coe,
    Ring.inverse_one, one_smul]

lemma exp_iM_preserves_tube (n : ℕ) (M : RealLorentzLieAlgebra)
    (P : SpecialLinearGroup (Fin 2) ℂ)
    (hM : spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (h_end : exp_iM M • z ∈ forward_tube_n n) :
    ∃ M' : RealLorentzLieAlgebra, exp_iM M' = exp_iM M ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp_iM (s • M') • z ∈ forward_tube_n n := by
  rcases sl2c_jordan_decomp P with ⟨P_c, c, hc, hP_eq⟩ | ⟨P_c, a, s_a, hs_a, hP_eq⟩
  · obtain ⟨L, hL⟩ := spinorPhi_is_real P_c
    obtain ⟨L_inv, hL_inv⟩ := spinorPhi_is_real P_c⁻¹
    have hP_grp : P = P_c * (diag_matrix c hc) * P_c⁻¹ := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul, sl_inv_val_fin2]
      exact hP_eq
    by_cases hre : 0 ≤ c.re
    · obtain ⟨M', hM'1, hM'2⟩ := M_eq_explicit_diag P P_c c hc hP_grp L L_inv hL hL_inv
      have hexp : exp_iM M' = exp_iM M := hM'1.symm.trans hM
      refine ⟨M', hexp, fun s hs0 hs1 => ?_⟩
      exact exp_iM_preserves_tube_aux n M' P hM'1 z hz (by rw [hexp]; exact h_end) s hs0 hs1
        (Or.inl ⟨P_c, c, hc, hre, hP_eq, L, L_inv, hL, hL_inv, hM'2⟩)
    · have hre' : 0 ≤ (-c).re := by
        rw [Complex.neg_re]; linarith [not_le.mp hre]
      have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
      have hd_neg : (diag_matrix (-c) hc').val = -(diag_matrix c hc).val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diag_matrix]
      have hP'_val : P_c.val * (diag_matrix (-c) hc').val * P_c.val⁻¹ = (-P).val := by
        rw [Matrix.SpecialLinearGroup.coe_neg, hP_eq, hd_neg]
        simp
      have hP'_grp : -P = P_c * (diag_matrix (-c) hc') * P_c⁻¹ := by
        apply Subtype.ext
        simp only [Matrix.SpecialLinearGroup.coe_mul, sl_inv_val_fin2]
        exact hP'_val.symm
      obtain ⟨M', hM'1, hM'2⟩ := M_eq_explicit_diag (-P) P_c (-c) hc' hP'_grp L L_inv hL hL_inv
      have hexp : exp_iM M' = exp_iM M := by
        rw [← hM'1, spinorPhi_neg_conj, hM]
      refine ⟨M', hexp, fun s hs0 hs1 => ?_⟩
      exact exp_iM_preserves_tube_aux n M' (-P) hM'1 z hz (by rw [hexp]; exact h_end) s hs0 hs1
        (Or.inl ⟨P_c, -c, hc', hre', hP'_val.symm, L, L_inv, hL, hL_inv, hM'2⟩)
  · obtain ⟨L, hL⟩ := spinorPhi_is_real P_c
    obtain ⟨L_inv, hL_inv⟩ := spinorPhi_is_real P_c⁻¹
    have h_ne : s_a ≠ 0 := by rcases hs_a with h | h <;> simp [h]
    have h_mat : (diag_matrix s_a h_ne * jordan_matrix (s_a * a)).val = !![s_a, a; 0, s_a] := by
      rcases hs_a with rfl | rfl <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diag_matrix, jordan_matrix, J_mat, Matrix.mul_apply, Fin.sum_univ_two]
    have hP_grp : P = P_c * (diag_matrix s_a h_ne * jordan_matrix (s_a * a)) * P_c⁻¹ := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul, sl_inv_val_fin2]
      have h_mat' : (diag_matrix s_a h_ne).val * (jordan_matrix (s_a * a)).val =
          !![s_a, a; 0, s_a] := by
        rw [← Matrix.SpecialLinearGroup.coe_mul]; exact h_mat
      rw [h_mat']
      exact hP_eq
    obtain ⟨M', hM'1, hM'2⟩ := M_eq_explicit_jordan P P_c a s_a hs_a hP_grp L L_inv hL hL_inv
    have hexp : exp_iM M' = exp_iM M := hM'1.symm.trans hM
    refine ⟨M', hexp, fun s hs0 hs1 => ?_⟩
    exact exp_iM_preserves_tube_aux n M' P hM'1 z hz (by rw [hexp]; exact h_end) s hs0 hs1
      (Or.inr ⟨P_c, a, s_a, hs_a, hP_eq, L, L_inv, hL, hL_inv, hM'2⟩)

@[simp] lemma real_to_complex_lorentz_one :
    real_to_complex_lorentz 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp [real_to_complex_lorentz]

@[simp] lemma real_to_complex_lorentz_mul (R1 R2 : ProperOrthochronousLorentzGroup) :
    real_to_complex_lorentz (R1 * R2) =
      real_to_complex_lorentz R1 * real_to_complex_lorentz R2 := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp [real_to_complex_lorentz, Matrix.mul_apply]

@[simp] lemma exp_iM_zero : exp_iM 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp [exp_iM, real_matrix_to_complex, lorentz_exp, NormedSpace.exp_zero]

@[continuity] lemma continuous_rmc : Continuous real_matrix_to_complex := by
  apply continuous_matrix
  intro i j
  change Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => (M i j : ℂ))
  exact Complex.continuous_ofReal.comp (continuous_apply_apply i j)

section MatrixExpContinuity

attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup Matrix.linftyOpNormedAddCommGroup
attribute [local instance] Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul
attribute [local instance] Matrix.linftyOpNormSMulClass Matrix.linftyOpNonUnitalSemiNormedRing
attribute [local instance] Matrix.linftyOpSemiNormedRing Matrix.linftyOpNonUnitalNormedRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

@[continuity] lemma continuous_lorentz_exp :
    Continuous (fun M : Matrix (Fin 4) (Fin 4) ℂ => lorentz_exp M) := by
  dsimp [lorentz_exp]
  exact NormedSpace.exp_continuous

@[continuity] lemma continuous_exp_iM : Continuous exp_iM := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous
        (fun M : RealLorentzLieAlgebra => lorentz_exp (I • real_matrix_to_complex M.val))
    have hc : Continuous (fun M : RealLorentzLieAlgebra => I • real_matrix_to_complex M.val) := by
      have hc1 : Continuous (fun M : RealLorentzLieAlgebra => (I : ℂ)) := continuous_const
      have hc2 : Continuous (fun M : RealLorentzLieAlgebra => real_matrix_to_complex M.val) :=
        continuous_rmc.comp continuous_subtype_val
      exact hc1.smul hc2
    exact continuous_lorentz_exp.comp hc
  · change Continuous
        (fun M : RealLorentzLieAlgebra => lorentz_exp ((-I) • real_matrix_to_complex M.val))
    have hc : Continuous
        (fun M : RealLorentzLieAlgebra => (-I) • real_matrix_to_complex M.val) := by
      have hc1 : Continuous (fun M : RealLorentzLieAlgebra => (-I : ℂ)) := continuous_const
      have hc2 : Continuous (fun M : RealLorentzLieAlgebra => real_matrix_to_complex M.val) :=
        continuous_rmc.comp continuous_subtype_val
      exact hc1.smul hc2
    exact continuous_lorentz_exp.comp hc

end MatrixExpContinuity

noncomputable def polar_decomp_path (R : ProperOrthochronousLorentzGroup)
    (M : RealLorentzLieAlgebra) :
    Path (exp_iM M * real_to_complex_lorentz R) (real_to_complex_lorentz R) where
  toFun := fun t => exp_iM ((1 - (t : ℝ)) • M) * real_to_complex_lorentz R
  continuous_toFun := by
    have hc_const : Continuous (fun (t : Set.Icc (0 : ℝ) 1) => real_to_complex_lorentz R) :=
      continuous_const
    have hc_scalar : Continuous (fun (t : Set.Icc (0 : ℝ) 1) => (1 - (t : ℝ))) :=
      continuous_const.sub continuous_subtype_val
    have hc_M : Continuous (fun (t : Set.Icc (0 : ℝ) 1) => M) := continuous_const
    have hc_smul : Continuous (fun (t : Set.Icc (0 : ℝ) 1) => (1 - (t : ℝ)) • M) :=
      hc_scalar.smul hc_M
    have hc_exp : Continuous (fun (t : Set.Icc (0 : ℝ) 1) => exp_iM ((1 - (t : ℝ)) • M)) :=
      continuous_exp_iM.comp hc_smul
    exact hc_exp.mul hc_const
  source' := by
    dsimp
    have h : 1 - (0 : ℝ) = 1 := sub_zero 1
    rw [h, one_smul]
  target' := by
    dsimp
    have h : 1 - (1 : ℝ) = 0 := sub_self 1
    rw [h, zero_smul, exp_iM_zero, one_mul]

lemma real_lorentz_preserves_tube_iff (n : ℕ) (R : ProperOrthochronousLorentzGroup)
    (w : Fin n → Fin 4 → ℂ) :
    (real_to_complex_lorentz R) • w ∈ forward_tube_n n ↔ w ∈ forward_tube_n n := by
  constructor
  · intro h
    have h2 := real_lorentz_preserves_tube n R⁻¹ _ h
    have h_inv : real_to_complex_lorentz R⁻¹ * real_to_complex_lorentz R = 1 := by
      rw [← real_to_complex_lorentz_mul, inv_mul_cancel, real_to_complex_lorentz_one]
    have h_smul : (real_to_complex_lorentz R⁻¹ * real_to_complex_lorentz R) • w =
        real_to_complex_lorentz R⁻¹ • real_to_complex_lorentz R • w := mul_smul _ _ _
    have h3 : (real_to_complex_lorentz R⁻¹ * real_to_complex_lorentz R) • w ∈ forward_tube_n n := by
      rw [h_smul]
      exact h2
    rw [h_inv] at h3
    have h_one : (1 : SpecialSpecialComplexLorentzGroup) • w = w := one_smul _ w
    rwa [h_one] at h3
  · exact real_lorentz_preserves_tube n R w

lemma joined_pos (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    (R : ProperOrthochronousLorentzGroup) (M : RealLorentzLieAlgebra)
    (P : SpecialLinearGroup (Fin 2) ℂ) (_ : 0 ≤ (P.val : Matrix (Fin 2) (Fin 2) ℂ).trace.re)
    (hM : spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M)
    (h_pos : Λ.val = (exp_iM M * real_to_complex_lorentz R).val)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (hΛ : Λ • z ∈ forward_tube_n n) :
    ∃ R' : ProperOrthochronousLorentzGroup, Joined Λ (real_to_complex_lorentz R') ∧
      ∃ γ : Path Λ (real_to_complex_lorentz R'),
        ∀ t, γ t • z ∈ forward_tube_n n := by
  have h_eq : Λ = exp_iM M * real_to_complex_lorentz R := Subtype.ext h_pos
  subst h_eq
  have h1 : (real_to_complex_lorentz R) • z ∈ forward_tube_n n :=
    real_lorentz_preserves_tube n R z hz
  have h2 : exp_iM M • (real_to_complex_lorentz R • z) ∈ forward_tube_n n := by
    have h_smul : exp_iM M • real_to_complex_lorentz R • z =
        (exp_iM M * real_to_complex_lorentz R) • z := (mul_smul _ _ _).symm
    rw [h_smul]
    exact hΛ
  obtain ⟨M', hexp, h_flow⟩ := exp_iM_preserves_tube n M P hM (real_to_complex_lorentz R • z) h1 h2
  rw [← hexp]
  use R
  constructor
  · exact ⟨polar_decomp_path R M'⟩
  · use polar_decomp_path R M'
    intro t
    have h_param_1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.property.2]
    have h_param_2 : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
    have h3 := h_flow (1 - (t : ℝ)) h_param_1 h_param_2
    have h_path : (polar_decomp_path R M') t • z =
        exp_iM ((1 - (t : ℝ)) • M') • (real_to_complex_lorentz R • z) := by
      exact (mul_smul (exp_iM ((1 - (t : ℝ)) • M')) (real_to_complex_lorentz R) z)
    rw [h_path]
    exact h3

lemma real_linear_pos_implies_zero (v0 w0 : ℝ) (h : ∀ k : ℝ, 0 ≤ k * v0 + w0) : v0 = 0 := by
  by_contra h_neq
  rcases lt_or_gt_of_ne h_neq with h_lt | h_gt
  · let k := (-w0 - 1) / v0
    have hk : k * v0 + w0 = -1 := by
      calc k * v0 + w0 = ((-w0 - 1) / v0) * v0 + w0 := rfl
        _ = (-w0 - 1) + w0 := by rw [div_mul_cancel₀ _ (ne_of_lt h_lt)]
        _ = -1 := by ring
    have h1 := h k
    rw [hk] at h1
    norm_num at h1
  · let k := (-w0 - 1) / v0
    have hk : k * v0 + w0 = -1 := by
      calc k * v0 + w0 = ((-w0 - 1) / v0) * v0 + w0 := rfl
        _ = (-w0 - 1) + w0 := by rw [div_mul_cancel₀ _ (ne_of_gt h_gt)]
        _ = -1 := by ring
    have h1 := h k
    rw [hk] at h1
    norm_num at h1

lemma real_quadratic_bounded (v w C : ℝ) (hC : 0 ≤ C) (h : ∀ k : ℝ, (k * v + w)^2 ≤ C) : v = 0 := by
  by_contra h_neq
  let k := (C + 1 - w) / v
  have hk : k * v + w = C + 1 := by
    calc k * v + w = ((C + 1 - w) / v) * v + w := rfl
      _ = (C + 1 - w) + w := by rw [div_mul_cancel₀ _ h_neq]
      _ = C + 1 := by ring
  have h1 := h k
  rw [hk] at h1
  nlinarith

lemma orbit_domain_joined_to_real (n : ℕ) (hn : 2 ≤ n) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (hΛ : Λ • z ∈ forward_tube_n n) :
    ∃ R : ProperOrthochronousLorentzGroup, Joined Λ (real_to_complex_lorentz R) ∧
      ∃ γ : Path Λ (real_to_complex_lorentz R),
        ∀ t, γ t • z ∈ forward_tube_n n := by
  have h_polar := sscl_polar_decomp_of_tube_preserver n hn Λ z hz hΛ
  rcases h_polar with ⟨R, M, P, hP_trace, hM, h_eq⟩
  exact joined_pos n Λ R M P hP_trace hM h_eq z hz hΛ

lemma is_real_givens_proper_xy (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (RealGivens.givens_xy c s)ᵀ * minkowskiMetricReal * RealGivens.givens_xy c s =
      minkowskiMetricReal ∧
    (RealGivens.givens_xy c s).det = 1 ∧
    (RealGivens.givens_xy c s) 0 0 > 0 := by
  have h_lor := IsRealGivens_lorentz (IsRealGivens.xy c s h)
  refine ⟨h_lor, ?_, ?_⟩
  · have H : (RealGivens.givens_xy c s).det = c ^ 2 + s ^ 2 := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
        RealGivens.givens_xy, Fin.succAbove]
      ring
    rw [H, h]
  · dsimp [RealGivens.givens_xy]
    exact zero_lt_one

lemma is_real_givens_proper_zx (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (RealGivens.givens_zx c s)ᵀ * minkowskiMetricReal * RealGivens.givens_zx c s =
      minkowskiMetricReal ∧
    (RealGivens.givens_zx c s).det = 1 ∧
    (RealGivens.givens_zx c s) 0 0 > 0 := by
  have h_lor := IsRealGivens_lorentz (IsRealGivens.zx c s h)
  refine ⟨h_lor, ?_, ?_⟩
  · have H : (RealGivens.givens_zx c s).det = c ^ 2 + s ^ 2 := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
        RealGivens.givens_zx, Fin.succAbove]
      ring
    rw [H, h]
  · dsimp [RealGivens.givens_zx]
    exact zero_lt_one

lemma is_real_givens_proper_tx (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) (hpos : c > 0) :
    (RealGivens.givens_t_x c s)ᵀ * minkowskiMetricReal * RealGivens.givens_t_x c s =
      minkowskiMetricReal ∧
    (RealGivens.givens_t_x c s).det = 1 ∧
    (RealGivens.givens_t_x c s) 0 0 > 0 := by
  have h_lor := IsRealGivens_lorentz (IsRealGivens.tx c s h hpos)
  refine ⟨h_lor, ?_, ?_⟩
  · have H : (RealGivens.givens_t_x c s).det = c ^ 2 - s ^ 2 := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
        RealGivens.givens_t_x, Fin.succAbove]
      ring
    rw [H, h]
  · dsimp [RealGivens.givens_t_x]
    exact hpos

lemma is_real_givens_proper_one :
    (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * minkowskiMetricReal * 1 = minkowskiMetricReal ∧
    (1 : Matrix (Fin 4) (Fin 4) ℝ).det = 1 ∧
    (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 > 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · exact Matrix.det_one
  · simp

lemma is_real_givens_proper_mul (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (_ : IsRealGivens A) (_ : IsRealGivens B)
    (ihA : Aᵀ * minkowskiMetricReal * A = minkowskiMetricReal ∧ A.det = 1 ∧ A 0 0 > 0)
    (ihB : Bᵀ * minkowskiMetricReal * B = minkowskiMetricReal ∧ B.det = 1 ∧ B 0 0 > 0) :
    (A * B)ᵀ * minkowskiMetricReal * (A * B) = minkowskiMetricReal ∧
    (A * B).det = 1 ∧
    (A * B) 0 0 > 0 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (A * B)ᵀ * minkowskiMetricReal * (A * B)
        = Bᵀ * Aᵀ * minkowskiMetricReal * (A * B) := by rw [Matrix.transpose_mul]
      _ = Bᵀ * (Aᵀ * minkowskiMetricReal * A) * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * minkowskiMetricReal * B := by rw [ihA.1]
      _ = minkowskiMetricReal := ihB.1
  · rw [Matrix.det_mul, ihA.2.1, ihB.2.1, mul_one]
  · let A_GL : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [ihA.2.1]; exact one_ne_zero)
    let B_GL : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero B (by rw [ihB.2.1]; exact one_ne_zero)
    have hA_metric : A_GL.valᵀ * minkowskiMetricReal * A_GL.val = minkowskiMetricReal := ihA.1
    have hB_metric : B_GL.valᵀ * minkowskiMetricReal * B_GL.val = minkowskiMetricReal := ihB.1
    have hA_row := lorentz_row_eq A_GL hA_metric
    have ha_sq : A 0 0 ^ 2 = 1 + A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 := lorentz_row_00_sq A_GL hA_row
    have hb_sq : B 0 0 ^ 2 = 1 + B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2 :=
      lorentz_col_00_sq B_GL hB_metric
    have h_exp : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [h_exp]
    exact sq_sum_ineq (A 0 0) (A 0 1) (A 0 2) (A 0 3) (B 0 0) (B 1 0) (B 2 0) (B 3 0)
      ha_sq ihA.2.2 hb_sq ihB.2.2

lemma is_real_givens_proper (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsRealGivens G) :
    Gᵀ * minkowskiMetricReal * G = minkowskiMetricReal ∧ G.det = 1 ∧ G 0 0 > 0 := by
  induction hG with
  | xy c s h => exact is_real_givens_proper_xy c s h
  | zx c s h => exact is_real_givens_proper_zx c s h
  | tx c s h hpos => exact is_real_givens_proper_tx c s h hpos
  | one => exact is_real_givens_proper_one
  | mul hA hB ihA ihB => exact is_real_givens_proper_mul _ _ hA hB ihA ihB

noncomputable def real_givens_pol (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsRealGivens G) :
    ProperOrthochronousLorentzGroup :=
  have hP := is_real_givens_proper G hG
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero G (by
     have hdet := hP.2.1
     rw [hdet]
     exact one_ne_zero),
   hP⟩

lemma continuous_matrix_4x4 {α : Type*} [TopologicalSpace α]
  (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : α → ℝ)
  (h00 : Continuous m00) (h01 : Continuous m01) (h02 : Continuous m02) (h03 : Continuous m03)
  (h10 : Continuous m10) (h11 : Continuous m11) (h12 : Continuous m12) (h13 : Continuous m13)
  (h20 : Continuous m20) (h21 : Continuous m21) (h22 : Continuous m22) (h23 : Continuous m23)
  (h30 : Continuous m30) (h31 : Continuous m31) (h32 : Continuous m32) (h33 : Continuous m33) :
  Continuous (fun x => !![m00 x, m01 x, m02 x, m03 x;
                           m10 x, m11 x, m12 x, m13 x;
                           m20 x, m21 x, m22 x, m23 x;
                           m30 x, m31 x, m32 x, m33 x]) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h30
  · exact h31
  · exact h32
  · exact h33

lemma continuous_circle_path (c s : ℝ) : Continuous (fun t => circle_path c s t) := by
  dsimp [circle_path]; continuity

lemma continuous_tx_path (s : ℝ) : Continuous (fun t => tx_path s t) := by
  dsimp [tx_path]; continuity

lemma continuous_givens_xy_path (c s : ℝ) :
    Continuous (fun t => RealGivens.givens_xy (circle_path c s t).1 (circle_path c s t).2) := by
  dsimp [RealGivens.givens_xy]
  apply continuous_matrix_4x4
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).fst
  · exact (continuous_circle_path c s).snd.neg
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).snd
  · exact (continuous_circle_path c s).fst
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma continuous_givens_xy_inv_path (c s : ℝ) :
    Continuous (fun t => RealGivens.givens_xy (circle_path c s t).1 (-(circle_path c s t).2)) := by
  dsimp [RealGivens.givens_xy]
  apply continuous_matrix_4x4
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).fst
  · exact (continuous_circle_path c s).snd.neg.neg
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).snd.neg
  · exact (continuous_circle_path c s).fst
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma RealGivens.givens_xy_mul_inv_eq_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    RealGivens.givens_xy c s * RealGivens.givens_xy c (-s) = 1 := by
  ext i j
  dsimp [Matrix.mul_apply, dotProduct]
  have H1 : c * c + s * s = 1 := by
    calc
      c * c + s * s = c ^ 2 + s ^ 2 := by ring
      _ = 1 := h
  have H2 : s * s + c * c = 1 := by
    calc
      s * s + c * c = c ^ 2 + s ^ 2 := by ring
      _ = 1 := h
  fin_cases i <;> fin_cases j <;>
    simp [RealGivens.givens_xy, Fin.sum_univ_four, H1, H2] <;> ring

noncomputable def RealGivens.givens_xy_path (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1) :
    ℝ → ProperOrthochronousLorentzGroup := fun t =>
  real_givens_pol (RealGivens.givens_xy (circle_path c s t).1 (circle_path c s t).2)
    (IsRealGivens.xy _ _ (circle_path_sq c s t))

lemma RealGivens.givens_xy_path_continuous (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Continuous (RealGivens.givens_xy_path c s h) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_givens_xy_path c s
  · have h_inv : Continuous
        (fun x => (RealGivens.givens_xy (circle_path c s x).1 (-(circle_path c s x).2))) :=
      continuous_givens_xy_inv_path c s
    have Heq : (fun x => ((RealGivens.givens_xy_path c s h x).val).inv) =
        (fun x => (RealGivens.givens_xy (circle_path c s x).1 (-(circle_path c s x).2))) := by
      funext x
      have h1 : ((RealGivens.givens_xy_path c s h x).val).val *
          RealGivens.givens_xy (circle_path c s x).1 (-(circle_path c s x).2) = 1 :=
        RealGivens.givens_xy_mul_inv_eq_one (circle_path c s x).1 (circle_path c s x).2
          (circle_path_sq c s x)
      have h2 : ((RealGivens.givens_xy_path c s h x).val).inv *
          (((RealGivens.givens_xy_path c s h x).val).val *
           RealGivens.givens_xy (circle_path c s x).1 (-(circle_path c s x).2)) =
          ((RealGivens.givens_xy_path c s h x).val).inv * 1 := by rw [h1]
      rw [← Matrix.mul_assoc] at h2
      have h3 : ((RealGivens.givens_xy_path c s h x).val).inv *
          ((RealGivens.givens_xy_path c s h x).val).val = 1 :=
        ((RealGivens.givens_xy_path c s h x).val).inv_val
      rw [h3, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2.symm
    change Continuous (fun x => ((RealGivens.givens_xy_path c s h x).val).inv)
    rw [Heq]
    exact h_inv

lemma xy_joined (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Joined (real_givens_pol (RealGivens.givens_xy c s) (IsRealGivens.xy c s h)) 1 := by
  let p : Path (real_givens_pol (RealGivens.givens_xy c s) (IsRealGivens.xy c s h)) 1 := {
    toFun := fun t => RealGivens.givens_xy_path c s h (t : ℝ)
    continuous_toFun :=
      Continuous.comp (RealGivens.givens_xy_path_continuous c s h) continuous_subtype_val
    source' := by
      ext i j
      change RealGivens.givens_xy (circle_path c s 0).1 (circle_path c s 0).2 i j =
        RealGivens.givens_xy c s i j
      have h0 := circle_path_0 c s h
      rw [h0]
    target' := by
      ext i j
      change RealGivens.givens_xy (circle_path c s 1).1 (circle_path c s 1).2 i j =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
      have h1 := circle_path_1 c s
      rw [h1]
      fin_cases i <;> fin_cases j <;> simp [RealGivens.givens_xy]
  }
  exact ⟨p⟩

lemma continuous_givens_zx_path (c s : ℝ) :
    Continuous (fun t => RealGivens.givens_zx (circle_path c s t).1 (circle_path c s t).2) := by
  dsimp [RealGivens.givens_zx]
  apply continuous_matrix_4x4
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).fst
  · exact continuous_const
  · exact (continuous_circle_path c s).snd
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).snd.neg
  · exact continuous_const
  · exact (continuous_circle_path c s).fst

lemma continuous_givens_zx_inv_path (c s : ℝ) :
    Continuous (fun t => RealGivens.givens_zx (circle_path c s t).1 (-(circle_path c s t).2)) := by
  dsimp [RealGivens.givens_zx]
  apply continuous_matrix_4x4
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).fst
  · exact continuous_const
  · exact (continuous_circle_path c s).snd.neg
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_circle_path c s).snd.neg.neg
  · exact continuous_const
  · exact (continuous_circle_path c s).fst

lemma RealGivens.givens_zx_mul_inv_eq_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    RealGivens.givens_zx c s * RealGivens.givens_zx c (-s) = 1 := by
  ext i j
  dsimp [Matrix.mul_apply, dotProduct]
  have H1 : c * c + s * s = 1 := by
    calc
      c * c + s * s = c ^ 2 + s ^ 2 := by ring
      _ = 1 := h
  have H2 : s * s + c * c = 1 := by
    calc
      s * s + c * c = c ^ 2 + s ^ 2 := by ring
      _ = 1 := h
  fin_cases i <;> fin_cases j <;>
    simp [RealGivens.givens_zx, Fin.sum_univ_four, H1, H2] <;> ring

noncomputable def RealGivens.givens_zx_path (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1) :
    ℝ → ProperOrthochronousLorentzGroup := fun t =>
  real_givens_pol (RealGivens.givens_zx (circle_path c s t).1 (circle_path c s t).2)
    (IsRealGivens.zx _ _ (circle_path_sq c s t))

lemma RealGivens.givens_zx_path_continuous (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Continuous (RealGivens.givens_zx_path c s h) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_givens_zx_path c s
  · have h_inv : Continuous
        (fun x => (RealGivens.givens_zx (circle_path c s x).1 (-(circle_path c s x).2))) :=
      continuous_givens_zx_inv_path c s
    have Heq : (fun x => ((RealGivens.givens_zx_path c s h x).val).inv) =
        (fun x => (RealGivens.givens_zx (circle_path c s x).1 (-(circle_path c s x).2))) := by
      funext x
      have h1 : ((RealGivens.givens_zx_path c s h x).val).val *
          RealGivens.givens_zx (circle_path c s x).1 (-(circle_path c s x).2) = 1 :=
        RealGivens.givens_zx_mul_inv_eq_one (circle_path c s x).1 (circle_path c s x).2
          (circle_path_sq c s x)
      have h2 : ((RealGivens.givens_zx_path c s h x).val).inv *
          (((RealGivens.givens_zx_path c s h x).val).val *
           RealGivens.givens_zx (circle_path c s x).1 (-(circle_path c s x).2)) =
          ((RealGivens.givens_zx_path c s h x).val).inv * 1 := by rw [h1]
      rw [← Matrix.mul_assoc] at h2
      have h3 : ((RealGivens.givens_zx_path c s h x).val).inv *
          ((RealGivens.givens_zx_path c s h x).val).val = 1 :=
        ((RealGivens.givens_zx_path c s h x).val).inv_val
      rw [h3, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2.symm
    change Continuous (fun x => ((RealGivens.givens_zx_path c s h x).val).inv)
    rw [Heq]
    exact h_inv

lemma zx_joined (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Joined (real_givens_pol (RealGivens.givens_zx c s) (IsRealGivens.zx c s h)) 1 := by
  let p : Path (real_givens_pol (RealGivens.givens_zx c s) (IsRealGivens.zx c s h)) 1 := {
    toFun := fun t => RealGivens.givens_zx_path c s h (t : ℝ)
    continuous_toFun :=
      Continuous.comp (RealGivens.givens_zx_path_continuous c s h) continuous_subtype_val
    source' := by
      ext i j
      change RealGivens.givens_zx (circle_path c s 0).1 (circle_path c s 0).2 i j =
        RealGivens.givens_zx c s i j
      have h0 := circle_path_0 c s h
      rw [h0]
    target' := by
      ext i j
      change RealGivens.givens_zx (circle_path c s 1).1 (circle_path c s 1).2 i j =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
      have h1 := circle_path_1 c s
      rw [h1]
      fin_cases i <;> fin_cases j <;> simp [RealGivens.givens_zx]
  }
  exact ⟨p⟩


end Geometry.PolarDecomposition
