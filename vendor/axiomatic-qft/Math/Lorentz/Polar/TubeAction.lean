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
import Math.Lorentz.Polar.SL2CJordanCases

open Complex Matrix Geometry Geometry.SpinorTopology Geometry.MatrixAnalysis
open scoped Matrix ComplexOrder

lemma M_eq_explicit_jordan (P P_c : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (s_a : ℂ)
    (h_s : s_a = 1 ∨ s_a = -1)
    (hP_eq : P = P_c * (diag_matrix s_a (by rcases h_s with h | h <;> simp [h]) *
      jordan_matrix (s_a * a)) * P_c⁻¹)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ))) :
    ∃ M : RealLorentzLieAlgebra,
      spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M ∧
      M.val = 2 • (L * M_J (s_a * a) * L_inv) := by
  have h_exp_j :
      (spinorPhi (diag_matrix s_a (by rcases h_s with h | h <;> simp [h]) * jordan_matrix (s_a * a),
        (sl2c_conj (diag_matrix s_a (by rcases h_s with h | h <;> simp [h]) *
          jordan_matrix (s_a * a)))⁻¹)).val.val =
      NormedSpace.exp (((2 * Complex.I) : ℂ) •
        Matrix.map (M_J (s_a * a)) (fun x => (x : ℂ))) := by
    have h_g := spinorPhi_S_matrix_to_M_aux_g s_a h_s (s_a * a)
    have h_jordan_exp :
        (spinorPhi (jordan_matrix (s_a * a), (sl2c_conj (jordan_matrix (s_a * a)))⁻¹)).val.val =
        NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (M_J (s_a * a)) (fun x => (x : ℂ))) := by
      have h_nilp :
          (((2 * Complex.I) : ℂ) • Matrix.map (M_J (s_a * a)) (fun x => (x : ℂ))) ^ 3 = 0 :=
        N_mat_nilpotent (s_a * a)
      rw [exp_of_nilpotent3 _ h_nilp]
      have h_pow2 :
          (((2 * Complex.I) : ℂ) • Matrix.map (M_J (s_a * a)) (fun x => (x : ℂ))) ^ 2 =
          N_mat (s_a * a) * N_mat (s_a * a) := by
        change N_mat (s_a * a) ^ 2 = N_mat (s_a * a) * N_mat (s_a * a)
        rw [pow_two]
      rw [h_pow2]
      exact spinorPhi_S_matrix_to_M_jordan_eq (s_a * a)
    rw [h_g, h_jordan_exp]
  have h_lorentz := M_J_lorentz (s_a * a)
  have h_L_inv_eq := spinorPhi_S_matrix_to_M_aux_c P_c L hL L_inv hL_inv
  have hL_lorentz := spinorPhi_S_matrix_to_M_aux_b P_c L hL
  have hM_lorentz :=
    spinorPhi_S_matrix_to_M_aux_d (M_J (s_a * a)) L L_inv
      hL_lorentz h_L_inv_eq.1 h_L_inv_eq.2 h_lorentz
  have hM_lorentz2 : (2 • (L * M_J (s_a * a) * L_inv))ᵀ * minkowskiMetricReal +
      minkowskiMetricReal * (2 • (L * M_J (s_a * a) * L_inv)) = 0 := by
    rw [Matrix.transpose_smul]
    have h1 : (2 • (L * M_J (s_a * a) * L_inv)ᵀ) * minkowskiMetricReal =
        2 • ((L * M_J (s_a * a) * L_inv)ᵀ * minkowskiMetricReal) := Matrix.smul_mul 2 _ _
    have h2 : minkowskiMetricReal * (2 • (L * M_J (s_a * a) * L_inv)) =
        2 • (minkowskiMetricReal * (L * M_J (s_a * a) * L_inv)) := Matrix.mul_smul _ 2 _
    rw [h1, h2, ← smul_add, hM_lorentz, smul_zero]
  let M : RealLorentzLieAlgebra := ⟨2 • (L * M_J (s_a * a) * L_inv), hM_lorentz2⟩
  use M
  constructor
  · have h_prf : (s_a ≠ 0) := by rcases h_s with h | h <;> simp [h]
    have h_e :=
      spinorPhi_S_matrix_to_M_aux_e P P_c (diag_matrix s_a h_prf * jordan_matrix (s_a * a)) hP_eq
    ext i j
    have h_val : ((exp_iM M).val.val) =
        (NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (L * M_J (s_a * a) * L_inv) (fun x => (x : ℂ)))) := by
      change NormedSpace.exp (I • real_matrix_to_complex M.val) = _
      have hM_val : M.val = 2 • (L * M_J (s_a * a) * L_inv) := rfl
      rw [hM_val]
      have h_eq : I • real_matrix_to_complex (2 • (L * M_J (s_a * a) * L_inv)) =
          ((2 * Complex.I) : ℂ) • Matrix.map (L * M_J (s_a * a) * L_inv) (fun x => (x : ℂ)) := by
        ext k l
        simp only [real_matrix_to_complex, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        push_cast
        ring
      rw [h_eq]
    have h_val_ij : ((exp_iM M).val.val) i j =
        (NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (L * M_J (s_a * a) * L_inv) (fun x => (x : ℂ)))) i j := by
      rw [h_val]
    rw [h_val_ij]
    have h_symm := exp_conj_complex L (M_J (s_a * a)) L_inv h_L_inv_eq.1 h_L_inv_eq.2
    have h_symm_val :
        (NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (L * M_J (s_a * a) * L_inv) (fun x => (x : ℂ)))) i j =
        (Matrix.map L (fun x => (x : ℂ)) *
          NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_J (s_a * a)) (fun x => (x : ℂ))) *
          Matrix.map L_inv (fun x => (x : ℂ))) i j := by
      rw [h_symm]
    rw [h_symm_val]
    have h_e_val : ((spinorPhi (P, (sl2c_conj P)⁻¹)).val.val) i j =
        ((spinorPhi (P_c, sl2c_conj P_c)).val.val *
          (spinorPhi (diag_matrix s_a h_prf * jordan_matrix (s_a * a),
            (sl2c_conj (diag_matrix s_a h_prf * jordan_matrix (s_a * a)))⁻¹)).val.val *
          (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val) i j := by rw [h_e]
    rw [h_e_val, hL, hL_inv, h_exp_j]
  · rfl

lemma action_eq (A B : SpecialLinearGroup (Fin 2) ℂ) (z : Fin 4 → ℂ) :
    vec_to_spinor ((spinorPhi (A, B)) • z) = A.val * vec_to_spinor z * B.valᵀ := by
  change vec_to_spinor ((spinorPhi (A, B)).val.val.mulVec z) = A.val * vec_to_spinor z * B.valᵀ
  have h1 : (spinorPhi (A, B)).val.val = spinorPhi_matrix A B := rfl
  rw [h1]
  rw [spinorPhi_matrix_mulVec]
  dsimp [spinor_action]
  rw [vec_to_spinor_right_inv]

lemma im_part_commutes (P : Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * W * Pᴴ - (P * W * Pᴴ)ᴴ) = P * (W - Wᴴ) * Pᴴ := by
  have h_conj : (P * W * Pᴴ)ᴴ = P * Wᴴ * Pᴴ := by
    calc (P * W * Pᴴ)ᴴ = (Pᴴ)ᴴ * (P * W)ᴴ := conjTranspose_mul (P * W) Pᴴ
      _ = P * (P * W)ᴴ := by rw [conjTranspose_conjTranspose P]
      _ = P * (Wᴴ * Pᴴ) := by rw [conjTranspose_mul P W]
      _ = P * Wᴴ * Pᴴ := by rw [Matrix.mul_assoc]
  rw [h_conj]
  calc P * W * Pᴴ - P * Wᴴ * Pᴴ = (P * W - P * Wᴴ) * Pᴴ := by rw [Matrix.sub_mul]
    _ = P * (W - Wᴴ) * Pᴴ := by rw [Matrix.mul_sub]

lemma vec_to_spinor_im (z : Fin 4 → ℂ) :
    vec_to_spinor (fun k => -(z k).im : Fin 4 → ℂ) =
      (I / 2) • (vec_to_spinor z - (vec_to_spinor z)ᴴ) := by
  ext i j
  have hI2 : I / 2 = (1 / 2 : ℂ) * I := by ring
  fin_cases i <;> fin_cases j
  · simp only [conjTranspose_apply, smul_eq_mul, hI2, vec_to_spinor,
      sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.smul_apply, Matrix.sub_apply, star_add, RCLike.star_def, add_zero, mul_one, mul_zero,
      Fin.zero_eta, Fin.isValue]
    apply Complex.ext
    · simp; ring
    · simp
  · simp only [conjTranspose_apply, smul_eq_mul, hI2, vec_to_spinor,
      sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.smul_apply, Matrix.sub_apply, star_add, RCLike.star_def, star_mul', conj_I, zero_add,
      add_zero, mul_one, mul_zero, mul_neg, neg_mul, neg_neg, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    apply Complex.ext
    · simp; ring
    · simp; ring
  · simp only [conjTranspose_apply, smul_eq_mul, hI2, vec_to_spinor,
      sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.smul_apply, Matrix.sub_apply, star_add, RCLike.star_def, star_neg, star_mul', conj_I,
      zero_add, add_zero, mul_one, mul_zero, mul_neg, neg_mul, neg_neg,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
    apply Complex.ext
    · simp; ring
    · simp; ring
  · simp only [conjTranspose_apply, smul_eq_mul, hI2, vec_to_spinor,
      sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.smul_apply, Matrix.sub_apply, star_add, RCLike.star_def, star_neg, add_zero, mul_one,
      mul_zero, mul_neg, neg_neg, Fin.mk_one, Fin.isValue]
    apply Complex.ext
    · simp; ring
    · simp

lemma c_s_diag_mul_star_neg (c : ℂ) (s : ℝ) :
  c_s_diag c s * star (c_s_diag c (-s)) =
    Real.cos (2 * s * (Complex.log c).im) + I * Real.sin (2 * s * (Complex.log c).im) := by
  dsimp [c_s_diag]
  have h_conj : (starRingEnd ℂ) (cexp (↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im))) =
      cexp (star (↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im))) := by
    exact Eq.symm (Complex.exp_conj _)
  rw [h_conj, ←Complex.exp_add]
  have h1 : s * (log c).re + I * (s * (log c).im) +
        star (↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im)) = (2 * s * (log c).im) * I := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [h1, exp_mul_I]
  apply Complex.ext <;> simp

lemma c_s_diag_mul_star_pos (c : ℂ) (s : ℝ) :
  c_s_diag c s * star (c_s_diag c s) = Real.exp (2 * s * (Complex.log c).re) := by
  dsimp [c_s_diag]
  have h_conj : (starRingEnd ℂ) (cexp (↑s * ↑(log c).re + I * (↑s * ↑(log c).im))) =
      cexp (star (↑s * ↑(log c).re + I * (↑s * ↑(log c).im))) := by
    exact Eq.symm (Complex.exp_conj _)
  rw [h_conj, ←Complex.exp_add]
  have h1 : s * (log c).re + I * (s * (log c).im) +
        star (↑s * ↑(log c).re + I * (↑s * ↑(log c).im)) = 2 * s * (log c).re := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [h1]
  have h2 : (2 * ↑s * ↑(log c).re : ℂ) = ↑(2 * s * (log c).re : ℝ) := by
    push_cast; ring
  rw [h2, ←Complex.ofReal_exp]

lemma c_s_diag_neg_mul_star_neg (c : ℂ) (s : ℝ) :
  c_s_diag c (-s) * star (c_s_diag c (-s)) = Real.exp (-2 * s * (Complex.log c).re) := by
  dsimp [c_s_diag]
  have h_conj : (starRingEnd ℂ) (cexp (↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im))) =
      cexp (star (↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im))) := by
    exact Eq.symm (Complex.exp_conj _)
  rw [h_conj, ←Complex.exp_add]
  have h1 : ↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im) +
        star (↑(-s) * ↑(log c).re + I * (↑(-s) * ↑(log c).im)) = -2 * s * (log c).re := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [h1]
  have h2 : (-2 * ↑s * ↑(log c).re : ℂ) = ↑(-2 * s * (log c).re : ℝ) := by
    push_cast; ring
  rw [h2, ←Complex.ofReal_exp]

lemma spinorPhi_matrix_action (A B : SpecialLinearGroup (Fin 2) ℂ) (z : Fin 4 → ℂ) :
  vec_to_spinor (mulVec (spinorPhi_matrix A B) z) = A.val * vec_to_spinor z * B.valᵀ := by
  have h1 : mulVec (spinorPhi_matrix A B) z = spinor_action A.val B.val z :=
    spinorPhi_matrix_mulVec A B z
  rw [h1]
  dsimp [spinor_action]
  rw [vec_to_spinor_right_inv]

lemma Z_H_eq (Z_re Z_im : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Z_re.IsHermitian) (hY : Z_im.IsHermitian) :
  (-Z_re - I • Z_im)ᴴ = -Z_re + I • Z_im := by
  rw [conjTranspose_sub, conjTranspose_neg, conjTranspose_smul]
  have hX_eq : Z_reᴴ = Z_re := hX
  have hY_eq : Z_imᴴ = Z_im := hY
  rw [hX_eq, hY_eq, star_def, conj_I]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma diag_matrix_inv_val (a : ℂ) (ha : a ≠ 0) :
  (diag_matrix a ha)⁻¹.val = ![![a⁻¹, 0], ![0, a]] := by
  have h_val : (diag_matrix a ha)⁻¹.val = adjugate (diag_matrix a ha).val := rfl
  rw [h_val, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag_matrix]

lemma diag_inner_gen (R : ℝ) (hR : R ≠ 0) (E : ℂ) (hE : E ≠ 0) (hEs : (starRingEnd ℂ) E = E⁻¹)
    (hd : (R : ℂ) * E ≠ 0) (Z_re Z_im : Matrix (Fin 2) (Fin 2) ℂ) :
    (I / 2) • ((diag_matrix ((R:ℂ) * E) hd).val * (-Z_re - I • Z_im) *
        (diag_matrix ((R:ℂ) * E) hd)⁻¹.valᴴ -
      (diag_matrix ((R:ℂ) * E) hd)⁻¹.val * (-Z_re + I • Z_im) *
        (diag_matrix ((R:ℂ) * E) hd).valᴴ) =
    !![ ((E^2 + (E^2)⁻¹)/2) * Z_im 0 0 + ((E^2 - (E^2)⁻¹) / (2*I)) * Z_re 0 0,
        (((R:ℂ)^2 + ((R:ℂ)^2)⁻¹)/2) * Z_im 0 1 - I * (((R:ℂ)^2 - ((R:ℂ)^2)⁻¹)/2) * Z_re 0 1;
        (((R:ℂ)^2 + ((R:ℂ)^2)⁻¹)/2) * Z_im 1 0 + I * (((R:ℂ)^2 - ((R:ℂ)^2)⁻¹)/2) * Z_re 1 0,
        ((E^2 + (E^2)⁻¹)/2) * Z_im 1 1 - ((E^2 - (E^2)⁻¹) / (2*I)) * Z_re 1 1 ] := by
  have hRc : (starRingEnd ℂ) (R:ℂ) = R := Complex.conj_ofReal R
  have hRne : (R:ℂ) ≠ 0 := by exact_mod_cast hR
  have hI : (I:ℂ) ≠ 0 := Complex.I_ne_zero
  have hD : (diag_matrix ((R:ℂ) * E) hd).val = Matrix.diagonal ![(R:ℂ) * E, ((R:ℂ) * E)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag_matrix]
  have hDi : (diag_matrix ((R:ℂ) * E) hd)⁻¹.val = Matrix.diagonal ![((R:ℂ) * E)⁻¹, (R:ℂ) * E] := by
    rw [diag_matrix_inv_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hEs' : star E = E⁻¹ := hEs
  have hs1 : star ((R:ℂ) * E) = (R:ℂ) * E⁻¹ := by
    simp [hEs, hRc]
  have hs2 : star (((R:ℂ) * E)⁻¹) = ((R:ℂ) * E⁻¹)⁻¹ := by
    simp [hEs, hRc]
  rw [hD, hDi, Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hs1, hEs']
     field_simp
     ring_nf
     simp [Complex.I_sq]) <;> ring

noncomputable def diagR (c : ℂ) (s : ℝ) : ℝ := Real.exp (s * (Complex.log c).re)

noncomputable def diagE (c : ℂ) (s : ℝ) : ℂ := Complex.exp (((s * (Complex.log c).im : ℝ) : ℂ) * I)

lemma diagR_ne_zero (c : ℂ) (s : ℝ) : diagR c s ≠ 0 := (Real.exp_pos _).ne'

lemma diagE_ne_zero (c : ℂ) (s : ℝ) : diagE c s ≠ 0 := Complex.exp_ne_zero _

lemma diagE_conj (c : ℂ) (s : ℝ) : (starRingEnd ℂ) (diagE c s) = (diagE c s)⁻¹ := by
  unfold diagE
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

lemma c_s_diag_eq_diagR_mul (c : ℂ) (s : ℝ) : c_s_diag c s = (diagR c s : ℂ) * diagE c s := by
  unfold c_s_diag diagR diagE
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma diagE_sq (c : ℂ) (s : ℝ) :
    diagE c s ^ 2 = Complex.exp (((2 * s * (Complex.log c).im : ℝ) : ℂ) * I) := by
  unfold diagE
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma diagR_sq (c : ℂ) (s : ℝ) :
    (diagR c s : ℂ) ^ 2 = Complex.exp (((2 * s * (Complex.log c).re : ℝ) : ℂ)) := by
  unfold diagR
  rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma exp_neg_mul_I_eq_inv (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * I) = (Complex.exp ((θ : ℂ) * I))⁻¹ := by
  rw [← Complex.exp_neg]
  congr 1
  ring

lemma sin_form_aux (a b : ℂ) : (b - a) * I / 2 = (a - b) / (2 * I) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  linear_combination (b - a) * Complex.I_sq

lemma ofReal_cos_exp (θ : ℝ) :
    (Real.cos θ : ℂ) = (Complex.exp ((θ : ℂ) * I) + (Complex.exp ((θ : ℂ) * I))⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, exp_neg_mul_I_eq_inv]

lemma ofReal_sin_exp (θ : ℝ) :
    (Real.sin θ : ℂ) = (Complex.exp ((θ : ℂ) * I) - (Complex.exp ((θ : ℂ) * I))⁻¹) / (2 * I) := by
  rw [Complex.ofReal_sin, Complex.sin, exp_neg_mul_I_eq_inv, sin_form_aux]

lemma ofReal_cosh_exp (t : ℝ) :
    (Real.cosh t : ℂ) = (Complex.exp (t : ℂ) + (Complex.exp (t : ℂ))⁻¹) / 2 := by
  rw [Complex.ofReal_cosh, Complex.cosh, Complex.exp_neg]

lemma ofReal_sinh_exp (t : ℝ) :
    (Real.sinh t : ℂ) = (Complex.exp (t : ℂ) - (Complex.exp (t : ℂ))⁻¹) / 2 := by
  rw [Complex.ofReal_sinh, Complex.sinh, Complex.exp_neg]

lemma diag_cos_eq (c : ℂ) (s : ℝ) :
    (Real.cos (2 * s * (Complex.log c).im) : ℂ) = (diagE c s ^ 2 + (diagE c s ^ 2)⁻¹) / 2 := by
  rw [diagE_sq]; exact ofReal_cos_exp _

lemma diag_sin_eq (c : ℂ) (s : ℝ) :
    (Real.sin (2 * s * (Complex.log c).im) : ℂ) =
      (diagE c s ^ 2 - (diagE c s ^ 2)⁻¹) / (2 * I) := by
  rw [diagE_sq]; exact ofReal_sin_exp _

lemma diag_cosh_eq (c : ℂ) (s : ℝ) :
    (Real.cosh (2 * s * (Complex.log c).re) : ℂ) =
      ((diagR c s : ℂ) ^ 2 + ((diagR c s : ℂ) ^ 2)⁻¹) / 2 := by
  rw [diagR_sq]; exact ofReal_cosh_exp _

lemma diag_sinh_eq (c : ℂ) (s : ℝ) :
    (Real.sinh (2 * s * (Complex.log c).re) : ℂ) =
      ((diagR c s : ℂ) ^ 2 - ((diagR c s : ℂ) ^ 2)⁻¹) / 2 := by
  rw [diagR_sq]; exact ofReal_sinh_exp _

lemma diag_c_action_inner (c : ℂ) (_ : c ≠ 0) (s : ℝ) (Z_re Z_im : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Z_re.IsHermitian) (hY : Z_im.IsHermitian) :
    let D := diag_matrix (c_s_diag c s) (c_s_diag_ne_zero c s)
    let Z := -Z_re - I • Z_im
    (I / 2) • (D.val * Z * D⁻¹.valᴴ - D⁻¹.val * Zᴴ * D.valᴴ) = tube_F_diag_c c Z_re Z_im s := by
  intro D Z
  have hRE : (diagR c s : ℂ) * diagE c s ≠ 0 :=
    mul_ne_zero (by exact_mod_cast diagR_ne_zero c s) (diagE_ne_zero c s)
  have hDe : D = diag_matrix ((diagR c s : ℂ) * diagE c s) hRE := by
    have h : ∀ (a : ℂ) (h1 : a ≠ 0) (b : ℂ) (h2 : b ≠ 0), a = b →
        diag_matrix a h1 = diag_matrix b h2 := by
      intro a h1 b h2 h
      subst h
      rfl
    exact h _ _ _ _ (c_s_diag_eq_diagR_mul c s)
  have hZ : Zᴴ = -Z_re + I • Z_im := Z_H_eq Z_re Z_im hX hY
  have hZ' : Z = -Z_re - I • Z_im := rfl
  rw [hZ, hZ', hDe, diag_inner_gen (diagR c s) (diagR_ne_zero c s) (diagE c s) (diagE_ne_zero c s)
    (diagE_conj c s) hRE Z_re Z_im]
  simp only [tube_F_diag_c]
  rw [diag_cos_eq, diag_sin_eq, diag_cosh_eq, diag_sinh_eq]

lemma A_Z_A_H_eq (P_c D : SpecialLinearGroup (Fin 2) ℂ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    let A := P_c * D * P_c⁻¹
    A.val * Z * A⁻¹.valᴴ =
      P_c.val * (D.val * (P_c⁻¹.val * Z * P_c⁻¹.valᴴ) * D⁻¹.valᴴ) * P_c.valᴴ := by
  intros A
  change (P_c * D * P_c⁻¹).val * Z * (P_c * D * P_c⁻¹)⁻¹.valᴴ = _
  have h_inv : (P_c * D * P_c⁻¹)⁻¹.val = P_c.val * D⁻¹.val * P_c⁻¹.val := by
    have h1 : (P_c * D * P_c⁻¹)⁻¹ = P_c * D⁻¹ * P_c⁻¹ := by group
    rw [h1]
    rfl
  rw [h_inv]
  have h_A_val : (P_c * D * P_c⁻¹).val = P_c.val * D.val * P_c⁻¹.val := rfl
  rw [h_A_val]
  have h_H : (P_c.val * D⁻¹.val * P_c⁻¹.val)ᴴ = P_c⁻¹.valᴴ * D⁻¹.valᴴ * P_c.valᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h_H]
  simp only [Matrix.mul_assoc]

lemma exp_iM_sM_eq (M : RealLorentzLieAlgebra) (P_c : SpecialLinearGroup (Fin 2) ℂ)
    (c : ℂ) (_ : c ≠ 0)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)))
    (hM_eq : M.val = 2 • (L * M_D c * L_inv)) (s : ℝ) :
    ((exp_iM (s • M)).val.val) =
      Matrix.map L (fun x => (x : ℂ)) *
        NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (s • M_D c) (fun x => (x : ℂ))) *
        Matrix.map L_inv (fun x => (x : ℂ)) := by
  have h_val : ((exp_iM (s • M)).val.val) =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) •
        Matrix.map (L * (s • M_D c) * L_inv) (fun x => (x : ℂ)))) := by
    change NormedSpace.exp (I • real_matrix_to_complex (s • M).val) = _
    have hM_s_val : (s • M).val = s • (2 • (L * M_D c * L_inv)) := by
      simp [hM_eq]
    rw [hM_s_val]
    have h_smul : L * (s • M_D c) * L_inv = s • (L * M_D c * L_inv) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h_smul]
    have h_eq : I • real_matrix_to_complex (s • (2 • (L * M_D c * L_inv))) =
        ((2 * Complex.I) : ℂ) • Matrix.map (s • (L * M_D c * L_inv)) (fun x => (x : ℂ)) := by
      ext k l
      simp only [real_matrix_to_complex, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      push_cast
      ring
    rw [h_eq]
  rw [h_val]
  have h_L_inv_eq := spinorPhi_S_matrix_to_M_aux_c P_c L hL L_inv hL_inv
  have h_symm := exp_conj_complex L (s • M_D c) L_inv h_L_inv_eq.1 h_L_inv_eq.2
  exact h_symm

lemma sl2c_conj_inv_transpose (A : SpecialLinearGroup (Fin 2) ℂ) :
  ((sl2c_conj A)⁻¹).valᵀ = (A⁻¹.val)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals {
    simp [sl2c_conj, adjugate_fin_two, conjTranspose_apply, Matrix.map_apply]
  }

lemma exp_iM_sM_spinorPhi (M : RealLorentzLieAlgebra) (P_c : SpecialLinearGroup (Fin 2) ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)))
    (hM_eq : M.val = 2 • (L * M_D c * L_inv)) (s : ℝ) :
    let D_s := diag_matrix (c_s_diag c s) (c_s_diag_ne_zero c s)
    let A_s := P_c * D_s * P_c⁻¹
    ((exp_iM (s • M)).val.val) = (spinorPhi (A_s, (sl2c_conj A_s)⁻¹)).val.val := by
  intros D_s A_s
  have h_exp := exp_iM_sM_eq M P_c c hc L L_inv hL hL_inv hM_eq s
  rw [h_exp]
  have h_Ds := spinorPhi_S_matrix_to_M_diag_s c hc s
  have h_mul1 : spinorPhi (P_c * D_s * P_c⁻¹, (sl2c_conj (P_c * D_s * P_c⁻¹))⁻¹) =
    spinorPhi (P_c, sl2c_conj P_c) * spinorPhi (D_s, (sl2c_conj D_s)⁻¹) *
      spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹) := by
    have h_conj : sl2c_conj (P_c * D_s * P_c⁻¹) =
        sl2c_conj P_c * sl2c_conj D_s * sl2c_conj P_c⁻¹ := by
      rw [sl2c_conj_mul, sl2c_conj_mul]
    rw [h_conj]
    have h_inv1 : (sl2c_conj P_c * sl2c_conj D_s * sl2c_conj P_c⁻¹)⁻¹ =
        (sl2c_conj P_c⁻¹)⁻¹ * (sl2c_conj D_s)⁻¹ * (sl2c_conj P_c)⁻¹ := by
      group
    rw [h_inv1]
    have h_inv_P : (sl2c_conj P_c⁻¹)⁻¹ = sl2c_conj P_c := by
      rw [sl2c_conj_inv, inv_inv]
    rw [h_inv_P]
    have h_inv_P2 : (sl2c_conj P_c)⁻¹ = sl2c_conj P_c⁻¹ := by
      rw [sl2c_conj_inv]
    rw [h_inv_P2]
    have h_eq_pair : (P_c * D_s * P_c⁻¹, sl2c_conj P_c * (sl2c_conj D_s)⁻¹ * sl2c_conj P_c⁻¹) =
                     (P_c, sl2c_conj P_c) * (D_s, (sl2c_conj D_s)⁻¹) *
                       (P_c⁻¹, sl2c_conj P_c⁻¹) := by
      ext
      · simp [mul_assoc]
      · simp [mul_assoc]
    rw [h_eq_pair]
    rw [map_mul, map_mul]
  have h_val_mul : (spinorPhi (P_c * D_s * P_c⁻¹, (sl2c_conj (P_c * D_s * P_c⁻¹))⁻¹)).val.val =
    (spinorPhi (P_c, sl2c_conj P_c)).val.val *
        (spinorPhi (D_s, (sl2c_conj D_s)⁻¹)).val.val *
        (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val := by
    rw [h_mul1]
    rfl
  change _ = (spinorPhi (A_s, (sl2c_conj A_s)⁻¹)).val.val
  have h_A_s_def : A_s = P_c * D_s * P_c⁻¹ := rfl
  rw [h_A_s_def]
  rw [h_val_mul]
  rw [hL, hL_inv]
  rw [h_Ds]

lemma Z_re_im_eq_vec_to_spinor (z : Fin 4 → ℂ) :
  -(vec_to_spinor (fun k => -(z k).re)) -
      I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z := by
  ext i j
  dsimp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
  fin_cases i <;> fin_cases j <;> {
    simp only
    apply Complex.ext
    · simp only [add_re, add_im, sub_re, neg_re, neg_im, mul_re, mul_im,
        I_re, I_im, zero_re, zero_im, one_re, one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [add_re, add_im, sub_im, neg_re, neg_im, mul_re, mul_im,
        I_re, I_im, zero_re, zero_im, one_re, one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  }

lemma matrix_factor_action (P : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
  (I / 2) • (P * M * Pᴴ - (P * M * Pᴴ)ᴴ) = P * ((I / 2) • (M - Mᴴ)) * Pᴴ := by
  ext i j
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.sub_apply, conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

lemma exp_iM_action_eq_tube_F_diag_c (M : RealLorentzLieAlgebra)
    (P P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0)
    (_ : spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M)
    (_ : P.val = P_c.val * (diag_matrix c hc).val * P_c.val⁻¹)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)))
    (hM_eq : M.val = 2 • (L * M_D c * L_inv))
    (z : Fin 4 → ℂ) (hz_pos : (vec_to_spinor (fun k => -(z k).im)).PosDef) (s : ℝ) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsHermitian ∧ Y.PosDef ∧
      (vec_to_spinor (fun k => -((exp_iM (s • M) • z) k).im : Fin 4 → ℂ)) =
        P_c.val * tube_F_diag_c c X Y s * P_c.valᴴ ∧
      (vec_to_spinor (fun k => -(z k).im : Fin 4 → ℂ)) =
        P_c.val * tube_F_diag_c c X Y 0 * P_c.valᴴ ∧
      (vec_to_spinor (fun k => -((exp_iM M • z) k).im : Fin 4 → ℂ)) =
        P_c.val * tube_F_diag_c c X Y 1 * P_c.valᴴ := by
    let Z_re := vec_to_spinor (fun k => -(z k).re)
    let Z_im := vec_to_spinor (fun k => -(z k).im)
    let X := P_c⁻¹.val * Z_re * P_c⁻¹.valᴴ
    let Y := P_c⁻¹.val * Z_im * P_c⁻¹.valᴴ
    use X, Y
    have hZ_re_herm : Z_re.IsHermitian := by
      dsimp [Z_re]
      have h_eq : (fun k => -((z k).re : ℂ)) = (fun k => ((-(z k).re : ℝ) : ℂ)) := by
        ext k
        push_cast
        rfl
      rw [h_eq]
      rw [vec_to_spinor_eq_matrix]
      exact isHerm_two_by_two (-(z 0).re + -(z 3).re) (-(z 0).re - -(z 3).re)
        (((-(z 1).re : ℝ) : ℂ) - ((-(z 2).re : ℝ) : ℂ) * I)
    have hX_herm : X.IsHermitian := by
      dsimp [Matrix.IsHermitian, X]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      have h : Z_reᴴ = Z_re := hZ_re_herm
      rw [h, Matrix.mul_assoc]
    have hY_pos : Y.PosDef := by
      dsimp [Y]
      have h_det : (P_c⁻¹.val).det ≠ 0 := by
        have h := P_c⁻¹.property
        rw [h]
        exact one_ne_zero
      exact posdef_congruence Z_im P_c⁻¹.val h_det hz_pos
    refine ⟨hX_herm, hY_pos, ?_, ?_, ?_⟩
    · have h_Z : -(vec_to_spinor (fun k => -(z k).re)) -
          I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z :=
        Z_re_im_eq_vec_to_spinor z
      let D_s := diag_matrix (c_s_diag c s) (c_s_diag_ne_zero c s)
      let A_s := P_c * D_s * P_c⁻¹
      have h_exp := exp_iM_sM_spinorPhi M P_c c hc L L_inv hL hL_inv hM_eq s
      have h_action :
          (vec_to_spinor (fun k => -((exp_iM (s • M) • z) k).im : Fin 4 → ℂ)) =
          (I / 2) • (vec_to_spinor (exp_iM (s • M) • z) -
            (vec_to_spinor (exp_iM (s • M) • z))ᴴ) := by
        exact vec_to_spinor_im (exp_iM (s • M) • z)
      rw [h_action]
      have h_mulvec : vec_to_spinor (exp_iM (s • M) • z) =
          vec_to_spinor (mulVec (spinorPhi_matrix A_s (sl2c_conj A_s)⁻¹) z) := by
        change vec_to_spinor (mulVec ((exp_iM (s • M)).val.val) z) = _
        rw [h_exp]
        rfl
      rw [h_mulvec]
      have h_spinor_action := spinorPhi_matrix_action A_s ((sl2c_conj A_s)⁻¹) z
      rw [h_spinor_action]
      have h_transpose : ((sl2c_conj A_s)⁻¹).valᵀ = (A_s⁻¹.val)ᴴ := sl2c_conj_inv_transpose A_s
      rw [h_transpose]
      have h_A_Z_A_H := A_Z_A_H_eq P_c D_s (vec_to_spinor z)
      have h_A_s_def : A_s = P_c * D_s * P_c⁻¹ := rfl
      rw [h_A_s_def, h_A_Z_A_H]
      have h_subst : P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ = -X - I • Y := by
        dsimp [X, Y, Z_re, Z_im]
        rw [←h_Z]
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [h_subst]
      have h_factor := matrix_factor_action P_c.val (D_s.val * (-X - I • Y) * D_s⁻¹.valᴴ)
      rw [h_factor]
      have h_inner := diag_c_action_inner c hc s X Y hX_herm hY_pos.1
      rw [←h_inner]
      have h_herm_prod :
          (D_s.val * (-X - I • Y) * D_s⁻¹.valᴴ)ᴴ = D_s⁻¹.val * (-X - I • Y)ᴴ * D_s.valᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, ←Matrix.mul_assoc]
      rw [h_herm_prod]
    · have h_Z : -(vec_to_spinor (fun k => -(z k).re)) -
          I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z :=
        Z_re_im_eq_vec_to_spinor z
      let D_0 := diag_matrix (c_s_diag c 0) (c_s_diag_ne_zero c 0)
      have h_action_z : (vec_to_spinor (fun k => -(z k).im : Fin 4 → ℂ)) =
          (I / 2) • (vec_to_spinor z - (vec_to_spinor z)ᴴ) := by
        exact vec_to_spinor_im z
      rw [h_action_z]
      have h_z_id : vec_to_spinor z =
          P_c.val * (D_0.val * (P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ) *
            D_0⁻¹.valᴴ) * P_c.valᴴ := by
        have h_D0_id : D_0.val = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> {
            simp [D_0, diag_matrix, c_s_diag, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
          }
        have h_D0_inv_id : D_0⁻¹.valᴴ = 1 := by
          have h_inv : D_0⁻¹.val = 1 := by
            have hD0 : D_0 = 1 := Subtype.ext h_D0_id
            rw [hD0, inv_one]
            rfl
          rw [h_inv]
          exact conjTranspose_one
        rw [h_D0_id, h_D0_inv_id]
        simp only [Matrix.mul_one, Matrix.one_mul]
        have h_Pc_inv : P_c.val * P_c⁻¹.val = 1 := by
          have h : P_c * P_c⁻¹ = 1 := mul_inv_cancel P_c
          have h2 : (P_c * P_c⁻¹).val = (1 : SpecialLinearGroup (Fin 2) ℂ).val :=
            congrArg Subtype.val h
          exact h2
        have h_Pc_inv2 : P_c⁻¹.valᴴ * P_c.valᴴ = 1 := by
          calc
            P_c⁻¹.valᴴ * P_c.valᴴ = (P_c.val * P_c⁻¹.val)ᴴ := by rw [conjTranspose_mul]
            _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [h_Pc_inv]
            _ = 1 := conjTranspose_one
        rw [←Matrix.mul_assoc P_c.val, ←Matrix.mul_assoc P_c.val]
        rw [h_Pc_inv]
        simp only [Matrix.one_mul, Matrix.mul_assoc]
        rw [h_Pc_inv2, Matrix.mul_one]
      rw [h_z_id]
      have h_subst : P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ = -X - I • Y := by
        dsimp [X, Y, Z_re, Z_im]
        rw [←h_Z]
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [h_subst]
      have h_factor := matrix_factor_action P_c.val (D_0.val * (-X - I • Y) * D_0⁻¹.valᴴ)
      rw [h_factor]
      have h_inner := diag_c_action_inner c hc 0 X Y hX_herm hY_pos.1
      rw [←h_inner]
      have h_herm_prod :
          (D_0.val * (-X - I • Y) * D_0⁻¹.valᴴ)ᴴ = D_0⁻¹.val * (-X - I • Y)ᴴ * D_0.valᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, ←Matrix.mul_assoc]
      rw [h_herm_prod]
    · have h_Z : -(vec_to_spinor (fun k => -(z k).re)) -
          I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z :=
        Z_re_im_eq_vec_to_spinor z
      let D_1 := diag_matrix (c_s_diag c 1) (c_s_diag_ne_zero c 1)
      let A_1 := P_c * D_1 * P_c⁻¹
      have h_exp := exp_iM_sM_spinorPhi M P_c c hc L L_inv hL hL_inv hM_eq 1
      have h_action :
          (vec_to_spinor (fun k => -((exp_iM M • z) k).im : Fin 4 → ℂ)) =
          (I / 2) • (vec_to_spinor (exp_iM M • z) -
            (vec_to_spinor (exp_iM M • z))ᴴ) := by
        exact vec_to_spinor_im (exp_iM M • z)
      rw [h_action]
      have h_mulvec : vec_to_spinor (exp_iM M • z) =
          vec_to_spinor (mulVec (spinorPhi_matrix A_1 (sl2c_conj A_1)⁻¹) z) := by
        have h_1M : (1 : ℝ) • M = M := one_smul ℝ M
        have h_exp2 : (exp_iM M).val.val = (spinorPhi (A_1, (sl2c_conj A_1)⁻¹)).val.val := by
          calc (exp_iM M).val.val = (exp_iM ((1 : ℝ) • M)).val.val := by rw [h_1M]
               _ = (spinorPhi (A_1, (sl2c_conj A_1)⁻¹)).val.val := h_exp
        change vec_to_spinor (mulVec ((exp_iM M).val.val) z) = _
        rw [h_exp2]
        rfl
      rw [h_mulvec]
      have h_spinor_action := spinorPhi_matrix_action A_1 ((sl2c_conj A_1)⁻¹) z
      rw [h_spinor_action]
      have h_transpose : ((sl2c_conj A_1)⁻¹).valᵀ = (A_1⁻¹.val)ᴴ := sl2c_conj_inv_transpose A_1
      rw [h_transpose]
      have h_A_Z_A_H := A_Z_A_H_eq P_c D_1 (vec_to_spinor z)
      have h_A_1_def : A_1 = P_c * D_1 * P_c⁻¹ := rfl
      rw [h_A_1_def, h_A_Z_A_H]
      have h_subst : P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ = -X - I • Y := by
        dsimp [X, Y, Z_re, Z_im]
        rw [←h_Z]
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [h_subst]
      have h_factor := matrix_factor_action P_c.val (D_1.val * (-X - I • Y) * D_1⁻¹.valᴴ)
      rw [h_factor]
      have h_inner := diag_c_action_inner c hc 1 X Y hX_herm hY_pos.1
      rw [←h_inner]
      have h_herm_prod :
          (D_1.val * (-X - I • Y) * D_1⁻¹.valᴴ)ᴴ = D_1⁻¹.val * (-X - I • Y)ᴴ * D_1.valᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, ←Matrix.mul_assoc]
      rw [h_herm_prod]

lemma jordan_matrix_inv_val (z : ℂ) : (jordan_matrix z)⁻¹.val = (jordan_matrix (-z)).val := by
  have h1 : (jordan_matrix z).val * (jordan_matrix (-z)).val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan_matrix, J_mat, Matrix.mul_apply, Fin.sum_univ_two]
  have h : jordan_matrix z * jordan_matrix (-z) = 1 := Subtype.ext h1
  exact congrArg Subtype.val (inv_eq_of_mul_eq_one_right h)

lemma jordan_inner_gen (t : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (I / 2) • (J_mat t * (-X - I • Y) * (J_mat (-t))ᴴ - J_mat (-t) * (-X + I • Y) * (J_mat t)ᴴ) =
    !![ Y 0 0 + I * (star t * X 0 1 - t * X 1 0) - (t * star t) * Y 1 1, Y 0 1 - I * t * X 1 1;
        Y 1 0 + I * star t * X 1 1, Y 1 1 ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Matrix.of_apply]
    simp [J_mat]
    ring_nf
    simp only [Complex.I_sq]
    ring

lemma jordan_F00_herm (t : ℂ) (x01 x10 : ℂ) (h : x10 = star x01) :
    I * (star t * x01 - t * x10) = -2 * ((star t * x01).im : ℂ) := by
  subst h
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]; ring
  · simp [Complex.mul_re, Complex.mul_im]

lemma jordan_normsq_cast (b : ℂ) (s : ℝ) :
    ((s * b) * star (s * b)) = (s:ℂ)^2 * ((‖b‖:ℝ):ℂ)^2 := by
  have h := Complex.mul_conj b
  rw [Complex.normSq_eq_norm_sq] at h
  push_cast at h
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  linear_combination (s:ℂ)^2 * h

lemma jordan_inner_eq_tube (b : ℂ) (s : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (I / 2) • (J_mat (s * b) * (-X - I • Y) * (J_mat (-(s * b)))ᴴ -
      J_mat (-(s * b)) * (-X - I • Y)ᴴ * (J_mat (s * b))ᴴ) = tube_F_jordan_c b X Y s := by
  have hZ : (-X - I • Y)ᴴ = -X + I • Y := by
    rw [conjTranspose_sub, conjTranspose_neg, conjTranspose_smul]
    have hX_eq : Xᴴ = X := hX
    have hY_eq : Yᴴ = Y := hY
    rw [hX_eq, hY_eq, star_def, conj_I]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hZ, jordan_inner_gen]
  have hx10 : X 1 0 = star (X 0 1) := (congr_fun (congr_fun (show Xᴴ = X from hX) 1) 0).symm
  have h00 := jordan_F00_herm (s * b) (X 0 1) (X 1 0) hx10
  have hn := jordan_normsq_cast b s
  have him : (star ((s:ℂ) * b) * X 0 1).im = s * (star b * X 0 1).im := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [him] at h00
  rw [h00, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tube_F_jordan_c]; ring

lemma jordan_c_action_inner (b : ℂ) (s : ℝ) (Z_re Z_im : Matrix (Fin 2) (Fin 2) ℂ)
  (h_re : Z_re.IsHermitian) (h_im : Z_im.IsHermitian) :
  let D := jordan_matrix (s * b)
  let Z := -Z_re - I • Z_im
  (I / 2) • (D.val * Z * D⁻¹.valᴴ - D⁻¹.val * Zᴴ * D.valᴴ) = tube_F_jordan_c b Z_re Z_im s := by
  intros D Z
  rw [jordan_matrix_inv_val]
  exact jordan_inner_eq_tube b s Z_re Z_im h_re h_im

lemma exp_iM_sM_eq_jordan (M : RealLorentzLieAlgebra) (P_c : SpecialLinearGroup (Fin 2) ℂ)
    (a s_a : ℂ)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)))
    (hM_eq : M.val = 2 • (L * M_J (s_a * a) * L_inv)) (s : ℝ) :
    ((exp_iM (s • M)).val.val) =
      Matrix.map L (fun x => (x : ℂ)) *
        NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (s • M_J (s_a * a)) (fun x => (x : ℂ))) *
        Matrix.map L_inv (fun x => (x : ℂ)) := by
  have h_val : ((exp_iM (s • M)).val.val) =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) •
        Matrix.map (L * (s • M_J (s_a * a)) * L_inv) (fun x => (x : ℂ)))) := by
    change NormedSpace.exp (I • real_matrix_to_complex (s • M).val) = _
    have hM_s_val : (s • M).val = s • (2 • (L * M_J (s_a * a) * L_inv)) := by
      simp [hM_eq]
    rw [hM_s_val]
    have h_smul : L * (s • M_J (s_a * a)) * L_inv = s • (L * M_J (s_a * a) * L_inv) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h_smul]
    have h_eq : I • real_matrix_to_complex (s • (2 • (L * M_J (s_a * a) * L_inv))) =
        ((2 * Complex.I) : ℂ) •
          Matrix.map (s • (L * M_J (s_a * a) * L_inv)) (fun x => (x : ℂ)) := by
      ext k l
      simp only [real_matrix_to_complex, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      push_cast
      ring
    rw [h_eq]
  rw [h_val]
  have h_L_inv_eq := spinorPhi_S_matrix_to_M_aux_c P_c L hL L_inv hL_inv
  have h_symm := exp_conj_complex L (s • M_J (s_a * a)) L_inv h_L_inv_eq.1 h_L_inv_eq.2
  exact h_symm

lemma exp_iM_sM_spinorPhi_jordan (M : RealLorentzLieAlgebra)
    (P_c : SpecialLinearGroup (Fin 2) ℂ) (a s_a : ℂ)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)))
    (hM_eq : M.val = 2 • (L * M_J (s_a * a) * L_inv)) (s : ℝ) :
    let D_s := jordan_matrix (s * (s_a * a))
    let A_s := P_c * D_s * P_c⁻¹
    ((exp_iM (s • M)).val.val) = (spinorPhi (A_s, (sl2c_conj A_s)⁻¹)).val.val := by
  intros D_s A_s
  have h_exp := exp_iM_sM_eq_jordan M P_c a s_a L L_inv hL hL_inv hM_eq s
  rw [h_exp]
  have h_Ds := spinorPhi_S_matrix_to_M_jordan_s_exact (s_a * a) s
  have h_mul1 : spinorPhi (P_c * D_s * P_c⁻¹, (sl2c_conj (P_c * D_s * P_c⁻¹))⁻¹) =
    spinorPhi (P_c, sl2c_conj P_c) * spinorPhi (D_s, (sl2c_conj D_s)⁻¹) *
      spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹) := by
    have h_conj : sl2c_conj (P_c * D_s * P_c⁻¹) =
        sl2c_conj P_c * sl2c_conj D_s * sl2c_conj P_c⁻¹ := by
      rw [sl2c_conj_mul, sl2c_conj_mul]
    rw [h_conj]
    have h_inv1 : (sl2c_conj P_c * sl2c_conj D_s * sl2c_conj P_c⁻¹)⁻¹ =
        (sl2c_conj P_c⁻¹)⁻¹ * (sl2c_conj D_s)⁻¹ * (sl2c_conj P_c)⁻¹ := by
      group
    rw [h_inv1]
    have h_inv_P : (sl2c_conj P_c⁻¹)⁻¹ = sl2c_conj P_c := by
      rw [sl2c_conj_inv, inv_inv]
    rw [h_inv_P]
    have h_inv_P2 : (sl2c_conj P_c)⁻¹ = sl2c_conj P_c⁻¹ := by
      rw [sl2c_conj_inv]
    rw [h_inv_P2]
    have h_eq_pair : (P_c * D_s * P_c⁻¹, sl2c_conj P_c * (sl2c_conj D_s)⁻¹ * sl2c_conj P_c⁻¹) =
                     (P_c, sl2c_conj P_c) * (D_s, (sl2c_conj D_s)⁻¹) *
                       (P_c⁻¹, sl2c_conj P_c⁻¹) := by
      ext
      · simp [mul_assoc]
      · simp [mul_assoc]
    rw [h_eq_pair]
    rw [map_mul, map_mul]
  have h_val_mul : (spinorPhi (P_c * D_s * P_c⁻¹, (sl2c_conj (P_c * D_s * P_c⁻¹))⁻¹)).val.val =
    (spinorPhi (P_c, sl2c_conj P_c)).val.val *
        (spinorPhi (D_s, (sl2c_conj D_s)⁻¹)).val.val *
        (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val := by
    rw [h_mul1]
    rfl
  have h_step1 : Matrix.map L (fun x => (x : ℂ)) *
        NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (s • M_J (s_a * a)) (fun x => (x : ℂ))) *
        Matrix.map L_inv (fun x => (x : ℂ)) =
      (spinorPhi (P_c, sl2c_conj P_c)).val.val *
        (spinorPhi (D_s, (sl2c_conj D_s)⁻¹)).val.val *
        (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val := by
    rw [←h_Ds, ←hL, ←hL_inv]
  exact Eq.trans h_step1 h_val_mul.symm

lemma exp_iM_action_eq_tube_F_jordan_c (M : RealLorentzLieAlgebra)
    (P P_c : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (s_a : ℂ)
    (_ : s_a = 1 ∨ s_a = -1)
    (_ : spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M)
    (_ : P.val = P_c.val * !![s_a, a; 0, s_a] * P_c.val⁻¹)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ)))
    (hM_eq : M.val = 2 • (L * M_J (s_a * a) * L_inv))
    (z : Fin 4 → ℂ) (hz_pos : (vec_to_spinor (fun k => -(z k).im)).PosDef) (s : ℝ) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsHermitian ∧ Y.PosDef ∧
      (vec_to_spinor (fun k => -((exp_iM (s • M) • z) k).im : Fin 4 → ℂ)) =
        P_c.val * tube_F_jordan_c (s_a * a) X Y s * P_c.valᴴ ∧
      (vec_to_spinor (fun k => -(z k).im : Fin 4 → ℂ)) =
        P_c.val * tube_F_jordan_c (s_a * a) X Y 0 * P_c.valᴴ ∧
      (vec_to_spinor (fun k => -((exp_iM M • z) k).im : Fin 4 → ℂ)) =
        P_c.val * tube_F_jordan_c (s_a * a) X Y 1 * P_c.valᴴ := by
    let Z_re := vec_to_spinor (fun k => -(z k).re)
    let Z_im := vec_to_spinor (fun k => -(z k).im)
    let X := P_c⁻¹.val * Z_re * P_c⁻¹.valᴴ
    let Y := P_c⁻¹.val * Z_im * P_c⁻¹.valᴴ
    use X, Y
    have hZ_re_herm : Z_re.IsHermitian := by
      dsimp [Z_re]
      have h_eq : (fun k => -((z k).re : ℂ)) = (fun k => ((-(z k).re : ℝ) : ℂ)) := by
        ext k
        push_cast
        rfl
      rw [h_eq]
      rw [vec_to_spinor_eq_matrix]
      exact isHerm_two_by_two (-(z 0).re + -(z 3).re) (-(z 0).re - -(z 3).re)
        (((-(z 1).re : ℝ) : ℂ) - ((-(z 2).re : ℝ) : ℂ) * I)
    have hX_herm : X.IsHermitian := by
      dsimp [Matrix.IsHermitian, X]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      have h : Z_reᴴ = Z_re := hZ_re_herm
      rw [h, Matrix.mul_assoc]
    have hY_pos : Y.PosDef := by
      dsimp [Y]
      have h_det : (P_c⁻¹.val).det ≠ 0 := by
        have h := P_c⁻¹.property
        rw [h]
        exact one_ne_zero
      exact posdef_congruence Z_im P_c⁻¹.val h_det hz_pos
    refine ⟨hX_herm, hY_pos, ?_, ?_, ?_⟩
    · have h_Z : -(vec_to_spinor (fun k => -(z k).re)) -
          I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z :=
        Z_re_im_eq_vec_to_spinor z
      let D_s := jordan_matrix (s * (s_a * a))
      let A_s := P_c * D_s * P_c⁻¹
      have h_exp := exp_iM_sM_spinorPhi_jordan M P_c a s_a L L_inv hL hL_inv hM_eq s
      have h_action :
          (vec_to_spinor (fun k => -((exp_iM (s • M) • z) k).im : Fin 4 → ℂ)) =
          (I / 2) • (vec_to_spinor (exp_iM (s • M) • z) -
            (vec_to_spinor (exp_iM (s • M) • z))ᴴ) := by
        exact vec_to_spinor_im (exp_iM (s • M) • z)
      rw [h_action]
      have h_mulvec : vec_to_spinor (exp_iM (s • M) • z) =
          vec_to_spinor (mulVec (spinorPhi_matrix A_s (sl2c_conj A_s)⁻¹) z) := by
        have h_eq : vec_to_spinor (exp_iM (s • M) • z) =
          vec_to_spinor (mulVec ((exp_iM (s • M)).val.val) z) := rfl
        have h_exp2 : (exp_iM (s • M)).val.val =
          (spinorPhi (A_s, (sl2c_conj A_s)⁻¹)).val.val := h_exp
        have h_eq2 : vec_to_spinor (mulVec ((exp_iM (s • M)).val.val) z) =
          vec_to_spinor (mulVec ((spinorPhi (A_s, (sl2c_conj A_s)⁻¹)).val.val) z) := by
          rw [h_exp2]
        have h_eq3 : vec_to_spinor (mulVec ((spinorPhi (A_s, (sl2c_conj A_s)⁻¹)).val.val) z) =
          vec_to_spinor (mulVec (spinorPhi_matrix A_s (sl2c_conj A_s)⁻¹) z) := rfl
        exact h_eq.trans (h_eq2.trans h_eq3)
      rw [h_mulvec]
      have h_spinor_action := spinorPhi_matrix_action A_s ((sl2c_conj A_s)⁻¹) z
      rw [h_spinor_action]
      have h_transpose : ((sl2c_conj A_s)⁻¹).valᵀ = (A_s⁻¹.val)ᴴ := sl2c_conj_inv_transpose A_s
      rw [h_transpose]
      have h_A_Z_A_H := A_Z_A_H_eq P_c D_s (vec_to_spinor z)
      have h_A_s_def : A_s = P_c * D_s * P_c⁻¹ := rfl
      rw [h_A_s_def, h_A_Z_A_H]
      have h_subst : P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ = -X - I • Y := by
        dsimp [X, Y, Z_re, Z_im]
        rw [←h_Z]
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [h_subst]
      have h_factor := matrix_factor_action P_c.val (D_s.val * (-X - I • Y) * D_s⁻¹.valᴴ)
      rw [h_factor]
      have h_inner := jordan_c_action_inner (s_a * a) s X Y hX_herm hY_pos.1
      rw [←h_inner]
      have h_herm_prod :
          (D_s.val * (-X - I • Y) * D_s⁻¹.valᴴ)ᴴ = D_s⁻¹.val * (-X - I • Y)ᴴ * D_s.valᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, ←Matrix.mul_assoc]
      rw [h_herm_prod]
    · have h_Z : -(vec_to_spinor (fun k => -(z k).re)) -
          I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z :=
        Z_re_im_eq_vec_to_spinor z
      let D_0 := jordan_matrix ((0 : ℝ) * (s_a * a))
      have h_action_z : (vec_to_spinor (fun k => -(z k).im : Fin 4 → ℂ)) =
          (I / 2) • (vec_to_spinor z - (vec_to_spinor z)ᴴ) := by
        exact vec_to_spinor_im z
      rw [h_action_z]
      have h_z_id : vec_to_spinor z =
          P_c.val * (D_0.val * (P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ) *
            D_0⁻¹.valᴴ) * P_c.valᴴ := by
        have h_D0_id : D_0.val = 1 := by
          ext i j
          dsimp [D_0, jordan_matrix, J_mat]
          fin_cases i <;> fin_cases j <;> {
            simp [Matrix.cons_val_zero, zero_mul]
          }
        have h_D0_inv_id : D_0⁻¹.valᴴ = 1 := by
          have hD0 : D_0 = 1 := Subtype.ext h_D0_id
          rw [hD0, inv_one]
          exact conjTranspose_one
        rw [h_D0_id, h_D0_inv_id]
        simp only [Matrix.mul_one, Matrix.one_mul]
        have h_Pc_inv : P_c.val * P_c⁻¹.val = 1 := by
          have h : P_c * P_c⁻¹ = 1 := mul_inv_cancel P_c
          have h2 : (P_c * P_c⁻¹).val = (1 : SpecialLinearGroup (Fin 2) ℂ).val :=
            congrArg Subtype.val h
          exact h2
        have h_Pc_inv2 : P_c⁻¹.valᴴ * P_c.valᴴ = 1 := by
          calc
            P_c⁻¹.valᴴ * P_c.valᴴ = (P_c.val * P_c⁻¹.val)ᴴ := by rw [conjTranspose_mul]
            _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [h_Pc_inv]
            _ = 1 := conjTranspose_one
        rw [←Matrix.mul_assoc P_c.val, ←Matrix.mul_assoc P_c.val]
        rw [h_Pc_inv]
        simp only [Matrix.one_mul, Matrix.mul_assoc]
        rw [h_Pc_inv2, Matrix.mul_one]
      rw [h_z_id]
      have h_subst : P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ = -X - I • Y := by
        dsimp [X, Y, Z_re, Z_im]
        rw [←h_Z]
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [h_subst]
      have h_factor := matrix_factor_action P_c.val (D_0.val * (-X - I • Y) * D_0⁻¹.valᴴ)
      rw [h_factor]
      have h_inner := jordan_c_action_inner (s_a * a) 0 X Y hX_herm hY_pos.1
      rw [←h_inner]
      have h_herm_prod :
          (D_0.val * (-X - I • Y) * D_0⁻¹.valᴴ)ᴴ = D_0⁻¹.val * (-X - I • Y)ᴴ * D_0.valᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, ←Matrix.mul_assoc]
      rw [h_herm_prod]
    · have h_Z : -(vec_to_spinor (fun k => -(z k).re)) -
          I • (vec_to_spinor (fun k => -(z k).im)) = vec_to_spinor z :=
        Z_re_im_eq_vec_to_spinor z
      let D_1 := jordan_matrix ((1 : ℝ) * (s_a * a))
      let A_1 := P_c * D_1 * P_c⁻¹
      have h_exp := exp_iM_sM_spinorPhi_jordan M P_c a s_a L L_inv hL hL_inv hM_eq 1
      have h_action :
          (vec_to_spinor (fun k => -((exp_iM M • z) k).im : Fin 4 → ℂ)) =
          (I / 2) • (vec_to_spinor (exp_iM M • z) -
            (vec_to_spinor (exp_iM M • z))ᴴ) := by
        exact vec_to_spinor_im (exp_iM M • z)
      rw [h_action]
      have h_mulvec : vec_to_spinor (exp_iM M • z) =
          vec_to_spinor (mulVec (spinorPhi_matrix A_1 (sl2c_conj A_1)⁻¹) z) := by
        have h_1M : (1 : ℝ) • M = M := one_smul ℝ M
        have h_exp2 : (exp_iM M).val.val = (spinorPhi (A_1, (sl2c_conj A_1)⁻¹)).val.val := by
          calc (exp_iM M).val.val = (exp_iM ((1 : ℝ) • M)).val.val := by rw [h_1M]
               _ = (spinorPhi (A_1, (sl2c_conj A_1)⁻¹)).val.val := h_exp
        change vec_to_spinor (mulVec ((exp_iM M).val.val) z) = _
        rw [h_exp2]
        rfl
      rw [h_mulvec]
      have h_spinor_action := spinorPhi_matrix_action A_1 ((sl2c_conj A_1)⁻¹) z
      rw [h_spinor_action]
      have h_transpose : ((sl2c_conj A_1)⁻¹).valᵀ = (A_1⁻¹.val)ᴴ := sl2c_conj_inv_transpose A_1
      rw [h_transpose]
      have h_A_Z_A_H := A_Z_A_H_eq P_c D_1 (vec_to_spinor z)
      have h_A_1_def : A_1 = P_c * D_1 * P_c⁻¹ := rfl
      rw [h_A_1_def, h_A_Z_A_H]
      have h_subst : P_c⁻¹.val * vec_to_spinor z * P_c⁻¹.valᴴ = -X - I • Y := by
        dsimp [X, Y, Z_re, Z_im]
        rw [←h_Z]
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [h_subst]
      have h_factor := matrix_factor_action P_c.val (D_1.val * (-X - I • Y) * D_1⁻¹.valᴴ)
      rw [h_factor]
      have h_inner := jordan_c_action_inner (s_a * a) 1 X Y hX_herm hY_pos.1
      rw [←h_inner]
      have h_herm_prod :
          (D_1.val * (-X - I • Y) * D_1⁻¹.valᴴ)ᴴ = D_1⁻¹.val * (-X - I • Y)ᴴ * D_1.valᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, ←Matrix.mul_assoc]
      rw [h_herm_prod]
