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
import Math.Lorentz.Polar.MatrixExpContinuity

namespace Geometry.PolarDecomposition
open Complex Matrix Geometry Geometry.SpinorTopology Geometry.RealGivens Geometry.MatrixAnalysis
open scoped Matrix ComplexOrder

lemma continuous_givens_t_x_path (s : ℝ) :
    Continuous (fun t => RealGivens.givens_t_x (tx_path s t).1 (tx_path s t).2) := by
  dsimp [RealGivens.givens_t_x]
  apply continuous_matrix_4x4
  · exact (continuous_tx_path s).fst
  · exact (continuous_tx_path s).snd.neg
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_tx_path s).snd.neg
  · exact (continuous_tx_path s).fst
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma continuous_givens_t_x_inv_path (s : ℝ) :
    Continuous (fun t => RealGivens.givens_t_x (tx_path s t).1 (-(tx_path s t).2)) := by
  dsimp [RealGivens.givens_t_x]
  apply continuous_matrix_4x4
  · exact (continuous_tx_path s).fst
  · exact (continuous_tx_path s).snd.neg.neg
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_tx_path s).snd.neg.neg
  · exact (continuous_tx_path s).fst
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma RealGivens.givens_t_x_mul_inv_eq_one (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    RealGivens.givens_t_x c s * RealGivens.givens_t_x c (-s) = 1 := by
  ext i j
  dsimp [Matrix.mul_apply, dotProduct]
  have H1 : c * c + -(s * s) = 1 := by
    calc
      c * c + -(s * s) = c ^ 2 - s ^ 2 := by ring
      _ = 1 := h
  have H2 : -(s * s) + c * c = 1 := by
    calc
      -(s * s) + c * c = c ^ 2 - s ^ 2 := by ring
      _ = 1 := h
  fin_cases i <;> fin_cases j <;>
    simp [RealGivens.givens_t_x, Fin.sum_univ_four, H1, H2] <;> ring

noncomputable def givens_tx_path (s : ℝ) : ℝ → ProperOrthochronousLorentzGroup := fun t =>
  real_givens_pol (RealGivens.givens_t_x (tx_path s t).1 (tx_path s t).2)
    (IsRealGivens.tx _ _ (tx_path_sq s t) (tx_path_c_pos s t))

lemma givens_tx_path_continuous (s : ℝ) : Continuous (givens_tx_path s) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_givens_t_x_path s
  · have h_inv : Continuous (fun x => (RealGivens.givens_t_x (tx_path s x).1 (-(tx_path s x).2))) :=
      continuous_givens_t_x_inv_path s
    have Heq : (fun x => ((givens_tx_path s x).val).inv) =
        (fun x => (RealGivens.givens_t_x (tx_path s x).1 (-(tx_path s x).2))) := by
      funext x
      have h1 : ((givens_tx_path s x).val).val *
          RealGivens.givens_t_x (tx_path s x).1 (-(tx_path s x).2) = 1 :=
        RealGivens.givens_t_x_mul_inv_eq_one (tx_path s x).1 (tx_path s x).2 (tx_path_sq s x)
      have h2 : ((givens_tx_path s x).val).inv *
          (((givens_tx_path s x).val).val *
           RealGivens.givens_t_x (tx_path s x).1 (-(tx_path s x).2)) =
          ((givens_tx_path s x).val).inv * 1 := by rw [h1]
      rw [← Matrix.mul_assoc] at h2
      have h3 : ((givens_tx_path s x).val).inv * ((givens_tx_path s x).val).val = 1 :=
        ((givens_tx_path s x).val).inv_val
      rw [h3, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2.symm
    change Continuous (fun x => ((givens_tx_path s x).val).inv)
    rw [Heq]
    exact h_inv

lemma tx_joined (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) (hpos : c > 0) :
    Joined (real_givens_pol (RealGivens.givens_t_x c s) (IsRealGivens.tx c s h hpos)) 1 := by
  let p : Path (real_givens_pol (RealGivens.givens_t_x c s) (IsRealGivens.tx c s h hpos)) 1 := {
    toFun := fun t => givens_tx_path s (t : ℝ)
    continuous_toFun := Continuous.comp (givens_tx_path_continuous s) continuous_subtype_val
    source' := by
      ext i j
      change RealGivens.givens_t_x (tx_path s 0).1 (tx_path s 0).2 i j =
        RealGivens.givens_t_x c s i j
      have h0 := tx_path_0 c s h hpos
      rw [h0]
    target' := by
      ext i j
      change RealGivens.givens_t_x (tx_path s 1).1 (tx_path s 1).2 i j =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
      have h1 := tx_path_1 s
      rw [h1]
      fin_cases i <;> fin_cases j <;> simp [RealGivens.givens_t_x]
  }
  exact ⟨p⟩

lemma joined_mul {a b c d : ProperOrthochronousLorentzGroup}
    (h1 : Joined a b) (h2 : Joined c d) : Joined (a * c) (b * d) := by
  rcases h1 with ⟨p1⟩
  rcases h2 with ⟨p2⟩
  let p3 : Path (a * c) (b * d) := {
    toFun := fun t => p1 t * p2 t
    continuous_toFun := Continuous.mul p1.continuous p2.continuous
    source' := by simp
    target' := by simp
  }
  exact ⟨p3⟩

lemma real_givens_joined_to_id (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsRealGivens G) :
    Joined (real_givens_pol G hG) 1 := by
  induction hG with
  | xy c s h => exact xy_joined c s h
  | zx c s h => exact zx_joined c s h
  | tx c s h hpos => exact tx_joined c s h hpos
  | one =>
    have h_one : real_givens_pol 1 IsRealGivens.one = 1 := by
      apply Subtype.ext; apply Units.ext; rfl
    rw [h_one]
  | mul hA hB ihA ihB =>
    have h_prod : real_givens_pol _ (IsRealGivens.mul hA hB) =
        real_givens_pol _ hA * real_givens_pol _ hB := by
      apply Subtype.ext; apply Units.ext; rfl
    rw [h_prod]
    have H := joined_mul ihA ihB
    rw [mul_one] at H
    exact H

lemma det_xy (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (RealGivens.givens_xy c s).det = 1 := by
  have H : (RealGivens.givens_xy c s).det = c ^ 2 + s ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
      RealGivens.givens_xy, Fin.succAbove]
    ring
  rw [H, h]

lemma det_zx (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (RealGivens.givens_zx c s).det = 1 := by
  have H : (RealGivens.givens_zx c s).det = c ^ 2 + s ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
      RealGivens.givens_zx, Fin.succAbove]
    ring
  rw [H, h]

lemma det_t_x (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : (RealGivens.givens_t_x c s).det = 1 := by
  have H : (RealGivens.givens_t_x c s).det = c ^ 2 - s ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
      RealGivens.givens_t_x, Fin.succAbove]
    ring
  rw [H, h]

lemma IsRealGivens_det {G : Matrix (Fin 4) (Fin 4) ℝ} (h : IsRealGivens G) : Matrix.det G = 1 := by
  induction h with
  | xy c s hcs => exact det_xy c s hcs
  | zx c s hcs => exact det_zx c s hcs
  | tx c s hcs hpos => exact det_t_x c s hcs
  | one => exact Matrix.det_one
  | mul A B ihA ihB => simp [Matrix.det_mul, ihA, ihB]

lemma mul_lorentz_matrix {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * minkowskiMetricReal * A = minkowskiMetricReal)
    (hB : Bᵀ * minkowskiMetricReal * B = minkowskiMetricReal) :
    (A * B)ᵀ * minkowskiMetricReal * (A * B) = minkowskiMetricReal := by
  calc
    (A * B)ᵀ * minkowskiMetricReal * (A * B) = Bᵀ * (Aᵀ * minkowskiMetricReal * A) * B := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * minkowskiMetricReal * B := by rw [hA]
    _ = minkowskiMetricReal := hB

lemma givens_xy_lorentz (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (RealGivens.givens_xy c s)ᵀ * minkowskiMetricReal * RealGivens.givens_xy c s =
      minkowskiMetricReal :=
  RealGivens.givens_xy_is_lorentz c s hcs

lemma givens_zx_lorentz (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (RealGivens.givens_zx c s)ᵀ * minkowskiMetricReal * RealGivens.givens_zx c s =
      minkowskiMetricReal :=
  RealGivens.givens_zx_is_lorentz c s hcs

lemma givens_tx_lorentz (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) :
    (RealGivens.givens_t_x c s)ᵀ * minkowskiMetricReal * RealGivens.givens_t_x c s =
      minkowskiMetricReal :=
  RealGivens.givens_t_x_is_lorentz c s hcs

lemma IsRealGivens_lorentz_matrix {G : Matrix (Fin 4) (Fin 4) ℝ} (h : IsRealGivens G) :
    Gᵀ * minkowskiMetricReal * G = minkowskiMetricReal := by
  induction h with
  | xy c s hcs => exact givens_xy_lorentz c s hcs
  | zx c s hcs => exact givens_zx_lorentz c s hcs
  | tx c s hcs hpos => exact givens_tx_lorentz c s hcs
  | one => simp [Matrix.transpose_one]
  | mul A B ihA ihB => exact mul_lorentz_matrix ihA ihB

lemma isrealgivens_inv_exists_mul_left
    {A B A' B' : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A' * A = 1) (hB : B' * B = 1) :
    (B' * A') * (A * B) = 1 := by
  calc
    (B' * A') * (A * B) = B' * (A' * (A * B)) := Matrix.mul_assoc B' A' (A * B)
    _ = B' * ((A' * A) * B) := by rw [← Matrix.mul_assoc A' A B]
    _ = B' * (1 * B) := by rw [hA]
    _ = B' * B := by rw [Matrix.one_mul]
    _ = 1 := hB

lemma isrealgivens_inv_exists_mul_right
    {A B A' B' : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A * A' = 1) (hB : B * B' = 1) :
    (A * B) * (B' * A') = 1 := by
  calc
    (A * B) * (B' * A') = A * (B * (B' * A')) := Matrix.mul_assoc A B (B' * A')
    _ = A * ((B * B') * A') := by rw [← Matrix.mul_assoc B B' A']
    _ = A * (1 * A') := by rw [hB]
    _ = A * A' := by rw [Matrix.one_mul]
    _ = 1 := hA

lemma IsRealGivens_inv_exists {G : Matrix (Fin 4) (Fin 4) ℝ} (h : IsRealGivens G) :
    ∃ G', IsRealGivens G' ∧ G' * G = 1 ∧ G * G' = 1 := by
  induction h with
  | xy c s hcs =>
    use RealGivens.givens_xy c (-s)
    have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by
      calc
        c ^ 2 + (-s) ^ 2 = c ^ 2 + s ^ 2 := by ring
        _ = 1 := hcs
    refine ⟨IsRealGivens.xy c (-s) hcs', ?_, ?_⟩
    · have h1 : RealGivens.givens_xy c (-s) * RealGivens.givens_xy c (-(-s)) = 1 :=
        RealGivens.givens_xy_mul_inv_eq_one c (-s) hcs'
      have h2 : -(-s) = s := by ring
      rw [h2] at h1
      exact h1
    · exact RealGivens.givens_xy_mul_inv_eq_one c s hcs
  | zx c s hcs =>
    use RealGivens.givens_zx c (-s)
    have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by
      calc
        c ^ 2 + (-s) ^ 2 = c ^ 2 + s ^ 2 := by ring
        _ = 1 := hcs
    refine ⟨IsRealGivens.zx c (-s) hcs', ?_, ?_⟩
    · have h1 : RealGivens.givens_zx c (-s) * RealGivens.givens_zx c (-(-s)) = 1 :=
        RealGivens.givens_zx_mul_inv_eq_one c (-s) hcs'
      have h2 : -(-s) = s := by ring
      rw [h2] at h1
      exact h1
    · exact RealGivens.givens_zx_mul_inv_eq_one c s hcs
  | tx c s hcs hpos =>
    use RealGivens.givens_t_x c (-s)
    have hcs' : c ^ 2 - (-s) ^ 2 = 1 := by
      calc
        c ^ 2 - (-s) ^ 2 = c ^ 2 - s ^ 2 := by ring
        _ = 1 := hcs
    refine ⟨IsRealGivens.tx c (-s) hcs' hpos, ?_, ?_⟩
    · have h1 : RealGivens.givens_t_x c (-s) * RealGivens.givens_t_x c (-(-s)) = 1 :=
        RealGivens.givens_t_x_mul_inv_eq_one c (-s) hcs'
      have h2 : -(-s) = s := by ring
      rw [h2] at h1
      exact h1
    · exact RealGivens.givens_t_x_mul_inv_eq_one c s hcs
  | one =>
    use 1
    refine ⟨IsRealGivens.one, Matrix.mul_one 1, Matrix.one_mul 1⟩
  | mul A B ihA ihB =>
    rcases ihA with ⟨A', hA', hA'_mul, h_mul_A'⟩
    rcases ihB with ⟨B', hB', hB'_mul, h_mul_B'⟩
    use B' * A'
    refine ⟨IsRealGivens.mul hB' hA', ?_, ?_⟩
    · exact isrealgivens_inv_exists_mul_left hA'_mul hB'_mul
    · exact isrealgivens_inv_exists_mul_right h_mul_A' h_mul_B'

@[continuity] lemma continuous_real_to_complex_lorentz : Continuous real_to_complex_lorentz := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun R : ProperOrthochronousLorentzGroup => real_matrix_to_complex R.val.val)
    have hc_val : Continuous (fun R : ProperOrthochronousLorentzGroup => R.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact continuous_rmc.comp hc_val
  · change Continuous
        (fun R : ProperOrthochronousLorentzGroup => real_matrix_to_complex R⁻¹.val.val)
    have hc_inv : Continuous (fun R : ProperOrthochronousLorentzGroup => R⁻¹.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)
    exact continuous_rmc.comp hc_inv

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

noncomputable def su2ToSL2C (U : SU2) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨U.val, (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2⟩

lemma su2ToSL2C_injective : Function.Injective su2ToSL2C := by
  intro U V h
  apply Subtype.ext
  have h1 : (su2ToSL2C U).1 = (su2ToSL2C V).1 := by rw [h]
  exact h1

lemma su2ToSL2C_continuous : Continuous su2ToSL2C :=
  Continuous.subtype_mk continuous_subtype_val _

lemma diag_exp_det (w : ℂ) :
    (!![(Complex.exp w), (0:ℂ); 0, Complex.exp (-w)] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [det_fin_two]; simp [← Complex.exp_add]

noncomputable def diagExpSL2C (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(Complex.exp w), (0:ℂ); 0, Complex.exp (-w)], diag_exp_det w⟩

@[simp]
lemma diagExpSL2C_zero : diagExpSL2C 0 = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagExpSL2C, Complex.exp_zero]

@[simp]
lemma diagExpSL2C_val (w : ℂ) :
    (diagExpSL2C w : Matrix (Fin 2) (Fin 2) ℂ) =
    !![(Complex.exp w), (0:ℂ); 0, Complex.exp (-w)] := rfl

lemma diagExpSL2C_continuous : Continuous diagExpSL2C := by
  apply Continuous.subtype_mk _ _
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply]
  · exact Complex.continuous_exp.comp continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_exp.comp continuous_neg

lemma diagExpSL2C_joined_one (w : ℂ) :
    Joined (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) (diagExpSL2C w) :=
  sl2c_joined_one_diag w

noncomputable def boostHalfSL2C (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  diagExpSL2C (-(Complex.I * (θ : ℂ) / 2))

@[simp]
lemma boostHalfSL2C_zero : boostHalfSL2C 0 = 1 := by
  dsimp [boostHalfSL2C]
  have h : -(Complex.I * (0 : ℂ) / 2) = 0 := by simp
  rw [h]
  exact diagExpSL2C_zero

lemma boostHalfSL2C_val (θ : ℝ) :
    (boostHalfSL2C θ : Matrix (Fin 2) (Fin 2) ℂ) =
    !![Complex.exp (-(Complex.I * θ / 2)), (0:ℂ); 0, Complex.exp (Complex.I * θ / 2)] := by
  simp [boostHalfSL2C, diagExpSL2C]

lemma boostHalfSL2C_continuous : Continuous boostHalfSL2C := by
  apply diagExpSL2C_continuous.comp
  continuity

lemma diag_mul_matrix_mul_diag_trans (a d : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
  !![a, (0:ℂ); 0, d] * X * !![a, 0; 0, d]ᵀ =
  !![a * X 0 0 * a, a * X 0 1 * d;
     d * X 1 0 * a, d * X 1 1 * d] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (!![a, 0; 0, d] * X * !![a, 0; 0, d]ᵀ) 0 0 = a * X 0 0 * a
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.transpose_apply]
  · change (!![a, 0; 0, d] * X * !![a, 0; 0, d]ᵀ) 0 1 = a * X 0 1 * d
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.transpose_apply]
  · change (!![a, 0; 0, d] * X * !![a, 0; 0, d]ᵀ) 1 0 = d * X 1 0 * a
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.transpose_apply]
  · change (!![a, 0; 0, d] * X * !![a, 0; 0, d]ᵀ) 1 1 = d * X 1 1 * d
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.transpose_apply]

lemma spinor_action_diag (a d : ℂ) (x : Fin 4 → ℂ) :
  spinor_action !![a, 0; 0, d] !![a, 0; 0, d] x =
  ![ (a^2 * (x 0 + x 3) + d^2 * (x 0 - x 3)) / 2,
     a * d * x 1,
     a * d * x 2,
     (a^2 * (x 0 + x 3) - d^2 * (x 0 - x 3)) / 2 ] := by
  ext k
  rw [spinor_action, diag_mul_matrix_mul_diag_trans]
  fin_cases k
  · dsimp [spinor_to_vec, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    ring
  · dsimp [spinor_to_vec, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    ring
  · dsimp [spinor_to_vec, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    ring_nf
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hI]
    ring
  · dsimp [spinor_to_vec, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    ring

lemma complex_exp_identity_1 (θ : ℝ) :
    Complex.exp (-(Complex.I * ↑θ / 2)) ^ 2 = Complex.exp (-(Complex.I * ↑θ)) := by
  have : Complex.exp (-(Complex.I * ↑θ / 2)) ^ 2 =
      Complex.exp (-(Complex.I * ↑θ / 2)) * Complex.exp (-(Complex.I * ↑θ / 2)) := by ring
  rw [this, ← Complex.exp_add]; ring_nf

lemma complex_exp_identity_2 (θ : ℝ) :
    Complex.exp (Complex.I * ↑θ / 2) ^ 2 = Complex.exp (Complex.I * ↑θ) := by
  have : Complex.exp (Complex.I * ↑θ / 2) ^ 2 =
      Complex.exp (Complex.I * ↑θ / 2) * Complex.exp (Complex.I * ↑θ / 2) := by ring
  rw [this, ← Complex.exp_add]; ring_nf

lemma complex_exp_identity_3 (θ : ℝ) :
    Complex.exp (-(Complex.I * ↑θ / 2)) * Complex.exp (Complex.I * ↑θ / 2) = 1 := by
  rw [← Complex.exp_add]
  have : -(Complex.I * ↑θ / 2) + Complex.I * ↑θ / 2 = 0 := by ring
  rw [this]
  exact Complex.exp_zero

lemma complex_exp_identity_4 (θ : ℝ) :
    Complex.exp (Complex.I * ↑θ / 2) * Complex.exp (-(Complex.I * ↑θ / 2)) = 1 := by
  rw [← Complex.exp_add]
  have : Complex.I * ↑θ / 2 + -(Complex.I * ↑θ / 2) = 0 := by ring
  rw [this]
  exact Complex.exp_zero

lemma spinorPhi_boost_mulVec (θ : ℝ) (x : Fin 4 → ℂ) :
    mulVec (spinorPhi_matrix (boostHalfSL2C θ) (boostHalfSL2C θ)) x =
    ![↑(Real.cos θ) * x 0 + (-Complex.I * Real.sin θ) * x 3,
       x 1,
       x 2,
       (-Complex.I * Real.sin θ) * x 0 + ↑(Real.cos θ) * x 3] := by
  ext k
  rw [spinorPhi_matrix_mulVec]
  have hA : (boostHalfSL2C θ : Matrix (Fin 2) (Fin 2) ℂ) =
            !![Complex.exp (-(Complex.I * θ / 2)), (0:ℂ); 0, Complex.exp (Complex.I * θ / 2)] :=
    boostHalfSL2C_val θ
  rw [hA, spinor_action_diag]
  fin_cases k
  · dsimp
    rw [complex_exp_identity_1 θ, complex_exp_identity_2 θ]
    simp [Complex.cos, Complex.sin]
    ring_nf
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hI2]
    ring
  · dsimp
    rw [complex_exp_identity_3 θ]
    ring
  · dsimp
    rw [complex_exp_identity_3 θ]
    ring
  · dsimp
    rw [complex_exp_identity_1 θ, complex_exp_identity_2 θ]
    simp [Complex.cos, Complex.sin]
    ring_nf
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hI2]
    ring

lemma spinorPhi_boost_matrix (θ : ℝ) :
    spinorPhi_matrix (boostHalfSL2C θ) (boostHalfSL2C θ) = complex_boost_z θ := by
  apply matrix_eq_of_mulVec_eq
  intro x
  rw [spinorPhi_boost_mulVec]
  ext k
  rw [Matrix.mulVec_apply_eq_sum]
  fin_cases k
  · simp [complex_boost_z, Fin.sum_univ_four]
  · simp [complex_boost_z, Fin.sum_univ_four]
  · simp [complex_boost_z, Fin.sum_univ_four]
  · simp [complex_boost_z, Fin.sum_univ_four]

lemma spinorPhi_boost_val (θ : ℝ) :
    (spinorPhi (boostHalfSL2C θ, boostHalfSL2C θ)).val.val = complex_boost_z θ :=
  spinorPhi_boost_matrix θ

lemma spinorPhi_boost_continuous :
    Continuous (fun θ : ℝ => spinorPhi (boostHalfSL2C θ, boostHalfSL2C θ)) :=
  continuous_spinorPhi.comp (boostHalfSL2C_continuous.prodMk boostHalfSL2C_continuous)

@[simp]
lemma spinorPhi_boost_zero :
    spinorPhi (boostHalfSL2C (0:ℝ), boostHalfSL2C (0:ℝ)) = 1 := by
  have h : (boostHalfSL2C (0:ℝ), boostHalfSL2C (0:ℝ)) = (1, 1) := by
    simp [boostHalfSL2C_zero]
  rw [h]
  exact map_one spinorPhi

lemma spinorPhi_boost_joined (θ₀ : ℝ) :
    Joined (1 : SpecialSpecialComplexLorentzGroup)
           (spinorPhi (boostHalfSL2C θ₀, boostHalfSL2C θ₀)) := by
  refine ⟨⟨⟨fun t => spinorPhi (boostHalfSL2C ((t : ℝ) * θ₀),
                                  boostHalfSL2C ((t : ℝ) * θ₀)),
    spinorPhi_boost_continuous.comp (continuous_subtype_val.mul_const θ₀)⟩,
    ?_, ?_⟩⟩
  · change spinorPhi (boostHalfSL2C (0 * θ₀), boostHalfSL2C (0 * θ₀)) = 1
    rw [zero_mul, boostHalfSL2C_zero]
    exact map_one spinorPhi
  · change spinorPhi (boostHalfSL2C (1 * θ₀), boostHalfSL2C (1 * θ₀)) = _
    rw [one_mul]
lemma complex_lorentz_inv (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : Aᵀ * minkowskiMetric * A = minkowskiMetric) :
    A * (minkowskiMetric * Aᵀ * minkowskiMetric) = 1 ∧
      (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
  have h_minkowskiMetric_sq :
      minkowskiMetric * (minkowskiMetric : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]
  have h_left : (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
    have h1 : (minkowskiMetric * Aᵀ * minkowskiMetric) * A =
        minkowskiMetric * (Aᵀ * minkowskiMetric * A) := by
      simp [Matrix.mul_assoc]
    rw [h1, hA, h_minkowskiMetric_sq]
  have h_right : A * (minkowskiMetric * Aᵀ * minkowskiMetric) = 1 := mul_eq_one_comm.mpr h_left
  exact ⟨h_right, h_left⟩

noncomputable def complex_boost_z_sscl (θ : ℝ) : SpecialSpecialComplexLorentzGroup :=
  let M := complex_boost_z θ
  have hL := complex_boost_z_is_lorentz θ
  have hd := complex_boost_z_det θ
  let Minv := minkowskiMetric * Mᵀ * minkowskiMetric
  ⟨{ val := M,
     inv := Minv,
     val_inv := (complex_lorentz_inv M hL).1,
     inv_val := (complex_lorentz_inv M hL).2 },
   hL, hd⟩

lemma lorentz_zero_y (R : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1), (RealGivens.givens_xy c s * R) 2 0 = 0 := by
  let r_sq := R 1 0 ^ 2 + R 2 0 ^ 2
  by_cases hr : r_sq = 0
  · use 1, 0
    refine ⟨by norm_num, ?_⟩
    have h_r20 : R 2 0 = 0 := by
      have h1 : 0 ≤ R 1 0 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ R 2 0 ^ 2 := sq_nonneg _
      have h3 : R 2 0 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp h3
    simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h_r20]
  · have hr_pos : 0 < r_sq := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr)
    let r := Real.sqrt r_sq
    have hr_nz : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    let c := R 1 0 / r
    let s := -(R 2 0) / r
    use c, s
    refine ⟨?_, ?_⟩
    · calc
        c ^ 2 + s ^ 2 = (R 1 0 ^ 2) / (r ^ 2) + (-(R 2 0)) ^ 2 / (r ^ 2) := by ring
        _ = (R 1 0 ^ 2) / r_sq + (R 2 0 ^ 2) / r_sq := by
          congr 1
          · rw [Real.sq_sqrt (le_of_lt hr_pos)]
          · congr 1
            · exact neg_sq _
            · rw [Real.sq_sqrt (le_of_lt hr_pos)]
        _ = (R 1 0 ^ 2 + R 2 0 ^ 2) / r_sq := by ring
        _ = 1 := div_self hr
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, c, s]; ring

lemma lorentz_zero_z (R : Matrix (Fin 4) (Fin 4) ℝ) (hy : R 2 0 = 0) :
    ∃ (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1),
      (RealGivens.givens_zx c s * R) 3 0 = (0 : ℝ) ∧
      (RealGivens.givens_zx c s * R) 2 0 = (0 : ℝ) := by
  let r_sq := R 1 0 ^ 2 + R 3 0 ^ 2
  by_cases hr : r_sq = 0
  · use 1, 0
    refine ⟨by norm_num, ?_, ?_⟩
    · have h_r30 : R 3 0 = 0 := by
        have h1 : 0 ≤ R 1 0 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ R 3 0 ^ 2 := sq_nonneg _
        have h3 : R 3 0 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h_r30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, hy]
  · have hr_pos : 0 < r_sq := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr)
    let r := Real.sqrt r_sq
    have hr_nz : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    let c := R 1 0 / r
    let s := R 3 0 / r
    use c, s
    refine ⟨?_, ?_, ?_⟩
    · calc
        c ^ 2 + s ^ 2 = (R 1 0 ^ 2) / (r ^ 2) + (R 3 0) ^ 2 / (r ^ 2) := by ring
        _ = (R 1 0 ^ 2) / r_sq + (R 3 0 ^ 2) / r_sq := by
          congr 1
          · rw [Real.sq_sqrt (le_of_lt hr_pos)]
          · congr 1
            · rw [Real.sq_sqrt (le_of_lt hr_pos)]
        _ = (R 1 0 ^ 2 + R 3 0 ^ 2) / r_sq := by ring
        _ = 1 := div_self hr
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, c, s]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, hy]

lemma lorentz_reduce_t (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h_lorentz : Rᵀ * minkowskiMetricReal * R = minkowskiMetricReal)
    (h_ortho : R 0 0 > 0)
    (hy : R 2 0 = 0) (hz : R 3 0 = 0) :
    ∃ (c s : ℝ) (_ : c ^ 2 - s ^ 2 = 1) (_ : c > 0),
      (RealGivens.givens_t_x c s * R) 1 0 = 0 ∧ (RealGivens.givens_t_x c s * R) 2 0 = 0 ∧
      (RealGivens.givens_t_x c s * R) 3 0 = 0 ∧ (RealGivens.givens_t_x c s * R) 0 0 = 1 := by
  let c := R 0 0
  let s := R 1 0
  use c, s
  have h_M00 : (Rᵀ * minkowskiMetricReal * R) 0 0 = 1 := by rw [h_lorentz]; rfl
  have h_eq :
      (Rᵀ * minkowskiMetricReal * R) 0 0 = R 0 0 ^ 2 - R 1 0 ^ 2 - R 2 0 ^ 2 - R 3 0 ^ 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetricReal]
    ring
  have h_eq2 : R 0 0 ^ 2 - R 1 0 ^ 2 = 1 := by
    calc
      R 0 0 ^ 2 - R 1 0 ^ 2 = R 0 0 ^ 2 - R 1 0 ^ 2 - R 2 0 ^ 2 - R 3 0 ^ 2 := by rw [hy, hz]; ring
      _ = (Rᵀ * minkowskiMetricReal * R) 0 0 := h_eq.symm
      _ = 1 := h_M00
  refine ⟨h_eq2, h_ortho, ?_, ?_, ?_, ?_⟩
  · simp [RealGivens.givens_t_x, Matrix.mul_apply, Fin.sum_univ_four, c, s]; ring
  · simp [RealGivens.givens_t_x, Matrix.mul_apply, Fin.sum_univ_four, hy]
  · simp [RealGivens.givens_t_x, Matrix.mul_apply, Fin.sum_univ_four, hz]
  · simp [RealGivens.givens_t_x, Matrix.mul_apply, Fin.sum_univ_four, c, s]
    linear_combination h_eq2

lemma lorentz_row_zero (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h_lorentz : Rᵀ * minkowskiMetricReal * R = minkowskiMetricReal)
    (h00 : R 0 0 = 1) (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h30 : R 3 0 = 0) :
    R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 0 3 = 0 := by
  have h_01 : (Rᵀ * minkowskiMetricReal * R) 0 1 = 0 := by rw [h_lorentz]; rfl
  have h_02 : (Rᵀ * minkowskiMetricReal * R) 0 2 = 0 := by rw [h_lorentz]; rfl
  have h_03 : (Rᵀ * minkowskiMetricReal * R) 0 3 = 0 := by rw [h_lorentz]; rfl
  have eq_01 :
      (Rᵀ * minkowskiMetricReal * R) 0 1 =
        R 0 0 * R 0 1 - R 1 0 * R 1 1 - R 2 0 * R 2 1 - R 3 0 * R 3 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetricReal]
    ring
  have eq_02 :
      (Rᵀ * minkowskiMetricReal * R) 0 2 =
        R 0 0 * R 0 2 - R 1 0 * R 1 2 - R 2 0 * R 2 2 - R 3 0 * R 3 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetricReal]
    ring
  have eq_03 :
      (Rᵀ * minkowskiMetricReal * R) 0 3 =
        R 0 0 * R 0 3 - R 1 0 * R 1 3 - R 2 0 * R 2 3 - R 3 0 * R 3 3 := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetricReal]
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      R 0 1 = R 0 0 * R 0 1 - R 1 0 * R 1 1 - R 2 0 * R 2 1 - R 3 0 * R 3 1 := by
                rw [h00, h10, h20, h30]; ring
      _ = (Rᵀ * minkowskiMetricReal * R) 0 1 := eq_01.symm
      _ = 0 := h_01
  · calc
      R 0 2 = R 0 0 * R 0 2 - R 1 0 * R 1 2 - R 2 0 * R 2 2 - R 3 0 * R 3 2 := by
                rw [h00, h10, h20, h30]; ring
      _ = (Rᵀ * minkowskiMetricReal * R) 0 2 := eq_02.symm
      _ = 0 := h_02
  · calc
      R 0 3 = R 0 0 * R 0 3 - R 1 0 * R 1 3 - R 2 0 * R 2 3 - R 3 0 * R 3 3 := by
                rw [h00, h10, h20, h30]; ring
      _ = (Rᵀ * minkowskiMetricReal * R) 0 3 := eq_03.symm
      _ = 0 := h_03

lemma lorentz_zero_y_col3 (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : R 0 0 = 1) (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h30 : R 3 0 = 0)
    (_ : R 0 1 = 0) (_ : R 0 2 = 0) (_ : R 0 3 = 0) :
    ∃ (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1), (RealGivens.givens_xy c s * R) 2 3 = 0 ∧
    (RealGivens.givens_xy c s * R) 1 0 = 0 ∧ (RealGivens.givens_xy c s * R) 2 0 = 0 ∧
    (RealGivens.givens_xy c s * R) 0 0 = 1 ∧ (RealGivens.givens_xy c s * R) 3 0 = 0 := by
  let r_sq := R 1 3 ^ 2 + R 2 3 ^ 2
  by_cases hr : r_sq = 0
  · use 1, 0
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · have h_r23 : R 2 3 = 0 := by
        have h1 : 0 ≤ R 1 3 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ R 2 3 ^ 2 := sq_nonneg _
        have h3 : R 2 3 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h_r23]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h00, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h30]
  · have hr_pos : 0 < r_sq := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr)
    let r := Real.sqrt r_sq
    have hr_nz : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    let c := R 1 3 / r
    let s := -(R 2 3) / r
    use c, s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        c ^ 2 + s ^ 2 = (R 1 3 ^ 2) / (r ^ 2) + (R 2 3) ^ 2 / (r ^ 2) := by ring
        _ = (R 1 3 ^ 2) / r_sq + (R 2 3 ^ 2) / r_sq := by
          congr 1
          · rw [Real.sq_sqrt (le_of_lt hr_pos)]
          · congr 1
            · rw [Real.sq_sqrt (le_of_lt hr_pos)]
        _ = (R 1 3 ^ 2 + R 2 3 ^ 2) / r_sq := by ring
        _ = 1 := div_self hr
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, c, s]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h00, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h30]

lemma lorentz_zero_x_col3 (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h_lorentz : Rᵀ * minkowskiMetricReal * R = minkowskiMetricReal)
    (h00 : R 0 0 = 1) (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h30 : R 3 0 = 0)
    (h03 : R 0 3 = 0) (h23 : R 2 3 = 0) :
    ∃ (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1), (RealGivens.givens_zx c s * R) 1 3 = 0 ∧
    (RealGivens.givens_zx c s * R) 1 0 = 0 ∧ (RealGivens.givens_zx c s * R) 2 0 = 0 ∧
    (RealGivens.givens_zx c s * R) 0 0 = 1 ∧ (RealGivens.givens_zx c s * R) 3 0 = 0 ∧
    (RealGivens.givens_zx c s * R) 2 3 = 0 ∧ (RealGivens.givens_zx c s * R) 3 3 = 1 := by
  let r_sq := R 1 3 ^ 2 + R 3 3 ^ 2
  by_cases hr : r_sq = 0
  · use 1, 0
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h_r13 : R 1 3 = 0 := by
        have h1 : 0 ≤ R 1 3 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ R 3 3 ^ 2 := sq_nonneg _
        have h3 : R 1 3 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h_r13]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h10, h30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h00]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h10, h30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h23]
    · have h_eq : (Rᵀ * minkowskiMetricReal * R) 3 3 = -1 := by rw [h_lorentz]; rfl
      have h_eq2 : (Rᵀ * minkowskiMetricReal * R) 3 3 =
          R 0 3 ^ 2 - R 1 3 ^ 2 - R 2 3 ^ 2 - R 3 3 ^ 2 := by
        simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetricReal]
        ring
      have h_eq3 : R 1 3 ^ 2 + R 3 3 ^ 2 = 1 := by
        calc
          R 1 3 ^ 2 + R 3 3 ^ 2 =
            -(R 0 3 ^ 2 - R 1 3 ^ 2 - R 2 3 ^ 2 - R 3 3 ^ 2) := by rw [h03, h23]; ring
          _ = -((Rᵀ * minkowskiMetricReal * R) 3 3) := by rw [h_eq2]
          _ = -(-1) := by rw [h_eq]
          _ = 1 := by norm_num
      have h_contra : (0 : ℝ) = 1 := by
        calc
          0 = r_sq := hr.symm
          _ = R 1 3 ^ 2 + R 3 3 ^ 2 := rfl
          _ = 1 := h_eq3
      exact False.elim (by linarith)
  · have hr_pos : 0 < r_sq := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr)
    let r := Real.sqrt r_sq
    have hr_nz : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    let c := R 3 3 / r
    let s := -(R 1 3) / r
    use c, s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        c ^ 2 + s ^ 2 = (R 3 3 ^ 2) / (r ^ 2) + (R 1 3) ^ 2 / (r ^ 2) := by ring
        _ = (R 3 3 ^ 2) / r_sq + (R 1 3 ^ 2) / r_sq := by
          congr 1
          · rw [Real.sq_sqrt (le_of_lt hr_pos)]
          · congr 1
            · rw [Real.sq_sqrt (le_of_lt hr_pos)]
        _ = (R 1 3 ^ 2 + R 3 3 ^ 2) / r_sq := by ring
        _ = 1 := div_self hr
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, c, s]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h10, h30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h00]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h10, h30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h23]
    · have h_eq : (Rᵀ * minkowskiMetricReal * R) 3 3 = -1 := by rw [h_lorentz]; rfl
      have h_eq2 : (Rᵀ * minkowskiMetricReal * R) 3 3 =
          R 0 3 ^ 2 - R 1 3 ^ 2 - R 2 3 ^ 2 - R 3 3 ^ 2 := by
        simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetricReal]
        ring
      have h_eq3 : R 1 3 ^ 2 + R 3 3 ^ 2 = 1 := by
        calc
          R 1 3 ^ 2 + R 3 3 ^ 2 =
            -(R 0 3 ^ 2 - R 1 3 ^ 2 - R 2 3 ^ 2 - R 3 3 ^ 2) := by rw [h03, h23]; ring
          _ = -((Rᵀ * minkowskiMetricReal * R) 3 3) := by rw [h_eq2]
          _ = -(-1) := by rw [h_eq]
          _ = 1 := by norm_num
      have h_r_sq : r_sq = 1 := h_eq3
      have h_r : r = 1 := by
        dsimp [r]
        rw [h_r_sq, Real.sqrt_one]
      have h_step : -(s * R 1 3) + c * R 3 3 = 1 := by
        dsimp [s, c]
        have h_s : -(-R 1 3 / r * R 1 3) + R 3 3 / r * R 3 3 =
            (R 1 3 ^ 2 + R 3 3 ^ 2) / r := by ring
        rw [h_s, h_eq3, h_r]
        norm_num
      simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_zx, h_step]

lemma lorentz_zero_y_col1 (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : R 0 0 = 1) (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h30 : R 3 0 = 0)
    (_ : R 0 1 = 0) :
    ∃ (c s : ℝ) (_ : c ^ 2 + s ^ 2 = 1), (RealGivens.givens_xy c s * R) 2 1 = 0 ∧
    (RealGivens.givens_xy c s * R) 1 0 = 0 ∧ (RealGivens.givens_xy c s * R) 2 0 = 0 ∧
    (RealGivens.givens_xy c s * R) 0 0 = 1 ∧ (RealGivens.givens_xy c s * R) 3 0 = 0 ∧
    (RealGivens.givens_xy c s * R) 3 3 = R 3 3 ∧
    (RealGivens.givens_xy c s * R) 1 3 = c * R 1 3 - s * R 2 3 ∧
    (RealGivens.givens_xy c s * R) 2 3 = s * R 1 3 + c * R 2 3 ∧
    0 ≤ (RealGivens.givens_xy c s * R) 1 1 := by
  let r_sq := R 1 1 ^ 2 + R 2 1 ^ 2
  by_cases hr : r_sq = 0
  · use 1, 0
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h_r21 : R 2 1 = 0 := by
        have h1 : 0 ≤ R 1 1 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ R 2 1 ^ 2 := sq_nonneg _
        have h3 : R 2 1 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h_r21]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h00, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]
    · have h11 : R 1 1 = 0 := by
        have h1 : 0 ≤ R 1 1 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ R 2 1 ^ 2 := sq_nonneg _
        have h3 : R 1 1 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h11]
  · have hr_pos : 0 < r_sq := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr)
    let r := Real.sqrt r_sq
    have hr_nz : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    let c := R 1 1 / r
    let s := -(R 2 1) / r
    use c, s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        c ^ 2 + s ^ 2 = (R 1 1 ^ 2) / (r ^ 2) + (R 2 1) ^ 2 / (r ^ 2) := by ring
        _ = (R 1 1 ^ 2) / r_sq + (R 2 1 ^ 2) / r_sq := by
          congr 1
          · rw [Real.sq_sqrt (le_of_lt hr_pos)]
          · congr 1
            · rw [Real.sq_sqrt (le_of_lt hr_pos)]
        _ = (R 1 1 ^ 2 + R 2 1 ^ 2) / r_sq := by ring
        _ = 1 := div_self hr
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, c, s]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h00, h10, h20]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy, h30]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]
    · have h_eval : (RealGivens.givens_xy c s * R) 1 1 = c * R 1 1 - s * R 2 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_four, RealGivens.givens_xy]; ring
      have h_r : c * R 1 1 - s * R 2 1 = r := by
        dsimp [s, c]
        calc
          (R 1 1 / r) * R 1 1 - (-(R 2 1) / r) * R 2 1 = (R 1 1 ^ 2 + R 2 1 ^ 2) / r := by ring
          _ = r_sq / r := by rfl
          _ = r_sq / Real.sqrt r_sq := by rfl
          _ = Real.sqrt r_sq := by
                rw [div_eq_iff hr_nz]; exact (Real.mul_self_sqrt (le_of_lt hr_pos)).symm
      have h_sqrt : 0 ≤ r := Real.sqrt_nonneg _
      rw [h_eval]
      linarith

lemma lorentz_M6_eq_one (M6 : Matrix (Fin 4) (Fin 4) ℝ)
    (hM6_lorentz : M6ᵀ * minkowskiMetricReal * M6 = minkowskiMetricReal)
    (h_det : Matrix.det M6 = 1)
    (h00 : M6 0 0 = 1) (h10 : M6 1 0 = 0) (h20 : M6 2 0 = 0) (h30 : M6 3 0 = 0)
    (h33 : M6 3 3 = 1) (h13 : M6 1 3 = 0) (h23 : M6 2 3 = 0) (h03 : M6 0 3 = 0)
    (h21 : M6 2 1 = 0)
    (h11_pos : 0 ≤ M6 1 1) : M6 = 1 := by
  have eq01 : (M6ᵀ * minkowskiMetricReal * M6) 0 1 = minkowskiMetricReal 0 1 := by rw [hM6_lorentz]
  have eq02 : (M6ᵀ * minkowskiMetricReal * M6) 0 2 = minkowskiMetricReal 0 2 := by rw [hM6_lorentz]
  have eq31 : (M6ᵀ * minkowskiMetricReal * M6) 3 1 = minkowskiMetricReal 3 1 := by rw [hM6_lorentz]
  have eq32 : (M6ᵀ * minkowskiMetricReal * M6) 3 2 = minkowskiMetricReal 3 2 := by rw [hM6_lorentz]
  have eq11 : (M6ᵀ * minkowskiMetricReal * M6) 1 1 = minkowskiMetricReal 1 1 := by rw [hM6_lorentz]
  have eq12 : (M6ᵀ * minkowskiMetricReal * M6) 1 2 = minkowskiMetricReal 1 2 := by rw [hM6_lorentz]
  simp only [minkowskiMetricReal, Matrix.of_apply, Fin.isValue, Matrix.mul_apply,
    transpose_apply, cons_val', cons_val_fin_one, Fin.sum_univ_four, h00, cons_val_zero,
    one_mul, h10, cons_val_one, zero_mul, add_zero, h20, cons_val, h30, h33, h13, h23,
    h03, h21, mul_zero, mul_one] at eq01 eq02 eq31 eq32 eq11 eq12
  have h01 : M6 0 1 = 0 := by linarith
  have h02 : M6 0 2 = 0 := by linarith
  have h31 : M6 3 1 = 0 := by linarith
  have h32 : M6 3 2 = 0 := by linarith
  have h11_sq : M6 1 1 ^ 2 = 1 := by
    calc
      M6 1 1 ^ 2 = M6 1 1 ^ 2 - M6 0 1 ^ 2 + M6 3 1 ^ 2 := by rw [h01, h31]; ring
      _ = 1 := by linarith
  have h11 : M6 1 1 = 1 := by nlinarith [h11_sq, h11_pos]
  have h12 : M6 1 2 = 0 := by
    calc
      M6 1 2 = M6 1 1 * M6 1 2 := by rw [h11]; ring
      _ = M6 1 1 * M6 1 2 - M6 0 1 * M6 0 2 + M6 3 1 * M6 3 2 := by rw [h01, h31, h02, h32]; ring
      _ = 0 := by linarith [eq12]
  have h_m6_diag : M6 = Matrix.diagonal ![1, 1, M6 2 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h23, h30, h31, h32, h33]
  have h22 : M6 2 2 = 1 := by
    have h_det_calc : Matrix.det M6 = M6 2 2 := by
      rw [h_m6_diag, det_diagonal]
      simp [Fin.prod_univ_four]
    rw [← h_det_calc]
    exact h_det
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

lemma givens_xy_row0 (c s : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
  (RealGivens.givens_xy c s * M) 0 j = M 0 j := by
  simp [RealGivens.givens_xy, Matrix.mul_apply, Fin.sum_univ_four]

lemma givens_zx_row0 (c s : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
  (RealGivens.givens_zx c s * M) 0 j = M 0 j := by
  simp [RealGivens.givens_zx, Matrix.mul_apply, Fin.sum_univ_four]

lemma proper_lorentz_reduce_to_id (R : ProperOrthochronousLorentzGroup) :
    ∃ G, IsRealGivens G ∧ G * R.val.val = 1 := by
  let M := R.val.val
  have hM_lorentz : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal := R.property.1
  have hM_det : Matrix.det M = 1 := R.property.2.1
  have hM_00 : 0 < M 0 0 := R.property.2.2
  rcases lorentz_zero_y M with ⟨c1, s1, h1, h_y0⟩
  let G1 := RealGivens.givens_xy c1 s1
  let M1 := G1 * M
  have hG1 : IsRealGivens G1 := IsRealGivens.xy c1 s1 h1
  have hM1_lorentz : M1ᵀ * minkowskiMetricReal * M1 = minkowskiMetricReal :=
    mul_lorentz_matrix (IsRealGivens_lorentz_matrix hG1) hM_lorentz
  rcases lorentz_zero_z M1 h_y0 with ⟨c2, s2, h2, h_z0, h_y0_2⟩
  let G2 := RealGivens.givens_zx c2 s2
  let M2 := G2 * M1
  have hG2 : IsRealGivens G2 := IsRealGivens.zx c2 s2 h2
  have hM2_lorentz : M2ᵀ * minkowskiMetricReal * M2 = minkowskiMetricReal :=
    mul_lorentz_matrix (IsRealGivens_lorentz_matrix hG2) hM1_lorentz
  have hM1_00 : M1 0 0 = M 0 0 := givens_xy_row0 c1 s1 M 0
  have hM2_00 : M2 0 0 = M1 0 0 := givens_zx_row0 c2 s2 M1 0
  have hM2_00_pos : 0 < M2 0 0 := by
    rw [hM2_00, hM1_00]
    exact hM_00
  rcases lorentz_reduce_t M2 hM2_lorentz hM2_00_pos h_y0_2 h_z0 with ⟨c3, s3, h3, hpos3, h_x0⟩
  let G3 := RealGivens.givens_t_x c3 s3
  let M3 := G3 * M2
  have hG3 : IsRealGivens G3 := IsRealGivens.tx c3 s3 h3 hpos3
  have h_m3_10 : M3 1 0 = 0 := h_x0.1
  have h_m3_20 : M3 2 0 = 0 := h_x0.2.1
  have h_m3_30 : M3 3 0 = 0 := h_x0.2.2.1
  have h_m3_00 : M3 0 0 = 1 := h_x0.2.2.2
  have hM3_lorentz : M3ᵀ * minkowskiMetricReal * M3 = minkowskiMetricReal :=
    mul_lorentz_matrix (IsRealGivens_lorentz_matrix hG3) hM2_lorentz
  rcases lorentz_row_zero M3 hM3_lorentz h_m3_00 h_m3_10 h_m3_20 h_m3_30 with
    ⟨h_m3_01, h_m3_02, h_m3_03⟩
  rcases lorentz_zero_y_col3 M3 h_m3_00 h_m3_10 h_m3_20 h_m3_30 h_m3_01 h_m3_02 h_m3_03 with
    ⟨c4, s4, h4, h_y3, h_m4_10, h_m4_20, h_m4_00, h_m4_30⟩
  let G4 := RealGivens.givens_xy c4 s4
  let M4 := G4 * M3
  have hG4 : IsRealGivens G4 := IsRealGivens.xy c4 s4 h4
  have hM4_lorentz : M4ᵀ * minkowskiMetricReal * M4 = minkowskiMetricReal :=
    mul_lorentz_matrix (IsRealGivens_lorentz_matrix hG4) hM3_lorentz
  have h_m4_03 : M4 0 3 = 0 := by
    change (G4 * M3) 0 3 = 0
    rw [givens_xy_row0 c4 s4 M3 3, h_m3_03]
  rcases lorentz_zero_x_col3 M4 hM4_lorentz h_m4_00 h_m4_10 h_m4_20 h_m4_30 h_m4_03 h_y3 with
    ⟨c5, s5, h5, h_x3, h_m5_10, h_m5_20, h_m5_00, h_m5_30, h_m5_23, h_m5_33⟩
  let G5 := RealGivens.givens_zx c5 s5
  let M5 := G5 * M4
  have hG5 : IsRealGivens G5 := IsRealGivens.zx c5 s5 h5
  have hM5_lorentz : M5ᵀ * minkowskiMetricReal * M5 = minkowskiMetricReal :=
    mul_lorentz_matrix (IsRealGivens_lorentz_matrix hG5) hM4_lorentz
  have h_m5_01 : M5 0 1 = 0 := by
    change (G5 * M4) 0 1 = 0
    rw [givens_zx_row0 c5 s5 M4 1]
    change (G4 * M3) 0 1 = 0
    rw [givens_xy_row0 c4 s4 M3 1, h_m3_01]
  rcases lorentz_zero_y_col1 M5 h_m5_00 h_m5_10 h_m5_20 h_m5_30 h_m5_01 with
    ⟨c6, s6, h6, h_y1, h_m6_10, h_m6_20, h_m6_00, h_m6_30, h_m6_33, h_m6_13, h_m6_23, h11_pos⟩
  let G6 := RealGivens.givens_xy c6 s6
  let M6 := G6 * M5
  have hG6 : IsRealGivens G6 := IsRealGivens.xy c6 s6 h6
  have h_m6_id : M6 = 1 := by
    have hM6_lorentz : M6ᵀ * minkowskiMetricReal * M6 = minkowskiMetricReal :=
      mul_lorentz_matrix (IsRealGivens_lorentz_matrix hG6) hM5_lorentz
    have hM6_det : Matrix.det M6 = 1 := by
      have hM1_det : Matrix.det M1 = 1 := by
        rw [show M1 = G1 * M from rfl, Matrix.det_mul, det_xy c1 s1 h1, hM_det, mul_one]
      have hM2_det : Matrix.det M2 = 1 := by
        rw [show M2 = G2 * M1 from rfl, Matrix.det_mul, det_zx c2 s2 h2, hM1_det, mul_one]
      have hM3_det : Matrix.det M3 = 1 := by
        rw [show M3 = G3 * M2 from rfl, Matrix.det_mul, det_t_x c3 s3 h3, hM2_det, mul_one]
      have hM4_det : Matrix.det M4 = 1 := by
        rw [show M4 = G4 * M3 from rfl, Matrix.det_mul, det_xy c4 s4 h4, hM3_det, mul_one]
      have hM5_det : Matrix.det M5 = 1 := by
        rw [show M5 = G5 * M4 from rfl, Matrix.det_mul, det_zx c5 s5 h5, hM4_det, mul_one]
      rw [show M6 = G6 * M5 from rfl, Matrix.det_mul, det_xy c6 s6 h6, hM5_det, mul_one]
    have h_m5_03 : M5 0 3 = 0 := by
      change (G5 * M4) 0 3 = 0
      rw [givens_zx_row0 c5 s5 M4 3, h_m4_03]
    have h_m6_03 : M6 0 3 = 0 := by
      change (G6 * M5) 0 3 = 0
      rw [givens_xy_row0 c6 s6 M5 3, h_m5_03]
    have h_m6_33_eq : M6 3 3 = 1 := by
      have h1 : M6 3 3 = M5 3 3 := h_m6_33
      have h2 : M5 3 3 = 1 := h_m5_33
      rw [h1, h2]
    have h_m6_13_eq : M6 1 3 = 0 := by
      have h1 : M6 1 3 = c6 * M5 1 3 - s6 * M5 2 3 := h_m6_13
      have h2 : M5 1 3 = 0 := h_x3
      have h3 : M5 2 3 = 0 := h_m5_23
      rw [h1, h2, h3]
      ring
    have h_m6_23_eq : M6 2 3 = 0 := by
      have h1 : M6 2 3 = s6 * M5 1 3 + c6 * M5 2 3 := h_m6_23
      have h2 : M5 1 3 = 0 := h_x3
      have h3 : M5 2 3 = 0 := h_m5_23
      rw [h1, h2, h3]
      ring
    exact lorentz_M6_eq_one M6 hM6_lorentz hM6_det h_m6_00 h_m6_10 h_m6_20 h_m6_30
      h_m6_33_eq h_m6_13_eq h_m6_23_eq h_m6_03 h_y1 h11_pos
  use G6 * (G5 * (G4 * (G3 * (G2 * G1))))
  refine ⟨?_, ?_⟩
  · exact IsRealGivens.mul hG6
      (IsRealGivens.mul hG5
        (IsRealGivens.mul hG4 (IsRealGivens.mul hG3 (IsRealGivens.mul hG2 hG1))))
  · calc
      (G6 * (G5 * (G4 * (G3 * (G2 * G1))))) * M = G6 * (G5 * (G4 * (G3 * (G2 * (G1 * M))))) := by
        simp [Matrix.mul_assoc]
      _ = M6 := rfl
      _ = 1 := h_m6_id

lemma real_lorentz_is_product_of_givens (R : ProperOrthochronousLorentzGroup) :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsRealGivens G), R = real_givens_pol G hG := by
  rcases proper_lorentz_reduce_to_id R with ⟨G_prod, hG_prod, h_prod_eq⟩
  rcases IsRealGivens_inv_exists hG_prod with ⟨G_inv, hG_inv, h_inv_prod, h_prod_inv⟩
  use G_inv, hG_inv
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (R.val.val) i j = G_inv i j
  have h_eq : G_inv * (G_prod * R.val.val) = G_inv * 1 := by rw [h_prod_eq]
  rw [← Matrix.mul_assoc, h_inv_prod, Matrix.one_mul, Matrix.mul_one] at h_eq
  rw [h_eq]

lemma real_lorentz_joined_to_id (R : ProperOrthochronousLorentzGroup) :
    Joined R 1 := by
  rcases real_lorentz_is_product_of_givens R with ⟨G, hG, hR⟩
  rw [hR]
  exact real_givens_joined_to_id G hG

lemma real_to_complex_lorentz_joined_to_id (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n)
    (R : ProperOrthochronousLorentzGroup) :
    JoinedIn (orbit_domain n z) (real_to_complex_lorentz R) 1 := by
  have ⟨γ2⟩ := real_lorentz_joined_to_id R
  let γ_c := γ2.map continuous_real_to_complex_lorentz
  use γ_c.cast rfl real_to_complex_lorentz_one.symm
  intro t
  change (real_to_complex_lorentz (γ2 t)) • z ∈ forward_tube_n n
  apply real_lorentz_preserves_tube
  exact hz

lemma orbit_domain_path_connected (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    IsPathConnected (orbit_domain n z) := by
  by_cases hn : 2 ≤ n
  · use 1
    constructor
    · have h_one : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ z
      change (1 : SpecialSpecialComplexLorentzGroup) • z ∈ forward_tube_n n
      rw [h_one]
      exact hz
    · intro Λ hΛ
      have ⟨R, _, γ, hγ⟩ := orbit_domain_joined_to_real n hn Λ z hz hΛ
      have p1 : JoinedIn (orbit_domain n z) Λ (real_to_complex_lorentz R) := ⟨γ, hγ⟩
      have p2 := real_to_complex_lorentz_joined_to_id n z hz R
      exact JoinedIn.symm (JoinedIn.trans p1 p2)
  · have h_univ : orbit_domain n z = Set.univ := by
      ext Λ
      simp only [Set.mem_univ, iff_true]
      change Λ • z ∈ forward_tube_n n
      dsimp [forward_tube_n]
      intro i hi
      exfalso
      omega
    rw [h_univ]
    exact isPathConnected_univ

end Geometry.PolarDecomposition
