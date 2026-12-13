import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Complex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Math.Lorentz.Minkowski
import Math.Lorentz.Spinor

open Matrix
open scoped ComplexOrder Norms.Operator
namespace Geometry.MatrixAnalysis

lemma posDef_isUnit {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosDef) :
    IsUnit A :=
  PosDef.isUnit hA

lemma posDef_one {n : Type*} [DecidableEq n] : (1 : Matrix n n ℂ).PosDef := by
  rw [← diagonal_one]
  rw [posDef_diagonal_iff]
  intro i
  exact zero_lt_one

lemma posDef_star_mul_self_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A) :
    (star A * A).PosDef := by
  have h_one : (1 : Matrix n n ℂ).PosDef := posDef_one
  have h_conj := hA.posDef_star_left_conjugate_iff.mpr h_one
  simp only [Matrix.mul_one] at h_conj
  exact h_conj

noncomputable def posDefSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosDef) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let D_sqrt : Matrix n n ℂ :=
    diagonal (fun i => (RCLike.ofReal (Real.sqrt (hA.1.eigenvalues i)) : ℂ))
  U * D_sqrt * star U

lemma posDefSqrt_D_mul_D {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosDef) :
    let D_sqrt : Matrix n n ℂ :=
      diagonal (fun i => (RCLike.ofReal (Real.sqrt (hA.1.eigenvalues i)) : ℂ))
    D_sqrt * D_sqrt = diagonal (fun i => (RCLike.ofReal (hA.1.eigenvalues i) : ℂ)) := by
  intro D_sqrt
  rw [diagonal_mul_diagonal]
  congr
  ext i
  dsimp [D_sqrt]
  have h_mul : ((Real.sqrt (hA.1.eigenvalues i) : ℂ) * (Real.sqrt (hA.1.eigenvalues i) : ℂ)) =
    ((Real.sqrt (hA.1.eigenvalues i) * Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ) := by norm_cast
  rw [h_mul]
  have heig : 0 ≤ hA.1.eigenvalues i :=
    Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg hA.1 |>.mp hA.posSemidef i
  rw [Real.mul_self_sqrt heig]

lemma posDefSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosDef) :
    posDefSqrt A hA * posDefSqrt A hA = A := by
  dsimp only [posDefSqrt]
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  set D_sqrt : Matrix n n ℂ :=
    diagonal (fun i => (RCLike.ofReal (Real.sqrt (hA.1.eigenvalues i)) : ℂ))
  have hUU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hA.1.eigenvectorUnitary
  have hDD : D_sqrt * D_sqrt = diagonal (fun i => (RCLike.ofReal (hA.1.eigenvalues i) : ℂ)) :=
    posDefSqrt_D_mul_D A hA
  calc (U * D_sqrt * star U) * (U * D_sqrt * star U)
    _ = U * D_sqrt * (star U * U) * D_sqrt * star U := by simp only [Matrix.mul_assoc]
    _ = U * D_sqrt * 1 * D_sqrt * star U := by rw [hUU]
    _ = U * (D_sqrt * D_sqrt) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * diagonal (fun i => (RCLike.ofReal (hA.1.eigenvalues i) : ℂ)) * star U := by rw [hDD]
    _ = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ)
          hA.1.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)) := by
      rw [Unitary.conjStarAlgAut_apply]
      rfl
    _ = A := hA.1.spectral_theorem.symm

lemma posDefSqrt_isPosDef {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.PosDef) :
    (posDefSqrt A hA).PosDef := by
  dsimp only [posDefSqrt]
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  set D_sqrt : Matrix n n ℂ :=
    diagonal (fun i => (RCLike.ofReal (Real.sqrt (hA.1.eigenvalues i)) : ℂ))
  have hU_unit : IsUnit U := (Unitary.toUnits hA.1.eigenvectorUnitary).isUnit
  have hd_posdef : D_sqrt.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have heig : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
    have hsqrt : 0 < Real.sqrt (hA.1.eigenvalues i) := Real.sqrt_pos.mpr heig
    exact RCLike.ofReal_pos.mpr hsqrt
  exact hU_unit.posDef_star_right_conjugate_iff.mpr hd_posdef

lemma exists_posDef_sqrt {n : Type*} [Fintype n] (A : Matrix n n ℂ) (hA : A.PosDef) :
    ∃ (S : Matrix n n ℂ), S.PosDef ∧ S * S = A := by
  classical
  exact ⟨posDefSqrt A hA, posDefSqrt_isPosDef A hA, posDefSqrt_mul_self A hA⟩

lemma matrix_polar_decomp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : IsUnit A) :
    ∃ (U P : Matrix n n ℂ),
      U ∈ unitaryGroup n ℂ ∧
      P.PosDef ∧
      A = U * P := by
  have h_posdef : (star A * A).PosDef := posDef_star_mul_self_of_isUnit A hA
  let P := posDefSqrt (star A * A) h_posdef
  have hP_posdef : P.PosDef := posDefSqrt_isPosDef (star A * A) h_posdef
  have hP_sq : P * P = star A * A := posDefSqrt_mul_self (star A * A) h_posdef
  have hP_unit : IsUnit P := posDef_isUnit hP_posdef
  let U := A * P⁻¹
  use U, P
  constructor
  · have hP_det : IsUnit P.det := Iff.mp (Matrix.isUnit_iff_isUnit_det P) hP_unit
    have hP_inv_herm : (P⁻¹).IsHermitian := Matrix.IsHermitian.inv hP_posdef.1
    have h_star_U : star U = P⁻¹ * star A := by
      calc star U
        _ = star (A * P⁻¹) := rfl
        _ = star P⁻¹ * star A := star_mul A P⁻¹
        _ = P⁻¹ * star A := by
          have h_star_P_inv : star (P⁻¹) = P⁻¹ := hP_inv_herm.eq
          rw [h_star_P_inv]
    rw [Matrix.mem_unitaryGroup_iff']
    calc star U * U
      _ = (P⁻¹ * star A) * (A * P⁻¹) := by rw [h_star_U]
      _ = P⁻¹ * (star A * A) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (P * P) * P⁻¹ := by rw [hP_sq]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul P hP_det, Matrix.mul_nonsing_inv P hP_det]
      _ = 1 := by simp
  · constructor
    · exact hP_posdef
    · have hP_det : IsUnit P.det := Iff.mp (Matrix.isUnit_iff_isUnit_det P) hP_unit
      calc A
        _ = A * 1 := by rw [Matrix.mul_one]
        _ = A * (P⁻¹ * P) := by rw [Matrix.nonsing_inv_mul P hP_det]
        _ = (A * P⁻¹) * P := by rw [← Matrix.mul_assoc]
        _ = U * P := rfl

noncomputable def sl2c_conj (A : SpecialLinearGroup (Fin 2) ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  SpecialLinearGroup.mk (Matrix.map A.1 star) (by
    have h := A.2
    change _ = 1 at h
    simp only [det_fin_two] at h ⊢
    calc
      star (A.1 0 0) * star (A.1 1 1) - star (A.1 0 1) * star (A.1 1 0)
        = star (A.1 0 0) * star (A.1 1 1) - star (A.1 0 1) * star (A.1 1 0) := rfl
      _ = star (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) := by
        simp [star_sub, star_mul]
        ring
      _ = star (1 : ℂ) := by rw [h]
      _ = 1 := star_one ℂ)

lemma star_spinor_to_vec (Y : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) :
  star (spinor_to_vec Y i) = spinor_to_vec (Matrix.map Y star)ᵀ i := by
  have h2 : (starRingEnd ℂ) 2 = 2 := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [this, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := by
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_I]
  fin_cases i
  · dsimp [spinor_to_vec]
    rw [map_div₀, map_add, starRingEnd_apply, starRingEnd_apply, h2]
  · dsimp [spinor_to_vec]
    rw [map_div₀, map_add, starRingEnd_apply, starRingEnd_apply, h2]
    ring
  · dsimp [spinor_to_vec]
    rw [map_div₀, map_mul, map_sub, hI, h2, starRingEnd_apply, starRingEnd_apply]
    ring
  · dsimp [spinor_to_vec]
    rw [map_div₀, map_sub, h2, starRingEnd_apply, starRingEnd_apply]

lemma map_star_vec_to_spinor_ej (j : Fin 4) :
  Matrix.map (vec_to_spinor (fun k => if k = j then (1 : ℂ) else 0)) star =
    (vec_to_spinor (fun k => if k = j then (1 : ℂ) else 0))ᵀ := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]

lemma map_star_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    Matrix.map (A * B) star = Matrix.map A star * Matrix.map B star := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply]
  change (starRingEnd ℂ) (∑ x, A a x * B x b) =
    ∑ x, (starRingEnd ℂ) (A a x) * (starRingEnd ℂ) (B x b)
  rw [map_sum]
  congr 1
  ext x
  rw [map_mul]

lemma map_star_transpose {n m : Type*} (A : Matrix n m ℂ) :
    Matrix.map (Aᵀ) star = (Matrix.map A star)ᵀ := rfl

lemma spinorPhi_conj (A B : SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.map (spinorPhi (A, B)).val.val star =
      (spinorPhi (sl2c_conj B, sl2c_conj A)).val.val := by
  ext i j
  change star (spinorPhi_matrix A B i j) = spinorPhi_matrix (sl2c_conj B) (sl2c_conj A) i j
  rw [spinorPhi_matrix_apply, spinorPhi_matrix_apply]
  dsimp only [spinor_action, sl2c_conj]
  rw [star_spinor_to_vec]
  congr 1
  rw [map_star_mul, map_star_mul]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  rw [map_star_transpose]
  rw [Matrix.transpose_transpose]
  rw [map_star_vec_to_spinor_ej]
  rw [Matrix.transpose_transpose]
  rw [Matrix.mul_assoc]
  rfl

lemma sl2c_conj_mul (A B : SpecialLinearGroup (Fin 2) ℂ) :
    sl2c_conj (A * B) = sl2c_conj A * sl2c_conj B := by
  apply Subtype.ext
  dsimp [sl2c_conj]
  change Matrix.map (A.1 * B.1) star = Matrix.map A.1 star * Matrix.map B.1 star
  exact map_star_mul A.1 B.1

lemma sl2c_conj_one : sl2c_conj 1 = 1 := by
  apply Subtype.ext
  ext i j
  dsimp [sl2c_conj]
  fin_cases i <;> fin_cases j <;> simp

lemma sl2c_conj_inv (A : SpecialLinearGroup (Fin 2) ℂ) :
    sl2c_conj (A⁻¹) = (sl2c_conj A)⁻¹ := by
  calc sl2c_conj (A⁻¹)
    _ = 1 * sl2c_conj (A⁻¹) := by rw [one_mul]
    _ = (sl2c_conj A)⁻¹ * sl2c_conj A * sl2c_conj (A⁻¹) := by rw [inv_mul_cancel]
    _ = (sl2c_conj A)⁻¹ * (sl2c_conj A * sl2c_conj (A⁻¹)) := by rw [mul_assoc]
    _ = (sl2c_conj A)⁻¹ * sl2c_conj (A * A⁻¹) := by rw [← sl2c_conj_mul]
    _ = (sl2c_conj A)⁻¹ * sl2c_conj 1 := by rw [mul_inv_cancel]
    _ = (sl2c_conj A)⁻¹ * 1 := by rw [sl2c_conj_one]
    _ = (sl2c_conj A)⁻¹ := by rw [mul_one]

lemma sl2c_conj_sl2c_conj (A : SpecialLinearGroup (Fin 2) ℂ) :
    sl2c_conj (sl2c_conj A) = A := by
  apply Subtype.ext
  ext i j
  dsimp [sl2c_conj]
  change star (star (A.1 i j)) = A.1 i j
  rw [star_star]

lemma spinorPhi_matrix_inv_eq (A B : SpecialLinearGroup (Fin 2) ℂ) :
    (spinorPhi_matrix A B)⁻¹ = spinorPhi_matrix A⁻¹ B⁻¹ := by
  exact Matrix.inv_eq_right_inv (spinorPhi_matrix_inv A B)

lemma spinorPhi_S_matrix (A B : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (C : SpecialLinearGroup (Fin 2) ℂ),
      (spinorPhi (A, B)).val.val * (Matrix.map (spinorPhi (A, B)).val.val star)⁻¹ =
      (spinorPhi (C, (sl2c_conj C)⁻¹)).val.val := by
  use A * (sl2c_conj B)⁻¹
  have h_conj : Matrix.map (spinorPhi (A, B)).val.val star =
      (spinorPhi (sl2c_conj B, sl2c_conj A)).val.val := spinorPhi_conj A B
  rw [h_conj]
  change spinorPhi_matrix A B * (spinorPhi_matrix (sl2c_conj B) (sl2c_conj A))⁻¹ = _
  rw [spinorPhi_matrix_inv_eq]
  rw [← spinorPhi_matrix_mul]
  congr 1
  rw [sl2c_conj_mul, sl2c_conj_inv, sl2c_conj_sl2c_conj, _root_.mul_inv_rev, inv_inv]

lemma exp_supp_subset_3 {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ)
    (hN : N ^ 3 = 0) :
    ∀ k ∉ ({0, 1, 2} : Finset ℕ), ((k.factorial : ℚ)⁻¹ : ℚ) • (N ^ k) = 0 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk3 : 3 ≤ k := by omega
  have hNk : N ^ k = 0 := by
    calc N ^ k = N ^ 3 * N ^ (k - 3) := by rw [← pow_add, Nat.add_sub_of_le hk3]
      _ = 0 * N ^ (k - 3) := by rw [hN]
      _ = 0 := zero_mul _
  rw [hNk, smul_zero]

lemma exp_of_nilpotent3 {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ)
    (hN : N ^ 3 = 0) :
    NormedSpace.exp N = 1 + N + (1 / 2 : ℂ) • (N ^ 2) := by
  let f : ℕ → Matrix n n ℂ := fun k => ((k.factorial : ℚ)⁻¹ : ℚ) • (N ^ k)
  have h_exp_N : NormedSpace.exp N = ∑' (k : ℕ), f k := by
    have h_exp := NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix n n ℂ)
    exact congrFun h_exp N
  rw [h_exp_N]
  have h_supp : ∀ k ∉ ({0, 1, 2} : Finset ℕ), f k = 0 := exp_supp_subset_3 N hN
  have h_sum : ∑' (k : ℕ), f k = ∑ k ∈ ({0, 1, 2} : Finset ℕ), f k := by
    apply tsum_eq_sum h_supp
  rw [h_sum]
  dsimp [f]
  conv_lhs => simp [Finset.sum_insert, Finset.sum_singleton]
  have c2 : ((2⁻¹ : ℚ) • N ^ 2) = (1 / 2 : ℂ) • N ^ 2 := by
    ext i j
    have : ((2⁻¹ : ℚ) : ℂ) = 1 / 2 := by norm_num
    calc ((2⁻¹ : ℚ) • N ^ 2) i j = (2⁻¹ : ℚ) * (N ^ 2) i j := rfl
      _ = ((2⁻¹ : ℚ) : ℂ) * (N ^ 2) i j := by simp
      _ = (1 / 2 : ℂ) * (N ^ 2) i j := by rw [this]
      _ = ((1 / 2 : ℂ) • N ^ 2) i j := rfl
  rw [c2]
  abel
noncomputable def M_D (a : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u := (Complex.log a).re
  let v := (Complex.log a).im
  of ![![0, 0, 0, v],
       ![0, 0, -u, 0],
       ![0, u, 0, 0],
       ![v, 0, 0, 0]]

lemma M_D_lorentz (a : ℂ) :
    (M_D a)ᵀ * minkowskiMetricReal + minkowskiMetricReal * M_D a = 0 := by
  dsimp [M_D, minkowskiMetricReal, vec_to_spinor, spinor_to_vec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def J_mat (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of ![![1, c], ![0, 1]]

lemma J_mat_det (c : ℂ) : (J_mat c).det = 1 := by
  dsimp [J_mat]
  simp [Matrix.det_fin_two]

noncomputable def jordan_matrix (c : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  SpecialLinearGroup.mk (J_mat c) (J_mat_det c)

noncomputable def M_J (c : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c1 := c.re
  let c2 := c.im
  (1 / 2 : ℝ) • of ![![0, c2, c1, 0],
                     ![c2, 0, 0, -c2],
                     ![c1, 0, 0, -c1],
                     ![0, c2, c1, 0]]

lemma M_J_lorentz (c : ℂ) :
    (M_J c)ᵀ * minkowskiMetricReal + minkowskiMetricReal * M_J c = 0 := by
  dsimp [M_J, minkowskiMetricReal, vec_to_spinor, spinor_to_vec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def N_mat (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((2 * Complex.I) : ℂ) • Matrix.map (M_J c) (fun x => (x : ℂ))

lemma N_mat_eq (c : ℂ) :
    N_mat c = of ![![0, Complex.I * (c.im : ℂ), Complex.I * (c.re : ℂ), 0],
                   ![Complex.I * (c.im : ℂ), 0, 0, -Complex.I * (c.im : ℂ)],
                   ![Complex.I * (c.re : ℂ), 0, 0, -Complex.I * (c.re : ℂ)],
                   ![0, Complex.I * (c.im : ℂ), Complex.I * (c.re : ℂ), 0]] := by
  dsimp [N_mat, M_J]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma I_mul_I_mul (x y : ℂ) : (Complex.I * x) * (Complex.I * y) = -(x * y) := by
  calc (Complex.I * x) * (Complex.I * y) = (Complex.I * Complex.I) * (x * y) := by ring
  _ = (-1) * (x * y) := by rw [Complex.I_mul_I]
  _ = -(x * y) := by ring

lemma N_mat_sq_eq (c : ℂ) :
    N_mat c * N_mat c =
      of ![![ -((c.im : ℂ) * (c.im : ℂ)) - ((c.re : ℂ) * (c.re : ℂ)), 0, 0,
              ((c.im : ℂ) * (c.im : ℂ)) + ((c.re : ℂ) * (c.re : ℂ))],
           ![0, 0, 0, 0],
           ![0, 0, 0, 0],
           ![ -((c.im : ℂ) * (c.im : ℂ)) - ((c.re : ℂ) * (c.re : ℂ)), 0, 0,
              ((c.im : ℂ) * (c.im : ℂ)) + ((c.re : ℂ) * (c.re : ℂ))]] := by
  rw [N_mat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, I_mul_I_mul, sub_eq_add_neg]

lemma N_mat_cube_eq (c : ℂ) :
    (N_mat c * N_mat c) * N_mat c = 0 := by
  rw [N_mat_sq_eq, N_mat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

@[simp] lemma vec_to_spinor_single_0 :
    vec_to_spinor (Pi.single 0 1 : Fin 4 → ℂ) = Matrix.of sigma_0 := by
  ext i j
  dsimp [vec_to_spinor, Pi.single, Function.update, sigma_0, sigma_1, sigma_2, sigma_3]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma vec_to_spinor_single_1 :
    vec_to_spinor (Pi.single 1 1 : Fin 4 → ℂ) = Matrix.of sigma_1 := by
  ext i j
  dsimp [vec_to_spinor, Pi.single, Function.update, sigma_0, sigma_1, sigma_2, sigma_3]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma vec_to_spinor_single_2 :
    vec_to_spinor (Pi.single 2 1 : Fin 4 → ℂ) = Matrix.of sigma_2 := by
  ext i j
  dsimp [vec_to_spinor, Pi.single, Function.update, sigma_0, sigma_1, sigma_2, sigma_3]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma vec_to_spinor_single_3 :
    vec_to_spinor (Pi.single 3 1 : Fin 4 → ℂ) = Matrix.of sigma_3 := by
  ext i j
  dsimp [vec_to_spinor, Pi.single, Function.update, sigma_0, sigma_1, sigma_2, sigma_3]
  fin_cases i <;> fin_cases j <;> simp

private lemma spinorPhi_S_matrix_to_M_jordan_entry (c : ℂ) (i j : Fin 4) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val i j =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) i j := by
  change spinorPhi_matrix (jordan_matrix c) ((sl2c_conj (jordan_matrix c))⁻¹) i j = _
  rw [spinorPhi_matrix_apply]
  dsimp only [spinor_action, spinor_to_vec]
  rw [Matrix.SpecialLinearGroup.coe_inv]
  dsimp only [jordan_matrix, sl2c_conj]
  simp only [SpecialLinearGroup.coe_mk, J_mat, Matrix.adjugate_fin_two]
  rw [N_mat_sq_eq, N_mat_eq]
  rcases c with ⟨c_re, c_im⟩
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two,
      vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
  all_goals grind

lemma spinorPhi_S_matrix_to_M_jordan_eq_0_0 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 0 0 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 0 0 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 0 0

lemma spinorPhi_S_matrix_to_M_jordan_eq_0_1 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 0 1 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 0 1 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 0 1

lemma spinorPhi_S_matrix_to_M_jordan_eq_0_2 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 0 2 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 0 2 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 0 2

lemma spinorPhi_S_matrix_to_M_jordan_eq_0_3 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 0 3 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 0 3 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 0 3

lemma spinorPhi_S_matrix_to_M_jordan_eq_1_0 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 1 0 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 1 0 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 1 0

lemma spinorPhi_S_matrix_to_M_jordan_eq_1_1 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 1 1 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 1 1 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 1 1

lemma spinorPhi_S_matrix_to_M_jordan_eq_1_2 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 1 2 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 1 2 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 1 2

lemma spinorPhi_S_matrix_to_M_jordan_eq_1_3 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 1 3 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 1 3 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 1 3

lemma spinorPhi_S_matrix_to_M_jordan_eq_2_0 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 2 0 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 2 0 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 2 0

lemma spinorPhi_S_matrix_to_M_jordan_eq_2_1 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 2 1 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 2 1 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 2 1

lemma spinorPhi_S_matrix_to_M_jordan_eq_2_2 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 2 2 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 2 2 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 2 2

lemma double_neg_div_two (x : ℝ) : (-x - x) / 2 = -x := by ring

lemma spinorPhi_S_matrix_to_M_jordan_eq_2_3 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 2 3 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 2 3 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 2 3

lemma spinorPhi_S_matrix_to_M_jordan_eq_3_0 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 3 0 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 3 0 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 3 0

lemma spinorPhi_S_matrix_to_M_jordan_eq_3_1 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 3 1 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 3 1 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 3 1

lemma spinorPhi_S_matrix_to_M_jordan_eq_3_2 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 3 2 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 3 2 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 3 2

lemma spinorPhi_S_matrix_to_M_jordan_eq_3_3 (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val 3 3 =
      (1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c)) 3 3 :=
  spinorPhi_S_matrix_to_M_jordan_entry c 3 3

lemma spinorPhi_S_matrix_to_M_jordan_eq (c : ℂ) :
    (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val =
      1 + N_mat c + (1 / 2 : ℂ) • (N_mat c * N_mat c) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact spinorPhi_S_matrix_to_M_jordan_eq_0_0 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_0_1 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_0_2 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_0_3 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_1_0 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_1_1 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_1_2 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_1_3 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_2_0 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_2_1 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_2_2 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_2_3 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_3_0 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_3_1 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_3_2 c
  · exact spinorPhi_S_matrix_to_M_jordan_eq_3_3 c

lemma N_mat_nilpotent (c : ℂ) : (N_mat c) ^ 3 = 0 := by
  calc (N_mat c) ^ 3 = (N_mat c) ^ 2 * N_mat c := by rw [pow_succ]
    _ = (N_mat c * N_mat c) * N_mat c := by rw [pow_two]
    _ = 0 := N_mat_cube_eq c

lemma spinorPhi_S_matrix_to_M_jordan (c : ℂ) :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ),
      Mᵀ * minkowskiMetricReal + minkowskiMetricReal * M = 0 ∧
      (spinorPhi (jordan_matrix c, (sl2c_conj (jordan_matrix c))⁻¹)).val.val =
        NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map M (fun x => (x : ℂ))) := by
  use M_J c
  constructor
  · exact M_J_lorentz c
  · have h_nilp : (((2 * Complex.I) : ℂ) • Matrix.map (M_J c) (fun x => (x : ℂ))) ^ 3 = 0 :=
      N_mat_nilpotent c
    rw [exp_of_nilpotent3 _ h_nilp]
    have h_pow2 : (((2 * Complex.I) : ℂ) • Matrix.map (M_J c) (fun x => (x : ℂ))) ^ 2 =
        N_mat c * N_mat c := by
      change N_mat c ^ 2 = N_mat c * N_mat c
      rw [pow_two]
    rw [h_pow2]
    exact spinorPhi_S_matrix_to_M_jordan_eq c

noncomputable def diag_matrix (a : ℂ) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) ℂ :=
  SpecialLinearGroup.mk (of ![![a, 0], ![0, a⁻¹]]) (by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact mul_inv_cancel₀ ha)

noncomputable def P_mat : Matrix (Fin 4) (Fin 4) ℂ :=
  of ![![1, 1, 0, 0],
       ![0, 0, 1, 1],
       ![0, 0, Complex.I, -Complex.I],
       ![1, -1, 0, 0]]

noncomputable def P_inv : Matrix (Fin 4) (Fin 4) ℂ :=
  of ![![1/2, 0, 0, 1/2],
       ![1/2, 0, 0, -1/2],
       ![0, 1/2, -Complex.I/2, 0],
       ![0, 1/2, Complex.I/2, 0]]

lemma P_inv_P : P_inv * P_mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P_mat, P_inv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals grind [Complex.I_sq]

lemma P_P_inv : P_mat * P_inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P_mat, P_inv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals grind [Complex.I_sq]

lemma P_isUnit : IsUnit P_mat :=
  ⟨⟨P_mat, P_inv, P_P_inv, P_inv_P⟩, rfl⟩

noncomputable def D_mat (η θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal ![(2 * Complex.I * θ : ℂ), -2 * Complex.I * θ, 2 * η, -2 * η]

lemma P_mat_mul_diagonal (a b c d : ℂ) :
    P_mat * diagonal ![a, b, c, d] =
    of ![![a, b, 0, 0],
         ![0, 0, c, d],
         ![0, 0, c * Complex.I, d * -Complex.I],
         ![a, -b, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P_mat, diagonal, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_comm]

lemma P_mat_mul_diagonal_mul_P_inv (a b c d : ℂ) :
    P_mat * diagonal ![a, b, c, d] * P_inv =
    of ![![a * (1/2 : ℂ) + b * (1/2 : ℂ), 0, 0, a * (1/2 : ℂ) + b * (-1/2 : ℂ)],
         ![0, c * (1/2 : ℂ) + d * (1/2 : ℂ),
           c * (-Complex.I / 2 : ℂ) + d * (Complex.I / 2 : ℂ), 0],
         ![0, c * (Complex.I / 2 : ℂ) + d * (-Complex.I / 2 : ℂ),
           c * (1/2 : ℂ) + d * (1/2 : ℂ), 0],
         ![a * (1/2 : ℂ) + b * (-1/2 : ℂ), 0, 0, a * (1/2 : ℂ) + b * (1/2 : ℂ)]] := by
  rw [P_mat_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P_inv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  all_goals grind [Complex.I_sq]

lemma P_D_P_inv_eq_0_0 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 0 0 = (a * (1/2 : ℂ)) + (b * (1/2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_0_1 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 0 1 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_0_2 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 0 2 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_0_3 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 0 3 = (a * (1/2 : ℂ)) + (b * (-1/2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_1_0 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 1 0 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_1_1 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 1 1 = (c * (1/2 : ℂ)) + (d * (1/2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_1_2 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 1 2 =
      (c * (-Complex.I / 2 : ℂ)) + (d * (Complex.I / 2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_1_3 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 1 3 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_2_0 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 2 0 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_2_1 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 2 1 =
      (c * (Complex.I / 2 : ℂ)) + (d * (-Complex.I / 2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_2_2 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 2 2 = (c * (1/2 : ℂ)) + (d * (1/2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_2_3 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 2 3 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_3_0 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 3 0 = (a * (1/2 : ℂ)) + (b * (-1/2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_3_1 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 3 1 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_3_2 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 3 2 = 0 := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_eq_3_3 (a b c d : ℂ) :
    (P_mat * diagonal ![a, b, c, d] * P_inv) 3 3 = (a * (1/2 : ℂ)) + (b * (1/2 : ℂ)) := by
  rw [P_mat_mul_diagonal_mul_P_inv]; rfl

lemma P_D_P_inv_D_mat (η θ : ℝ) :
    P_mat * D_mat η θ * P_inv =
    of ![![(2 * Complex.I * θ : ℂ) * (1/2 : ℂ) + (-2 * Complex.I * θ : ℂ) * (1/2 : ℂ), 0, 0,
           (2 * Complex.I * θ : ℂ) * (1/2 : ℂ) + (-2 * Complex.I * θ : ℂ) * (-1/2 : ℂ)],
         ![0, (2 * η : ℂ) * (1/2 : ℂ) + (-2 * η : ℂ) * (1/2 : ℂ),
           (2 * η : ℂ) * (-Complex.I / 2 : ℂ) + (-2 * η : ℂ) * (Complex.I / 2 : ℂ), 0],
         ![0, (2 * η : ℂ) * (Complex.I / 2 : ℂ) + (-2 * η : ℂ) * (-Complex.I / 2 : ℂ),
           (2 * η : ℂ) * (1/2 : ℂ) + (-2 * η : ℂ) * (1/2 : ℂ), 0],
         ![(2 * Complex.I * θ : ℂ) * (1/2 : ℂ) + (-2 * Complex.I * θ : ℂ) * (-1/2 : ℂ), 0, 0,
           (2 * Complex.I * θ : ℂ) * (1/2 : ℂ) + (-2 * Complex.I * θ : ℂ) * (1/2 : ℂ)]] := by
  unfold D_mat
  exact P_mat_mul_diagonal_mul_P_inv _ _ _ _

lemma M_D_entry_eq (η θ : ℝ) (i j : Fin 4) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) i j = (P_mat * D_mat η θ * P_inv) i j := by
  rw [P_D_P_inv_D_mat]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply] <;> ring

lemma M_D_eq_P_D_P_inv_eq_0_0 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 0 0 = (P_mat * D_mat η θ * P_inv) 0 0 :=
  M_D_entry_eq η θ 0 0

lemma M_D_eq_P_D_P_inv_eq_0_1 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 0 1 = (P_mat * D_mat η θ * P_inv) 0 1 :=
  M_D_entry_eq η θ 0 1

lemma M_D_eq_P_D_P_inv_eq_0_2 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 0 2 = (P_mat * D_mat η θ * P_inv) 0 2 :=
  M_D_entry_eq η θ 0 2

lemma M_D_eq_P_D_P_inv_eq_0_3 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 0 3 = (P_mat * D_mat η θ * P_inv) 0 3 :=
  M_D_entry_eq η θ 0 3

lemma M_D_eq_P_D_P_inv_eq_1_0 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 1 0 = (P_mat * D_mat η θ * P_inv) 1 0 :=
  M_D_entry_eq η θ 1 0

lemma M_D_eq_P_D_P_inv_eq_1_1 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 1 1 = (P_mat * D_mat η θ * P_inv) 1 1 :=
  M_D_entry_eq η θ 1 1

lemma M_D_eq_P_D_P_inv_eq_1_2 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 1 2 = (P_mat * D_mat η θ * P_inv) 1 2 :=
  M_D_entry_eq η θ 1 2

lemma M_D_eq_P_D_P_inv_eq_1_3 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 1 3 = (P_mat * D_mat η θ * P_inv) 1 3 :=
  M_D_entry_eq η θ 1 3

lemma M_D_eq_P_D_P_inv_eq_2_0 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 2 0 = (P_mat * D_mat η θ * P_inv) 2 0 :=
  M_D_entry_eq η θ 2 0

lemma M_D_eq_P_D_P_inv_eq_2_1 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 2 1 = (P_mat * D_mat η θ * P_inv) 2 1 :=
  M_D_entry_eq η θ 2 1

lemma M_D_eq_P_D_P_inv_eq_2_2 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 2 2 = (P_mat * D_mat η θ * P_inv) 2 2 :=
  M_D_entry_eq η θ 2 2

lemma M_D_eq_P_D_P_inv_eq_2_3 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 2 3 = (P_mat * D_mat η θ * P_inv) 2 3 :=
  M_D_entry_eq η θ 2 3

lemma M_D_eq_P_D_P_inv_eq_3_0 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 3 0 = (P_mat * D_mat η θ * P_inv) 3 0 :=
  M_D_entry_eq η θ 3 0

lemma M_D_eq_P_D_P_inv_eq_3_1 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 3 1 = (P_mat * D_mat η θ * P_inv) 3 1 :=
  M_D_entry_eq η θ 3 1

lemma M_D_eq_P_D_P_inv_eq_3_2 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 3 2 = (P_mat * D_mat η θ * P_inv) 3 2 :=
  M_D_entry_eq η θ 3 2

lemma M_D_eq_P_D_P_inv_eq_3_3 (η θ : ℝ) :
    ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) 3 3 = (P_mat * D_mat η θ * P_inv) 3 3 :=
  M_D_entry_eq η θ 3 3

lemma M_D_eq_P_D_P_inv (η θ : ℝ) :
    (2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ)) = P_mat * D_mat η θ * P_inv := by
  ext i j; fin_cases i <;> fin_cases j
  · exact M_D_eq_P_D_P_inv_eq_0_0 η θ
  · exact M_D_eq_P_D_P_inv_eq_0_1 η θ
  · exact M_D_eq_P_D_P_inv_eq_0_2 η θ
  · exact M_D_eq_P_D_P_inv_eq_0_3 η θ
  · exact M_D_eq_P_D_P_inv_eq_1_0 η θ
  · exact M_D_eq_P_D_P_inv_eq_1_1 η θ
  · exact M_D_eq_P_D_P_inv_eq_1_2 η θ
  · exact M_D_eq_P_D_P_inv_eq_1_3 η θ
  · exact M_D_eq_P_D_P_inv_eq_2_0 η θ
  · exact M_D_eq_P_D_P_inv_eq_2_1 η θ
  · exact M_D_eq_P_D_P_inv_eq_2_2 η θ
  · exact M_D_eq_P_D_P_inv_eq_2_3 η θ
  · exact M_D_eq_P_D_P_inv_eq_3_0 η θ
  · exact M_D_eq_P_D_P_inv_eq_3_1 η θ
  · exact M_D_eq_P_D_P_inv_eq_3_2 η θ
  · exact M_D_eq_P_D_P_inv_eq_3_3 η θ

lemma exp_conj_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (P D P_inv : Matrix n n ℂ) (h1 : P * P_inv = 1) (h2 : P_inv * P = 1) :
    NormedSpace.exp (P * D * P_inv) = P * NormedSpace.exp D * P_inv := by
  let U : (Matrix n n ℂ)ˣ := ⟨P, P_inv, h1, h2⟩
  have h_conj := NormedSpace.exp_units_conj U D
  have h_U_val : (U : Matrix n n ℂ) = P := rfl
  have h_U_inv : (↑U⁻¹ : Matrix n n ℂ) = P_inv := rfl
  rw [h_U_val, h_U_inv] at h_conj
  exact h_conj

lemma exp_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    NormedSpace.exp (diagonal d) = diagonal (NormedSpace.exp d) := by
  have h_cont : Continuous (Matrix.diagonalRingHom (n := n) (α := ℂ)) :=
    continuous_pi (fun i => continuous_pi (fun j => by
      by_cases h : i = j
      · rw [h]; simpa using continuous_apply _
      · simpa [h] using continuous_const
    ))
  have := (NormedSpace.map_exp (Matrix.diagonalRingHom (n := n) (α := ℂ)) h_cont d).symm
  exact this

lemma exp_pi_apply {n : Type*} [Finite n] (d : n → ℂ) (i : n) :
    (NormedSpace.exp d) i = NormedSpace.exp (d i) := by
  let : Fintype n := Fintype.ofFinite n
  have := (NormedSpace.map_exp (Pi.evalRingHom (fun _ => ℂ) i) (continuous_apply i) d)
  exact this

lemma exp_M_D (η θ : ℝ) :
    NormedSpace.exp ((2 * Complex.I : ℂ) • Matrix.map
      (of ![![0, 0, 0, θ], ![0, 0, -η, 0], ![0, η, 0, 0], ![θ, 0, 0, 0]])
      (fun x => (x : ℂ))) =
    P_mat * diagonal ![NormedSpace.exp (2 * Complex.I * θ : ℂ),
      NormedSpace.exp (-2 * Complex.I * θ : ℂ),
      NormedSpace.exp (2 * η : ℂ),
      NormedSpace.exp (-2 * η : ℂ)] * P_inv := by
  rw [M_D_eq_P_D_P_inv η θ]
  have h_conj : NormedSpace.exp (P_mat * D_mat η θ * P_inv) =
      P_mat * NormedSpace.exp (D_mat η θ) * P_inv :=
    exp_conj_matrix P_mat (D_mat η θ) P_inv P_P_inv P_inv_P
  rw [h_conj]
  have h_diag : NormedSpace.exp (D_mat η θ) =
      diagonal ![NormedSpace.exp (2 * Complex.I * θ : ℂ),
        NormedSpace.exp (-2 * Complex.I * θ : ℂ),
        NormedSpace.exp (2 * η : ℂ),
        NormedSpace.exp (-2 * η : ℂ)] := by
    rw [D_mat]
    rw [exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h_diag]

lemma vec_to_spinor_basis_0 :
    vec_to_spinor (fun k : Fin 4 => if k = 0 then (1:ℂ) else 0) = of sigma_0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.of_apply]

lemma vec_to_spinor_basis_1 :
    vec_to_spinor (fun k : Fin 4 => if k = 1 then (1:ℂ) else 0) = of sigma_1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.of_apply]

lemma vec_to_spinor_basis_2 :
    vec_to_spinor (fun k : Fin 4 => if k = 2 then (1:ℂ) else 0) = of sigma_2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.of_apply]

lemma vec_to_spinor_basis_3 :
    vec_to_spinor (fun k : Fin 4 => if k = 3 then (1:ℂ) else 0) = of sigma_3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, Matrix.of_apply]

lemma diag_matrix_mul_sigma_0 (a : ℂ) (ha : a ≠ 0) :
    (diag_matrix a ha : Matrix (Fin 2) (Fin 2) ℂ) * of sigma_0 *
      (sl2c_conj (diag_matrix a ha) : Matrix (Fin 2) (Fin 2) ℂ).adjugateᵀ =
    of ![![a * (star a)⁻¹, 0], ![0, a⁻¹ * star a]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag_matrix, sl2c_conj, sigma_0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.adjugate_fin_two, Matrix.vecHead,
      Matrix.vecTail]

lemma diag_matrix_mul_sigma_1 (a : ℂ) (ha : a ≠ 0) :
    (diag_matrix a ha : Matrix (Fin 2) (Fin 2) ℂ) * of sigma_1 *
      (sl2c_conj (diag_matrix a ha) : Matrix (Fin 2) (Fin 2) ℂ).adjugateᵀ =
    of ![![0, a * star a], ![a⁻¹ * (star a)⁻¹, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag_matrix, sl2c_conj, sigma_1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.adjugate_fin_two, Matrix.vecHead,
      Matrix.vecTail]

lemma diag_matrix_mul_sigma_2 (a : ℂ) (ha : a ≠ 0) :
    (diag_matrix a ha : Matrix (Fin 2) (Fin 2) ℂ) * of sigma_2 *
      (sl2c_conj (diag_matrix a ha) : Matrix (Fin 2) (Fin 2) ℂ).adjugateᵀ =
    of ![![0, a * star a * -Complex.I], ![a⁻¹ * (star a)⁻¹ * Complex.I, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag_matrix, sl2c_conj, sigma_2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.adjugate_fin_two, Matrix.vecHead,
      Matrix.vecTail]
  all_goals ring

lemma diag_matrix_mul_sigma_3 (a : ℂ) (ha : a ≠ 0) :
    (diag_matrix a ha : Matrix (Fin 2) (Fin 2) ℂ) * of sigma_3 *
      (sl2c_conj (diag_matrix a ha) : Matrix (Fin 2) (Fin 2) ℂ).adjugateᵀ =
    of ![![a * (star a)⁻¹, 0], ![0, -(a⁻¹ * star a)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag_matrix, sl2c_conj, sigma_3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.adjugate_fin_two, Matrix.vecHead,
      Matrix.vecTail]

lemma spinorPhi_matrix_diag_col_0 (a : ℂ) (ha : a ≠ 0) (i : Fin 4) :
  spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) i 0 =
  spinor_to_vec (of ![![a * (star a)⁻¹, 0], ![0, a⁻¹ * star a]]) i := by
  rw [spinorPhi_matrix_apply]
  simp [spinor_action, vec_to_spinor_basis_0, diag_matrix_mul_sigma_0 a ha]

lemma spinorPhi_matrix_diag_col_1 (a : ℂ) (ha : a ≠ 0) (i : Fin 4) :
  spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) i 1 =
  spinor_to_vec (of ![![0, a * star a], ![a⁻¹ * (star a)⁻¹, 0]]) i := by
  rw [spinorPhi_matrix_apply]
  simp [spinor_action, vec_to_spinor_basis_1, diag_matrix_mul_sigma_1 a ha]

lemma spinorPhi_matrix_diag_col_2 (a : ℂ) (ha : a ≠ 0) (i : Fin 4) :
  spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) i 2 =
  spinor_to_vec (of ![![0, a * star a * -Complex.I], ![a⁻¹ * (star a)⁻¹ * Complex.I, 0]]) i := by
  rw [spinorPhi_matrix_apply]
  simp [spinor_action, vec_to_spinor_basis_2, diag_matrix_mul_sigma_2 a ha]

lemma spinorPhi_matrix_diag_col_3 (a : ℂ) (ha : a ≠ 0) (i : Fin 4) :
  spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) i 3 =
  spinor_to_vec (of ![![a * (star a)⁻¹, 0], ![0, -(a⁻¹ * star a)]]) i := by
  rw [spinorPhi_matrix_apply]
  simp [spinor_action, vec_to_spinor_basis_3, diag_matrix_mul_sigma_3 a ha]

lemma exp_two_re_log (a : ℂ) (ha : a ≠ 0) :
    NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a := by
  rw [← Complex.exp_eq_exp_ℂ]
  have H1 : 2 * ((Complex.log a).re : ℂ) =
      ((Complex.log a).re : ℂ) + ((Complex.log a).re : ℂ) := by ring
  rw [H1, Complex.exp_add]
  have H2 : ((Complex.log a).re : ℂ) = (Real.log ‖a‖ : ℂ) := by rw [Complex.log_re a]
  rw [H2, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr ha)]
  have H4 : (‖a‖ : ℂ) * (‖a‖ : ℂ) = (Complex.normSq a : ℂ) := calc
    (‖a‖ : ℂ) * (‖a‖ : ℂ) = (‖a‖ : ℂ) ^ 2 := by ring
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by norm_cast
    _ = (Complex.normSq a : ℂ) := by rw [Complex.sq_norm a]
  rw [H4]
  exact (Complex.mul_conj a).symm

lemma exp_two_re_log_neg (a : ℂ) (ha : a ≠ 0) :
    NormedSpace.exp (-2 * ((Complex.log a).re : ℂ)) = (a * star a)⁻¹ := by
  rw [← Complex.exp_eq_exp_ℂ, neg_mul, Complex.exp_neg]
  have : Complex.exp (2 * ((Complex.log a).re : ℂ)) = a * star a := by
    have : NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a := exp_two_re_log a ha
    rwa [← Complex.exp_eq_exp_ℂ] at this
  rw [this]

lemma exp_two_im_log (a : ℂ) (ha : a ≠ 0) :
    NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ := by
  rw [← Complex.exp_eq_exp_ℂ]
  have H1 : 2 * Complex.I * ((Complex.log a).im : ℂ) =
      (Complex.I * ((Complex.log a).im : ℂ)) + (Complex.I * ((Complex.log a).im : ℂ)) := by ring
  rw [H1, Complex.exp_add]
  have H2 : Complex.exp (Complex.I * ((Complex.log a).im : ℂ)) = a * (‖a‖ : ℂ)⁻¹ := by
    have h_log : Complex.exp (Complex.log a) = a := Complex.exp_log ha
    have h_re_im : ((Complex.log a).re : ℂ) + ((Complex.log a).im : ℂ) * Complex.I =
        Complex.log a := Complex.re_add_im (Complex.log a)
    rw [← h_re_im] at h_log
    rw [Complex.exp_add] at h_log
    have h_re : Complex.exp ((Complex.log a).re : ℂ) = (‖a‖ : ℂ) := by
      have : ((Complex.log a).re : ℂ) = (Real.log ‖a‖ : ℂ) := by rw [Complex.log_re a]
      rw [this, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr ha)]
    rw [h_re] at h_log
    have h_comm : ((Complex.log a).im : ℂ) * Complex.I =
        Complex.I * ((Complex.log a).im : ℂ) := by ring
    rw [h_comm] at h_log
    calc
      Complex.exp (Complex.I * ↑(Complex.log a).im) =
          (‖a‖ : ℂ)⁻¹ * ((‖a‖ : ℂ) * Complex.exp (Complex.I * ↑(Complex.log a).im)) := by
        rw [← mul_assoc, inv_mul_cancel₀, one_mul]
        intro h_zero
        have : ‖a‖ = 0 := by exact_mod_cast h_zero
        exact ha (norm_eq_zero.mp this)
      _ = (‖a‖ : ℂ)⁻¹ * a := by rw [h_log]
      _ = a * (‖a‖ : ℂ)⁻¹ := by ring
  rw [H2]
  have H3 : (a * (‖a‖ : ℂ)⁻¹) * (a * (‖a‖ : ℂ)⁻¹) = a * (star a)⁻¹ := calc
    (a * (‖a‖ : ℂ)⁻¹) * (a * (‖a‖ : ℂ)⁻¹) = a * a * ((‖a‖ : ℂ)⁻¹ * (‖a‖ : ℂ)⁻¹) := by ring
    _ = a * a * ((‖a‖ : ℂ) * (‖a‖ : ℂ))⁻¹ := by rw [mul_inv]
    _ = a * a * (Complex.normSq a : ℂ)⁻¹ := by
      have : (‖a‖ : ℂ) * (‖a‖ : ℂ) = (Complex.normSq a : ℂ) := calc
        (‖a‖ : ℂ) * (‖a‖ : ℂ) = (‖a‖ : ℂ) ^ 2 := by ring
        _ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by norm_cast
        _ = (Complex.normSq a : ℂ) := by rw [Complex.sq_norm a]
      rw [this]
    _ = a * a * (a * star a)⁻¹ := by
      have : (Complex.normSq a : ℂ) = a * star a := Complex.mul_conj a |>.symm
      rw [this]
    _ = a * a * (a⁻¹ * (star a)⁻¹) := by rw [mul_inv]
    _ = a * (a * a⁻¹) * (star a)⁻¹ := by ring
    _ = a * 1 * (star a)⁻¹ := by rw [mul_inv_cancel₀ ha]
    _ = a * (star a)⁻¹ := by ring
  exact H3

lemma exp_two_im_log_neg (a : ℂ) (ha : a ≠ 0) :
    NormedSpace.exp (-2 * Complex.I * ((Complex.log a).im : ℂ)) = a⁻¹ * star a := by
  rw [← Complex.exp_eq_exp_ℂ, neg_mul, neg_mul, Complex.exp_neg]
  have : Complex.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ := by
    have : NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ :=
      exp_two_im_log a ha
    rwa [← Complex.exp_eq_exp_ℂ] at this
  rw [this, mul_inv, inv_inv]

lemma helper_ring1 (x : ℂ) : Complex.I * x * 2 = 2 * Complex.I * x := by ring
lemma helper_ring2 (x : ℂ) : -(Complex.I * x * 2) = -2 * Complex.I * x := by ring
lemma helper_ring3 (x : ℝ) : (x : ℂ) * 2 = 2 * (x : ℂ) := by ring
lemma helper_ring4 (x : ℝ) : -((x : ℂ) * 2) = -2 * (x : ℂ) := by ring

lemma spinorPhi_S_matrix_to_M_diag_eq_0_0 (a : ℂ) (ha : a ≠ 0) :
    (spinorPhi (diag_matrix a ha, (sl2c_conj (diag_matrix a ha))⁻¹)).val.val 0 0 =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D a) (fun x => (x : ℂ)))) 0 0 := by
  have h_exp_re : NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a :=
    exp_two_re_log a ha
  have h_exp_re_neg : NormedSpace.exp (-2 * ((Complex.log a).re : ℂ)) = (a * star a)⁻¹ :=
    exp_two_re_log_neg a ha
  have h_exp_im : NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ :=
    exp_two_im_log a ha
  have h_exp_im_neg : NormedSpace.exp (-2 * Complex.I * ((Complex.log a).im : ℂ)) =
      a⁻¹ * star a := exp_two_im_log_neg a ha
  dsimp [M_D]
  rw [exp_M_D]
  rw [P_D_P_inv_eq_0_0]
  change spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) 0 0 = _
  rw [spinorPhi_matrix_diag_col_0 a ha 0]
  dsimp [spinor_to_vec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ]
  rw [h_exp_im, h_exp_im_neg]
  simp only [starRingEnd_apply]
  ring_nf

lemma spinorPhi_S_matrix_to_M_diag_eq_0_1 (a : ℂ) (ha : a ≠ 0) :
    (spinorPhi (diag_matrix a ha, (sl2c_conj (diag_matrix a ha))⁻¹)).val.val 0 1 =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D a) (fun x => (x : ℂ)))) 0 1 := by
  have h_exp_re : NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a :=
    exp_two_re_log a ha
  have h_exp_re_neg : NormedSpace.exp (-2 * ((Complex.log a).re : ℂ)) = (a * star a)⁻¹ :=
    exp_two_re_log_neg a ha
  have h_exp_im : NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ :=
    exp_two_im_log a ha
  have h_exp_im_neg : NormedSpace.exp (-2 * Complex.I * ((Complex.log a).im : ℂ)) =
      a⁻¹ * star a := exp_two_im_log_neg a ha
  dsimp [M_D]
  rw [exp_M_D]
  rw [P_D_P_inv_eq_0_1]
  change spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) 0 1 = _
  rw [spinorPhi_matrix_diag_col_1 a ha 0]
  dsimp [spinor_to_vec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ]
  ring

lemma spinorPhi_S_matrix_to_M_diag_eq_0_2 (a : ℂ) (ha : a ≠ 0) :
    (spinorPhi (diag_matrix a ha, (sl2c_conj (diag_matrix a ha))⁻¹)).val.val 0 2 =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D a) (fun x => (x : ℂ)))) 0 2 := by
  have h_exp_re : NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a :=
    exp_two_re_log a ha
  have h_exp_re_neg : NormedSpace.exp (-2 * ((Complex.log a).re : ℂ)) = (a * star a)⁻¹ :=
    exp_two_re_log_neg a ha
  have h_exp_im : NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ :=
    exp_two_im_log a ha
  have h_exp_im_neg : NormedSpace.exp (-2 * Complex.I * ((Complex.log a).im : ℂ)) =
      a⁻¹ * star a := exp_two_im_log_neg a ha
  dsimp [M_D]
  rw [exp_M_D]
  rw [P_D_P_inv_eq_0_2]
  change spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) 0 2 = _
  rw [spinorPhi_matrix_diag_col_2 a ha 0]
  dsimp [spinor_to_vec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ]
  ring

lemma spinorPhi_S_matrix_to_M_diag_eq_0_3 (a : ℂ) (ha : a ≠ 0) :
    (spinorPhi (diag_matrix a ha, (sl2c_conj (diag_matrix a ha))⁻¹)).val.val 0 3 =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D a) (fun x => (x : ℂ)))) 0 3 := by
  have h_exp_re : NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a :=
    exp_two_re_log a ha
  have h_exp_re_neg : NormedSpace.exp (-2 * ((Complex.log a).re : ℂ)) = (a * star a)⁻¹ :=
    exp_two_re_log_neg a ha
  have h_exp_im : NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ :=
    exp_two_im_log a ha
  have h_exp_im_neg : NormedSpace.exp (-2 * Complex.I * ((Complex.log a).im : ℂ)) =
      a⁻¹ * star a := exp_two_im_log_neg a ha
  dsimp [M_D]
  rw [exp_M_D]
  rw [P_D_P_inv_eq_0_3]
  change spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) 0 3 = _
  rw [spinorPhi_matrix_diag_col_3 a ha 0]
  dsimp [spinor_to_vec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ]
  rw [h_exp_im, h_exp_im_neg]
  simp only [starRingEnd_apply]
  ring_nf

lemma spinorPhi_S_matrix_to_M_diag_eq_1_0 (a : ℂ) (ha : a ≠ 0) :
    (spinorPhi (diag_matrix a ha, (sl2c_conj (diag_matrix a ha))⁻¹)).val.val 1 0 =
      (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D a) (fun x => (x : ℂ)))) 1 0 := by
  have h_exp_re : NormedSpace.exp (2 * ((Complex.log a).re : ℂ)) = a * star a :=
    exp_two_re_log a ha
  have h_exp_re_neg : NormedSpace.exp (-2 * ((Complex.log a).re : ℂ)) = (a * star a)⁻¹ :=
    exp_two_re_log_neg a ha
  have h_exp_im : NormedSpace.exp (2 * Complex.I * ((Complex.log a).im : ℂ)) = a * (star a)⁻¹ :=
    exp_two_im_log a ha
  have h_exp_im_neg : NormedSpace.exp (-2 * Complex.I * ((Complex.log a).im : ℂ)) =
      a⁻¹ * star a := exp_two_im_log_neg a ha
  dsimp [M_D]
  rw [exp_M_D]
  rw [P_D_P_inv_eq_1_0]
  change spinorPhi_matrix (diag_matrix a ha) ((sl2c_conj (diag_matrix a ha))⁻¹) 1 0 = _
  rw [spinorPhi_matrix_diag_col_0 a ha 1]
  dsimp [spinor_to_vec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ]
  ring


end Geometry.MatrixAnalysis
