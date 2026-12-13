import QFT.Wightman.Framework
import QFT.Wightman.ExtendedTube
import Math.SCV.DistributionEOW
import Math.SCV.HolomorphicExtension
import QFT.Wightman.BHW.ExtendedTubeConnected

namespace QFT
open Geometry Geometry.MatrixAnalysis
open Complex Topology Filter Set
open scoped Matrix MatrixNormed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open MeasureTheory

lemma tubePTScalar_of_hasPTScalar_one (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    (h : R.HasPTScalar 1) (E : TubeExtension W) : TubePTScalar R E := by
  intro n α z _hz
  rw [h]
  have h_prod : ∀ β : Fin n → ι,
      (∏ i : Fin n, ((1 : ℂ) • (1 : Matrix ι ι ℂ)) (α i) (β i)) =
        if α = β then 1 else 0 := by
    intro β
    by_cases hab : α = β
    · subst hab
      simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Finset.prod_const_one]
    · rw [ite_eq_right hab]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact hab (funext hc)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
  simp_rw [h_prod]
  simp

lemma tubePCT_two_of_hasPTScalar (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    {η δ : ℂ} (hδ : R.HasPTScalar δ) (hδ_sq : δ ^ 2 = 1) (E : TubeExtension W)
    (hpct : TubePCT η R E) (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n 2) :
    E.H 2 α (-(z ∘ Fin.rev)) = η * E.H 2 (α ∘ Fin.rev) z :=
  tubePCT_two_of_scalar_pt R E hδ hδ_sq hpct α z hz

lemma tubePCT_two_diag_of_hasDiagInvolutivePT (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    {η : ℂ} (hpt : R.HasDiagInvolutivePT) (E : TubeExtension W)
    (hpct : TubePCT η R E) (c : ι) (z : Fin 2 → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n 2) :
    E.H 2 (fun _ => c) (-(z ∘ Fin.rev)) = η * E.H 2 (fun _ => c) z := by
  obtain ⟨δ, hδ_sq, hδ_entry⟩ := hpt
  have h := hpct 2 (fun _ => c) z hz
  rw [two_mul_two_sub_one_div_two, pow_one] at h
  have h_prod : ∀ β : Fin 2 → ι,
      (∏ i : Fin 2, R.σ (-1, 1) c (β i)) = if β = fun _ => c then 1 else 0 := by
    intro β
    by_cases hbc : β = fun _ => c
    · subst hbc
      simp only [↓reduceIte, hδ_entry c c, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hδ_sq c]
    · rw [ite_eq_right hbc]
      obtain ⟨i, hi⟩ : ∃ i, c ≠ β i := by
        by_contra hc
        push Not at hc
        exact hbc (funext fun j => (hc j).symm)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hδ_entry c (β i), ite_eq_right hi]
  simp_rw [h_prod, ite_mul, one_mul, zero_mul] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

theorem wightman_pct_of_spectrumCondition (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W) :
    WightmanPCT η R W := by
  obtain ⟨E, hcov, htrans⟩ := exists_tube_extension_of_spectrumCondition R W hspec hP
  exact wightman_pct_of_weakLocality_general R W E hcov htrans hloc

section UnconditionalSpinStatistics

open scoped ComplexOrder

lemma StarStructure.map_star_mul_self {R : HolomorphicLorentzRep ι} (S : StarStructure R) :
    S.C.map star * S.C = 1 :=
  mul_eq_one_comm.mp S.involutive

lemma StarStructure.mul_sigma_pt_eq_spinParity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {ε : ℂ} (hε : R.HasSpinParity ε) :
    S.C * R.σ (-1, 1) = ε • ((R.σ (-1, 1)).map star * S.C) := by
  have h_tp : R.σ (1, -1) = ε • R.σ (-1, 1) := by
    calc R.σ (1, -1)
        = 1 * R.σ (1, -1) := (Matrix.one_mul _).symm
      _ = (R.σ (-1, 1) * R.σ (-1, 1)) * R.σ (1, -1) := by rw [sigma_pt_mul_self]
      _ = R.σ (-1, 1) * (R.σ (-1, 1) * R.σ (1, -1)) := Matrix.mul_assoc _ _ _
      _ = R.σ (-1, 1) * (ε • 1) := by rw [sigma_pt_mul_sigma_tp_eq_spinParity R ε hε]
      _ = ε • R.σ (-1, 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
  have h_star_ε : star ε = ε := by
    rcases hε.2 with rfl | rfl <;> simp
  have h_map : (R.σ (1, -1)).map star = ε • (R.σ (-1, 1)).map star := by
    rw [h_tp]
    ext i j
    change star (ε * R.σ (-1, 1) i j) = ε * star (R.σ (-1, 1) i j)
    rw [star_mul', h_star_ε]
  rw [starStructure_intertwine_pt S, h_map, Matrix.smul_mul]

omit [DecidableEq ι] in
def matrixSesq (H : Matrix ι ι ℂ) (u v : ι → ℂ) : ℂ :=
  ∑ a : ι, ∑ c : ι, star (u a) * H a c * v c

lemma matrixSesq_single (H : Matrix ι ι ℂ) (a c : ι) :
    matrixSesq H (Pi.single a 1) (Pi.single c 1) = H a c := by
  unfold matrixSesq
  rw [Fintype.sum_eq_single a (fun r hr => by simp [Pi.single_eq_of_ne hr]),
    Fintype.sum_eq_single c (fun s hs => by simp [Pi.single_eq_of_ne hs])]
  simp

omit [DecidableEq ι] in
lemma matrixSesq_linear_comb (H : Matrix ι ι ℂ) (u v : ι → ℂ) (z : ℂ) :
    matrixSesq H (fun a => z * u a + v a) (fun a => z * u a + v a) =
      (star z * z) * matrixSesq H u u + star z * matrixSesq H u v +
        z * matrixSesq H v u + matrixSesq H v v := by
  unfold matrixSesq
  have h_term : ∀ a c : ι,
      star (z * u a + v a) * H a c * (z * u c + v c) =
        (star z * z) * (star (u a) * H a c * u c) +
          star z * (star (u a) * H a c * v c) +
          z * (star (v a) * H a c * u c) +
          (star (v a) * H a c * v c) := by
    intro a c
    rw [star_add, star_mul']
    ring
  simp_rw [h_term, Finset.sum_add_distrib, ← Finset.mul_sum]

omit [Fintype ι] [DecidableEq ι] in
lemma star_eq_self_of_complex_nonneg {w : ℂ} (hw : 0 ≤ w) : star w = w := by
  have him : w.im = 0 := (Complex.nonneg_iff.mp hw).2.symm
  rw [Complex.star_def]
  exact Complex.ext (Complex.conj_re w) (by rw [Complex.conj_im, him, neg_zero])

omit [DecidableEq ι] in
lemma matrix_conjTranspose_eq_self_of_matrixSesq_nonneg {H : Matrix ι ι ℂ}
    (hH : ∀ u : ι → ℂ, 0 ≤ matrixSesq H u u) :
    H.conjTranspose = H := by
  classical
  have h_sesq_symm : ∀ u v : ι → ℂ, star (matrixSesq H u v) = matrixSesq H v u := by
    intro u v
    let X := matrixSesq H u v
    let Y := matrixSesq H v u
    have huu : star (matrixSesq H u u) = matrixSesq H u u :=
      star_eq_self_of_complex_nonneg (hH u)
    have hvv : star (matrixSesq H v v) = matrixSesq H v v :=
      star_eq_self_of_complex_nonneg (hH v)
    have h1 : star X + star Y = X + Y := by
      have hw := star_eq_self_of_complex_nonneg (hH (fun a => (1 : ℂ) * u a + v a))
      rw [matrixSesq_linear_comb] at hw
      simp only [star_one, one_mul, star_add, huu, hvv] at hw
      dsimp only [X, Y]
      linear_combination hw
    have h2 : Complex.I * star X - Complex.I * star Y = -Complex.I * X + Complex.I * Y := by
      have hw := star_eq_self_of_complex_nonneg (hH (fun a => Complex.I * u a + v a))
      rw [matrixSesq_linear_comb] at hw
      have hI_star : star Complex.I = -Complex.I := by
        rw [Complex.star_def, Complex.conj_I]
      have hI_norm : star Complex.I * Complex.I = 1 := by
        rw [hI_star, neg_mul, Complex.I_mul_I, neg_neg]
      rw [hI_norm, one_mul] at hw
      simp only [star_add, star_mul', hI_star, star_neg, neg_neg, huu, hvv] at hw
      dsimp only [X, Y]
      linear_combination hw
    have h2' : -star X + star Y = X - Y := by
      have hmul := congr_arg (Complex.I * ·) h2
      have hL : Complex.I * (Complex.I * star X - Complex.I * star Y) = -star X + star Y := by
        calc Complex.I * (Complex.I * star X - Complex.I * star Y)
            = (Complex.I * Complex.I) * star X - (Complex.I * Complex.I) * star Y := by ring
          _ = -star X + star Y := by rw [Complex.I_mul_I]; ring
      have hR : Complex.I * (-Complex.I * X + Complex.I * Y) = X - Y := by
        calc Complex.I * (-Complex.I * X + Complex.I * Y)
            = -(Complex.I * Complex.I) * X + (Complex.I * Complex.I) * Y := by ring
          _ = X - Y := by rw [Complex.I_mul_I]; ring
      rwa [hL, hR] at hmul
    change star X = Y
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2'
  ext i j
  rw [Matrix.conjTranspose_apply, ← matrixSesq_single H j i,
    h_sesq_symm (Pi.single j 1) (Pi.single i 1), matrixSesq_single]

omit [DecidableEq ι] in
lemma matrix_eq_zero_of_matrixSesq_eq_zero {H : Matrix ι ι ℂ}
    (hH : ∀ u : ι → ℂ, matrixSesq H u u = 0) :
    H = 0 := by
  classical
  ext i j
  rw [Matrix.zero_apply, ← matrixSesq_single H i j]
  let u : ι → ℂ := Pi.single i 1
  let v : ι → ℂ := Pi.single j 1
  let X := matrixSesq H u v
  let Y := matrixSesq H v u
  have h1 : X + Y = 0 := by
    have hw := hH (fun a => (1 : ℂ) * u a + v a)
    rw [matrixSesq_linear_comb, hH u, hH v] at hw
    simp only [star_one, one_mul, mul_zero, zero_add, add_zero] at hw
    exact hw
  have h2 : -Complex.I * X + Complex.I * Y = 0 := by
    have hw := hH (fun a => Complex.I * u a + v a)
    rw [matrixSesq_linear_comb, hH u, hH v] at hw
    have hI_star : star Complex.I = -Complex.I := by
      rw [Complex.star_def, Complex.conj_I]
    rw [hI_star] at hw
    simp only [mul_zero, zero_add, add_zero] at hw
    exact hw
  have h2' : X - Y = 0 := by
    have hmul := congr_arg (Complex.I * ·) h2
    have hL : Complex.I * (-Complex.I * X + Complex.I * Y) = X - Y := by
      calc Complex.I * (-Complex.I * X + Complex.I * Y)
          = -(Complex.I * Complex.I) * X + (Complex.I * Complex.I) * Y := by ring
        _ = X - Y := by rw [Complex.I_mul_I]; ring
    rwa [hL, mul_zero] at hmul
  change X = 0
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2'

omit [DecidableEq ι] in
lemma matrixSesq_congr_map_star_nonneg {H : Matrix ι ι ℂ}
    (hH : ∀ u : ι → ℂ, 0 ≤ matrixSesq H u u) (Q : Matrix ι ι ℂ) (u : ι → ℂ) :
    0 ≤ matrixSesq (Q * H.map star * Q.conjTranspose) u u := by
  let v : ι → ℂ := fun b => ∑ a : ι, star (u a) * Q a b
  have h_eq : matrixSesq (Q * H.map star * Q.conjTranspose) u u = star (matrixSesq H v v) := by
    have hL : matrixSesq (Q * H.map star * Q.conjTranspose) u u =
        ∑ b : ι, ∑ d : ι, v b * star (H b d) * star (v d) := by
      unfold matrixSesq
      have h_inner : ∀ a : ι,
          (∑ c : ι, star (u a) * (Q * H.map star * Q.conjTranspose) a c * u c) =
            ∑ b : ι, ∑ d : ι, (star (u a) * Q a b) * star (H b d) * star (v d) := by
        intro a
        have h_ac : ∀ c : ι,
            star (u a) * (Q * H.map star * Q.conjTranspose) a c * u c =
              ∑ b : ι, ∑ d : ι,
                (star (u a) * Q a b) * star (H b d) * (u c * star (Q c d)) := by
          intro c
          have h_mat : (Q * H.map star * Q.conjTranspose) a c =
              ∑ b : ι, ∑ d : ι, Q a b * star (H b d) * star (Q c d) := by
            simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
              Finset.sum_mul]
            exact Finset.sum_comm
          rw [h_mat, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
        simp_rw [h_ac]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        change (∑ c : ι, u c * star (Q c d)) = star (∑ c : ι, star (u c) * Q c d)
        rw [star_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [star_mul, star_star, mul_comm]
      simp_rw [h_inner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hR : star (matrixSesq H v v) =
        ∑ b : ι, ∑ d : ι, v b * star (H b d) * star (v d) := by
      unfold matrixSesq
      rw [star_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [star_mul, star_star]
      ring
    exact hL.trans hR.symm
  rw [h_eq, star_eq_self_of_complex_nonneg (hH v)]
  exact hH v

theorem eq_zero_of_psd_pct_pair_ne_spinParity
    {C P M₁ M₂ : Matrix ι ι ℂ} {η ε : ℂ}
    (hC : C.map star * C = 1)
    (hP_sq : P * P = 1)
    (hCP : C * P = ε • (P.map star * C))
    (hε : ε = 1 ∨ ε = -1)
    (hM₁ : M₁ = η • (P * M₂.transpose * P.transpose))
    (hM₂ : M₂ = η • (P * M₁.transpose * P.transpose))
    (hH₁ : ∀ u : ι → ℂ, 0 ≤ matrixSesq (C * M₁) u u)
    (hH₂ : ∀ u : ι → ℂ, 0 ≤ matrixSesq (C * M₂) u u)
    (h_wrong : η ≠ ε) :
    M₁ = 0 := by
  have hM₁_sq : M₁ = (η ^ 2) • M₁ := by
    have hM₂_tr : M₂.transpose = η • (P * M₁ * P.transpose) := by
      rw [hM₂, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hP_tr_sq : P.transpose * P.transpose = 1 := by
      rw [← Matrix.transpose_mul, hP_sq, Matrix.transpose_one]
    calc M₁
        = η • (P * M₂.transpose * P.transpose) := hM₁
      _ = η • (P * (η • (P * M₁ * P.transpose)) * P.transpose) := by rw [hM₂_tr]
      _ = (η ^ 2) • ((P * P) * M₁ * (P.transpose * P.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq, Matrix.mul_assoc]
      _ = (η ^ 2) • M₁ := by rw [hP_sq, hP_tr_sq, Matrix.one_mul, Matrix.mul_one]
  by_cases hη_sq : η ^ 2 = 1
  · have hη_pm : η = 1 ∨ η = -1 := sq_eq_one_iff.mp hη_sq
    have hηε : η * ε = -1 := by
      rcases hη_pm with rfl | rfl <;> rcases hε with rfl | rfl
      · exact absurd rfl h_wrong
      · norm_num
      · norm_num
      · exact absurd rfl h_wrong
    let H₁ := C * M₁
    let H₂ := C * M₂
    let Q := P.map star * C
    have hH₂_herm : H₂.conjTranspose = H₂ := matrix_conjTranspose_eq_self_of_matrixSesq_nonneg hH₂
    have hH₂_tr : H₂.transpose = H₂.map star := by
      ext i j
      have hij := congr_fun (congr_fun hH₂_herm j) i
      rw [Matrix.conjTranspose_apply] at hij
      exact hij.symm
    have hC_map_tr : (C.map star).transpose = C.conjTranspose := by
      ext i j
      rfl
    have hM₂_tr : M₂.transpose = H₂.map star * C.conjTranspose := by
      have hM₂_eq : M₂ = C.map star * H₂ := by
        calc M₂
            = 1 * M₂ := (Matrix.one_mul _).symm
          _ = (C.map star * C) * M₂ := by rw [hC]
          _ = C.map star * H₂ := Matrix.mul_assoc _ _ _
      calc M₂.transpose
          = (C.map star * H₂).transpose := by rw [hM₂_eq]
        _ = H₂.transpose * (C.map star).transpose := Matrix.transpose_mul _ _
        _ = H₂.map star * C.conjTranspose := by rw [hH₂_tr, hC_map_tr]
    have hQ_ct : Q.conjTranspose = C.conjTranspose * P.transpose := by
      dsimp [Q]
      rw [Matrix.conjTranspose_mul]
      congr 1
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    have hH₁_neg : H₁ = -(Q * H₂.map star * Q.conjTranspose) := by
      calc H₁
          = C * (η • (P * M₂.transpose * P.transpose)) := by dsimp [H₁]; rw [hM₁]
        _ = η • ((C * P) * M₂.transpose * P.transpose) := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc]
        _ = η • ((ε • Q) * (H₂.map star * C.conjTranspose) * P.transpose) := by
            rw [hCP, hM₂_tr]
        _ = (η * ε) • (Q * H₂.map star * (C.conjTranspose * P.transpose)) := by
            simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        _ = (-1 : ℂ) • (Q * H₂.map star * Q.conjTranspose) := by rw [hηε, hQ_ct]
        _ = -(Q * H₂.map star * Q.conjTranspose) := neg_one_smul _ _
    have hH₁_sesq_zero : ∀ u : ι → ℂ, matrixSesq H₁ u u = 0 := by
      intro u
      have h_pos1 : 0 ≤ matrixSesq H₁ u u := hH₁ u
      have h_pos2 : 0 ≤ matrixSesq (Q * H₂.map star * Q.conjTranspose) u u :=
        matrixSesq_congr_map_star_nonneg hH₂ Q u
      have h_neg_sesq : matrixSesq H₁ u u =
          -matrixSesq (Q * H₂.map star * Q.conjTranspose) u u := by
        rw [hH₁_neg]
        unfold matrixSesq
        simp [Matrix.neg_apply, Finset.sum_neg_distrib]
      have h_le0 : matrixSesq H₁ u u ≤ 0 := by
        rw [h_neg_sesq]
        exact neg_nonpos.mpr h_pos2
      exact le_antisymm h_le0 h_pos1
    have hH₁_zero : H₁ = 0 := matrix_eq_zero_of_matrixSesq_eq_zero hH₁_sesq_zero
    calc M₁
        = 1 * M₁ := (Matrix.one_mul _).symm
      _ = (C.map star * C) * M₁ := by rw [hC]
      _ = C.map star * H₁ := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hH₁_zero, Matrix.mul_zero]
  · have h_sub_zero : (1 - η ^ 2) • M₁ = 0 := by
      rw [sub_smul, one_smul, ← hM₁_sq, sub_self]
    have h_ne : 1 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hη_sq)
    exact (smul_eq_zero.mp h_sub_zero).resolve_left h_ne

omit [Fintype ι] [DecidableEq ι] in
def twoPointIdx (b c : ι) : Fin 2 → ι :=
  Fin.append (fun _ : Fin 1 => b) (fun _ : Fin 1 => c)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma twoPointIdx_zero (b c : ι) : twoPointIdx b c 0 = b := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma twoPointIdx_one (b c : ι) : twoPointIdx b c 1 = c := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma fin2_eq_twoPointIdx (γ : Fin 2 → ι) : γ = twoPointIdx (γ 0) (γ 1) := by
  ext r
  fin_cases r <;> rfl

omit [Fintype ι] [DecidableEq ι] in
noncomputable def twoPointPosMat (W : WightmanFamily ι)
    (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) : Matrix ι ι ℂ :=
  fun b c => W 2 (twoPointIdx b c) (schwartzSplitRevMul 1 1 φ φ)

noncomputable def schwartzConjNeg
    (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  schwartzConj (schwartzNeg 1 φ)

@[simp]
lemma schwartzConjNeg_involutive (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzConjNeg (schwartzConjNeg φ) = φ := by
  ext x
  simp [schwartzConjNeg]

lemma twoPointPosMat_psd_of_positivity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (W : WightmanFamily ι) (hpos : Positivity S W)
    (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (u : ι → ℂ) :
    0 ≤ matrixSesq (S.C * twoPointPosMat W φ) u u := by
  let F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ := fun j α =>
    match j with
    | 1 => u (α 0) • φ
    | _ => 0
  let G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ :=
    fun j k α α' => schwartzSplitRevMul j k (F j α) (F k α')
  have h0_pos := hpos 1 F G (fun j k α α' x => schwartzSplitRevMul_apply j k (F j α) (F k α') x)
  have hG_zero_left : ∀ (k : ℕ) (α : Fin 0 → ι) (α' : Fin k → ι), G 0 k α α' = 0 := by
    intro k α α'
    ext x
    change schwartzSplitRevMul 0 k (0 : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) (F k α') x = 0
    rw [schwartzSplitRevMul_apply]
    simp
  have hG_zero_right : ∀ (j : ℕ) (α : Fin j → ι) (α' : Fin 0 → ι), G j 0 α α' = 0 := by
    intro j α α'
    ext x
    change schwartzSplitRevMul j 0 (F j α) (0 : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) x = 0
    rw [schwartzSplitRevMul_apply]
    simp
  have h_range2 : ∀ g : ℕ → ℂ, ∑ m ∈ Finset.range (1 + 1), g m = g 0 + g 1 := by
    intro g
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [h_range2, h_range2, h_range2] at h0_pos
  simp only [hG_zero_left, hG_zero_right, map_zero, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero] at h0_pos
  have hG_one : ∀ α α' : Fin 1 → ι,
      G 1 1 α α' = (star (u (α 0)) * u (α' 0)) • schwartzSplitRevMul 1 1 φ φ := by
    intro α α'
    ext x
    change schwartzSplitRevMul 1 1 (u (α 0) • φ) (u (α' 0) • φ) x =
      ((star (u (α 0)) * u (α' 0)) • schwartzSplitRevMul 1 1 φ φ) x
    simp only [schwartzSplitRevMul_apply, smul_apply, smul_eq_mul, map_mul, Complex.star_def]
    ring
  have h_sum_eq : (∑ α : Fin 1 → ι, ∑ α' : Fin 1 → ι, ∑ β : Fin 1 → ι,
      (∏ i : Fin 1, S.C (α i) (β i)) *
        W 2 (Fin.append (β ∘ Fin.rev) α') (G 1 1 α α')) =
      matrixSesq (S.C * twoPointPosMat W φ) u u := by
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp_rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    unfold matrixSesq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hG_one, map_smul, smul_eq_mul, Fin.prod_univ_one]
    have h_app : Fin.append (((Equiv.funUnique (Fin 1) ι).symm b) ∘ Fin.rev)
        ((Equiv.funUnique (Fin 1) ι).symm c) = twoPointIdx b c := by
      ext r
      fin_cases r <;> rfl
    have h_fu : ∀ y : ι, (Equiv.funUnique (Fin 1) ι).symm y 0 = y := fun _ => rfl
    rw [h_app]
    simp_rw [h_fu]
    dsimp [twoPointPosMat]
    ring
  rwa [h_sum_eq] at h0_pos

lemma twoPointPosMat_pct_of_wightmanPCT (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hpct : WightmanPCT η R W) (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    twoPointPosMat W φ =
      η • (R.σ (-1, 1) * (twoPointPosMat W (schwartzConjNeg φ)).transpose *
        (R.σ (-1, 1)).transpose) := by
  ext b c
  have hf_rev : ∀ x : Fin 2 → Fin 4 → ℝ,
      schwartzSplitRevMul 1 1 (schwartzConjNeg φ) (schwartzConjNeg φ) (fun i => -x (Fin.rev i)) =
        schwartzSplitRevMul 1 1 φ φ x := by
    intro x
    rw [schwartzSplitRevMul_apply, schwartzSplitRevMul_apply]
    have hL : (fun i : Fin 1 => -x (Fin.rev (Fin.castAdd 1 (Fin.rev i)))) =
        fun _ => -x 1 := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    have hR : (fun i : Fin 1 => -x (Fin.rev (Fin.natAdd 1 i))) =
        fun _ => -x 0 := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    have h1 : - (fun _ : Fin 1 => -x 1) = fun i : Fin 1 => x (Fin.natAdd 1 i) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    have h0 : - (fun _ : Fin 1 => -x 0) = fun i : Fin 1 => x (Fin.castAdd 1 (Fin.rev i)) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    rw [hL, hR]
    dsimp [schwartzConjNeg]
    rw [h1, h0, ← Complex.star_def, star_star, mul_comm]
  have h_lhs : twoPointPosMat W φ b c =
      η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (twoPointIdx b c i) (β i)) *
          twoPointPosMat W (schwartzConjNeg φ) (β 1) (β 0) := by
    change W 2 (twoPointIdx b c) (schwartzSplitRevMul 1 1 φ φ) = _
    rw [hpct 2 (twoPointIdx b c) _ _ hf_rev, two_mul_two_sub_one_div_two, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    have h_rev : β ∘ Fin.rev = twoPointIdx (β 1) (β 0) := by
      ext r
      fin_cases r <;> rfl
    rw [h_rev]
    rfl
  have h_rhs :
      (η • (R.σ (-1, 1) * (twoPointPosMat W (schwartzConjNeg φ)).transpose *
        (R.σ (-1, 1)).transpose)) b c =
      η * ∑ d₁ : ι, ∑ d₀ : ι,
        R.σ (-1, 1) b d₀ * twoPointPosMat W (schwartzConjNeg φ) d₁ d₀ * R.σ (-1, 1) c d₁ := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Finset.sum_mul]
  rw [h_lhs, h_rhs]
  congr 1
  let e2 : (ι × ι) ≃ (Fin 2 → ι) :=
    { toFun := fun p => twoPointIdx p.1 p.2
      invFun := fun β => (β 0, β 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun β => (fin2_eq_twoPointIdx β).symm }
  rw [← e2.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₀ _ => ?_
  rw [Fin.prod_univ_two]
  dsimp [e2]
  ring

theorem wrong_statistics_wightman_two_eq_zero {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (W : WightmanFamily ι) {η ε : ℂ}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hpos : Positivity S W) (hε : R.HasSpinParity ε)
    (hloc : WeakLocality η W) (h_wrong : η ≠ ε) (β : Fin 2 → ι) :
    W 2 β = 0 := by
  have hpct : WightmanPCT η R W := wightman_pct_of_spectrumCondition R W hspec hP hloc
  have h_mat_zero : ∀ φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ, twoPointPosMat W φ = 0 := by
    intro φ
    refine eq_zero_of_psd_pct_pair_ne_spinParity
      S.map_star_mul_self (sigma_pt_mul_self R) (S.mul_sigma_pt_eq_spinParity hε) hε.2
      (twoPointPosMat_pct_of_wightmanPCT R W hpct φ)
      (by simpa [schwartzConjNeg_involutive] using
        twoPointPosMat_pct_of_wightmanPCT R W hpct (schwartzConjNeg φ))
      (twoPointPosMat_psd_of_positivity S W hpos φ)
      (twoPointPosMat_psd_of_positivity S W hpos (schwartzConjNeg φ))
      h_wrong
  have h_diag_zero : ∀ φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
      W 2 β (schwartzProdSplit 1 1 (schwartzConj φ) φ) = 0 := by
    intro φ
    rw [fin2_eq_twoPointIdx β]
    exact congr_fun (congr_fun (h_mat_zero φ) (β 0)) (β 1)
  refine wightman_two_eq_zero_of_schwartzProdSplit_eq_zero R W hspec hP β fun ψ₁ ψ₂ => ?_
  let u := schwartzConj ψ₁
  let X := W 2 β (schwartzProdSplit 1 1 (schwartzConj u) ψ₂)
  let Y := W 2 β (schwartzProdSplit 1 1 (schwartzConj ψ₂) u)
  have h1 : X + Y = 0 := by
    have h0 := h_diag_zero (u + ψ₂)
    rw [schwartzConj_add, schwartzProdSplit_add_left, schwartzProdSplit_add_right,
      schwartzProdSplit_add_right, map_add, map_add, map_add,
      h_diag_zero u, h_diag_zero ψ₂] at h0
    dsimp [X, Y]
    linear_combination h0
  have h2 : Complex.I * X - Complex.I * Y = 0 := by
    have h0 := h_diag_zero (u + Complex.I • ψ₂)
    have hI_star : star Complex.I = -Complex.I := by
      rw [Complex.star_def, Complex.conj_I]
    have hI_prod : schwartzProdSplit 1 1 (schwartzConj (Complex.I • ψ₂)) (Complex.I • ψ₂) =
        schwartzProdSplit 1 1 (schwartzConj ψ₂) ψ₂ := by
      rw [schwartzConj_smul, schwartzProdSplit_smul_left, schwartzProdSplit_smul_right,
        smul_smul, hI_star, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [schwartzConj_add, schwartzProdSplit_add_left, schwartzProdSplit_add_right,
      schwartzProdSplit_add_right, hI_prod, schwartzConj_smul,
      schwartzProdSplit_smul_left, schwartzProdSplit_smul_right, hI_star,
      map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      h_diag_zero u, h_diag_zero ψ₂] at h0
    dsimp [X, Y]
    linear_combination h0
  have h2' : -X + Y = 0 := by
    have hmul := congr_arg (Complex.I * ·) h2
    have hL : Complex.I * (Complex.I * X - Complex.I * Y) = -X + Y := by
      calc Complex.I * (Complex.I * X - Complex.I * Y)
          = (Complex.I * Complex.I) * X - (Complex.I * Complex.I) * Y := by ring
        _ = -X + Y := by rw [Complex.I_mul_I]; ring
    rwa [hL, mul_zero] at hmul
  have hX : X = 0 := by
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2'
  dsimp [X, u] at hX
  rwa [schwartzConj_conj] at hX

theorem spin_statistics_of_spectrumCondition {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (W : WightmanFamily ι) {η ε : ℂ}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hpos : Positivity S W) (hε : R.HasSpinParity ε)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ β : Fin 2 → ι, W 2 β ≠ 0) :
    η = ε := by
  by_contra h_wrong
  obtain ⟨β, hW_ne⟩ := h_nondeg
  exact hW_ne (wrong_statistics_wightman_two_eq_zero S W hspec hP hpos hε hloc h_wrong β)

end UnconditionalSpinStatistics

section GeneralDimensionJostEOW

open scoped Distributions ContDiff

lemma zero_notMem_forwardTubeConeFlat {n : ℕ} (hn : ¬ n ≤ 1) :
    (0 : Fin (n * 4) → ℝ) ∉ forwardTubeConeFlat n := by
  intro h0
  have hn1 : (0 : ℕ) + 1 < n := by omega
  have hcone := h0 ⟨0, by omega⟩ hn1
  have h00 : (0 : ℝ) < 0 := by simpa using hcone.1
  exact lt_irrefl 0 h00

lemma isOpen_jost_points_n (n : ℕ) : IsOpen (jost_points_n n) := by
  by_cases hn : n ≤ 1
  · have h_univ : jost_points_n n = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      intro v hv
      have h_emp : jost_differences_n n x = ∅ := by
        ext w
        simp only [jost_differences_n, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hi, -⟩
        omega
      rw [jost_convex_hull, h_emp, convexHull_empty] at hv
      exact False.elim hv
    rw [h_univ]
    exact isOpen_univ
  · rw [Metric.isOpen_iff]
    intro x hx
    have hn1 : (0 : ℕ) + 1 < n := by omega
    have h_ne : jost_convex_hull n x ≠ ∅ := by
      apply Set.nonempty_iff_ne_empty.mp
      refine ⟨x ⟨0, by omega⟩ - x ⟨1, hn1⟩, subset_convexHull ℝ _ ⟨⟨0, by omega⟩, hn1, rfl⟩⟩
    rcases spacelike_margin (jost_convex_hull_compact n x) (jost_convex_hull_convex n x) hx with
      h_emp | ⟨ε, hε_pos, hε_margin⟩
    · exact False.elim (h_ne h_emp)
    have h_norm_hull : ∀ v ∈ jost_convex_hull n x, ‖v‖ ≤ 2 * ‖x‖ := by
      have h_sub : jost_differences_n n x ⊆ Metric.closedBall (0 : Fin 4 → ℝ) (2 * ‖x‖) := by
        rintro v ⟨i, hi, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x i - x ⟨i.val + 1, hi⟩‖
            ≤ ‖x i‖ + ‖x ⟨i.val + 1, hi⟩‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖x‖ := add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm x ⟨i.val + 1, hi⟩)
          _ = 2 * ‖x‖ := by ring
      intro v hv
      have hv_cb := convexHull_min h_sub (convex_closedBall (0 : Fin 4 → ℝ) (2 * ‖x‖)) hv
      rwa [Metric.mem_closedBall, dist_zero_right] at hv_cb
    let δ : ℝ := min (1 / 4) (ε / (128 * (‖x‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ_pos, fun x' hx' w hw => ?_⟩
    have hx'_lt : ‖x' - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
    let S : Set (Fin 4 → ℝ) :=
      { u | ∃ v ∈ jost_convex_hull n x, ‖u - v‖ ≤ 2 * ‖x' - x‖ }
    have hS_conv : Convex ℝ S := by
      rintro u₁ ⟨v₁, hv₁, h₁⟩ u₂ ⟨v₂, hv₂, h₂⟩ a b ha hb hab
      refine ⟨a • v₁ + b • v₂, (jost_convex_hull_convex n x) hv₁ hv₂ ha hb hab, ?_⟩
      have h_lin : (a • u₁ + b • u₂) - (a • v₁ + b • v₂) =
          a • (u₁ - v₁) + b • (u₂ - v₂) := by
        ext μ; simp; ring
      rw [h_lin]
      calc ‖a • (u₁ - v₁) + b • (u₂ - v₂)‖
          ≤ ‖a • (u₁ - v₁)‖ + ‖b • (u₂ - v₂)‖ := norm_add_le _ _
        _ = a * ‖u₁ - v₁‖ + b * ‖u₂ - v₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (2 * ‖x' - x‖) + b * (2 * ‖x' - x‖) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
        _ = (a + b) * (2 * ‖x' - x‖) := by ring
        _ = 2 * ‖x' - x‖ := by rw [hab, one_mul]
    have h_diff_sub : jost_differences_n n x' ⊆ S := by
      rintro u ⟨i, hi, rfl⟩
      refine ⟨x i - x ⟨i.val + 1, hi⟩, subset_convexHull ℝ _ ⟨i, hi, rfl⟩, ?_⟩
      have h_eq : (x' i - x' ⟨i.val + 1, hi⟩) - (x i - x ⟨i.val + 1, hi⟩) =
          (x' - x) i - (x' - x) ⟨i.val + 1, hi⟩ := by
        ext μ; simp; ring
      rw [h_eq]
      calc ‖(x' - x) i - (x' - x) ⟨i.val + 1, hi⟩‖
          ≤ ‖(x' - x) i‖ + ‖(x' - x) ⟨i.val + 1, hi⟩‖ := norm_sub_le _ _
        _ ≤ ‖x' - x‖ + ‖x' - x‖ :=
            add_le_add (norm_le_pi_norm (x' - x) i) (norm_le_pi_norm (x' - x) ⟨i.val + 1, hi⟩)
        _ = 2 * ‖x' - x‖ := by ring
    obtain ⟨v, hv_mem, h_uv⟩ := convexHull_min h_diff_sub hS_conv hw
    let d : Fin 4 → ℝ := w - v
    have hw_eq : w = v + d := by ext μ; simp [d]
    have hd_lt : ‖d‖ < 2 * δ := lt_of_le_of_lt h_uv (by linarith)
    have hv_le : ‖v‖ ≤ 2 * (‖x‖ + 1) := (h_norm_hull v hv_mem).trans (by linarith)
    have h_bilin : minkowskiInner w w ≤
        minkowskiInner v v + 8 * ‖v‖ * ‖d‖ + 4 * ‖d‖ ^ 2 := by
      have hexp : minkowskiInner (v + d) (v + d) =
          minkowskiInner v v + 2 * minkowskiInner v d + minkowskiInner d d := by
        simp only [minkowskiInner_explicit, Pi.add_apply]
        ring
      rw [hw_eq, hexp]
      have hvd := (le_abs_self (minkowskiInner v d)).trans (minkowskiInner_le_norm v d)
      have hdd := (le_abs_self (minkowskiInner d d)).trans (minkowskiInner_le_norm d d)
      nlinarith
    have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ2 : δ ≤ ε / (128 * (‖x‖ + 1)) := min_le_right _ _
    have h_prod : 128 * (‖x‖ + 1) * δ ≤ ε := by
      have hpos : (0 : ℝ) < 128 * (‖x‖ + 1) := by positivity
      calc 128 * (‖x‖ + 1) * δ
          ≤ 128 * (‖x‖ + 1) * (ε / (128 * (‖x‖ + 1))) := mul_le_mul_of_nonneg_left hδ2 hpos.le
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    have h_vv := hε_margin v hv_mem
    dsimp [is_spacelike]
    have hd_sq : 4 * ‖d‖ ^ 2 ≤ 8 * δ := by
      have hd_nn : 0 ≤ ‖d‖ := norm_nonneg d
      nlinarith
    have hvd_bd : 8 * ‖v‖ * ‖d‖ ≤ 32 * (‖x‖ + 1) * δ := by
      nlinarith [norm_nonneg v, norm_nonneg d, norm_nonneg x]
    have hδ_le_x : 8 * δ ≤ 32 * (‖x‖ + 1) * δ := by
      nlinarith [norm_nonneg x, hδ_pos]
    linarith

lemma jost_inter_perm_nonempty (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (jost_points_n n ∩ { x | (x ∘ σ) ∈ jost_points_n n }).Nonempty := by
  let x : Fin n → Fin 4 → ℝ := fun i => ![0, (i.val : ℝ), ((σ.symm i).val : ℝ), 0]
  refine ⟨x, ⟨?_, ?_⟩⟩
  · let H₁ : Set (Fin 4 → ℝ) := { v | v 0 = 0 ∧ v 1 ≤ -1 }
    have hH₁_conv : Convex ℝ H₁ := by
      rintro v₁ ⟨h₁0, h₁1⟩ v₂ ⟨h₂0, h₂1⟩ a b ha hb hab
      refine ⟨by simp [h₁0, h₂0], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have h_sub₁ : jost_differences_n n x ⊆ H₁ := by
      rintro v ⟨i, hi, rfl⟩
      refine ⟨by simp [x], ?_⟩
      change (i.val : ℝ) - ((i.val + 1 : ℕ) : ℝ) ≤ -1
      push_cast
      linarith
    intro v hv
    obtain ⟨hv0, hv1⟩ := convexHull_min h_sub₁ hH₁_conv hv
    dsimp [is_spacelike]
    rw [minkowskiInner_explicit, hv0]
    nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  · let H₂ : Set (Fin 4 → ℝ) := { v | v 0 = 0 ∧ v 2 ≤ -1 }
    have hH₂_conv : Convex ℝ H₂ := by
      rintro v₁ ⟨h₁0, h₁2⟩ v₂ ⟨h₂0, h₂2⟩ a b ha hb hab
      refine ⟨by simp [h₁0, h₂0], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have h_sub₂ : jost_differences_n n (x ∘ σ) ⊆ H₂ := by
      rintro v ⟨i, hi, rfl⟩
      refine ⟨by simp [x], ?_⟩
      change ((σ.symm (σ i)).val : ℝ) - ((σ.symm (σ ⟨i.val + 1, hi⟩)).val : ℝ) ≤ -1
      simp only [Equiv.symm_apply_apply]
      push_cast
      linarith
    intro v hv
    obtain ⟨hv0, hv2⟩ := convexHull_min h_sub₂ hH₂_conv hv
    dsimp [is_spacelike]
    rw [minkowskiInner_explicit, hv0]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]

lemma measurePreserving_permCoordCLE (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasureTheory.MeasurePreserving (permCoordCLE n σ)
      MeasureTheory.volume MeasureTheory.volume where
  measurable := (permCoordCLE n σ).continuous.measurable
  map_eq := by
    refine (MeasureTheory.Measure.pi_eq fun s hs => ?_).symm
    rw [MeasureTheory.Measure.map_apply (permCoordCLE n σ).continuous.measurable
        (MeasurableSet.univ_pi hs)]
    have h_pre : (permCoordCLE n σ) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n => s (σ.symm i)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      change (∀ j : Fin n, x (σ j) ∈ s j) ↔ ∀ i : Fin n, x i ∈ s (σ.symm i)
      constructor
      · intro h i
        simpa using h (σ.symm i)
      · intro h j
        simpa using h (σ j)
    rw [h_pre, MeasureTheory.volume_pi_pi]
    exact σ.symm.prod_comp (fun i => MeasureTheory.volume (s i))

lemma integral_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (g : (Fin n → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, g (x ∘ σ)) = ∫ x, g x := by
  have h_mp := measurePreserving_permCoordCLE n σ
  have h_emb : MeasurableEmbedding (permCoordCLE n σ) :=
    (permCoordCLE n σ).toHomeomorph.isClosedEmbedding.measurableEmbedding
  exact h_mp.integral_comp h_emb g

theorem spinor_H_ext_perm_eq_on_jost_inter (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (α : Fin n → ι)
    {x : Fin n → Fin 4 → ℝ} (hx₁ : x ∈ jost_points_n n) (hx₂ : (x ∘ σ) ∈ jost_points_n n) :
    spinor_H_ext R W E n α (coeReal n x) =
      η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (coeReal n (x ∘ σ)) := by
  have hperm_loc : PermSpacelikeLocality η W := PermSpacelikeLocality.of_localCommutativity hloc
  let J_σ : Set (Fin n → Fin 4 → ℝ) := jost_points_n n ∩ { y | (y ∘ σ) ∈ jost_points_n n }
  have hJ_open : IsOpen J_σ :=
    (isOpen_jost_points_n n).inter
      ((isOpen_jost_points_n n).preimage (permCoordCLE n σ).continuous)
  let O_σ : TopologicalSpace.Opens (Fin (n * 4) → ℝ) :=
    ⟨(spacetimeFlatCLE n).symm ⁻¹' J_σ, hJ_open.preimage (spacetimeFlatCLE n).symm.continuous⟩
  let g₁ : (Fin (n * 4) → ℝ) → ℂ :=
    fun u => spinor_H_ext R W E n α (coeReal n ((spacetimeFlatCLE n).symm u))
  let g₂ : (Fin (n * 4) → ℝ) → ℂ :=
    fun u => η ^ permInversions σ *
      spinor_H_ext R W E n (α ∘ σ) (coeReal n (((spacetimeFlatCLE n).symm u) ∘ σ))
  have h_coe_cont : Continuous (fun y : Fin n → Fin 4 → ℝ => coeReal n y) :=
    continuous_pi fun i => continuous_pi fun μ =>
      Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply i))
  have hg₁_contOn : ContinuousOn g₁ O_σ :=
    (spinor_H_ext_analyticOnNhd R W E h_cov n α).continuousOn.comp
      (h_coe_cont.comp (spacetimeFlatCLE n).symm.continuous).continuousOn
      (fun u hu => coeReal_mem_extended_tube_of_mem_jost_points n hu.1)
  have hg₂_contOn : ContinuousOn g₂ O_σ :=
    continuousOn_const.mul
      ((spinor_H_ext_analyticOnNhd R W E h_cov n (α ∘ σ)).continuousOn.comp
        (h_coe_cont.comp ((permCoordCLE n σ).continuous.comp
          (spacetimeFlatCLE n).symm.continuous)).continuousOn
        (fun u hu => coeReal_mem_extended_tube_of_mem_jost_points n hu.2))
  have hg₁_loc : MeasureTheory.LocallyIntegrableOn g₁ O_σ MeasureTheory.volume :=
    hg₁_contOn.locallyIntegrableOn O_σ.isOpen.measurableSet
  have hg₂_loc : MeasureTheory.LocallyIntegrableOn g₂ O_σ MeasureTheory.volume :=
    hg₂_contOn.locallyIntegrableOn O_σ.isOpen.measurableSet
  have h_eq_dist : Distribution.EqualOn O_σ
      (Distribution.ofLocallyIntegrableOn O_σ g₁)
      (Distribution.ofLocallyIntegrableOn O_σ g₂)
      O_σ subset_rfl := by
    intro φ _hφ
    rw [Distribution.ofLocallyIntegrableOn_apply hg₁_loc,
        Distribution.ofLocallyIntegrableOn_apply hg₂_loc,
        ← integral_comp_spacetimeFlatCLE n, ← integral_comp_spacetimeFlatCLE n]
    let ψ := Distribution.testFunctionToSchwartzCLM O_σ φ
    let f := schwartzFlatCLM n ψ
    let f' := schwartzPermCLM n σ.symm f
    have hψ_supp : HasCompactSupport (fun u => ψ u) :=
      φ.hasCompactSupport'.comp_left Complex.ofReal_zero
    have hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hasCompactSupport_schwartzFlatCLM n hψ_supp
    have hf'_supp : HasCompactSupport (f' : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hf_supp.comp_homeomorph (permCoordCLE n σ.symm).toHomeomorph
    have hψ_tsupp : tsupport (fun u => ψ u) ⊆ O_σ := by
      refine (closure_mono (fun u hu => ?_)).trans φ.tsupport_subset'
      intro h0
      apply hu
      have h0' : φ u = 0 := h0
      change (φ u : ℂ) = 0
      rw [h0', Complex.ofReal_zero]
    have hf_J : ∀ y ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ), y ∈ J_σ := by
      intro y hy
      have hu : spacetimeFlatCLE n y ∈ O_σ :=
        hψ_tsupp (mem_tsupport_of_comp_continuous (spacetimeFlatCLE n).continuous hy)
      have h_symm : (spacetimeFlatCLE n).symm (spacetimeFlatCLE n y) ∈ J_σ := hu
      rwa [ContinuousLinearEquiv.symm_apply_apply] at h_symm
    have hf_ext : ∀ y ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n y ∈ extended_tube_n n :=
      fun y hy => coeReal_mem_extended_tube_of_mem_jost_points n (hf_J y hy).1
    have hf'_ext : ∀ y ∈ tsupport (f' : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n y ∈ extended_tube_n n := by
      intro y hy
      have hy_pre : permCoordCLE n σ.symm y ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (permCoordCLE n σ.symm).continuous hy
      have h_jost : ((permCoordCLE n σ.symm y) ∘ σ) ∈ jost_points_n n :=
        (hf_J (permCoordCLE n σ.symm y) hy_pre).2
      have h_id : ((permCoordCLE n σ.symm y) ∘ σ) = y := by
        ext i μ
        change y (σ.symm (σ i)) μ = y i μ
        simp
      rw [h_id] at h_jost
      exact coeReal_mem_extended_tube_of_mem_jost_points n h_jost
    have h_int₁ : (∫ y : Fin n → Fin 4 → ℝ,
        g₁ (spacetimeFlatCLE n y) * (φ (spacetimeFlatCLE n y) : ℂ)) = W n α f := by
      rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
        R W E h_cov n α f hf_supp hf_ext]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp [g₁, f, ψ]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have h_int₂ : (∫ y : Fin n → Fin 4 → ℝ,
        g₂ (spacetimeFlatCLE n y) * (φ (spacetimeFlatCLE n y) : ℂ)) =
        η ^ permInversions σ * W n (α ∘ σ) f' := by
      rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
        R W E h_cov n (α ∘ σ) f' hf'_supp hf'_ext,
        ← integral_comp_perm n σ (fun z : Fin n → Fin 4 → ℝ =>
          spinor_H_ext R W E n (α ∘ σ) (coeReal n z) * f' z),
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp [g₂, f', f, ψ]
      rw [ContinuousLinearEquiv.symm_apply_apply, schwartzPermCLM_apply]
      have h_inv : (y ∘ σ) ∘ σ.symm = y := by
        ext i μ
        simp
      rw [h_inv, mul_assoc]
      rfl
    rw [h_int₁, h_int₂]
    refine hperm_loc n σ α f f'
      (fun y hy => jost_points_subset_pairwiseSpacelike n (hf_J y hy).1) (fun y => ?_)
    rw [schwartzPermCLM_apply]
    have h_inv : (y ∘ σ) ∘ σ.symm = y := by
      ext i μ
      simp
    rw [h_inv]
  have h_real_eq : EqOn g₁ g₂ O_σ :=
    Distribution.eqOn_of_equalOn_continuousOn subset_rfl
      hg₁_loc hg₂_loc hg₁_contOn hg₂_contOn h_eq_dist
  have hu_mem : spacetimeFlatCLE n x ∈ O_σ := by
    change (spacetimeFlatCLE n).symm (spacetimeFlatCLE n x) ∈ J_σ
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hx₁, hx₂⟩
  have h_eval := h_real_eq hu_mem
  dsimp [g₁, g₂] at h_eval
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h_eval

lemma continuous_coneGap : Continuous coneGap := by
  unfold coneGap
  refine (continuous_apply 0).sub (Real.continuous_sqrt.comp ?_)
  exact (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
    ((continuous_apply 3).pow 2)

lemma coneGap_smul {s : ℝ} (hs : 0 ≤ s) (v : Fin 4 → ℝ) :
    coneGap (s • v) = s * coneGap v := by
  unfold coneGap
  simp only [Pi.smul_apply, smul_eq_mul]
  have h_sq : (s * v 1) ^ 2 + (s * v 2) ^ 2 + (s * v 3) ^ 2 =
      s ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by ring
  rw [h_sq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  ring

lemma cone_vladimirov_kernel_uniform_exp_decay {n : ℕ} (hn : ¬ n ≤ 1)
    {R_z γ : ℝ} (hR_nn : 0 ≤ R_z) (hγ_pos : 0 < γ)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (hz_norm : ‖z‖ ≤ R_z)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hγ_le : ∀ (i : Fin n) (hi : i.val + 1 < n), s * γ ≤ coneGap (diff_im n z i hi)) :
    ∀ p ∈ tsupport (coneSpectralCutoff n),
      ‖vladimirov_kernel n z p‖ ≤
        Real.exp ((8 * R_z + 6 * (n : ℝ) * R_z + (γ / 2) * (2 + 12 * (n : ℝ))) -
          (s * γ / 2) * ‖p‖) := by
  let B₀ : ℝ := 8 * R_z + 6 * (n : ℝ) * R_z + (γ / 2) * (2 + 12 * (n : ℝ))
  have h_supp : ∀ p ∈ Function.support (coneSpectralCutoff n),
      ‖vladimirov_kernel n z p‖ ≤ Real.exp (B₀ - (s * γ / 2) * ‖p‖) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro p hp
    rw [vladimirov_kernel_norm]
    apply Real.exp_le_exp.mpr
    rw [abel_summation_minkowskiInner_general m p z]
    obtain ⟨htot, hstep⟩ := coneSpectralCutoff_support_bounds (m + 1) hp
    have h_last_bound :
        minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im) ≤
          8 * R_z := by
      have h1 := minkowskiInner_le_norm (total_momentum_LM (m + 1) p)
        (fun μ => (z (Fin.last m) μ).im)
      have h_im_norm : ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖ ≤ R_z := by
        rw [pi_norm_le_iff_of_nonneg hR_nn]
        intro μ
        rw [Real.norm_eq_abs]
        exact ((Complex.abs_im_le_norm (z (Fin.last m) μ)).trans
          ((norm_le_pi_norm (z (Fin.last m)) μ).trans
            (norm_le_pi_norm z (Fin.last m)))).trans hz_norm
      have h_le_abs := le_abs_self
        (minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im))
      have h_prod : 4 * ‖total_momentum_LM (m + 1) p‖ *
          ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖ ≤ 8 * R_z := by
        calc 4 * ‖total_momentum_LM (m + 1) p‖ * ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖
            ≤ 4 * 2 * R_z := by gcongr
          _ = 8 * R_z := by ring
      linarith
    rw [totalConePairing_succ]
    have h_diff0_le : ∀ i : Fin m,
        diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt) 0 ≤ 2 * R_z := by
      intro i
      have h1 : |(z i.castSucc 0).im| ≤ R_z :=
        ((Complex.abs_im_le_norm _).trans
          ((norm_le_pi_norm _ 0).trans (norm_le_pi_norm z _))).trans hz_norm
      have h2 : |(z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0).im| ≤ R_z :=
        ((Complex.abs_im_le_norm _).trans
          ((norm_le_pi_norm _ 0).trans (norm_le_pi_norm z _))).trans hz_norm
      change -((z i.castSucc 0).im - (z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0).im) ≤ 2 * R_z
      linarith [neg_abs_le (z i.castSucc 0).im,
        le_abs_self (z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0).im]
    have h_each : ∀ i : Fin m,
        -minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
            (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)) ≤
          6 * R_z - (s * γ) * (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
      intro i
      let q := partial_sum_p (m + 1) p i.castSucc
      let v := diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)
      have hq_cone := (shifted_mem_closed_cone_of_coneStepArg_pos
        (hstep i.castSucc (Nat.succ_lt_succ i.isLt))).1
      have h_gap := minkowskiInner_ge_coneGap v (q + (3 : ℝ) • unit_time_vector) hq_cone
      have h_lin : minkowskiInner (q + (3 : ℝ) • unit_time_vector) v =
          minkowskiInner q v + 3 * v 0 := by
        simp [minkowskiInner_explicit, unit_time_vector]
        ring
      have h_q0 : (q + (3 : ℝ) • unit_time_vector) 0 = q 0 + 3 := by
        simp [unit_time_vector]
      rw [h_lin, h_q0] at h_gap
      have hq0_nn : 0 ≤ q 0 + 3 := by
        have h0 := hq_cone.1
        rwa [h_q0] at h0
      have hγ_i := hγ_le i.castSucc (Nat.succ_lt_succ i.isLt)
      have h_mul : (s * γ) * (q 0 + 3) ≤ coneGap v * (q 0 + 3) :=
        mul_le_mul_of_nonneg_right hγ_i hq0_nn
      have hv0 := h_diff0_le i
      linarith
    have h_sum_neg : -(∑ i : Fin m, minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
          (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt))) ≤
        6 * ((m + 1 : ℕ) : ℝ) * R_z -
          (s * γ) * ∑ i : Fin m, (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
      rw [← Finset.sum_neg_distrib]
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_each i)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum Finset.univ _ (s * γ)] at h1
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have h_filt_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.val + 1 < m + 1),
          (partial_sum_p (m + 1) p k 0 + 3)) =
        ∑ i : Fin m, (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
      refine Finset.sum_bij (fun (k : Fin (m + 1)) hk => ⟨k.val, by
          rw [Finset.mem_filter] at hk; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h))
        (fun i _ => ⟨i.castSucc, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.succ_lt_succ i.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ => by congr 2)
    have h_norm_p := norm_p_le_on_coneSpectralCutoff_support hn hp
    rw [h_filt_eq] at h_norm_p
    have h_mul_p : (s * γ / 2) * ‖p‖ ≤ (γ / 2) * (2 + 12 * ((m + 1 : ℕ) : ℝ)) +
        (s * γ) * ∑ i : Fin m, (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
      have h1 := mul_le_mul_of_nonneg_left h_norm_p (by positivity : 0 ≤ s * γ / 2)
      have hs_term : (s * γ / 2) * (2 + 12 * ((m + 1 : ℕ) : ℝ)) ≤
          (γ / 2) * (2 + 12 * ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hs1, hγ_pos]) (by positivity)
      linarith
    dsimp [B₀]
    linarith
  have h_closed : IsClosed { p : Fin n → Fin 4 → ℝ |
      ‖vladimirov_kernel n z p‖ ≤ Real.exp (B₀ - (s * γ / 2) * ‖p‖) } :=
    isClosed_le (vladimirov_kernel_contDiff n z).continuous.norm
      (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_norm)))
  exact closure_minimal (fun p hp => h_supp p hp) h_closed

lemma poly_mul_neg_scaled_exp_bound (D : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s r : ℝ), 0 < s → s ≤ 1 → 0 ≤ r →
      (1 + r) ^ D * Real.exp (-(s * γ₀) * r) ≤ M / s ^ D := by
  let M : ℝ := (2 : ℝ) ^ D * (1 + (D.factorial : ℝ) / γ₀ ^ D)
  refine ⟨M, by positivity, fun s r hs0 hs1 hr => ?_⟩
  have h1 := pow_one_add_le_two_pow_mul r hr D D le_rfl
  have hα : 0 < s * γ₀ := mul_pos hs0 hγ₀
  have hαr : 0 ≤ (s * γ₀) * r := mul_nonneg hα.le hr
  have h_rk : r ^ D * Real.exp (-(s * γ₀) * r) ≤ ((D.factorial : ℝ) / γ₀ ^ D) / s ^ D := by
    have h_term : ((s * γ₀) * r) ^ D / (D.factorial : ℝ) ≤ Real.exp ((s * γ₀) * r) := by
      have h_in : D ∈ Finset.range (D + 1) := Finset.self_mem_range_succ D
      have h_le_sum : ((s * γ₀) * r) ^ D / (D.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (D + 1), ((s * γ₀) * r) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hαr i) (Nat.cast_nonneg _)) h_in
      exact h_le_sum.trans (Real.sum_le_exp_of_nonneg hαr (D + 1))
    have h_exp_mul : Real.exp ((s * γ₀) * r) * Real.exp (-(s * γ₀) * r) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have h_mul := mul_le_mul_of_nonneg_right h_term (Real.exp_pos (-(s * γ₀) * r)).le
    rw [h_exp_mul, mul_pow, mul_pow] at h_mul
    have h_pos_fac : (0 : ℝ) < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
    have h_pos_sD : (0 : ℝ) < s ^ D := pow_pos hs0 D
    have h_pos_gD : (0 : ℝ) < γ₀ ^ D := pow_pos hγ₀ D
    rw [div_mul_eq_mul_div, div_le_one h_pos_fac] at h_mul
    rw [le_div_iff₀ h_pos_sD, le_div_iff₀ h_pos_gD]
    nlinarith
  have h_exp_le : Real.exp (-(s * γ₀) * r) ≤ 1 / s ^ D := by
    have he1 : Real.exp (-(s * γ₀) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hsD_le1 : s ^ D ≤ 1 := pow_le_one₀ hs0.le hs1
    have hsD_pos : 0 < s ^ D := pow_pos hs0 D
    have h_one_le : 1 ≤ 1 / s ^ D := (le_div_iff₀ hsD_pos).mpr (by linarith)
    exact he1.trans h_one_le
  calc (1 + r) ^ D * Real.exp (-(s * γ₀) * r)
      ≤ (2 ^ D * (1 + r ^ D)) * Real.exp (-(s * γ₀) * r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 ^ D * (Real.exp (-(s * γ₀) * r) + r ^ D * Real.exp (-(s * γ₀) * r)) := by ring
    _ ≤ 2 ^ D * (1 / s ^ D + ((D.factorial : ℝ) / γ₀ ^ D) / s ^ D) := by gcongr
    _ = M / s ^ D := by dsimp [M]; ring

lemma cone_psi_seminorm_poly_growth {n : ℕ} (hn : ¬ n ≤ 1)
    {R_z γ : ℝ} (hR_nn : 0 ≤ R_z) (hγ_pos : 0 < γ) (k m : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n), ‖z‖ ≤ R_z →
        ∀ (s : ℝ), 0 < s → s ≤ 1 →
          (∀ (i : Fin n) (hi : i.val + 1 < n), s * γ ≤ coneGap (diff_im n z i hi)) →
          SchwartzMap.seminorm ℝ k m (cone_psi_schwartz n hn z hz) ≤ C / s ^ N := by
  let cutC : (Fin n → Fin 4 → ℝ) → ℂ := fun p => ((coneSpectralCutoff n p : ℝ) : ℂ)
  have h_cut_temp : Function.HasTemperateGrowth cutC :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_coneSpectralCutoff n)
  obtain ⟨k_c, C_c, hCc_nn, h_cut_deriv⟩ := h_cut_temp.norm_iteratedFDeriv_le_uniform m
  obtain ⟨C_L, hCL_nn, hCL⟩ := vladimirov_phase_clm_norm_le_all n
  let N : ℕ := k + k_c
  obtain ⟨M_poly, hM_nn, hM_poly⟩ := poly_mul_neg_scaled_exp_bound N (hγ₀ := half_pos hγ_pos)
  let B₀ : ℝ := 8 * R_z + 6 * (n : ℝ) * R_z + (γ / 2) * (2 + 12 * (n : ℝ))
  let C : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * C_c * M_poly * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)
  refine ⟨N, C, Finset.sum_nonneg (fun i _ => by positivity),
    fun z hz hz_norm s hs0 hs1 hγ_le => ?_⟩
  have hsN_pos : 0 < s ^ N := pow_pos hs0 N
  refine SchwartzMap.seminorm_le_bound ℝ k m _
    (div_nonneg (Finset.sum_nonneg fun i _ => by positivity) hsN_pos.le) fun p => ?_
  by_cases hp_ts : p ∈ tsupport (coneSpectralCutoff n)
  · have h_ker_tsupp :=
      cone_vladimirov_kernel_uniform_exp_decay hn hR_nn hγ_pos hz hz_norm hs0 hs1 hγ_le p hp_ts
    have h_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := cutC) (g := vladimirov_kernel n z)
      (n := m) (N := (⊤ : ℕ∞)) h_cut_temp.1 (vladimirov_kernel_contDiff n z) p
      (WithTop.coe_le_coe.mpr le_top)
    have h_eq : (fun q => cutC q * vladimirov_kernel n z q) =
        ⇑(cone_psi_schwartz n hn z hz) := rfl
    rw [← h_eq]
    have h_pk : ‖p‖ ^ k ≤ (1 + ‖p‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg p) (by linarith) k
    have h_step : ∀ i ∈ Finset.range (m + 1),
        (1 + ‖p‖) ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ *
          ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖) ≤
        ((m.choose i : ℝ) * C_c * M_poly * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)) /
          s ^ N := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hf_i := h_cut_deriv i (by omega) p
      have hg_i : ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖ ≤
          Real.exp (B₀ - (s * (γ / 2)) * ‖p‖) * (C_L * R_z + 1) ^ (m - i) := by
        have h_comp : vladimirov_kernel n z = Complex.exp ∘ (vladimirov_phase_CLM n z) := rfl
        rw [h_comp]
        have h1 := norm_iteratedFDeriv_comp_clm_le (vladimirov_phase_CLM n z)
          Complex.exp Complex.contDiff_exp p (m - i)
        rw [norm_iteratedFDeriv_real_exp, ← Complex.norm_exp] at h1
        have h2 : ‖Complex.exp (vladimirov_phase_CLM n z p)‖ ≤
            Real.exp (B₀ - (s * (γ / 2)) * ‖p‖) := by
          have h_ar : s * γ / 2 = s * (γ / 2) := by ring
          rwa [← h_ar]
        have h_clm : ‖vladimirov_phase_CLM n z‖ ≤ C_L * R_z + 1 :=
          (hCL z).trans (by nlinarith [hCL_nn])
        have h_pow : ‖vladimirov_phase_CLM n z‖ ^ (m - i) ≤ (C_L * R_z + 1) ^ (m - i) :=
          pow_le_pow_left₀ (norm_nonneg _) h_clm (m - i)
        exact h1.trans (mul_le_mul h2 h_pow (by positivity) (Real.exp_pos _).le)
      have h_exp_split : Real.exp (B₀ - (s * (γ / 2)) * ‖p‖) =
          Real.exp B₀ * Real.exp (-(s * (γ / 2)) * ‖p‖) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h_poly := hM_poly s ‖p‖ hs0 hs1 (norm_nonneg p)
      have h_pow_add : (1 + ‖p‖) ^ k * (1 + ‖p‖) ^ k_c = (1 + ‖p‖) ^ N :=
        (pow_add (1 + ‖p‖) k k_c).symm
      calc (1 + ‖p‖) ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ *
              ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖)
          ≤ (1 + ‖p‖) ^ k * ((m.choose i : ℝ) * (C_c * (1 + ‖p‖) ^ k_c) *
              (Real.exp (B₀ - (s * (γ / 2)) * ‖p‖) * (C_L * R_z + 1) ^ (m - i))) := by
            have ha : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ ≤
                (m.choose i : ℝ) * (C_c * (1 + ‖p‖) ^ k_c) :=
              mul_le_mul_of_nonneg_left hf_i (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul ha hg_i (norm_nonneg _) (by positivity)) (by positivity)
        _ = ((m.choose i : ℝ) * C_c * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)) *
              (((1 + ‖p‖) ^ k * (1 + ‖p‖) ^ k_c) * Real.exp (-(s * (γ / 2)) * ‖p‖)) := by
            rw [h_exp_split]
            ring
        _ = ((m.choose i : ℝ) * C_c * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)) *
              ((1 + ‖p‖) ^ N * Real.exp (-(s * (γ / 2)) * ‖p‖)) := by
            rw [h_pow_add]
        _ ≤ ((m.choose i : ℝ) * C_c * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)) *
              (M_poly / s ^ N) :=
            mul_le_mul_of_nonneg_left h_poly (by positivity)
        _ = ((m.choose i : ℝ) * C_c * M_poly * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)) /
              s ^ N := by ring
    calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q => cutC q * vladimirov_kernel n z q) p‖
        ≤ (1 + ‖p‖) ^ k * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ *
              ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖ :=
          mul_le_mul h_pk h_le (norm_nonneg _) (by positivity)
      _ = ∑ i ∈ Finset.range (m + 1),
            (1 + ‖p‖) ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ *
              ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            ((m.choose i : ℝ) * C_c * M_poly * Real.exp B₀ * (C_L * R_z + 1) ^ (m - i)) /
              s ^ N := Finset.sum_le_sum h_step
      _ = C / s ^ N := (Finset.sum_div _ _ _).symm
  · have hp_not : p ∉ tsupport (cone_psi n z) := fun h => hp_ts (cone_psi_tsupport_subset n z h)
    have h_zero : iteratedFDeriv ℝ m (⇑(cone_psi_schwartz n hn z hz)) p = 0 := by
      by_contra h_ne
      exact hp_not (support_iteratedFDeriv_subset m (Function.mem_support.mpr h_ne))
    rw [h_zero, norm_zero, mul_zero]
    exact div_nonneg (Finset.sum_nonneg fun i _ => by positivity) hsN_pos.le

theorem coneVladimirov_hasPolynomialTubeGrowth_forward
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    {n : ℕ} (hn : ¬ n ≤ 1) (α : Fin n → ι) :
    Distribution.HasPolynomialTubeGrowth (forwardTubeConeFlat n)
      (tubeForwardFlat (coneVladimirovTubeExtension R W hspec hP) n α) := by
  intro K L hK hL hLV
  by_cases hKL : K = ∅ ∨ L = ∅
  · refine ⟨0, 0, le_rfl, fun x hx y hy _ _ _ => ?_⟩
    rcases hKL with rfl | rfl
    · exact False.elim hx
    · exact False.elim hy
  push Not at hKL
  have hK_ne : K.Nonempty := hKL.1
  have hL_ne : L.Nonempty := hKL.2
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : Fin (n * 4) → ℝ)
  obtain ⟨R_L, hRL⟩ := hL.isBounded.subset_closedBall (0 : Fin (n * 4) → ℝ)
  let R_z : ℝ := max R_K 0 + max R_L 0
  have hRz_nn : 0 ≤ R_z := by positivity
  let Idx := { i : Fin n // i.val + 1 < n }
  have hn1 : (0 : ℕ) + 1 < n := by omega
  have : Nonempty Idx := ⟨⟨⟨0, by omega⟩, hn1⟩⟩
  let gap_fn : (Fin (n * 4) → ℝ) → ℝ := fun y =>
    Finset.univ.inf' Finset.univ_nonempty (fun j : Idx =>
      coneGap (fun μ => -((spacetimeFlatCLE n).symm y j.1 μ -
        (spacetimeFlatCLE n).symm y ⟨j.1.val + 1, j.2⟩ μ)))
  have hgap_cont : Continuous gap_fn := by
    refine Continuous.finset_inf'_apply Finset.univ_nonempty (fun j _ => ?_)
    refine continuous_coneGap.comp (continuous_pi fun μ => Continuous.neg (Continuous.sub ?_ ?_))
    · exact (continuous_apply μ).comp ((continuous_apply j.1).comp
        (spacetimeFlatCLE n).symm.continuous)
    · exact (continuous_apply μ).comp
        ((continuous_apply (⟨j.1.val + 1, j.2⟩ : Fin n)).comp
          (spacetimeFlatCLE n).symm.continuous)
  obtain ⟨y_min, hy_min_L, hy_min_le⟩ := hL.exists_isMinOn hL_ne hgap_cont.continuousOn
  let γ : ℝ := gap_fn y_min
  have hγ_pos : 0 < γ := by
    dsimp [γ, gap_fn]
    rw [Finset.lt_inf'_iff]
    intro j _
    exact coneGap_pos _ (hLV hy_min_L j.1 j.2)
  let T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    (W n α).comp (invMinkowskiFourierCLM n)
  obtain ⟨S_sem, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T
  let h_sem := fun km : ℕ × ℕ => cone_psi_seminorm_poly_growth hn hRz_nn hγ_pos km.1 km.2
  let N_max : ℕ := S_sem.sup (fun km => (h_sem km).choose)
  let C_tot : ℝ := C_T * ∑ km ∈ S_sem, (h_sem km).choose_spec.choose
  have hCtot_nn : 0 ≤ C_tot :=
    mul_nonneg hCT_pos.le (Finset.sum_nonneg fun km _ => (h_sem km).choose_spec.choose_spec.1)
  refine ⟨N_max, C_tot, hCtot_nn, fun x hx y hy s hs0 hs1 => ?_⟩
  let w : Fin (n * 4) → ℂ := fun p => (x p : ℂ) + ((s * y p : ℝ) : ℂ) * Complex.I
  let z : Fin n → Fin 4 → ℂ := (spacetimeFlatCLE_C n).symm w
  have hw_im : (fun p => (w p).im) = s • y := by
    ext p
    simp [w]
  have hw_tube : w ∈ TubeDomain (forwardTubeConeFlat n) := by
    change (fun p => (w p).im) ∈ forwardTubeConeFlat n
    rw [hw_im]
    exact smul_mem_forwardTubeConeFlat n hs0 (hLV hy)
  have hz_tube : z ∈ forward_tube_n n :=
    symm_mem_forward_tube_of_mem_tubeDomain n hw_tube
  have hx_norm : ‖x‖ ≤ max R_K 0 := by
    have h1 := hRK hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  have hy_norm : ‖y‖ ≤ max R_L 0 := by
    have h1 := hRL hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  have hz_norm : ‖z‖ ≤ R_z := by
    refine (pi_norm_le_iff_of_nonneg hRz_nn).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg hRz_nn).mpr fun μ => ?_
    let p := finProdFinEquiv (i, μ)
    change ‖(x p : ℂ) + ((s * y p : ℝ) : ℂ) * Complex.I‖ ≤ R_z
    have h_tri := norm_add_le (x p : ℂ) (((s * y p : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hs0] at h_tri
    have hxp : |x p| ≤ max R_K 0 :=
      (Real.norm_eq_abs (x p) ▸ norm_le_pi_norm x p).trans hx_norm
    have hyp : |y p| ≤ max R_L 0 :=
      (Real.norm_eq_abs (y p) ▸ norm_le_pi_norm y p).trans hy_norm
    have hsyp : s * |y p| ≤ max R_L 0 := by nlinarith [abs_nonneg (y p)]
    dsimp [R_z]
    linarith
  have hγ_le : ∀ (i : Fin n) (hi : i.val + 1 < n), s * γ ≤ coneGap (diff_im n z i hi) := by
    intro i hi
    have h_diff_eq : diff_im n z i hi =
        s • (fun μ => -((spacetimeFlatCLE n).symm y i μ -
          (spacetimeFlatCLE n).symm y ⟨i.val + 1, hi⟩ μ)) := by
      ext μ
      dsimp [diff_im, diff_z, z, w, spacetimeFlatCLE_C, spacetimeFlatLinearEquivC,
        spacetimeFlatCLE, spacetimeFlatLinearEquiv]
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add]
      ring
    rw [h_diff_eq, coneGap_smul hs0.le]
    have h_inf_le : gap_fn y ≤ coneGap (fun μ => -((spacetimeFlatCLE n).symm y i μ -
        (spacetimeFlatCLE n).symm y ⟨i.val + 1, hi⟩ μ)) :=
      Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : Idx))
    have hy_ge : γ ≤ gap_fn y := hy_min_le hy
    exact mul_le_mul_of_nonneg_left (hy_ge.trans h_inf_le) hs0.le
  have hH_eq : tubeForwardFlat (coneVladimirovTubeExtension R W hspec hP) n α w =
      T (cone_psi_schwartz n hn z hz_tube) := by
    change cone_H W n α z = T (cone_psi_schwartz n hn z hz_tube)
    dsimp [cone_H, T]
    rw [dite_eq_right hn, cone_psi_schwartz_total_eq hn hz_tube]
    rfl
  rw [hH_eq]
  have h_sup_le : (S_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
      (cone_psi_schwartz n hn z hz_tube) ≤
      (∑ km ∈ S_sem, (h_sem km).choose_spec.choose) / s ^ N_max := by
    have h_sum_le : ∀ U : Finset (ℕ × ℕ), U ⊆ S_sem →
        (U.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (cone_psi_schwartz n hn z hz_tube) ≤
        ∑ km ∈ U, (h_sem km).choose_spec.choose / s ^ N_max := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sup_empty, Seminorm.bot_eq_zero, _root_.zero_apply, Finset.sum_empty]
      | @insert a U ha ih =>
        intro hU
        rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
        have ha_S : a ∈ S_sem := hU (Finset.mem_insert_self a U)
        have ha_N : (h_sem a).choose ≤ N_max :=
          Finset.le_sup (f := fun km => (h_sem km).choose) ha_S
        have ha_bd := (h_sem a).choose_spec.choose_spec.2 z hz_tube hz_norm s hs0 hs1 hγ_le
        have h_pow_le : s ^ N_max ≤ s ^ (h_sem a).choose :=
          pow_le_pow_of_le_one hs0.le hs1 ha_N
        have h_div_le : (h_sem a).choose_spec.choose / s ^ (h_sem a).choose ≤
            (h_sem a).choose_spec.choose / s ^ N_max :=
          div_le_div_of_nonneg_left (h_sem a).choose_spec.choose_spec.1
            (pow_pos hs0 N_max) h_pow_le
        have ha_le : (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ a)
            (cone_psi_schwartz n hn z hz_tube) ≤
            (h_sem a).choose_spec.choose / s ^ N_max := ha_bd.trans h_div_le
        have hU_nn : 0 ≤ ∑ km ∈ U, (h_sem km).choose_spec.choose / s ^ N_max :=
          Finset.sum_nonneg fun km _ =>
            div_nonneg (h_sem km).choose_spec.choose_spec.1 (pow_pos hs0 N_max).le
        have ha_nn : 0 ≤ (h_sem a).choose_spec.choose / s ^ N_max :=
          div_nonneg (h_sem a).choose_spec.choose_spec.1 (pow_pos hs0 N_max).le
        exact max_le (ha_le.trans (le_add_of_nonneg_right hU_nn))
          ((ih fun km hkm => hU (Finset.mem_insert_of_mem hkm)).trans
            (le_add_of_nonneg_left ha_nn))
    exact (h_sum_le S_sem subset_rfl).trans (le_of_eq (Finset.sum_div _ _ _).symm)
  calc ‖T (cone_psi_schwartz n hn z hz_tube)‖
      ≤ C_T * (S_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (cone_psi_schwartz n hn z hz_tube) := hT_bound _
    _ ≤ C_T * ((∑ km ∈ S_sem, (h_sem km).choose_spec.choose) / s ^ N_max) :=
        mul_le_mul_of_nonneg_left h_sup_le hCT_pos.le
    _ = C_tot / s ^ N_max := by dsimp [C_tot]; ring

noncomputable def revFlatCLE (n : ℕ) : (Fin (n * 4) → ℝ) ≃L[ℝ] (Fin (n * 4) → ℝ) :=
  ((spacetimeFlatCLE n).symm.trans (revCLE n)).trans (spacetimeFlatCLE n)

lemma revFlatCLE_involutive (n : ℕ) (u : Fin (n * 4) → ℝ) :
    revFlatCLE n (revFlatCLE n u) = u := by
  dsimp [revFlatCLE]
  rw [ContinuousLinearEquiv.symm_apply_apply, revCLE_involutive,
    ContinuousLinearEquiv.apply_symm_apply]

lemma revFlatCLE_mem_forwardTubeConeFlat_of_mem_neg (n : ℕ) {y : Fin (n * 4) → ℝ}
    (hy : y ∈ (fun v => -v) '' forwardTubeConeFlat n) :
    revFlatCLE n y ∈ forwardTubeConeFlat n := by
  let w : Fin (n * 4) → ℂ := fun p => (y p : ℂ) * Complex.I
  have hw : w ∈ TubeDomain ((fun v => -v) '' forwardTubeConeFlat n) := by
    simpa [TubeDomain, w] using hy
  have h_rev := symm_rev_mem_forward_tube_of_mem_neg_tubeDomain n hw
  have h_im : (fun p => (spacetimeFlatCLE_C n (((spacetimeFlatCLE_C n).symm w) ∘ Fin.rev) p).im) =
      revFlatCLE n y := by
    ext p
    dsimp [revFlatCLE, revCLE, revLinearEquiv, w]
    simp
  have h_td := (mem_tubeDomain_forwardTubeConeFlat_iff n _).mpr h_rev
  change (fun p => (spacetimeFlatCLE_C n (((spacetimeFlatCLE_C n).symm w) ∘ Fin.rev) p).im) ∈
    forwardTubeConeFlat n at h_td
  rwa [h_im] at h_td

theorem coneVladimirov_hasPolynomialTubeGrowth_backward
    (η : ℂ) (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    {n : ℕ} (hn : ¬ n ≤ 1) (α : Fin n → ι) :
    Distribution.HasPolynomialTubeGrowth ((fun y => -y) '' forwardTubeConeFlat n)
      (tubeBackwardRevFlat η (coneVladimirovTubeExtension R W hspec hP) n α) := by
  intro K L hK hL hLV
  let K' := revFlatCLE n '' K
  let L' := revFlatCLE n '' L
  have hK' : IsCompact K' := hK.image (revFlatCLE n).continuous
  have hL' : IsCompact L' := hL.image (revFlatCLE n).continuous
  have hL'V : L' ⊆ forwardTubeConeFlat n := by
    rintro _ ⟨y, hy, rfl⟩
    exact revFlatCLE_mem_forwardTubeConeFlat_of_mem_neg n (hLV hy)
  obtain ⟨N, C, hC_nn, hbd⟩ :=
    coneVladimirov_hasPolynomialTubeGrowth_forward R W hspec hP hn (α ∘ Fin.rev) K' L' hK' hL' hL'V
  let C' : ℝ := ‖η ^ (n * (n - 1) / 2)‖ * C
  refine ⟨N, C', mul_nonneg (norm_nonneg _) hC_nn, fun x hx y hy s hs0 hs1 => ?_⟩
  have h_eq : tubeBackwardRevFlat η (coneVladimirovTubeExtension R W hspec hP) n α
      (fun p => (x p : ℂ) + ((s * y p : ℝ) : ℂ) * Complex.I) =
      η ^ (n * (n - 1) / 2) *
        tubeForwardFlat (coneVladimirovTubeExtension R W hspec hP) n (α ∘ Fin.rev)
          (fun p => (revFlatCLE n x p : ℂ) + ((s * revFlatCLE n y p : ℝ) : ℂ) * Complex.I) := by
    dsimp [tubeBackwardRevFlat, tubeForwardFlat]
    congr 2
    ext i μ
    dsimp [revFlatCLE, revCLE, revLinearEquiv]
    simp
  rw [h_eq, norm_mul]
  calc ‖η ^ (n * (n - 1) / 2)‖ *
        ‖tubeForwardFlat (coneVladimirovTubeExtension R W hspec hP) n (α ∘ Fin.rev)
          (fun p => (revFlatCLE n x p : ℂ) + ((s * revFlatCLE n y p : ℝ) : ℂ) * Complex.I)‖
      ≤ ‖η ^ (n * (n - 1) / 2)‖ * (C / s ^ N) :=
        mul_le_mul_of_nonneg_left
          (hbd _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s hs0 hs1) (norm_nonneg _)
    _ = C' / s ^ N := by dsimp [C']; ring

lemma differentiableOn_eqOn_zero_polydisc {M : ℕ}
    {F : (Fin M → ℂ) → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : Fin M → ℂ) r))
    (hF_real : ∀ u : Fin M → ℝ, F (fun p => (u p : ℂ)) = 0) :
    ∀ z ∈ Metric.ball (0 : Fin M → ℂ) r, F z = 0 := by
  suffices h_step : ∀ m : ℕ, m ≤ M → ∀ z ∈ Metric.ball (0 : Fin M → ℂ) r,
      (∀ p : Fin M, m ≤ p.val → (z p).im = 0) → F z = 0 by
    exact fun z hz => h_step M le_rfl z hz (fun p hp => absurd p.isLt (not_lt_of_ge hp))
  intro m hm
  induction m with
  | zero =>
    intro z _hz hz_im
    have hzx : (fun p => ((z p).re : ℂ)) = z := by
      ext p
      exact Complex.ext rfl (hz_im p (Nat.zero_le p.val)).symm
    rw [← hzx]
    exact hF_real (fun p => (z p).re)
  | succ m ih =>
    let idx : Fin M := ⟨m, hm⟩
    intro z hz hz_im
    let D : Set ℂ := Metric.ball (0 : ℂ) r
    let upd : ℂ → (Fin M → ℂ) := fun ζ => Function.update z idx ζ
    have hupd_diff : Differentiable ℂ upd := by
      rw [differentiable_pi]
      intro p
      by_cases hp : p = idx
      · subst hp; simp [upd]
      · simp [upd, hp]
    have hupd_maps : ∀ ζ ∈ D, upd ζ ∈ Metric.ball (0 : Fin M → ℂ) r := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz ⊢
      intro p
      by_cases hp : p = idx
      · subst hp; simpa [upd] using Metric.mem_ball.mp hζ
      · simpa [upd, hp] using hz p
    let g : ℂ → ℂ := fun ζ => F (upd ζ)
    have hg_an : AnalyticOnNhd ℂ g D :=
      (hF.comp hupd_diff.differentiableOn hupd_maps).analyticOnNhd Metric.isOpen_ball
    have hD_conn : IsPreconnected D := (convex_ball (0 : ℂ) r).isPreconnected
    have h0_mem : (0 : ℂ) ∈ D := Metric.mem_ball_self hr
    have hg_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g ζ = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      rcases hV with ⟨O, hO_open, h0O, hOV⟩
      rcases Metric.isOpen_iff.mp hO_open (0 : ℂ) h0O with ⟨δ, hδ_pos, hδO⟩
      let ε : ℝ := min (r / 2) (δ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
      have hε_O : (ε : ℂ) ∈ O := by
        apply hδO
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      have hε_D : (ε : ℂ) ∈ D := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      refine ⟨(ε : ℂ), hOV ⟨hε_O, hε_ne⟩, ih (Nat.le_of_succ_le hm) (upd (ε : ℂ))
        (hupd_maps (ε : ℂ) hε_D) fun p hp_ge => ?_⟩
      by_cases hp : p = idx
      · subst hp; simp [upd]
      · have hp_ne : p.val ≠ m := fun hv => hp (Fin.ext hv)
        have hp_succ : m + 1 ≤ p.val := Nat.succ_le_of_lt (lt_of_le_of_ne hp_ge hp_ne.symm)
        simpa [upd, hp] using hz_im p hp_succ
    have hg_zero : EqOn g 0 D :=
      hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hD_conn h0_mem hg_freq
    have hz_idx : z idx ∈ D := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz
      simpa [D, Metric.mem_ball] using hz idx
    have h_val := hg_zero hz_idx
    dsimp [g, upd] at h_val
    rwa [Function.update_eq_self] at h_val

lemma differentiableOn_eq_zero_of_convex_shifted_real {M : ℕ}
    {U : Set (Fin M → ℂ)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {w₀ : Fin M → ℂ} (hw₀ : w₀ ∈ U)
    {G : (Fin M → ℂ) → ℂ} (hG : DifferentiableOn ℂ G U)
    (hG_real : ∀ u : Fin M → ℝ, G ((fun p => (u p : ℂ)) + w₀) = 0) :
    ∀ w ∈ U, G w = 0 := by
  let H : (Fin M → ℂ) → ℂ := fun z => G (z + w₀)
  let U' : Set (Fin M → ℂ) := { z | z + w₀ ∈ U }
  have hU'_open : IsOpen U' := hU_open.preimage (continuous_id.add continuous_const)
  have h0_U' : (0 : Fin M → ℂ) ∈ U' := by simpa [U'] using hw₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU'_open 0 h0_U'
  have hH_diff : DifferentiableOn ℂ H U' :=
    hG.comp (differentiable_id.add (differentiable_const w₀)).differentiableOn (fun _ hz => hz)
  have hH_ball : ∀ z ∈ Metric.ball (0 : Fin M → ℂ) r, H z = 0 :=
    differentiableOn_eqOn_zero_polydisc hr_pos (hH_diff.mono hr_sub) hG_real
  intro w hw
  let d : Fin M → ℂ := w - w₀
  let D : Set ℂ := { ζ : ℂ | ζ • d + w₀ ∈ U }
  have h_line_cont : Continuous (fun ζ : ℂ => ζ • d + w₀) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hD_open : IsOpen D := hU_open.preimage h_line_cont
  have hD_conv : Convex ℝ D := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
    change (a • ζ₁ + b • ζ₂) • d + w₀ ∈ U
    have h_lin : (a • ζ₁ + b • ζ₂) • d + w₀ =
        a • (ζ₁ • d + w₀) + b • (ζ₂ • d + w₀) := by
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      calc ((a : ℂ) * ζ₁ + (b : ℂ) * ζ₂) * d p + w₀ p
          = ((a : ℂ) * ζ₁ + (b : ℂ) * ζ₂) * d p + 1 * w₀ p := by rw [one_mul]
        _ = ((a : ℂ) * ζ₁ + (b : ℂ) * ζ₂) * d p + ((a : ℂ) + (b : ℂ)) * w₀ p := by rw [habC]
        _ = (a : ℂ) * (ζ₁ * d p + w₀ p) + (b : ℂ) * (ζ₂ * d p + w₀ p) := by ring
    rw [h_lin]
    exact hU_conv hζ₁ hζ₂ ha hb hab
  have h0_D : (0 : ℂ) ∈ D := by simpa [D] using hw₀
  have h1_D : (1 : ℂ) ∈ D := by simpa [D, d] using hw
  let h : ℂ → ℂ := fun ζ => G (ζ • d + w₀)
  have hh_diff : DifferentiableOn ℂ h D :=
    hG.comp ((differentiable_id.smul_const d).add (differentiable_const w₀)).differentiableOn
      (fun _ hζ => hζ)
  have hh_an : AnalyticOnNhd ℂ h D := hh_diff.analyticOnNhd hD_open
  have h_ball_ζ : ∀ᶠ ζ : ℂ in 𝓝 0, h ζ = 0 := by
    have h_pre : (fun ζ : ℂ => ζ • d) ⁻¹' Metric.ball (0 : Fin M → ℂ) r ∈ 𝓝 (0 : ℂ) :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : Fin M → ℂ) hr_pos)
    filter_upwards [h_pre] with ζ hζ
    exact hH_ball (ζ • d) hζ
  have hh_zero : EqOn h 0 D :=
    hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD_conv.isPreconnected h0_D h_ball_ζ
  have h_at_1 := hh_zero h1_D
  simpa [h, d] using h_at_1

lemma cone_vladimirov_phase_re_uniform_le {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (hz1 : ‖z‖ ≤ 1) :
    ∀ p ∈ tsupport (coneSpectralCutoff n),
      (vladimirov_phase_CLM n z p).re ≤ 8 + 6 * (n : ℝ) := by
  have h_supp : ∀ p ∈ Function.support (coneSpectralCutoff n),
      (vladimirov_phase_CLM n z p).re ≤ 8 + 6 * (n : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro p hp
    have h_exp : Real.exp (vladimirov_phase_CLM (m + 1) z p).re =
        ‖vladimirov_kernel (m + 1) z p‖ := (Complex.norm_exp _).symm
    rw [vladimirov_kernel_norm] at h_exp
    have h_re_eq := Real.exp_injective h_exp
    rw [h_re_eq, abel_summation_minkowskiInner_general m p z, totalConePairing_succ]
    obtain ⟨htot, hstep⟩ := coneSpectralCutoff_support_bounds (m + 1) hp
    have h_last :
        minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im) ≤ 8 := by
      have h1 := minkowskiInner_le_norm (total_momentum_LM (m + 1) p)
        (fun μ => (z (Fin.last m) μ).im)
      have h_im : ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro μ
        rw [Real.norm_eq_abs]
        exact ((Complex.abs_im_le_norm _).trans
          ((norm_le_pi_norm _ μ).trans (norm_le_pi_norm z _))).trans hz1
      have h_le := le_abs_self
        (minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im))
      nlinarith [norm_nonneg (total_momentum_LM (m + 1) p),
        norm_nonneg (fun μ : Fin 4 => (z (Fin.last m) μ).im)]
    have h_each : ∀ i : Fin m,
        -minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
            (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)) ≤ 6 := by
      intro i
      let q := partial_sum_p (m + 1) p i.castSucc
      let v := diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)
      have hq_cone := (shifted_mem_closed_cone_of_coneStepArg_pos
        (hstep i.castSucc (Nat.succ_lt_succ i.isLt))).1
      have h_gap := minkowskiInner_ge_coneGap v (q + (3 : ℝ) • unit_time_vector) hq_cone
      have h_lin : minkowskiInner (q + (3 : ℝ) • unit_time_vector) v =
          minkowskiInner q v + 3 * v 0 := by
        simp [minkowskiInner_explicit, unit_time_vector]; ring
      have h_q0 : (q + (3 : ℝ) • unit_time_vector) 0 = q 0 + 3 := by
        simp [unit_time_vector]
      rw [h_lin, h_q0] at h_gap
      have hq0_nn : 0 ≤ q 0 + 3 := by
        have h0 := hq_cone.1; rwa [h_q0] at h0
      have hγ_pos := coneGap_pos v (hz i.castSucc (Nat.succ_lt_succ i.isLt))
      have h_nn : 0 ≤ coneGap v * (q 0 + 3) := mul_nonneg hγ_pos.le hq0_nn
      have hv0 : v 0 ≤ 2 := by
        have h1 : |(z i.castSucc 0).im| ≤ 1 :=
          ((Complex.abs_im_le_norm _).trans
            ((norm_le_pi_norm _ 0).trans (norm_le_pi_norm z _))).trans hz1
        have h2 : |(z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0).im| ≤ 1 :=
          ((Complex.abs_im_le_norm _).trans
            ((norm_le_pi_norm _ 0).trans (norm_le_pi_norm z _))).trans hz1
        change -((z i.castSucc 0).im - (z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0).im) ≤ 2
        linarith [neg_abs_le (z i.castSucc 0).im,
          le_abs_self (z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0).im]
      linarith
    have h_sum : -(∑ i : Fin m, minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
          (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt))) ≤
        6 * ((m + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_each i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    linarith
  have h_cont : Continuous (fun q => (vladimirov_phase_CLM n z q).re) :=
    Complex.continuous_re.comp (vladimirov_phase_CLM n z).continuous
  exact (isClosed_le h_cont continuous_const).closure_subset_iff.mpr h_supp

open Classical in
lemma cone_psi_mul_fourier_seminorm_tendsto {n : ℕ} (hn : ¬ n ≤ 1)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (km : ℕ × ℕ) :
    Tendsto (fun y : Fin (n * 4) → ℝ =>
      if hy : y ∈ forwardTubeConeFlat n then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (SchwartzMap.smulLeftCLM ℂ (fun p => minkowskiFourierCLM n f p)
            (cone_psi_schwartz n hn
              ((spacetimeFlatCLE_C n).symm (fun p => (y p : ℂ) * Complex.I))
              (symm_mem_forward_tube_of_mem_tubeDomain n (by simpa [TubeDomain] using hy))) -
            cone_limit_schwartz n f)
      else 0) (𝓝[forwardTubeConeFlat n] 0) (𝓝 0) := by
  obtain ⟨C_L, hCL_nn, hCL⟩ := vladimirov_phase_clm_norm_le_all n
  let B : ℝ := 8 + 6 * (n : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  let limit_s := cone_limit_schwartz n f
  let k := km.1
  let m := km.2
  let C_km : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
    (if m - i = 0 then 2 * Real.exp B * C_L * SchwartzMap.seminorm ℝ (k + 1) i limit_s
     else Real.exp B * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i limit_s)
  have h_ball : { y : Fin (n * 4) → ℝ | ‖y‖ < 1 } ∈ 𝓝 (0 : Fin (n * 4) → ℝ) := by
    simpa [Metric.ball, dist_zero_right] using
      Metric.ball_mem_nhds (0 : Fin (n * 4) → ℝ) zero_lt_one
  have h_ev : ∀ᶠ y : Fin (n * 4) → ℝ in 𝓝[forwardTubeConeFlat n] 0,
      y ∈ forwardTubeConeFlat n ∧ ‖y‖ < 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds h_ball)
  have h_bound : ∀ᶠ y : Fin (n * 4) → ℝ in 𝓝[forwardTubeConeFlat n] 0,
      (if hy : y ∈ forwardTubeConeFlat n then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (SchwartzMap.smulLeftCLM ℂ (fun p => minkowskiFourierCLM n f p)
            (cone_psi_schwartz n hn
              ((spacetimeFlatCLE_C n).symm (fun p => (y p : ℂ) * Complex.I))
              (symm_mem_forward_tube_of_mem_tubeDomain n (by simpa [TubeDomain] using hy))) -
            limit_s)
      else 0) ≤ ‖y‖ * C_km := by
    refine h_ev.mono fun y ⟨hy, hy_lt1⟩ => ?_
    rw [dite_eq_left hy]
    let z_y : Fin n → Fin 4 → ℂ :=
      (spacetimeFlatCLE_C n).symm (fun p => (y p : ℂ) * Complex.I)
    have hz_y : z_y ∈ forward_tube_n n :=
      symm_mem_forward_tube_of_mem_tubeDomain n (by simpa [TubeDomain] using hy)
    have hz_norm : ‖z_y‖ ≤ ‖y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun μ => ?_
      let p := finProdFinEquiv (i, μ)
      change ‖(y p : ℂ) * Complex.I‖ ≤ ‖y‖
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact norm_le_pi_norm y p
    have hz_le1 : ‖z_y‖ ≤ 1 := hz_norm.trans hy_lt1.le
    let L_y := vladimirov_phase_CLM n z_y
    have hL_norm : ‖L_y‖ ≤ C_L * ‖y‖ :=
      (hCL z_y).trans (mul_le_mul_of_nonneg_left hz_norm hCL_nn)
    change SchwartzMap.seminorm ℝ k m _ ≤ ‖y‖ * C_km
    refine SchwartzMap.seminorm_le_bound ℝ k m _
      (mul_nonneg (norm_nonneg y) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity))
      fun p => ?_
    let htg_f : Function.HasTemperateGrowth (fun q => minkowskiFourierCLM n f q) :=
      (minkowskiFourierCLM n f).hasTemperateGrowth
    by_cases hp_supp : p ∈ tsupport (coneSpectralCutoff n)
    · let δ_y : (Fin n → Fin 4 → ℝ) → ℂ := fun q => Complex.exp (L_y q) - 1
      have h_fn : ⇑(SchwartzMap.smulLeftCLM ℂ (fun q => minkowskiFourierCLM n f q)
          (cone_psi_schwartz n hn z_y hz_y) - limit_s) = fun q => limit_s q * δ_y q := by
        ext q
        change SchwartzMap.smulLeftCLM ℂ (fun r => minkowskiFourierCLM n f r)
          (cone_psi_schwartz n hn z_y hz_y) q - cone_limit_schwartz n f q = _
        rw [SchwartzMap.smulLeftCLM_apply_apply htg_f, smul_eq_mul,
          minkowskiFourierCLM_apply, cone_limit_schwartz_apply]
        change minkowskiFourier f q * cone_psi n z_y q - _ = _
        dsimp [cone_psi, δ_y, L_y]
        have hker : vladimirov_kernel n z_y q = Complex.exp (vladimirov_phase_CLM n z_y q) := rfl
        rw [hker]
        ring
      rw [h_fn]
      have hδ_cd : ContDiff ℝ (⊤ : ℕ∞) δ_y :=
        (Complex.contDiff_exp.comp L_y.contDiff).sub contDiff_const
      have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ⇑limit_s) (g := δ_y)
        (n := m) (N := (⊤ : ℕ∞)) limit_s.smooth' hδ_cd p (WithTop.coe_le_coe.mpr le_top)
      have h_re : (L_y p).re ≤ B :=
        cone_vladimirov_phase_re_uniform_le hn hz_y hz_le1 p hp_supp
      have h_step : ∀ i ∈ Finset.range (m + 1),
          ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
            ‖iteratedFDeriv ℝ (m - i) δ_y p‖) ≤
          ‖y‖ * ((m.choose i : ℝ) *
            (if m - i = 0 then 2 * Real.exp B * C_L * SchwartzMap.seminorm ℝ (k + 1) i limit_s
             else Real.exp B * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i limit_s)) := by
        intro i _hi
        by_cases hmi : m - i = 0
        · rw [ite_eq_left hmi, hmi, norm_iteratedFDeriv_zero]
          have hδ0 := complex_norm_exp_sub_one_le_of_re_le hB_nn h_re
          have h_Lp : ‖L_y p‖ ≤ C_L * ‖y‖ * ‖p‖ :=
            (L_y.le_opNorm p).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg p))
          have h_bnd : ‖δ_y p‖ ≤ ‖y‖ * (2 * Real.exp B * C_L * ‖p‖) := by
            calc ‖δ_y p‖ ≤ 2 * Real.exp B * ‖L_y p‖ := hδ0
              _ ≤ 2 * Real.exp B * (C_L * ‖y‖ * ‖p‖) :=
                  mul_le_mul_of_nonneg_left h_Lp (by positivity)
              _ = ‖y‖ * (2 * Real.exp B * C_L * ‖p‖) := by ring
          have h_pk1 := SchwartzMap.le_seminorm ℝ (k + 1) i limit_s p
          have h_ppow : ‖p‖ ^ k * ‖p‖ = ‖p‖ ^ (k + 1) := (pow_succ ‖p‖ k).symm
          calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ * ‖δ_y p‖)
              ≤ ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                  (‖y‖ * (2 * Real.exp B * C_L * ‖p‖))) := by gcongr
            _ = ‖y‖ * ((m.choose i : ℝ) * (2 * Real.exp B * C_L *
                  (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖))) := by
                rw [← h_ppow]; ring
            _ ≤ ‖y‖ * ((m.choose i : ℝ) * (2 * Real.exp B * C_L *
                  SchwartzMap.seminorm ℝ (k + 1) i limit_s)) := by gcongr
        · rw [ite_eq_right hmi]
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hmi
          have h_id : iteratedFDeriv ℝ (m - i) δ_y p =
              iteratedFDeriv ℝ (m - i) (Complex.exp ∘ L_y) p := by
            have h_sub_fn : δ_y = (Complex.exp ∘ L_y) - fun _ => (1 : ℂ) := rfl
            rw [h_sub_fn]
            have h_cd1 : ContDiffAt ℝ (m - i) (Complex.exp ∘ L_y) p :=
              (Complex.contDiff_exp.comp L_y.contDiff).contDiffAt
            have h_cd2 : ContDiffAt ℝ (m - i) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) p :=
              contDiff_const.contDiffAt
            have h_sub := iteratedFDeriv_sub_apply h_cd1 h_cd2
            have h_zero :
                iteratedFDeriv ℝ (m - i) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) p = 0 := by
              rw [hj, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
              rfl
            rw [h_sub, h_zero, sub_zero]
          rw [h_id]
          have h_le := norm_iteratedFDeriv_comp_clm_le L_y Complex.exp Complex.contDiff_exp
            p (m - i)
          rw [norm_iteratedFDeriv_real_exp] at h_le
          have h_exp_le : Real.exp (L_y p).re ≤ Real.exp B := Real.exp_le_exp.mpr h_re
          have h_pow_y : ‖L_y‖ ^ (m - i) ≤ ‖y‖ * (C_L + 1) ^ (m - i) := by
            rw [hj, pow_succ, pow_succ]
            have hL1 : ‖L_y‖ ≤ C_L + 1 := hL_norm.trans (by nlinarith [hy_lt1, hCL_nn])
            have h1 : ‖L_y‖ ^ j ≤ (C_L + 1) ^ j := pow_le_pow_left₀ (norm_nonneg L_y) hL1 j
            have h2 : ‖L_y‖ ≤ ‖y‖ * (C_L + 1) := hL_norm.trans (by nlinarith [norm_nonneg y])
            calc ‖L_y‖ ^ j * ‖L_y‖ ≤ (C_L + 1) ^ j * (‖y‖ * (C_L + 1)) :=
                  mul_le_mul h1 h2 (norm_nonneg L_y) (by positivity)
              _ = ‖y‖ * ((C_L + 1) ^ j * (C_L + 1)) := by ring
          have h_bnd : ‖iteratedFDeriv ℝ (m - i) (Complex.exp ∘ L_y) p‖ ≤
              ‖y‖ * (Real.exp B * (C_L + 1) ^ (m - i)) := by
            calc ‖iteratedFDeriv ℝ (m - i) (Complex.exp ∘ L_y) p‖
                ≤ Real.exp (L_y p).re * ‖L_y‖ ^ (m - i) := h_le
              _ ≤ Real.exp B * (‖y‖ * (C_L + 1) ^ (m - i)) :=
                  mul_le_mul h_exp_le h_pow_y (by positivity) (Real.exp_pos B).le
              _ = ‖y‖ * (Real.exp B * (C_L + 1) ^ (m - i)) := by ring
          have h_pk := SchwartzMap.le_seminorm ℝ k i limit_s p
          calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                  ‖iteratedFDeriv ℝ (m - i) (Complex.exp ∘ L_y) p‖)
              ≤ ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                  (‖y‖ * (Real.exp B * (C_L + 1) ^ (m - i)))) := by gcongr
            _ = ‖y‖ * ((m.choose i : ℝ) * (Real.exp B * (C_L + 1) ^ (m - i) *
                  (‖p‖ ^ k * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖))) := by ring
            _ ≤ ‖y‖ * ((m.choose i : ℝ) * (Real.exp B * (C_L + 1) ^ (m - i) *
                  SchwartzMap.seminorm ℝ k i limit_s)) := by gcongr
      calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q => limit_s q * δ_y q) p‖
          ≤ ‖p‖ ^ k * ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                ‖iteratedFDeriv ℝ (m - i) δ_y p‖ :=
            mul_le_mul_of_nonneg_left h_leib (pow_nonneg (norm_nonneg p) k)
        _ = ∑ i ∈ Finset.range (m + 1),
              ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                ‖iteratedFDeriv ℝ (m - i) δ_y p‖) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1), ‖y‖ * ((m.choose i : ℝ) *
              (if m - i = 0 then 2 * Real.exp B * C_L * SchwartzMap.seminorm ℝ (k + 1) i limit_s
               else Real.exp B * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i limit_s)) :=
            Finset.sum_le_sum h_step
        _ = ‖y‖ * C_km := (Finset.mul_sum _ _ _).symm
    · have h_open : (tsupport (coneSpectralCutoff n))ᶜ ∈ 𝓝 p :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hp_supp
      have h_ev0 : (⇑(SchwartzMap.smulLeftCLM ℂ (fun q => minkowskiFourierCLM n f q)
          (cone_psi_schwartz n hn z_y hz_y) - limit_s)) =ᶠ[𝓝 p]
          (fun _ : Fin n → Fin 4 → ℝ => (0 : ℂ)) := by
        filter_upwards [h_open] with q hq
        have h_cut0 : coneSpectralCutoff n q = 0 := image_eq_zero_of_notMem_tsupport hq
        change SchwartzMap.smulLeftCLM ℂ (fun r => minkowskiFourierCLM n f r)
          (cone_psi_schwartz n hn z_y hz_y) q - cone_limit_schwartz n f q = 0
        rw [SchwartzMap.smulLeftCLM_apply_apply htg_f, smul_eq_mul,
          minkowskiFourierCLM_apply, cone_limit_schwartz_apply]
        change minkowskiFourier f q * cone_psi n z_y q - _ = 0
        dsimp [cone_psi]
        rw [h_cut0]
        simp
      rw [(h_ev0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (norm_nonneg y) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  have h_tend0 : Tendsto (fun y : Fin (n * 4) → ℝ => ‖y‖ * C_km)
      (𝓝[forwardTubeConeFlat n] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : Fin (n * 4) → ℝ => ‖y‖ * C_km)
        (𝓝[forwardTubeConeFlat n] 0) (𝓝 (‖(0 : Fin (n * 4) → ℝ)‖ * C_km)) :=
      ((continuous_norm.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [norm_zero, zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend0 ?_ h_bound
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [dite_eq_left hy]
  exact apply_nonneg _ _

open Classical in
theorem coneVladimirov_hasBoundaryValue_forward
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    {n : ℕ} (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (Ω : TopologicalSpace.Opens (Fin (n * 4) → ℝ)) :
    Distribution.HasBoundaryValue Ω
      (tubeForwardFlat (coneVladimirovTubeExtension R W hspec hP) n α)
      (forwardTubeConeFlat n)
      (Distribution.temperedToDistribution Ω (wightmanFlatTD W n α)) := by
  let E := coneVladimirovTubeExtension R W hspec hP
  intro φ
  let ψ : SchwartzMap (Fin (n * 4) → ℝ) ℂ := Distribution.testFunctionToSchwartzCLM Ω φ
  let f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := schwartzFlatCLM n ψ
  have hW_target : Distribution.temperedToDistribution Ω (wightmanFlatTD W n α) φ = W n α f := rfl
  rw [hW_target]
  let T₀ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    (W n α).comp (invMinkowskiFourierCLM n)
  let M_f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun p => minkowskiFourierCLM n f p)
  let T_f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := T₀.comp M_f
  let U_flat : Set (Fin (n * 4) → ℂ) := TubeDomain (forwardTubeConeFlat n)
  have hU_open : IsOpen U_flat := isOpen_TubeDomain (isOpen_forwardTubeConeFlat n)
  have hU_conv : Convex ℝ U_flat := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have h_im : (fun p => ((a • w₁ + b • w₂) p).im) =
        a • (fun p => (w₁ p).im) + b • (fun p => (w₂ p).im) := by
      ext p; simp
    change (fun p => ((a • w₁ + b • w₂) p).im) ∈ forwardTubeConeFlat n
    rw [h_im]
    exact convex_forwardTubeConeFlat n hw₁ hw₂ ha hb hab
  let F_L : (Fin (n * 4) → ℂ) → ℂ :=
    fun w => T_f (cone_psi_schwartz_total n hn ((spacetimeFlatCLE_C n).symm w))
  let F_R : (Fin (n * 4) → ℂ) → ℂ :=
    fun w => ∫ u : Fin (n * 4) → ℝ,
      tubeForwardFlat E n α (fun p => (u p : ℂ) + w p) * (φ u : ℂ)
  have hFL_diff : DifferentiableOn ℂ F_L U_flat := by
    have h_an : AnalyticOnNhd ℂ F_L U_flat := fun w hw =>
      (cone_psi_schwartz_analyticAt hn (symm_mem_forward_tube_of_mem_tubeDomain n hw) T_f).comp
        ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
    exact h_an.differentiableOn
  let φ_neg : (Fin (n * 4) → ℝ) → ℝ := fun t => φ (-t)
  have hφ_neg_cd : ContDiff ℝ (⊤ : ℕ∞) φ_neg := φ.contDiff'.comp contDiff_neg
  have hφ_neg_supp : HasCompactSupport φ_neg :=
    φ.hasCompactSupport'.comp_homeomorph (Homeomorph.neg _)
  have hFR_eq_tc : F_R = Distribution.tubeConv (tubeForwardFlat E n α) φ_neg := by
    ext w
    dsimp [F_R, Distribution.tubeConv, φ_neg]
    rw [← MeasureTheory.integral_neg_eq_self]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have h_pt : (fun p => ((-u) p : ℂ) + w p) = fun p => w p - (u p : ℂ) := by
      ext p
      simp [sub_eq_add_neg, add_comm]
    rw [h_pt]
  have hFR_diff : DifferentiableOn ℂ F_R U_flat := by
    rw [hFR_eq_tc]
    exact Distribution.differentiableOn_tubeConv (isOpen_forwardTubeConeFlat n)
      (differentiableOn_tubeForwardFlat E n α) hφ_neg_cd.continuous hφ_neg_supp
  let v := unit_time_vector
  have hv : v ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  let z₀ : Fin n → Fin 4 → ℂ := tubeApproach n 0 v 1
  have hz₀ : z₀ ∈ forward_tube_n n := tubeApproach_mem_forward_tube_n n 0 v hv 1 one_pos
  let w₀ : Fin (n * 4) → ℂ := spacetimeFlatCLE_C n z₀
  have hw₀ : w₀ ∈ U_flat := (mem_tubeDomain_forwardTubeConeFlat_iff n z₀).mpr hz₀
  have h_eq_shifted_real : ∀ u₀ : Fin (n * 4) → ℝ, F_L ((fun p => (u₀ p : ℂ)) + w₀) =
      F_R ((fun p => (u₀ p : ℂ)) + w₀) := by
    intro u₀
    let x₀ : Fin n → Fin 4 → ℝ := (spacetimeFlatCLE n).symm u₀
    have h_symm_w : (spacetimeFlatCLE_C n).symm ((fun p => (u₀ p : ℂ)) + w₀) =
        tubeApproach n x₀ v 1 := by
      ext i μ
      rw [map_add, spacetimeFlatCLE_C_symm_ofReal]
      have hw₀_symm : (spacetimeFlatCLE_C n).symm w₀ = z₀ :=
        ContinuousLinearEquiv.symm_apply_apply (spacetimeFlatCLE_C n) z₀
      rw [hw₀_symm]
      dsimp [coeReal, x₀, z₀, tubeApproach]
      simp
    have h_mf_eq : M_f (cone_psi_schwartz n hn (tubeApproach n x₀ v 1)
        (tubeApproach_mem_forward_tube_n n x₀ v hv 1 one_pos)) =
        conv_schwartz n hn (schwartzTranslateN n x₀ f) v hv 1 one_pos := by
      ext p
      have htg_f : Function.HasTemperateGrowth (fun q => minkowskiFourierCLM n f q) :=
        (minkowskiFourierCLM n f).hasTemperateGrowth
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_f, smul_eq_mul,
        minkowskiFourierCLM_apply, conv_schwartz_apply, minkowskiFourier_schwartzTranslateN,
        cone_psi_tubeApproach_factor n hn v hv 1 one_pos x₀ p]
      change minkowskiFourier f p * (cone_psi n (tubeApproach n 0 v 1) p *
        vladimirov_kernel n (fun i k => (x₀ i k : ℂ)) p) = _
      have h_ker_eq : vladimirov_kernel n (fun i k => (x₀ i k : ℂ)) p =
          Complex.exp (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x₀ k) : ℝ) : ℂ))) := by
        dsimp [vladimirov_kernel]
        congr 1
        have h_sum : ∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => (x₀ k μ : ℂ)) =
            ((∑ k : Fin n, minkowskiInner (p k) (x₀ k) : ℝ) : ℂ) := by
          have h_term : ∀ k : Fin n,
              minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => (x₀ k μ : ℂ)) =
                (minkowskiInner (p k) (x₀ k) : ℂ) := by
            intro k
            dsimp [minkowskiInnerC]
            rw [minkowskiInner_explicit]
            push_cast
            ring
          simp_rw [h_term]
          push_cast
          rfl
        rw [h_sum]
        ring
      rw [h_ker_eq]
      ring
    have hFL_val : F_L ((fun p => (u₀ p : ℂ)) + w₀) =
        T₀ (conv_schwartz n hn (schwartzTranslateN n x₀ f) v hv 1 one_pos) := by
      dsimp [F_L, T_f]
      rw [h_symm_w,
        cone_psi_schwartz_total_eq hn (tubeApproach_mem_forward_tube_n n x₀ v hv 1 one_pos),
        h_mf_eq]
    rw [hFL_val, clm_conv_schwartz_eq_integral n hn T₀ (schwartzTranslateN n x₀ f) v hv 1 one_pos]
    have h_shift := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
      (fun x : Fin n → Fin 4 → ℝ => schwartzTranslateN n x₀ f x *
        T₀ (cone_psi_schwartz n hn (tubeApproach n x v 1)
          (tubeApproach_mem_forward_tube_n n x v hv 1 one_pos))) x₀
    rw [← h_shift]
    dsimp [F_R]
    rw [← integral_comp_spacetimeFlatCLE n]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [schwartzTranslateN_apply, add_sub_cancel_right]
    have h_Hx : T₀ (cone_psi_schwartz n hn (tubeApproach n (x + x₀) v 1)
        (tubeApproach_mem_forward_tube_n n (x + x₀) v hv 1 one_pos)) =
        tubeForwardFlat E n α
          (fun p => (spacetimeFlatCLE n x p : ℂ) + (((fun q => (u₀ q : ℂ)) + w₀) p)) := by
      have h_arg : (spacetimeFlatCLE_C n).symm
          (fun p => (spacetimeFlatCLE n x p : ℂ) + (((fun q => (u₀ q : ℂ)) + w₀) p)) =
          tubeApproach n (x + x₀) v 1 := by
        ext i μ
        change ((spacetimeFlatCLE_C n).symm
            ((fun p => (spacetimeFlatCLE n x p : ℂ)) + ((fun q => (u₀ q : ℂ)) + w₀))) i μ = _
        rw [map_add, h_symm_w, spacetimeFlatCLE_C_symm_ofReal,
          ContinuousLinearEquiv.symm_apply_apply]
        dsimp [coeReal, tubeApproach]
        simp
        ring
      change _ = cone_H W n α ((spacetimeFlatCLE_C n).symm
        (fun p => (spacetimeFlatCLE n x p : ℂ) + (((fun q => (u₀ q : ℂ)) + w₀) p)))
      rw [h_arg]
      dsimp [cone_H, T₀]
      rw [dite_eq_right hn,
        cone_psi_schwartz_total_eq hn (tubeApproach_mem_forward_tube_n n (x + x₀) v hv 1 one_pos)]
      rfl
    rw [h_Hx]
    dsimp [f, ψ]
    ring
  have h_eq_all : ∀ w ∈ U_flat, F_L w = F_R w := by
    intro w hw
    have h0 := differentiableOn_eq_zero_of_convex_shifted_real hU_open hU_conv hw₀
      (hFL_diff.sub hFR_diff) (fun u₀ => sub_eq_zero.mpr (h_eq_shifted_real u₀)) w hw
    exact sub_eq_zero.mp h0
  have h_limit_W : T₀ (cone_limit_schwartz n f) = W n α f := by
    change W n α (invMinkowskiFourierCLM n (cone_limit_schwartz n f)) = W n α f
    refine W_eq_of_fourier_eq W hspec n α (invMinkowskiFourierCLM n (cone_limit_schwartz n f)) f
      (coneOpenNhd n) (isOpen_coneOpenNhd n) (spectralRegion_subset_coneOpenNhd n) fun p hp => ?_
    rw [minkowskiFourier_invMinkowskiFourierCLM_all, cone_limit_schwartz_apply,
      coneSpectralCutoff_eq_one_of_mem_coneOpenNhd n hp, Complex.ofReal_one, one_mul]
  rw [← h_limit_W]
  have h_ev_eq : ∀ᶠ y : Fin (n * 4) → ℝ in 𝓝[forwardTubeConeFlat n] 0,
      F_R (fun p => (y p : ℂ) * Complex.I) =
      if hy : y ∈ forwardTubeConeFlat n then
        T₀ (M_f (cone_psi_schwartz n hn
          ((spacetimeFlatCLE_C n).symm (fun p => (y p : ℂ) * Complex.I))
          (symm_mem_forward_tube_of_mem_tubeDomain n (by simpa [TubeDomain] using hy))))
      else 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [dite_eq_left hy]
    have hw_y : (fun p => (y p : ℂ) * Complex.I) ∈ U_flat := by simpa [U_flat, TubeDomain] using hy
    rw [← h_eq_all _ hw_y]
    dsimp [F_L, T_f]
    rw [cone_psi_schwartz_total_eq hn (symm_mem_forward_tube_of_mem_tubeDomain n hw_y)]
  have h_int_eq : Distribution.boundaryIntegral Ω (tubeForwardFlat E n α) φ =
      fun y => F_R (fun p => (y p : ℂ) * Complex.I) := rfl
  rw [h_int_eq, tendsto_congr' h_ev_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T₀
  have h_each : ∀ km ∈ s, ∀ᶠ y : Fin (n * 4) → ℝ in 𝓝[forwardTubeConeFlat n] 0,
      (if hy : y ∈ forwardTubeConeFlat n then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (M_f (cone_psi_schwartz n hn
            ((spacetimeFlatCLE_C n).symm (fun p => (y p : ℂ) * Complex.I))
            (symm_mem_forward_tube_of_mem_tubeDomain n (by simpa [TubeDomain] using hy))) -
            cone_limit_schwartz n f)
      else 0) < ε / C_T := by
    intro km _
    exact (cone_psi_mul_fourier_seminorm_tendsto hn f km).eventually
      (Iio_mem_nhds (div_pos hε hCT_pos))
  filter_upwards [self_mem_nhdsWithin, (Filter.eventually_all_finset s).mpr h_each] with y hy h_km
  rw [dite_eq_left hy, dist_eq_norm, ← map_sub]
  let diff_s := M_f (cone_psi_schwartz n hn
    ((spacetimeFlatCLE_C n).symm (fun p => (y p : ℂ) * Complex.I))
    (symm_mem_forward_tube_of_mem_tubeDomain n (by simpa [TubeDomain] using hy))) -
    cone_limit_schwartz n f
  have h_sup_lt : (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) diff_s < ε / C_T := by
    have h_sub : ∀ u : Finset (ℕ × ℕ), u ⊆ s →
        (u.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) diff_s < ε / C_T := by
      intro u
      induction u using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sup_empty, Seminorm.bot_eq_zero, _root_.zero_apply]
        exact div_pos hε hCT_pos
      | @insert a u _ha ih =>
        intro hu
        rw [Finset.sup_insert, Seminorm.sup_apply]
        have ha_lt := h_km a (hu (Finset.mem_insert_self a u))
        rw [dite_eq_left hy] at ha_lt
        exact max_lt ha_lt (ih fun km hkm => hu (Finset.mem_insert_of_mem hkm))
    exact h_sub s subset_rfl
  calc ‖T₀ diff_s‖
      ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) diff_s := hT_bound _
    _ < C_T * (ε / C_T) := mul_lt_mul_of_pos_left h_sup_lt hCT_pos
    _ = ε := mul_div_cancel₀ ε hCT_pos.ne'

lemma measurePreserving_revFlatCLE (n : ℕ) :
    MeasureTheory.MeasurePreserving (revFlatCLE n)
      MeasureTheory.volume MeasureTheory.volume := by
  have h_comp : (revFlatCLE n).toLinearMap.comp (revFlatCLE n).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact revFlatCLE_involutive n
  have h_det := congr_arg LinearMap.det h_comp
  rw [LinearMap.det_comp, LinearMap.det_id] at h_det
  have h_abs : |LinearMap.det (revFlatCLE n).toLinearMap| = 1 := by
    rcases mul_self_eq_one_iff.mp h_det with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have h_det_ne : LinearMap.det (revFlatCLE n).toLinearMap ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h_abs
    exact zero_ne_one h_abs
  have h_map := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    MeasureTheory.volume h_det_ne
  rw [abs_inv, h_abs, inv_one, ENNReal.ofReal_one, one_smul] at h_map
  exact ⟨(revFlatCLE n).continuous.measurable, h_map⟩

lemma integral_comp_revFlatCLE (n : ℕ) (g : (Fin (n * 4) → ℝ) → ℂ) :
    (∫ u : Fin (n * 4) → ℝ, g (revFlatCLE n u)) = ∫ u, g u :=
  (measurePreserving_revFlatCLE n).integral_comp
    (revFlatCLE n).toHomeomorph.isClosedEmbedding.measurableEmbedding g

theorem coneVladimirov_hasBoundaryValue_backward
    (η : ℂ) (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    {n : ℕ} (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (Ω : TopologicalSpace.Opens (Fin (n * 4) → ℝ)) :
    Distribution.HasBoundaryValue Ω
      (tubeBackwardRevFlat η (coneVladimirovTubeExtension R W hspec hP) n α)
      ((fun y => -y) '' forwardTubeConeFlat n)
      (Distribution.temperedToDistribution Ω (wightmanRevFlatTD η W n α)) := by
  let E := coneVladimirovTubeExtension R W hspec hP
  intro φ
  let topO : TopologicalSpace.Opens (Fin (n * 4) → ℝ) := ⊤
  let φ_rev : 𝓓(topO, ℝ) :=
    { toFun := fun u => φ (revFlatCLE n u)
      contDiff' := φ.contDiff'.comp (revFlatCLE n).contDiff
      hasCompactSupport' := φ.hasCompactSupport'.comp_homeomorph (revFlatCLE n).toHomeomorph
      tsupport_subset' := fun _ _ => trivial }
  have h_fwd := coneVladimirov_hasBoundaryValue_forward R W hspec hP hn (α ∘ Fin.rev) topO φ_rev
  have h_tend_rev : Tendsto (revFlatCLE n)
      (𝓝[(fun y => -y) '' forwardTubeConeFlat n] 0)
      (𝓝[forwardTubeConeFlat n] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : revFlatCLE n 0 = 0 := map_zero _
      exact h0 ▸ ((revFlatCLE n).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact revFlatCLE_mem_forwardTubeConeFlat_of_mem_neg n hy
  have h_comp := (h_fwd.comp h_tend_rev).const_mul (η ^ (n * (n - 1) / 2))
  have h_target : η ^ (n * (n - 1) / 2) *
      Distribution.temperedToDistribution topO (wightmanFlatTD W n (α ∘ Fin.rev)) φ_rev =
      Distribution.temperedToDistribution Ω (wightmanRevFlatTD η W n α) φ := by
    change η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev)
        (schwartzFlatCLM n (Distribution.testFunctionToSchwartzCLM topO φ_rev)) =
      η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev)
        (schwartzRevCLM n (schwartzFlatCLM n (Distribution.testFunctionToSchwartzCLM Ω φ)))
    congr 2
    ext x
    change (φ (revFlatCLE n (spacetimeFlatCLE n x)) : ℂ) =
      (φ (spacetimeFlatCLE n (x ∘ Fin.rev)) : ℂ)
    dsimp [revFlatCLE]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [h_target] at h_comp
  refine h_comp.congr fun y => ?_
  dsimp only [Function.comp_def, Distribution.boundaryIntegral]
  rw [← MeasureTheory.integral_const_mul, ← integral_comp_revFlatCLE n]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have h_inv := revFlatCLE_involutive n u
  have h_val : tubeBackwardRevFlat η E n α (fun p => (u p : ℂ) + (y p : ℂ) * Complex.I) =
      η ^ (n * (n - 1) / 2) * tubeForwardFlat E n (α ∘ Fin.rev)
        (fun p => (revFlatCLE n u p : ℂ) + (revFlatCLE n y p : ℂ) * Complex.I) := by
    dsimp [tubeBackwardRevFlat, tubeForwardFlat]
    congr 2
    ext i μ
    dsimp [revFlatCLE, revCLE, revLinearEquiv]
    simp
  change η ^ (n * (n - 1) / 2) * (tubeForwardFlat E n (α ∘ Fin.rev)
      (fun p => (revFlatCLE n u p : ℂ) + (revFlatCLE n y p : ℂ) * Complex.I) *
      (φ (revFlatCLE n (revFlatCLE n u)) : ℂ)) =
    tubeBackwardRevFlat η E n α (fun p => (u p : ℂ) + (y p : ℂ) * Complex.I) * (φ u : ℂ)
  rw [h_inv, h_val, mul_assoc]

noncomputable def jostFlatOpens (n : ℕ) : TopologicalSpace.Opens (Fin (n * 4) → ℝ) :=
  ⟨(spacetimeFlatCLE n).symm ⁻¹' jost_points_n n,
    (isOpen_jost_points_n n).preimage (spacetimeFlatCLE n).symm.continuous⟩

omit [Fintype ι] [DecidableEq ι] in
theorem weakLocality_equalOn_jostFlat {η : ℂ} {W : WightmanFamily ι}
    (hloc : WeakLocality η W) (n : ℕ) (α : Fin n → ι) :
    Distribution.EqualOn (⊤ : TopologicalSpace.Opens (Fin (n * 4) → ℝ))
      (Distribution.temperedToDistribution ⊤ (wightmanFlatTD W n α))
      (Distribution.temperedToDistribution ⊤ (wightmanRevFlatTD η W n α))
      (jostFlatOpens n) (Set.subset_univ _) := by
  refine Distribution.equalOn_temperedToDistribution_of_schwartz_eq
    (Set.subset_univ _) (fun ψ hψ => ?_)
  rw [wightmanFlatTD_apply, wightmanRevFlatTD_apply]
  refine hloc n α (schwartzFlatCLM n ψ) (schwartzRevCLM n (schwartzFlatCLM n ψ)) ?_ ?_
  · intro x hx
    have hu : spacetimeFlatCLE n x ∈ jostFlatOpens n :=
      hψ (mem_tsupport_of_comp_continuous (spacetimeFlatCLE n).continuous hx)
    have h_symm : (spacetimeFlatCLE n).symm (spacetimeFlatCLE n x) ∈ jost_points_n n := hu
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h_symm
  · intro x
    simp only [schwartzRevCLM_apply]
    congr 1
    ext i μ
    simp [Fin.rev_rev]

theorem coneVladimirov_jost_eow_extension
    {η : ℂ} (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W) (n : ℕ) (α : Fin n → ι) :
    ∃ (W_jost : TopologicalSpace.Opens (Fin (n * 4) → ℂ))
      (F : (Fin (n * 4) → ℂ) → ℂ),
      (∀ u ∈ jostFlatOpens n, (fun p => (u p : ℂ)) ∈ W_jost) ∧
      DifferentiableOn ℂ F (W_jost : Set (Fin (n * 4) → ℂ)) ∧
      EqOn F (tubeForwardFlat (coneVladimirovTubeExtension R W hspec hP) n α)
        ((W_jost : Set (Fin (n * 4) → ℂ)) ∩ TubeDomain (forwardTubeConeFlat n)) ∧
      EqOn F (tubeBackwardRevFlat η (coneVladimirovTubeExtension R W hspec hP) n α)
        ((W_jost : Set (Fin (n * 4) → ℂ)) ∩
          TubeDomain ((fun y => -y) '' forwardTubeConeFlat n)) := by
  let E := coneVladimirovTubeExtension R W hspec hP
  by_cases hn : n ≤ 1
  · have h_univ_ft : forward_tube_n n = Set.univ := by
      ext z
      simp only [forward_tube_n, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i hi
      omega
    have h_an_n : ∀ (β : Fin n → ι) (z : Fin n → Fin 4 → ℂ), AnalyticAt ℂ (E.H n β) z := by
      intro β z
      have h_on : AnalyticOn ℂ (E.H n β) Set.univ := h_univ_ft ▸ E.analytic n β
      exact h_on.analyticAt (isOpen_univ.mem_nhds (Set.mem_univ z))
    let revCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => w ∘ Fin.rev
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let gCLM : (Fin (n * 4) → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
      revCLM.comp (spacetimeFlatCLE_C n).symm.toContinuousLinearMap
    have hf_plus_an : AnalyticOnNhd ℂ (tubeForwardFlat E n α) Set.univ := fun w _ =>
      (h_an_n α ((spacetimeFlatCLE_C n).symm w)).comp
        ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
    have hf_minus_an : AnalyticOnNhd ℂ (tubeBackwardRevFlat η E n α) Set.univ := fun w _ =>
      analyticAt_const.mul ((h_an_n (α ∘ Fin.rev) (gCLM w)).comp (gCLM.analyticAt w))
    have h_W_int : ∀ (β : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        HasCompactSupport (fun x => f x) →
        W n β f = ∫ x : Fin n → Fin 4 → ℝ, E.H n β (coeReal n x) * f x := by
      intro β f hf_supp
      let v := unit_time_vector
      have hv : v ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
      let line : ℝ → (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) :=
        fun t x i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)
      have hH_cont : Continuous (E.H n β) :=
        continuous_iff_continuousAt.mpr (fun z => (h_an_n β z).continuousAt)
      have hline_cont : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => line p.1 p.2) := by
        refine continuous_pi (fun i => continuous_pi (fun k => ?_))
        exact (Complex.continuous_ofReal.comp ((continuous_apply k).comp
          ((continuous_apply i).comp continuous_snd))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.mul continuous_const).mul continuous_const)))
      have h_norm_cont : Continuous
          (fun p : ℝ × (Fin n → Fin 4 → ℝ) => ‖E.H n β (line p.1 p.2)‖) :=
        continuous_norm.comp (hH_cont.comp hline_cont)
      let K : Set (Fin n → Fin 4 → ℝ) := tsupport (fun x => f x)
      rcases (isCompact_Icc.prod hf_supp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K)).bddAbove_image
        h_norm_cont.continuousOn with ⟨M₀, hM₀⟩
      let M : ℝ := max M₀ 0
      have h_dom : Tendsto
          (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, E.H n β (line t x) * f x)
          (𝓝[>] 0)
          (𝓝 (∫ x : Fin n → Fin 4 → ℝ, E.H n β (coeReal n x) * f x)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun x => M * ‖f x‖) ?_ ?_ (f.integrable.norm.const_mul M) ?_
        · refine Filter.Eventually.of_forall (fun t => ?_)
          have ht_cont : Continuous (fun x => line t x) :=
            hline_cont.comp (continuous_const.prodMk continuous_id)
          exact ((hH_cont.comp ht_cont).mul f.continuous).aestronglyMeasurable
        · filter_upwards [Filter.inter_mem
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
              self_mem_nhdsWithin] with t ⟨ht_ball, ht_pos⟩
          have ht_lt : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
          have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht_pos, le_of_lt (abs_lt.mp ht_lt).2⟩
          refine Filter.Eventually.of_forall (fun x => ?_)
          by_cases hx : x ∈ K
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              ((hM₀ ⟨(t, x), ⟨ht_Icc, hx⟩, rfl⟩).trans (le_max_left M₀ 0)) (norm_nonneg (f x))
          · simp [image_eq_zero_of_notMem_tsupport hx]
        · refine Filter.Eventually.of_forall (fun x => ?_)
          have hx_cont : Continuous (fun t : ℝ => E.H n β (line t x) * f x) :=
            (hH_cont.comp (hline_cont.comp (continuous_id.prodMk continuous_const))).mul
              continuous_const
          have hx0 : E.H n β (line 0 x) * f x = E.H n β (coeReal n x) * f x := by
            congr 2; ext i k; simp [line, coeReal]
          rw [← hx0]
          exact (hx_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique (E.boundary n β f v hv) h_dom
    let g₁ : (Fin (n * 4) → ℝ) → ℂ := fun u => tubeForwardFlat E n α (fun p => (u p : ℂ))
    let g₂ : (Fin (n * 4) → ℝ) → ℂ := fun u => tubeBackwardRevFlat η E n α (fun p => (u p : ℂ))
    have h_emb : Continuous (fun u : Fin (n * 4) → ℝ => (fun p => (u p : ℂ))) :=
      continuous_pi fun p => Complex.continuous_ofReal.comp (continuous_apply p)
    have hg₁_cont : Continuous g₁ :=
      (continuous_iff_continuousAt.mpr fun w => (hf_plus_an w (Set.mem_univ w)).continuousAt).comp
        h_emb
    have hg₂_cont : Continuous g₂ :=
      (continuous_iff_continuousAt.mpr fun w => (hf_minus_an w (Set.mem_univ w)).continuousAt).comp
        h_emb
    have hg₁_loc : MeasureTheory.LocallyIntegrableOn g₁ (jostBallFlatOpens n)
        MeasureTheory.volume :=
      hg₁_cont.continuousOn.locallyIntegrableOn (jostBallFlatOpens n).isOpen.measurableSet
    have hg₂_loc : MeasureTheory.LocallyIntegrableOn g₂ (jostBallFlatOpens n)
        MeasureTheory.volume :=
      hg₂_cont.continuousOn.locallyIntegrableOn (jostBallFlatOpens n).isOpen.measurableSet
    have h_eq_dist : Distribution.EqualOn (jostBallFlatOpens n)
        (Distribution.ofLocallyIntegrableOn (jostBallFlatOpens n) g₁)
        (Distribution.ofLocallyIntegrableOn (jostBallFlatOpens n) g₂)
        (jostBallFlatOpens n) subset_rfl := by
      intro φ hφ
      rw [Distribution.ofLocallyIntegrableOn_apply hg₁_loc,
          Distribution.ofLocallyIntegrableOn_apply hg₂_loc]
      let ψ := Distribution.testFunctionToSchwartzCLM (jostBallFlatOpens n) φ
      have hψ_supp : HasCompactSupport (fun u => ψ u) :=
        φ.hasCompactSupport'.comp_left Complex.ofReal_zero
      have h1 : (∫ u, g₁ u * (φ u : ℂ)) =
          Distribution.temperedToDistribution (jostBallFlatOpens n) (wightmanFlatTD W n α) φ := by
        rw [Distribution.temperedToDistribution_apply, wightmanFlatTD_apply,
          h_W_int α (schwartzFlatCLM n ψ) (hasCompactSupport_schwartzFlatCLM n hψ_supp),
          ← integral_comp_spacetimeFlatCLE n]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have h_flat_coe : (fun p => ((spacetimeFlatCLE n x p) : ℂ)) =
            spacetimeFlatCLE_C n (coeReal n x) := by ext p; rfl
        change E.H n α ((spacetimeFlatCLE_C n).symm (fun p => ((spacetimeFlatCLE n x p) : ℂ))) *
            (φ (spacetimeFlatCLE n x) : ℂ) =
          E.H n α (coeReal n x) * (φ (spacetimeFlatCLE n x) : ℂ)
        rw [h_flat_coe, ContinuousLinearEquiv.symm_apply_apply]
      have h2 : (∫ u, g₂ u * (φ u : ℂ)) =
          Distribution.temperedToDistribution (jostBallFlatOpens n)
            (wightmanRevFlatTD η W n α) φ := by
        rw [Distribution.temperedToDistribution_apply, wightmanRevFlatTD_apply,
          h_W_int (α ∘ Fin.rev) (schwartzRevCLM n (schwartzFlatCLM n ψ))
            (hasCompactSupport_schwartzRevCLM n (hasCompactSupport_schwartzFlatCLM n hψ_supp)),
          ← integral_comp_rev n, ← MeasureTheory.integral_const_mul,
          ← integral_comp_spacetimeFlatCLE n]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have h_flat_coe : (fun p => ((spacetimeFlatCLE n x p) : ℂ)) =
            spacetimeFlatCLE_C n (coeReal n x) := by ext p; rfl
        change (η ^ (n * (n - 1) / 2) *
            E.H n (α ∘ Fin.rev)
              (((spacetimeFlatCLE_C n).symm (fun p => ((spacetimeFlatCLE n x p) : ℂ))) ∘
                Fin.rev)) *
            (φ (spacetimeFlatCLE n x) : ℂ) =
          η ^ (n * (n - 1) / 2) *
            (E.H n (α ∘ Fin.rev) (coeReal n (fun i => x (Fin.rev i))) *
              (φ (spacetimeFlatCLE n (fun i => x (Fin.rev (Fin.rev i)))) : ℂ))
        rw [h_flat_coe, ContinuousLinearEquiv.symm_apply_apply]
        have h_inv_x : (fun i : Fin n => x (Fin.rev (Fin.rev i))) = x := by
          ext i μ; simp [Fin.rev_rev]
        rw [h_inv_x, mul_assoc]
        rfl
      rw [h1, h2]
      exact weakLocality_equalOn_jostBallFlat hloc n α φ hφ
    have h_bdy_eq : EqOn g₁ g₂ (jostBallFlatOpens n) :=
      Distribution.eqOn_of_equalOn_continuousOn subset_rfl
        hg₁_loc hg₂_loc hg₁_cont.continuousOn hg₂_cont.continuousOn h_eq_dist
    have h_all : EqOn (tubeForwardFlat E n α) (tubeBackwardRevFlat η E n α) Set.univ :=
      Distribution.analyticOnNhd_eqOn_of_real_open isOpen_univ isPreconnected_univ
        hf_plus_an hf_minus_an (jostBallFlatOpens n).isOpen (jostBallFlatOpens_nonempty n)
        (fun _ _ => Set.mem_univ _) h_bdy_eq
    refine ⟨⊤, tubeForwardFlat E n α, fun _ _ => trivial,
      hf_plus_an.differentiableOn.mono (fun _ _ => Set.mem_univ _),
      fun _ _ => rfl, fun w _ => h_all (Set.mem_univ w)⟩
  · exact Distribution.local_eow_of_tempered_boundary
      (by omega)
      (⊤ : TopologicalSpace.Opens (Fin (n * 4) → ℝ))
      (forwardTubeConeFlat n)
      ((fun y => -y) '' forwardTubeConeFlat n)
      (isOpen_forwardTubeConeFlat n)
      ((Homeomorph.neg (Fin (n * 4) → ℝ)).isOpenMap _ (isOpen_forwardTubeConeFlat n))
      rfl
      (convex_forwardTubeConeFlat n)
      ⟨tubeBaseImFlat n, tubeBaseImFlat_mem_forwardTubeConeFlat n⟩
      (zero_notMem_forwardTubeConeFlat hn)
      (fun v hv c hc => smul_mem_forwardTubeConeFlat n hc hv)
      (tubeForwardFlat E n α)
      (tubeBackwardRevFlat η E n α)
      (differentiableOn_tubeForwardFlat E n α)
      (differentiableOn_tubeBackwardRevFlat η E n α)
      (coneVladimirov_hasPolynomialTubeGrowth_forward R W hspec hP hn α)
      (coneVladimirov_hasPolynomialTubeGrowth_backward η R W hspec hP hn α)
      (jostFlatOpens n)
      (Set.subset_univ _)
      (Distribution.temperedToDistribution ⊤ (wightmanFlatTD W n α))
      (coneVladimirov_hasBoundaryValue_forward R W hspec hP hn α ⊤)
      (Distribution.temperedToDistribution ⊤ (wightmanRevFlatTD η W n α))
      (coneVladimirov_hasBoundaryValue_backward η R W hspec hP hn α ⊤)
      (weakLocality_equalOn_jostFlat hloc n α)

end GeneralDimensionJostEOW

end QFT
