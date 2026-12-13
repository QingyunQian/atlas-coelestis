import Coelestis.Embedding.SchmidtBath
import QM.ManyBody.OneBody

/-!
# EM-03 · DMET is exact for non-interacting systems (proof)

Proofs of the statements in `CoelestisStatements/Embedding/NonInteractingExact.lean`, under the
same names (Knizia & Chan 2012).

**Proof sketch.**

1. *Aufbau with a subspace constraint* (`aufbau_core`). Let `P` be a Hermitian projector with
   `hP = Ph`, occupied orbitals at or below `μ`, empty ones strictly above, and `Π` a Hermitian
   projector commuting with `P`; put `P' = ΠP`, `k = h − μ`. For `0 ≤ R ≤ 1` with `ΠR = R` and
   `tr R = tr P'`,
   `Re tr(hR) − Re tr(hP') = Re tr((1−P) k (1−P) R) + Re tr((−P' k P')(1 − R))`,
   and both terms are `≥ 0` because `(1−P)k(1−P)` and `−P'kP'` have nonnegative quadratic forms
   (gap hypotheses) and `R`, `1 − R` are positive semidefinite (expand them in their eigenbases).
   At equality the first term vanishes, so by the strict gap every eigenvector of `R` with nonzero
   weight is occupied, `R = PR`, hence `R = P'RP'`; then `P' − R = P'(1−R)P' ≥ 0` has zero trace,
   so `R = P'`. With `Π = 1` this is EM-03.1.
2. *Impurity projector* (EM-03.2). The fragment unit vectors and the bath eigenvectors are
   orthonormal, so `PS = Σ s s†` is the orthogonal projector onto their span `S`. `P − Q` maps into
   `S` (EM-01.5), so `PS (P − Q) = P − Q`; core orbitals are orthogonal to `S` (EM-01.2), so
   `PS Q = 0`; hence `PS P = P − Q`, and taking adjoints `P PS = P − Q`.
3. EM-03.3 is algebra from `PS P = P PS` and `hP = Ph`; EM-03.4 is step 1 with `Π = PS`, using
   `tr(PS h PS R) = tr(h R)` for `R` supported on `S`; EM-03.5 follows by comparing a minimizer with
   the admissible `P − Q` and using that `Q` vanishes on the fragment block.
4. *Fock space* (EM-03.6). EM-01.6 gives the orbitals `χ`; MB-07.1 gives
   `γ(Φ_imp)ᵀ = Σ χ χ†`, a projector below `P − Q` with the same trace `N − #core`, hence equal to
   it. For any `nE`-electron state, `0 ≤ γ ≤ 1` and `tr γ = nE` (lean_dft `rdm1_posSemidef`,
   `one_sub_rdm1_posSemidef`, `trace_rdm1`), and `⟨Φ, Σ h_ij c_i† c_j Φ⟩ = tr(h γᵀ)`; EM-03.4 then
   applies.

Catalogue id EM-03 (propositions EM-03.1 to EM-03.6).
-/

namespace Coelestis.Embedding

open Matrix QM.ManyBody
open scoped ComplexOrder

section General

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

private lemma ext_mulVec₃ [DecidableEq ι] {X Y : Matrix ι ι 𝕜} (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y :=
  Matrix.toLin'.injective (LinearMap.ext h)

private lemma onb_dot₃ [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (i j : ι) :
    star ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma onb_expand₃ (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (v : ι → 𝕜) :
    v = ∑ j, (star ⇑(b j) ⬝ᵥ v) • ⇑(b j) := by
  have h := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v))
  rw [WithLp.ofLp_sum] at h
  calc v = _ := h.symm
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma dot_herm₃ {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) (w v : ι → 𝕜) :
    star w ⬝ᵥ (X *ᵥ v) = star (X *ᵥ w) ⬝ᵥ v := by
  rw [star_mulVec, hX.eq, dotProduct_mulVec]

private lemma vecMulVec_mulVec₃ (x y v : ι → 𝕜) :
    vecMulVec x y *ᵥ v = (y ⬝ᵥ v) • x := by
  ext i
  simp [vecMulVec, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma mul_vecMulVec₃ (X : Matrix ι ι 𝕜) (x y : ι → 𝕜) :
    X * vecMulVec x y = vecMulVec (X *ᵥ x) y := by
  ext i j
  simp [vecMulVec, mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

private lemma trace_mul_vecMulVec₃ (X : Matrix ι ι 𝕜) (x y : ι → 𝕜) :
    (X * vecMulVec x y).trace = y ⬝ᵥ (X *ᵥ x) := by
  rw [mul_vecMulVec₃, trace_vecMulVec, dotProduct_comm]

/-- Spectral decomposition of a Hermitian matrix as a sum of rank-one projectors. -/
lemma herm_eq_sum_eigen [DecidableEq ι] {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    X = ∑ j, (hX.eigenvalues j : 𝕜) •
      vecMulVec ⇑(hX.eigenvectorBasis j) (star ⇑(hX.eigenvectorBasis j)) := by
  refine ext_mulVec₃ fun v => ?_
  rw [Matrix.sum_mulVec]
  conv_lhs => rw [onb_expand₃ hX.eigenvectorBasis v, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, hX.mulVec_eigenvectorBasis j, smul_mulVec, vecMulVec_mulVec₃,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm]

/-- `Re tr(A B) = Σ_j λ_j Re ⟨b_j, A b_j⟩` over the eigenpairs of a Hermitian `B`. -/
lemma re_trace_mul_eq_sum [DecidableEq ι] (X : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    RCLike.re (X * B).trace = ∑ j, hB.eigenvalues j *
      RCLike.re (star ⇑(hB.eigenvectorBasis j) ⬝ᵥ (X *ᵥ ⇑(hB.eigenvectorBasis j))) := by
  conv_lhs => rw [herm_eq_sum_eigen hB]
  rw [Matrix.mul_sum, trace_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, trace_smul, trace_mul_vecMulVec₃, smul_eq_mul, RCLike.re_ofReal_mul]

/-- If the quadratic form of `X` has nonnegative real part, then `Re tr(X B) ≥ 0` for every
positive semidefinite `B`. -/
lemma re_trace_mul_nonneg [DecidableEq ι] {X B : Matrix ι ι 𝕜}
    (hX : ∀ x, 0 ≤ RCLike.re (star x ⬝ᵥ (X *ᵥ x))) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (X * B).trace := by
  rw [re_trace_mul_eq_sum X hB.1]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hB.eigenvalues_nonneg j) (hX _)

/-- Equality case: if moreover `Re tr(X B) = 0`, every eigenvector of `B` with nonzero eigenvalue
is a zero of the quadratic form of `X`. -/
lemma re_dot_eq_zero_of_re_trace_mul_eq_zero [DecidableEq ι] {X B : Matrix ι ι 𝕜}
    (hX : ∀ x, 0 ≤ RCLike.re (star x ⬝ᵥ (X *ᵥ x))) (hB : B.PosSemidef)
    (h0 : RCLike.re (X * B).trace = 0) (j : ι) (hj : hB.1.eigenvalues j ≠ 0) :
    RCLike.re (star ⇑(hB.1.eigenvectorBasis j) ⬝ᵥ (X *ᵥ ⇑(hB.1.eigenvectorBasis j))) = 0 := by
  rw [re_trace_mul_eq_sum X hB.1] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hB.eigenvalues_nonneg j) (hX _)).mp h0 j (Finset.mem_univ _)
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hj
  · exact h

/-- **Aufbau with a subspace constraint.** Let `P` be a Hermitian projector commuting with the
Hermitian `h`, with the occupied orbitals at or below `μ` and the empty ones strictly above, and let
`Π` be a Hermitian projector commuting with `P`. Among all `0 ≤ R ≤ 1` supported on `ran Π` with
`tr R = tr(Π P)`, the energy `Re tr(h R)` is minimized exactly at `R = Π P`. -/
theorem aufbau_core [DecidableEq ι] {P h Pi R : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w)))
    (hPi : Pi.IsHermitian) (hPiPi : Pi * Pi = Pi) (hPiP : Pi * P = P * Pi)
    (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef) (hPiR : Pi * R = R)
    (htr : R.trace = (Pi * P).trace) :
    RCLike.re (h * (Pi * P)).trace ≤ RCLike.re (h * R).trace ∧
      (RCLike.re (h * R).trace ≤ RCLike.re (h * (Pi * P)).trace → R = Pi * P) := by
  generalize hP'def : Pi * P = P' at htr ⊢
  have hc : P * Pi = P' := by rw [← hP'def, hPiP]
  set k : Matrix ι ι 𝕜 := h - (μ : 𝕜) • 1 with hkdef
  have hRP : R * Pi = R := by
    have h1 := congrArg conjTranspose hPiR
    rwa [conjTranspose_mul, hR.1.eq, hPi.eq] at h1
  have hPP' : P * P' = P' := by rw [← hc, ← mul_assoc, hidem]
  have hP'2 : P' * P' = P' := by
    rw [← hP'def, mul_assoc, ← mul_assoc P Pi P, hPiP.symm, mul_assoc, hidem, ← mul_assoc, hPiPi]
  have hP'h : P'.IsHermitian := by
    rw [IsHermitian, ← hP'def, conjTranspose_mul, hP.eq, hPi.eq, hc, hP'def]
  have hkP : k * P = P * k := by
    rw [hkdef, sub_mul, mul_sub, hcomm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  -- quadratic forms
  have hkdot : ∀ w, RCLike.re (star w ⬝ᵥ (k *ᵥ w)) =
      RCLike.re (star w ⬝ᵥ (h *ᵥ w)) - μ * RCLike.re (star w ⬝ᵥ w) := by
    intro w
    rw [hkdef, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
      smul_eq_mul, RCLike.re_ofReal_mul]
  set X1 := (1 - P) * k * (1 - P) with hX1
  set X2 := -(P' * k * P') with hX2
  have hX1nn : ∀ x, 0 ≤ RCLike.re (star x ⬝ᵥ (X1 *ᵥ x)) := by
    intro x
    have hPc : (1 - P).IsHermitian := isHermitian_one.sub hP
    rw [hX1, ← mulVec_mulVec, ← mulVec_mulVec, dot_herm₃ hPc, hkdot]
    set w := (1 - P) *ᵥ x
    by_cases hw : w = 0
    · simp [hw]
    · have hPw : P *ᵥ w = 0 := by
        rw [mulVec_mulVec, mul_sub, mul_one, hidem, sub_self, zero_mulVec]
      linarith [hvir w hPw hw]
  have hX2nn : ∀ x, 0 ≤ RCLike.re (star x ⬝ᵥ (X2 *ᵥ x)) := by
    intro x
    rw [hX2, neg_mulVec, dotProduct_neg, map_neg, ← mulVec_mulVec, ← mulVec_mulVec,
      dot_herm₃ hP'h, hkdot]
    have hPw : P *ᵥ (P' *ᵥ x) = P' *ᵥ x := by rw [mulVec_mulVec, hPP']
    linarith [hocc _ hPw]
  -- the energy identity
  have hPRP : P' * R * P' = P * R * P := by
    calc P' * R * P' = (P * Pi) * R * (Pi * P) := by rw [hc, hP'def]
      _ = P * (Pi * R * Pi) * P := by simp only [mul_assoc]
      _ = P * R * P := by rw [hPiR, hRP]
  have key : RCLike.re (h * R).trace - RCLike.re (h * P').trace =
      RCLike.re (X1 * R).trace + RCLike.re (X2 * (1 - R)).trace := by
    have eX1 : X1 = k - k * P := by
      have e : (1 - P) * k = k - k * P := by rw [sub_mul, one_mul, hkP]
      rw [hX1, e]
      simp only [sub_mul, mul_sub, mul_one, mul_assoc, hidem]
      abel
    have t1 : (X2 * (1 - R)).trace = -(k * P').trace + (k * P * R).trace := by
      rw [hX2, neg_mul, mul_sub, mul_one, trace_neg, trace_sub]
      have a : (P' * k * P').trace = (k * P').trace := by
        rw [trace_mul_comm (P' * k) P', ← mul_assoc, hP'2, trace_mul_comm]
      have b : (P' * k * P' * R).trace = (k * P * R).trace := by
        calc (P' * k * P' * R).trace = (P' * (k * P' * R)).trace := by simp only [mul_assoc]
          _ = (k * P' * R * P').trace := trace_mul_comm _ _
          _ = (k * (P * R * P)).trace := by rw [← hPRP]; simp only [mul_assoc]
          _ = (k * P * R * P).trace := by simp only [mul_assoc]
          _ = (P * (k * P * R)).trace := trace_mul_comm _ _
          _ = (k * (P * P) * R).trace := by rw [← mul_assoc, ← mul_assoc, ← hkP, mul_assoc k P P]
          _ = (k * P * R).trace := by rw [hidem]
      rw [a, b]; ring
    have t2 : (h * R).trace = (k * R).trace + (μ : 𝕜) * R.trace := by
      rw [hkdef, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]; ring
    have t3 : (h * P').trace = (k * P').trace + (μ : 𝕜) * P'.trace := by
      rw [hkdef, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]; ring
    have keyC : (h * R).trace - (h * P').trace =
        (X1 * R).trace + (X2 * (1 - R)).trace := by
      rw [t1, eX1, t2, t3, htr, sub_mul k (k * P) R, trace_sub]; ring
    rw [← map_sub, keyC, map_add]
  have hA := re_trace_mul_nonneg hX1nn hR
  have hB := re_trace_mul_nonneg hX2nn hR1
  refine ⟨by linarith, fun hle => ?_⟩
  have h0 : RCLike.re (X1 * R).trace = 0 := by linarith
  -- every eigenvector of `R` with nonzero weight is occupied
  have hocc' : (1 - P) * R = 0 := by
    conv_lhs => rw [herm_eq_sum_eigen hR.1]
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : hR.1.eigenvalues j = 0
    · simp [hj]
    have hq := re_dot_eq_zero_of_re_trace_mul_eq_zero hX1nn hR h0 j hj
    set b := ⇑(hR.1.eigenvectorBasis j)
    have hPc : (1 - P).IsHermitian := isHermitian_one.sub hP
    rw [hX1, ← mulVec_mulVec, ← mulVec_mulVec, dot_herm₃ hPc, hkdot] at hq
    have hw : (1 - P) *ᵥ b = 0 := by
      by_contra hw
      have hPw : P *ᵥ ((1 - P) *ᵥ b) = 0 := by
        rw [mulVec_mulVec, mul_sub, mul_one, hidem, sub_self, zero_mulVec]
      linarith [hvir _ hPw hw]
    rw [mul_smul_comm, mul_vecMulVec₃, hw, zero_vecMulVec, smul_zero]
  have hPR : P * R = R := by
    have := hocc'; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
  have hRP' : R * P = R := by
    have h1 := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hR.1.eq, hP.eq] at h1
  have hR' : P' * R * P' = R := by rw [hPRP, hPR, hRP']
  have hD : (P' - R).PosSemidef := by
    have h1 := hR1.conjTranspose_mul_mul_same P'
    rwa [hP'h.eq, mul_sub, mul_one, sub_mul, hP'2, hR'] at h1
  have htr0 : (P' - R).trace = 0 := by rw [trace_sub, htr, sub_self]
  have := (hD.trace_eq_zero_iff).mp htr0
  exact (sub_eq_zero.mp this).symm

/-! ### Projector onto the span of an orthonormal family -/

/-- `(Σ_s f_s f_s†) v = Σ_s ⟨f_s, v⟩ f_s`. -/
lemma sum_vecMulVec_mulVec' {κ : Type*} [Fintype κ] (f : κ → ι → 𝕜) (v : ι → 𝕜) :
    (∑ s, vecMulVec (f s) (star (f s))) *ᵥ v = ∑ s, (star (f s) ⬝ᵥ v) • f s := by
  rw [Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun s _ => vecMulVec_mulVec₃ _ _ _

omit [Fintype ι] in
lemma orthoProj_isHermitian {κ : Type*} [Fintype κ] (f : κ → ι → 𝕜) :
    (∑ s, vecMulVec (f s) (star (f s))).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [conjTranspose_vecMulVec, star_star]

lemma orthoProj_mulVec_mem {κ : Type*} [Fintype κ] (f : κ → ι → 𝕜) (v : ι → 𝕜) :
    (∑ s, vecMulVec (f s) (star (f s))) *ᵥ v ∈ Submodule.span 𝕜 (Set.range f) := by
  rw [sum_vecMulVec_mulVec']
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))

lemma orthoProj_fix {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ι → 𝕜)
    (hf : ∀ s t, star (f s) ⬝ᵥ f t = if s = t then 1 else 0) {v : ι → 𝕜}
    (hv : v ∈ Submodule.span 𝕜 (Set.range f)) :
    (∑ s, vecMulVec (f s) (star (f s))) *ᵥ v = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    rw [sum_vecMulVec_mulVec']
    simp_rw [hf, ite_smul, one_smul, zero_smul]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy]
  | smul c x _ hx => rw [mulVec_smul, hx]

lemma orthoProj_idem [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ι → 𝕜)
    (hf : ∀ s t, star (f s) ⬝ᵥ f t = if s = t then 1 else 0) :
    (∑ s, vecMulVec (f s) (star (f s))) * (∑ s, vecMulVec (f s) (star (f s))) =
      ∑ s, vecMulVec (f s) (star (f s)) :=
  ext_mulVec₃ fun v => by
    rw [← mulVec_mulVec, orthoProj_fix f hf (orthoProj_mulVec_mem f v)]

lemma one_sub_idem [DecidableEq ι] {X : Matrix ι ι 𝕜} (h : X * X = X) :
    (1 - X) * (1 - X) = 1 - X := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]

/-- A Hermitian idempotent matrix is positive semidefinite. -/
lemma posSemidef_of_herm_idem {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) (hXX : X * X = X) :
    X.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self X
  rwa [hX.eq, hXX] at h

/-- Moving the projector: `tr(Π h Π R) = tr(h R)` when `R` is Hermitian and supported on `ran Π`. -/
lemma trace_proj_sandwich {Pi h R : Matrix ι ι 𝕜} (hPi : Pi.IsHermitian) (hR : R.IsHermitian)
    (hPiR : Pi * R = R) : (Pi * h * Pi * R).trace = (h * R).trace := by
  have hRP : R * Pi = R := by
    have h1 := congrArg conjTranspose hPiR
    rwa [conjTranspose_mul, hR.eq, hPi.eq] at h1
  rw [mul_assoc, mul_assoc, hPiR, trace_mul_comm, mul_assoc, hRP]

end General

/-- **EM-03.1 (the gap hypothesis makes `P` the non-interacting ground state).** If the Hermitian
idempotent `P` commutes with the Hermitian one-body matrix `h` and the occupied orbitals lie at or
below `μ` while the empty ones lie strictly above, then `P` is the unique minimizer of the
one-body energy `Re tr(h R)` over all admissible one-particle density matrices
(`0 ≤ R ≤ 1`) with the same electron number `tr R = tr P`. -/
theorem aufbau_unique_ground_state {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : Matrix ι ι 𝕜) (hP : P.IsHermitian) (hidem : P * P = P)
    (h : Matrix ι ι 𝕜) (hh : h.IsHermitian) (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    P.PosSemidef ∧ (1 - P).PosSemidef ∧
    ∀ R : Matrix ι ι 𝕜, R.PosSemidef → (1 - R).PosSemidef → R.trace = P.trace →
      RCLike.re (h * P).trace ≤ RCLike.re (h * R).trace ∧
      (RCLike.re (h * R).trace ≤ RCLike.re (h * P).trace → R = P) := by
  -- `h` Hermitian is part of the physical setting; the argument does not need it.
  have _ := hh
  refine ⟨posSemidef_of_herm_idem hP hidem, posSemidef_of_herm_idem (isHermitian_one.sub hP)
    (by rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hidem]; abel), ?_⟩
  intro R hR hR1 htr
  have h := aufbau_core hP hidem hcomm μ hocc hvir isHermitian_one (mul_one 1)
    (by rw [one_mul, mul_one]) hR hR1 (one_mul R) (by rw [one_mul, htr])
  simpa only [one_mul] using h

section AE

variable {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
  [DecidableEq A] [DecidableEq E]

/-- The fragment orbitals and the bath orbitals form an orthonormal family. -/
lemma fragBath_orthonormal {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    ∀ s t, star (f s) ⬝ᵥ f t = if s = t then 1 else 0 := by
  intro ev u f s t
  rcases s with a | i <;> rcases t with b | j
  · simp only [f, Sum.elim_inl, Sum.inl.injEq]
    by_cases hab : a = b
    · subst hab; simp [dotProduct, Pi.single_apply]
    · simp [dotProduct, Pi.single_apply, hab, Ne.symm hab]
  · simp [f, u, dotProduct, Pi.single_apply]
  · simp [f, u, dotProduct, Pi.single_apply]
  · simp only [f, u, Sum.elim_inr, Sum.inr.injEq]
    have h := onb_dot₃ (hP.submatrix Sum.inr).eigenvectorBasis i j
    have h2 : star (Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i) : A ⊕ E → 𝕜) ⬝ᵥ
        (Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis j) : A ⊕ E → 𝕜) =
        star ⇑((hP.submatrix Sum.inr).eigenvectorBasis i) ⬝ᵥ
          ⇑((hP.submatrix Sum.inr).eigenvectorBasis j) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [h2, h]
    split_ifs with h3 h4 h4 <;> simp_all [Subtype.ext_iff]

/-- The impurity projector facts, packaged for reuse. -/
lemma impurity_projector_aux0 {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range f)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    PS.IsHermitian ∧ PS * PS = PS ∧ (∀ v, PS *ᵥ v ∈ S) ∧ (∀ v ∈ S, PS *ᵥ v = v) ∧
      PS * P = P - Q ∧ P * PS = P - Q ∧ PS * Q = 0 ∧
      (P - Q).IsHermitian ∧ (P - Q) * (P - Q) = P - Q ∧
      (P - Q).trace = P.trace - (Fintype.card {i : E // ev i = 1} : 𝕜) ∧
      (∀ i, ev i = 1 → ∀ v ∈ S, star (u i) ⬝ᵥ v = 0) := by
  intro ev u f S Q PS
  have hf := fragBath_orthonormal (𝕜 := 𝕜) hP
  obtain ⟨hPQh, hPQ2, -, -, hPQmem, hPQtr⟩ := occupied_space_split P hP hidem
  have hcore := core_orbital_occupied P hP hidem
  have hfix : ∀ v ∈ S, PS *ᵥ v = v := fun v hv => orthoProj_fix f hf hv
  have hPSu : ∀ i : {i : E // ev i = 1}, PS *ᵥ u i = 0 := by
    intro i
    rw [sum_vecMulVec_mulVec']
    refine Finset.sum_eq_zero fun s _ => ?_
    have h0 : star (u i) ⬝ᵥ f s = 0 :=
      (hcore i i.2).2 _ (Submodule.subset_span (Set.mem_range_self s))
    rw [star_dotProduct, h0, star_zero, zero_smul]
  have hPSQ : PS * Q = 0 := by
    change PS * ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i)) = 0
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_vecMulVec₃, hPSu i, zero_vecMulVec]
  have hPSPQ : PS * (P - Q) = P - Q :=
    ext_mulVec₃ fun v => by rw [← mulVec_mulVec, hfix _ (hPQmem v)]
  have hPSP : PS * P = P - Q := by
    have : PS * P = PS * (P - Q) + PS * Q := by rw [← mul_add, sub_add_cancel]
    rw [this, hPSPQ, hPSQ, add_zero]
  have hherm : PS.IsHermitian := orthoProj_isHermitian f
  refine ⟨hherm, orthoProj_idem f hf, orthoProj_mulVec_mem f, hfix, hPSP, ?_, hPSQ, hPQh, hPQ2,
    hPQtr, fun i hi => (hcore i hi).2⟩
  have h1 := congrArg conjTranspose hPSP
  rwa [conjTranspose_mul, hP.eq, hherm.eq, hPQh.eq] at h1

/-- `impurity_projector_aux0` with the objects as variables (for use after `intro`). -/
lemma impurity_projector_aux {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) (u : E → A ⊕ E → 𝕜)
    (hu : u = fun i => (Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i) : A ⊕ E → 𝕜))
    (f : A ⊕ {i : E // (hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
      (hP.submatrix Sum.inr).eigenvalues i ≠ 1} → A ⊕ E → 𝕜)
    (hf : f = Sum.elim (fun a => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // (hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
        (hP.submatrix Sum.inr).eigenvalues i ≠ 1} => u i))
    (Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜)
    (hQ : Q = ∑ i : {i : E // (hP.submatrix Sum.inr).eigenvalues i = 1},
      vecMulVec (u i) (star (u i)))
    (PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hPS : PS = ∑ s, vecMulVec (f s) (star (f s))) :
    PS.IsHermitian ∧ PS * PS = PS ∧ (∀ v, PS *ᵥ v ∈ Submodule.span 𝕜 (Set.range f)) ∧
      (∀ v ∈ Submodule.span 𝕜 (Set.range f), PS *ᵥ v = v) ∧
      PS * P = P - Q ∧ P * PS = P - Q ∧ PS * Q = 0 ∧
      (P - Q).IsHermitian ∧ (P - Q) * (P - Q) = P - Q ∧
      (P - Q).trace = P.trace -
        (Fintype.card {i : E // (hP.submatrix Sum.inr).eigenvalues i = 1} : 𝕜) ∧
      (∀ i, (hP.submatrix Sum.inr).eigenvalues i = 1 →
        ∀ v ∈ Submodule.span 𝕜 (Set.range f), star (u i) ⬝ᵥ v = 0) := by
  subst hu hf hQ hPS
  exact impurity_projector_aux0 hP hidem

end AE

/-- **EM-03.2 (the impurity projector).** `PS = Σ_s s s†` over the fragment orbitals and the bath
orbitals is the orthogonal projector onto the embedding space `S`; it commutes with the density
matrix, cuts out exactly its embedding part, `PS P = P PS = P − Q`, and annihilates the core,
`PS Q = 0`. -/
theorem impurity_projector {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range f)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    PS.IsHermitian ∧ PS * PS = PS ∧ (∀ v, PS *ᵥ v ∈ S) ∧ (∀ v ∈ S, PS *ᵥ v = v) ∧
      PS * P = P - Q ∧ P * PS = P - Q ∧ PS * Q = 0 := by
  intro ev u f S Q PS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    impurity_projector_aux hP hidem u rfl f rfl Q rfl PS rfl
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **EM-03.3 (the embedding Hamiltonian is block diagonal).** If `h` commutes with `P`, the
projected one-body Hamiltonian `h_emb = PS h PS` commutes with the embedding density matrix
`P − Q`: it does not mix the occupied and the empty orbitals of the embedding space. -/
theorem embedding_hamiltonian_commutes {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A]
    [Fintype E] [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜)
    (hP : P.IsHermitian) (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) 𝕜)
    (hcomm : h * P = P * h) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    (PS * h * PS) * (P - Q) = (P - Q) * (PS * h * PS) := by
  intro ev u f Q PS
  obtain ⟨-, h2, -, -, h5, h6, -⟩ := impurity_projector_aux hP hidem u rfl f rfl Q rfl PS rfl
  clear_value PS Q
  have hc : PS * P = P * PS := h5.trans h6.symm
  rw [← h6]
  calc PS * h * PS * (P * PS) = PS * h * (PS * P) * PS := by simp only [mul_assoc]
    _ = PS * h * P * (PS * PS) := by rw [hc]; simp only [mul_assoc]
    _ = PS * (h * P) * PS := by rw [h2]; simp only [mul_assoc]
    _ = (PS * P) * h * PS := by rw [hcomm]; simp only [mul_assoc]
    _ = P * (PS * PS) * h * PS := by rw [hc, h2]
    _ = P * PS * (PS * h * PS) := by simp only [mul_assoc]

/-- **EM-03.4 (the embedded ground state is the embedding part of `P`).** Under the gap
hypotheses, `P − Q` is an admissible density matrix of the embedding problem
(`0 ≤ P − Q ≤ 1`, supported on `S`), and it is the unique minimizer of the embedding energy
`Re tr(h_emb R)`, `h_emb = PS h PS`, over all admissible `R` supported on `S`
(`0 ≤ R ≤ 1`, `PS R = R`) with the embedding electron number `tr R = tr(P − Q)`
(`= tr P − #core`, EM-01.5). -/
theorem embedding_ground_state {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hh : h.IsHermitian)
    (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    (P - Q).PosSemidef ∧ (1 - (P - Q)).PosSemidef ∧ PS * (P - Q) = P - Q ∧
    ∀ R : Matrix (A ⊕ E) (A ⊕ E) 𝕜, R.PosSemidef → (1 - R).PosSemidef → PS * R = R →
      R.trace = (P - Q).trace →
      RCLike.re (PS * h * PS * (P - Q)).trace ≤ RCLike.re (PS * h * PS * R).trace ∧
      (RCLike.re (PS * h * PS * R).trace ≤ RCLike.re (PS * h * PS * (P - Q)).trace →
        R = P - Q) := by
  -- `h` Hermitian is part of the physical setting; the argument does not need it.
  have _ := hh
  intro ev u f Q PS
  obtain ⟨hPSh, hPS2, -, -, h5, h6, -, hPQh, hPQ2, -, -⟩ :=
    impurity_projector_aux hP hidem u rfl f rfl Q rfl PS rfl
  clear_value PS Q
  have hPSPQ : PS * (P - Q) = P - Q := by rw [← h5, ← mul_assoc, hPS2]
  refine ⟨posSemidef_of_herm_idem hPQh hPQ2, posSemidef_of_herm_idem (isHermitian_one.sub hPQh)
    (one_sub_idem hPQ2), hPSPQ, ?_⟩
  intro R hR hR1 hPSR htr
  have hc := aufbau_core hP hidem hcomm μ hocc hvir hPSh hPS2 (h5.trans h6.symm) hR hR1 hPSR
    (by rw [htr, h5])
  rw [h5] at hc
  rw [trace_proj_sandwich hPSh hR.1 hPSR, trace_proj_sandwich hPSh hPQh hPSPQ]
  exact hc

/-- **EM-03.5 (DMET is exact).** Under the gap hypotheses, every ground state of the embedding
problem reproduces the exact mean-field answer: if `R` minimizes the embedding energy among all
admissible embedding density matrices (as in EM-03.4), then adding back the core gives the exact
density matrix, `R + Q = P`; the fragment block of `R` is the exact fragment block `P_AA`; and the
embedding energy plus the core energy is the exact energy, `tr(h_emb R) + tr(h Q) = tr(h P)`. -/
theorem dmet_exact_noninteracting {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hh : h.IsHermitian)
    (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    let adm : Matrix (A ⊕ E) (A ⊕ E) 𝕜 → Prop := fun R =>
      R.PosSemidef ∧ (1 - R).PosSemidef ∧ PS * R = R ∧ R.trace = P.trace -
        (Fintype.card {i : E // ev i = 1} : 𝕜)
    ∀ R, adm R → (∀ R', adm R' →
        RCLike.re (PS * h * PS * R).trace ≤ RCLike.re (PS * h * PS * R').trace) →
      R + Q = P ∧ R.submatrix Sum.inl Sum.inl = P.submatrix Sum.inl Sum.inl ∧
      (PS * h * PS * R).trace + (h * Q).trace = (h * P).trace := by
  intro ev u f Q PS adm R hR hmin
  obtain ⟨hPQpsd, hPQpsd1, hPSPQ, hmain⟩ := embedding_ground_state P hP hidem h hh hcomm μ hocc hvir
  obtain ⟨hPSh, hPS2, -, -, h5, -, -, hPQh, -, htrPQ, -⟩ :=
    impurity_projector_aux hP hidem u rfl f rfl Q rfl PS rfl
  have hPSPQ' : PS * (P - Q) = P - Q := by rw [← h5, ← mul_assoc, hPS2]
  have hQAA : Q.submatrix Sum.inl Sum.inl = 0 := by
    ext a b
    simp [Q, u, vecMulVec, Matrix.sum_apply]
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
  have hRe : R = P - Q :=
    ((hmain R hR1 hR2 hR3 (by rw [hR4, htrPQ])).2 (hmin _ ⟨hPQpsd, hPQpsd1, hPSPQ, htrPQ⟩))
  clear_value PS Q
  subst hRe
  refine ⟨sub_add_cancel P Q, ?_, ?_⟩
  · ext a b
    have h0 : Q (Sum.inl a) (Sum.inl b) = 0 := congrFun (congrFun hQAA a) b
    change P (Sum.inl a) (Sum.inl b) - Q (Sum.inl a) (Sum.inl b) = P (Sum.inl a) (Sum.inl b)
    rw [h0, sub_zero]
  · rw [trace_proj_sandwich hPSh hPQh hPSPQ', mul_sub, trace_sub, sub_add_cancel]

section StateLevel

private lemma trace_submatrix_equiv' {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix κ κ ℂ)
    (e : ι ≃ κ) : (X.submatrix e e).trace = X.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e (fun y => X y y)

private lemma dot_comp_equiv' {M : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin M) (f g : ι → ℂ) :
    star (f ∘ e.symm) ⬝ᵥ (g ∘ e.symm) = star f ⬝ᵥ g := by
  simp only [dotProduct, Pi.star_apply, Function.comp]
  exact Equiv.sum_comp e.symm (fun x => star (f x) * g x)

/-- The expectation value of a second-quantized one-body operator is `tr(h γᵀ)`. -/
lemma inner_oneBody_eq_trace {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) (Φ : Fock M) :
    inner ℂ Φ (toFockCLM (oneBody H) Φ) = (H * (rdm1 Φ)ᵀ).trace := by
  simp only [oneBody, map_sum, map_smul, map_mul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    inner_sum, inner_smul_right, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rfl

/-- The density matrix `(rdm1 Φ)ᵀ` in the ordering `e` is an admissible density matrix. -/
lemma rdm1_reindex_admissible {M n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin M)
    {Φ : Fock M} (hΦ : IsNState n Φ) :
    ((rdm1 Φ)ᵀ.submatrix e e).PosSemidef ∧ (1 - (rdm1 Φ)ᵀ.submatrix e e).PosSemidef ∧
      ((rdm1 Φ)ᵀ.submatrix e e).trace = n := by
  refine ⟨(posSemidef_transpose_iff.mpr (rdm1_posSemidef Φ)).submatrix e, ?_, ?_⟩
  · have h := (posSemidef_transpose_iff.mpr (one_sub_rdm1_posSemidef hΦ.1)).submatrix e
    convert h using 1
    ext x y
    simp [Matrix.one_apply, transpose_apply]
  · rw [trace_submatrix_equiv', trace_transpose, trace_rdm1 hΦ]

/-- **EM-03.6 (Fock-space form: the impurity determinant is the embedded ground state).** Let `Ψ`
be the `N`-electron ground-state determinant of `h` (a normalized `N`-electron state with
idempotent 1-RDM, `P = γᵀ` in the ordering `e`), under the gap hypotheses. Then (EM-01.6) `Ψ` is, up
to a phase, `c†(χ₀) ⋯ c†(χ_{nE−1})` applied to the core determinant, with `χ` orthonormal orbitals of
the embedding space; and the impurity determinant `Φ_imp = c†(χ₀) ⋯ c†(χ_{nE−1}) |vac⟩`

* is a normalized `nE`-electron state whose density matrix is `P − Q` (supported on `S`);
* has the lowest energy `Re ⟨Φ, Ĥ_emb Φ⟩` of the embedding Hamiltonian
  `Ĥ_emb = Σ (PS h PS)_ij c_i† c_j` among all normalized `nE`-electron states `Φ` whose density
  matrix is supported on `S` (all electrons in embedding orbitals);
* and every such `Φ` with this lowest energy has density matrix `P − Q`, hence the exact fragment
  block `P_AA`. -/
theorem impurity_determinant_ground_state {M N : ℕ} {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (e : A ⊕ E ≃ Fin M) {Ψ : Fock M} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ) (P : Matrix (A ⊕ E) (A ⊕ E) ℂ) (hP : P.IsHermitian)
    (hγ : (rdm1 Ψ)ᵀ.submatrix e e = P) (h : Matrix (A ⊕ E) (A ⊕ E) ℂ) (hh : h.IsHermitian)
    (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → ℂ := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → ℂ :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let S : Submodule ℂ (A ⊕ E → ℂ) := Submodule.span ℂ (Set.range f)
    let Q : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ s, vecMulVec (f s) (star (f s))
    let γ : Fock M → Matrix (A ⊕ E) (A ⊕ E) ℂ := fun Φ => (rdm1 Φ)ᵀ.submatrix e e
    let energy : Fock M → ℝ := fun Φ =>
      (inner ℂ Φ (toFockCLM (oneBody ((PS * h * PS).submatrix e.symm e.symm)) Φ)).re
    ∃ (nE nC : ℕ) (hN : nE + nC = N) (σ : Fin nC ≃ {i : E // ev i = 1})
      (χ : Fin nE → A ⊕ E → ℂ) (c : ℂ),
      (∀ a b, star (χ a) ⬝ᵥ χ b = if a = b then 1 else 0) ∧ (∀ a, χ a ∈ S) ∧ ‖c‖ = 1 ∧
      Ψ = c • WithLp.toLp 2 (strV (Fin.append (fun a => χ a ∘ e.symm)
        (fun k => u (σ k) ∘ e.symm) ∘ Fin.cast hN.symm)) ∧
      IsNState nE (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) ∧
      γ (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) = P - Q ∧
      PS * γ (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) =
        γ (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) ∧
      ∀ Φ : Fock M, IsNState nE Φ → PS * γ Φ = γ Φ →
        energy (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) ≤ energy Φ ∧
        (energy Φ ≤ energy (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) →
          γ Φ = P - Q ∧ (γ Φ).submatrix Sum.inl Sum.inl = P.submatrix Sum.inl Sum.inl) := by
  intro ev u f S Q PS γ energy
  have hidem : P * P = P := by
    rw [← hγ, submatrix_mul_equiv, ← transpose_mul, hIdem]
  obtain ⟨-, -, -, hmain⟩ := embedding_ground_state P hP hidem h hh hcomm μ hocc hvir
  obtain ⟨hPSh, hPS2, -, -, h5, -, -, hPQh, hPQ2, htrPQ, horth⟩ :=
    impurity_projector_aux hP hidem u rfl f rfl Q rfl PS rfl
  have hQAA : Q.submatrix Sum.inl Sum.inl = 0 := by
    ext a b
    simp [Q, u, vecMulVec, Matrix.sum_apply]
  have hmain' : ∀ R : Matrix (A ⊕ E) (A ⊕ E) ℂ, R.PosSemidef → (1 - R).PosSemidef →
      PS * R = R → R.trace = (P - Q).trace →
      RCLike.re (PS * h * PS * (P - Q)).trace ≤ RCLike.re (PS * h * PS * R).trace ∧
      (RCLike.re (PS * h * PS * R).trace ≤ RCLike.re (PS * h * PS * (P - Q)).trace →
        R = P - Q) := hmain
  clear hmain
  obtain ⟨nE, nC, hN, σ, χ, c, hχo, hχS, hPχ, -, hc, hΨeq⟩ :=
    slater_factorizes_embedding_core e hΨ hIdem P hP hγ
  refine ⟨nE, nC, hN, σ, χ, c, hχo, hχS, hc, hΨeq, ?_⟩
  set Φ : Fin nE → Fin M → ℂ := fun a => χ a ∘ e.symm with hΦ
  have hΦo : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0 := fun a b => by
    rw [hΦ, dot_comp_equiv', hχo]
  obtain ⟨hNs, hrdm, -, -⟩ := Coelestis.ManyBody.rdm1_idempotent_of_slater (Ψ :=
    WithLp.toLp 2 (strV Φ)) Φ hΦo 1 (by simp) (one_smul ℂ _).symm
  -- the impurity density matrix is `Σ χ χ† = P − Q`
  set X : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ a, vecMulVec (χ a) (star (χ a)) with hX
  have hγX : γ (WithLp.toLp 2 (strV Φ)) = X := by
    change (rdm1 (WithLp.toLp 2 (strV Φ)))ᵀ.submatrix e e = X
    rw [hrdm]
    ext x y
    simp [orbProj, hX, Φ, Matrix.sum_apply, vecMulVec_apply]
  have hXh : X.IsHermitian := orthoProj_isHermitian χ
  have hXX : X * X = X := orthoProj_idem χ hχo
  have hQχ : ∀ a, Q *ᵥ χ a = 0 := by
    intro a
    change (∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))) *ᵥ χ a = 0
    rw [sum_vecMulVec_mulVec']
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [horth i i.2 _ (hχS a), zero_smul]
  clear_value PS Q
  have hPQX : (P - Q) * X = X := by
    rw [hX, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_vecMulVec₃, sub_mulVec, hPχ, hQχ, sub_zero]
  have hXPQ : X * (P - Q) = X := by
    have h1 := congrArg conjTranspose hPQX
    rwa [conjTranspose_mul, hPQh.eq, hXh.eq] at h1
  have hD : (P - Q - X).PosSemidef := by
    have h1 := (posSemidef_of_herm_idem (isHermitian_one.sub hXh) (one_sub_idem hXX)).conjTranspose_mul_mul_same (P - Q)
    have e : (P - Q) * (1 - X) * (P - Q) = P - Q - X := by
      rw [mul_sub (P - Q) 1 X, mul_one, hPQX, sub_mul, hPQ2, hXPQ]
    rwa [hPQh.eq, e] at h1
  have htrP : P.trace = N := by
    rw [← hγ, trace_submatrix_equiv', trace_transpose, trace_rdm1 hΨ]
  have hcard : Fintype.card {i : E // ev i = 1} = nC := by
    rw [← Fintype.card_congr σ, Fintype.card_fin]
  have htrX : X.trace = nE := by
    rw [hX, trace_sum]
    simp_rw [trace_vecMulVec, dotProduct_comm _ (star _), hχo]
    simp
  have hXeq : X = P - Q := by
    have h0 : (P - Q - X).trace = 0 := by
      rw [trace_sub, htrPQ, htrP, hcard, htrX, ← hN]; push_cast; ring
    exact (sub_eq_zero.mp ((hD.trace_eq_zero_iff).mp h0)).symm
  have hPSPQ : PS * (P - Q) = P - Q := by rw [← h5, ← mul_assoc, hPS2]
  have henergy : ∀ Ψ' : Fock M, energy Ψ' = RCLike.re ((PS * h * PS) * γ Ψ').trace := by
    intro Ψ'
    change (inner ℂ Ψ' (toFockCLM (oneBody ((PS * h * PS).submatrix e.symm e.symm)) Ψ')).re = _
    rw [inner_oneBody_eq_trace, RCLike.re_to_complex]
    congr 1
    rw [← trace_submatrix_equiv' _ e, ← submatrix_mul_equiv _ _ (⇑e) e (⇑e),
      submatrix_submatrix]
    simp only [Equiv.symm_comp_self, submatrix_id_id]
    rfl
  refine ⟨hNs, by rw [hγX, hXeq], by rw [hγX, hXeq, hPSPQ], ?_⟩
  intro Ψ' hΨ' hPSΨ'
  obtain ⟨hR1, hR2, hR3⟩ := rdm1_reindex_admissible e hΨ'
  have hR4 : (γ Ψ').trace = (P - Q).trace := by
    change ((rdm1 Ψ')ᵀ.submatrix e e).trace = _
    rw [hR3, htrPQ, htrP, hcard, ← hN]; push_cast; ring
  have hm := hmain' (γ Ψ') hR1 hR2 hPSΨ' hR4
  rw [henergy, henergy, hγX, hXeq]
  refine ⟨hm.1, fun hle => ?_⟩
  have hR : γ Ψ' = P - Q := hm.2 hle
  refine ⟨hR, ?_⟩
  rw [hR]
  ext a b
  have h0 : Q (Sum.inl a) (Sum.inl b) = 0 := congrFun (congrFun hQAA a) b
  change P (Sum.inl a) (Sum.inl b) - Q (Sum.inl a) (Sum.inl b) = P (Sum.inl a) (Sum.inl b)
  rw [h0, sub_zero]

end StateLevel

end Coelestis.Embedding
