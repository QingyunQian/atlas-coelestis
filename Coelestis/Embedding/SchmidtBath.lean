import Coelestis.Embedding.BathDimension
import Coelestis.ManyBody.SlaterIdempotent

/-!
# EM-01 · Schmidt bath from a mean-field one-particle density matrix (proof)

Proofs of the statements in `CoelestisStatements/Embedding/SchmidtBath.lean`, under the same names:
the DMET (Knizia & Chan 2012) classification of environment orbitals for an idempotent density
matrix `P` on fragment `A` and environment `E`, the invariance and dimension bound of the embedding
space, the splitting of the occupied space into embedding part and core, and the factorization of
the Slater determinant.

**Proof sketch.**

1. *Key identity.* The `EE` block of `P² = P` gives `P_EE − P_EE² = P_EA P_AE` with
   `P_EA = P_AE†`. For a normalized eigenvector `u` of `P_EE` with eigenvalue `λ` this reads
   `λ − λ² = ‖P_AE u‖²`. Hence `0 ≤ λ ≤ 1` (EM-01.1), and for `λ ∈ {0, 1}` the vector `P_AE u`
   vanishes, so `u` (padded by zeros on `A`) is an eigenvector of `P` with eigenvalue `λ`
   (EM-01.2, EM-01.3).
2. *Embedding space.* A vector lies in `S = span(fragment, bath)` iff it has no component along
   the core and virtual environment eigenvectors (expansion in the orthonormal eigenbasis of
   `P_EE`). Those eigenvectors are eigenvectors of the Hermitian `P`, so `P` preserves `S`; `S` is
   spanned by `|A| + #bath ≤ 2|A|` vectors by EM-02 (EM-01.4).
3. *Splitting.* With `Q = Σ_core u u†`: `PQ = Q` (core occupied), `QP = (PQ)† = Q`, `Q² = Q`
   (orthonormality), so `P − Q` is a Hermitian projector with `(P − Q) Q = 0`; its range has no
   component along core or virtual orbitals, so it lies in `S`; `tr Q = #core` (EM-01.5).
4. *Determinant.* By MB-07.2, `Ψ = c · strV Φ` with `γᵀ = Σ φ φ†`. Diagonalize the
   projector `P − Q`: its eigenvectors `χ` with eigenvalue `1` are orthonormal, lie in `S`, are
   occupied, and are orthogonal to the core. The family `χ ++ core` is orthonormal with the same
   projector `P`; its size is `tr P = N`, and `#χ ≤ dim S ≤ 2|A|` by linear independence. Two
   orthonormal families with the same projector have determinants differing by a phase: their
   overlap matrix `G` is unitary, `⟨strV Ξ, strV Φ⟩ = det G` (`QM.ManyBody.strV_overlap`) has
   modulus 1, and equality in Cauchy–Schwarz gives `strV Φ = r · strV Ξ`.

Catalogue id EM-01 (propositions EM-01.1 to EM-01.6).
-/

namespace Coelestis.Embedding

open Matrix QM.ManyBody
open scoped ComplexOrder

section MatrixLevel

variable {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]

/-- Two matrices with the same action on every vector are equal. -/
private lemma ext_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι 𝕜}
    (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y :=
  Matrix.toLin'.injective (LinearMap.ext h)

/-- Orthonormality of an orthonormal basis of `EuclideanSpace`, as coefficient vectors. -/
private lemma onb_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (i j : ι) :
    star ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

/-- Expansion of a coefficient vector in an orthonormal basis. -/
private lemma onb_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (v : ι → 𝕜) :
    v = ∑ j, (star ⇑(b j) ⬝ᵥ v) • ⇑(b j) := by
  have h := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v))
  rw [WithLp.ofLp_sum] at h
  calc v = _ := h.symm
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The adjoint relation for a Hermitian matrix. -/
private lemma dot_herm {ι : Type*} [Fintype ι] {X : Matrix ι ι 𝕜} (hX : X.IsHermitian)
    (w v : ι → 𝕜) : star w ⬝ᵥ (X *ᵥ v) = star (X *ᵥ w) ⬝ᵥ v := by
  rw [star_mulVec, hX.eq, dotProduct_mulVec]

/-- The action of `P` on an environment vector, block by block. -/
private lemma mulVec_env (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (w : E → 𝕜) :
    P *ᵥ (Sum.elim 0 w : A ⊕ E → 𝕜) =
      Sum.elim (P.submatrix Sum.inl Sum.inr *ᵥ w) (P.submatrix Sum.inr Sum.inr *ᵥ w) := by
  ext x
  rcases x with a | i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

private lemma dot_env (w w' : E → 𝕜) :
    star (Sum.elim 0 w : A ⊕ E → 𝕜) ⬝ᵥ (Sum.elim 0 w' : A ⊕ E → 𝕜) = star w ⬝ᵥ w' := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- **Key identity.** For an eigenvector `u` of `P_EE` with eigenvalue `λ`,
`λ - λ² = ‖P_AE u‖²`. -/
private lemma key_identity [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (i : E) :
    (((hP.submatrix Sum.inr).eigenvalues i - (hP.submatrix Sum.inr).eigenvalues i *
        (hP.submatrix Sum.inr).eigenvalues i : ℝ) : 𝕜) =
      star (P.submatrix Sum.inl Sum.inr *ᵥ ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)) ⬝ᵥ
        (P.submatrix Sum.inl Sum.inr *ᵥ ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)) := by
  set H := hP.submatrix Sum.inr
  set w := ⇑(H.eigenvectorBasis i)
  set ev := H.eigenvalues i
  have hblock : P.submatrix Sum.inr Sum.inr - P.submatrix Sum.inr Sum.inr *
      P.submatrix Sum.inr Sum.inr = P.submatrix Sum.inr Sum.inl * P.submatrix Sum.inl Sum.inr := by
    refine Matrix.ext fun i j => ?_
    have h := congrArg (fun Q => Q (Sum.inr i) (Sum.inr j)) hidem
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [submatrix_apply]
    rw [← h]
    ring
  have hEA : P.submatrix Sum.inr Sum.inl = (P.submatrix Sum.inl Sum.inr)ᴴ := by
    rw [conjTranspose_submatrix, hP.eq]
  have hev : P.submatrix Sum.inr Sum.inr *ᵥ w = (ev : 𝕜) • w := by
    rw [H.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hnorm : star w ⬝ᵥ w = 1 := by rw [onb_dot]; simp
  have h1 : star w ⬝ᵥ ((P.submatrix Sum.inr Sum.inr - P.submatrix Sum.inr Sum.inr *
      P.submatrix Sum.inr Sum.inr) *ᵥ w) = ((ev - ev * ev : ℝ) : 𝕜) := by
    rw [sub_mulVec, ← mulVec_mulVec, hev, mulVec_smul, hev, smul_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hnorm]
    simp
  rw [← h1, hblock, ← mulVec_mulVec, hEA, dotProduct_mulVec, ← star_mulVec]

variable [DecidableEq A] [DecidableEq E]

/-- An environment eigenvector of `P_EE`, placed in the full orbital space. -/
private noncomputable def envVec {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) (i : E) :
    A ⊕ E → 𝕜 :=
  Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)

/-- The embedding space: fragment orbitals and bath orbitals. -/
private noncomputable def embSpace {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) :
    Submodule 𝕜 (A ⊕ E → 𝕜) :=
  Submodule.span 𝕜 (Set.range (Sum.elim
    (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
    (fun i : {i : E // (hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
      (hP.submatrix Sum.inr).eigenvalues i ≠ 1} => envVec hP i)))

omit [DecidableEq A] in
private lemma envVec_dot {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) (i j : E) :
    star (envVec hP i) ⬝ᵥ envVec hP j = if i = j then 1 else 0 := by
  rw [envVec, envVec, dot_env, onb_dot]

end MatrixLevel

theorem env_eigenvalue_mem_Icc {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (i : E) :
    0 ≤ (hP.submatrix Sum.inr).eigenvalues i ∧ (hP.submatrix Sum.inr).eigenvalues i ≤ 1 := by
  have h := key_identity P hP hidem i
  have hnn := dotProduct_star_self_nonneg
    (P.submatrix Sum.inl Sum.inr *ᵥ ⇑((hP.submatrix Sum.inr).eigenvectorBasis i))
  rw [← h, RCLike.ofReal_nonneg] at hnn
  constructor <;> nlinarith

section MatrixLevel

variable {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

omit [DecidableEq A] in
/-- An environment eigenvector with eigenvalue `0` or `1` is an eigenvector of `P`. -/
private lemma mulVec_envVec_of_01 {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) {i : E} (hi : ¬((hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
      (hP.submatrix Sum.inr).eigenvalues i ≠ 1)) :
    P *ᵥ envVec hP i = ((hP.submatrix Sum.inr).eigenvalues i : 𝕜) • envVec hP i := by
  have h := key_identity P hP hidem i
  have h0 : (hP.submatrix Sum.inr).eigenvalues i - (hP.submatrix Sum.inr).eigenvalues i *
      (hP.submatrix Sum.inr).eigenvalues i = 0 := by
    rcases not_and_or.mp hi with h | h <;> rw [not_not.mp h] <;> norm_num
  rw [h0, RCLike.ofReal_zero, eq_comm, dotProduct_star_self_eq_zero] at h
  rw [envVec, mulVec_env, h, (hP.submatrix Sum.inr).mulVec_eigenvectorBasis i]
  ext x
  rcases x with a | k
  · simp
  · simp only [Sum.elim_inr, Pi.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]

/-- Membership in the embedding space: no component along core or virtual orbitals. -/
private lemma mem_embSpace_iff {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (v : A ⊕ E → 𝕜) :
    v ∈ embSpace hP ↔ ∀ i, ¬((hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
      (hP.submatrix Sum.inr).eigenvalues i ≠ 1) → star (envVec hP i) ⬝ᵥ v = 0 := by
  set ev := (hP.submatrix Sum.inr).eigenvalues
  set b := (hP.submatrix Sum.inr).eigenvectorBasis
  constructor
  · intro hv i hi
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rcases y with a | ⟨j, hj⟩
      · simp [envVec, dotProduct, Fintype.sum_sum_type]
      · simp only [Sum.elim_inr]
        rw [envVec_dot]
        split_ifs with hij
        · subst hij; exact absurd hj hi
        · rfl
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  · intro h
    have hexp := onb_expand b (fun k => v (Sum.inr k))
    have hv : v = ∑ a, v (Sum.inl a) • (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜) +
        ∑ j, (star (envVec hP j) ⬝ᵥ v) • envVec hP j := by
      ext x
      rcases x with a | k
      · simp [envVec, Finset.sum_apply, Pi.single_apply]
      · have hk := congrFun hexp k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero (fun a _ => by simp), zero_add]
        convert hk using 2 with j
        simp [envVec, dotProduct, Fintype.sum_sum_type, b]
    rw [hv]
    refine add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inl a, rfl⟩)) (Submodule.sum_mem _ fun j _ => ?_)
    by_cases hj : ev j ≠ 0 ∧ ev j ≠ 1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩)
    · rw [h j hj, zero_smul]
      exact zero_mem _

end MatrixLevel

theorem core_orbital_occupied {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    ∀ i, ev i = 1 → P *ᵥ u i = u i ∧ ∀ v ∈ S, star (u i) ⬝ᵥ v = 0 := by
  intro ev u S i hi
  have hnb : ¬(ev i ≠ 0 ∧ ev i ≠ 1) := fun h => h.2 hi
  refine ⟨?_, fun v hv => (mem_embSpace_iff hP v).1 hv i hnb⟩
  have h := mulVec_envVec_of_01 hP hidem hnb
  change (hP.submatrix Sum.inr).eigenvalues i = 1 at hi
  rw [hi, RCLike.ofReal_one, one_smul] at h
  exact h


theorem virtual_orbital_empty {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    ∀ i, ev i = 0 → P *ᵥ u i = 0 ∧ ∀ v ∈ S, star (u i) ⬝ᵥ v = 0 := by
  intro ev u S i hi
  have hnb : ¬(ev i ≠ 0 ∧ ev i ≠ 1) := fun h => h.1 hi
  refine ⟨?_, fun v hv => (mem_embSpace_iff hP v).1 hv i hnb⟩
  have h := mulVec_envVec_of_01 hP hidem hnb
  change (hP.submatrix Sum.inr).eigenvalues i = 0 at hi
  rw [hi, RCLike.ofReal_zero, zero_smul] at h
  exact h

section MatrixLevel

variable {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

/-- `P` preserves the embedding space. -/
private lemma mulVec_mem_embSpace {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) {v : A ⊕ E → 𝕜} (hv : v ∈ embSpace hP) : P *ᵥ v ∈ embSpace hP := by
  rw [mem_embSpace_iff] at hv ⊢
  intro i hi
  rw [dot_herm hP, mulVec_envVec_of_01 hP hidem hi, star_smul, smul_dotProduct, hv i hi,
    smul_zero]

end MatrixLevel

theorem embedding_space_invariant {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    (∀ v ∈ S, P *ᵥ v ∈ S) ∧ Module.finrank 𝕜 S ≤ 2 * Fintype.card A := by
  intro ev u S
  refine ⟨fun v hv => mulVec_mem_embSpace hP hidem hv, ?_⟩
  have hbath := bath_dimension_le_fragment P hP hidem
  rw [Nat.card_eq_fintype_card] at hbath
  calc Module.finrank 𝕜 S ≤ Fintype.card (A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1}) :=
        finrank_range_le_card _
    _ = Fintype.card A + Fintype.card {i : E // ev i ≠ 0 ∧ ev i ≠ 1} := Fintype.card_sum
    _ ≤ 2 * Fintype.card A := by
        have : Fintype.card {i : E // ev i ≠ 0 ∧ ev i ≠ 1} ≤ Fintype.card A := by
          convert hbath
        omega

section MatrixLevel

variable {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

/-- The projector onto the core orbitals. -/
private noncomputable def coreProj {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) :
    Matrix (A ⊕ E) (A ⊕ E) 𝕜 :=
  ∑ i : {i : E // (hP.submatrix Sum.inr).eigenvalues i = 1},
    vecMulVec (envVec hP i) (star (envVec hP i))

omit [DecidableEq A] in
private lemma coreProj_mulVec {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (v : A ⊕ E → 𝕜) :
    coreProj hP *ᵥ v = ∑ i : {i : E // (hP.submatrix Sum.inr).eigenvalues i = 1},
      (star (envVec hP i) ⬝ᵥ v) • envVec hP i := by
  rw [coreProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x
  simp [vecMulVec_mulVec, mul_comm]

omit [DecidableEq A] in
private lemma dot_coreProj {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) (j : E)
    (v : A ⊕ E → 𝕜) :
    star (envVec hP j) ⬝ᵥ (coreProj hP *ᵥ v) =
      if (hP.submatrix Sum.inr).eigenvalues j = 1 then star (envVec hP j) ⬝ᵥ v else 0 := by
  rw [coreProj_mulVec, dotProduct_sum]
  simp_rw [dotProduct_smul, envVec_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => (hP.submatrix Sum.inr).eigenvalues i = 1)
    (by simp) (fun i => if j = i then star (envVec hP i) ⬝ᵥ v else 0), Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype A] [DecidableEq A] in
private lemma coreProj_isHermitian {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) :
    (coreProj hP).IsHermitian := by
  rw [IsHermitian, coreProj, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_vecMulVec, star_star]

private lemma mul_coreProj {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) : P * coreProj hP = coreProj hP := by
  refine ext_mulVec fun v => ?_
  rw [← mulVec_mulVec, coreProj_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, mulVec_envVec_of_01 hP hidem (fun h => h.2 i.2), i.2, RCLike.ofReal_one,
    one_smul]

private lemma coreProj_mul {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) : coreProj hP * P = coreProj hP := by
  have h := congrArg conjTranspose (mul_coreProj hP hidem)
  rwa [conjTranspose_mul, (coreProj_isHermitian hP).eq, hP.eq] at h

private lemma coreProj_idem {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) :
    coreProj hP * coreProj hP = coreProj hP := by
  refine ext_mulVec fun v => ?_
  rw [← mulVec_mulVec, coreProj_mulVec hP (coreProj hP *ᵥ v)]
  conv_rhs => rw [coreProj_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_coreProj]
  simp [i.2]

omit [DecidableEq A] in
private lemma coreProj_trace {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian) :
    (coreProj hP).trace =
      (Fintype.card {i : E // (hP.submatrix Sum.inr).eigenvalues i = 1} : 𝕜) := by
  rw [coreProj, trace_sum]
  simp_rw [trace_vecMulVec, dotProduct_comm _ (star _), envVec_dot]
  simp

private lemma sub_coreProj_mulVec_mem {P : Matrix (A ⊕ E) (A ⊕ E) 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) (v : A ⊕ E → 𝕜) : (P - coreProj hP) *ᵥ v ∈ embSpace hP := by
  rw [mem_embSpace_iff]
  intro j hj
  rw [sub_mulVec, dotProduct_sub, dot_herm hP, mulVec_envVec_of_01 hP hidem hj, star_smul,
    smul_dotProduct, dot_coreProj, RCLike.star_def, RCLike.conj_ofReal]
  rcases not_and_or.mp hj with h | h
  · have h0 := not_not.mp h
    simp [h0]
  · have h1 := not_not.mp h
    simp [h1]

end MatrixLevel

theorem occupied_space_split {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    (P - Q).IsHermitian ∧ (P - Q) * (P - Q) = P - Q ∧ Q * Q = Q ∧ (P - Q) * Q = 0 ∧
      (∀ v, (P - Q) *ᵥ v ∈ S) ∧
      (P - Q).trace = P.trace - (Fintype.card {i : E // ev i = 1} : 𝕜) := by
  intro ev u S Q
  change (P - coreProj hP).IsHermitian ∧ (P - coreProj hP) * (P - coreProj hP) = P - coreProj hP ∧
    coreProj hP * coreProj hP = coreProj hP ∧ (P - coreProj hP) * coreProj hP = 0 ∧
    (∀ v, (P - coreProj hP) *ᵥ v ∈ embSpace hP) ∧
    (P - coreProj hP).trace = P.trace -
      (Fintype.card {i : E // (hP.submatrix Sum.inr).eigenvalues i = 1} : 𝕜)
  refine ⟨hP.sub (coreProj_isHermitian hP), ?_, coreProj_idem hP, ?_,
    sub_coreProj_mulVec_mem hP hidem, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, hidem, mul_coreProj hP hidem, coreProj_mul hP hidem,
      coreProj_idem hP]
    abel
  · rw [sub_mul, mul_coreProj hP hidem, coreProj_idem hP, sub_self]
  · rw [trace_sub, coreProj_trace]

section MatrixLevel

variable {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

/-- `(Σ_j f_j f_j†) v = Σ_j ⟨f_j, v⟩ f_j`. -/
private lemma sum_vecMulVec_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι → 𝕜)
    (v : ι → 𝕜) :
    (∑ j, vecMulVec (f j) (star (f j))) *ᵥ v = ∑ j, (star (f j) ⬝ᵥ v) • f j := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x
  simp [vecMulVec_mulVec, mul_comm]

/-- A Hermitian idempotent matrix is the sum of `b b†` over its eigenvectors of eigenvalue `1`,
and its eigenvalues are `0` or `1`. -/
private lemma herm_idem_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι 𝕜}
    (hX : X.IsHermitian) (hXX : X * X = X) :
    (∀ j, hX.eigenvalues j = 0 ∨ hX.eigenvalues j = 1) ∧
    X = ∑ j : {j // hX.eigenvalues j = 1},
      vecMulVec ⇑(hX.eigenvectorBasis j) (star ⇑(hX.eigenvectorBasis j)) := by
  set b := hX.eigenvectorBasis
  set μ := hX.eigenvalues
  have hb : ∀ j, X *ᵥ ⇑(b j) = (μ j : 𝕜) • ⇑(b j) := fun j => by
    rw [hX.mulVec_eigenvectorBasis j, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hμ : ∀ j, μ j = 0 ∨ μ j = 1 := by
    intro j
    have h1 : X *ᵥ (X *ᵥ ⇑(b j)) = X *ᵥ ⇑(b j) := by rw [mulVec_mulVec, hXX]
    rw [hb, mulVec_smul, hb, smul_smul] at h1
    have h2 := congrArg (fun x => star ⇑(b j) ⬝ᵥ x) h1
    simp only [dotProduct_smul, onb_dot, ite_true, smul_eq_mul, mul_one] at h2
    have h3 : μ j * μ j = μ j := by exact_mod_cast h2
    rcases mul_eq_zero.mp (show μ j * (μ j - 1) = 0 by linear_combination h3) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨hμ, ext_mulVec fun v => ?_⟩
  rw [sum_vecMulVec_mulVec]
  conv_lhs => rw [onb_expand b v, mulVec_sum]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => μ j = 1) (by simp)
    (fun j => (star ⇑(b j) ⬝ᵥ v) • ⇑(b j)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, hb, smul_comm]
  rcases hμ j with h | h <;> simp [h]

end MatrixLevel

section StateLevel

/-- Two orthonormal families with the same projector give the same determinant up to a phase. -/
private lemma strV_eq_smul_of_orbProj_eq {M N : ℕ} {Φ Ξ : Fin N → Fin M → ℂ}
    (hΦ : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0)
    (hΞ : ∀ a b, star (Ξ a) ⬝ᵥ Ξ b = if a = b then 1 else 0)
    (h : orbProj Φ = orbProj Ξ) : ∃ r : ℂ, ‖r‖ = 1 ∧ strV Φ = r • strV Ξ := by
  set G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b => star (Ξ a) ⬝ᵥ Φ b
  have hG : G ∈ unitaryGroup (Fin N) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext a b
    have hb : ∑ k, (star (Ξ k) ⬝ᵥ Φ b) • Ξ k = Φ b := by
      rw [← orbProj_mulVec, ← h, orbProj_mulVec]
      simp_rw [hΦ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Matrix.mul_apply, Matrix.one_apply, ← hΦ a b, ← hb, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G, dotProduct_smul, smul_eq_mul, star_apply, of_apply]
    rw [star_dotProduct, star_star, mul_comm]
  have hdet : ‖G.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hG)
  have hnorm : ∀ {Θ : Fin N → Fin M → ℂ}, (∀ a b, star (Θ a) ⬝ᵥ Θ b = if a = b then 1 else 0) →
      ‖(WithLp.toLp 2 (strV Θ) : Fock M)‖ = 1 := fun {Θ} hΘ => by
    have := (Coelestis.ManyBody.rdm1_idempotent_of_slater (Ψ := (1 : ℂ) • WithLp.toLp 2 (strV Θ))
      Θ hΘ 1 (by simp) rfl).1.1
    rwa [one_smul] at this
  set x : Fock M := WithLp.toLp 2 (strV Ξ)
  set y : Fock M := WithLp.toLp 2 (strV Φ)
  have hx : ‖x‖ = 1 := hnorm hΞ
  have hy : ‖y‖ = 1 := hnorm hΦ
  have hinner : inner ℂ x y = G.det := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact strV_overlap Ξ Φ
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy; exact zero_ne_one hy
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hx0 hy0).mp (by rw [hinner, hdet, hx, hy, one_mul])
  refine ⟨r, ?_, ?_⟩
  · have := congrArg norm hr
    rwa [norm_smul, hx, hy, mul_one, eq_comm] at this
  · have := congrArg WithLp.ofLp hr
    simpa [x, y] using this

private lemma dot_comp_equiv {M : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin M) (f g : ι → ℂ) :
    star (f ∘ e.symm) ⬝ᵥ (g ∘ e.symm) = star f ⬝ᵥ g := by
  simp only [dotProduct, Pi.star_apply, Function.comp]
  exact Equiv.sum_comp e.symm (fun x => star (f x) * g x)

theorem slater_factorizes_embedding_core {M N : ℕ} {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (e : A ⊕ E ≃ Fin M) {Ψ : Fock M} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ) (P : Matrix (A ⊕ E) (A ⊕ E) ℂ) (hP : P.IsHermitian)
    (hγ : (rdm1 Ψ)ᵀ.submatrix e e = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → ℂ := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule ℂ (A ⊕ E → ℂ) := Submodule.span ℂ (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → ℂ))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    ∃ (nE nC : ℕ) (hN : nE + nC = N) (σ : Fin nC ≃ {i : E // ev i = 1})
      (χ : Fin nE → A ⊕ E → ℂ) (c : ℂ),
      (∀ a b, star (χ a) ⬝ᵥ χ b = if a = b then 1 else 0) ∧ (∀ a, χ a ∈ S) ∧
      (∀ a, P *ᵥ χ a = χ a) ∧ nE ≤ 2 * Fintype.card A ∧ ‖c‖ = 1 ∧
      Ψ = c • WithLp.toLp 2 (strV (Fin.append (fun a => χ a ∘ e.symm)
        (fun k => u (σ k) ∘ e.symm) ∘ Fin.cast hN.symm)) := by
  intro ev u S
  have hu : ∀ i, u i = envVec hP i := fun i => rfl
  -- `P` is an orthogonal projector
  have hidem : P * P = P := by
    rw [← hγ, submatrix_mul_equiv _ _ _ e, ← transpose_mul, hIdem]
  -- split off the core: `P = Pe + Q`
  set Q := coreProj hP with hQdef
  set Pe := P - Q with hPedef
  have hPe : Pe.IsHermitian := hP.sub (coreProj_isHermitian hP)
  have hPeIdem : Pe * Pe = Pe := by
    rw [hPedef, sub_mul, mul_sub, mul_sub, hidem, mul_coreProj hP hidem, coreProj_mul hP hidem,
      coreProj_idem hP]
    abel
  have hQPe : Q * Pe = 0 := by rw [hPedef, mul_sub, coreProj_mul hP hidem, coreProj_idem, sub_self]
  obtain ⟨-, hPeSum⟩ := herm_idem_spectral hPe hPeIdem
  -- the occupied orbitals of the embedding space
  set J := {j // hPe.eigenvalues j = 1}
  set C := {i : E // ev i = 1}
  let τ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let σ : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let χ : Fin (Fintype.card J) → A ⊕ E → ℂ := fun a => ⇑(hPe.eigenvectorBasis (τ a))
  have hwPe : ∀ a, Pe *ᵥ χ a = χ a := fun a => by
    simp only [χ]
    rw [hPe.mulVec_eigenvectorBasis, (τ a).2]
    simp
  have hχS : ∀ a, χ a ∈ embSpace hP := fun a => by
    rw [← hwPe]; exact sub_coreProj_mulVec_mem hP hidem _
  have hχP : ∀ a, P *ᵥ χ a = χ a := fun a => by
    have hQχ : Q *ᵥ χ a = 0 := by rw [← hwPe, mulVec_mulVec, hQPe, zero_mulVec]
    have hP' : P = Pe + Q := by rw [hPedef, sub_add_cancel]
    rw [hP', add_mulVec, hwPe, hQχ, add_zero]
  have hχorth : ∀ a b, star (χ a) ⬝ᵥ χ b = if a = b then 1 else 0 := fun a b => by
    simp only [χ]
    rw [onb_dot]
    by_cases hab : a = b
    · simp [hab]
    · have h' : ¬((τ a).1 = (τ b).1) := fun h => hab (τ.injective (Subtype.ext h))
      simp [hab, h']
  -- electron count
  have htrP : P.trace = N := by
    rw [← hγ, ← trace_rdm1 hΨ, ← trace_transpose (rdm1 Ψ)]
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp e (fun y => (rdm1 Ψ)ᵀ y y)
  have htrPe : Pe.trace = Fintype.card J := by
    rw [show Pe.trace = _ from congrArg trace hPeSum, trace_sum]
    simp_rw [trace_vecMulVec, dotProduct_comm _ (star _), onb_dot]
    simp
    rfl
  have hcount : Fintype.card J + Fintype.card C = N := by
    have h : P.trace = Pe.trace + Q.trace := by rw [← trace_add, hPedef, sub_add_cancel]
    rw [htrP, htrPe, hQdef, coreProj_trace] at h
    exact_mod_cast h.symm
  -- at most `2|A|` embedding orbitals
  have hnE : Fintype.card J ≤ 2 * Fintype.card A := by
    obtain ⟨-, hfin⟩ := embedding_space_invariant P hP hidem
    have hli : LinearIndependent ℂ χ := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have h := congrArg (fun x => star (χ i) ⬝ᵥ x) hg
      simp only [dotProduct_sum, dotProduct_smul, hχorth, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, hi, ite_true, dotProduct_zero] at h
      exact h
    have hli' : LinearIndependent ℂ (fun a => (⟨χ a, hχS a⟩ : embSpace hP)) :=
      LinearIndependent.of_comp (embSpace hP).subtype hli
    calc Fintype.card J = Fintype.card (Fin (Fintype.card J)) := (Fintype.card_fin _).symm
      _ ≤ Module.finrank ℂ (embSpace hP) := hli'.fintype_card_le_finrank
      _ ≤ 2 * Fintype.card A := hfin
  -- the full orbital family `(embedding orbitals) ++ (core orbitals)` in Fock-space order
  set F : Fin (Fintype.card J + Fintype.card C) → Fin M → ℂ :=
    Fin.append (fun a => χ a ∘ e.symm) (fun k => u (σ k) ∘ e.symm) with hF
  have hForth : ∀ m m', star (F m) ⬝ᵥ F m' = if m = m' then 1 else 0 := by
    have hcross : ∀ a k, star (χ a) ⬝ᵥ u (σ k) = 0 := fun a k => by
      rw [star_dotProduct, hu, (mem_embSpace_iff hP _).1 (hχS a) (σ k) (fun h => h.2 (σ k).2),
        star_zero]
    intro m m'
    refine Fin.addCases (fun a => ?_) (fun k => ?_) m <;>
      refine Fin.addCases (fun b => ?_) (fun l => ?_) m' <;>
      simp only [hF, Fin.append_left, Fin.append_right, dot_comp_equiv]
    · rw [hχorth]; simp
    · rw [hcross]
      symm
      rw [ite_eq_right_iff]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [star_dotProduct, hcross, star_zero]
      symm
      rw [ite_eq_right_iff]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [hu, hu, envVec_dot]
      by_cases hkl : k = l
      · simp [hkl]
      · have h' : ¬((σ k).1 = (σ l).1) := fun h => hkl (σ.injective (Subtype.ext h))
        simp [hkl, h']
  set Ξ : Fin N → Fin M → ℂ := F ∘ Fin.cast hcount.symm with hΞ
  have hΞorth : ∀ k l, star (Ξ k) ⬝ᵥ Ξ l = if k = l then 1 else 0 := fun k l => by
    simp only [hΞ, Function.comp, hForth, Fin.ext_iff, Fin.val_cast]
  have hΞproj : orbProj Ξ = (rdm1 Ψ)ᵀ := by
    ext x y
    have hR : (rdm1 Ψ)ᵀ x y = P (e.symm x) (e.symm y) := by rw [← hγ]; simp
    have hP' : P = Pe + Q := by rw [hPedef, sub_add_cancel]
    rw [hR, hP', Matrix.add_apply, hPeSum, hQdef, coreProj, Matrix.sum_apply, Matrix.sum_apply]
    simp only [orbProj, of_apply, vecMulVec_apply, Pi.star_apply]
    rw [Fintype.sum_equiv (finCongr hcount.symm) (fun k => Ξ k x * star (Ξ k y))
      (fun m => F m x * star (F m y)) (fun k => rfl), Fin.sum_univ_add]
    simp only [hF, Fin.append_left, Fin.append_right, Function.comp]
    congr 1
    · exact Equiv.sum_comp τ (fun j => ⇑(hPe.eigenvectorBasis j) (e.symm x) *
        star (⇑(hPe.eigenvectorBasis j) (e.symm y)))
    · exact Equiv.sum_comp σ (fun i => envVec hP i (e.symm x) * star (envVec hP i (e.symm y)))
  -- compare with the determinant given by MB-07
  obtain ⟨Φ, hΦ, hT, c, hc, hEq⟩ := Coelestis.ManyBody.slater_of_rdm1_idempotent hΨ hIdem
  obtain ⟨r, hr, hrs⟩ := strV_eq_smul_of_orbProj_eq hΦ hΞorth (by rw [← hT, hΞproj])
  refine ⟨Fintype.card J, Fintype.card C, hcount, σ, χ, c * r, hχorth, hχS, hχP, hnE,
    by rw [norm_mul, hc, hr, one_mul], ?_⟩
  rw [hEq, hrs, WithLp.toLp_smul, smul_smul]

end StateLevel

end Coelestis.Embedding
