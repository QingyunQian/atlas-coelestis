import QM.ManyBody.QuasiFree
import QM.ManyBody.Lattice.Hubbard

/-!
# CR-01 · Full configuration interaction is exact in a finite basis (proof)

Proofs of the statements in `CoelestisStatements/Correlation/FullCI.lean`, under the same names.
The setting is `lean_dft`'s second quantization: the `N`-electron space is
`QM.ManyBody.numSector K N` (the eigenspace `N̂ Ψ = N Ψ` of Fock space), and the determinants are
`QM.ManyBody.slaterState u s = U(u) |s⟩`, the mode rotation by the unitary orbital matrix `u` applied
to the occupation-number vector `|s⟩`.

**Proof sketch.**
1. `|s⟩` with `|s| = N` are orthonormal and span `numSector K N` (`mem_numSector_iff`), so its
   dimension is `#{s : |s| = N} = C(K, N)`. `U(u)` is unitary (`modeRotOp_mem_unitary`) and
   preserves particle number (`slaterState_isNState`), so the determinants are orthonormal vectors of
   `numSector K N`; having `C(K, N)` of them, they span it.
2. In this orthonormal basis `⟨Σ c_S D_S | H | Σ d_T D_T⟩ = c† 𝐇 d` and `‖Σ c_S D_S‖² = c† c`, so
   the energy over normalized `N`-electron states is the Rayleigh quotient of the FCI matrix over
   unit coefficient vectors. The matrix Rayleigh–Ritz bound `λ_min c†c ≤ Re c†𝐇c` (attained at an
   eigenvector) is FormalChem's `M3-VariationalPrinciple` argument (as used for QM-02), repeated here
   for an arbitrary finite index type because QM-02 is stated for `Fin n`.
3. If `H` preserves `numSector K N`, the FCI matrix is `LinearMap.toMatrix` of the restriction in the
   determinant basis; equal characteristic polynomials and spectra follow from Mathlib.
4. Truncated CI: extending a normalized eigenvector of the truncated matrix by zero gives a unit
   coefficient vector whose FCI Rayleigh quotient is the truncated eigenvalue.
-/
namespace Coelestis.Correlation

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- The **FCI matrix** `⟨D_S|H|D_T⟩` of the Hamiltonian `H` between all `N`-electron Slater
determinants `D_S = slaterState u S` built from the orbitals (columns) of `u`. -/
noncomputable def fciMatrix (N : ℕ) {K : ℕ} (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (Conf K N) (Conf K N) ℂ :=
  Matrix.of fun S T => inner ℂ (slaterState u S.1) (toFockCLM H (slaterState u T.1))

theorem slaterState_mem_numSector {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) (S : Conf K N) :
    slaterState u S.1 ∈ numSector K N := by
  have h := (slaterState_isNState hu S.1).2
  rw [S.2] at h
  exact Module.End.mem_eigenspace_iff.mpr h

theorem slaterState_orthonormal {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) :
    Orthonormal ℂ (fun S : Conf K N => slaterState u S.1) := by
  have h := (EuclideanSpace.basisFun (Finset (Fin K)) ℂ).orthonormal.comp
    (Subtype.val : Conf K N → Finset (Fin K)) Subtype.val_injective
  rw [orthonormal_iff_ite] at h ⊢
  intro S T
  simp only [slaterState]
  rw [ContinuousLinearMap.inner_map_map_of_mem_unitary (modeRotOp_mem_unitary hu)]
  simpa using h S T

private theorem single_mem_numSector {K N : ℕ} (S : Conf K N) :
    (EuclideanSpace.single S.1 (1 : ℂ) : Fock K) ∈ numSector K N := by
  have h := (isNState_single S.1).2
  rw [S.2] at h
  exact Module.End.mem_eigenspace_iff.mpr h

private theorem single_orthonormal {K N : ℕ} :
    Orthonormal ℂ (fun S : Conf K N => (EuclideanSpace.single S.1 (1 : ℂ) : Fock K)) := by
  have h := (EuclideanSpace.basisFun (Finset (Fin K)) ℂ).orthonormal.comp
    (Subtype.val : Conf K N → Finset (Fin K)) Subtype.val_injective
  convert h using 1
  funext S
  simp [EuclideanSpace.basisFun_apply]

private theorem span_single {K N : ℕ} :
    Submodule.span ℂ (Set.range fun S : Conf K N => (EuclideanSpace.single S.1 (1 : ℂ) : Fock K)) =
      numSector K N := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    exact single_mem_numSector S
  · intro Ψ hΨ
    have hsupp := mem_numSector_iff.mp hΨ
    have hΨeq : Ψ = ∑ S : Conf K N, Ψ S.1 • (EuclideanSpace.single S.1 (1 : ℂ) : Fock K) := by
      apply PiLp.ext
      intro t
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases ht : t.card = N
      · rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp
        · intro S _ hS
          rw [ite_eq_right_iff]
          intro h
          exact absurd (Subtype.ext h.symm) hS
        · simp
      · rw [Finset.sum_eq_zero]
        · by_contra h0
          exact ht (hsupp t h0)
        · intro S _
          rw [ite_eq_right_iff]
          rintro rfl
          exact absurd S.2 ht
    rw [hΨeq]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)

theorem finrank_numSector (K N : ℕ) :
    Module.finrank ℂ (numSector K N) = K.choose N := by
  rw [← span_single, finrank_span_eq_card single_orthonormal.linearIndependent]
  simp

theorem span_slaterState {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) :
    Submodule.span ℂ (Set.range fun S : Conf K N => slaterState u S.1) = numSector K N := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    exact slaterState_mem_numSector hu S
  · rw [finrank_span_eq_card (slaterState_orthonormal hu).linearIndependent, finrank_numSector]
    simp


/-! ### Rayleigh–Ritz for a Hermitian matrix with an arbitrary finite index type -/

section MatrixRayleigh

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

private theorem inner_toEuclideanLin (c : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 c) (A.toEuclideanLin (WithLp.toLp 2 c)) = star c ⬝ᵥ (A *ᵥ c) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem toEuclideanLin_eigenvectorBasis (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  have h := congrFun (hA.mulVec_eigenvectorBasis i) j
  change _ = hA.eigenvalues i • (hA.eigenvectorBasis i) j at h
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  exact h

/-- The energy of `c` in the eigenbasis: `Re c†Ac = Σ_i λ_i |⟨e_i, c⟩|²` (FormalChem's
`inner_eq_sum_eigenvalues`, for an arbitrary finite index type). -/
private theorem re_inner_eq_sum (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (inner ℂ ψ (A.toEuclideanLin ψ)).re =
      ∑ i, hA.eigenvalues i * ‖inner ℂ (hA.eigenvectorBasis i) ψ‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner ψ (A.toEuclideanLin ψ), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsym : (A.toEuclideanLin).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [← hsym, toEuclideanLin_eigenvectorBasis hA, inner_smul_left,
    ← inner_conj_symm ψ (hA.eigenvectorBasis i)]
  change ((starRingEnd ℂ) _ * ((starRingEnd ℂ) (hA.eigenvalues i : ℂ) * _)).re = _
  rw [Complex.conj_ofReal, mul_left_comm, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
  simp [Complex.sq_norm]

private theorem iInf_eigenvalues_le (hA : A.IsHermitian) (i : ι) :
    (⨅ j, hA.eigenvalues j) ≤ hA.eigenvalues i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- **Matrix Rayleigh–Ritz bound**: `λ_min · c†c ≤ Re c†Ac`. -/
private theorem matrix_rayleigh (hA : A.IsHermitian) (c : ι → ℂ) :
    (⨅ j, hA.eigenvalues j) * (star c ⬝ᵥ c).re ≤ (star c ⬝ᵥ (A *ᵥ c)).re := by
  have hnorm : (star c ⬝ᵥ c).re = ‖(WithLp.toLp 2 c : EuclideanSpace ℂ ι)‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [← inner_toEuclideanLin, re_inner_eq_sum hA, hnorm,
    ← hA.eigenvectorBasis.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (iInf_eigenvalues_le hA i) (sq_nonneg _)

private theorem eigenvector_normalized (hA : A.IsHermitian) (i : ι) :
    star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have h := hA.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have h1 := h i i
  simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [dotProduct_comm]
  exact h1

private theorem mulVec_eigenvector (hA : A.IsHermitian) (i : ι) :
    A *ᵥ (hA.eigenvectorBasis i).ofLp =
      (hA.eigenvalues i : ℂ) • (hA.eigenvectorBasis i).ofLp := by
  rw [hA.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- **The bound is attained** by a normalized eigenvector of the least eigenvalue. -/
private theorem matrix_rayleigh_attained [Nonempty ι] (hA : A.IsHermitian) :
    ∃ c : ι → ℂ, star c ⬝ᵥ c = 1 ∧ A *ᵥ c = ((⨅ j, hA.eigenvalues j : ℝ) : ℂ) • c := by
  obtain ⟨i, hi⟩ := Finite.exists_min hA.eigenvalues
  have hmin : (⨅ j, hA.eigenvalues j) = hA.eigenvalues i :=
    le_antisymm (iInf_eigenvalues_le hA i) (le_ciInf hi)
  exact ⟨_, eigenvector_normalized hA i, by rw [hmin, mulVec_eigenvector]⟩

end MatrixRayleigh

/-! ### The determinant basis of the `N`-electron space -/

section Basis

variable {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}

/-- The determinants as an orthonormal basis of `numSector K N`. -/
private noncomputable def detBasis (hu : u ∈ unitaryGroup (Fin K) ℂ) :
    OrthonormalBasis (Conf K N) ℂ (numSector K N) :=
  have hon : Orthonormal ℂ (fun S : Conf K N =>
      (⟨slaterState u S.1, slaterState_mem_numSector hu S⟩ : numSector K N)) :=
    orthonormal_iff_ite.2 fun S T => orthonormal_iff_ite.1 (slaterState_orthonormal hu) S T
  OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [finrank_numSector])).ge

private theorem detBasis_apply (hu : u ∈ unitaryGroup (Fin K) ℂ) (S : Conf K N) :
    ((detBasis hu S : numSector K N) : Fock K) = slaterState u S.1 := by
  simp [detBasis]

/-- Every `N`-electron state is the CI expansion `Ψ = Σ_S ⟨D_S|Ψ⟩ D_S`. -/
private theorem expand (hu : u ∈ unitaryGroup (Fin K) ℂ) {Ψ : Fock K} (hΨ : Ψ ∈ numSector K N) :
    ∑ S : Conf K N, inner ℂ (slaterState u S.1) Ψ • slaterState u S.1 = Ψ := by
  have h := congrArg Subtype.val ((detBasis hu).sum_repr' ⟨Ψ, hΨ⟩)
  simpa [Submodule.coe_sum, detBasis_apply] using h

/-- `⟨Σ c_S D_S | H | Σ d_T D_T⟩ = c† 𝐇 d`. -/
private theorem inner_ci (H : FockOp K) (c d : Conf K N → ℂ) :
    inner ℂ (∑ S, c S • slaterState u S.1) (toFockCLM H (∑ T, d T • slaterState u T.1)) =
      star c ⬝ᵥ (fciMatrix N u H *ᵥ d) := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, mulVec, fciMatrix, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  simp only [RCLike.star_def]
  ring

/-- `⟨Σ c_S D_S | Σ c_S D_S⟩ = c† c`. -/
private theorem inner_ci_self (hu : u ∈ unitaryGroup (Fin K) ℂ) (c : Conf K N → ℂ) :
    inner ℂ (∑ S, c S • slaterState u S.1) (∑ S, c S • slaterState u S.1) = star c ⬝ᵥ c := by
  rw [(slaterState_orthonormal hu).inner_sum c c Finset.univ]
  rfl

private theorem norm_sq_ci (hu : u ∈ unitaryGroup (Fin K) ℂ) (c : Conf K N → ℂ) :
    ‖∑ S, c S • slaterState u S.1‖ ^ 2 = (star c ⬝ᵥ c).re := by
  rw [@norm_sq_eq_re_inner ℂ, inner_ci_self hu]
  rfl

end Basis

theorem fciMatrix_isHermitian {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hHerm : H.IsHermitian) : (fciMatrix N u H).IsHermitian := by
  have hsa : IsSelfAdjoint (toFockCLM H) := by
    rw [IsSelfAdjoint, ← map_star]
    exact congrArg toFockCLM hHerm
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa)
  ext S T
  simp only [conjTranspose_apply, fciMatrix, Matrix.of_apply, RCLike.star_def]
  rw [inner_conj_symm]
  exact hsym _ _


theorem fci_energy_isLeast {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) (hNK : N ≤ K)
    (hCI : (fciMatrix N u H).IsHermitian) :
    IsLeast {E : ℝ | ∃ Ψ ∈ numSector K N, ‖Ψ‖ = 1 ∧ (inner ℂ Ψ (toFockCLM H Ψ)).re = E}
      (⨅ i, hCI.eigenvalues i) := by
  have : Nonempty (Conf K N) := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K)))
      (by simpa using hNK)
    exact ⟨⟨s, hs⟩⟩
  constructor
  · obtain ⟨c, hcc, hc⟩ := matrix_rayleigh_attained hCI
    refine ⟨∑ S, c S • slaterState u S.1,
      Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (slaterState_mem_numSector hu S), ?_, ?_⟩
    · have h := norm_sq_ci hu c
      rw [hcc, Complex.one_re] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · rw [inner_ci, hc, dotProduct_smul, hcc, smul_eq_mul, mul_one, Complex.ofReal_re]
  · rintro E ⟨Ψ, hΨ, hnorm, rfl⟩
    have h := matrix_rayleigh hCI (fun S => inner ℂ (slaterState u S.1) Ψ)
    rw [← inner_ci, ← norm_sq_ci hu, expand hu hΨ, hnorm] at h
    simpa using h

theorem fci_eigenvector_iff {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N)
    (c : Conf K N → ℂ) (E : ℂ) :
    fciMatrix N u H *ᵥ c = E • c ↔
      toFockCLM H (∑ S, c S • slaterState u S.1) = E • ∑ S, c S • slaterState u S.1 := by
  -- `H Ψ_c = Ψ_{𝐇 c}`
  have hH : toFockCLM H (∑ S, c S • slaterState u S.1) =
      ∑ S, (fciMatrix N u H *ᵥ c) S • slaterState u S.1 := by
    have hT : ∀ T : Conf K N, toFockCLM H (slaterState u T.1) =
        ∑ S, fciMatrix N u H S T • slaterState u S.1 := fun T =>
      (expand hu (hMaps _ (slaterState_mem_numSector hu T))).symm
    simp only [map_sum, map_smul, hT, Finset.smul_sum, smul_smul, mulVec, dotProduct,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by rw [mul_comm]
  -- coefficients are recovered by inner products
  have hcoef : ∀ d : Conf K N → ℂ, ∀ S : Conf K N,
      inner ℂ (slaterState u S.1) (∑ T, d T • slaterState u T.1) = d S := fun d S =>
    (slaterState_orthonormal hu).inner_right_fintype d S
  rw [hH, Finset.smul_sum]
  simp_rw [smul_smul]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext S
    have := congrArg (inner ℂ (slaterState u S.1)) h
    rw [hcoef, hcoef (fun T => E * c T)] at this
    simpa using this

theorem fci_ground_state {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N)
    (hCI : (fciMatrix N u H).IsHermitian) (c : Conf K N → ℂ) (hc : c ≠ 0)
    (hEig : fciMatrix N u H *ᵥ c = ((⨅ i, hCI.eigenvalues i : ℝ) : ℂ) • c) :
    (∑ S, c S • slaterState u S.1) ∈ numSector K N ∧ (∑ S, c S • slaterState u S.1) ≠ 0 ∧
      toFockCLM H (∑ S, c S • slaterState u S.1) =
        ((⨅ i, hCI.eigenvalues i : ℝ) : ℂ) • ∑ S, c S • slaterState u S.1 ∧
      ∀ Φ ∈ numSector K N, Φ ≠ 0 →
        (⨅ i, hCI.eigenvalues i) ≤ (inner ℂ Φ (toFockCLM H Φ)).re / ‖Φ‖ ^ 2 := by
  refine ⟨Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (slaterState_mem_numSector hu S),
    ?_, (fci_eigenvector_iff hu hMaps c _).mp hEig, ?_⟩
  · intro h0
    have h := inner_ci_self hu c
    rw [h0, inner_zero_left] at h
    exact hc (dotProduct_star_self_eq_zero.mp h.symm)
  · intro Φ hΦ hΦ0
    have h := matrix_rayleigh hCI (fun S => inner ℂ (slaterState u S.1) Φ)
    rw [← inner_ci, ← norm_sq_ci hu, expand hu hΦ] at h
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hΦ0) 2)).mpr h

theorem numSector_invariant {K N : ℕ} {H : FockOp K} (hNum : Commute H numTot) :
    ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N := by
  intro Ψ hΨ
  rw [numSector, Module.End.mem_eigenspace_iff] at hΨ ⊢
  have h : toFockCLM numTot * toFockCLM H = toFockCLM H * toFockCLM numTot := by
    rw [← map_mul, ← map_mul, hNum.eq]
  have h' := congrArg (fun T : Fock K →L[ℂ] Fock K => T Ψ) h
  simp only [mul_apply_eq_comp] at h'
  change toFockCLM numTot (toFockCLM H Ψ) = _
  rw [h', ← ContinuousLinearMap.coe_coe (toFockCLM numTot), hΨ, map_smul]

/-- The FCI matrix is the matrix of `H` on the `N`-electron space in the determinant basis. -/
private theorem toMatrix_eq_fciMatrix {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N) :
    LinearMap.toMatrix (detBasis hu).toBasis (detBasis hu).toBasis
      ((toFockCLM H).toLinearMap.restrict hMaps) = fciMatrix N u H := by
  ext S T
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  change inner ℂ ((detBasis hu S : numSector K N) : Fock K)
    (toFockCLM H ((detBasis hu T : numSector K N) : Fock K)) = _
  rw [detBasis_apply, detBasis_apply]
  rfl

theorem fci_charpoly {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N) :
    (fciMatrix N u H).charpoly = ((toFockCLM H).toLinearMap.restrict hMaps).charpoly := by
  rw [← toMatrix_eq_fciMatrix hu hMaps, LinearMap.charpoly_toMatrix]

theorem fci_spectrum {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N) :
    spectrum ℂ (fciMatrix N u H) = spectrum ℂ ((toFockCLM H).toLinearMap.restrict hMaps) := by
  have h : LinearMap.toMatrixAlgEquiv (detBasis hu).toBasis
      ((toFockCLM H).toLinearMap.restrict hMaps) = fciMatrix N u H := by
    rw [← toMatrix_eq_fciMatrix hu hMaps]
    ext S T
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [← h, AlgEquiv.spectrum_eq]

theorem truncated_ci_ge_fci {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hCI : (fciMatrix N u H).IsHermitian) (P : Finset (Conf K N)) [Nonempty P]
    (hTrunc : ((fciMatrix N u H).submatrix ((↑) : P → Conf K N) (↑)).IsHermitian) :
    (⨅ i, hCI.eigenvalues i) ≤ ⨅ i, hTrunc.eigenvalues i := by
  classical
  refine le_ciInf fun i => ?_
  -- extend a vector on `P` by zero
  let ext : (P → ℂ) → Conf K N → ℂ := fun v S => if h : S ∈ P then v ⟨S, h⟩ else 0
  have hsum : ∀ (v : P → ℂ) (g : Conf K N → ℂ), ∑ S, ext v S * g S = ∑ j : P, v j * g j := by
    intro v g
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun S _ hS => by simp [ext, hS]),
      ← Finset.sum_coe_sort P]
    exact Finset.sum_congr rfl fun j _ => by simp [ext, j.2]
  have hstar : ∀ v : P → ℂ, star (ext v) = ext (star v) := by
    intro v
    funext S
    by_cases h : S ∈ P <;> simp [ext, h]
  set w : P → ℂ := (hTrunc.eigenvectorBasis i).ofLp
  have hw : star w ⬝ᵥ w = 1 := eigenvector_normalized hTrunc i
  have hAw := mulVec_eigenvector hTrunc i
  have hnorm : star (ext w) ⬝ᵥ ext w = 1 := by
    rw [hstar, dotProduct, hsum, ← hw, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [ext, j.2]
  have hmv : ∀ j : P, (fciMatrix N u H *ᵥ ext w) j =
      ((fciMatrix N u H).submatrix ((↑) : P → Conf K N) (↑) *ᵥ w) j := by
    intro j
    simp only [mulVec, dotProduct, submatrix_apply]
    calc _ = ∑ S, ext w S * fciMatrix N u H j S := Finset.sum_congr rfl fun S _ => mul_comm _ _
      _ = _ := by
        rw [hsum]
        exact Finset.sum_congr rfl fun S _ => mul_comm _ _
  have henergy : star (ext w) ⬝ᵥ (fciMatrix N u H *ᵥ ext w) = (hTrunc.eigenvalues i : ℂ) := by
    rw [hstar, dotProduct, hsum]
    simp_rw [hmv]
    rw [← dotProduct, hAw, dotProduct_smul, hw, smul_eq_mul, mul_one]
  have h := matrix_rayleigh hCI (ext w)
  rw [hnorm, henergy, Complex.one_re, mul_one, Complex.ofReal_re] at h
  exact h

end Coelestis.Correlation
