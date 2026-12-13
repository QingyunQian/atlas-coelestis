import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# CR-02 · Size inconsistency of truncated CI (proof)

Proofs of the statements in `CoelestisStatements/Correlation/SizeConsistency.lean`, under the same
names.

**Proof sketch.**
1. *Kronecker sum.* For a coefficient vector `c` on `ι × κ`, `c†(A ⊗ 1)c = Σ_k c_{·k}† A c_{·k}` and
   `c†(1 ⊗ B)c = Σ_i c_{i·}† B c_{i·}`, so the matrix Rayleigh–Ritz bound for `A` and for `B` gives
   `Re c†(A ⊗ 1 + 1 ⊗ B)c ≥ (λ_A + λ_B) c†c`; every eigenvalue of the Kronecker sum is therefore
   `≥ λ_A + λ_B`. The product `a ⊗ b` of lowest eigenvectors is an eigenvector with eigenvalue
   `λ_A + λ_B`, so the bound is attained.
2. *Two-level subsystem.* The eigenvalue equations of `[[0, g], [g, Δ]]` force every eigenvalue to
   solve `λ² - Δλ - g² = 0`, hence `λ ≥ (Δ - √(Δ² + 4g²))/2`; for `g ≠ 0` the vector
   `(λ₋ - Δ, g)` is an eigenvector with this eigenvalue.
3. *Dimer CISD.* On `{|00⟩, |D_A⟩, |D_B⟩}` the matrix is `[[0, g, g], [g, Δ, 0], [g, 0, Δ]]`. Every
   eigenvalue is `Δ` or a root of `λ² - Δλ - 2g² = 0`, hence `≥ (Δ - √(Δ² + 8g²))/2`, attained by
   `(μ - Δ, g, g)`.
4. *Strict inequality.* `(Δ - √(Δ² + 8g²))/2 > Δ - √(Δ² + 4g²)` for `g ≠ 0` is elementary algebra
   (`(Δ² + 2g²)² - Δ²(Δ² + 4g²) = 4g⁴ > 0`).

The matrix Rayleigh–Ritz lemmas below repeat the private lemmas of `Coelestis.Correlation.FullCI`
(CR-01), themselves FormalChem's `M3-VariationalPrinciple` argument for an arbitrary finite index
type; they are private there and so are restated here.
-/
namespace Coelestis.Correlation

open Matrix
open scoped Kronecker ComplexOrder

/-! ### Definitions (identical to the statement file) -/

/-- The CI matrix of two **non-interacting subsystems** `A` and `B` in the product basis
`|i⟩_A |k⟩_B`: the Kronecker sum `H_A ⊗ 1 + 1 ⊗ H_B`. -/
def kronSum {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B

/-- The configurations of excitation rank at most `n`, for an excitation-rank function `r`. -/
def rankLE {ι : Type} [Fintype ι] (r : ι → ℕ) (n : ℕ) : Finset ι :=
  Finset.univ.filter fun i => r i ≤ n

/-- The **truncated CI matrix**: the CI matrix restricted to the configurations of excitation rank
`≤ n` (as in CR-01's `truncated_ci_ge_fci`, a principal submatrix of the full CI matrix). -/
def truncCI {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (r : ι → ℕ) (n : ℕ) :
    Matrix (rankLE r n) (rankLE r n) ℂ :=
  M.submatrix (↑) (↑)

/-- The two-configuration CI matrix of one two-electron subsystem (minimal-basis H₂-like): the
reference determinant `|0⟩ = |σ²⟩` (energy `0`) and the doubly excited determinant `|1⟩ = |σ*²⟩`
(energy `Δ`), coupled by the exchange-type integral `g`. -/
noncomputable def pairCI (g Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (g : ℂ); (g : ℂ), (Δ : ℂ)]

/-- Excitation rank of the two configurations of a subsystem: `0` for the reference, `2` for the
double excitation. -/
def pairRank : Fin 2 → ℕ := ![0, 2]

/-- Excitation rank of a dimer configuration `|i⟩_A |k⟩_B`: the sum of the subsystem ranks. -/
def dimerRank : Fin 2 × Fin 2 → ℕ := fun p => pairRank p.1 + pairRank p.2

/-! ### Rayleigh–Ritz for a Hermitian matrix (as in CR-01) -/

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

private theorem eigenvector_ne_zero (hA : A.IsHermitian) (i : ι) :
    (hA.eigenvectorBasis i).ofLp ≠ 0 := by
  intro h
  have := eigenvector_normalized hA i
  rw [h, dotProduct_zero] at this
  exact zero_ne_one this

private theorem matrix_rayleigh_attained [Nonempty ι] (hA : A.IsHermitian) :
    ∃ c : ι → ℂ, star c ⬝ᵥ c = 1 ∧ A *ᵥ c = ((⨅ j, hA.eigenvalues j : ℝ) : ℂ) • c := by
  obtain ⟨i, hi⟩ := Finite.exists_min hA.eigenvalues
  have hmin : (⨅ j, hA.eigenvalues j) = hA.eigenvalues i :=
    le_antisymm (iInf_eigenvalues_le hA i) (le_ciInf hi)
  exact ⟨_, eigenvector_normalized hA i, by rw [hmin, mulVec_eigenvector]⟩

omit [DecidableEq ι] in
private theorem re_star_self_pos {c : ι → ℂ} (hc : c ≠ 0) : 0 < (star c ⬝ᵥ c).re := by
  have h0 : star c ⬝ᵥ c ≠ 0 := fun h => hc (dotProduct_star_self_eq_zero.mp h)
  have hpos : 0 < star c ⬝ᵥ c := lt_of_le_of_ne (dotProduct_star_self_nonneg c) (Ne.symm h0)
  exact (Complex.pos_iff.mp hpos).1

/-- The lowest eigenvalue is at most any (real) eigenvalue of a nonzero eigenvector. -/
private theorem lowest_le_of_eigen (hA : A.IsHermitian) {c : ι → ℂ} (hc : c ≠ 0) {r : ℝ}
    (hr : A *ᵥ c = (r : ℂ) • c) : (⨅ j, hA.eigenvalues j) ≤ r := by
  have h := matrix_rayleigh hA c
  rw [hr, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  exact le_of_mul_le_mul_right h (re_star_self_pos hc)

/-- A lower bound for every eigenvalue (tested on eigenvectors) bounds the lowest one. -/
private theorem le_lowest [Nonempty ι] (hA : A.IsHermitian) {m : ℝ}
    (h : ∀ (c : ι → ℂ) (r : ℝ), c ≠ 0 → A *ᵥ c = (r : ℂ) • c → m ≤ r) :
    m ≤ ⨅ j, hA.eigenvalues j :=
  le_ciInf fun i => h _ _ (eigenvector_ne_zero hA i) (mulVec_eigenvector hA i)

end MatrixRayleigh

/-! ### 1. Exact (FCI) energies of non-interacting subsystems are additive -/

section KronSum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem kronSum_isHermitian {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kronSum A B).IsHermitian := by
  unfold kronSum
  refine IsHermitian.add ?_ ?_
  · rw [IsHermitian, conjTranspose_kronecker, hA.eq, conjTranspose_one]
  · rw [IsHermitian, conjTranspose_kronecker, hB.eq, conjTranspose_one]

omit [DecidableEq ι] in
private theorem quad_kron_left (A : Matrix ι ι ℂ) (c : ι × κ → ℂ) :
    star c ⬝ᵥ ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ c) =
      ∑ k, star (fun i => c (i, k)) ⬝ᵥ (A *ᵥ fun i => c (i, k)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]

omit [DecidableEq κ] in
private theorem quad_kron_right (B : Matrix κ κ ℂ) (c : ι × κ → ℂ) :
    star c ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ c) =
      ∑ i, star (fun k => c (i, k)) ⬝ᵥ (B *ᵥ fun k => c (i, k)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_kron_left (c : ι × κ → ℂ) :
    star c ⬝ᵥ c = ∑ k, star (fun i => c (i, k)) ⬝ᵥ (fun i => c (i, k)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_kron_right (c : ι × κ → ℂ) :
    star c ⬝ᵥ c = ∑ i, star (fun k => c (i, k)) ⬝ᵥ (fun k => c (i, k)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]

private theorem kron_mulVec (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (a : ι → ℂ) (b : κ → ℂ) :
    kronSum A B *ᵥ (fun p => a p.1 * b p.2) =
      fun p => (A *ᵥ a) p.1 * b p.2 + a p.1 * (B *ᵥ b) p.2 := by
  funext p
  simp only [kronSum, add_mulVec, Pi.add_apply]
  congr 1
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem kronSum_lowest_eigenvalue [Nonempty ι] [Nonempty κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (kronSum A B).IsHermitian) :
    (⨅ i, hAB.eigenvalues i) = (⨅ i, hA.eigenvalues i) + ⨅ k, hB.eigenvalues k := by
  apply le_antisymm
  · obtain ⟨a, haa, ha⟩ := matrix_rayleigh_attained hA
    obtain ⟨b, hbb, hb⟩ := matrix_rayleigh_attained hB
    apply lowest_le_of_eigen hAB (c := fun p => a p.1 * b p.2)
    · have ha0 : a ≠ 0 := by rintro rfl; simp at haa
      have hb0 : b ≠ 0 := by rintro rfl; simp at hbb
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hb0
      intro h
      have := congrFun h (i, k)
      simp only [Pi.zero_apply, mul_eq_zero] at this hi hk
      tauto
    · rw [kron_mulVec, ha, hb]
      funext p
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_add]
      ring
  · apply le_lowest hAB
    intro c r hc hr
    have hpos := re_star_self_pos hc
    have hq : (star c ⬝ᵥ (kronSum A B *ᵥ c)).re = r * (star c ⬝ᵥ c).re := by
      rw [hr, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h1 : (⨅ i, hA.eigenvalues i) * (star c ⬝ᵥ c).re ≤
        (star c ⬝ᵥ ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ c)).re := by
      rw [quad_kron_left, norm_kron_left, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => matrix_rayleigh hA _
    have h2 : (⨅ k, hB.eigenvalues k) * (star c ⬝ᵥ c).re ≤
        (star c ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ c)).re := by
      rw [quad_kron_right, norm_kron_right, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => matrix_rayleigh hB _
    have hsplit : (star c ⬝ᵥ (kronSum A B *ᵥ c)).re =
        (star c ⬝ᵥ ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ c)).re +
          (star c ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ c)).re := by
      rw [kronSum, add_mulVec, dotProduct_add, Complex.add_re]
    rw [hq] at hsplit
    have := add_le_add h1 h2
    rw [← add_mul, ← hsplit] at this
    exact le_of_mul_le_mul_right this hpos

end KronSum

/-! ### Truncated CI of a matrix whose configurations all have rank `≤ n` -/

section Trunc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem truncCI_isHermitian {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (r : ι → ℕ) (n : ℕ) :
    (truncCI M r n).IsHermitian :=
  hM.submatrix _

theorem truncCI_eq_fci_of_rank_le [Nonempty ι] {M : Matrix ι ι ℂ} {r : ι → ℕ} {n : ℕ}
    (hM : M.IsHermitian) (hT : (truncCI M r n).IsHermitian) (hfull : ∀ i, r i ≤ n) :
    (⨅ i, hT.eigenvalues i) = ⨅ i, hM.eigenvalues i := by
  have hmem : ∀ i, i ∈ rankLE r n := fun i => by simp [rankLE, hfull i]
  have huniv : rankLE r n = Finset.univ := Finset.eq_univ_of_forall hmem
  have hsum : ∀ F : ι → ℂ, ∑ k : rankLE r n, F k = ∑ k, F k := fun F => by
    rw [Finset.sum_coe_sort (rankLE r n) F, huniv]
  have : Nonempty (rankLE r n) := ⟨⟨Classical.arbitrary ι, hmem _⟩⟩
  apply le_antisymm
  · obtain ⟨c, hcc, hc⟩ := matrix_rayleigh_attained hM
    apply lowest_le_of_eigen hT (c := fun j => c j)
    · intro h0
      apply zero_ne_one (α := ℂ)
      rw [← hcc]
      have : c = 0 := funext fun i => congrFun h0 ⟨i, hmem i⟩
      rw [this, dotProduct_zero]
    · funext j
      have := congrFun hc j
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← this]
      exact hsum (fun k => M j k * c k)
  · apply le_lowest hT
    intro v ρ hv hρ
    apply lowest_le_of_eigen hM (c := fun i => v ⟨i, hmem i⟩)
    · intro h0
      exact hv (funext fun j => congrFun h0 j.1)
    · funext i
      have := congrFun hρ ⟨i, hmem i⟩
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, truncCI, submatrix_apply]
        at this ⊢
      rw [← this, ← hsum (fun k => M i k * v ⟨k, hmem k⟩)]

end Trunc

/-! ### 2. The two-level subsystem and its dimer -/

theorem pairCI_isHermitian (g Δ : ℝ) : (pairCI g Δ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairCI]

/-- A real root of `r² - Δ r - s = 0` with `s ≥ 0` is at least the lower root. -/
private theorem root_ge {Δ s r : ℝ} (hs : 0 ≤ s) (hr : r ^ 2 - Δ * r - s = 0) :
    (Δ - Real.sqrt (Δ ^ 2 + 4 * s)) / 2 ≤ r := by
  have ht0 := Real.sqrt_nonneg (Δ ^ 2 + 4 * s)
  have ht2 := Real.sq_sqrt (show 0 ≤ Δ ^ 2 + 4 * s by positivity)
  by_contra h
  have h' := not_le.mp h
  nlinarith

private theorem lower_root_eq {Δ s : ℝ} (hs : 0 ≤ s) :
    ((Δ - Real.sqrt (Δ ^ 2 + 4 * s)) / 2) ^ 2 - Δ * ((Δ - Real.sqrt (Δ ^ 2 + 4 * s)) / 2) - s
      = 0 := by
  have ht2 := Real.sq_sqrt (show 0 ≤ Δ ^ 2 + 4 * s by positivity)
  nlinarith

private theorem pair_root {g Δ r : ℝ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : pairCI g Δ *ᵥ v = (r : ℂ) • v) : r ^ 2 - Δ * r - g ^ 2 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [pairCI, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e0 : ((r ^ 2 - Δ * r - g ^ 2 : ℝ) : ℂ) * v 0 = 0 := by
    push_cast
    linear_combination -(r - Δ : ℂ) * h0 - (g : ℂ) * h1
  have e1 : ((r ^ 2 - Δ * r - g ^ 2 : ℝ) : ℂ) * v 1 = 0 := by
    push_cast
    linear_combination -(r : ℂ) * h1 - (g : ℂ) * h0
  by_contra hq
  have hq' : ((r ^ 2 - Δ * r - g ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  apply hv
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp e0).resolve_left hq'
  · exact (mul_eq_zero.mp e1).resolve_left hq'

theorem pair_fci_energy (g Δ : ℝ) (hg : g ≠ 0) (h : (pairCI g Δ).IsHermitian) :
    (⨅ i, h.eigenvalues i) = (Δ - Real.sqrt (Δ ^ 2 + 4 * g ^ 2)) / 2 := by
  set e := (Δ - Real.sqrt (Δ ^ 2 + 4 * g ^ 2)) / 2 with he
  have hroot : e ^ 2 - Δ * e - g ^ 2 = 0 := lower_root_eq (sq_nonneg g)
  apply le_antisymm
  · apply lowest_le_of_eigen h (c := ![(e - Δ : ℂ), (g : ℂ)])
    · intro h0
      have := congrFun h0 1
      simp at this
      exact hg this
    · have hroot' : (e : ℂ) ^ 2 - Δ * e - g ^ 2 = 0 := by exact_mod_cast hroot
      funext i
      fin_cases i <;> simp [pairCI, mulVec, dotProduct, Fin.sum_univ_two]
      · linear_combination -hroot'
      · ring
  · have : Nonempty (Fin 2) := ⟨0⟩
    exact le_lowest h fun v r hv hr => root_ge (sq_nonneg g) (pair_root hv hr)

theorem dimer_fci_energy (g Δ : ℝ) (hg : g ≠ 0)
    (h : (kronSum (pairCI g Δ) (pairCI g Δ)).IsHermitian) :
    (⨅ i, h.eigenvalues i) = Δ - Real.sqrt (Δ ^ 2 + 4 * g ^ 2) := by
  have : Nonempty (Fin 2) := ⟨0⟩
  rw [kronSum_lowest_eigenvalue (pairCI_isHermitian g Δ) (pairCI_isHermitian g Δ) h,
    pair_fci_energy g Δ hg]
  ring

theorem pair_cisd_eq_fci (g Δ : ℝ) (hT : (truncCI (pairCI g Δ) pairRank 2).IsHermitian)
    (h : (pairCI g Δ).IsHermitian) :
    (⨅ i, hT.eigenvalues i) = ⨅ i, h.eigenvalues i := by
  have : Nonempty (Fin 2) := ⟨0⟩
  exact truncCI_eq_fci_of_rank_le h hT fun i => by fin_cases i <;> decide

theorem dimer_cisd_space :
    rankLE dimerRank 2 = {(0, 0), (1, 0), (0, 1)} ∧ dimerRank (1, 1) = 4 := by
  decide

/-- The three configurations of the dimer CISD space. -/
private abbrev P := rankLE dimerRank 2
private def p00 : P := ⟨(0, 0), by decide⟩
private def p10 : P := ⟨(1, 0), by decide⟩
private def p01 : P := ⟨(0, 1), by decide⟩

private theorem P_cases (p : P) : p = p00 ∨ p = p10 ∨ p = p01 := by
  revert p
  decide

private theorem sum_P (F : P → ℂ) : ∑ p, F p = F p00 + F p10 + F p01 := by
  have : (Finset.univ : Finset P) = {p00, p10, p01} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private theorem dimer_entry (g Δ : ℝ) (p q : P) :
    truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2 p q =
      pairCI g Δ p.1.1 q.1.1 * (if p.1.2 = q.1.2 then 1 else 0) +
        (if p.1.1 = q.1.1 then 1 else 0) * pairCI g Δ p.1.2 q.1.2 := by
  simp [truncCI, kronSum, Matrix.one_apply]

private theorem dimer_mulVec (g Δ : ℝ) (v : P → ℂ) :
    (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2 *ᵥ v) p00 = g * v p10 + g * v p01 ∧
    (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2 *ᵥ v) p10 = g * v p00 + Δ * v p10 ∧
    (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2 *ᵥ v) p01 = g * v p00 + Δ * v p01 := by
  simp only [mulVec, dotProduct, sum_P, dimer_entry]
  simp [p00, p10, p01, pairCI]

theorem dimer_cisd_energy (g Δ : ℝ) (hg : g ≠ 0)
    (h : (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2).IsHermitian) :
    (⨅ i, h.eigenvalues i) = (Δ - Real.sqrt (Δ ^ 2 + 8 * g ^ 2)) / 2 := by
  have h8 : Δ ^ 2 + 8 * g ^ 2 = Δ ^ 2 + 4 * (2 * g ^ 2) := by ring
  rw [h8]
  set μ := (Δ - Real.sqrt (Δ ^ 2 + 4 * (2 * g ^ 2))) / 2 with hμ
  have hroot : μ ^ 2 - Δ * μ - 2 * g ^ 2 = 0 := lower_root_eq (by positivity)
  have hroot' : (μ : ℂ) ^ 2 - Δ * μ - 2 * g ^ 2 = 0 := by exact_mod_cast hroot
  have hμΔ : μ ≤ Δ := by
    have ht0 := Real.sqrt_nonneg (Δ ^ 2 + 4 * (2 * g ^ 2))
    have ht2 := Real.sq_sqrt (show 0 ≤ Δ ^ 2 + 4 * (2 * g ^ 2) by positivity)
    rw [hμ]
    nlinarith [sq_nonneg g]
  have : Nonempty P := ⟨p00⟩
  apply le_antisymm
  · apply lowest_le_of_eigen h (c := fun p => if p = p00 then (μ - Δ : ℂ) else (g : ℂ))
    · intro h0
      have := congrFun h0 p10
      simp [p10, p00] at this
      exact hg this
    · funext p
      obtain ⟨e00, e10, e01⟩ := dimer_mulVec g Δ
        (fun p => if p = p00 then (μ - Δ : ℂ) else (g : ℂ))
      rcases P_cases p with rfl | rfl | rfl
      · rw [e00]
        simp [p00, p10, p01]
        linear_combination -hroot'
      · rw [e10]
        simp [p00, p10]
        ring
      · rw [e01]
        simp [p00, p01]
        ring
  · refine le_lowest h fun v r hv hr => ?_
    obtain ⟨e00, e10, e01⟩ := dimer_mulVec g Δ v
    have h00 := congrFun hr p00
    have h10 := congrFun hr p10
    have h01 := congrFun hr p01
    rw [e00] at h00
    rw [e10] at h10
    rw [e01] at h01
    simp only [Pi.smul_apply, smul_eq_mul] at h00 h10 h01
    by_cases hrΔ : r = Δ
    · rw [hrΔ]
      exact hμΔ
    have hrΔ' : (r : ℂ) - Δ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrΔ)
    have hyz : v p10 = v p01 := by
      apply mul_left_cancel₀ hrΔ'
      linear_combination h01 - h10
    rw [← hyz] at h00
    have e0 : ((r ^ 2 - Δ * r - 2 * g ^ 2 : ℝ) : ℂ) * v p00 = 0 := by
      push_cast
      linear_combination -(r - Δ : ℂ) * h00 - 2 * (g : ℂ) * h10
    have e1 : ((r ^ 2 - Δ * r - 2 * g ^ 2 : ℝ) : ℂ) * v p10 = 0 := by
      push_cast
      linear_combination -(r : ℂ) * h10 - (g : ℂ) * h00
    by_cases hq : r ^ 2 - Δ * r - 2 * g ^ 2 = 0
    · exact root_ge (by positivity) hq
    have hq' : ((r ^ 2 - Δ * r - 2 * g ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
    exfalso
    apply hv
    have hx := (mul_eq_zero.mp e0).resolve_left hq'
    have hy := (mul_eq_zero.mp e1).resolve_left hq'
    funext p
    rcases P_cases p with rfl | rfl | rfl
    · exact hx
    · exact hy
    · rw [← hyz]
      exact hy

/-- `(Δ - √(Δ² + 8g²))/2 > Δ - √(Δ² + 4g²)` for `g ≠ 0`. -/
private theorem gap_pos (g Δ : ℝ) (hg : g ≠ 0) :
    Δ - Real.sqrt (Δ ^ 2 + 4 * g ^ 2) < (Δ - Real.sqrt (Δ ^ 2 + 8 * g ^ 2)) / 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  set s := Real.sqrt (Δ ^ 2 + 4 * g ^ 2) with hs
  set t := Real.sqrt (Δ ^ 2 + 8 * g ^ 2) with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Δ ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = Δ ^ 2 + 8 * g ^ 2 := Real.sq_sqrt (by positivity)
  -- `s > |Δ|`
  have hsΔ : Δ < s := by nlinarith
  have hsΔ' : -Δ < s := by nlinarith
  -- `Δ² + 2g² > s Δ`
  have hk : s * Δ < Δ ^ 2 + 2 * g ^ 2 := by
    have h4 : (s * Δ) ^ 2 < (Δ ^ 2 + 2 * g ^ 2) ^ 2 := by
      rw [mul_pow, hs2]
      nlinarith [pow_pos hg2 2]
    exact abs_lt_of_sq_lt_sq' h4 (by positivity) |>.2
  -- `(2s - Δ)² > t²` with `2s - Δ > 0`
  have h2 : t ^ 2 < (2 * s - Δ) ^ 2 := by nlinarith
  have h3 : t < 2 * s - Δ := by
    nlinarith [abs_lt_of_sq_lt_sq' h2 (by linarith)]
  linarith

theorem cisd_not_size_consistent (g Δ : ℝ) (hg : g ≠ 0)
    (hMon : (truncCI (pairCI g Δ) pairRank 2).IsHermitian)
    (hMonFCI : (pairCI g Δ).IsHermitian)
    (hDimFCI : (kronSum (pairCI g Δ) (pairCI g Δ)).IsHermitian)
    (hDim : (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2).IsHermitian) :
    (⨅ i, hMon.eigenvalues i) = (⨅ i, hMonFCI.eigenvalues i) ∧
      (⨅ i, hDimFCI.eigenvalues i) = (⨅ i, hMonFCI.eigenvalues i) + (⨅ i, hMonFCI.eigenvalues i) ∧
      (⨅ i, hMon.eigenvalues i) + (⨅ i, hMon.eigenvalues i) < ⨅ i, hDim.eigenvalues i := by
  rw [pair_cisd_eq_fci g Δ hMon hMonFCI, pair_fci_energy g Δ hg, dimer_fci_energy g Δ hg,
    dimer_cisd_energy g Δ hg]
  refine ⟨rfl, by ring, ?_⟩
  have := gap_pos g Δ hg
  linarith

end Coelestis.Correlation
