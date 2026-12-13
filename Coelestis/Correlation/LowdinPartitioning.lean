import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# CR-03 · Löwdin partitioning (proof)

Proofs of the statements in `CoelestisStatements/Correlation/LowdinPartitioning.lean`, under the
same names; see that file for the theory, the setting and what is not covered.

**Proof sketch.** Write `R = (E − H_QQ)⁻¹`, a two-sided inverse when `det(E − H_QQ) ≠ 0`
(`Matrix.nonsing_inv_mul`, `Matrix.mul_nonsing_inv`).
1. `fromBlocks_mulVec` splits `H (x, y) = E (x, y)` into `H_PP x + H_PQ y = E x` and
   `H_QP x + H_QQ y = E y`; the second is `(E − H_QQ) y = H_QP x`, i.e. `y = R H_QP x`, and
   substituting it into the first gives `H_eff(E) x = E x`. If `x = 0` then `y = R H_QP 0 = 0`.
2. `E − H = fromBlocks (E − H_PP) (−H_PQ) (−H_QP) (E − H_QQ)`, and Mathlib's Schur-complement
   determinant `Matrix.det_fromBlocks₂₂` gives the factorization; the spectrum statement follows from
   `spectrum.mem_iff` and `Matrix.isUnit_iff_isUnit_det`.
3. `isHermitian_fromBlocks_iff` gives `H_PPᴴ = H_PP`, `H_PQᴴ = H_QP`, `H_QQᴴ = H_QQ`; then
   `Rᴴ = (E − H_QQ)ᴴ⁻¹ = R` for real `E` (`Matrix.conjTranspose_nonsing_inv`).
4. `R(E) − R(E') = R(E) ((E' − H_QQ) − (E − H_QQ)) R(E') = (E' − E) R(E) R(E')`. The derivative is
   the limit of the difference quotient, using continuity of the matrix inverse at an invertible
   matrix (`continuousAt_matrix_inv`). For Hermitian `H` and real `E`,
   `H_PQ R R H_QP = (R H_QP)ᴴ (R H_QP)` is positive semidefinite
   (`Matrix.posSemidef_conjTranspose_mul_self`).
-/

namespace Coelestis.Correlation

open Matrix
open scoped ComplexOrder

/-- Löwdin's **effective (partitioned) Hamiltonian** on the model space `P`,
`H_eff(E) = H_PP + H_PQ (E − H_QQ)⁻¹ H_QP`, for the block Hamiltonian `fromBlocks A B C D`
(`A = H_PP`, `B = H_PQ`, `C = H_QP`, `D = H_QQ`). -/
noncomputable def effHam {P Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ) (E : ℂ) :
    Matrix P P ℂ :=
  A + B * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C

/-! ### 1. Eigenvector correspondence -/

private theorem smul_sumElim {P Q : Type*} (E : ℂ) (x : P → ℂ) (y : Q → ℂ) :
    E • Sum.elim x y = Sum.elim (E • x) (E • y) := by
  funext i; cases i <;> rfl

private theorem sumElim_eq_iff {P Q : Type*} (a c : P → ℂ) (b d : Q → ℂ) :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **CR-03.1 (eigenvector correspondence).** If `E` is not an eigenvalue of `H_QQ`, then
`H (x, y) = E (x, y)` iff `H_eff(E) x = E x` and `y = (E − H_QQ)⁻¹ H_QP x`. -/
theorem lowdin_eigenvector_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) (x : P → ℂ) (y : Q → ℂ) :
    fromBlocks A B C D *ᵥ Sum.elim x y = E • Sum.elim x y ↔
      effHam A B C D E *ᵥ x = E • x ∧ y = (E • (1 : Matrix Q Q ℂ) - D)⁻¹ *ᵥ (C *ᵥ x) := by
  set R := (E • (1 : Matrix Q Q ℂ) - D)⁻¹ with hR
  have hu : IsUnit (E • (1 : Matrix Q Q ℂ) - D).det := isUnit_iff_ne_zero.mpr hE
  have hRl : R * (E • (1 : Matrix Q Q ℂ) - D) = 1 := nonsing_inv_mul _ hu
  have hRr : (E • (1 : Matrix Q Q ℂ) - D) * R = 1 := mul_nonsing_inv _ hu
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [smul_sumElim, sumElim_eq_iff]
  -- second equation: C x + D y = E y ↔ y = R C x
  have h2 : C *ᵥ x + D *ᵥ y = E • y ↔ y = R *ᵥ (C *ᵥ x) := by
    constructor
    · intro h
      have : (E • (1 : Matrix Q Q ℂ) - D) *ᵥ y = C *ᵥ x := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, ← h]; abel
      rw [← this, mulVec_mulVec, hRl, one_mulVec]
    · intro h
      have : (E • (1 : Matrix Q Q ℂ) - D) *ᵥ y = C *ᵥ x := by
        rw [h, mulVec_mulVec, hRr, one_mulVec]
      rw [sub_mulVec, smul_mulVec, one_mulVec] at this
      rw [← this]; abel
  rw [h2]
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [← h1, effHam, add_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [← h1, effHam, add_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- **CR-03.2 (nonzero eigenvectors).** When the complement part is recovered from the model part,
`y = (E − H_QQ)⁻¹ H_QP x`, the full vector `(x, y)` is nonzero iff `x` is nonzero. -/
theorem lowdin_ne_zero_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ) (E : ℂ) (x : P → ℂ) (y : Q → ℂ)
    (hy : y = (E • (1 : Matrix Q Q ℂ) - D)⁻¹ *ᵥ (C *ᵥ x)) :
    Sum.elim x y ≠ 0 ↔ x ≠ 0 := by
  have h0 : (0 : P ⊕ Q → ℂ) = Sum.elim (0 : P → ℂ) (0 : Q → ℂ) := by funext i; cases i <;> rfl
  rw [h0, Ne, Ne, sumElim_eq_iff]
  constructor
  · rintro h rfl; exact h ⟨rfl, by rw [hy, mulVec_zero, mulVec_zero]⟩
  · rintro h ⟨hx, -⟩; exact h hx

/-- **CR-03.3 (eigenvalues).** If `E` is not an eigenvalue of `H_QQ`, then `E` is an eigenvalue of
`H` (with a nonzero eigenvector) iff `E` is an eigenvalue of `H_eff(E)`. -/
theorem lowdin_eigenvalue_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    (∃ v : P ⊕ Q → ℂ, v ≠ 0 ∧ fromBlocks A B C D *ᵥ v = E • v) ↔
      ∃ x : P → ℂ, x ≠ 0 ∧ effHam A B C D E *ᵥ x = E • x := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    have hv' : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by funext i; cases i <;> rfl
    rw [hv'] at hv hv0
    obtain ⟨h1, h2⟩ := (lowdin_eigenvector_iff A B C D E hE _ _).mp hv
    exact ⟨_, (lowdin_ne_zero_iff C D E _ _ h2).mp hv0, h1⟩
  · rintro ⟨x, hx0, hx⟩
    refine ⟨Sum.elim x ((E • (1 : Matrix Q Q ℂ) - D)⁻¹ *ᵥ (C *ᵥ x)),
      (lowdin_ne_zero_iff C D E _ _ rfl).mpr hx0, ?_⟩
    exact (lowdin_eigenvector_iff A B C D E hE _ _).mpr ⟨hx, rfl⟩

/-! ### 2. Determinant (Schur complement) form -/

/-- **CR-03.4 (secular determinant factorizes).** If `E` is not an eigenvalue of `H_QQ`,
`det(E − H) = det(E − H_QQ) · det(E − H_eff(E))`. -/
theorem lowdin_det {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    (E • (1 : Matrix (P ⊕ Q) (P ⊕ Q) ℂ) - fromBlocks A B C D).det =
      (E • (1 : Matrix Q Q ℂ) - D).det * (E • (1 : Matrix P P ℂ) - effHam A B C D E).det := by
  have : Invertible (E • (1 : Matrix Q Q ℂ) - D) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hE)
  have hblk : E • (1 : Matrix (P ⊕ Q) (P ⊕ Q) ℂ) - fromBlocks A B C D =
      fromBlocks (E • 1 - A) (-B) (-C) (E • 1 - D) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply]
  rw [hblk, det_fromBlocks₂₂, invOf_eq_nonsing_inv, effHam]
  congr 2
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

/-- **CR-03.5 (spectrum).** If `E` is not an eigenvalue of `H_QQ`, then `E` is in the spectrum of
`H` iff it is in the spectrum of `H_eff(E)`. -/
theorem lowdin_spectrum_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    E ∈ spectrum ℂ (fromBlocks A B C D) ↔ E ∈ spectrum ℂ (effHam A B C D E) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, lowdin_det A B C D E hE, not_not, not_not,
    mul_eq_zero, or_iff_right hE]

/-! ### 3. Hermiticity -/

/-- **CR-03.6 (Hermiticity).** For a Hermitian Hamiltonian and a real energy `E`, the effective
Hamiltonian `H_eff(E)` is Hermitian. (No condition on `E` is needed: when `E` is an eigenvalue of
`H_QQ`, Mathlib's inverse is `0` and `H_eff(E) = H_PP`.) -/
theorem effHam_isHermitian {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (hH : (fromBlocks A B C D).IsHermitian) (E : ℝ) :
    (effHam A B C D (E : ℂ)).IsHermitian := by
  obtain ⟨hA, hBC, -, hD⟩ := isHermitian_fromBlocks_iff.mp hH
  have hR : ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ᴴ = ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hD.eq]
    simp
  unfold effHam
  rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hR, hA.eq, ← hBC,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ### 4. Energy dependence -/

/-- **CR-03.7 (energy dependence, resolvent identity).** For `E`, `E'` not eigenvalues of `H_QQ`,
`H_eff(E) − H_eff(E') = (E' − E) H_PQ (E − H_QQ)⁻¹ (E' − H_QQ)⁻¹ H_QP`. -/
theorem effHam_sub {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E E' : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0)
    (hE' : (E' • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    effHam A B C D E - effHam A B C D E' =
      (E' - E) • (B * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * (E' • (1 : Matrix Q Q ℂ) - D)⁻¹ * C) := by
  unfold effHam
  set R := (E • (1 : Matrix Q Q ℂ) - D)⁻¹
  set R' := (E' • (1 : Matrix Q Q ℂ) - D)⁻¹
  have hRl : R * (E • (1 : Matrix Q Q ℂ) - D) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE)
  have hRr : (E' • (1 : Matrix Q Q ℂ) - D) * R' = 1 :=
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE')
  -- R - R' = R ((E' - D) - (E - D)) R' = (E' - E) R R'
  have key : R - R' = (E' - E) • (R * R') := by
    calc R - R' = R * (E' • (1 : Matrix Q Q ℂ) - D) * R' - R * (E • (1 : Matrix Q Q ℂ) - D) * R' := by
          rw [Matrix.mul_assoc, hRr, hRl, Matrix.mul_one, Matrix.one_mul]
      _ = (E' - E) • (R * R') := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          simp only [sub_sub_sub_cancel_right, ← sub_smul, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul]
  rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, key]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **CR-03.8 (energy derivative).** If `E` is not an eigenvalue of `H_QQ`, every matrix entry of
`H_eff` is complex-differentiable at `E`, with
`d H_eff / dE = −H_PQ (E − H_QQ)⁻¹ (E − H_QQ)⁻¹ H_QP`. -/
theorem effHam_hasDerivAt {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) (i j : P) :
    HasDerivAt (fun E' => effHam A B C D E' i j)
      (-(B * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C) i j) E := by
  have hcont : Continuous fun E' : ℂ => E' • (1 : Matrix Q Q ℂ) - D := by fun_prop
  have hdetc : Continuous fun E' : ℂ => (E' • (1 : Matrix Q Q ℂ) - D).det := hcont.matrix_det
  have hRc : ContinuousAt (fun E' : ℂ => (E' • (1 : Matrix Q Q ℂ) - D)⁻¹) E := by
    refine ContinuousAt.comp (f := fun E' : ℂ => E' • (1 : Matrix Q Q ℂ) - D) ?_ hcont.continuousAt
    exact continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _ hE))
  have hev : ∀ᶠ E' in nhds E, (E' • (1 : Matrix Q Q ℂ) - D).det ≠ 0 :=
    hdetc.continuousAt.eventually_ne hE
  set g : ℂ → ℂ := fun E' =>
    -(B * (E' • (1 : Matrix Q Q ℂ) - D)⁻¹ * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C) i j
  have hg : ContinuousAt g E := by
    have hM : Continuous fun M : Matrix Q Q ℂ =>
        B * M * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
        continuous_const
    have : ContinuousAt (fun E' : ℂ =>
        B * (E' • (1 : Matrix Q Q ℂ) - D)⁻¹ * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C) E :=
      hM.continuousAt.comp hRc
    exact ((continuous_id.matrix_elem i j).continuousAt.comp this).neg
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with E' hE' hne
  have hne' : E' - E ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field]
  have := congrFun (congrFun (effHam_sub A B C D E' E hE' hE) i) j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]
  simp only [g]
  field_simp
  ring

/-- **CR-03.9 (the energy derivative is negative semidefinite away from poles).** For a Hermitian Hamiltonian
and real `E`, `H_PQ (E − H_QQ)⁻¹ (E − H_QQ)⁻¹ H_QP` is positive semidefinite, so the derivative
`d H_eff / dE` of CR-03.8 is negative semidefinite. -/
theorem effHam_coupling_posSemidef {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (hH : (fromBlocks A B C D).IsHermitian) (E : ℝ) :
    (B * ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ * ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ *
      C).PosSemidef := by
  obtain ⟨-, hBC, -, hD⟩ := isHermitian_fromBlocks_iff.mp hH
  have hR : ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ᴴ = ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hD.eq]
    simp
  have := posSemidef_conjTranspose_mul_self (((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ * C)
  rw [conjTranspose_mul, hR, ← hBC, conjTranspose_conjTranspose] at this
  rw [← hBC]
  simpa only [Matrix.mul_assoc] using this

end Coelestis.Correlation
