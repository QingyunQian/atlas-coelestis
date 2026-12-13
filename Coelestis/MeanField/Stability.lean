import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MF-07 · Hartree–Fock stability conditions (proof)

Proofs of the statements in `CoelestisStatements/MeanField/Stability.lean`, under the same names.
Catalogue id MF-07. The theory, the conventions and what is not covered are described in the
statement file.

**Proof sketch.**

1. `Uᵀ U = 1` and `Uᵀ M U = diag(A + B, A − B)` are block-matrix products
   (`Matrix.fromBlocks_multiply`) with the scalar `(1/√2)² = 1/2`.
2. Expanding `[x; y]ᵀ M [x; y] = xᵀAx + xᵀBy + yᵀBx + yᵀAy` with `Matrix.fromBlocks_mulVec` and
   bilinearity gives `½[x; y]ᵀ M [x; y] = ¼(x+y)ᵀ(A+B)(x+y) + ¼(x−y)ᵀ(A−B)(x−y)`; setting
   `x = y = κ` or `(x, y) = (u + v, u − v)` gives the real and complex reductions.
3. Positivity: if both `A ± B ⪰ 0`, the identity of step 2 is a sum of nonnegative terms.
   Conversely the test vectors `[κ; κ]` and `[κ; −κ]` isolate `4κᵀ(A+B)κ` and `4κᵀ(A−B)κ`.
   For definiteness, a nonzero `[x; y]` has `x + y ≠ 0` or `x − y ≠ 0`, so one term is positive.
4. Singlet and triplet: a sum of two independent forms is nonnegative everywhere exactly when each
   is (set the other argument to `0`).
-/

namespace Coelestis.MeanField

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The Hartree–Fock stability matrix `M = [[A, B], [B, A]]` on `ℝ^ι ⊕ ℝ^ι`. -/
def stabilityMatrix (A B : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A B B A

/-- The orthogonal change of basis `U = (1/√2) [[1, 1], [1, −1]]`. -/
noncomputable def stabilityRotation [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (1 / Real.sqrt 2) • Matrix.fromBlocks 1 1 1 (-1)

/-- The second-order energy change `½ [x; y]ᵀ M [x; y]` along the rotation parameters `(x, y)`. -/
noncomputable def secondOrderEnergy (A B : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  (1 / 2) * (Sum.elim x y ⬝ᵥ (stabilityMatrix A B *ᵥ Sum.elim x y))

/-- **MF-07.1 (orthogonality).** The change of basis `U` is orthogonal: `Uᵀ U = 1`. -/
theorem stabilityRotation_orthogonal [DecidableEq ι] :
    (stabilityRotation (ι := ι))ᵀ * stabilityRotation = 1 := by
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [stabilityRotation, transpose_smul, fromBlocks_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h2, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
  simp only [transpose_one, transpose_neg, Matrix.mul_one, Matrix.mul_neg, neg_neg]
  congr 1 <;> ext i j <;> rcases eq_or_ne i j with rfl | hij <;> simp [*] <;> norm_num

/-- **MF-07.1 (block diagonalization).** `Uᵀ M U = diag(A + B, A − B)`. -/
theorem stabilityMatrix_blockDiagonal [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    (stabilityRotation (ι := ι))ᵀ * stabilityMatrix A B * stabilityRotation =
      Matrix.fromBlocks (A + B) 0 0 (A - B) := by
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [stabilityRotation, transpose_smul, fromBlocks_transpose, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, h2, stabilityMatrix, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_smul]
  simp only [transpose_one, transpose_neg, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> ext i j <;> simp [Matrix.add_apply, Matrix.sub_apply] <;> ring

/-- **MF-07.1 (quadratic-form identity).**
`½ [x; y]ᵀ M [x; y] = ¼ (x+y)ᵀ(A+B)(x+y) + ¼ (x−y)ᵀ(A−B)(x−y)`. -/
theorem secondOrderEnergy_eq (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    secondOrderEnergy A B x y =
      (1 / 4) * ((x + y) ⬝ᵥ ((A + B) *ᵥ (x + y))) +
        (1 / 4) * ((x - y) ⬝ᵥ ((A - B) *ᵥ (x - y))) := by
  simp only [secondOrderEnergy, stabilityMatrix, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub,
    dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]
  ring

/-- **MF-07.3 (real rotations).** Along a real rotation `x = y = κ` the second-order energy is
`κᵀ (A + B) κ`, i.e. `½ [κ; κ]ᵀ M [κ; κ] = κᵀ (A + B) κ`. -/
theorem secondOrderEnergy_real (A B : Matrix ι ι ℝ) (κ : ι → ℝ) :
    secondOrderEnergy A B κ κ = κ ⬝ᵥ ((A + B) *ᵥ κ) := by
  rw [secondOrderEnergy_eq]
  simp only [sub_self, mulVec_zero, dotProduct_zero, mul_zero, add_zero, ← two_smul ℝ κ,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **Complex rotations in real coordinates.** At `(x, y) = (u + v, u − v)` the second-order
energy is `uᵀ(A+B)u + vᵀ(A−B)v`, the value for the complex rotation `κ = u + i v`. -/
theorem secondOrderEnergy_complex (A B : Matrix ι ι ℝ) (u v : ι → ℝ) :
    secondOrderEnergy A B (u + v) (u - v) =
      u ⬝ᵥ ((A + B) *ᵥ u) + v ⬝ᵥ ((A - B) *ᵥ v) := by
  rw [secondOrderEnergy_eq]
  have hp : u + v + (u - v) = (2 : ℝ) • u := by rw [two_smul]; abel
  have hm : u + v - (u - v) = (2 : ℝ) • v := by rw [two_smul]; abel
  simp only [hp, hm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Quadratic form of the stability matrix on a vector of `ℝ^(ι ⊕ ι)`. -/
private theorem stabilityMatrix_form (A B : Matrix ι ι ℝ) (w : ι ⊕ ι → ℝ) :
    w ⬝ᵥ (stabilityMatrix A B *ᵥ w) =
      2 * secondOrderEnergy A B (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  rw [secondOrderEnergy, Sum.elim_comp_inl_inr]
  ring

omit [Fintype ι] in
private theorem stabilityMatrix_isHermitian {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (stabilityMatrix A B).IsHermitian :=
  IsHermitian.fromBlocks hA hB hA

/-- **MF-07.2 (stability criterion).** For symmetric `A`, `B`, the stability matrix is positive
semidefinite iff `A + B` and `A − B` both are. -/
theorem stabilityMatrix_posSemidef_iff (A B : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (stabilityMatrix A B).PosSemidef ↔ (A + B).PosSemidef ∧ (A - B).PosSemidef := by
  simp only [posSemidef_iff_dotProduct_mulVec, stabilityMatrix_form, star_trivial,
    stabilityMatrix_isHermitian hA hB, hA.add hB, hA.sub hB, true_and]
  constructor
  · intro hM
    refine ⟨fun κ => ?_, fun κ => ?_⟩
    · have h := hM (Sum.elim κ κ)
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, secondOrderEnergy_real] at h
      linarith
    · have h := hM (Sum.elim κ (-κ))
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, secondOrderEnergy_eq] at h
      simp only [add_neg_cancel, mulVec_zero, dotProduct_zero, mul_zero, zero_add,
        sub_neg_eq_add, ← two_smul ℝ κ, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at h
      nlinarith
  · rintro ⟨hP, hQ⟩ w
    rw [secondOrderEnergy_eq]
    have := hP (w ∘ Sum.inl + w ∘ Sum.inr)
    have := hQ (w ∘ Sum.inl - w ∘ Sum.inr)
    positivity

/-- **MF-07.2 (strict version).** For symmetric `A`, `B`, the stability matrix is positive
definite iff `A + B` and `A − B` both are. -/
theorem stabilityMatrix_posDef_iff (A B : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (stabilityMatrix A B).PosDef ↔ (A + B).PosDef ∧ (A - B).PosDef := by
  simp only [posDef_iff_dotProduct_mulVec, stabilityMatrix_form, star_trivial,
    stabilityMatrix_isHermitian hA hB, hA.add hB, hA.sub hB, true_and]
  constructor
  · intro hM
    refine ⟨fun κ hκ => ?_, fun κ hκ => ?_⟩
    · have h := hM (x := Sum.elim κ κ) (by
        intro h0; exact hκ (by ext i; simpa using congrFun h0 (Sum.inl i)))
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, secondOrderEnergy_real] at h
      linarith
    · have h := hM (x := Sum.elim κ (-κ)) (by
        intro h0; exact hκ (by ext i; simpa using congrFun h0 (Sum.inl i)))
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, secondOrderEnergy_eq] at h
      simp only [add_neg_cancel, mulVec_zero, dotProduct_zero, mul_zero, zero_add,
        sub_neg_eq_add, ← two_smul ℝ κ, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at h
      nlinarith
  · rintro ⟨hP, hQ⟩ w hw
    rw [secondOrderEnergy_eq]
    have hP' : ∀ v, 0 ≤ v ⬝ᵥ ((A + B) *ᵥ v) := fun v => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (hP hv).le
    have hQ' : ∀ v, 0 ≤ v ⬝ᵥ ((A - B) *ᵥ v) := fun v => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (hQ hv).le
    by_cases hsum : w ∘ Sum.inl + w ∘ Sum.inr = 0
    · have hdiff : w ∘ Sum.inl - w ∘ Sum.inr ≠ 0 := by
        intro hd
        apply hw
        ext (i | i)
        · have h1 := congrFun hsum i
          have h2 := congrFun hd i
          simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Pi.zero_apply] at h1 h2
          simp only [Pi.zero_apply]; linarith
        · have h1 := congrFun hsum i
          have h2 := congrFun hd i
          simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Pi.zero_apply] at h1 h2
          simp only [Pi.zero_apply]; linarith
      have := hQ hdiff
      have := hP' (w ∘ Sum.inl + w ∘ Sum.inr)
      nlinarith
    · have := hP hsum
      have := hQ' (w ∘ Sum.inl - w ∘ Sum.inr)
      nlinarith

/-- **MF-07.3 (real stability).** For symmetric `A`, `B`, the second-order energy is nonnegative
along every real rotation iff `A + B ⪰ 0`. -/
theorem real_stability_iff (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∀ κ : ι → ℝ, 0 ≤ secondOrderEnergy A B κ κ) ↔ (A + B).PosSemidef := by
  simp only [secondOrderEnergy_real, posSemidef_iff_dotProduct_mulVec, star_trivial,
    hA.add hB, true_and]

/-- **MF-07.4 (singlet and triplet channels).** For symmetric singlet blocks `A_S`, `B_S` and
triplet blocks `A_T`, `B_T`, the second-order energy of the real rotations of an RHF reference,
split into independent singlet `κS` and triplet `κT` parts, is nonnegative iff `A_S + B_S ⪰ 0`
(real RHF → real RHF) and `A_T + B_T ⪰ 0` (real RHF → real UHF, triplet). -/
theorem singlet_triplet_real_stability_iff (AS BS AT BT : Matrix ι ι ℝ)
    (hAS : AS.IsHermitian) (hBS : BS.IsHermitian) (hAT : AT.IsHermitian) (hBT : BT.IsHermitian) :
    (∀ κS κT : ι → ℝ, 0 ≤ secondOrderEnergy AS BS κS κS + secondOrderEnergy AT BT κT κT) ↔
      (AS + BS).PosSemidef ∧ (AT + BT).PosSemidef := by
  rw [← real_stability_iff AS BS hAS hBS, ← real_stability_iff AT BT hAT hBT]
  constructor
  · intro h
    refine ⟨fun κ => ?_, fun κ => ?_⟩
    · simpa [secondOrderEnergy_real] using h κ 0
    · simpa [secondOrderEnergy_real] using h 0 κ
  · rintro ⟨hS, hT⟩ κS κT
    exact add_nonneg (hS κS) (hT κT)

end Coelestis.MeanField
