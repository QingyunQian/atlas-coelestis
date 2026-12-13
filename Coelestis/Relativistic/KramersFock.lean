import QM.Finite.Kramers
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# RQ-11 · Kramers-restricted Fock matrix

On a finite-dimensional complex inner-product space, assume the Fock operator is symmetric
and commutes with a conjugate-linear isometry whose square is minus the identity. In a given
orthonormal basis of Kramers pairs, the matrix has quaternion block form. Every eigenspace
has even dimension, and each nonzero eigenvector has a nonzero orthogonal partner in that
eigenspace. This is the operator-level symmetry result, with no construction of a DHF Fock
operator from a density or of the paired basis.

The proof uses polarization for antiunitarity, the symmetry of the inner-product matrix,
and lean_dft's even-dimension theorem (SY-11.1).
-/

namespace Coelestis.Relativistic

open Matrix Module
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem inner_timeReversal (T : V →ₗᵢ⋆[ℂ] V) (x y : V) :
    ⟪T x, T y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hI : T (Complex.I • y) = -Complex.I • T y := by
    simpa using T.map_smulₛₗ Complex.I y
  have hAdd : T x + Complex.I • T y = T (x - Complex.I • y) := by
    rw [T.map_sub, hI, neg_smul, sub_neg_eq_add]
  have hSub : T x - Complex.I • T y = T (x + Complex.I • y) := by
    rw [T.map_add, hI, neg_smul, sub_eq_add_neg]
  apply Complex.ext
  · rw [Complex.conj_re]
    change RCLike.re ⟪T x, T y⟫_ℂ = RCLike.re ⟪x, y⟫_ℂ
    simp only [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← T.map_add x y, ← T.map_sub x y, T.norm_map]
  · rw [Complex.conj_im]
    change RCLike.im ⟪T x, T y⟫_ℂ = -RCLike.im ⟪x, y⟫_ℂ
    rw [im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
    change (‖T x - Complex.I • T y‖ * ‖T x - Complex.I • T y‖ -
      ‖T x + Complex.I • T y‖ * ‖T x + Complex.I • T y‖) / 4 =
      -((‖x - Complex.I • y‖ * ‖x - Complex.I • y‖ -
      ‖x + Complex.I • y‖ * ‖x + Complex.I • y‖) / 4)
    rw [hSub, hAdd]
    simp only [T.norm_map]
    ring

/-- A symmetric Fock operator commuting with time reversal has matrix
`[[A, B], [-conj B, conj A]]` in a given orthonormal Kramers-paired basis, with
`Aᴴ = A` and `Bᵀ = -B`. The left and right copies of the basis index label paired states. -/
theorem kramers_fock_blocks {ι : Type*} [Fintype ι]
    (F : Module.End ℂ V) (hF : F.IsSymmetric) (T : V →ₗᵢ⋆[ℂ] V)
    (hSq : ∀ v, T (T v) = -v) (hComm : ∀ v, F (T v) = T (F v))
    (b : OrthonormalBasis (ι ⊕ ι) ℂ V)
    (hPair : ∀ i, b (Sum.inr i) = T (b (Sum.inl i))) :
    let A : Matrix ι ι ℂ := fun i j => ⟪b (Sum.inl i), F (b (Sum.inl j))⟫_ℂ
    let B : Matrix ι ι ℂ := fun i j => ⟪b (Sum.inl i), F (b (Sum.inr j))⟫_ℂ
    (fun i j => ⟪b i, F (b j)⟫_ℂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) =
        Matrix.fromBlocks A B (-(B.map conj)) (A.map conj) ∧
      A.IsHermitian ∧ Bᵀ = -B := by
  dsimp only
  have hLower (i j : ι) :
      ⟪b (Sum.inr i), F (b (Sum.inl j))⟫_ℂ =
        -conj ⟪b (Sum.inl i), F (b (Sum.inr j))⟫_ℂ := by
    have h := inner_timeReversal T (b (Sum.inl i)) (F (b (Sum.inr j)))
    rw [← hComm, hPair j, hSq, map_neg, inner_neg_right, ← hPair i] at h
    simpa only [neg_neg, ← hPair j] using congrArg Neg.neg h
  refine ⟨?_, ?_, ?_⟩
  · ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hLower i j
    · change ⟪b (Sum.inr i), F (b (Sum.inr j))⟫_ℂ =
        conj ⟪b (Sum.inl i), F (b (Sum.inl j))⟫_ℂ
      rw [hPair i, hPair j, hComm, inner_timeReversal]
  · apply Matrix.IsHermitian.ext
    intro i j
    change conj ⟪b (Sum.inl j), F (b (Sum.inl i))⟫_ℂ =
      ⟪b (Sum.inl i), F (b (Sum.inl j))⟫_ℂ
    rw [inner_conj_symm, hF]
  · ext i j
    change ⟪b (Sum.inl j), F (b (Sum.inr i))⟫_ℂ =
      -⟪b (Sum.inl i), F (b (Sum.inr j))⟫_ℂ
    rw [← hF, ← inner_conj_symm, hLower, map_neg]
    rw [Complex.conj_conj]

/-- Each eigenspace has even complex dimension and time reversal sends each nonzero
eigenvector to a nonzero orthogonal eigenvector at the same eigenvalue. -/
theorem kramers_eigenspace [FiniteDimensional ℂ V]
    (F : Module.End ℂ V) (hF : F.IsSymmetric) (T : V →ₗᵢ⋆[ℂ] V)
    (hSq : ∀ v, T (T v) = -v) (hComm : ∀ v, F (T v) = T (F v)) (μ : ℂ) :
    Even (finrank ℂ (F.eigenspace μ)) ∧
      ∀ v, v ∈ F.eigenspace μ → v ≠ 0 →
        T v ∈ F.eigenspace μ ∧ T v ≠ 0 ∧ ⟪v, T v⟫_ℂ = 0 := by
  refine ⟨QM.Finite.kramers_even_finrank F hF T.toLinearMap hSq hComm μ, ?_⟩
  intro v hMem hNonzero
  refine ⟨?_, ?_, ?_⟩
  · have hμ := hF.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hMem, hNonzero⟩)
    rw [Module.End.mem_eigenspace_iff, hComm, Module.End.mem_eigenspace_iff.mp hMem,
      map_smulₛₗ, hμ]
  · intro hZero
    exact hNonzero (T.injective (hZero.trans T.map_zero.symm))
  · have h := inner_timeReversal T (T v) v
    rw [hSq, inner_neg_left, inner_conj_symm] at h
    linear_combination (-1 / 2 : ℂ) * h

end Coelestis.Relativistic
