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
  sorry

/-- Each eigenspace has even complex dimension and time reversal sends each nonzero
eigenvector to a nonzero orthogonal eigenvector at the same eigenvalue. -/
theorem kramers_eigenspace [FiniteDimensional ℂ V]
    (F : Module.End ℂ V) (hF : F.IsSymmetric) (T : V →ₗᵢ⋆[ℂ] V)
    (hSq : ∀ v, T (T v) = -v) (hComm : ∀ v, F (T v) = T (F v)) (μ : ℂ) :
    Even (finrank ℂ (F.eigenspace μ)) ∧
      ∀ v, v ∈ F.eigenspace μ → v ≠ 0 →
        T v ∈ F.eigenspace μ ∧ T v ≠ 0 ∧ ⟪v, T v⟫_ℂ = 0 := by
  sorry

end Coelestis.Relativistic
