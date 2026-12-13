import Coelestis.Relativistic.DiracSpectrum
import Physlib.Relativity.Fermions.Dirac.GammaMatrices

/-!
# Tests for RQ-02 · Free Dirac Hamiltonian in momentum space

1. **The hypotheses can hold together**: for `c = m = 1` and `p = 0`, `E_p = 1 > 0`, so the
   two-dimensional eigenspace theorems apply.
2. **Known answers**: `E_p = 1` at rest with `c = m = 1`; `E_p = 5` for `c = 1`, `m = 0` and
   `p = (3, 4, 0)`. At rest `H(0) = m c² β`, and `(1, 0, 0, 0)` is an eigenvector for `+1`.
3. **Relation to physlib (RQ-01)**: physlib's gamma matrices are in the chiral representation. With
   `β' = γ⁰` and `αᵢ' = γ⁰γⁱ` built from `Fermion.Dirac.gamma_toMatrix`, the explicit invertible
   matrix `V = [[1, −1], [1, 1]] ⊗ 1₂` (with `V Vᵀ = 2`) intertwines the two representations:
   `V β = β' V` and `V αᵢ = αᵢ' V`.
-/

namespace Coelestis.Relativistic.Test

open Matrix Complex Module Module.End

private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

/-- Known answer: at rest with `c = m = 1`, `E_p = 1`. -/
theorem diracEnergy_rest : diracEnergy 1 1 0 = 1 := by
  simp [diracEnergy]

/-- Test 1: the hypothesis `E_p > 0` holds, and both eigenspaces are two-dimensional. -/
example : 0 < diracEnergy 1 1 0 ∧
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian 1 1 0)) 1) = 2 ∧
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian 1 1 0)) (-1)) = 2 := by
  have hE : 0 < diracEnergy 1 1 0 := by rw [diracEnergy_rest]; exact one_pos
  have h1 := finrank_eigenspace_diracEnergy 1 1 0 hE
  have h2 := finrank_eigenspace_neg_diracEnergy 1 1 0 hE
  rw [diracEnergy_rest, Complex.ofReal_one] at h1 h2
  exact ⟨hE, h1, h2⟩

/-- Test 2: a massless particle with momentum `(3, 4, 0)` and `c = 1` has `E_p = 5`. -/
example : diracEnergy 1 0 !₂[3, 4, 0] = 5 := by
  rw [diracEnergy, norm_sq_eq]
  rw [show (1 : ℝ) ^ 2 * ((!₂[(3 : ℝ), 4, 0]) 0 ^ 2 + (!₂[(3 : ℝ), 4, 0]) 1 ^ 2 +
      (!₂[(3 : ℝ), 4, 0]) 2 ^ 2) + 0 ^ 2 * 1 ^ 4 = 5 ^ 2 by simp; norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 2: at rest, `H(0) = m c² β`. -/
example (c m : ℝ) : diracHamiltonian c m 0 = ((m * c ^ 2 : ℝ) : ℂ) • diracBeta := by
  simp [diracHamiltonian]

/-- Test 2: at rest with `c = m = 1`, `(1, 0, 0, 0)` is an eigenvector for `+1`. -/
example : (1 : ℂ) • ![(1 : ℂ), 0, 0, 0] =
    Matrix.toLin' (diracHamiltonian 1 1 0) ![(1 : ℂ), 0, 0, 0] := by
  ext k
  fin_cases k <;> simp [diracHamiltonian, diracBeta, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ### Relation to physlib's chiral gamma matrices -/

open Fermion

/-- Physlib's `γ^μ` as explicit `4 × 4` matrices in the chiral basis. -/
noncomputable def γ (μ : Fin 1 ⊕ Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix Dirac.chiralBasis Dirac.chiralBasis (Dirac.gamma μ)

/-- Change of basis from the Dirac to the chiral representation, up to the factor `1/√2`. -/
def V : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, -1, 0; 0, 1, 0, -1; 1, 0, 1, 0; 0, 1, 0, 1]

/-- `V` is invertible: `V Vᵀ = 2 · 1`. -/
example : V * Vᵀ = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- `β = γ⁰` up to the change of basis. -/
example : V * diracBeta = γ (Sum.inl 0) * V := by
  rw [γ, Dirac.gamma_toMatrix]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [V, diracBeta, Matrix.mul_apply, Fin.sum_univ_four]

/-- `α₁ = γ⁰γ¹` up to the change of basis. -/
example : V * diracAlpha 0 = (γ (Sum.inl 0) * γ (Sum.inr 0)) * V := by
  rw [γ, γ, Dirac.gamma_toMatrix, Dirac.gamma_toMatrix]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [V, diracAlpha, Matrix.mul_apply, Fin.sum_univ_four]

/-- `α₂ = γ⁰γ²` up to the change of basis. -/
example : V * diracAlpha 1 = (γ (Sum.inl 0) * γ (Sum.inr 1)) * V := by
  rw [γ, γ, Dirac.gamma_toMatrix, Dirac.gamma_toMatrix]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [V, diracAlpha, Matrix.mul_apply, Fin.sum_univ_four]

/-- `α₃ = γ⁰γ³` up to the change of basis. -/
example : V * diracAlpha 2 = (γ (Sum.inl 0) * γ (Sum.inr 2)) * V := by
  rw [γ, γ, Dirac.gamma_toMatrix, Dirac.gamma_toMatrix]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [V, diracAlpha, Matrix.mul_apply, Fin.sum_univ_four]

end Coelestis.Relativistic.Test
