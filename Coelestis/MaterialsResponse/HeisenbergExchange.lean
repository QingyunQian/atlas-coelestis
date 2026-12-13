import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# MR-07 · Heisenberg exchange on two spins (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/HeisenbergExchange.lean`,
under the same names. Catalogue id MR-07.

**Proof sketch.** `P = (1 + σ₁ · σ₂)/2` is checked entry by entry on the 16 entries of the
`4 × 4` matrices. Solving gives `σ₁ · σ₂ = 2P − 1`, so `P v = ±v` gives `σ₁ · σ₂ v = v` or `−3 v`.
The Heisenberg form follows by substituting `P = (1 + 4 S₁ · S₂)/2` and collecting coefficients.
-/

namespace Coelestis.MaterialsResponse

open Matrix
open scoped Kronecker

/-- Basis labels of two spin-½ sites, `ℂ² ⊗ ℂ²`: the pair `(s₁, s₂)`. -/
abbrev TwoSpin := Fin 2 × Fin 2

/-- Pauli matrix `σˣ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σʸ`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σᶻ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `σ₁ · σ₂ = Σₐ σᵃ ⊗ σᵃ` on two spins (Kronecker product). -/
def sigmaDot : Matrix TwoSpin TwoSpin ℂ :=
  pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ

/-- `S₁ · S₂` with spin operators `S = σ / 2` (units `ħ = 1`). -/
noncomputable def spinDot : Matrix TwoSpin TwoSpin ℂ := (1 / 4 : ℂ) • sigmaDot

/-- The exchange (swap) operator `P |s₁ s₂⟩ = |s₂ s₁⟩`. -/
def swapOp : Matrix TwoSpin TwoSpin ℂ := fun p q => if p = q.swap then 1 else 0

/-- `P` exchanges the two spin labels of a vector. -/
theorem swapOp_mulVec (v : TwoSpin → ℂ) : swapOp *ᵥ v = fun p => v p.swap := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [mulVec, dotProduct, swapOp, Fintype.sum_prod_type]

/-- **Dirac exchange identity.** `P = (1 + σ₁ · σ₂) / 2`. -/
theorem swapOp_eq : swapOp = (1 / 2 : ℂ) • (1 + sigmaDot) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapOp, sigmaDot, pauliX, pauliY, pauliZ, kroneckerMap_apply] <;> norm_num

/-- `σ₁ · σ₂ = 2P − 1`, the exchange identity solved for `σ₁ · σ₂`. -/
private theorem sigmaDot_eq_swap : sigmaDot = (2 : ℂ) • swapOp - 1 := by
  rw [swapOp_eq, smul_smul]; norm_num

/-- **Triplet.** On a vector symmetric under exchange, `σ₁ · σ₂` has eigenvalue `1`. -/
theorem sigmaDot_mulVec_of_symm (v : TwoSpin → ℂ) (hSym : swapOp *ᵥ v = v) :
    sigmaDot *ᵥ v = v := by
  rw [sigmaDot_eq_swap, sub_mulVec, smul_mulVec, hSym, one_mulVec, two_smul]; abel

/-- **Singlet.** On a vector antisymmetric under exchange, `σ₁ · σ₂` has eigenvalue `−3`. -/
theorem sigmaDot_mulVec_of_antisymm (v : TwoSpin → ℂ) (hAnti : swapOp *ᵥ v = -v) :
    sigmaDot *ᵥ v = (-3 : ℂ) • v := by
  rw [sigmaDot_eq_swap, sub_mulVec, smul_mulVec, hAnti, one_mulVec]
  funext p; simp; ring

/-- **Heisenberg form.** The exchange Hamiltonian with triplet energy `Et` and singlet energy
`Es`, `H = ((Es + Et)/2) 1 + ((Et − Es)/2) P`, equals `((Es + 3 Et)/4) 1 − J S₁ · S₂` with
`J = Es − Et`. -/
theorem exchange_eq_heisenberg (Es Et : ℝ) :
    ((Es + Et) / 2 : ℝ) • (1 : Matrix TwoSpin TwoSpin ℂ) + ((Et - Es) / 2 : ℝ) • swapOp =
      ((Es + 3 * Et) / 4 : ℝ) • (1 : Matrix TwoSpin TwoSpin ℂ) - (Es - Et : ℝ) • spinDot := by
  simp only [spinDot, swapOp_eq]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

end Coelestis.MaterialsResponse
