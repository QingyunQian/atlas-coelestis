import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# MR-07 · Heisenberg exchange on two spins (statement)

**Theory.** For two spin-½ particles the operator `P` that exchanges the two spins is
`P = (1 + σ₁ · σ₂) / 2` (Dirac). Hence `σ₁ · σ₂` has eigenvalue `1` on the exchange-symmetric
(triplet) subspace and `−3` on the antisymmetric (singlet) subspace. An exchange interaction
that gives the triplet energy `Et` and the singlet energy `Es`, written `a 1 + b P`, is therefore
the Heisenberg form `const − J S₁ · S₂` with spin `S = σ / 2` and `J = Es − Et`
(`J > 0`: triplet lower, ferromagnetic).

**Setting.** Finite-dimensional: `ℂ² ⊗ ℂ²` as `4 × 4` complex matrices indexed by
`Fin 2 × Fin 2`, with `σ₁ · σ₂ = Σₐ σᵃ ⊗ σᵃ` (Kronecker product) and explicit Pauli matrices.
`P` is defined by its matrix entries, `P (s₁, s₂) (t₁, t₂) = δ(s₁, t₂) δ(s₂, t₁)`.
Triplet and singlet are characterized by the explicit hypotheses `P v = v` and `P v = −v`;
energies `Es`, `Et` are real; `ħ = 1`.

**Not covered here.** Where the energies come from (the direct and exchange Coulomb integrals of
the Heitler–London picture), spins larger than ½, more than two sites, and lattice Heisenberg
models (MR-09 builds on this entry).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/HeisenbergExchange.lean` under the same names.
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
  sorry

/-- **Dirac exchange identity.** `P = (1 + σ₁ · σ₂) / 2`. -/
theorem swapOp_eq : swapOp = (1 / 2 : ℂ) • (1 + sigmaDot) := by
  sorry

/-- **Triplet.** On a vector symmetric under exchange, `σ₁ · σ₂` has eigenvalue `1`. -/
theorem sigmaDot_mulVec_of_symm (v : TwoSpin → ℂ) (hSym : swapOp *ᵥ v = v) :
    sigmaDot *ᵥ v = v := by
  sorry

/-- **Singlet.** On a vector antisymmetric under exchange, `σ₁ · σ₂` has eigenvalue `−3`. -/
theorem sigmaDot_mulVec_of_antisymm (v : TwoSpin → ℂ) (hAnti : swapOp *ᵥ v = -v) :
    sigmaDot *ᵥ v = (-3 : ℂ) • v := by
  sorry

/-- **Heisenberg form.** The exchange Hamiltonian with triplet energy `Et` and singlet energy
`Es`, `H = ((Es + Et)/2) 1 + ((Et − Es)/2) P`, equals `((Es + 3 Et)/4) 1 − J S₁ · S₂` with
`J = Es − Et`. -/
theorem exchange_eq_heisenberg (Es Et : ℝ) :
    ((Es + Et) / 2 : ℝ) • (1 : Matrix TwoSpin TwoSpin ℂ) + ((Et - Es) / 2 : ℝ) • swapOp =
      ((Es + 3 * Et) / 4 : ℝ) • (1 : Matrix TwoSpin TwoSpin ℂ) - (Es - Et : ℝ) • spinDot := by
  sorry

end Coelestis.MaterialsResponse
