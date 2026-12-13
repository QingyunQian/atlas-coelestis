import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# CB-01 · Minimal-basis LCAO secular problem for H₂⁺

At fixed internuclear separation, take two normalized, linearly independent real
atomic orbitals exchanged by the site symmetry. In this basis the electronic
Hamiltonian has common diagonal element `α` and common off-diagonal element `β`.
The overlap matrix has diagonal `1` and common off-diagonal `S`, with `-1 < S < 1`.

Adding and subtracting the two rows of `Hc = E Gc` separates the symmetric and
antisymmetric combinations. The results concern the projected electronic problem
and give coefficient directions without fixing their normalization. They do not
evaluate the molecular integrals or establish the ordering of the two levels.
-/

namespace Coelestis.Bonding

open scoped Matrix

/-- A real two-site matrix invariant under exchanging the two basis orbitals. -/
def lcaoTwoSiteMatrix (diagonal coupling : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![diagonal, coupling; coupling, diagonal]

/-- The in-phase and out-of-phase coefficient vectors solve the secular equation
with their respective generalized eigenvalues. -/
theorem lcao_h2plus_eigenpairs (α β S : ℝ) (hLower : -1 < S) (hUpper : S < 1) :
    lcaoTwoSiteMatrix α β *ᵥ ![1, 1] =
        ((α + β) / (1 + S)) • (lcaoTwoSiteMatrix 1 S *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix α β *ᵥ ![1, -1] =
        ((α - β) / (1 - S)) • (lcaoTwoSiteMatrix 1 S *ᵥ ![1, -1]) := by
  sorry

/-- Every real generalized eigenvalue is one of the two symmetry values, including
when the two values coincide. -/
theorem lcao_h2plus_energy_iff (α β S E : ℝ) (hLower : -1 < S) (hUpper : S < 1) :
    (∃ c : Fin 2 → ℝ, c ≠ 0 ∧ lcaoTwoSiteMatrix α β *ᵥ c =
      E • (lcaoTwoSiteMatrix 1 S *ᵥ c)) ↔
    E = (α + β) / (1 + S) ∨ E = (α - β) / (1 - S) := by
  sorry

end Coelestis.Bonding
