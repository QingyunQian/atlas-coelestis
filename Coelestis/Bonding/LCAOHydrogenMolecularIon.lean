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
  have hPlus : (1 + S) ≠ 0 := (by linarith : 0 < 1 + S).ne'
  have hMinus : (1 - S) ≠ 0 := (sub_pos.mpr hUpper).ne'
  constructor <;> ext i <;> fin_cases i <;>
    simp [lcaoTwoSiteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Every real generalized eigenvalue is one of the two symmetry values, including
when the two values coincide. -/
theorem lcao_h2plus_energy_iff (α β S E : ℝ) (hLower : -1 < S) (hUpper : S < 1) :
    (∃ c : Fin 2 → ℝ, c ≠ 0 ∧ lcaoTwoSiteMatrix α β *ᵥ c =
      E • (lcaoTwoSiteMatrix 1 S *ᵥ c)) ↔
    E = (α + β) / (1 + S) ∨ E = (α - β) / (1 - S) := by
  constructor
  · rintro ⟨c, hc, hEq⟩
    have hRowA : α * c 0 + β * c 1 = E * (c 0 + S * c 1) := by
      simpa [lcaoTwoSiteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hEq 0
    have hRowB : β * c 0 + α * c 1 = E * (S * c 0 + c 1) := by
      simpa [lcaoTwoSiteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hEq 1
    by_cases hEven : c 0 + c 1 = 0
    · have hOdd : c 0 - c 1 ≠ 0 := by
        intro hDiff
        apply hc
        ext i
        fin_cases i
        · change c 0 = 0
          linarith
        · change c 1 = 0
          linarith
      have h : (α - β - E * (1 - S)) * (c 0 - c 1) = 0 := by
        linear_combination hRowA - hRowB
      right
      apply (eq_div_iff (sub_pos.mpr hUpper).ne').mpr
      exact (sub_eq_zero.mp (Or.resolve_right (mul_eq_zero.mp h) hOdd)).symm
    · have h : (α + β - E * (1 + S)) * (c 0 + c 1) = 0 := by
        linear_combination hRowA + hRowB
      left
      apply (eq_div_iff ((by linarith : 0 < 1 + S).ne')).mpr
      exact (sub_eq_zero.mp (Or.resolve_right (mul_eq_zero.mp h) hEven)).symm
  · intro h
    obtain ⟨hEven, hOdd⟩ := lcao_h2plus_eigenpairs α β S hLower hUpper
    rcases h with rfl | rfl
    · exact ⟨![1, 1], fun hz => by simpa using congrFun hz 0, hEven⟩
    · exact ⟨![1, -1], fun hz => by simpa using congrFun hz 0, hOdd⟩

end Coelestis.Bonding
