import Coelestis.QuantumFoundations.WignerTwoNPlusOne

/-!
# Tests for QM-08 · Wigner's 2n+1 rule

1. **The hypotheses can hold together** (the statements are not vacuous): a two-level system with
   a gap and a Hermitian perturbation has a solution of the all-order Rayleigh–Schrödinger
   equations (QM-08.1).
2. **Known answer**: for `H₀ = diag(0, 2)` and `V = [[1, 1], [1, 3]]` (reference level `0`) the
   corrections are `E⁽¹⁾ = 1`, `ψ⁽¹⁾ = (0, −1/2)`, `E⁽²⁾ = −1/2`, `E⁽³⁾ = 1/2`. `E⁽³⁾` is computed
   three ways: by unfolding the recursion (`(V ψ⁽²⁾)_g`), from `ψ⁽¹⁾` alone by the 2n+1 rule
   (`⟨ψ⁽¹⁾|V − E⁽¹⁾|ψ⁽¹⁾⟩`), and by the sum-over-states formula. The textbook two-level value is
   `|V₀₁|² (V₁₁ − V₀₀) / Δ² = 1 · 2 / 4`.
3. **Unfolded instances** of the general rule: `E⁽⁴⁾` and `E⁽⁵⁾` written out term by term.
-/

namespace Coelestis.QuantumFoundations.Test

open Matrix FQChem.StatePrep.PerturbationTheory

/-- Unperturbed energies `0, 2`. -/
def e₂ : Fin 2 → ℝ := ![0, 2]

/-- A real symmetric perturbation. -/
def V₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 3]

theorem e₂_nondegenerate : Nondegenerate e₂ 0 := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · simp [e₂]

theorem V₂_hermitian : V₂.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V₂, conjTranspose_apply]

/-- Test 1: the hypotheses of the 2n+1 theorems are satisfiable together. -/
example : ∃ (ψ : ℕ → Fin 2 → ℂ) (E : ℕ → ℂ),
    RSEquations e₂ V₂ 0 ψ E ∧ V₂.IsHermitian ∧ Nondegenerate e₂ 0 :=
  ⟨_, _, rsEquations_rsState e₂ V₂ 0 e₂_nondegenerate, V₂_hermitian, e₂_nondegenerate⟩

/-- The first-order state `ψ⁽¹⁾ = (0, V₁₀ / (e₀ − e₁)) = (0, −1/2)`. -/
theorem psi1 : rsState e₂ V₂ 0 1 = ![0, -1 / 2] := by
  funext i
  rw [rsState]
  fin_cases i <;> simp [rsState, V₂, e₂, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- The second-order state `ψ⁽²⁾ = (0, [(Vψ⁽¹⁾)₁ − E⁽¹⁾ψ⁽¹⁾₁] / (e₀ − e₁)) = (0, 1/2)`. -/
theorem psi2 : rsState e₂ V₂ 0 2 = ![0, 1 / 2] := by
  funext i
  rw [rsState]
  fin_cases i
  · simp
  · simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero]
    rw [psi1, show rsState e₂ V₂ 0 0 = Pi.single 0 1 by rw [rsState]]
    simp [V₂, e₂, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- Test 2a: `E⁽³⁾ = (V ψ⁽²⁾)₀ = 1/2`, straight from the recursion. -/
theorem E3_direct : rsEnergy e₂ V₂ 0 3 = 1 / 2 := by
  rw [rsEnergy, psi2]
  simp [V₂, mulVec, dotProduct, Fin.sum_univ_two]

/-- Test 2b: the same `E⁽³⁾` from `ψ⁽¹⁾` alone by the 2n+1 rule (QM-08.9). -/
example : rsEnergy e₂ V₂ 0 3 = 1 / 2 := by
  rw [wigner_third_order e₂ V₂ 0 V₂_hermitian _ _ (rsEquations_rsState e₂ V₂ 0 e₂_nondegenerate),
    psi1, show rsEnergy e₂ V₂ 0 1 = 1 by
      rw [rsEnergy, show rsState e₂ V₂ 0 0 = Pi.single 0 1 by rw [rsState]]; simp [V₂]]
  simp [V₂, mulVec, dotProduct, Fin.sum_univ_two]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  norm_num

/-- Test 2c: the same `E⁽³⁾` from the sum-over-states formula (QM-08.11). -/
example : rsEnergy e₂ V₂ 0 3 = 1 / 2 := by
  rw [thirdOrder_sumOverStates e₂ V₂ 0 e₂_nondegenerate V₂_hermitian _ _
    (rsEquations_rsState e₂ V₂ 0 e₂_nondegenerate)]
  have huniv : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [huniv, V₂, e₂, Complex.normSq]
  norm_num

/-- Test 2d: `E⁽²⁾ = quadraticShift = |V₁₀|² / (e₀ − e₁) = −1/2` (QM-08.4 with QM-06). -/
example : rsEnergy e₂ V₂ 0 2 = -1 / 2 := by
  rw [(rsEquations_low_orders e₂ V₂ 0 e₂_nondegenerate V₂_hermitian _ _
    (rsEquations_rsState e₂ V₂ 0 e₂_nondegenerate)).2.2]
  have huniv : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [quadraticShift, huniv, V₂, e₂]
  norm_num

/-- Test 3a: the even-order rule for `n = 1`, written out:
`E⁽⁴⁾ = ⟨ψ⁽¹⁾|V|ψ⁽²⁾⟩ − E⁽²⁾⟨ψ⁽¹⁾|ψ⁽¹⁾⟩ − E⁽¹⁾⟨ψ⁽¹⁾|ψ⁽²⁾⟩`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι)
    (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    E 4 = star (ψ 1) ⬝ᵥ (V *ᵥ ψ 2) - E 2 * (star (ψ 1) ⬝ᵥ ψ 1) -
      E 1 * (star (ψ 1) ⬝ᵥ ψ 2) := by
  have := wigner_two_n_plus_two e V g hV ψ E h 1
  simp only [Finset.Icc_self, Finset.sum_singleton] at this
  rw [this, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  ring

/-- Test 3b: the odd-order rule for `n = 2`, written out:
`E⁽⁵⁾ = ⟨ψ⁽²⁾|V|ψ⁽²⁾⟩ − E⁽³⁾⟨ψ⁽¹⁾|ψ⁽¹⁾⟩ − E⁽²⁾(⟨ψ⁽¹⁾|ψ⁽²⁾⟩ + ⟨ψ⁽²⁾|ψ⁽¹⁾⟩) − E⁽¹⁾⟨ψ⁽²⁾|ψ⁽²⁾⟩`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι)
    (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    E 5 = star (ψ 2) ⬝ᵥ (V *ᵥ ψ 2) - E 3 * (star (ψ 1) ⬝ᵥ ψ 1) -
      E 2 * (star (ψ 1) ⬝ᵥ ψ 2 + star (ψ 2) ⬝ᵥ ψ 1) - E 1 * (star (ψ 2) ⬝ᵥ ψ 2) := by
  have := wigner_two_n_plus_one e V g hV ψ E h 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at this
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)] at this
  rw [this]
  ring

end Coelestis.QuantumFoundations.Test
