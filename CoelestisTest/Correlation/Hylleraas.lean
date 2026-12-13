import Coelestis.Correlation.Hylleraas

/-!
# Tests for CR-05 · Hylleraas functional

1. **The hypotheses can hold together**: for `H₀ = V = 1` on `ℂ²`, `ψ₀ = e₀` and `ψ₁ = 0`, the
   ground-state energy is `1`, the first-order equation holds and `ψ₁ ⟂ ψ₀`.
2. **Known answer**: for the two-level system `H₀ = diag(0, 1)`, `V = σₓ`, `ψ₀ = e₀`, the first-order
   wavefunction is `ψ₁ = −e₁` and the Hylleraas functional there is `E₂ = −|V₀₁|² / (1 − 0) = −1`.
-/

namespace Coelestis.Correlation.Test

open Matrix

noncomputable def e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
noncomputable def e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

theorem hOne : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := isHermitian_one

theorem ground_one : (⨅ i, hOne.eigenvalues i) = 1 := by
  have h : ∀ i, hOne.eigenvalues i = 1 := fun i => by
    have := hOne.eigenvalues_mem_spectrum_real i
    rwa [spectrum.one_eq, Set.mem_singleton_iff] at this
  simp [h]

/-- Test 1: the hypotheses of `hylleraas_ge_secondOrder` are satisfiable. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin 0 -
      ((⨅ i, hOne.eigenvalues i : ℝ) : ℂ) • (0 : EuclideanSpace ℂ (Fin 2)) =
      -((1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin e₀ -
        (firstOrderEnergy 1 e₀ : ℂ) • e₀) ∧ inner ℂ e₀ (0 : EuclideanSpace ℂ (Fin 2)) = 0 := by
  have hE₁ : firstOrderEnergy 1 e₀ = 1 := by simp [firstOrderEnergy, e₀]
  simp [hE₁]

/-- The two-level unperturbed Hamiltonian `diag(0, 1)` and the coupling `σₓ`. -/
def H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
def V : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem hH₀ : H₀.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]

theorem hV : V.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [V]

theorem V_e₀ : V.toEuclideanLin e₀ = e₁ := by
  ext i; fin_cases i <;> simp [V, e₀, e₁, toEuclideanLin, mulVec, dotProduct]

theorem V_e₁ : V.toEuclideanLin e₁ = e₀ := by
  ext i; fin_cases i <;> simp [V, e₀, e₁, toEuclideanLin, mulVec, dotProduct]

theorem H₀_e₁ : H₀.toEuclideanLin e₁ = e₁ := by
  ext i; fin_cases i <;> simp [H₀, e₁, toEuclideanLin, mulVec, dotProduct]

theorem E₁_zero : firstOrderEnergy V e₀ = 0 := by
  rw [firstOrderEnergy, V_e₀]
  simp [e₀, e₁, EuclideanSpace.inner_single_left]

/-- The first-order equation `(H₀ − 0) ψ₁ = −(V − E₁) ψ₀` holds for `ψ₁ = −e₁`. -/
theorem firstOrder_eq : H₀.toEuclideanLin (-e₁) - ((0 : ℝ) : ℂ) • (-e₁) =
    -(V.toEuclideanLin e₀ - (firstOrderEnergy V e₀ : ℂ) • e₀) := by
  simp [H₀_e₁, V_e₀, E₁_zero]

theorem orth : inner ℂ e₀ (-e₁) = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]

/-- Test 2: the second-order energy of the two-level model is `−1`. -/
example : (inner ℂ e₀ (V.toEuclideanLin (-e₁))).re = -1 := by
  simp [V_e₁, e₀]

/-- Directly evaluate the Hylleraas functional at `ψ₁ = −e₁`, independently of the theorem. -/
example : hylleraas H₀ V 0 e₀ (-e₁) = -1 := by
  simp [hylleraas, H₀, V, e₀, e₁, EuclideanSpace.inner_single_left]
  norm_num

end Coelestis.Correlation.Test
