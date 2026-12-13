import Coelestis.QuantumFoundations.Variational

/-!
# Tests for QM-02 · Rayleigh–Ritz

1. **The hypotheses can hold together** (the statement is not vacuous): a Hermitian `H` and a
   nonzero trial state exist in dimension 2.
2. **Known answer**: for `H = 1` every eigenvalue is `1` and every state has energy `1`, so the
   bound holds with equality.
-/

namespace Coelestis.QuantumFoundations.Test

open Matrix

/-- A nonzero trial state in `ℂ²`. -/
noncomputable def e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

theorem e₀_ne_zero : e₀ ≠ 0 := by
  simp [e₀]

/-- The identity matrix as a Hermitian Hamiltonian; one fixed proof term so rewrites match. -/
theorem hOne {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℂ).IsHermitian := isHermitian_one

/-- Test 1: the hypotheses of `rayleigh_ritz` are satisfiable. -/
example : ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (_ : H.IsHermitian) (ψ : EuclideanSpace ℂ (Fin 2)),
    ψ ≠ 0 :=
  ⟨1, isHermitian_one, e₀, e₀_ne_zero⟩

/-- Test 2a: every eigenvalue of the identity is `1`. -/
theorem eigenvalues_one {n : ℕ} [Nonempty (Fin n)] (i : Fin n) :
    (hOne (n := n)).eigenvalues i = 1 := by
  have h := (hOne (n := n)).eigenvalues_mem_spectrum_real i
  rwa [spectrum.one_eq, Set.mem_singleton_iff] at h

/-- Test 2b: for `H = 1` the least eigenvalue is `1`. -/
theorem ground_one {n : ℕ} [Nonempty (Fin n)] :
    (⨅ i, (hOne (n := n)).eigenvalues i) = 1 := by
  simp [eigenvalues_one]

/-- Test 2c: for `H = 1` every nonzero state has energy `1`. -/
theorem energy_one {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    (inner ℂ ψ ((1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ψ)).re / ‖ψ‖ ^ 2 = 1 := by
  have h0 : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ψ = ψ := by simp [toEuclideanLin]
  rw [h1, div_eq_one_iff_eq h0]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

/-- Test 2d: for `H = 1` the bound of `rayleigh_ritz` is tight: both sides are equal. -/
example : (⨅ i, (hOne (n := 2)).eigenvalues i) =
    (inner ℂ e₀ ((1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin e₀)).re / ‖e₀‖ ^ 2 := by
  rw [ground_one, energy_one e₀ e₀_ne_zero]

end Coelestis.QuantumFoundations.Test
