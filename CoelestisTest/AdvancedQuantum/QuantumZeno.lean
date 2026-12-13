import Coelestis.AdvancedQuantum.QuantumZeno

/-!
# Tests for QA-14 · Quantum Zeno effect

1. **The hypotheses can hold together**: the qubit Hamiltonian `H = σₓ` is Hermitian and
   `ψ = |0⟩` is a unit vector.
2. **Known answers**: for `H = σₓ`, `ψ = |0⟩` the projector is `diag(1, 0)`, the mean energy is
   `0` and the energy variance is `1`; with no time elapsed the survival amplitude is `1`; with no
   measurement (`N = 0`) the survival probability is `1`.
3. **The theorems applied**: Rabi oscillation out of `|0⟩` is frozen by frequent measurement,
   `p_N(t) → 1`, and the short-time bound reads `1 − s² ≤ |⟨0, e^{−isσₓ} 0⟩|²` (whose exact value
   is `cos² s`).
-/

open Matrix Filter Topology

namespace Coelestis.AdvancedQuantum.Test

/-- Pauli `σₓ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The state `|0⟩`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

theorem sigmaX_isHermitian : sigmaX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX]

theorem ket0_unit : star ket0 ⬝ᵥ ket0 = 1 := by
  simp [ket0, dotProduct, Fin.sum_univ_two]

/-- Test 1: the hypotheses hold together. -/
example : sigmaX.IsHermitian ∧ star ket0 ⬝ᵥ ket0 = 1 := ⟨sigmaX_isHermitian, ket0_unit⟩

/-- Test 2: the projector onto `|0⟩` is `diag(1, 0)`. -/
example : projector ket0 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projector, ket0, vecMulVec]

/-- Test 2: `⟨0|σₓ|0⟩ = 0`. -/
theorem energyMean_sigmaX : energyMean sigmaX ket0 = 0 := by
  simp [energyMean, sigmaX, ket0, dotProduct, mulVec, Fin.sum_univ_two]

/-- Test 2: `(Δσₓ)² = 1` in `|0⟩`. -/
theorem energyVariance_sigmaX : energyVariance sigmaX ket0 = 1 := by
  rw [energyVariance, energyMean_sigmaX]
  simp [sigmaX, ket0, dotProduct, mulVec, Fin.sum_univ_two]

/-- Test 2: no elapsed time, survival amplitude `1`. -/
example : survivalAmplitude sigmaX ket0 0 = 1 := by
  simp [survivalAmplitude, propagator, ket0, dotProduct, Fin.sum_univ_two]

/-- Test 2: with `N = 0` measurements the probability is `1`. -/
example (t : ℝ) : zenoSurvivalProbability sigmaX ket0 t 0 = 1 := by
  simp [zenoSurvivalProbability]

/-- Test 3: short-time bound for `σₓ`. -/
example (s : ℝ) : 1 - s ^ 2 ≤ Complex.normSq (survivalAmplitude sigmaX ket0 s) := by
  simpa [energyVariance_sigmaX] using
    one_sub_energyVariance_mul_sq_le sigmaX_isHermitian ket0_unit s

/-- Test 3: the Zeno limit for the Rabi-oscillating qubit. -/
example (t : ℝ) :
    Tendsto (fun N : ℕ => zenoSurvivalProbability sigmaX ket0 t N) atTop (𝓝 1) :=
  tendsto_zenoSurvivalProbability sigmaX_isHermitian ket0_unit t

end Coelestis.AdvancedQuantum.Test
