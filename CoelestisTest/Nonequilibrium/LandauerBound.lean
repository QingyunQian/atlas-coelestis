import Coelestis.Nonequilibrium.LandauerBound

/-!
# Tests for NE-13 · Landauer bound

1. **Known answer**: the maximally mixed bit has entropy `S = ln 2`, the entropy that bit erasure
   removes.
2. **Known answer**: the nonequilibrium free energy of the maximally mixed bit with zero
   Hamiltonian is `F = −k_B T ln 2`.
3. **Known answer**: the trivial process `U = 1` leaves the state unchanged and dissipates no heat,
   `Q = 0`; with the residual entropy `ln 2` the bit-erasure bound reads `0 ≤ 0` and is tight.
4. **The hypotheses can hold together**: the classical form's hypothesis `hFinal` holds for `U = 1`
   and `p' = p`, and the erasure theorems apply to a concrete reservoir (one qubit with zero
   Hamiltonian, `k_B = T = 1`).
-/

namespace Coelestis.Nonequilibrium.Test

open Matrix MState QM.Finite

/-- Test 1: the maximally mixed bit has entropy `ln 2`. -/
theorem S_uniform_two : Sᵥₙ (MState.uniform : MState (Fin 2)) = Real.log 2 := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  have h_diag : (MState.uniform : MState (Fin 2)).M = HermitianMat.diagonal ℂ
      (fun x => (ProbDistribution.uniform : ProbDistribution (Fin 2)) x) := rfl
  rw [h_diag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp [ProbDistribution.uniform, Real.negMulLog]

/-- Test 2: with `H_S = 0`, the maximally mixed bit has `F = −k_B T ln 2`. -/
example (kT : ℝ) :
    neqFreeEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) kT MState.uniform = -(kT * Real.log 2) := by
  simp [neqFreeEnergy, S_uniform_two]

/-- The trivial process does nothing. -/
theorem uConj_one {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (1 : 𝐔[d]) ◃ ρ = ρ := by
  ext1; simp [MState.uConj]

/-- Test 3: the trivial process dissipates no heat. -/
theorem heat_trivial {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR] [DecidableEq dR]
    (H : Matrix dR dR ℂ) (ρ : MState dS) (σ : MState dR) :
    heat H σ ((1 : 𝐔[dS × dR]) ◃ (ρ ⊗ᴹ σ)).traceLeft = 0 := by
  simp [heat, uConj_one]

/-- Test 3: for the trivial process on a maximally mixed bit the residual entropy is `ln 2`, so the
bit-erasure bound `k_B T ln 2 − k_B T S(ρ'_S) ≤ Q` holds with equality, `0 = 0`. -/
example {dR : Type*} [Fintype dR] [DecidableEq dR] (σ : MState dR) (kT : ℝ) :
    kT * Real.log 2 - kT * Sᵥₙ ((1 : 𝐔[Fin 2 × dR]) ◃ (MState.uniform ⊗ᴹ σ)).traceRight = 0 := by
  simp [uConj_one, S_uniform_two]

/-- Test 4: the hypothesis of the classical form holds for the trivial process with `p' = p`. -/
example {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR] [DecidableEq dR]
    [Nonempty dR] {H : Matrix dR dR ℂ} (hH : H.IsHermitian) (β : ℝ) (p : ProbDistribution dS) :
    ((1 : 𝐔[dS × dR]) ◃ (MState.ofClassical p ⊗ᴹ gibbsState hH β)).traceRight =
      MState.ofClassical p := by
  simp [uConj_one]

/-- Test 4: the bit-erasure bound for a one-qubit reservoir with zero Hamiltonian at
`k_B = T = 1`, for every joint unitary. -/
example (U : 𝐔[Fin 2 × Fin 2]) :
    Real.log 2 - Sᵥₙ (U ◃ (MState.uniform ⊗ᴹ
        gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) ((1 : ℝ) * 1)⁻¹)).traceRight ≤
      heat 0 (gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) ((1 : ℝ) * 1)⁻¹)
        (U ◃ (MState.uniform ⊗ᴹ
          gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) ((1 : ℝ) * 1)⁻¹)).traceLeft := by
  have h := landauer_erasure_bit (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ))
    (kB := 1) (T := 1) one_pos one_pos U
  simpa using h

end Coelestis.Nonequilibrium.Test
