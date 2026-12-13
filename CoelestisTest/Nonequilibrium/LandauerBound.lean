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
5. **Known answer (exact equality, trivial process)**: for `U = 1`, all four quantities in
   `landauer_exact` vanish (`β Q = 0`, `ΔS = 0`, `I(S':R') = 0`, `D(γ ‖ γ) = 0`), verifying
   non-vacuity and exactness on a concrete one-qubit reservoir.
6. **Known answer (nontrivial swap)**: swapping a pure qubit `|0⟩⟨0|` with a zero-Hamiltonian
   thermal qubit `γ` (`H_R = 0`, `β = 1`) gives `Q = 0`, `ΔS = −ln 2`, `I(S':R') = 0`, and
   `D(|0⟩⟨0| ‖ γ) = ln 2`, exercising exact cancellation of nonzero entropy and relative-entropy
   terms in `NE-13.8`–`NE-13.10`.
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

/-- Test 5: for the trivial process `U = 1`, all terms of `landauer_exact` vanish (`0 = 0 + 0 + 0`),
and the hypotheses hold together for a one-qubit reservoir (`H_R = 0`, `β = 1`). -/
example :
    (1 : ℝ) * heat (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)
        ((1 : 𝐔[Fin 2 × Fin 2]) ◃
          (MState.uniform ⊗ᴹ gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)).traceLeft = 0 ∧
      qMutualInfo ((1 : 𝐔[Fin 2 × Fin 2]) ◃
          (MState.uniform ⊗ᴹ gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)) = 0 ∧
      (𝐃(((1 : 𝐔[Fin 2 × Fin 2]) ◃
          (MState.uniform ⊗ᴹ gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)).traceLeft‖
          gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)).toReal = 0 := by
  have hI := entropy_balance_exact (MState.uniform : MState (Fin 2))
    (gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1) (1 : 𝐔[Fin 2 × Fin 2])
  have hQ := heat_trivial (0 : Matrix (Fin 2) (Fin 2) ℂ)
    (MState.uniform : MState (Fin 2))
    (gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)
  have hI0 : qMutualInfo ((1 : 𝐔[Fin 2 × Fin 2]) ◃
      (MState.uniform ⊗ᴹ gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1)) = 0 := by
    simp [uConj_one] at hI ⊢
    exact hI
  refine ⟨by simpa using hQ, hI0, ?_⟩
  simp [uConj_one]

/-- Two-qubit SWAP unitary exchanging the left and right `Fin 2` factors. -/
private noncomputable def swapUnitary : 𝐔[Fin 2 × Fin 2] :=
  ⟨Matrix.of fun p q : Fin 2 × Fin 2 => if p = q.swap then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]⟩

/-- Conjugating a product state on `Fin 2 × Fin 2` by `swapUnitary` swaps the two factors. -/
private theorem swapUnitary_uConj_prod (ρ σ : MState (Fin 2)) :
    swapUnitary ◃ (ρ ⊗ᴹ σ) = σ ⊗ᴹ ρ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  change (((swapUnitary.val * (ρ ⊗ᴹ σ).M.mat * swapUnitary.valᴴ) (i1, i2) (j1, j2)) : ℂ) =
    (σ ⊗ᴹ ρ).M.mat (i1, i2) (j1, j2)
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [MState.prod, swapUnitary, HermitianMat.kronecker, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

/-- A pure computational-basis state `|0⟩⟨0|` on `Fin 2`. -/
private noncomputable def pureZeroBit : MState (Fin 2) :=
  MState.ofClassical (ProbDistribution.constant (0 : Fin 2))

private theorem S_pureZeroBit : Sᵥₙ pureZeroBit = 0 := by
  rw [pureZeroBit, Sᵥₙ_eq_trace_cfc_negMulLog]
  have h_diag : (MState.ofClassical (ProbDistribution.constant (0 : Fin 2))).M =
      HermitianMat.diagonal ℂ (fun x => (ProbDistribution.constant (0 : Fin 2)) x) := rfl
  rw [h_diag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp [ProbDistribution.constant, Real.negMulLog]

/-- At `H = 0` and `β = 1`, the Gibbs state on `Fin 2` has entropy `ln 2`. -/
private theorem S_gibbs_zero_two :
    Sᵥₙ (gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 1) = Real.log 2 := by
  have hF := freeEnergy_gibbsState (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) one_pos
  have hZ : partitionFn (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 := by
    rw [partitionFn, boltzmann_eq_exp (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ))]
    simp [NormedSpace.exp_zero, Matrix.trace_one]
  simp [freeEnergy, hZ] at hF
  linarith

/-- Test 6 (nontrivial known answer): swapping a pure bit `|0⟩⟨0|` with a zero-Hamiltonian
thermal qubit `γ` (`H_R = 0`, `β = 1`) produces `Q = 0`, `ΔS = −ln 2`, `I(S':R') = 0`, and
`D(|0⟩⟨0| ‖ γ) = ln 2`, exercising exact cancellation of nonzero terms in `landauer_exact`. -/
example :
    let h0 := Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)
    let γ := gibbsState h0 1
    let τ := swapUnitary ◃ (pureZeroBit ⊗ᴹ γ)
    (1 : ℝ) * heat 0 γ τ.traceLeft = 0 ∧
      Sᵥₙ pureZeroBit - Sᵥₙ τ.traceRight = -Real.log 2 ∧
      qMutualInfo τ = 0 ∧
      (𝐃(τ.traceLeft‖γ)).toReal = Real.log 2 := by
  intro h0 γ τ
  have hτ : τ = γ ⊗ᴹ pureZeroBit := swapUnitary_uConj_prod pureZeroBit γ
  have hI := entropy_balance_exact pureZeroBit γ swapUnitary
  have hL := landauer_exact h0 one_pos pureZeroBit swapUnitary
  have hQ : heat (0 : Matrix (Fin 2) (Fin 2) ℂ) γ τ.traceLeft = 0 := by simp [heat]
  have htrR : τ.traceRight = γ := by rw [hτ, traceRight_prod_eq]
  have htrL : τ.traceLeft = pureZeroBit := by rw [hτ, traceLeft_prod_eq]
  have hΔS : Sᵥₙ pureZeroBit - Sᵥₙ τ.traceRight = -Real.log 2 := by
    rw [htrR, S_pureZeroBit, S_gibbs_zero_two]; ring
  have hI0 : qMutualInfo τ = 0 := by
    rw [hI, htrL, htrR]; ring
  refine ⟨by simp [hQ], hΔS, hI0, ?_⟩
  change (1 : ℝ) * heat 0 γ τ.traceLeft =
    (Sᵥₙ pureZeroBit - Sᵥₙ τ.traceRight) + qMutualInfo τ + (𝐃(τ.traceLeft‖γ)).toReal at hL
  linarith

end Coelestis.Nonequilibrium.Test
