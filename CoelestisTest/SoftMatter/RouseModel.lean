import Coelestis.SoftMatter.RouseModel
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for PS-08 · Rouse model

1. **The hypotheses can hold together** (the dynamics statements are not vacuous): for every
   chain length `N`, mode `p` and `ζ ≠ 0`, the pure mode `R(t) = exp(-k λ_p t/ζ) v_p` solves the
   deterministic Rouse equation `ζ dR/dt = -k L R` (`singleMode_solves`), and it satisfies the
   hypotheses of `rouse_modeAmplitude`, `rouse_modeDecay` and `rouse_centreOfMass_const`
   (instantiated for `N = 3`, `p = 1`, `ζ = k = 1`).
2. **Known answers**:
   * the Rouse matrices for `N = 2` and `N = 3`: `!![1, -1; -1, 1]` and
     `!![1, -1, 0; -1, 2, -1; 0, -1, 1]`, and `0` for a single bead;
   * the eigenvalues `λ_p = 4 sin²(pπ/(2N))`: `(0, 2)` for `N = 2` and `(0, 1, 3)` for `N = 3`,
     so the spectra are `{0, 2}` and `{0, 1, 3}`;
   * the `N = 2` internal mode is `(√2/2, -√2/2)` (the two beads move oppositely);
   * relaxation times for `ζ = k = 1`: `τ_1 = 1/2` (`N = 2`), and `τ_1 = 1`, `τ_2 = 1/3` (`N = 3`).
-/

namespace Coelestis.SoftMatter.Test

open Real Matrix Filter Topology

/-! ### Known answers: matrices -/

theorem rouseMatrix_two : rouseMatrix 2 = !![1, -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rouseMatrix_apply]

theorem rouseMatrix_three : rouseMatrix 3 = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rouseMatrix_apply]

theorem rouseMatrix_one : rouseMatrix 1 = 0 := by
  ext i j
  fin_cases i; fin_cases j; simp [rouseMatrix_apply]

/-! ### Known answers: eigenvalues and spectra -/

theorem eig_two : rouseEigenvalue 2 0 = 0 ∧ rouseEigenvalue 2 1 = 2 := by
  refine ⟨(rouse_zeroMode 2).2, ?_⟩
  rw [rouseEigenvalue, show ((1 : ℕ) : ℝ) * π / (2 * (2 : ℕ)) = π / 4 by push_cast; ring,
    Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem eig_three :
    rouseEigenvalue 3 0 = 0 ∧ rouseEigenvalue 3 1 = 1 ∧ rouseEigenvalue 3 2 = 3 := by
  refine ⟨(rouse_zeroMode 3).2, ?_, ?_⟩
  · rw [rouseEigenvalue, show ((1 : ℕ) : ℝ) * π / (2 * (3 : ℕ)) = π / 6 by push_cast; ring,
      Real.sin_pi_div_six]
    norm_num
  · rw [rouseEigenvalue, show ((2 : ℕ) : ℝ) * π / (2 * (3 : ℕ)) = π / 3 by push_cast; ring,
      Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem spectrum_two : spectrum ℝ (rouseMatrix 2) = {0, 2} := by
  rw [rouseMatrix_spectrum]
  ext μ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
    Fin.val_zero, Fin.val_one, eig_two.1, eig_two.2]
  tauto

theorem spectrum_three : spectrum ℝ (rouseMatrix 3) = {0, 1, 3} := by
  rw [rouseMatrix_spectrum]
  ext μ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ]
  simp only [Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.val_one,
    Fin.succ_one_eq_two, Fin.val_two]
  norm_num [eig_three.1, eig_three.2.1, eig_three.2.2]
  tauto

theorem mode_two_one : rouseMode 2 1 = ![√2 / 2, -(√2 / 2)] := by
  funext n
  fin_cases n
  · show Real.cos (((1 : ℕ) : ℝ) * π * (((0 : ℕ) : ℝ) + 1 / 2) / ((2 : ℕ) : ℝ)) = √2 / 2
    rw [show ((1 : ℕ) : ℝ) * π * (((0 : ℕ) : ℝ) + 1 / 2) / ((2 : ℕ) : ℝ) = π / 4 by
      push_cast; ring, Real.cos_pi_div_four]
  · show Real.cos (((1 : ℕ) : ℝ) * π * (((1 : ℕ) : ℝ) + 1 / 2) / ((2 : ℕ) : ℝ)) = -(√2 / 2)
    rw [show ((1 : ℕ) : ℝ) * π * (((1 : ℕ) : ℝ) + 1 / 2) / ((2 : ℕ) : ℝ) = π - π / 4 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_four]

/-! ### Known answers: relaxation times (`ζ = k = 1`) -/

theorem tau_two : rouseRelaxationTime 1 1 2 1 = 1 / 2 := by
  have h := eig_two.2
  rw [rouseEigenvalue] at h
  rw [rouseRelaxationTime, mul_one, h]

theorem tau_three : rouseRelaxationTime 1 1 3 1 = 1 ∧ rouseRelaxationTime 1 1 3 2 = 1 / 3 := by
  have h1 := eig_three.2.1
  have h2 := eig_three.2.2
  rw [rouseEigenvalue] at h1 h2
  exact ⟨by rw [rouseRelaxationTime, mul_one, h1]; norm_num,
    by rw [rouseRelaxationTime, mul_one, h2]⟩

/-! ### Non-vacuity: a pure mode solves the Rouse equation -/

/-- The pure-mode solution `R(t) = exp(-k λ_p t/ζ) v_p`. -/
noncomputable def singleMode (N p : ℕ) (ζ k : ℝ) (t : ℝ) : Fin N → ℝ :=
  Real.exp (-(k * rouseEigenvalue N p / ζ) * t) • rouseMode N p

/-- Its time derivative. -/
noncomputable def singleMode' (N p : ℕ) (ζ k : ℝ) (t : ℝ) : Fin N → ℝ :=
  (-(k * rouseEigenvalue N p / ζ) * Real.exp (-(k * rouseEigenvalue N p / ζ) * t)) •
    rouseMode N p

theorem singleMode_hasDerivAt (N p : ℕ) (ζ k t : ℝ) :
    HasDerivAt (singleMode N p ζ k) (singleMode' N p ζ k t) t := by
  have he : HasDerivAt (fun s => Real.exp (-(k * rouseEigenvalue N p / ζ) * s))
      (Real.exp (-(k * rouseEigenvalue N p / ζ) * t) * -(k * rouseEigenvalue N p / ζ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(k * rouseEigenvalue N p / ζ))).exp
  have := he.smul_const (rouseMode N p)
  unfold singleMode singleMode'
  convert this using 2
  ring

theorem singleMode_solves (N p : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) (k t : ℝ) :
    ζ • singleMode' N p ζ k t = -k • (rouseMatrix N *ᵥ singleMode N p ζ k t) := by
  unfold singleMode singleMode'
  rw [mulVec_smul, rouseMatrix_mulVec_rouseMode, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The hypotheses of the dynamics theorems hold together (here `N = 3`, `p = 1`, `ζ = k = 1`). -/
example (t : ℝ) :
    rouseMode 3 1 ⬝ᵥ singleMode 3 1 1 1 t =
      Real.exp (-t / rouseRelaxationTime 1 1 3 1) * (rouseMode 3 1 ⬝ᵥ singleMode 3 1 1 1 0) :=
  rouse_modeDecay (by norm_num) (by norm_num) one_ne_zero one_ne_zero _ _
    (fun s => singleMode_hasDerivAt 3 1 1 1 s) (fun s => singleMode_solves 3 1 one_ne_zero 1 s) t

example (t : ℝ) : ∑ n, singleMode 3 1 1 1 t n = ∑ n, singleMode 3 1 1 1 0 n :=
  rouse_centreOfMass_const one_ne_zero _ _
    (fun s => singleMode_hasDerivAt 3 1 1 1 s) (fun s => singleMode_solves 3 1 one_ne_zero 1 s) t

/-- The mode amplitude of the `N = 2` pure internal mode is nonzero, so the decay statement is
not about a vanishing quantity. -/
theorem singleMode_amplitude_two : rouseMode 2 1 ⬝ᵥ singleMode 2 1 1 1 0 = 1 := by
  simp only [singleMode, mul_zero, Real.exp_zero, one_smul, mode_two_one]
  simp [dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

end Coelestis.SoftMatter.Test
