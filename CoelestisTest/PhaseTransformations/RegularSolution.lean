import Coelestis.PhaseTransformations.RegularSolution

/-!
# Tests for PT-09 · Miscibility gap of the regular solution

1. **The hypotheses can hold together**: `Ω = 8`, `kT = 3` satisfy `0 < Ω`, `0 < kT`,
   `kT < Ω/2`, and `c = 1/4 ∈ (0, 1)`; `Ω = 2`, `kT = 1` is exactly critical.
2. **Known answer (spinodal)**: for `Ω = 8`, `kT = 3`, `1 − 2kT/Ω = 1/4`, so
   `c_s = (1 − 1/2)/2 = 1/4` and the spinodal set is `{1/4, 3/4}`; directly,
   `f''(1/4) = −16 + 3/(3/16) = 0`.
3. **Known answer (critical point)**: `f''(1/2) = −2Ω + 4kT`, zero at `kT = Ω/2`; for `Ω = 2` the
   spinodal set at `kT = 1` is `{1/2}`.
4. **Known answer (free energy)**: `f(1/2) = Ω/4 − kT ln 2`.
5. **Convexity**: `f` is convex for `Ω = 2, kT = 1` and not convex for `Ω = 8, kT = 3`.
6. **Binodal**: `c = 1/2` always satisfies `f'(1/2) = 0`; for `Ω = 8, kT = 3` a binodal
   composition `c_b ∈ (0, 1/2)` exists.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 8 ∧ (0 : ℝ) < 3 ∧ (3 : ℝ) < 8 / 2 ∧ (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Test 2: `c_s = 1/4` for `Ω = 8`, `kT = 3`. -/
example : spinodalComposition 8 3 = 1 / 4 := by
  have h : √(1 - 2 * 3 / 8 : ℝ) = 1 / 2 := by
    rw [show (1 - 2 * 3 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [spinodalComposition, h]; norm_num

/-- Test 2: direct evaluation `f''(1/4) = 0` for `Ω = 8`, `kT = 3`. -/
example : deriv (deriv (regularSolutionFreeEnergy 8 3)) (1 / 4) = 0 := by
  rw [deriv_deriv_regularSolutionFreeEnergy 8 3 ⟨by norm_num, by norm_num⟩]; norm_num

/-- Test 2: the spinodal set for `Ω = 8`, `kT = 3` contains `1/4` and `3/4`. -/
example : (1 / 4 : ℝ) ∈
      {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy 8 3)) c = 0} ∧
    (3 / 4 : ℝ) ∈
      {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy 8 3)) c = 0} := by
  rw [regularSolution_spinodal_set_of_lt (by norm_num) (by norm_num) (by norm_num)]
  have h : spinodalComposition 8 3 = 1 / 4 := by
    have h : √(1 - 2 * 3 / 8 : ℝ) = 1 / 2 := by
      rw [show (1 - 2 * 3 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [spinodalComposition, h]; norm_num
  rw [h]
  constructor
  · simp
  · right; norm_num

/-- Test 3: `f''(1/2) = −2Ω + 4kT`. -/
example (Ω kT : ℝ) : deriv (deriv (regularSolutionFreeEnergy Ω kT)) (1 / 2) = -2 * Ω + 4 * kT := by
  rw [deriv_deriv_regularSolutionFreeEnergy Ω kT ⟨by norm_num, by norm_num⟩]; ring

/-- Test 3: the critical spinodal set for `Ω = 2` (so `kT = 1`) is `{1/2}`. -/
example : {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy 2 (2 / 2))) c = 0} =
    {1 / 2} :=
  regularSolution_spinodal_set_critical (by norm_num)

/-- Test 4: `f(1/2) = Ω/4 − kT ln 2`. -/
example (Ω kT : ℝ) : regularSolutionFreeEnergy Ω kT (1 / 2) = Ω / 4 - kT * log 2 := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [regularSolutionFreeEnergy, h, one_div, Real.log_inv]; ring

/-- Test 5: convex at `Ω = 2`, `kT = 1`. -/
example : ConvexOn ℝ (Ioo (0 : ℝ) 1) (regularSolutionFreeEnergy 2 1) :=
  (regularSolution_convexOn_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Test 5: not convex at `Ω = 8`, `kT = 3`. -/
example : ¬ ConvexOn ℝ (Ioo (0 : ℝ) 1) (regularSolutionFreeEnergy 8 3) := fun h =>
  absurd ((regularSolution_convexOn_iff (by norm_num) (by norm_num)).mp h) (by norm_num)

/-- Test 6: `f'(1/2) = 0` for every `Ω` and `kT > 0`. -/
example (Ω kT : ℝ) (hkT : 0 < kT) : HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 (1 / 2) :=
  (regularSolution_binodal_iff hkT ⟨by norm_num, by norm_num⟩).mpr (by norm_num)

/-- Test 6: a binodal composition exists for `Ω = 8`, `kT = 3`. -/
example : ∃ cb ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (regularSolutionFreeEnergy 8 3) 0 cb := by
  obtain ⟨cb, hcb, hd, -⟩ := regularSolution_exists_binodal (Ω := 8) (kT := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨cb, hcb, hd⟩

end Coelestis.PhaseTransformations.Test
