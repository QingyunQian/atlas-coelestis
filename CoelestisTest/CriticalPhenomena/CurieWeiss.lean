import Coelestis.CriticalPhenomena.CurieWeiss

/-!
# Tests for CP-01 · Curie–Weiss mean-field model

Witnesses that the hypotheses can hold together: `β = 2`, `J = 1` (below the Curie temperature)
gives a spontaneously magnetized zero-field solution; `β = 1/2`, `J = 1`, `h = 1` satisfies the
uniqueness and sign hypotheses. Known answers: `f(0) = −β⁻¹ ln 2`, `m = 0` solves the zero-field
equation, `β_c = 1/2` for `J = 2`, and the explicit form of `f` at `m = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open Real Set Coelestis.CriticalPhenomena

/-- Below the Curie temperature (`β J = 2 > 1`) a nonzero zero-field solution exists. -/
example : ∃ m : ℝ, m ≠ 0 ∧ m = tanh (2 * (1 * m)) :=
  (curieWeiss_exists_ne_zero_zeroField_iff (J := 1) (β := 2) (by norm_num)).mpr (by norm_num)

/-- The same through the critical inverse temperature `β_c = 1/J = 1 < 2`. -/
example : ∃ m : ℝ, m ≠ 0 ∧ m = tanh (2 * (1 * m)) :=
  (curieWeiss_exists_ne_zero_iff_criticalBeta_lt (J := 1) (β := 2) (by norm_num)
    (by norm_num)).mpr (by norm_num [curieWeissCriticalBeta])

/-- Above the Curie temperature (`β J = 1/2`) the zero-field solution is `m = 0`. -/
example (m : ℝ) (hm : m = tanh ((1 / 2) * (1 * m))) : m = 0 :=
  curieWeiss_zeroField_eq_zero (by norm_num) (by norm_num) hm

/-- At `β J = 1/2`, `h = 1` there is exactly one solution, and it is positive. -/
example : ∃! m : ℝ, m = tanh ((1 / 2) * (1 * m + 1)) :=
  curieWeiss_existsUnique (by norm_num) (by norm_num)

example (m : ℝ) (hm : m = tanh ((1 / 2) * (1 * m + 1))) : 0 < m := by
  have := curieWeiss_field_mul_pos (by norm_num) (by norm_num) one_ne_zero hm
  simpa using this

/-- Known answer: `m = 0` solves the zero-field self-consistency equation for any `β`, `J`. -/
example (J β : ℝ) : (0 : ℝ) = tanh (β * (J * 0)) := by simp

/-- Known answer: `β_c = 1/2` for `J = 2`. -/
example : curieWeissCriticalBeta 2 = 1 / 2 := by norm_num [curieWeissCriticalBeta]

/-- Known answer: the disordered free energy is `f(0) = −β⁻¹ ln 2` (entropy `k_B ln 2` per spin). -/
example (J h β : ℝ) : curieWeissFreeEnergy J h β 0 = -β⁻¹ * log 2 := by
  rw [curieWeissFreeEnergy_eq]
  have : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  norm_num [this]
  ring

/-- Known answer: the derivative at `m = 0` is `−h` (the field tilts the free energy). -/
example (J h β : ℝ) : deriv (curieWeissFreeEnergy J h β) 0 = -h := by
  rw [(hasDerivAt_curieWeissFreeEnergy J h β ⟨by norm_num, by norm_num⟩).deriv]
  simp

end Coelestis.CriticalPhenomena.Test
