import QIT.Nonlocality.Tsirelson

/-!
# QI-11.2–11.4 · Tsirelson bound, PR box and attainment

In the two-setting, binary-outcome CHSH experiment, assume the probability
table admits a finite-dimensional quantum realization with local POVMs.
Reversing Alice's outcome signs gives the opposite bound on the same CHSH
functional. The two-qubit singlet attains the positive endpoint.
The no-signaling PR box has S = 4, excluding any such realization.
Scientific review is pending.
-/

namespace Coelestis.QuantumInformation

/-- The absolute CHSH value of a finite-dimensional quantum behavior is at most 2√2. -/
theorem chsh_abs_le_two_mul_sqrt_two (p : QIT.Bell.CHSHBehavior)
    (hp : QIT.Bell.IsQuantum p) : |QIT.Bell.CHSH.value p| ≤ 2 * Real.sqrt 2 := by
  sorry

/-- The Popescu–Rohrlich box is no-signaling but has no finite quantum realization. -/
theorem pr_box_no_signaling_not_quantum :
    QIT.Bell.IsNoSignaling QIT.Bell.CHSH.prBox ∧ ¬ QIT.Bell.IsQuantum QIT.Bell.CHSH.prBox := by
  sorry

/-- QI-11.4. A finite-dimensional quantum behavior attains the positive CHSH
bound. The intended witness is the singlet with two projective measurements
per party. This is an existence result, with no uniqueness assertion. -/
theorem tsirelson_attained :
    ∃ p : QIT.Bell.CHSHBehavior, QIT.Bell.IsQuantum p ∧
      QIT.Bell.CHSH.value p = 2 * Real.sqrt 2 := by
  sorry

end Coelestis.QuantumInformation
