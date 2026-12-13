import QIT.Nonlocality.Tsirelson

/-! Local deterministic strategies attain both endpoints of the CHSH bound. -/

namespace Coelestis.QuantumInformation

open QIT.Bell

example : CHSH.value (deterministicBehavior
    ((fun _ : Fin 2 => false), (fun _ : Fin 2 => false))) = 2 := by
  norm_num [CHSH.value_eq_correlators, CHSH.correlator_deterministicBehavior,
    CHSH.outcomeSign]

example : CHSH.value (deterministicBehavior
    ((fun _ : Fin 2 => true), (fun _ : Fin 2 => false))) = -2 := by
  norm_num [CHSH.value_eq_correlators, CHSH.correlator_deterministicBehavior,
    CHSH.outcomeSign]

example : ∃ p : CHSHBehavior, IsLocal p := by
  exact ⟨deterministicBehavior ((fun _ : Fin 2 => false), (fun _ : Fin 2 => false)),
    deterministic_isLocal _⟩

-- QI-11 uses the same CHSH sign convention as QI-04. For a quantum
-- realization, matching all probabilities suffices to transfer the upper bound.
example (p : CHSHBehavior) (hp : IsQuantum p) : CHSH.value p ≤ 2 * Real.sqrt 2 := by
  obtain ⟨R, h⟩ := hp
  have same : CHSH.value p = R.chshValue := by
    simp only [CHSH.value, CHSH.tableValue, CHSH.tableCorrelator, Behavior.realTable,
      QuantumRealization.chshValue, QuantumRealization.chshCorrelator, h]
  rw [same]
  exact QuantumRealization.chshValue_le_two_mul_sqrt_two R

end Coelestis.QuantumInformation
