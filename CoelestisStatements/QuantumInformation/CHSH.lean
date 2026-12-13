import QIT.Nonlocality.Bell

/-!
# QI-04 · Two-sided CHSH bound (proposed statement)

For the finite two-setting, binary-outcome model defined by Lean-QIT, `p` is a
normalized probability table. The hypothesis `IsLocal p` requires its real
table to be a finite convex combination of deterministic local strategies.
The conclusion bounds the absolute value of Lean-QIT's CHSH functional by two.
It does not assert the bound for every quantum or no-signaling behavior.
The statement awaits scientific review.
-/

namespace Coelestis.QuantumInformation

/-- The two-sided CHSH bound for Lean-QIT's local behaviors. -/
theorem chsh_abs_le_two (p : QIT.Bell.CHSHBehavior)
    (hp : QIT.Bell.IsLocal p) : |QIT.Bell.CHSH.value p| ≤ 2 := by
  sorry

end Coelestis.QuantumInformation
