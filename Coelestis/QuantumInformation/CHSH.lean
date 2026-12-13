import QIT.Nonlocality.Bell

/-!
# QI-04 · Two-sided CHSH bound

In the finite two-setting, binary-outcome local model, the CHSH value lies in
`[-2, 2]`. Flipping Alice's outputs in a deterministic strategy reverses the
CHSH value. The known deterministic upper bound therefore gives a lower bound,
which extends to local behaviors by their finite convex decomposition.
-/

namespace Coelestis.QuantumInformation

open QIT.Bell

private theorem deterministic_chsh_ge_neg_two
    (strategy : DeterministicStrategy (Fin 2) (Fin 2) Bool Bool) :
    -(2 : ℝ) ≤ CHSH.value (deterministicBehavior strategy) := by
  have flip_sign (a : Bool) : CHSH.outcomeSign (!a) = -CHSH.outcomeSign a := by
    cases a <;> norm_num [CHSH.outcomeSign]
  let flipped : DeterministicStrategy (Fin 2) (Fin 2) Bool Bool :=
    (fun x => !(strategy.1 x), strategy.2)
  have flipped_value : CHSH.value (deterministicBehavior flipped) =
      -CHSH.value (deterministicBehavior strategy) := by
    simp only [CHSH.value_eq_correlators, CHSH.correlator_deterministicBehavior,
      flipped, flip_sign]
    ring
  apply neg_le.mp
  rw [← flipped_value]
  exact CHSH.value_deterministicBehavior_le_two flipped

/-- The two-sided CHSH bound for Lean-QIT's local behaviors. -/
theorem chsh_abs_le_two (p : CHSHBehavior) (hp : IsLocal p) : |CHSH.value p| ≤ 2 := by
  refine abs_le.mpr ⟨?_, CHSH.value_le_two_of_isLocal p hp⟩
  rcases hp with ⟨ι, fintype, weights, strategies, hnonneg, hsum, htable⟩
  let : Fintype ι := fintype
  rw [CHSH.value, htable, CHSH.tableValue_sum_smul]
  calc
    -(2 : ℝ) = ∑ i, weights i * (-2) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, weights i * CHSH.tableValue (deterministicBehavior (strategies i)).realTable :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (deterministic_chsh_ge_neg_two (strategies i)) (hnonneg i)

end Coelestis.QuantumInformation
