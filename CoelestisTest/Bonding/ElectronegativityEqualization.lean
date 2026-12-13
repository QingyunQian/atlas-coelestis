import Coelestis.Bonding.ElectronegativityEqualization

/-!
# Tests for CB-09 · Electronegativity equalization

1. **The hypotheses can hold together** (the statements are not vacuous): two atoms with
   hardnesses `η = (1, 1) > 0`.
2. **Known answers** for a neutral diatomic with `χ = (1, 3)`, `η = (1, 1)`: the equalized
   electronegativity is `χ̄ = 2`, atom `A` carries charge `+1` and atom `B` charge `-1`;
   both atoms then have electronegativity `1 + 1·1 = 3 - 1·1 = 2`. The total energy at the
   optimum is `E = (1 + 1/2) + (-3 + 1/2) = -1`, below the neutral-atom value `0`.
3. **A hardness-weighted case:** `χ = (0, 3)`, `η = (2, 1)`, `Q = 0` gives `q_A = 1`,
   `χ̄ = (1·0 + 2·3)/3 = 2`, computed directly from the definitions.
-/

namespace Coelestis.Bonding.Test

open Coelestis.Bonding

lemma hη : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

/-- Test 1: the hypotheses are satisfiable. -/
example : ∃ η : Fin 2 → ℝ, ∀ i, 0 < η i := ⟨_, hη⟩

/-- Test 2a: `χ̄ = 2`, computed from the definition. -/
example : eqElectronegativity (![1, 3] : Fin 2 → ℝ) ![1, 1] 0 = 2 := by
  simp [eqElectronegativity, Fin.sum_univ_two]; norm_num

/-- Test 2b: `q_A = +1`, `q_B = -1`, from the definition. -/
example : eqCharge (![1, 3] : Fin 2 → ℝ) ![1, 1] 0 0 = 1 ∧
    eqCharge (![1, 3] : Fin 2 → ℝ) ![1, 1] 0 1 = -1 := by
  simp [eqCharge, eqElectronegativity, Fin.sum_univ_two]; norm_num

/-- Test 2c: the same charge from the two-atom formula. -/
example : eqCharge (![1, 3] : Fin 2 → ℝ) ![1, 1] 0 0 = 1 := by
  rw [(twoAtom_charge _ _ hη).1]; norm_num

/-- Test 2d: the optimal total energy is `-1`. -/
example : totalEnergy (![1, 3] : Fin 2 → ℝ) ![1, 1] (eqCharge ![1, 3] ![1, 1] 0) = -1 := by
  simp [totalEnergy, atomEnergy, eqCharge, eqElectronegativity, Fin.sum_univ_two]; norm_num

/-- Test 2e: the neutral configuration `q = 0` has strictly higher energy than the optimum. -/
example : totalEnergy (![1, 3] : Fin 2 → ℝ) ![1, 1] (eqCharge ![1, 3] ![1, 1] 0) <
    totalEnergy (![1, 3] : Fin 2 → ℝ) ![1, 1] 0 := by
  refine (eqCharge_unique_min _ _ hη 0).2 0 (by simp) fun h => ?_
  have := congrFun h 0
  simp [eqCharge, eqElectronegativity, Fin.sum_univ_two] at this
  norm_num at this

/-- Test 2f: both atoms end with electronegativity `2`, and `(1, -1)` is a constrained minimizer. -/
example : IsMinOn (totalEnergy (![1, 3] : Fin 2 → ℝ) ![1, 1]) {p | ∑ i, p i = 0} ![1, -1] := by
  rw [isMinOn_iff_equalized _ _ hη 0 _ (by simp [Fin.sum_univ_two])]
  refine ⟨2, fun i => ?_⟩
  fin_cases i <;> norm_num

/-- Test 3: hardness-weighted case `χ = (0, 3)`, `η = (2, 1)`: `q_A = 1`, `χ̄ = 2`. -/
example : eqCharge (![0, 3] : Fin 2 → ℝ) ![2, 1] 0 0 = 1 ∧
    eqElectronegativity (![0, 3] : Fin 2 → ℝ) ![2, 1] 0 = 2 := by
  simp [eqCharge, eqElectronegativity, Fin.sum_univ_two]; norm_num

end Coelestis.Bonding.Test
