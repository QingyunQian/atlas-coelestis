import Coelestis.Bonding.ChemicalHardness

/-!
# Tests for CB-07 · Chemical hardness

1. **The hypotheses can hold together:** two systems with `η_A = η_B = 1`, so `η_A + η_B > 0` and
   each `η_i > 0` (the hypotheses of `chargeTransfer_min` and `chargeTransfer_eq_twoAtom`).
2. **Known answers, three-point model.** `E(N-1) = 10`, `E(N) = 0`, `E(N+1) = -2` gives
   `I = 10`, `A = 2`, `μ = -6`, `η = 4`, curvature `8`, Mulliken `χ = 6`; the fitted quadratic
   `-6x + 4x²` returns the data, and the data are convex (`0 ≤ (10 - 2)/2`).
   A non-convex case `E(N-1) = 1`, `E(N) = 0`, `E(N+1) = -3` (`I = 1 < A = 3`) gives `η = -1 < 0`.
3. **Known answer, charge transfer.** `μ_A = -4`, `μ_B = -2`, `η_A = η_B = 1`: `ΔN* = 1/2`
   electrons flow to the more electronegative `A`, and `ΔE = -4/8 = -1/2`.
-/

namespace Coelestis.Bonding.Test

open Coelestis.Bonding

/-- Test 1: the hypotheses are satisfiable. -/
example : ∃ η : Fin 2 → ℝ, (∀ i, 0 < η i) ∧ 0 < η 0 + η 1 :=
  ⟨fun _ => 1, fun _ => one_pos, by norm_num⟩

/-- Test 2a: `I = 10`, `A = 2`, `μ = -6`, `η = 4`, curvature `8`, `χ_M = 6`. -/
example : ionizationEnergy 10 0 = 10 ∧ electronAffinity 0 (-2) = 2 ∧
    chemPotential 10 2 = -6 ∧ hardness 10 2 = 4 ∧ hardnessCurvature 10 2 = 8 ∧
    mullikenElectronegativity 10 2 = 6 := by
  simp only [ionizationEnergy, electronAffinity, chemPotential, hardness, hardnessCurvature,
    mullikenElectronegativity]
  norm_num

/-- Test 2b: the fitted quadratic is `-6x + 4x²`, evaluated at `x = 2` from the definition. -/
example : threePointQuad 10 0 (-2) 2 = 4 := by
  simp only [threePointQuad, chemPotential, hardness, ionizationEnergy, electronAffinity]
  norm_num

/-- Test 2c: convex data have nonnegative hardness (via the theorem). -/
example : 0 ≤ hardness (ionizationEnergy 10 0) (electronAffinity 0 (-2)) :=
  ((convex_iff_hardness_nonneg 10 0 (-2)).2.1).1
    (((convex_iff_hardness_nonneg 10 0 (-2)).1).1 (by norm_num))

/-- Test 2d: non-convex data (`I = 1 < A = 3`) give `η = -1`, and the quadratic is not convex. -/
example : hardness (ionizationEnergy 1 0) (electronAffinity 0 (-3)) = -1 ∧
    ¬ ConvexOn ℝ Set.univ (threePointQuad 1 0 (-3)) := by
  have hv : hardness (ionizationEnergy 1 0) (electronAffinity 0 (-3)) = -1 := by
    simp only [hardness, ionizationEnergy, electronAffinity]; norm_num
  refine ⟨hv, fun hc => ?_⟩
  have := ((convex_iff_hardness_nonneg 1 0 (-3)).2.2).2 hc
  rw [hv] at this
  norm_num at this

/-- Test 3a: `ΔN* = 1/2` and `ΔE = -1/2` for `μ = (-4, -2)`, `η = (1, 1)`. -/
example : ((-2 : ℝ) - -4) / (2 * (1 + 1)) = 1 / 2 ∧
    transferEnergy (-4) 1 (-2) 1 (1 / 2) = -1 / 2 := by
  simp only [transferEnergy, quadEnergyChange]; norm_num

/-- Test 3b: the same minimum value from `chargeTransfer_min`. -/
example : transferEnergy (-4) 1 (-2) 1 (((-2 : ℝ) - -4) / (2 * (1 + 1))) = -1 / 2 := by
  rw [(chargeTransfer_min (-4) 1 (-2) 1 (by norm_num)).1]; norm_num

end Coelestis.Bonding.Test
