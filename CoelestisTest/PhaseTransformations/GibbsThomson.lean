import Coelestis.PhaseTransformations.GibbsThomson

/-!
# Tests for PT-01 · Gibbs–Thomson (Kelvin) relation

1. **The hypotheses can hold together**: `γ = Ω = kT = c∞ = 1`, `r = 2`, `μ° = 0`; the flat
   equilibrium gives `μ∞ = 0 + 1 · ln 1 = 0`, and `c = e` satisfies the curved-particle equilibrium
   `μ∞ + Δμ(2) = 0 + 1 = 1 · ln e`, because `Δμ(2) = 2·1·1/2 = 1`.
2. **Known answers**: `Δμ(2) = 1`, `c(2) = e`, `ln(c(2)/c∞) = 1`; the particle of radius `2`
   with `Ω = 1` has `n = 32π/3` atoms, and `radiusOfAtoms` returns radius `2` from it.
3. **Linearization**: at `x = 2γΩ/(r kT) = 1`, `|e − 2| ≤ 1`.
4. **Kelvin**: with `R = T = 1` the same numbers give `p/p∞ = e`.
-/

namespace Coelestis.PhaseTransformations.Test

open Real

/-- Test 2: `Δμ = 2γΩ/r = 1` at `γ = Ω = 1`, `r = 2`. -/
example : chemicalPotentialShift 1 1 2 = 1 := by
  rw [chemicalPotentialShift_eq one_pos two_pos]; norm_num

/-- Test 2: `n(2) = (4/3)π · 8 / 1 = 32π/3` and the inverse radius is `2`. -/
example : particleAtoms 1 2 = 32 * π / 3 := by
  norm_num [particleAtoms]; ring

example : radiusOfAtoms 1 (particleAtoms 1 2) = 2 :=
  radiusOfAtoms_particleAtoms one_pos (by norm_num)

/-- Test 2: `c(2) = e` and `ln(c(2)/c∞) = 1`. -/
example : gibbsThomsonSolubility 1 1 1 1 2 = exp 1 := by
  norm_num [gibbsThomsonSolubility]

example : log (gibbsThomsonSolubility 1 1 1 1 2 / 1) = 1 := by
  rw [log_div_gibbsThomsonSolubility one_ne_zero]; norm_num

/-- Test 1: the equilibrium hypotheses hold together, and the theorem then returns `c = e`. -/
example : (0 : ℝ) = 0 + 1 * log 1 ∧
    (0 : ℝ) + chemicalPotentialShift 1 1 2 = 0 + 1 * log (exp 1) := by
  refine ⟨by simp, ?_⟩
  rw [chemicalPotentialShift_eq one_pos two_pos, log_exp]; norm_num

private theorem curved_eq : (0 : ℝ) + chemicalPotentialShift 1 1 2 = 0 + 1 * log (exp 1) := by
  rw [chemicalPotentialShift_eq one_pos two_pos, log_exp]; norm_num

example : exp 1 = gibbsThomsonSolubility 1 1 1 1 2 :=
  eq_gibbsThomsonSolubility_of_chemicalPotential_eq one_pos (exp_pos 1) one_pos one_pos two_pos
    (by simp) curved_eq

example : log (exp 1 / 1) = 2 * 1 * 1 / (2 * 1) :=
  log_div_eq_of_chemicalPotential_eq one_pos (exp_pos 1) one_pos one_pos two_pos (by simp) curved_eq

/-- Test 1: the solubility exceeds `c∞` and the derived inequality agrees: `1 < e`. -/
example : (1 : ℝ) < gibbsThomsonSolubility 1 1 1 1 2 :=
  lt_gibbsThomsonSolubility one_pos one_pos one_pos one_pos two_pos

/-- Test 3: linearization at `x = 1`: `|e − 1·(1 + 1)| ≤ 1 · 1²`. -/
example : |exp 1 - 2| ≤ 1 := by
  have h := abs_gibbsThomsonSolubility_sub_linear_le (cinf := 1) (γ := 1) (Ω := 1) (kT := 1)
    (r := 2) (by norm_num)
  norm_num [gibbsThomsonSolubility] at h
  linarith [h]

/-- Test 4: Kelvin with `R = T = 1`: `p/p∞ = e`. -/
example : exp 1 / 1 = exp (2 * 1 * 1 / (2 * (1 * 1))) :=
  kelvin_div_eq (μinf := 0) (μ0 := 0) one_pos one_pos (exp_pos 1) one_pos one_pos two_pos (by simp)
    (by rw [chemicalPotentialShift_eq one_pos two_pos, log_exp]; norm_num)

example : exp 1 = Stoodfast.Physics.Thermo.kelvinPressure 1 1 1 2 1 1 :=
  eq_kelvinPressure_of_chemicalPotential_eq (μinf := 0) (μ0 := 0) one_pos one_pos (exp_pos 1)
    one_pos one_pos two_pos
    (by simp) (by rw [chemicalPotentialShift_eq one_pos two_pos, log_exp]; norm_num)

end Coelestis.PhaseTransformations.Test
