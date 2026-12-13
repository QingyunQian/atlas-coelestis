import Coelestis.DefectsDiffusion.NernstEinstein

/-!
# Tests for DD-01 · Nernst–Einstein relation

1. **The hypotheses can hold together**: `n₀ = q = k = T = E = 1`, `B = 2`, `D = 2` satisfy
   `k, T, n₀ > 0`, `q, E ≠ 0` and `D = B k T`, so the Boltzmann profile carries zero flux at
   every point, and the chained theorem applies.
2. **The Einstein relation is not automatic**: with the same data but `D = 3 ≠ B k T = 2` the flux
   is not identically zero.
3. **Known answer**: `n = 3`, `q = 2`, `D = 4`, `kT = 1 · 2` give `σ = 3 · 4 · 4 / 2 = 24`, and a
   carrier with `B = D/(kT) = 2` drifting in `E = 5` carries `j = 2 · 3 · (2 · 2 · 5) = 120 = 24 · 5`.
4. **Known answer, inverse**: `σ = n q² B = 3 · 4 · 2 = 24` gives back `D = 24 · 1 · 2 / 12 = 4`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- Test 1: zero flux everywhere for compatible data. -/
theorem zeroFlux_example :
    ∀ x, particleFlux 2 2 1 (boltzmannProfile 1 1 1 1 (uniformFieldPotential 1))
      (uniformFieldPotential 1) x = 0 :=
  (zeroFlux_iff_einstein one_pos one_pos one_pos one_ne_zero one_ne_zero).mpr (by norm_num)

/-- Test 1 (continued): the chained Nernst–Einstein theorem applies to these hypotheses. -/
example (E : ℝ) : driftCurrent 3 1 2 E = nernstEinsteinConductivity 3 1 2 1 1 * E :=
  driftCurrent_eq_nernstEinstein_of_zeroFlux one_pos one_pos one_pos one_ne_zero one_ne_zero
    zeroFlux_example E

/-- Test 2: when `D ≠ B k T` the Boltzmann profile carries a non-zero flux somewhere. -/
example : ¬ ∀ x, particleFlux 3 2 1 (boltzmannProfile 1 1 1 1 (uniformFieldPotential 1))
      (uniformFieldPotential 1) x = 0 := by
  rw [zeroFlux_iff_einstein one_pos one_pos one_pos one_ne_zero one_ne_zero]
  norm_num

/-- Test 3: `σ = 24` for `n = 3`, `q = 2`, `D = 4`, `k = 1`, `T = 2`. -/
example : nernstEinsteinConductivity 3 2 4 1 2 = 24 := by
  norm_num [nernstEinsteinConductivity]

/-- Test 3 (continued): direct drift current `120 = 24 · 5`, consistent with the theorem. -/
example : driftCurrent 3 2 2 5 = 120 ∧
    driftCurrent 3 2 2 5 = nernstEinsteinConductivity 3 2 4 1 2 * 5 :=
  ⟨by norm_num [driftCurrent],
    driftCurrent_eq_nernstEinstein one_pos two_pos (by norm_num)⟩

/-- Test 4: the inverse formula recovers `D = 4` from `σ = 24`. -/
example : (4 : ℝ) = 24 * 1 * 2 / (3 * 2 ^ 2) :=
  diffusivity_of_conductivity (n := 3) (q := 2) (B := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Coelestis.DefectsDiffusion.Test
