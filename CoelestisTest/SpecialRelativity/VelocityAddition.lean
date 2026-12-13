import Coelestis.SpecialRelativity.VelocityAddition

/-!
# Tests for SR-02 · Relativistic velocity addition and additivity of rapidity

1. **The hypotheses can hold together** (the statements are not vacuous): `β₁ = β₂ = 1/2` are
   speeds below `c`, and Physlib's boost along the `x` axis of 3+1 space-time exists for them and for
   their composition.
2. **Known answers**: `0.5 ⊕ 0.5 = 0.8` (two half-light-speed boosts give `0.8 c`, not `c`);
   `0.9 ⊕ 0.9 = 180/181`; light speed composed with `-0.5` is still light speed;
   `γ(1/2)² = 4/3`; the boost matrix at rest is the identity.
3. The composition laws applied to these values: `Λ(1/2) Λ(1/2) = Λ(4/5)`, and
   `artanh (4/5) = 2 artanh (1/2)`.
-/

namespace Coelestis.SpecialRelativity.Test

open Coelestis.SpecialRelativity LorentzGroup

theorem half_lt : |(1 / 2 : ℝ)| < 1 := by norm_num [abs_of_pos]

/-- Test 1: speeds below `c` exist, so the hypotheses of SR-02.2, SR-02.3, SR-02.6 are satisfiable. -/
example : ∃ β₁ β₂ : ℝ, |β₁| < 1 ∧ |β₂| < 1 ∧ β₁ ≠ 0 := ⟨1 / 2, 1 / 2, half_lt, half_lt, by norm_num⟩

/-- Known answer: `0.5 ⊕ 0.5 = 0.8`. -/
example : velAdd (1 / 2) (1 / 2) = 4 / 5 := by norm_num [velAdd]

/-- Known answer: `0.9 ⊕ 0.9 = 180/181 ≈ 0.9945`. -/
example : velAdd (9 / 10) (9 / 10) = 180 / 181 := by norm_num [velAdd]

/-- Known answer: `c ⊕ (-0.5 c) = c`. -/
example : velAdd 1 (-1 / 2) = 1 := by norm_num [velAdd]

/-- Known answer: `γ(1/2)² = 4/3`, from Physlib's `γ_sq`. -/
example : γ (1 / 2) ^ 2 = 4 / 3 := by rw [γ_sq _ half_lt]; norm_num

/-- Known answer: the boost at rest is the identity. -/
example : boostMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostMatrix]

/-- Composition applied: `Λ(1/2) Λ(1/2) = Λ(4/5)`. -/
example : boostMatrix (1 / 2) * boostMatrix (1 / 2) = boostMatrix (4 / 5) := by
  rw [boostMatrix_mul half_lt half_lt]; norm_num [velAdd]

/-- Rapidities add: `artanh (4/5) = 2 artanh (1/2)`. -/
example : Real.artanh (4 / 5) = 2 * Real.artanh (1 / 2) := by
  have h := artanh_velAdd half_lt half_lt
  norm_num [velAdd] at h
  rw [h]; ring

/-- Physlib's 3+1 boosts along `x` compose: `boost 0 (1/2) * boost 0 (1/2) = boost 0 (4/5)`. -/
example (h : |velAdd (1 / 2) (1 / 2)| < 1) :
    boost (0 : Fin 3) (1 / 2) half_lt * boost 0 (1 / 2) half_lt = boost 0 (velAdd (1 / 2) (1 / 2)) h :=
  boost_mul_boost 0 half_lt half_lt h

/-- Non-vacuity of SR-02.7: the closure hypothesis holds for `1/2 ⊕ 1/2`. -/
example : |velAdd (1 / 2) (1 / 2)| < 1 := abs_velAdd_lt_one half_lt half_lt

end Coelestis.SpecialRelativity.Test
