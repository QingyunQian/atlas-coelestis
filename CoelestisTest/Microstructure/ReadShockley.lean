import Coelestis.Microstructure.ReadShockley
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for MK-04 · Read–Shockley energy of a low-angle grain boundary

1. **The hypotheses can hold together** (the statements are not vacuous): `E₀ = 1`, `A = 1`,
   `θ = 1/2` satisfies `0 < θ < e^A`; `θ = 3 > e` lies beyond the sign change; `θ = 2 ≠ θ_m = 1`
   is a point of strict inequality; and the dislocation-wall hypotheses hold for
   `μ = 4π`, `ν = 0`, `b = r₀ = α = 1` and every `θ > 0`.
2. **Known answers**: for `E₀ = A = 1` the maximum is at `θ_m = e⁰ = 1` with `γ_m = 1`; the
   energy vanishes exactly at `θ = e^A`; at `θ = θ_m` the normalised form equals `1`; and the
   dislocation wall with `μ = 4π`, `ν = 0`, `b = r₀ = α = 1`, `E_core = 0` gives `E₀ = 1`, `A = 0`.
-/

namespace Coelestis.Microstructure.Test

open Real Coelestis.Microstructure

/-- Witness for positivity: `γ(1/2) > 0` for `E₀ = A = 1`. -/
example : 0 < readShockley 1 1 (1 / 2) :=
  readShockley_pos one_pos (by norm_num)
    (by have := Real.add_one_le_exp (1 : ℝ); linarith)

/-- Witness beyond the sign change: `θ = 3 > e`. -/
example : readShockley 1 1 3 < 0 :=
  readShockley_neg one_pos Real.exp_one_lt_three

/-- Witness for the strict maximum: `γ(2) < γ(θ_m)` for `E₀ = A = 1`. -/
example : readShockley 1 1 2 < readShockley 1 1 (exp (1 - 1)) :=
  readShockley_lt_max one_pos two_pos (by norm_num)

/-- Known answer: `θ_m = 1`, `γ_m = 1` for `E₀ = A = 1`. -/
example : readShockley 1 1 (exp (1 - 1)) = 1 := by
  rw [readShockley_max_eq]; norm_num

/-- Known answer: the energy vanishes at `θ = e^A`. -/
example (E₀ A : ℝ) : readShockley E₀ A (exp A) = 0 := by
  simp [readShockley]

/-- Known answer: the normalised form is `1` at `θ = θ_m`. -/
example (A : ℝ) : readShockley 1 A (exp (A - 1)) / readShockley 1 A (exp (A - 1)) = 1 := by
  rw [readShockley_div_max one_ne_zero (exp_pos _), div_self (exp_pos _).ne']; simp

/-- Known answer: `γ'(θ_m) = 0`. -/
example (E₀ A : ℝ) : HasDerivAt (readShockley E₀ A) 0 (exp (A - 1)) := by
  have := hasDerivAt_readShockley E₀ A (exp_pos (A - 1))
  rwa [Real.log_exp, show A - 1 - (A - 1) = 0 by ring, mul_zero] at this

/-- Witness for the dislocation-wall hypotheses, and the known answer `E₀ = 1`, `A = 0` for
`μ = 4π`, `ν = 0`, `b = r₀ = α = 1`, `E_core = 0`. -/
example (θ : ℝ) (hθ : 0 < θ) :
    1 / (1 / θ) * ((4 * π) * 1 ^ 2 / (4 * π * (1 - 0)) * Real.log (1 * (1 / θ) / 1) + 0) =
      readShockley 1 0 θ := by
  have h := readShockley_of_dislocation_wall (μ := 4 * π) (ν := 0) (b := 1) (r₀ := 1) (α := 1)
    (E_core := 0) (by positivity) (by norm_num) one_pos one_pos one_pos hθ
  simp only at h
  rw [h]
  congr 1
  · field_simp; norm_num
  · simp

end Coelestis.Microstructure.Test
