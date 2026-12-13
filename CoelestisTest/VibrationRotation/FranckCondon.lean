import Coelestis.VibrationRotation.FranckCondon

/-!
# Tests for VR-08 · Franck–Condon principle (equal-frequency displaced oscillators)

1. **The hypotheses can hold together**: for every displacement `d` the coherent state
   `fcAmplitude d` is annihilated by the initial lowering operator and is normalized, so
   `franckCondon` applies to it.
2. **Known answer, no displacement**: for `d = 0` the Huang–Rhys factor is `0`, the `0–0` band
   carries all the intensity (`|⟨0′|0⟩|² = 1`) and the `0–1` band none; `b` reduces to `a′`.
3. **Known answer, `S = 1`**: for `d = √2` the Huang–Rhys factor is `1` and the `0–0` and `0–1`
   bands are equally intense, `e^{-1}` each; the `0–2` band is `e^{-1}/2`.
4. **Known answer, `S = 2`**: `d = 2` gives `S = 2` and `|⟨1′|0⟩|² = 2 e^{-2}`.
-/

namespace Coelestis.VibrationRotation.Test

open BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Test 1: the coherent state satisfies both hypotheses of `franckCondon`. -/
example (d : ℝ) : lowerLowering d (fcAmplitude d) = 0 ∧
    HasSum (fun n : ℕ => ‖(fcAmplitude d).coeff (Finsupp.single () n)‖ ^ 2) 1 :=
  ⟨lowerLowering_fcAmplitude d, fcFactor_hasSum_one d⟩

/-- Test 1 (continued): applying `franckCondon` to the witness. -/
example (d : ℝ) (n : ℕ) : ‖(fcAmplitude d).coeff (Finsupp.single () n)‖ ^ 2 =
    Real.exp (-huangRhys d) * huangRhys d ^ n / n.factorial :=
  franckCondon d _ (lowerLowering_fcAmplitude d) (fcFactor_hasSum_one d) n

/-- Test 2a: no displacement, no Huang–Rhys factor. -/
example : huangRhys 0 = 0 := by norm_num [huangRhys]

/-- Test 2b: no displacement, the `0–0` band has Franck–Condon factor `1`. -/
example : fcFactor 0 0 = 1 := by
  rw [fcFactor_eq_poisson]; norm_num [huangRhys]

/-- Test 2c: no displacement, the `0–1` band is forbidden. -/
example : fcFactor 0 1 = 0 := by
  rw [fcFactor_eq_poisson]; norm_num [huangRhys]

/-- Test 2d: with `d = 0` the initial lowering operator is the final one. -/
example (ψ : FormalFock Unit ℂ) : lowerLowering 0 ψ = annihilate () ψ := by
  rw [lowerLowering_eq]; simp

/-- Test 3a: `d = √2` gives `S = 1`. -/
theorem huangRhys_sqrt2 : huangRhys (Real.sqrt 2) = 1 := by
  rw [huangRhys, Real.sq_sqrt (by norm_num)]; norm_num

/-- Test 3b: for `S = 1` the `0–0` and `0–1` bands both have factor `e^{-1}`. -/
example : fcFactor (Real.sqrt 2) 0 = Real.exp (-1) ∧ fcFactor (Real.sqrt 2) 1 = Real.exp (-1) := by
  constructor <;> rw [fcFactor_eq_poisson, huangRhys_sqrt2] <;> norm_num

/-- Test 3c: for `S = 1` the `0–2` band has factor `e^{-1}/2`. -/
example : fcFactor (Real.sqrt 2) 2 = Real.exp (-1) / 2 := by
  rw [fcFactor_eq_poisson, huangRhys_sqrt2]; norm_num [Nat.factorial]

/-- Test 4: `d = 2` gives `S = 2` and `|⟨1′|0⟩|² = 2 e^{-2}`. -/
example : huangRhys 2 = 2 ∧ fcFactor 2 1 = 2 * Real.exp (-2) := by
  have hS : huangRhys 2 = 2 := by norm_num [huangRhys]
  refine ⟨hS, ?_⟩
  rw [fcFactor_eq_poisson, hS]; norm_num; ring

end Coelestis.VibrationRotation.Test
