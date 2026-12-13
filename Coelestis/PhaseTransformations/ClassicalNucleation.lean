import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# PT-03 · Classical nucleation: critical radius and barrier (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/ClassicalNucleation.lean`,
under the same names. Catalogue id PT-03.

**Proof sketch.** `ΔG` is a polynomial with derivative `8πrγ − 4πr²Δg = 4πr(2γ − rΔg)`; by
uniqueness of derivatives, `ΔG` has derivative `0` at `r > 0` exactly when `2γ = rΔg`. The barrier
is a direct substitution of `r* = 2γ/Δg`. For the maximum, write `γ = Δg r*/2`; then
`ΔG(r*) − ΔG(r) = (2πΔg/3)(r − r*)²(2r + r*)`, which is nonnegative for `r ≥ 0` since `r* > 0`.
-/

namespace Coelestis.PhaseTransformations

open Real

/-- Free energy of formation of a spherical nucleus of radius `r`, with interfacial free energy
`γ` per area and driving force `Δg` per volume: `4πr²γ − (4/3)πr³Δg`. -/
noncomputable def nucleationFreeEnergy (γ Δg r : ℝ) : ℝ :=
  4 * π * r ^ 2 * γ - 4 / 3 * π * r ^ 3 * Δg

/-- Critical radius `r* = 2γ/Δg`. -/
noncomputable def criticalRadius (γ Δg : ℝ) : ℝ := 2 * γ / Δg

/-- Nucleation barrier `16πγ³/(3Δg²)`. -/
noncomputable def nucleationBarrier (γ Δg : ℝ) : ℝ := 16 * π * γ ^ 3 / (3 * Δg ^ 2)

/-- The derivative of `ΔG` at `r` is `8πrγ − 4πr²Δg`. -/
private theorem hasDerivAt_nucleationFreeEnergy (γ Δg r : ℝ) :
    HasDerivAt (nucleationFreeEnergy γ Δg) (8 * π * r * γ - 4 * π * r ^ 2 * Δg) r := by
  have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 := (hp2.const_mul (4 * π)).mul_const γ
  have h3 := (hp3.const_mul (4 / 3 * π)).mul_const Δg
  have hfun : nucleationFreeEnergy γ Δg =
      fun y => 4 * π * y ^ 2 * γ - 4 / 3 * π * y ^ 3 * Δg := rfl
  have hval : 8 * π * r * γ - 4 * π * r ^ 2 * Δg =
      4 * π * (2 * r) * γ - 4 / 3 * π * (3 * r ^ 2) * Δg := by ring
  rw [hfun, hval]
  exact HasDerivAt.sub h2 h3

/-- **Critical radius.** On `r > 0`, the derivative of `ΔG` vanishes at `r` exactly when
`r = 2γ/Δg`: the critical radius is the unique positive critical point. The sign of `γ` is not
needed here; when `γ ≤ 0` there is simply no positive critical point. -/
theorem hasDerivAt_nucleationFreeEnergy_zero_iff {γ Δg r : ℝ} (hΔg : 0 < Δg) (hr : 0 < r) :
    HasDerivAt (nucleationFreeEnergy γ Δg) 0 r ↔ r = criticalRadius γ Δg := by
  constructor
  · intro h
    have hzero := (hasDerivAt_nucleationFreeEnergy γ Δg r).unique h
    have hfac : 4 * π * r * (2 * γ - r * Δg) = 0 := by linarith
    have hπr : 4 * π * r ≠ 0 := by positivity
    have hlin : 2 * γ - r * Δg = 0 := (mul_eq_zero.mp hfac).resolve_left hπr
    rw [criticalRadius, eq_div_iff hΔg.ne']
    linarith
  · intro h
    convert hasDerivAt_nucleationFreeEnergy γ Δg r using 1
    rw [h, criticalRadius]
    field_simp
    ring

/-- **Barrier.** The free energy at the critical radius is `16πγ³/(3Δg²)`. -/
theorem nucleationFreeEnergy_criticalRadius {γ Δg : ℝ} (hγ : 0 < γ) (hΔg : 0 < Δg) :
    nucleationFreeEnergy γ Δg (criticalRadius γ Δg) = nucleationBarrier γ Δg := by
  rw [nucleationFreeEnergy, criticalRadius, nucleationBarrier]
  field_simp
  ring

/-- **Maximum.** The critical radius is a global maximum of `ΔG` on `r ≥ 0`. -/
theorem nucleationFreeEnergy_le_criticalRadius {γ Δg r : ℝ} (hγ : 0 < γ) (hΔg : 0 < Δg)
    (hr : 0 ≤ r) :
    nucleationFreeEnergy γ Δg r ≤ nucleationFreeEnergy γ Δg (criticalRadius γ Δg) := by
  set rs := criticalRadius γ Δg with hrs
  have hγ' : γ = Δg * rs / 2 := by
    rw [hrs, criticalRadius]; field_simp
  have hrs0 : 0 < rs := by rw [hrs, criticalRadius]; positivity
  have hdiff : nucleationFreeEnergy γ Δg rs - nucleationFreeEnergy γ Δg r =
      2 * π * Δg / 3 * ((r - rs) ^ 2 * (2 * r + rs)) := by
    rw [nucleationFreeEnergy, nucleationFreeEnergy, hγ']; ring
  have hnn : 0 ≤ 2 * π * Δg / 3 * ((r - rs) ^ 2 * (2 * r + rs)) := by
    have : 0 ≤ 2 * r + rs := by linarith
    positivity
  linarith

end Coelestis.PhaseTransformations
