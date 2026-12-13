import Coelestis.PhaseTransformations.ClassicalNucleation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# PT-08 · Heterogeneous nucleation on a flat substrate (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/HeterogeneousNucleation.lean`,
under the same names. Catalogue id PT-08. Builds on PT-03
(`Coelestis.PhaseTransformations.ClassicalNucleation`): `nucleationFreeEnergy`, `criticalRadius`,
`nucleationBarrier` and the three PT-03 theorems are reused.

**Proof sketch.** Write `c = cos θ`. Young's equation turns the base term into
`−γ_lv c · πr²(1 − c²)`, and `2(1 − c) − c(1 − c²) = (1 − c)²(2 + c)`, so the surface terms are
`f(θ) · 4πr²γ_lv` and the volume term is `f(θ) · (4/3)πr³Δg_v`: `ΔG_het = f(θ)ΔG_hom` identically
in `r`. Since `f(θ) > 0` on `(0, π)`, scaling by `f(θ)` preserves critical points and maxima, so the
PT-03 results carry over. For the bounds, `4f = 2 − 3c + c³ = (1 − c)²(2 + c)` and
`4(1 − f) = (1 + c)²(2 − c)`. For monotonicity, `4(f(a) − f(b)) = (c_b − c_a)(3 − c_a² − c_a c_b − c_b²)`
in terms of `c = cos`, and `cos` is strictly decreasing on `[0, π]`.
-/

namespace Coelestis.PhaseTransformations

open Real Filter Topology

/-- Volume of a spherical cap of radius `r` with contact angle `θ` on a flat substrate:
`(πr³/3)(2 + cos θ)(1 − cos θ)²`. -/
noncomputable def capVolume (r θ : ℝ) : ℝ :=
  π * r ^ 3 / 3 * ((2 + cos θ) * (1 - cos θ) ^ 2)

/-- Area of the curved (nucleus–parent) surface of the cap: `2πr²(1 − cos θ)`. -/
noncomputable def capArea (r θ : ℝ) : ℝ := 2 * π * r ^ 2 * (1 - cos θ)

/-- Area of the flat (nucleus–substrate) base of the cap: `πr² sin²θ`. -/
noncomputable def capBaseArea (r θ : ℝ) : ℝ := π * r ^ 2 * sin θ ^ 2

/-- Free energy of formation of a spherical-cap nucleus on a flat substrate:
`−V Δg_v + γ_lv A_cap + (γ_ls − γ_sv) A_base`. Here `γ_lv` is the nucleus–parent interfacial
energy (the `γ` of PT-03), `γ_ls` the nucleus–substrate and `γ_sv` the parent–substrate energy. -/
noncomputable def hetNucleationFreeEnergy (γlv γls γsv Δg θ r : ℝ) : ℝ :=
  -(capVolume r θ * Δg) + γlv * capArea r θ + (γls - γsv) * capBaseArea r θ

/-- Volmer's shape factor `f(θ) = (2 + cos θ)(1 − cos θ)²/4`. -/
noncomputable def shapeFactor (θ : ℝ) : ℝ := (2 + cos θ) * (1 - cos θ) ^ 2 / 4

/-- **Reduction to homogeneous nucleation.** Under Young's equation
`γ_sv = γ_ls + γ_lv cos θ`, the spherical-cap free energy is `f(θ)` times the homogeneous
free energy of PT-03, for every radius `r`. -/
theorem hetNucleationFreeEnergy_eq {γlv γls γsv Δg θ : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (r : ℝ) :
    hetNucleationFreeEnergy γlv γls γsv Δg θ r = shapeFactor θ * nucleationFreeEnergy γlv Δg r := by
  have hsin : sin θ ^ 2 = 1 - cos θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
  rw [hetNucleationFreeEnergy, capVolume, capArea, capBaseArea, shapeFactor, nucleationFreeEnergy,
    hYoung, hsin]
  ring

/-- The shape factor is strictly between `0` and `1` for a contact angle `0 < θ < π`. -/
theorem shapeFactor_pos_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    0 < shapeFactor θ ∧ shapeFactor θ < 1 := by
  have hlt : cos θ < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
  have hgt : -1 < cos θ := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
  have h1 : 0 < 1 - cos θ := by linarith
  have h2 : 0 < 2 + cos θ := by linarith
  have h3 : 0 < 1 + cos θ := by linarith
  have h4 : 0 < 2 - cos θ := by linarith
  refine ⟨by rw [shapeFactor]; positivity, ?_⟩
  have hdiff : 1 - shapeFactor θ = (1 + cos θ) ^ 2 * (2 - cos θ) / 4 := by
    rw [shapeFactor]; ring
  have : 0 < (1 + cos θ) ^ 2 * (2 - cos θ) / 4 := by positivity
  linarith

/-- **Critical radius.** For `0 < θ < π` the heterogeneous critical radius equals the
homogeneous one: on `r > 0` the derivative of `ΔG_het` vanishes exactly at `r = 2γ_lv/Δg_v`. -/
theorem hasDerivAt_hetNucleationFreeEnergy_zero_iff {γlv γls γsv Δg θ r : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (hθ0 : 0 < θ) (hθπ : θ < π) (hΔg : 0 < Δg) (hr : 0 < r) :
    HasDerivAt (hetNucleationFreeEnergy γlv γls γsv Δg θ) 0 r ↔ r = criticalRadius γlv Δg := by
  have hfun : hetNucleationFreeEnergy γlv γls γsv Δg θ =
      fun x => shapeFactor θ * nucleationFreeEnergy γlv Δg x :=
    funext (hetNucleationFreeEnergy_eq hYoung)
  have hf : shapeFactor θ ≠ 0 := (shapeFactor_pos_lt_one hθ0 hθπ).1.ne'
  rw [← hasDerivAt_nucleationFreeEnergy_zero_iff hΔg hr, hfun]
  constructor
  · intro h
    have h' := h.const_mul (shapeFactor θ)⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hf, one_mul] at h'
    exact h'
  · intro h
    simpa using h.const_mul (shapeFactor θ)

/-- **Barrier.** The heterogeneous barrier at the critical radius is `f(θ)` times the
homogeneous barrier `16πγ_lv³/(3Δg_v²)`. -/
theorem hetNucleationFreeEnergy_criticalRadius {γlv γls γsv Δg θ : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (hγ : 0 < γlv) (hΔg : 0 < Δg) :
    hetNucleationFreeEnergy γlv γls γsv Δg θ (criticalRadius γlv Δg) =
      shapeFactor θ * nucleationBarrier γlv Δg := by
  rw [hetNucleationFreeEnergy_eq hYoung, nucleationFreeEnergy_criticalRadius hγ hΔg]

/-- **Maximum.** For `0 < θ < π` the critical radius is a global maximum of `ΔG_het` on `r ≥ 0`. -/
theorem hetNucleationFreeEnergy_le_criticalRadius {γlv γls γsv Δg θ r : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (hθ0 : 0 < θ) (hθπ : θ < π) (hγ : 0 < γlv)
    (hΔg : 0 < Δg) (hr : 0 ≤ r) :
    hetNucleationFreeEnergy γlv γls γsv Δg θ r ≤
      hetNucleationFreeEnergy γlv γls γsv Δg θ (criticalRadius γlv Δg) := by
  rw [hetNucleationFreeEnergy_eq hYoung, hetNucleationFreeEnergy_eq hYoung]
  exact mul_le_mul_of_nonneg_left (nucleationFreeEnergy_le_criticalRadius hγ hΔg hr)
    (shapeFactor_pos_lt_one hθ0 hθπ).1.le

/-- **Complete wetting limit.** `f(θ) → 0` as `θ → 0`. -/
theorem tendsto_shapeFactor_zero : Tendsto shapeFactor (𝓝 0) (𝓝 0) := by
  have hcont : Continuous shapeFactor := by
    unfold shapeFactor; fun_prop
  have h0 : shapeFactor 0 = 0 := by norm_num [shapeFactor]
  simpa [h0] using hcont.tendsto 0

/-- At a right contact angle the barrier is halved: `f(π/2) = 1/2`. -/
theorem shapeFactor_pi_div_two : shapeFactor (π / 2) = 1 / 2 := by
  norm_num [shapeFactor]

/-- With no wetting (`θ = π`) the homogeneous barrier is recovered: `f(π) = 1`. -/
theorem shapeFactor_pi : shapeFactor π = 1 := by
  norm_num [shapeFactor]

/-- **Monotonicity.** `f` is strictly increasing on `[0, π]`. -/
theorem shapeFactor_strictMonoOn : StrictMonoOn shapeFactor (Set.Icc 0 π) := by
  intro a ha b hb hab
  have hcos : cos b < cos a := cos_lt_cos_of_nonneg_of_le_pi ha.1 hb.2 hab
  have hb1 := neg_one_le_cos b
  have ha1 := cos_le_one a
  set x := cos b
  set y := cos a
  have hkey : shapeFactor b - shapeFactor a = (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 4 := by
    rw [shapeFactor, shapeFactor]; ring
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [cos_le_one b]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [neg_one_le_cos a]
  have hxy : x * y < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hcos)]
  have hpos : 0 < (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 4 := by
    have : 0 < 3 - (x ^ 2 + x * y + y ^ 2) := by linarith
    have : 0 < y - x := by linarith
    positivity
  linarith

end Coelestis.PhaseTransformations
