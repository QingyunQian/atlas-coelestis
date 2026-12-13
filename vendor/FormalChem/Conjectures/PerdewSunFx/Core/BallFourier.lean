import Conjectures.PerdewSunFx.Core.SlaterExchange
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory Set Metric
open scoped InnerProductSpace Topology Interval

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def splitSpace : Point3 ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem split_preserves : MeasurePreserving splitSpace volume volume := by
  unfold splitSpace
  apply ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))

private theorem split_sq (v : Point3) : ‖v‖ ^ 2 = (splitSpace v).1 ^ 2 + ‖(splitSpace v).2‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  change v 0 ^ 2 + _ = v 0 ^ 2 + _
  congr 1

/-- Fourier cosine integral over the frequency ball of radius R. -/
def ballFourier (R : ℝ) (v : Point3) : ℝ := ∫ ξ in ball (0 : Point3) R, Real.cos ⟪ξ,v⟫_ℝ

private theorem ballFourier_axis (R a : ℝ) (hR : 0 < R) :
    ballFourier R (EuclideanSpace.single 0 a) =
    Real.pi * ∫ z in -R..R, Real.cos (a*z) * (R^2 - z^2) := by
  let F (v : Point3) := (ball (0 : Point3) R).indicator (fun ξ => Real.cos (a * ξ 0)) v
  have hi : Integrable F := (integrable_indicator_iff measurableSet_ball).2
    ((by fun_prop : Continuous (fun ξ : Point3 => Real.cos (a * ξ 0))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Point3) R) |>.mono_set ball_subset_closedBall)
  have hslice (z : ℝ) : (∫ y : Plane, F (splitSpace.symm (z,y))) =
      (Ioo (-R) R).indicator (fun t => Real.pi * (Real.cos (a*t) * (R^2-t^2))) z := by
    have hnorm (y : Plane) : ‖splitSpace.symm (z,y)‖^2 = z^2 + ‖y‖^2 := by
      simpa using split_sq (splitSpace.symm (z,y))
    have hfst (y : Plane) : (splitSpace.symm (z,y)) 0 = z :=
      congrArg Prod.fst (splitSpace.apply_symm_apply (z,y))
    by_cases hz : z ∈ Ioo (-R) R
    · have hp : 0 < R^2 - z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (by linarith [hz.1] : 0 < R+z)]
      have eq (y : Plane) : F (splitSpace.symm (z,y)) =
          (ball (0 : Plane) (Real.sqrt (R^2-z^2))).indicator (fun _ => Real.cos (a*z)) y := by
        have iff' : splitSpace.symm (z,y) ∈ ball 0 R ↔ y ∈ ball 0 (Real.sqrt (R^2-z^2)) := by
          simp only [mem_ball_zero_iff]
          rw [← sq_lt_sq₀ (norm_nonneg _) hR.le, ← sq_lt_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _),
            Real.sq_sqrt hp.le, hnorm]
          constructor <;> intro h <;> linarith
        by_cases h : y ∈ ball (0 : Plane) (Real.sqrt (R^2-z^2))
        · simp [F, iff'.2 h, h, hfst]
        · simp [F, mt iff'.1 h, h]
      simp_rw [eq]
      rw [integral_indicator_const _ measurableSet_ball, indicator_of_mem hz]
      simp [Measure.real, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal Real.pi_nonneg,
        Real.sq_sqrt hp.le, mul_comm]
      ring
    · have zero (y : Plane) : F (splitSpace.symm (z,y)) = 0 := by
        apply indicator_of_notMem
        simp only [mem_ball_zero_iff, not_lt]
        rw [← sq_le_sq₀ hR.le (norm_nonneg _), hnorm]
        rcases not_and_or.mp hz with h | h
        · nlinarith [sq_nonneg ‖y‖, sq_le_sq₀ hR.le (by linarith : 0 ≤ -z) |>.2 (by linarith)]
        · nlinarith [sq_nonneg ‖y‖, sq_le_sq₀ hR.le (hR.le.trans (le_of_not_gt h)) |>.2 (le_of_not_gt h)]
      simp [zero, hz]
  unfold ballFourier
  simp only [EuclideanSpace.inner_single_right, conj_trivial]
  rw [← integral_indicator measurableSet_ball]
  change ∫ x, F x = _
  rw [← split_preserves.symm.integral_comp' F]
  change (∫ p : ℝ × Plane, (F ∘ splitSpace.symm) p ∂volume.prod volume) = _
  rw [integral_prod _ ((split_preserves.symm.integrable_comp_emb splitSpace.symm.measurableEmbedding).2 hi)]
  simp_rw [Function.comp_apply, hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R), intervalIntegral.integral_const_mul]

theorem ballFourier_slice {R : ℝ} (hR : 0 < R) (v : Point3) :
    ballFourier R v = Real.pi * ∫ z in -R..R, Real.cos (‖v‖*z) * (R^2-z^2) := by
  let w : Point3 := EuclideanSpace.single 0 ‖v‖
  let O := Submodule.reflection (ℝ ∙ (v-w))ᗮ
  have hvw : ‖v‖ = ‖w‖ := by simp [w]
  have hov : O v = w := Submodule.reflection_sub hvw
  have heq : ballFourier R v = ballFourier R w := by
    unfold ballFourier
    have hp : O ⁻¹' ball 0 R = ball 0 R := by ext x; simp
    symm
    rw [← O.measurePreserving.setIntegral_preimage_emb O.toMeasurableEquiv.measurableEmbedding, hp]
    simp [← hov, LinearIsometryEquiv.inner_map_map]
  exact heq.trans (ballFourier_axis R ‖v‖ hR)

private theorem symmetric_integral_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) :
    HasDerivAt (fun s => ∫ t in -s..s, f t) (f R + f (-R)) R := by
  let G (x : ℝ) := ∫ t in 0..x, f t
  have hd (x : ℝ) : HasDerivAt G (f x) x := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he (s : ℝ) : (∫ t in -s..s, f t) = G s - G (-s) := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (-s)) (hf.intervalIntegrable (-s) s)
    dsimp [G]; linarith
  simp_rw [he]
  convert (hd R).sub ((hd (-R)).comp R (hasDerivAt_neg R)) using 1 <;> first | rfl | ring

/-- The radius derivative of a frequency-ball integral is its spherical shell integral. -/
theorem ballFourier_hasDerivAt {R : ℝ} (hR : 0 < R) (v : Point3) :
    HasDerivAt (fun s => ballFourier s v) (4 * Real.pi * R^2 * Real.sinc (R*‖v‖)) R := by
  let f (z : ℝ) := Real.cos (‖v‖*z)
  let g (z : ℝ) := f z * z^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he (s : ℝ) (hs : 0 < s) : ballFourier s v =
      Real.pi * (s^2 * (∫ z in -s..s, f z) - ∫ z in -s..s, g z) := by
    rw [ballFourier_slice hs]
    congr 1
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hf.const_mul _).intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [f,g]; ring
  have hcos : (∫ z in -R..R, f z) = 2 * R * Real.sinc (R*‖v‖) := by
    by_cases h : ‖v‖ = 0
    · simp [f,h]; ring
    · dsimp [f]
      rw [intervalIntegral.integral_comp_mul_left Real.cos h, integral_cos,
        Real.sinc_of_ne_zero (mul_ne_zero hR.ne' h)]
      simp only [mul_neg, Real.sin_neg, smul_eq_mul]
      rw [mul_comm ‖v‖ R]
      field_simp
      ring
  have hd := ((((hasDerivAt_pow 2 R).mul (symmetric_integral_hasDerivAt f hf R)).sub
    (symmetric_integral_hasDerivAt g hg R)).const_mul Real.pi)
  apply HasDerivAt.congr_deriv (hd.congr_of_eventuallyEq ?_)
  · rw [hcos]
    dsimp [f,g]
    ring
  · filter_upwards [Ioi_mem_nhds hR] with s hs using he s hs

end
end PerdewSunFx
