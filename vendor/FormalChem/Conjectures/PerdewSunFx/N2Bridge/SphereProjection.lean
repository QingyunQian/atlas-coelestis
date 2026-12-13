import Conjectures.PerdewSunFx.N2Bridge.SphereMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Set Metric Real Filter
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

private def axialBall (f : ℝ → ℝ) (w : Point3) (R : ℝ) :=
  ∫ x in ball 0 R, f ⟪x,w⟫_ℝ

private theorem axialBall_axis (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) (hR : 0 < R) :
    axialBall f (EuclideanSpace.single 0 1) R =
      π * ∫ z in -R..R, f z * (R^2-z^2) := by
  let F (v : Point3) := (ball (0 : Point3) R).indicator (fun ξ => f (ξ 0)) v
  have hi : Integrable F := (integrable_indicator_iff measurableSet_ball).2
    ((by fun_prop : Continuous (fun ξ : Point3 => f (ξ 0))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Point3) R) |>.mono_set ball_subset_closedBall)
  have hslice (z : ℝ) : (∫ y : Plane, F (splitSpace.symm (z,y))) =
      (Ioo (-R) R).indicator (fun t => Real.pi * (f t * (R^2-t^2))) z := by
    have hnorm (y : Plane) : ‖splitSpace.symm (z,y)‖^2 = z^2 + ‖y‖^2 := by
      simpa using split_sq (splitSpace.symm (z,y))
    have hfst (y : Plane) : (splitSpace.symm (z,y)) 0 = z :=
      congrArg Prod.fst (splitSpace.apply_symm_apply (z,y))
    by_cases hz : z ∈ Ioo (-R) R
    · have hp : 0 < R^2 - z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (by linarith [hz.1] : 0 < R+z)]
      have eq (y : Plane) : F (splitSpace.symm (z,y)) =
          (ball (0 : Plane) (Real.sqrt (R^2-z^2))).indicator (fun _ => f z) y := by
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
  unfold axialBall
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [← integral_indicator measurableSet_ball]
  change ∫ x, F x = _
  rw [← split_preserves.symm.integral_comp' F]
  change (∫ p : ℝ × Plane, (F ∘ splitSpace.symm) p ∂volume.prod volume) = _
  rw [integral_prod _ ((split_preserves.symm.integrable_comp_emb splitSpace.symm.measurableEmbedding).2 hi)]
  simp_rw [Function.comp_apply, hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R), intervalIntegral.integral_const_mul]

private theorem axialBall_slice (f : ℝ → ℝ) (hf : Continuous f) (w : UnitSphere3)
    (R : ℝ) (hR : 0 < R) :
    axialBall f w.val R = π * ∫ z in -R..R, f z * (R^2-z^2) := by
  let e : Point3 := EuclideanSpace.single 0 1
  let O := Submodule.reflection (ℝ ∙ (w.val-e))ᗮ
  have hn : ‖w.val‖ = ‖e‖ := by simp [e, mem_sphere_zero_iff_norm.mp w.2]
  have he : O w.val = e := Submodule.reflection_sub hn
  calc
    _ = axialBall f e R := by
      unfold axialBall
      have hp : O ⁻¹' ball 0 R = ball 0 R := by ext x; simp
      symm
      rw [← O.measurePreserving.setIntegral_preimage_emb O.toMeasurableEquiv.measurableEmbedding, hp]
      simp [← he, LinearIsometryEquiv.inner_map_map]
    _ = _ := axialBall_axis f hf R hR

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

theorem sphereArea_integral_inner (w : UnitSphere3) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ η : UnitSphere3, f ⟪η.val,w.val⟫_ℝ ∂sphereArea) = 2*π * ∫ z in (-1:ℝ)..1, f z := by
  let g := fun z => f z * z^2
  have hg : Continuous g := hf.mul (continuous_id.pow 2)
  have slice (s : ℝ) (hs : 0 < s) : axialBall f w.val s =
      π * (s^2 * (∫ z in -s..s, f z) - ∫ z in -s..s, g z) := by
    rw [axialBall_slice f hf w s hs]
    congr 1
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hf.const_mul _).intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [g]; ring
  have hd := ((((hasDerivAt_pow 2 1).mul (symmetric_integral_hasDerivAt f hf 1)).sub
    (symmetric_integral_hasDerivAt g hg 1)).const_mul π)
  have hp := integral_ball_hasDerivAt_sphere
    (f := fun x : Point3 => f ⟪x,w.val⟫_ℝ) (by fun_prop) (R := 1) one_pos
  change HasDerivAt (axialBall f w.val) _ 1 at hp
  have eq := hp.unique (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1)) (fun _ hs => slice _ hs)))
  simp [g] at eq
  linarith

theorem sphereArea_map_inner (w : UnitSphere3) :
    sphereArea.map (fun η : UnitSphere3 => ⟪η.val,w.val⟫_ℝ) =
      ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1) := by
  let : IsFiniteMeasure (ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1)) :=
    ⟨by simp; finiteness⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π)]
  simpa [intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num), smul_eq_mul] using
    sphereArea_integral_inner w f f.continuous

end
end PerdewSunFx.N2
