import Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb
import Conjectures.PerdewSunFx.N2Bridge.AffineResidual

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric Filter
open scoped ENNReal InnerProductSpace Pointwise Interval

noncomputable section

private def sphereImage (O : Point3 ≃ₗᵢ[ℝ] Point3) (ω : UnitSphere3) : UnitSphere3 :=
  ⟨O ω.val, mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp ω.2])⟩

private theorem sphere_isometry_preserves (O : Point3 ≃ₗᵢ[ℝ] Point3) :
    MeasurePreserving (sphereImage O) sphereProbability sphereProbability := by
  have hF : Measurable (sphereImage O) :=
    (O.continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine ⟨hF, ?_⟩
  rw [sphereProbability, Measure.map_smul _ hF.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply hF hs, sphereArea, Measure.toSphere_apply' _ (hF hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hc : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereImage O ⁻¹' s)) =
      O ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x; constructor
    · rintro ⟨r,hr,y,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨r,hr,O w.val,⟨sphereImage O w,hw,rfl⟩, (O.map_smul r w.val).symm⟩
    · rintro ⟨r,hr,y,⟨w,hw,rfl⟩,he⟩
      refine ⟨r,hr,O.symm w.val,⟨sphereImage O.symm w,?_,rfl⟩,?_⟩
      · simpa [sphereImage] using hw
      · apply O.injective
        simpa using he
  rw [hc]
  exact O.measurePreserving.measure_preimage_emb O.toMeasurableEquiv.measurableEmbedding _

/-- Integration against an axially symmetric weight sends linear functions to
their projection on the symmetry axis times the first angular moment. -/
theorem sphere_zonal_linear_moment (w : UnitSphere3) (u : Point3) (k : ℝ → ℝ)
    (hk : ContinuousOn k (Icc (-1) 1)) :
    (∫ η : UnitSphere3, k ⟪η.val,w.val⟫_ℝ * ⟪η.val,u⟫_ℝ ∂sphereProbability) =
      (∫ η : UnitSphere3, k ⟪η.val,w.val⟫_ℝ * ⟪η.val,w.val⟫_ℝ ∂sphereProbability) * ⟪w.val,u⟫_ℝ := by
  let O := (ℝ ∙ w.val).reflection
  have hw := mem_sphere_zero_iff_norm.mp w.2
  have Oeq (x : Point3) : O x = (2*⟪x,w.val⟫_ℝ) • w.val - x := by
    simp [O, Submodule.reflection_singleton_apply, hw, real_inner_comm w.val x,
      two_smul, add_smul, two_mul]
  have axis (η : UnitSphere3) : ⟪η.val,w.val⟫_ℝ ∈ Icc (-1) 1 := by
    exact abs_le.mp (by simpa [hw, mem_sphere_zero_iff_norm.mp η.2] using abs_real_inner_le_norm η.val w.val)
  have ck : Continuous (fun η : UnitSphere3 => k ⟪η.val,w.val⟫_ℝ) :=
    hk.comp_continuous (by fun_prop) axis
  let L := fun (v : Point3) (η : UnitSphere3) => k ⟪η.val,w.val⟫_ℝ * ⟪η.val,v⟫_ℝ
  have hi (v) : Integrable (L v) sphereProbability := by
    apply Continuous.integrable_of_hasCompactSupport (ck.mul (by fun_prop : Continuous (fun η : UnitSphere3 => ⟪η.val,v⟫_ℝ)))
    exact HasCompactSupport.of_compactSpace _
  have Z (η : UnitSphere3) : L u (sphereImage O η) = 2*⟪w.val,u⟫_ℝ * L w.val η - L u η := by
    change k ⟪O η.val,w.val⟫_ℝ * ⟪O η.val,u⟫_ℝ = _
    simp only [Oeq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one,
      show ∀ a : ℝ, 2*a-a = a by intro; ring, L]
    ring
  have J : (∫ η, L u (sphereImage O η) ∂sphereProbability) = ∫ η, L u η ∂sphereProbability := by
    have P := sphere_isometry_preserves O
    calc
      _ = ∫ η, L u η ∂sphereProbability.map (sphereImage O) :=
        (integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact (hi u).aestronglyMeasurable)).symm
      _ = _ := by rw [P.map_eq]
  simp_rw [Z] at J
  rw [integral_sub ((hi w.val).const_mul _) (hi u), integral_const_mul] at J
  change (∫ η, L u η ∂sphereProbability) = (∫ η, L w.val η ∂sphereProbability) * _
  linarith

end
end PerdewSunFx.N2
