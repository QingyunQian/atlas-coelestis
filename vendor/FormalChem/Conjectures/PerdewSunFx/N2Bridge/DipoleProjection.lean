import Conjectures.PerdewSunFx.N2Bridge.AngularMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric
open scoped ENNReal InnerProductSpace Interval

noncomputable section

theorem sphereProbability_integral_zonal (w : UnitSphere3) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ η : UnitSphere3, f ⟪η.val,w.val⟫_ℝ ∂sphereProbability) = (1/2)*∫ z in (-1:ℝ)..1, f z := by
  rw [integral_sphereProbability, ← integral_map (φ := fun η : UnitSphere3 => ⟪η.val,w.val⟫_ℝ)
    (by fun_prop) hf.aestronglyMeasurable, sphereArea_map_inner, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π), smul_eq_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  field_simp
  ring

def shellLinear (u : Point3) (η : UnitSphere3) := ⟪η.val,u⟫_ℝ

private theorem unit_rep (u : Point3) : ∃ c : ℝ, ∃ w : UnitSphere3, u = c • w.val := by
  by_cases hu : u = 0
  · exact ⟨0, ⟨EuclideanSpace.single 0 (1:ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩, by simp [hu]⟩
  · refine ⟨‖u‖, ⟨‖u‖⁻¹ • u,mem_sphere_zero_iff_norm.mpr (by simp [norm_smul,hu])⟩,?_⟩
    simp [smul_smul, hu]

theorem sphereLinear_mean (u : Point3) : (∫ η, shellLinear u η ∂sphereProbability) = 0 := by
  obtain ⟨c,w,rfl⟩ := unit_rep u
  simp only [shellLinear, real_inner_smul_right, integral_const_mul]
  have H := sphereProbability_integral_zonal w (f := id) measurable_id
  simp only [id_eq, integral_id] at H
  rw [H]
  ring

theorem sphereLinear_second_moment (u v : Point3) :
    (∫ η, shellLinear u η * shellLinear v η ∂sphereProbability) = ⟪u,v⟫_ℝ / 3 := by
  obtain ⟨c,w,rfl⟩ := unit_rep u
  simp only [shellLinear, real_inner_smul_right, real_inner_smul_left, mul_assoc, integral_const_mul]
  have H := sphere_zonal_linear_moment w v id continuous_id.continuousOn
  simp only [id_eq] at H
  rw [H]
  have J := sphereProbability_integral_zonal w (f := fun z => z*z) (by fun_prop)
  simp only [← sq, integral_pow] at J
  simp only [← sq, J]
  ring

def dipoleProjection (f : UnitSphere3 → ℝ) :=
  shellLinear ((3:ℝ) • ∫ η : UnitSphere3, f η • η.val ∂sphereProbability)

theorem shellLinear_memLp_top (u : Point3) : MemLp (shellLinear u) ∞ sphereProbability :=
  (show Continuous (shellLinear u) by unfold shellLinear; fun_prop).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem dipoleProjection_orthogonal {f : UnitSphere3 → ℝ} (hf : MemLp f ∞ sphereProbability) (u : Point3) :
    (∫ η, (f η - dipoleProjection f η)*shellLinear u η ∂sphereProbability) = 0 := by
  let m := ∫ η : UnitSphere3, f η • η.val ∂sphereProbability
  have hk := shellLinear_memLp_top u
  have i₁ : Integrable (fun η => f η * shellLinear u η) sphereProbability :=
    (hf.mul (r := ∞) hk).integrable le_top
  have hproj := shellLinear_memLp_top ((3:ℝ) • m)
  have i₂ : Integrable (fun η => dipoleProjection f η * shellLinear u η) sphereProbability :=
    (hproj.mul (r := ∞) hk).integrable le_top
  have hi : Integrable (fun η : UnitSphere3 => f η • η.val) sphereProbability :=
    (continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_of_top_right hf
  have Z := integral_inner (𝕜 := ℝ) hi u
  simp only [real_inner_smul_right] at Z
  simp only [sub_mul]
  rw [integral_sub i₁ i₂]
  change (∫ η : UnitSphere3, f η*⟪η.val,u⟫_ℝ ∂sphereProbability) -
    (∫ η, shellLinear ((3:ℝ) • m) η * shellLinear u η ∂sphereProbability) = 0
  conv_lhs => lhs; arg 2; intro η; rw [real_inner_comm u η.val]
  rw [Z, sphereLinear_second_moment, real_inner_smul_left, real_inner_comm u m]
  dsimp [m]; ring

end
end PerdewSunFx.N2
