import Conjectures.PerdewSunFx.N2Bridge.DipoleOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric Filter
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

abbrev sphereVectorMean (f : UnitSphere3 → Point3) := ∫ ω, f ω ∂sphereProbability

private theorem coordinate_mem {f : UnitSphere3 → Point3} (hm : AEStronglyMeasurable f sphereProbability)
    (hf : ∀ x, ‖f x‖ ≤ 1) (i : Fin 3) : MemLp (fun x => f x i) ∞ sphereProbability :=
  memLp_top_of_bound ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hm) 1
    (.of_forall fun x => (PiLp.norm_apply_le (f x) i).trans (hf x))

private theorem coordinate_mean {f : UnitSphere3 → Point3} (hm : AEStronglyMeasurable f sphereProbability)
    (hf : ∀ x, ‖f x‖ ≤ 1) (i : Fin 3) : (∫ x, f x i ∂sphereProbability) = sphereVectorMean f i :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i).integral_comp_comm
    ((integrable_const (μ := sphereProbability) (1:ℝ)).mono' hm (.of_forall hf))

private def varSum (f : UnitSphere3 → Point3) (i : Fin 3) :=
  ∫ x, (f x i-sphereVectorMean f i)^2 ∂sphereProbability

private theorem variance_sum_le {f : UnitSphere3 → Point3} (hm : AEStronglyMeasurable f sphereProbability)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ i, varSum f i) ≤ 1-‖sphereVectorMean f‖^2 := by
  have hi (i) := coordinate_mem hm hf i
  have iSq (i) : Integrable (fun x => f x i^2) sphereProbability := by
    simp only [sq]; exact ((hi i).mul (r := ∞) (hi i)).integrable le_top
  have V (i) : varSum f i = (∫ x, f x i^2 ∂sphereProbability)-(sphereVectorMean f i)^2 := by
    unfold varSum
    have eq (x) : (f x i-sphereVectorMean f i)^2 = (f x i^2- (2*sphereVectorMean f i)*f x i)+(sphereVectorMean f i)^2 := by ring
    simp_rw [eq]
    rw [integral_add (f := fun x => f x i^2 - (2*sphereVectorMean f i)*f x i) (g := fun _ => sphereVectorMean f i^2) ((iSq i).sub (((hi i).integrable le_top).const_mul _)) (integrable_const _),
      integral_sub (iSq i) (((hi i).integrable le_top).const_mul _), integral_const_mul,
      coordinate_mean hm hf, integral_const]
    simp; ring
  simp_rw [V]
  rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => iSq i), EuclideanSpace.real_norm_sq_eq (sphereVectorMean f)]
  gcongr
  calc
    _ ≤ ∫ _ : UnitSphere3, (1:ℝ) ∂sphereProbability :=
      integral_mono (integrable_finsetSum _ (fun i _ => iSq i)) (integrable_const _) fun x =>
        (EuclideanSpace.real_norm_sq_eq (f x)).symm.le.trans (pow_le_one₀ (norm_nonneg _) (hf x))
    _ = _ := by simp

def shellSpinIntegral (r s : ℝ) (f g : UnitSphere3 → Point3) :=
  ∫ p : SpherePair, (dist (r • p.1.val) (s • p.2.val))⁻¹ * ⟪f p.1,g p.2⟫_ℝ ∂spherePairMeasure

private theorem unit_spin_bound {t : ℝ} (ht : 0 < t) (h₁ : t < 1) {f g : UnitSphere3 → Point3}
    (fm : AEStronglyMeasurable f sphereProbability) (fnorm : ∀ x, ‖f x‖ ≤ 1)
    (gm : AEStronglyMeasurable g sphereProbability) (gnorm : ∀ x, ‖g x‖ ≤ 1) :
    (∫ p : SpherePair, unitShellKernel t p*⟪f p.1,g p.2⟫_ℝ ∂spherePairMeasure) ≤
      ⟪sphereVectorMean f,sphereVectorMean g⟫_ℝ + t/3 * √(1-‖sphereVectorMean f‖^2) * √(1-‖sphereVectorMean g‖^2) := by
  let T := fun i => shellForm (unitShellKernel t) (fun x => f x i) (fun x => g x i)
  have h (i) := shellForm_covariance_dipole ht h₁ (coordinate_mem fm fnorm i) (coordinate_mem gm gnorm i)
  simp_rw [coordinate_mean fm fnorm,coordinate_mean gm gnorm] at h
  have row (i) : T i - sphereVectorMean f i * sphereVectorMean g i ≤ (t/3)*(√(varSum f i)*√(varSum g i)) := by
    simpa only [T,varSum,← mul_assoc] using (le_abs_self _).trans (h i)
  have B := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at B
  have pos (f : UnitSphere3 → Point3) (i) : 0 ≤ varSum f i := integral_nonneg fun _ => sq_nonneg _
  have CS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => √(varSum f i)) (fun i => √(varSum g i))
  simp only [sq_sqrt (pos _ _)] at CS
  have D := CS.trans (mul_le_mul (sqrt_le_sqrt (variance_sum_le fm fnorm))
    (sqrt_le_sqrt (variance_sum_le gm gnorm)) (sqrt_nonneg _) (sqrt_nonneg _))
  have eq : (∫ p : SpherePair, unitShellKernel t p*⟪f p.1,g p.2⟫_ℝ ∂spherePairMeasure) = ∑ i, T i := by
    simp only [PiLp.inner_apply,Real.inner_apply, Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => shellForm_integrable (unitShellKernel_continuous ht h₁)
      (coordinate_mem fm fnorm i) (coordinate_mem gm gnorm i)
  rw [eq, PiLp.inner_apply]; simp only [Real.inner_apply]
  linarith only [B, mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ t/3)]

private theorem ordered_spin_bound {r s : ℝ} (hs : 0 < s) (hr : s < r)
    {f g : UnitSphere3 → Point3} (fm : AEStronglyMeasurable f sphereProbability) (fnorm : ∀ x, ‖f x‖ ≤ 1)
    (gm : AEStronglyMeasurable g sphereProbability) (gnorm : ∀ x, ‖g x‖ ≤ 1) :
    shellSpinIntegral r s f g ≤ ⟪sphereVectorMean f,sphereVectorMean g⟫_ℝ/r +
      (s/r^2)/3*√(1-‖sphereVectorMean f‖^2)*√(1-‖sphereVectorMean g‖^2) := by
  have hr₀ := hs.trans hr
  have h := unit_spin_bound (div_pos hs hr₀) ((div_lt_one hr₀).2 hr) fm fnorm gm gnorm
  have eq (p : SpherePair) : (dist (r • p.1.val) (s • p.2.val))⁻¹ = (r⁻¹) * unitShellKernel (s/r) p := by
    have e : s • p.2.val = r • ((s/r) • p.2.val) := by rw [smul_smul, show r * (s/r) = s by field_simp]
    rw [e, dist_smul₀, Real.norm_of_nonneg hr₀.le]
    have e' := sphere_shell_distance (r := 1) (s := s/r) p.1 p.2
    simp only [one_smul, one_pow, mul_one] at e'
    rw [e', mul_inv_rev, mul_comm]
    rfl
  unfold shellSpinIntegral
  simp_rw [eq,mul_assoc,integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr₀.le)) (le_of_eq ?_)
  ring

theorem shellSpinIntegral_le_monopole_dipole {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s)
    {f g : UnitSphere3 → Point3} (fm : AEStronglyMeasurable f sphereProbability) (fnorm : ∀ x, ‖f x‖ ≤ 1)
    (gm : AEStronglyMeasurable g sphereProbability) (gnorm : ∀ x, ‖g x‖ ≤ 1) :
    shellSpinIntegral r s f g ≤ ⟪sphereVectorMean f,sphereVectorMean g⟫_ℝ / max r s +
      (min r s / (max r s)^2)/3*√(1-‖sphereVectorMean f‖^2)*√(1-‖sphereVectorMean g‖^2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have e : shellSpinIntegral r s f g = shellSpinIntegral s r g f := by
      unfold shellSpinIntegral
      rw [← integral_prod_swap (f := fun p : SpherePair => (dist (s • p.1.val) (r • p.2.val))⁻¹ * ⟪g p.1,f p.2⟫_ℝ)]
      apply integral_congr_ae
      exact .of_forall fun p => by dsimp; rw [dist_comm, real_inner_comm]
    rw [e, max_eq_right h.le, min_eq_left h.le]
    have b := ordered_spin_bound hr h gm gnorm fm fnorm
    rw [real_inner_comm (sphereVectorMean f) (sphereVectorMean g)] at b
    linarith only [b]
  · rw [max_eq_left h.le, min_eq_right h.le]
    exact ordered_spin_bound hs h fm fnorm gm gnorm

end
end PerdewSunFx.N2
