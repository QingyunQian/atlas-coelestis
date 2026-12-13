import Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set
open scoped ENNReal BigOperators ComplexConjugate

noncomputable section

def blochPoint (φ : SlaterOrbitals 2) (x : Point3) : Point3 :=
  WithLp.toLp 2 (blochVector φ x)

def shellMeanBloch (φ : SlaterOrbitals 2) (r : ℝ) : Point3 :=
  ∫ ω : UnitSphere3, blochPoint φ (r • ω.val) ∂sphereProbability

theorem norm_blochPoint_le_one (φ : SlaterOrbitals 2) (x : Point3) : ‖blochPoint φ x‖ ≤ 1 := by
  rcases (density_nonneg φ x).eq_or_lt with h | h
  · have hz : blochPoint φ x = 0 := by ext i; simp [blochPoint, blochVector, ← h]
    simp [hz]
  · have he := blochVector_norm_sq φ x h
    have hn : ‖blochPoint φ x‖^2 = 1 := (EuclideanSpace.real_norm_sq_eq _).trans he
    nlinarith [norm_nonneg (blochPoint φ x)]

theorem blochPoint_aestronglyMeasurable (φ : SlaterOrbitals 2) :
    AEStronglyMeasurable (blochPoint φ) volume := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_aestronglyMeasurable
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_pi_iff.mpr
  have h0 := (φ.measurable 0).aemeasurable
  have h1 := (φ.measurable 1).aemeasurable
  have hρ : AEMeasurable (fun x => density φ x) volume := by
    simp only [density, Fin.sum_univ_two]; fun_prop
  intro i
  apply AEMeasurable.div _ hρ
  fin_cases i
  · change AEMeasurable (fun x => 2*(φ.orbital 0 x * conj (φ.orbital 1 x)).re) volume
    fun_prop
  · change AEMeasurable (fun x => 2*(φ.orbital 0 x * conj (φ.orbital 1 x)).im) volume
    fun_prop
  · change AEMeasurable (fun x => ‖φ.orbital 0 x‖^2-‖φ.orbital 1 x‖^2) volume
    fun_prop

theorem norm_shellMeanBloch_le_one (φ : SlaterOrbitals 2) (r : ℝ) : ‖shellMeanBloch φ r‖ ≤ 1 := by
  simpa [shellMeanBloch] using norm_integral_le_of_norm_le_const (μ := sphereProbability) (C := 1)
    (Filter.Eventually.of_forall fun ω : UnitSphere3 => norm_blochPoint_le_one φ (r • ω.val))

theorem shellMeanBloch_aestronglyMeasurable (φ : SlaterOrbitals 2) :
    AEStronglyMeasurable (shellMeanBloch φ) radialVolume := by
  have h := (blochPoint_aestronglyMeasurable φ).comp_quasiMeasurePreserving
    measurePreserving_sphereRadius.quasiMeasurePreserving
  exact h.prod_swap.integral_prod_right'


def radialNonradialDeficit (φ : SlaterOrbitals 2) (ρRad : ℝ → ℝ) : ℝ :=
  ∫ r, ρRad r ^ (4/3:ℝ) * (1 - ‖shellMeanBloch φ r‖^2) ∂radialVolume

theorem radialNonradialDeficit_nonneg (φ : SlaterOrbitals 2) {ρRad : ℝ → ℝ}
    (hρ : ∀ x, density φ x = ρRad ‖x‖) : 0 ≤ radialNonradialDeficit φ ρRad := by
  apply integral_nonneg_of_ae
  filter_upwards [radialVolume_ae_pos] with r hr
  have h₀ : 0 ≤ ρRad r := by simpa [hρ, abs_of_pos hr] using density_nonneg φ (EuclideanSpace.single 0 r)
  exact mul_nonneg (rpow_nonneg h₀ _) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_shellMeanBloch_le_one φ r)))


theorem radial_spin_balance (φ : SlaterOrbitals 2) {ρ : ℝ → ℝ}
    (hρ : ∀ x, density φ x = ρ ‖x‖) :
    Integrable (fun r => ρ r • shellMeanBloch φ r) radialVolume ∧
      (∫ r, ρ r • shellMeanBloch φ r ∂radialVolume) = 0 := by
  let S := fun x => density φ x • blochPoint φ x
  have hi : Integrable (density φ) := integrable_finsetSum _ (fun i _ => φ.square_integrable i)
  have hs : Integrable S := hi.mono' (hi.aestronglyMeasurable.smul (blochPoint_aestronglyMeasurable φ))
    (.of_forall fun x => by
      dsimp only [S]; rw [norm_smul, Real.norm_of_nonneg (density_nonneg _ _)]
      exact mul_le_of_le_one_right (density_nonneg _ _) (norm_blochPoint_le_one φ x))
  have P := measurePreserving_sphereRadius
  have hP := (P.integrable_comp hs.aestronglyMeasurable).2 hs
  have e : (fun r => ∫ ω : UnitSphere3, S (r • ω.val) ∂sphereProbability) =ᵐ[radialVolume]
      fun r => ρ r • shellMeanBloch φ r := by
    filter_upwards [radialVolume_ae_pos] with r hr
    have hn (ω : UnitSphere3) : ‖r • ω.val‖ = r := by
      simp [norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.mp ω.2]
    simp only [S,hρ,hn,integral_smul,shellMeanBloch]
  refine ⟨hP.integral_prod_right.congr e, ?_⟩
  have eq : (∫ x, S x) = ∫ r, ρ r • shellMeanBloch φ r ∂radialVolume := calc
    _ = ∫ p : UnitSphere3 × ℝ, S (p.2 • p.1.val) ∂sphereProbability.prod radialVolume := by
      conv_lhs => rw [← P.map_eq, integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact hs.aestronglyMeasurable)]
    _ = ∫ r, ∫ ω : UnitSphere3, S (r • ω.val) ∂sphereProbability ∂radialVolume := integral_prod_symm _ hP
    _ = _ := integral_congr_ae e
  rw [← eq]
  ext i
  have proj := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i).integral_comp_comm hs
  change (∫ x, density φ x * blochVector φ x i) = (∫ x, S x) i at proj
  exact proj.symm.trans (blochVector_balance φ i)

end
end PerdewSunFx.N2
