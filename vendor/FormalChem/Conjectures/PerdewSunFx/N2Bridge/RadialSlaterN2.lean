import Conjectures.PerdewSunFx.N2Bridge.SlaterShellEnergy
import Conjectures.PerdewSunFx.N2Bridge.ShellL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set
open scoped ENNReal BigOperators ComplexConjugate

noncomputable section

def OneElectronRadialCoulombBound (C : ℝ) : Prop :=
  ∀ q : Point3 → ℝ, (∃ f : ℝ → ℝ, ∀ x, q x = f ‖x‖) → Integrable q →
    (∀ x, 0 ≤ q x) → (∫ x, q x) = 1 → Integrable (fun x => q x ^ (4/3 : ℝ)) →
      coulombSelf q ≤ C * ∫ x, q x ^ (4/3 : ℝ)

theorem oneElectronRadialCoulombBound_iff_newton (C : ℝ) :
    OneElectronRadialCoulombBound C ↔ OneElectronNewtonBound radialVolume C := by
  constructor
  · intro h f hi h₀ hm hI
    have b := h (fun x => f ‖x‖) ⟨f, fun _ => rfl⟩ ((integrable_norm_iff_radialVolume _).2 hi)
      (fun x => h₀ _) ((integral_norm_eq_radialVolume _).trans hm)
      ((integrable_norm_iff_radialVolume (fun r => f r ^ (4/3:ℝ))).2 hI)
    rwa [coulombSelf_radial_eq_newtonSelf hi (.of_forall h₀),
      integral_norm_eq_radialVolume (fun r => f r ^ (4/3:ℝ))] at b
  · rintro h q ⟨f,hf⟩ hi h₀ hm hI
    let g := fun r : ℝ => q (EuclideanSpace.single 0 r)
    have eq : ∀ x : Point3, g ‖x‖ = q x := by intro x; simp [g, hf]
    have eqf : q = fun x => g ‖x‖ := funext fun x => (eq x).symm
    have gi : Integrable g radialVolume := (integrable_norm_iff_radialVolume _).1 (eqf ▸ hi)
    have g₀ : ∀ r, 0 ≤ g r := fun r => h₀ _
    have gm : (∫ r, g r ∂radialVolume) = 1 := by
      rw [← integral_norm_eq_radialVolume]; simpa only [eq] using hm
    have gI : Integrable (fun r => g r ^ (4/3:ℝ)) radialVolume :=
      (integrable_norm_iff_radialVolume _).1 (by simpa only [eq] using hI)
    rw [eqf, coulombSelf_radial_eq_newtonSelf gi (.of_forall g₀),
      integral_norm_eq_radialVolume (fun r => g r ^ (4/3:ℝ))]
    exact h g gi g₀ gm gI

theorem n2_radial_exchange_monopole_split (φ : SlaterOrbitals 2) {ρRad : ℝ → ℝ}
    (hρ : ∀ x, density φ x = ρRad ‖x‖) (hfin : FiniteCoulomb (density φ)) :
    negExchangeEnergy φ ≠ ⊤ ∧ (negExchangeEnergy φ).toReal =
      (1/2)*newtonSelf radialVolume ρRad +
      (1/2)*∑ i, coulombSelf (fun x => density φ x * blochVector φ x i) := by
  obtain ⟨hn, he⟩ := n2_negExchangeEnergy_bloch_split φ hfin
  have hi : Integrable ρRad radialVolume := (integrable_norm_iff_radialVolume _).1 (by
    simp_rw [← hρ]; exact integrable_finsetSum _ (fun i _ => φ.square_integrable i))
  have h₀ : ∀ᵐ r ∂radialVolume, 0 ≤ ρRad r := by
    filter_upwards [radialVolume_ae_pos] with r hr
    simpa [hρ, abs_of_pos hr] using density_nonneg φ (EuclideanSpace.single 0 r)
  refine ⟨hn, he.trans ?_⟩
  rw [← coulombSelf_radial_eq_newtonSelf hi h₀]
  exact congrArg (fun f => 1/2 * coulombSelf f + _) (funext hρ)

private theorem slater_bound_nonneg_profile (φ : SlaterOrbitals 2) {ρ : ℝ → ℝ}
    (hρ : ∀ x, density φ x = ρ ‖x‖) (h₀ : ∀ r, 0 ≤ ρ r)
    (hf : FiniteCoulomb (density φ)) (hI : Integrable (fun x => density φ x ^ (4/3:ℝ)))
    {C : ℝ} (hC : 27/25 ≤ C) (hOne : OneElectronNewtonBound radialVolume C) :
    negExchangeEnergy φ ≠ ⊤ ∧ (negExchangeEnergy φ).toReal ≤
      C*(∫ x, density φ x ^ (4/3:ℝ)) - (1/1000)*radialNonradialDeficit φ ρ := by
  let a := fun r => ‖shellMeanBloch φ r‖
  let v := fun r => ρ r • shellMeanBloch φ r
  let J := fun r => ρ r^(4/3:ℝ)*(1-a r^2)
  have hi : Integrable ρ radialVolume := (integrable_norm_iff_radialVolume _).1 (by
    simp_rw [← hρ]; exact integrable_finsetSum _ fun i _ => φ.square_integrable i)
  have mass : (∫ r, ρ r ∂radialVolume) = 2 := by
    rw [← integral_norm_eq_radialVolume]; simpa only [← hρ] using density_integral_two φ
  have hIr : Integrable (fun r => ρ r^(4/3:ℝ)) radialVolume :=
    (integrable_norm_iff_radialVolume _).1 (by simpa only [← hρ] using hI)
  have hn : Integrable (fun p : ℝ × ℝ => ρ p.1*ρ p.2/max p.1 p.2) (radialVolume.prod radialVolume) :=
    (finiteCoulomb_radial_iff hi (.of_forall h₀)).1 (by simpa only [← hρ] using hf)
  obtain ⟨hvi,hv₀⟩ := radial_spin_balance φ hρ
  have ha := (shellMeanBloch_aestronglyMeasurable φ).norm
  have haI (r) : a r ∈ Icc 0 1 := ⟨norm_nonneg _, norm_shellMeanBloch_le_one φ r⟩
  have hvw : ∀ᵐ r ∂radialVolume, ‖v r‖ ≤ ρ r*a r := .of_forall fun r => by
    dsimp [v,a]; rw [norm_smul,Real.norm_of_nonneg (h₀ _)]
  have mono := monopole_one_electron_transfer (by linarith : 0 ≤ C) hOne radialVolume_ae_pos hi h₀
    mass hIr ha haI hvi hv₀ hvw hn
  have posJ (r) : 0 ≤ J r := mul_nonneg (rpow_nonneg (h₀ _) _)
    (sub_nonneg.mpr (pow_le_one₀ (haI _).1 (haI _).2))
  have iJ : Integrable J radialVolume := by
    apply hIr.mono' (hIr.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub (ha.pow 2)))
    exact .of_forall fun r => (Real.norm_of_nonneg (posJ r)).le.trans
      (mul_le_of_le_one_right (rpow_nonneg (h₀ _) _) (by linarith [sq_nonneg (a r)]))
  have hD := radial_dipole_mass_two hi h₀ mass (fun r => (abs_of_nonneg (haI r).1).le.trans (haI r).2) iJ
  have hab : 0 ≤ angularCoefficient (400/1089) := by unfold angularCoefficient; positivity
  have hJ₀ : 0 ≤ ∫ r, J r ∂radialVolume := integral_nonneg posJ
  have realD := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_ofReal (mul_nonneg hab hJ₀), ← integral_eq_lintegral_of_nonneg_ae] at realD
  · obtain ⟨ne, split⟩ := n2_radial_exchange_monopole_split φ hρ hf
    have spin := spin_radial_bound φ hρ h₀ hf
    have Ieq : (∫ x, density φ x^(4/3:ℝ)) = ∫ r, ρ r^(4/3:ℝ) ∂radialVolume := by
      simp_rw [hρ]; exact integral_norm_eq_radialVolume (fun r => ρ r^(4/3:ℝ))
    refine ⟨ne, ?_⟩
    rw [split, Ieq]
    change _ ≤ C*(∫ r, ρ r^(4/3:ℝ) ∂radialVolume)-(1/1000)*(∫ r, J r ∂radialVolume)
    change (newtonSelf radialVolume ρ+newtonSelf radialVolume v)/2 ≤
      C*(∫ r, ρ r^(4/3:ℝ) ∂radialVolume)-C*(1-(2:ℝ)^(-(1/3:ℝ)))*(∫ r, J r ∂radialVolume) at mono
    change _ ≤ (1/2)*newtonSelf radialVolume v + (∫ p, radialDipoleTerm ρ a p ∂radialVolume.prod radialVolume) at spin
    linarith only [mono,spin,realD,mul_le_mul_of_nonneg_right (dipole_angular_margin hC).le hJ₀]
  · exact radialDipoleTerm_ae_nonneg h₀ a
  · exact radialDipoleTerm_aestronglyMeasurable hi.aestronglyMeasurable ha

/-- The spin deficit sharpens the radial two-orbital exchange inequality. -/
theorem radialSlaterN2_deficit (φ : SlaterOrbitals 2) {ρRad : ℝ → ℝ}
    (hρ : ∀ x, density φ x = ρRad ‖x‖) (hf : FiniteCoulomb (density φ))
    (hI : Integrable (fun x => density φ x^(4/3:ℝ))) {C : ℝ} (hC : 27/25 ≤ C)
    (hOne : OneElectronRadialCoulombBound C) :
    negExchangeEnergy φ ≠ ⊤ ∧ (negExchangeEnergy φ).toReal ≤
      C*(∫ x, density φ x ^ (4/3:ℝ)) - (1/1000)*radialNonradialDeficit φ ρRad := by
  let q := fun r => density φ (EuclideanSpace.single 0 r)
  have he (r : ℝ) (hr : 0 ≤ r) : q r = ρRad r := by simp [q,hρ,abs_of_nonneg hr]
  have eq (x : Point3) : density φ x = q ‖x‖ := (hρ x).trans (he _ (norm_nonneg x)).symm
  have h := slater_bound_nonneg_profile φ eq (fun _ => density_nonneg φ _) hf hI hC
    ((oneElectronRadialCoulombBound_iff_newton C).1 hOne)
  have hd : radialNonradialDeficit φ q = radialNonradialDeficit φ ρRad :=
    integral_congr_ae (radialVolume_ae_pos.mono fun r hr => by simp only [he r hr.le])
  rwa [hd] at h

theorem radialSlaterN2_bound (φ : SlaterOrbitals 2)
    (hρ : ∃ ρRad : ℝ → ℝ, ∀ x, density φ x = ρRad ‖x‖)
    (hf : FiniteCoulomb (density φ)) (hI : Integrable (fun x => density φ x^(4/3:ℝ)))
    {C : ℝ} (hC : 27/25 ≤ C) (hOne : OneElectronRadialCoulombBound C) :
    negExchangeEnergy φ ≠ ⊤ ∧ (negExchangeEnergy φ).toReal ≤ C*∫ x, density φ x^(4/3:ℝ) := by
  obtain ⟨q,hq⟩ := hρ
  obtain ⟨hn,h⟩ := radialSlaterN2_deficit φ hq hf hI hC hOne
  exact ⟨hn, by linarith only [h,radialNonradialDeficit_nonneg φ hq]⟩

end
end PerdewSunFx.N2
