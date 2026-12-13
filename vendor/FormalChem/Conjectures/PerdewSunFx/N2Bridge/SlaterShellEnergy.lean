import Conjectures.PerdewSunFx.N2Bridge.SlaterShellData
import Conjectures.PerdewSunFx.N2Bridge.PairCoordinates
import Conjectures.PerdewSunFx.N2Bridge.VectorShell
import Conjectures.PerdewSunFx.N2Bridge.LogRadius

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric Filter
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

private def pairWeight (φ : SlaterOrbitals 2) (p : Point3 × Point3) :=
  density φ p.1 * density φ p.2 * (dist p.1 p.2)⁻¹

private def pairSpin (φ : SlaterOrbitals 2) (p : Point3 × Point3) :=
  pairWeight φ p * ⟪blochPoint φ p.1,blochPoint φ p.2⟫_ℝ

private theorem pairSpin_integrable (φ : SlaterOrbitals 2) (hfin : FiniteCoulomb (density φ)) :
    Integrable (pairSpin φ) pairVolume := by
  change Integrable (pairWeight φ) pairVolume at hfin
  have hm := blochPoint_aestronglyMeasurable φ
  apply hfin.mul_bdd (c := 1) (hm.comp_fst.inner hm.comp_snd)
  exact .of_forall fun p => (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_blochPoint_le_one φ _)).trans (norm_blochPoint_le_one φ _))

private theorem spin_sum (φ : SlaterOrbitals 2) (hfin : FiniteCoulomb (density φ)) :
    (∑ i, coulombSelf (fun x => density φ x * blochVector φ x i)) =
      (1/2)*∫ p, pairSpin φ p ∂pairVolume := by
  let H := fun (i : Fin 3) (p : Point3 × Point3) => pairWeight φ p * (blochVector φ p.1 i * blochVector φ p.2 i)
  have hi (i) : Integrable (H i) pairVolume := by
    change Integrable (pairWeight φ) pairVolume at hfin
    have c : AEStronglyMeasurable (fun x => blochVector φ x i) volume :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (blochPoint_aestronglyMeasurable φ)
    apply hfin.mul_bdd (c := 1) (c.comp_fst.mul c.comp_snd)
    filter_upwards with p
    simp only [Pi.mul_apply, norm_mul]
    have hn (x) : ‖blochVector φ x i‖ ≤ 1 := (PiLp.norm_apply_le (blochPoint φ x) i).trans (norm_blochPoint_le_one φ x)
    exact (mul_le_of_le_one_right (norm_nonneg _) (hn _)).trans (hn _)
  have e (i) : coulombSelf (fun x => density φ x * blochVector φ x i) = (1/2)*∫ p, H i p ∂pairVolume := by
    unfold coulombSelf; congr 1; apply integral_congr_ae
    exact .of_forall fun p => show (density φ p.1*blochVector φ p.1 i)*(density φ p.2*blochVector φ p.2 i)*(dist p.1 p.2)⁻¹ = _ by
      dsimp [H,pairWeight]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hi i)]
  congr 1; apply integral_congr_ae
  exact .of_forall fun p => by simp [H,pairSpin,PiLp.inner_apply,Finset.mul_sum,blochPoint,mul_comm]

theorem spin_radial_bound (φ : SlaterOrbitals 2) {ρ : ℝ → ℝ} (hρ : ∀ x, density φ x = ρ ‖x‖)
    (h₀ : ∀ r, 0 ≤ ρ r) (hfin : FiniteCoulomb (density φ)) :
    (1/2)*(∑ i, coulombSelf (fun x => density φ x * blochVector φ x i)) ≤
      (1/2)*newtonSelf radialVolume (fun r => ρ r • shellMeanBloch φ r) +
      ∫ p, radialDipoleTerm ρ (fun r => ‖shellMeanBloch φ r‖) p ∂radialVolume.prod radialVolume := by
  let B := fun (r : ℝ) (ω : UnitSphere3) => blochPoint φ (r • ω.val)
  let a := fun r => ‖shellMeanBloch φ r‖
  let v := fun r => ρ r • shellMeanBloch φ r
  let R := fun p : ℝ × ℝ => ρ p.1*ρ p.2/max p.1 p.2
  let M := fun p : ℝ × ℝ => ⟪v p.1,v p.2⟫_ℝ/max p.1 p.2
  let D := radialDipoleTerm ρ a
  let E := fun p : ℝ × ℝ => ρ p.1*ρ p.2*shellSpinIntegral p.1 p.2 (B p.1) (B p.2)
  have hi : Integrable ρ radialVolume := (integrable_norm_iff_radialVolume _).1 (by
    simp_rw [← hρ]; exact integrable_finsetSum _ fun i _ => φ.square_integrable i)
  have iR : Integrable R (radialVolume.prod radialVolume) := (finiteCoulomb_radial_iff hi (.of_forall h₀)).1
    (by simpa only [← hρ] using hfin)
  have hm := shellMeanBloch_aestronglyMeasurable φ
  have hv : AEStronglyMeasurable v radialVolume := hi.aestronglyMeasurable.smul hm
  have hvm (r) : ‖v r‖ ≤ ρ r := by
    dsimp [v]; rw [norm_smul,Real.norm_of_nonneg (h₀ _)]
    exact mul_le_of_le_one_right (h₀ _) (norm_shellMeanBloch_le_one φ _)
  have iM : Integrable M (radialVolume.prod radialVolume) := by
    apply iR.mono' ((hv.comp_fst.inner hv.comp_snd).aemeasurable.div
      (continuous_fst.max continuous_snd).aemeasurable).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos] with p hp
    have hb := (norm_inner_le_norm (𝕜 := ℝ) (v p.1) (v p.2)).trans (mul_le_mul (hvm _) (hvm _) (norm_nonneg _) (h₀ _))
    change ‖⟪v p.1, v p.2⟫_ℝ / max p.1 p.2‖ ≤ ρ p.1 * ρ p.2 / max p.1 p.2
    rw [norm_div, Real.norm_of_nonneg (hp.le.trans (le_max_left p.1 p.2))]
    exact div_le_div_of_nonneg_right hb (hp.le.trans (le_max_left ..))
  have iD : Integrable D (radialVolume.prod radialVolume) := by
    apply iR.mono'
    · exact radialDipoleTerm_aestronglyMeasurable hi.aestronglyMeasurable hm.norm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos,
      Measure.quasiMeasurePreserving_snd.ae radialVolume_ae_pos] with p hr hs
    have mx := hr.trans_le (le_max_left p.1 p.2)
    have mn := lt_min hr hs
    have hm' : min p.1 p.2 ≤ max p.1 p.2 := (min_le_left ..).trans (le_max_left ..)
    have hsqrt (r) : √(1-a r^2) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg (a r)]⟩
    dsimp only [D,radialDipoleTerm,R]
    have hp₀ := h₀ p.1
    have hq₀ := h₀ p.2
    rw [Real.norm_of_nonneg (by positivity)]
    have b (r) := mul_le_of_le_one_right (h₀ r) (hsqrt r)
    have d : min p.1 p.2 / (max p.1 p.2)^2 ≤ (max p.1 p.2)⁻¹ := by
      rw [sq, div_mul_eq_div_div, ← one_div]; gcongr; exact (div_le_one mx).mpr hm'
    calc
      _ ≤ (1/12)*(ρ p.1)*(ρ p.2)*(max p.1 p.2)⁻¹ := by gcongr <;> exact b _
      _ ≤ _ := by
        rw [div_eq_mul_inv (ρ p.1*ρ p.2)]
        nlinarith only [mul_nonneg (mul_nonneg hp₀ hq₀) (inv_nonneg.mpr mx.le)]
  have hp := pairSpin_integrable φ hfin
  have shellEq : (fun rs => ∫ ωη, pairSpin φ (shellPairPoint (ωη,rs)) ∂spherePairMeasure) =ᵐ[radialVolume.prod radialVolume] E := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos,
      Measure.quasiMeasurePreserving_snd.ae radialVolume_ae_pos] with p hr hs
    have hn {r : ℝ} (h : 0 < r) (ω : UnitSphere3) : ‖r • ω.val‖ = r := by
      simp [norm_smul,abs_of_pos h,mem_sphere_zero_iff_norm.mp ω.2]
    dsimp only [pairSpin,pairWeight,shellPairPoint,E,shellSpinIntegral,B]
    simp_rw [hρ,hn hr,hn hs,mul_assoc (ρ _ * ρ _)]; rw [integral_const_mul]
  have iE := ((measurePreserving_shellPairPoint.integrable_comp hp.aestronglyMeasurable).2 hp).integral_prod_right.congr shellEq
  have aeB : ∀ᵐ r ∂radialVolume, AEStronglyMeasurable (B r) sphereProbability :=
    ((blochPoint_aestronglyMeasurable φ).comp_quasiMeasurePreserving measurePreserving_sphereRadius.quasiMeasurePreserving).prodMk_right
  have off : ∀ᵐ p ∂radialVolume.prod radialVolume, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet).2
    exact .of_forall fun r => (radialVolume.ae_ne r).mono fun _ h => Ne.symm h
  have shellBound : ∀ᵐ p ∂radialVolume.prod radialVolume, (1/4)*E p ≤ (1/4)*M p+D p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos,Measure.quasiMeasurePreserving_snd.ae radialVolume_ae_pos,
      off,Measure.quasiMeasurePreserving_fst.ae aeB,Measure.quasiMeasurePreserving_snd.ae aeB] with p hr hs hd hf hg
    have h := shellSpinIntegral_le_monopole_dipole hr hs hd hf (fun _ => norm_blochPoint_le_one φ _)
      hg (fun _ => norm_blochPoint_le_one φ _)
    have hw := mul_le_mul_of_nonneg_left h (mul_nonneg (h₀ p.1) (h₀ p.2))
    change ρ p.1*ρ p.2*shellSpinIntegral p.1 p.2 (B p.1) (B p.2) ≤ ρ p.1*ρ p.2*
      (⟪shellMeanBloch φ p.1,shellMeanBloch φ p.2⟫_ℝ/max p.1 p.2+
      (min p.1 p.2/(max p.1 p.2)^2)/3*√(1-a p.1^2)*√(1-a p.2^2)) at hw
    dsimp only [E,M,v,D,radialDipoleTerm]
    rw [real_inner_smul_left, real_inner_smul_right]
    simp only [div_eq_mul_inv] at hw ⊢
    linarith only [hw]
  have J := integral_mono_ae (iE.const_mul (1/4)) ((iM.const_mul (1/4)).add iD) shellBound
  simp only [Pi.add_apply] at J
  rw [integral_add (iM.const_mul _) iD, integral_const_mul, integral_const_mul] at J
  rw [spin_sum φ hfin, integral_shellPairPoint hp, integral_congr_ae shellEq]
  change (1/2)*((1/2)*∫ p, E p ∂radialVolume.prod radialVolume) ≤ (1/2)*((1/2)*∫ p, M p ∂radialVolume.prod radialVolume)+_
  linarith only [J]

end
end PerdewSunFx.N2
