import Conjectures.PerdewSunFx.N2.Newton

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open MeasureTheory Set Filter Real

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {μ : Measure ℝ} [SFinite μ]

/-- The input scalar inequality is needed only at mass one. -/
def OneElectronNewtonBound (μ : Measure ℝ) (C : ℝ) : Prop :=
  ∀ q : ℝ → ℝ, Integrable q μ → (∀ x, 0 ≤ q x) → (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => q x ^ (4/3 : ℝ)) μ →
      newtonSelf μ q ≤ C*(∫ x, q x ^ (4/3 : ℝ) ∂μ)

theorem monopole_one_electron_transfer [NullSingletonClass μ] {ρ a : ℝ → ℝ} {v : ℝ → E}
    {C : ℝ} (hC : 0 ≤ C) (hOne : OneElectronNewtonBound μ C)
    (hr : ∀ᵐ r ∂μ, 0 < r) (hρ : Integrable ρ μ) (hρ₀ : ∀ r, 0 ≤ ρ r)
    (hm : ∫ x, ρ x ∂μ = 2) (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ)
    (ha : AEStronglyMeasurable a μ) (haI : ∀ r, a r ∈ Icc 0 1)
    (hv : Integrable v μ) (hv₀ : ∫ x, v x ∂μ = 0) (hbound : ∀ᵐ x ∂μ, ‖v x‖ ≤ ρ x*a x)
    (hfin : Integrable (fun p : ℝ × ℝ => ρ p.1 * ρ p.2 / max p.1 p.2) (μ.prod μ)) :
    (newtonSelf μ ρ + newtonSelf μ v)/2 ≤
      C*(∫ x, ρ x^(4/3 : ℝ) ∂μ) - C*(1-(2:ℝ)^(-(1/3 : ℝ))) *
        ∫ x, ρ x^(4/3 : ℝ)*(1-a x^2) ∂μ := by
  let w := fun x => ρ x*a x
  have hw : Integrable w μ := hρ.mul_bdd (c := 1) ha (.of_forall fun x => by
    rw [Real.norm_of_nonneg (haI x).1]; exact (haI x).2)
  let Q := fun (g : ℝ → ℝ) (p : ℝ × ℝ) => g p.1*g p.2/max p.1 p.2
  have dom {g : ℝ → ℝ} (hg : AEStronglyMeasurable g μ) (hb : ∀ x, |g x| ≤ ρ x) :
      Integrable (Q g) (μ.prod μ) := by
    apply hfin.mono'
    · apply AEMeasurable.aestronglyMeasurable
      exact (hg.aemeasurable.comp_fst.mul hg.aemeasurable.comp_snd).div (by fun_prop)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with p hp
    have hd : 0 ≤ max p.1 p.2 := hp.le.trans (le_max_left _ _)
    simp only [Q,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hd]
    exact div_le_div_of_nonneg_right (mul_le_mul (hb _) (hb _) (abs_nonneg _) (hρ₀ _)) hd
  have wdom (x) : |w x| ≤ ρ x := by
    rw [abs_of_nonneg (mul_nonneg (hρ₀ _) (haI _).1)]
    exact mul_le_of_le_one_right (hρ₀ _) (haI _).2
  obtain ⟨R,_,hbal,hle⟩ := newtonSelf_le_median_split hv hw hbound hv₀ hr
    (dom hw.aestronglyMeasurable wdom)
  let s := medianCharge a R
  have hs (x) : |s x| = a x := by
    dsimp [s,medianCharge,piecewise]
    split_ifs <;> simp [abs_of_nonneg (haI x).1]
  have hsM : AEStronglyMeasurable s μ := AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet ha.restrict ha.neg.restrict
  have heq : medianCharge w R = fun x => ρ x*s x := by
    ext x
    dsimp [s,w,medianCharge,piecewise]
    split_ifs <;> ring
  rw [heq] at hbal hle
  let q := fun x => ρ x*((1+s x)/2)
  let z := fun x => ρ x*((1-s x)/2)
  have hab (x) : |s x| ≤ 1 := (hs x).le.trans (haI x).2
  have hqz (x) : 0 ≤ q x ∧ q x ≤ ρ x ∧ 0 ≤ z x ∧ z x ≤ ρ x := by
    have h := abs_le.mp (hab x)
    have lo := mul_nonneg (hρ₀ x) (show 0 ≤ 1+s x by linarith)
    have hi := mul_nonneg (hρ₀ x) (show 0 ≤ 1-s x by linarith)
    dsimp [q,z]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hqm : AEStronglyMeasurable q μ := by dsimp [q]; fun_prop
  have hzm : AEStronglyMeasurable z μ := by dsimp [z]; fun_prop
  have ih {g : ℝ → ℝ} (h : AEStronglyMeasurable g μ) (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ ρ x) :
      Integrable g μ ∧ Integrable (fun x => g x^(4/3 : ℝ)) μ ∧ Integrable (Q g) (μ.prod μ) := by
    have hbd (x) : |g x| ≤ ρ x := (abs_of_nonneg (hn x)).le.trans (hb x)
    refine ⟨hρ.mono' h (.of_forall hbd), ?_, dom h hbd⟩
    apply hI.mono' (by fun_prop (disch := norm_num))
    exact .of_forall fun x => (Real.norm_of_nonneg (rpow_nonneg (hn x) _)).le.trans
      (rpow_le_rpow (hn x) (hb x) (by norm_num))
  obtain ⟨iq,iqI,iqQ⟩ := ih hqm (fun x => (hqz x).1) (fun x => (hqz x).2.1)
  obtain ⟨iz,izI,izQ⟩ := ih hzm (fun x => (hqz x).2.2.1) (fun x => (hqz x).2.2.2)
  obtain ⟨mq,mz,slack⟩ := mass_split_slack hρ hρ₀ hm hsM hab hbal hI
  have eqQ (p) : Q q p + Q z p = (Q ρ p + Q (fun x => ρ x*s x) p)/2 := by dsimp [Q,q,z]; ring
  have iS := dom (hρ.aestronglyMeasurable.mul hsM) (fun x => show |ρ x*s x| ≤ ρ x by
    rw [abs_mul, abs_of_nonneg (hρ₀ x)]; exact mul_le_of_le_one_right (hρ₀ x) (hab x))
  have es : newtonSelf μ q + newtonSelf μ z =
      (newtonSelf μ ρ + newtonSelf μ (fun x => ρ x*s x))/2 := by
    simp only [newtonSelf,Real.inner_apply]
    change (1/2)*(∫ p, Q q p ∂μ.prod μ) + (1/2)*(∫ p, Q z p ∂μ.prod μ) = _
    rw [← mul_add, ← integral_add iqQ izQ]
    simp_rw [eqQ]
    change Integrable (Q ρ) (μ.prod μ) at hfin
    change Integrable (Q (fun x => ρ x*s x)) (μ.prod μ) at iS
    rw [integral_div, integral_add hfin iS]
    dsimp [Q]; ring
  have sq (x) : s x ^ 2 = a x ^ 2 := by rw [← hs x, sq_abs]
  simp_rw [sq] at slack
  have hp := hOne q iq (fun x => (hqz x).1) mq iqI
  have hn := hOne z iz (fun x => (hqz x).2.2.1) mz izI
  change (∫ x, q x ^ (4/3 : ℝ) ∂μ) + (∫ x, z x ^ (4/3 : ℝ) ∂μ) ≤ _ at slack
  linarith only [hle,es,hp,hn,mul_le_mul_of_nonneg_left slack hC]

end
end PerdewSunFx.N2
