import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Equilibrium and monotonicity for reversible single-substrate enzyme kinetics. -/

namespace ChemPaperLib.Biochemistry.HaldaneRelationReversibleKinetics

noncomputable section

/-- Positive kinetic constants and concentrations for the reversible rate law. -/
structure ModelAssumptions where
  Vf : ℝ
  Vf_pos : 0 < Vf
  Vr : ℝ
  Vr_pos : 0 < Vr
  Ks : ℝ
  Ks_pos : 0 < Ks
  Kp : ℝ
  Kp_pos : 0 < Kp
  S : ℝ
  S_pos : 0 < S
  P : ℝ
  P_pos : 0 < P

/-- Reversible one-substrate one-product rate law. -/
noncomputable def reversibleRate (Vf Vr Ks Kp S P : ℝ) : ℝ :=
  (Vf * S / Ks - Vr * P / Kp) / (1 + S / Ks + P / Kp)

/-- Thermodynamic equilibrium ratio implied by the kinetic constants. -/
noncomputable def equilibriumRatio (Vf Vr Ks Kp : ℝ) : ℝ := Vf * Kp / (Vr * Ks)

/-- Specificity constant `V / K`. -/
noncomputable def specificity (V K : ℝ) : ℝ := V / K

/-- Common denominator of the reversible rate law. -/
noncomputable def denominator (Ks Kp S P : ℝ) : ℝ := 1 + S / Ks + P / Kp

/-- Equilibrium constant of the two-step mechanism from the four elementary rate constants. -/
noncomputable def elementaryKeq (k₁ km₁ k₂ km₂ : ℝ) : ℝ := (k₁ * k₂) / (km₁ * km₂)

/-- Michaelis constant for substrate, `(k_{-1} + k_2) / k_1`. -/
noncomputable def microscopicKs (k₁ km₁ k₂ : ℝ) : ℝ := (km₁ + k₂) / k₁

/-- Michaelis constant for product, `(k_{-1} + k_2) / k_{-2}`. -/
noncomputable def microscopicKp (km₁ k₂ km₂ : ℝ) : ℝ := (km₁ + k₂) / km₂

/-- Forward maximal velocity `k_2 E_t`. -/
noncomputable def microscopicVf (k₂ Et : ℝ) : ℝ := k₂ * Et

/-- Reverse maximal velocity `k_{-1} E_t`. -/
noncomputable def microscopicVr (km₁ Et : ℝ) : ℝ := km₁ * Et

theorem rateLaw_eq_ratio {Vf Vr Ks Kp S P : ℝ} (hKs : 0 < Ks) (hKp : 0 < Kp) :
    reversibleRate Vf Vr Ks Kp S P = (Vf * S * Kp - Vr * P * Ks) / (Ks * Kp + S * Kp + P * Ks) := by
  unfold reversibleRate
  rw [← mul_div_mul_right _ _ (mul_ne_zero hKs.ne' hKp.ne')]
  congr 1 <;> field_simp

theorem denominator_pos {Ks Kp S P : ℝ} (hKs : 0 < Ks) (hKp : 0 < Kp) (hS : 0 ≤ S) (hP : 0 ≤ P) :
    0 < denominator Ks Kp S P := by
  unfold denominator
  positivity

theorem reversibleRate_eq_zero_iff {Vf Vr Ks Kp S P : ℝ} (hKs : 0 < Ks) (hKp : 0 < Kp)
    (hS : 0 ≤ S) (hP : 0 ≤ P) :
    reversibleRate Vf Vr Ks Kp S P = 0 ↔ Vf * S / Ks = Vr * P / Kp := by
  change (_ / denominator Ks Kp S P = 0) ↔ _
  rw [div_eq_zero_iff, or_iff_left (denominator_pos hKs hKp hS hP).ne', sub_eq_zero]

theorem equilibriumRatio_pos {Vf Vr Ks Kp : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) : 0 < equilibriumRatio Vf Vr Ks Kp := by
  exact div_pos (mul_pos hVf hKp) (mul_pos hVr hKs)

theorem haldane_relation {Vf Vr Ks Kp : ℝ} :
    equilibriumRatio Vf Vr Ks Kp = specificity Vf Ks / specificity Vr Kp := by
  simp [equilibriumRatio, specificity, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem detailedBalance_forces_Keq {k₁ km₁ k₂ km₂ S P E ES : ℝ} (h₁ : 0 < k₁) (hm₁ : 0 < km₁)
    (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hS : 0 < S) (hP : 0 < P) (hE : E ≠ 0) (hES : ES ≠ 0)
    (hb₁ : k₁ * S * E = km₁ * ES) (hb₂ : k₂ * ES = km₂ * E * P) :
    P / S = elementaryKeq k₁ km₁ k₂ km₂ := by
  have hflux : (k₁ * S * E) / (km₁ * ES) = (km₂ * E * P) / (k₂ * ES) := by
    rw [← hb₁, hb₂, div_self (mul_ne_zero (mul_pos h₁ hS).ne' hE),
      div_self (mul_ne_zero (mul_ne_zero hm₂.ne' hE) hP.ne')]
  have hcross := (div_eq_div_iff (mul_ne_zero hm₁.ne' hES) (mul_ne_zero h₂.ne' hES)).mp hflux
  apply (div_eq_div_iff hS.ne' (mul_pos hm₁ hm₂).ne').2
  apply mul_right_cancel₀ (mul_ne_zero hE hES)
  linear_combination -hcross

theorem haldane_necessary {k₁ km₁ k₂ km₂ Et S P E ES : ℝ} (h₁ : 0 < k₁) (hm₁ : 0 < km₁)
    (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hEt : 0 < Et) (hS : 0 < S) (hE : 0 < E)
    (hb₁ : k₁ * S * E = km₁ * ES) (hb₂ : k₂ * ES = km₂ * E * P) :
    P / S = specificity (microscopicVf k₂ Et) (microscopicKs k₁ km₁ k₂) /
        specificity (microscopicVr km₁ Et) (microscopicKp km₁ k₂ km₂) := by
  have hKeq : P / S = elementaryKeq k₁ km₁ k₂ km₂ := by
    apply (div_eq_div_iff hS.ne' (mul_pos hm₁ hm₂).ne').2
    apply mul_right_cancel₀ hE.ne'
    linear_combination -k₂ * hb₁ - km₁ * hb₂
  rw [hKeq]
  unfold elementaryKeq specificity microscopicVf microscopicVr microscopicKs microscopicKp
  field_simp [h₁.ne', hm₁.ne', hm₂.ne', hEt.ne', (add_pos hm₁ h₂).ne']

theorem rate_strictMonoOn_S {Vf Vr Ks Kp P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) (hP : 0 ≤ P) :
    StrictMonoOn (fun S => reversibleRate Vf Vr Ks Kp S P) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply (div_lt_div_iff₀ (denominator_pos hKs hKp hx hP) (denominator_pos hKs hKp hy hP)).2
  unfold denominator
  have hinc : 0 < (y - x) / Ks * (Vf + (Vf + Vr) * (P / Kp)) := by positivity
  linarith only [show (Vf * y / Ks - Vr * P / Kp) * (1 + x / Ks + P / Kp) -
      (Vf * x / Ks - Vr * P / Kp) * (1 + y / Ks + P / Kp) =
      (y - x) / Ks * (Vf + (Vf + Vr) * (P / Kp)) by ring, hinc]

theorem rate_strictAntiOn_P {Vf Vr Ks Kp S : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) (hS : 0 ≤ S) :
    StrictAntiOn (fun P => reversibleRate Vf Vr Ks Kp S P) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hswap (p : ℝ) : reversibleRate Vf Vr Ks Kp S p = -reversibleRate Vr Vf Kp Ks p S := by
    unfold reversibleRate
    rw [← neg_div, neg_sub]
    congr 1
    ring
  change reversibleRate Vf Vr Ks Kp S y < reversibleRate Vf Vr Ks Kp S x
  rw [hswap y, hswap x, neg_lt_neg_iff]
  exact rate_strictMonoOn_S hVr hVf hKp hKs hS hx hy hxy

theorem rate_le_Vf {Vf Vr Ks Kp S P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) (hS : 0 ≤ S) (hP : 0 ≤ P) :
    reversibleRate Vf Vr Ks Kp S P ≤ Vf := by
  apply (div_le_iff₀ (denominator_pos hKs hKp hS hP)).2
  unfold denominator
  have hgap : 0 ≤ Vf + (Vf + Vr) * (P / Kp) := by positivity
  linarith only [show Vf * (1 + S / Ks + P / Kp) - (Vf * S / Ks - Vr * P / Kp) =
      Vf + (Vf + Vr) * (P / Kp) by ring, hgap]

theorem rate_scale_invariant {Vf Vr Ks Kp lam : ℝ} (hlam : 0 < lam) :
    equilibriumRatio (lam * Vf) (lam * Vr) Ks Kp = equilibriumRatio Vf Vr Ks Kp := by
  unfold equilibriumRatio
  simpa only [mul_assoc] using mul_div_mul_left (Vf * Kp) (Vr * Ks) hlam.ne'

theorem haldane_reverse {Vf Vr Ks Kp : ℝ} (h : Vf * Kp ≠ 0) :
    equilibriumRatio Vf Vr Ks Kp = 1 / equilibriumRatio Vr Vf Kp Ks := by
  unfold equilibriumRatio
  simpa only [div_self h] using (div_div_div_cancel_right₀ h (Vf * Kp) (Vr * Ks)).symm

/-- The reverse-to-forward flux ratio equals the concentration ratio relative to equilibrium. -/
private theorem fluxRatio_eq {Vf Vr Ks Kp S P : ℝ} :
    (Vr * P / Kp) / (Vf * S / Ks) = (P / S) / equilibriumRatio Vf Vr Ks Kp := by
  simp [equilibriumRatio, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem rate_sign_iff_below_equilibrium {Vf Vr Ks Kp S P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr)
    (hKs : 0 < Ks) (hKp : 0 < Kp) (hS : 0 < S) (hP : 0 < P) :
    0 < reversibleRate Vf Vr Ks Kp S P ↔ P / S < equilibriumRatio Vf Vr Ks Kp := by
  change (0 < _ / denominator Ks Kp S P) ↔ _
  rw [div_pos_iff_of_pos_right (denominator_pos hKs hKp hS.le hP.le), sub_pos,
    ← div_lt_one (div_pos (mul_pos hVf hS) hKs), fluxRatio_eq,
    div_lt_one (equilibriumRatio_pos hVf hVr hKs hKp)]

theorem rate_eq_zero_iff_product_ratio {Vf Vr Ks Kp S P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr)
    (hKs : 0 < Ks) (hKp : 0 < Kp) (hS : 0 < S) (hP : 0 < P) :
    reversibleRate Vf Vr Ks Kp S P = 0 ↔ P / S = equilibriumRatio Vf Vr Ks Kp := by
  rw [reversibleRate_eq_zero_iff hKs hKp hS.le hP.le, eq_comm (a := Vf * S / Ks),
    ← div_eq_one_iff_eq (div_pos (mul_pos hVf hS) hKs).ne', fluxRatio_eq,
    div_eq_one_iff_eq (equilibriumRatio_pos hVf hVr hKs hKp).ne']

theorem specificity_pos {V K : ℝ} (hV : 0 < V) (hK : 0 < K) : 0 < specificity V K := by
  exact div_pos hV hK

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    equilibriumRatio M.Vf M.Vr M.Ks M.Kp =
        specificity M.Vf M.Ks / specificity M.Vr M.Kp ∧
      0 < denominator M.Ks M.Kp M.S M.P ∧
      0 < equilibriumRatio M.Vf M.Vr M.Ks M.Kp := by
  exact ⟨haldane_relation, denominator_pos M.Ks_pos M.Kp_pos M.S_pos.le M.P_pos.le,
    equilibriumRatio_pos M.Vf_pos M.Vr_pos M.Ks_pos M.Kp_pos⟩

end
end ChemPaperLib.Biochemistry.HaldaneRelationReversibleKinetics
