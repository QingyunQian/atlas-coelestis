import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Ideal reactor space times and Semenov steady states

## ModelAssumptions

The isothermal flow models assume constant volumetric flow, no pressure drop or
temperature gradients, ideal plug flow in a PFR, and complete mixing in a CSTR.
On the operating concentration interval the consumption rate is positive,
continuous and strictly increasing. In the first-order model the rate is
`k * C` with positive `k`, the inlet concentration is normalized to one, and
each of the positive number of tanks in series has the same volume.

The Semenov model has a lumped heat capacity, one zero-order exothermic
Arrhenius source, linear Newton cooling and positive heat-release parameter
`ψ`. The Frank-Kamenetskii approximation linearizes the temperature dependence
in the Arrhenius exponent only. The heat source retains the exponential
factor `exp θ`, giving the dimensionless residual `ψ * exp θ - θ`.
-/

namespace ChemPaperLib.ChemicalEngineering.Reactors

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

def tauPFR (r : ℝ → ℝ) (Cout Cin : ℝ) : ℝ := ∫ c in Cout..Cin, (r c)⁻¹

def tauCSTR (r : ℝ → ℝ) (Cout Cin : ℝ) : ℝ := (Cin - Cout) / r Cout

def tauPFRFirstOrder (k X : ℝ) : ℝ := -(1 / k) * Real.log (1 - X)

def tauNCSTRFirstOrder (k : ℝ) (N : ℕ) (X : ℝ) : ℝ :=
  (N / k) * ((1 - X) ^ (-(1 / (N : ℝ))) - 1)

def semenovCrit : ℝ := (Real.exp 1)⁻¹

def semenovResidual (ψ θ : ℝ) : ℝ := ψ * Real.exp θ - θ

theorem tauPFR_lt_tauCSTR {r : ℝ → ℝ} {a b : ℝ} (_ha : 0 ≤ a) (hab : a < b)
    (hp : ∀ c ∈ Icc a b, 0 < r c) (hm : StrictMonoOn r (Icc a b))
    (hc : ContinuousOn r (Icc a b)) : tauPFR r a b < tauCSTR r a b := by
  have ha := left_mem_Icc.mpr hab.le
  have strict {c : ℝ} (hx : c ∈ Ioc a b) : (r c)⁻¹ < (r a)⁻¹ := by
    have hc' : c ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    exact (inv_lt_inv₀ (hp c hc') (hp a ha)).2 (hm ha hc' hx.1)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab (hc.inv₀ fun c hx => (hp c hx).ne') (g := fun _ => (r a)⁻¹) continuousOn_const
    (fun _ hx => (strict hx).le) ⟨b, right_mem_Icc.mpr hab.le, strict ⟨hab, le_rfl⟩⟩
  simpa [tauPFR, tauCSTR, div_eq_mul_inv] using h

theorem tauPFR_conversion_strictMonoOn {r : ℝ → ℝ}
    (hp : ∀ c ∈ Ioc 0 1, 0 < r c) (hc : ContinuousOn r (Ioc 0 1)) :
    StrictMonoOn (fun X => tauPFR r (1 - X) 1) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hleft : 1 - y < 1 - x := by linarith
  have hright : 1 - x ≤ 1 := by linarith [hx.1]
  have hs : Icc (1 - y) (1 - x) ⊆ Ioc 0 1 := fun c h =>
    ⟨(sub_pos.mpr hy.2).trans_le h.1, h.2.trans hright⟩
  have ht : Icc (1 - x) 1 ⊆ Ioc 0 1 := fun c h => ⟨(sub_pos.mpr hx.2).trans_le h.1, h.2⟩
  have hi := hc.inv₀ fun c h => (hp c h).ne'
  have hpos := intervalIntegral.integral_pos hleft (hi.mono hs)
    (fun c h => (inv_pos.mpr (hp c (hs ⟨h.1.le, h.2⟩))).le)
    ⟨_, left_mem_Icc.mpr hleft.le, inv_pos.mpr (hp _ (hs (left_mem_Icc.mpr hleft.le)))⟩
  change (∫ c in (1 - x)..1, r⁻¹ c) < ∫ c in (1 - y)..1, r⁻¹ c
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hi.mono hs).intervalIntegrable_of_Icc hleft.le)
    ((hi.mono ht).intervalIntegrable_of_Icc hright)]
  exact lt_add_of_pos_left _ hpos

theorem tauCSTR_conversion_strictMonoOn {r : ℝ → ℝ}
    (hp : ∀ c ∈ Ioc 0 1, 0 < r c) (hm : StrictMonoOn r (Ioc 0 1)) :
    StrictMonoOn (fun X => tauCSTR r (1 - X) 1) (Ioo 0 1) := by
  intro x hx y hy hxy
  have mem {t : ℝ} (ht : t ∈ Ioo 0 1) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩
  have hden := hm (mem hy) (mem hx) (sub_lt_sub_left hxy 1)
  simp only [tauCSTR, sub_sub_cancel]
  exact (div_lt_div_of_pos_right hxy (hp _ (mem hx))).trans
    (div_lt_div_of_pos_left hy.1 (hp _ (mem hy)) hden)

/-- Compare two attained conversions at a common space time. -/
theorem conversion_PFR_gt_CSTR {r : ℝ → ℝ} {τ XPFR XCSTR : ℝ} (_hτ : 0 < τ)
    (hp : ∀ c ∈ Ioc 0 1, 0 < r c) (hm : StrictMonoOn r (Ioc 0 1))
    (hc : ContinuousOn r (Ioc 0 1)) (hx : XPFR ∈ Ioo 0 1) (hy : XCSTR ∈ Ioo 0 1)
    (hP : tauPFR r (1 - XPFR) 1 = τ) (hC : tauCSTR r (1 - XCSTR) 1 = τ) :
    XCSTR < XPFR := by
  have hl := sub_pos.mpr hy.2
  have hs : Icc (1 - XCSTR) 1 ⊆ Ioc 0 1 := fun c h => ⟨hl.trans_le h.1, h.2⟩
  apply (tauPFR_conversion_strictMonoOn hp hc).lt_iff_lt hy hx |>.mp
  rw [hP, ← hC]
  exact tauPFR_lt_tauCSTR hl.le (sub_lt_self 1 hy.1) (fun c h => hp c (hs h))
    (hm.mono hs) (hc.mono hs)

theorem tauPFRFirstOrder_eq {k X : ℝ} (_hk : 0 < k) (hX : X ∈ Ioo 0 1) :
    tauPFRFirstOrder k X = tauPFR (fun c => k * c) (1 - X) 1 := by
  have h : (0 : ℝ) ∉ [[1 - X, 1]] := by
    rw [uIcc_of_le (sub_le_self _ hX.1.le)]
    exact fun hz => (sub_pos.mpr hX.2).not_ge hz.1
  simp only [tauPFR, mul_inv, intervalIntegral.integral_const_mul, integral_inv h,
    one_div, Real.log_inv, tauPFRFirstOrder]
  ring

private theorem stages_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) := by
  exact_mod_cast (show 0 < N from hN)

/-- The closed form is the unique positive space time solving the cascade balance. -/
theorem tauNCSTRFirstOrder_eq {k X : ℝ} {N : ℕ} (hk : 0 < k) (hX : X ∈ Ioo 0 1)
    (hN : 1 ≤ N) (τ : ℝ) :
    (0 < τ ∧ 1 - X = (1 + k * (τ / N)) ^ (-(N : ℝ))) ↔
      τ = tauNCSTRFirstOrder k N X := by
  have hn := stages_pos hN
  have hx := sub_pos.mpr hX.2
  have hpow : 1 < (1 - X) ^ (-(1 / (N : ℝ))) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx (sub_lt_self 1 hX.1) (neg_lt_zero.mpr (one_div_pos.mpr hn))
  constructor
  · rintro ⟨ht, he⟩
    have hh := congrArg (fun t : ℝ => t ^ (-(1 / (N : ℝ)))) he
    change (1 - X) ^ (-(1 / (N : ℝ))) = _ at hh
    rw [← Real.rpow_mul (by positivity), show -(N : ℝ) * -(1 / (N : ℝ)) = 1 by
      field_simp, Real.rpow_one] at hh
    unfold tauNCSTRFirstOrder
    rw [hh]
    field_simp
    ring
  · rintro rfl
    refine ⟨mul_pos (div_pos hn hk) (sub_pos.mpr hpow), ?_⟩
    have hb : 1 + k * (tauNCSTRFirstOrder k N X / N) = (1 - X) ^ (-(1 / (N : ℝ))) := by
      unfold tauNCSTRFirstOrder
      field_simp
      ring
    rw [hb, ← Real.rpow_mul hx.le, show -(1 / (N : ℝ)) * -(N : ℝ) = 1 by
      field_simp, Real.rpow_one]

private theorem cascade_secant {k X : ℝ} {N : ℕ} (hk : 0 < k) (hX : X ∈ Ioo 0 1)
    (hN : 1 ≤ N) :
    let b := -Real.log (1 - X)
    tauNCSTRFirstOrder k N X = (b / k) * ((Real.exp (b / N) - 1) / (b / N)) := by
  dsimp only
  have hn := stages_pos hN
  have hb := Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1)
  rw [tauNCSTRFirstOrder, Real.rpow_def_of_pos (sub_pos.mpr hX.2)]
  rw [show Real.log (1 - X) * -(1 / (N : ℝ)) = -Real.log (1 - X) / N by ring]
  field_simp [ne_of_lt hb]

theorem tauPFRFirstOrder_lt_tauNCSTRFirstOrder {k X : ℝ} {N : ℕ}
    (hk : 0 < k) (hX : X ∈ Ioo 0 1) (hN : 1 ≤ N) :
    tauPFRFirstOrder k X < tauNCSTRFirstOrder k N X := by
  let b := -Real.log (1 - X)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1))
  have hz := div_pos hb (stages_pos hN)
  have h : 1 < (Real.exp (b / N) - 1) / (b / N) := by
    apply (lt_div_iff₀ hz).mpr
    linarith [Real.add_one_lt_exp hz.ne']
  rw [cascade_secant hk hX hN]
  calc
    tauPFRFirstOrder k X = b / k * 1 := by unfold tauPFRFirstOrder b; ring
    _ < _ := mul_lt_mul_of_pos_left h (div_pos hb hk)

theorem tauNCSTRFirstOrder_strictAnti {k X : ℝ} (hk : 0 < k) (hX : X ∈ Ioo 0 1) :
    StrictAntiOn (fun N : ℕ => tauNCSTRFirstOrder k N X) (Ici 1) := by
  intro m hm n hn hmn
  let b := -Real.log (1 - X)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1))
  have hnm : b / n < b / m :=
    div_lt_div_of_pos_left hb (stages_pos hm) (by exact_mod_cast hmn)
  change tauNCSTRFirstOrder k n X < tauNCSTRFirstOrder k m X
  rw [cascade_secant hk hX hn, cascade_secant hk hX hm]
  apply mul_lt_mul_of_pos_left _ (div_pos hb hk)
  simpa using strictConvexOn_exp.secant_strict_mono (mem_univ (0 : ℝ))
    (mem_univ (b / n)) (mem_univ (b / m)) (div_pos hb (stages_pos hn)).ne'
    (div_pos hb (stages_pos hm)).ne' hnm

theorem tendsto_tauNCSTRFirstOrder_atTop {k X : ℝ} (hk : 0 < k) (hX : X ∈ Ioo 0 1) :
    Tendsto (fun N : ℕ => tauNCSTRFirstOrder k N X) atTop (𝓝 (tauPFRFirstOrder k X)) := by
  let b := -Real.log (1 - X)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1))
  have hz : Tendsto (fun n : ℕ => b / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat b,
      (eventually_ge_atTop 1).mono fun n hn => div_pos hb (stages_pos hn)⟩
  have hs : Tendsto (fun z : ℝ => (Real.exp z - 1) / z) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have hlim := (hs.comp hz).const_mul (b / k)
  have he : b / k * 1 = tauPFRFirstOrder k X := by unfold b tauPFRFirstOrder; ring
  rw [← he]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn using (cascade_secant hk hX hn).symm

/-! The residual has the sign of the distance from the level `ψ` to the
curve `θ ↦ θ exp (-θ)`. The latter is strictly monotone on each side of one. -/

private def equilibriumCurve (θ : ℝ) : ℝ := θ * Real.exp (-θ)

private theorem curve_continuous : Continuous equilibriumCurve :=
  continuous_id.mul (Real.continuous_exp.comp continuous_neg)

private theorem curve_deriv (θ : ℝ) :
    HasDerivAt equilibriumCurve ((1 - θ) * Real.exp (-θ)) θ := by
  apply ((hasDerivAt_id θ).mul ((hasDerivAt_id θ).neg.exp)).congr_deriv
  dsimp
  ring

private theorem curve_increasing : StrictMonoOn equilibriumCurve (Iic 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) curve_continuous.continuousOn
  intro θ hθ
  rw [interior_Iic] at hθ
  rw [(curve_deriv θ).deriv]
  exact mul_pos (sub_pos.mpr hθ) (Real.exp_pos _)

private theorem curve_decreasing : StrictAntiOn equilibriumCurve (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) curve_continuous.continuousOn
  intro θ hθ
  rw [interior_Ici] at hθ
  rw [(curve_deriv θ).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hθ) (Real.exp_pos _)

private theorem curve_one : equilibriumCurve 1 = semenovCrit := by
  simp [equilibriumCurve, semenovCrit, Real.exp_neg]

private theorem residual_factor (ψ θ : ℝ) :
    semenovResidual ψ θ = (ψ - equilibriumCurve θ) * Real.exp θ := by
  simp [semenovResidual, equilibriumCurve, Real.exp_neg, sub_mul]

theorem semenov_mul_exp_le (θ : ℝ) : θ * Real.exp (-θ) ≤ semenovCrit := by
  rw [← curve_one]
  rcases le_total θ 1 with h | h
  · exact curve_increasing.monotoneOn h self_mem_Iic h
  · exact curve_decreasing.antitoneOn self_mem_Ici h h

theorem semenov_eq_iff (θ : ℝ) : θ * Real.exp (-θ) = semenovCrit ↔ θ = 1 := by
  rw [← curve_one]
  rcases le_total θ 1 with h | h
  · exact curve_increasing.eq_iff_eq h self_mem_Iic
  · exact (curve_decreasing.eq_iff_eq h self_mem_Ici).trans eq_comm

theorem semenov_no_steady_of_gt {ψ : ℝ} (hψ : semenovCrit < ψ) (θ : ℝ) :
    θ < ψ * Real.exp θ := by
  apply sub_pos.mp
  change 0 < semenovResidual ψ θ
  rw [residual_factor]
  exact mul_pos (sub_pos.mpr ((semenov_mul_exp_le θ).trans_lt hψ)) (Real.exp_pos _)

/-- At the critical parameter the residual attains its minimum zero only at one,
where it is tangent to the horizontal axis. -/
theorem semenov_unique_steady_of_eq {ψ : ℝ} (hψ : ψ = semenovCrit) :
    (∀ θ, 0 ≤ semenovResidual ψ θ) ∧
    (∀ θ, ψ * Real.exp θ = θ ↔ θ = 1) ∧ HasDerivAt (semenovResidual ψ) 0 1 := by
  subst ψ
  refine ⟨fun θ => ?_, fun θ => ?_, ?_⟩
  · rw [residual_factor]
    exact mul_nonneg (sub_nonneg.mpr (semenov_mul_exp_le θ)) (Real.exp_pos _).le
  · rw [← sub_eq_zero, ← semenovResidual, residual_factor, mul_eq_zero]
    simp only [Real.exp_ne_zero, or_false, sub_eq_zero]
    rw [eq_comm (a := semenovCrit)]
    exact semenov_eq_iff θ
  · apply (((Real.hasDerivAt_exp 1).const_mul semenovCrit).sub (hasDerivAt_id 1)).congr_deriv
    simp [semenovCrit]

/-- The subcritical residual has exactly two zeros. Their locations separate
the positive and negative regions on the whole real line. -/
theorem semenov_two_steady_of_lt {ψ : ℝ} (hψ : 0 < ψ) (hc : ψ < semenovCrit) :
    ∃ lo ∈ Ioo (0 : ℝ) 1, ∃ hi ∈ Ioi (1 : ℝ), ∀ θ : ℝ,
      (semenovResidual ψ θ = 0 ↔ θ = lo ∨ θ = hi) ∧
      (0 < semenovResidual ψ θ ↔ θ < lo ∨ hi < θ) ∧
      (semenovResidual ψ θ < 0 ↔ lo < θ ∧ θ < hi) := by
  have hzero : equilibriumCurve 0 = 0 := by simp [equilibriumCurve]
  have hlevel : ψ < equilibriumCurve 1 := curve_one ▸ hc
  obtain ⟨lo, hlo, hfl⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    curve_continuous.continuousOn (show ψ ∈ Icc (equilibriumCurve 0) (equilibriumCurve 1)
      from ⟨hzero.trans_le hψ.le, hlevel.le⟩)
  have hlow : lo ∈ Ioo (0 : ℝ) 1 :=
    ⟨hlo.1.lt_of_ne (fun he => hψ.ne' (hfl.symm.trans ((congrArg equilibriumCurve he.symm).trans hzero))),
     hlo.2.lt_of_ne (fun he => hlevel.ne (hfl.symm.trans (congrArg equilibriumCurve he)))⟩
  have hlim : Tendsto equilibriumCurve atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0)
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hψ))).exists
  obtain ⟨hi, hhi, hfh⟩ := intermediate_value_Icc' hR.le curve_continuous.continuousOn
    (show ψ ∈ Icc (equilibriumCurve R) (equilibriumCurve 1) from ⟨hsmall.le, hlevel.le⟩)
  have hhigh : 1 < hi := hhi.1.lt_of_ne fun he => hlevel.ne (hfh.symm.trans (congrArg equilibriumCurve he.symm))
  refine ⟨lo, hlow, hi, hhigh, fun θ => ?_⟩
  rw [residual_factor, mul_eq_zero, mul_pos_iff_of_pos_right (Real.exp_pos θ),
    mul_neg_iff]
  simp only [Real.exp_ne_zero, or_false, sub_eq_zero, sub_pos, sub_neg,
    (Real.exp_pos θ).not_gt, Real.exp_pos, and_false, and_true, false_or]
  rcases le_total θ 1 with ht | ht
  · have hsep : θ < hi := ht.trans_lt hhigh
    rw [← hfl, eq_comm (a := equilibriumCurve lo), curve_increasing.eq_iff_eq ht hlo.2,
      curve_increasing.lt_iff_lt ht hlo.2, curve_increasing.lt_iff_lt hlo.2 ht]
    simp [hsep, hsep.not_gt, hsep.ne]
  · have hsep : lo < θ := hlow.2.trans_le ht
    rw [← hfh, curve_decreasing.eq_iff_eq hhi.1 ht,
      curve_decreasing.lt_iff_gt ht hhi.1, curve_decreasing.lt_iff_gt hhi.1 ht]
    simp [hsep, hsep.not_gt, hsep.ne']

end

end ChemPaperLib.ChemicalEngineering.Reactors
