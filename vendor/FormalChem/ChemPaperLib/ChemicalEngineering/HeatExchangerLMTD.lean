import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Logarithmic mean temperature difference in a countercurrent heat exchanger

For steady exchange with constant heat capacities and overall heat-transfer coefficient,
the logarithmic mean of the positive terminal temperature differences gives the mean
driving force. Its geometric and arithmetic bounds determine the continuous extension
at equal terminals. The required area decreases with coefficient and mean driving force.
-/

namespace ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD

noncomputable section
open Filter Topology

structure ModelAssumptions where
  dT1 : ℝ
  dT1_pos : 0 < dT1
  dT2 : ℝ
  dT2_pos : 0 < dT2
  Q : ℝ
  Q_pos : 0 < Q
  U : ℝ
  U_pos : 0 < U

/-- Logarithmic mean of two positive terminal temperature differences, with diagonal extension. -/
noncomputable def logMean (x y : ℝ) : ℝ :=
  if x = y then x else (x - y) / (Real.log x - Real.log y)

/-- Heat-transfer area required for duty `Q` at overall coefficient `U` and mean driving force. -/
noncomputable def requiredArea (Q U x y : ℝ) : ℝ := Q / (U * logMean x y)

private theorem log_sub_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    Real.log x - Real.log y ≠ 0 :=
  sub_ne_zero.mpr (fun he => h (Real.strictMonoOn_log.injOn hx hy he))

theorem logMean_mul_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    logMean x y * (Real.log x - Real.log y) = x - y := by
  simp [logMean, h, log_sub_ne_zero hx hy h]

theorem logMean_symm {x y : ℝ} : logMean x y = logMean y x := by
  by_cases h : x = y
  · simp [h]
  · simp only [logMean, ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [← neg_sub x y, ← neg_sub (Real.log x) (Real.log y), neg_div_neg_eq]

/-- A comparison function with positive derivative above one exceeds its value at one. -/
private theorem value_at_one_lt {f d : ℝ → ℝ}
    (hd : ∀ t, 1 ≤ t → HasDerivAt f (d t) t) (hp : ∀ t, 1 < t → 0 < d t)
    {t : ℝ} (ht : 1 < t) : f 1 < f t := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ))
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) _ (show (1 : ℝ) ≤ 1 from le_rfl) ht.le ht
  intro u hu
  have hu' : 1 < u := by simpa using hu
  rw [(hd u hu'.le).deriv]
  exact hp u hu'

/-- Rational upper and lower bounds for the logarithm of a ratio above one. -/
private theorem log_ratio_bounds {t : ℝ} (ht : 1 < t) :
    2 * (t - 1) / (t + 1) < Real.log t ∧ 2 * Real.log t < t - 1 / t := by
  have lower := value_at_one_lt (f := fun u => Real.log u - 2 * (u - 1) / (u + 1))
    (d := fun u => (u - 1) ^ 2 / (u * (u + 1) ^ 2)) (by
      intro u hu
      have hu₀ : 0 < u := by linarith
      have hsum : 0 < u + 1 := by linarith
      apply ((Real.hasDerivAt_log hu₀.ne').sub
        ((((hasDerivAt_id u).sub_const 1).const_mul 2).div
          ((hasDerivAt_id u).add_const 1) hsum.ne')).congr_deriv
      dsimp
      field_simp
      ring) (by
      intro u hu
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hu)) (by positivity)) ht
  have upper := value_at_one_lt (f := fun u => u - 1 / u - 2 * Real.log u)
    (d := fun u => (u - 1) ^ 2 / u ^ 2) (by
      intro u hu
      have hu₀ : 0 < u := by linarith
      apply (((hasDerivAt_id u).sub ((hasDerivAt_const u (1 : ℝ)).div
        (hasDerivAt_id u) hu₀.ne')).sub ((Real.hasDerivAt_log hu₀.ne').const_mul 2)).congr_deriv
      dsimp
      field_simp
      ring) (by
      intro u hu
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hu)) (by positivity)) ht
  simp only [Real.log_one, sub_self, mul_zero, zero_div, div_one] at lower upper
  constructor <;> linarith

private theorem strict_bounds_of_lt {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    Real.sqrt (x * y) < logMean x y ∧ logMean x y < (x + y) / 2 := by
  have hx := hy.trans hyx
  let r := x / y
  have hr : 1 < r := (one_lt_div hy).mpr hyx
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hrx : r * y = x := div_mul_cancel₀ x hy.ne'
  have hlog : Real.log r = Real.log x - Real.log y := Real.log_div hx.ne' hy.ne'
  rw [logMean, ite_eq_right hyx.ne', ← hlog]
  have hD := Real.log_pos hr
  constructor
  · let s := Real.sqrt r
    have hs₀ : 0 < s := Real.sqrt_pos.2 hr₀
    have hsq : s ^ 2 = r := Real.sq_sqrt hr₀.le
    have hs : 1 < s := by nlinarith
    have hgeom : Real.sqrt (x * y) = s * y := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      rw [mul_pow, hsq, ← hrx]
      ring
    have hupper := (log_ratio_bounds hs).2
    have hlogs : 2 * Real.log s = Real.log r := by rw [Real.log_sqrt hr₀.le]; ring
    rw [hlogs, lt_sub_iff_add_lt] at hupper
    have hmul := (mul_lt_mul_of_pos_right hupper hs₀)
    have hscaled : s * Real.log r < r - 1 := by
      rw [add_mul, one_div, inv_mul_cancel₀ hs₀.ne'] at hmul
      nlinarith
    rw [hgeom, lt_div_iff₀ hD, ← hrx]
    linarith [mul_lt_mul_of_pos_right hscaled hy]
  · have hlower := (log_ratio_bounds hr).1
    rw [div_lt_iff₀ (by linarith : 0 < r + 1)] at hlower
    rw [div_lt_iff₀ hD, ← hrx]
    linarith [mul_lt_mul_of_pos_right hlower hy]

theorem logMean_strict_between {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    Real.sqrt (x * y) < logMean x y ∧ logMean x y < (x + y) / 2 := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · rw [logMean_symm, mul_comm x y, add_comm x y]
    exact strict_bounds_of_lt hx hxy
  · exact strict_bounds_of_lt hy hyx

theorem geom_le_logMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) ≤ logMean x y := by
  rcases eq_or_ne x y with rfl | h
  · simp [logMean, Real.sqrt_mul_self hx.le]
  · exact (logMean_strict_between hx hy h).1.le

theorem logMean_le_arith {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logMean x y ≤ (x + y) / 2 := by
  rcases eq_or_ne x y with rfl | h
  · simp [logMean]
  · exact (logMean_strict_between hx hy h).2.le

theorem logMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) : 0 < logMean x y :=
  (Real.sqrt_pos.2 (mul_pos hx hy)).trans (logMean_strict_between hx hy h).1

theorem geom_eq_logMean_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) = logMean x y ↔ x = y := by
  constructor
  · exact fun he => by_contra fun h => (logMean_strict_between hx hy h).1.ne he
  · rintro rfl
    simp [logMean, Real.sqrt_mul_self hx.le]

theorem logMean_eq_arith_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logMean x y = (x + y) / 2 ↔ x = y := by
  constructor
  · exact fun he => by_contra fun h => (logMean_strict_between hx hy h).2.ne he
  · rintro rfl
    simp [logMean]

theorem logMean_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => logMean p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change 0 < x at hx
  change 0 < y at hy
  by_cases he : x = y
  · subst y
    change Tendsto _ _ (𝓝 (logMean x x))
    rw [show logMean x x = x by simp [logMean]]
    have hgeo : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 * p.2)) := by fun_prop
    have harith : Continuous (fun p : ℝ × ℝ => (p.1 + p.2) / 2) := by fun_prop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [Real.sqrt_mul_self hx.le] using hgeo.continuousWithinAt
            (x := (x, x)) (s := Set.Ioi 0 ×ˢ Set.Ioi 0) |>.tendsto)
      (by simpa using harith.continuousWithinAt
            (x := (x, x)) (s := Set.Ioi 0 ×ˢ Set.Ioi 0) |>.tendsto)
    · exact eventually_mem_nhdsWithin.mono fun p hp => geom_le_logMean hp.1 hp.2
    · exact eventually_mem_nhdsWithin.mono fun p hp => logMean_le_arith hp.1 hp.2
  · have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (x, y) := continuous_fst.continuousAt
    have hsnd : ContinuousAt (fun p : ℝ × ℝ => p.2) (x, y) := continuous_snd.continuousAt
    have hlogs := ((Real.continuousAt_log hx.ne').comp hfst).sub
      ((Real.continuousAt_log hy.ne').comp hsnd)
    have hquot := (hfst.sub hsnd).div hlogs (log_sub_ne_zero hx hy he)
    apply ContinuousAt.continuousWithinAt
    apply hquot.congr_of_eventuallyEq
    filter_upwards [(hfst.ne_iff_eventually_ne hsnd).mp he] with p hp
    simp [logMean, hp, Function.comp_def]

theorem logMean_continuous_extension {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y => logMean x y) (nhds x) (nhds x) := by
  have hc := logMean_continuousOn.continuousAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds (show (x, x) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 from ⟨hx, hx⟩))
  simpa [Function.comp_def, logMean] using
    (hc.comp (continuousAt_const.prodMk (continuousAt_id (x := x)))).tendsto

theorem logMean_hasDerivAt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    HasDerivAt (fun y => logMean x y)
      (((x - y) / y - (Real.log x - Real.log y)) / (Real.log x - Real.log y) ^ 2) y := by
  have hd := ((hasDerivAt_const y x).fun_sub (hasDerivAt_id y)).fun_div
    ((hasDerivAt_const y (Real.log x)).fun_sub (Real.hasDerivAt_log hy.ne'))
    (log_sub_ne_zero hx hy h)
  apply (hd.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h.symm] with z hz
  simp [logMean, hz.symm]

theorem logMean_strictMono_in_y {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun y => logMean x y) (Set.Ioi 0) := by
  have hc : ContinuousOn (fun y => logMean x y) (Set.Ioi 0) :=
    logMean_continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx, hy⟩)
  have hd (y : ℝ) (hy : 0 < y) (hne : x ≠ y) :
      0 < deriv (fun y => logMean x y) y := by
    rw [(logMean_hasDerivAt hx hy hne).deriv]
    apply div_pos _ (sq_pos_of_ne_zero (log_sub_ne_zero hx hy hne))
    rw [sub_pos, ← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
    exact Real.log_lt_sub_one_of_pos (div_pos hx hy) ((div_eq_one_iff_eq hy.ne').not.mpr hne)
  have left : StrictMonoOn (fun y => logMean x y) (Set.Ioc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..) (hc.mono (fun _ h => h.1))
    intro y hy
    rw [interior_Ioc] at hy
    exact hd y hy.1 hy.2.ne'
  have right : StrictMonoOn (fun y => logMean x y) (Set.Ici x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (hc.mono (fun _ h => hx.trans_le h))
    intro y hy
    rw [interior_Ici] at hy
    exact hd y (hx.trans hy) (ne_of_lt hy)
  intro a ha b hb hab
  by_cases hbx : b ≤ x
  · exact left ⟨ha, hab.le.trans hbx⟩ ⟨hb, hbx⟩ hab
  · have hxb := lt_of_not_ge hbx
    rcases le_or_gt x a with hxa | hax
    · exact right hxa hxb.le hab
    · exact (left ⟨ha, hax.le⟩ ⟨hx, le_rfl⟩ hax).trans (right (show x ≤ x from le_rfl) hxb.le hxb)

theorem requiredArea_factors {Q U x y : ℝ} (hU : U ≠ 0) (h : logMean x y ≠ 0) :
    requiredArea Q U x y * U * logMean x y = Q := by
  unfold requiredArea
  field_simp

theorem requiredArea_strictAntiOn_U {Q x y : ℝ} (hQ : 0 < Q) (h : 0 < logMean x y) :
    StrictAntiOn (fun U => requiredArea Q U x y) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_left hQ (mul_pos ha h) (mul_lt_mul_of_pos_right hab h)

theorem requiredArea_strictAntiOn_logMean {Q U : ℝ} (hQ : 0 < Q) (hU : 0 < U) :
    StrictAntiOn (fun L => Q / (U * L)) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_left hQ (mul_pos hU ha) (mul_lt_mul_of_pos_left hab hU)

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < logMean M.dT1 M.dT2 ∧ Real.sqrt (M.dT1 * M.dT2) ≤ logMean M.dT1 M.dT2 ∧
      logMean M.dT1 M.dT2 ≤ (M.dT1 + M.dT2) / 2 ∧
      0 < requiredArea M.Q M.U M.dT1 M.dT2 := by
  have hgeom := geom_le_logMean M.dT1_pos M.dT2_pos
  have hpos := (Real.sqrt_pos.2 (mul_pos M.dT1_pos M.dT2_pos)).trans_le hgeom
  exact ⟨hpos, hgeom, logMean_le_arith M.dT1_pos M.dT2_pos,
    div_pos M.Q_pos (mul_pos M.U_pos hpos)⟩

end
end ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD
