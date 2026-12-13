import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Set MeasureTheory Real

noncomputable section

-- A polynomial minorant of t * sqrt (1 - t^4) on [0,1].
private def slopeWeight (t : ℝ) := t * (1 - t^4) * (1 + t^4/2)
private def primitive (t : ℝ) := t^2/2 - t^6/12 - t^10/20

private theorem slopeWeight_sq {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    slopeWeight t ^ 2 ≤ t^2 - t^6 := by
  have h4 : t^4 ≤ 1 := pow_le_one₀ ht h1
  have hz := sub_nonneg.mpr h4
  have h : 0 ≤ t^2 * (1-t^4) * (t^4)^2 * (3+t^4)/4 := by positivity
  dsimp [slopeWeight]
  linarith only [h]

private theorem primitive_deriv (t : ℝ) : HasDerivAt primitive (slopeWeight t) t := by
  unfold primitive slopeWeight
  convert ((((hasDerivAt_id t).pow 2).div_const 2).sub (((hasDerivAt_id t).pow 6).div_const 12)
    |>.sub (((hasDerivAt_id t).pow 10).div_const 20)) using 1 <;> first | rfl | (simp; ring)

private theorem primitive_le (t : ℝ) : primitive t ≤ t^2/2 := by
  unfold primitive
  nlinarith [show 0 ≤ t ^ 6 by positivity, show 0 ≤ t ^ 10 by positivity]

/-- An elementary Robin Sobolev bound at the exponential dipole decay rate
3/2. The normalization here is max u = 1. -/
private theorem normalized_robin {L R m : ℝ} {u v : ℝ → ℝ}
    (hm : m ∈ Icc L R) (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (hn : ∀ x ∈ Icc L R, u x ∈ Icc 0 1) (hmax : u m = 1) :
    (9/4) * (∫ x in L..R, u x ^ 6) + 11/5 ≤
      (∫ x in L..R, v x ^ 2 + (9/4) * u x ^ 2) + 3/2 * (u L ^ 2 + u R ^ 2) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  let e := fun x => (v x ^ 2 + (9/4) * u x ^ 2) - (9/4)*u x^6
  let d := fun x => 3 * (slopeWeight (u x) * v x)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hd : Continuous d := by dsimp [d,slopeWeight]; fun_prop
  have hder (x) : HasDerivAt (fun y => 3 * primitive (u y)) (d x) x :=
    ((primitive_deriv (u x)).comp x (hu x)).const_mul 3
  have hft (a b : ℝ) : (∫ x in a..b, d x) = 3*primitive (u b) - 3*primitive (u a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hd.intervalIntegrable _ _)
  have hbound (x) (hx : x ∈ Icc L R) : d x ≤ e x ∧ -d x ≤ e x := by
    obtain ⟨hl,hr⟩ := hn x hx
    have h := slopeWeight_sq hl hr
    dsimp [d,e]
    constructor <;> nlinarith [sq_nonneg (v x - (3/2) * slopeWeight (u x)),
      sq_nonneg (v x + (3/2) * slopeWeight (u x))]
  have hleft := intervalIntegral.integral_mono_on (μ := volume) hm.1 (hd.intervalIntegrable L m)
    (he.intervalIntegrable L m) (fun x hx => (hbound x ⟨hx.1,hx.2.trans hm.2⟩).1)
  have hright := intervalIntegral.integral_mono_on (μ := volume) hm.2 (hd.neg.intervalIntegrable m R)
    (he.intervalIntegrable m R) (fun x hx => (hbound x ⟨hm.1.trans hx.1,hx.2⟩).2)
  rw [hft] at hleft
  change (∫ x in m..R, -(d x)) ≤ _ at hright
  rw [intervalIntegral.integral_neg, hft] at hright
  have htotal := add_le_add hleft hright
  rw [intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable _ _) (he.intervalIntegrable _ _)] at htotal
  dsimp [e] at htotal
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, hmax] at htotal
  rw [show primitive 1 = 11/30 by norm_num [primitive]] at htotal
  linarith [primitive_le (u L), primitive_le (u R)]

private def robinEnergy (L R : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (∫ x in L..R, v x ^ 2 + (9/4)*u x^2) + 3/2*(u L^2+u R^2)

theorem dipole_robin_sobolev {L R : ℝ} (hLR : L ≤ R) {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) (hn : ∀ x ∈ Icc L R, 0 ≤ u x) :
    (29403/400) * (∫ x in L..R, u x ^ 6) ≤
      ((∫ x in L..R, v x ^ 2 + (9/4)*u x^2) + 3/2*(u L^2+u R^2)) ^ 3 := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  obtain ⟨m, hm, hmMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR) hc.continuousOn
  let M := u m
  have hM : 0 ≤ M := hn m hm
  let E := robinEnergy L R u v
  have hE : 0 ≤ E := add_nonneg (intervalIntegral.integral_nonneg hLR (fun x _ => by positivity))
    (by positivity)
  change _ ≤ E^3
  rcases hM.eq_or_lt with hz | hp
  · have hzero : (∫ x in L..R, u x^6) = 0 := by
      convert intervalIntegral.integral_zero (a := L) (b := R) using 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hLR]
      intro x hx
      have heq := (hn x hx).antisymm' ((hmMax hx).trans hz.ge)
      simp [heq]
    rw [hzero, mul_zero]
    positivity
  let U := fun x => u x/M
  let V := fun x => v x/M
  have h := normalized_robin (u := U) (v := V) hm (fun x => (hu x).div_const M)
    (hv.div_const M) (fun x hx => ⟨div_nonneg (hn x hx) hp.le, (div_le_one hp).2 (hmMax hx)⟩)
    (div_self hp.ne')
  have es (x) : V x ^ 2 + 9/4*U x^2 = (v x^2+9/4*u x^2)/M^2 := by dsimp [V,U]; ring
  simp_rw [es] at h
  simp only [U, div_pow, intervalIntegral.integral_div] at h
  let A := (9/4)*(∫ x in L..R, u x^6)/M^6
  let B : ℝ := 11/5
  have hh : A+B ≤ E/M^2 := by
    dsimp [A,B,E,robinEnergy]
    convert h using 1 <;> ring
  have hA : 0 ≤ A := by
    have hn6 : 0 ≤ ∫ x in L..R, u x^6 := intervalIntegral.integral_nonneg hLR (fun _ _ => by positivity)
    dsimp [A]; positivity
  have hcub := pow_le_pow_left₀ (add_nonneg hA (by norm_num : 0 ≤ B)) hh 3
  have ham : 27/4 * A * B^2 ≤ (A+B)^3 := by
    apply sub_nonneg.mp
    rw [show (A+B)^3-27/4*A*B^2 = (2*A-B)^2*(A+4*B)/4 by ring]
    have hB : 0 ≤ B := by norm_num [B]
    positivity
  have hh' := ham.trans hcub
  dsimp [A,B] at hh'
  field_simp [hp.ne'] at hh'
  linarith only [hh']

end
end PerdewSunFx.N2
