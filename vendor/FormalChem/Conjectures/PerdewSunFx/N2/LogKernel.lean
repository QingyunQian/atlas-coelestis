import Conjectures.PerdewSunFx.N2.DipoleEstimate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Set MeasureTheory Real
open scoped ENNReal

noncomputable section

def dipoleLogKernel (x y : ℝ) := exp (-(3/2)*|x-y|)

theorem dipoleKernel_log_radius (x y : ℝ) :
    min (exp x) (exp y)/(max (exp x) (exp y))^2 =
      exp (-(x+y)/2) * dipoleLogKernel x y := by
  unfold dipoleLogKernel
  rw [← Real.exp_add]
  rcases le_total x y with h | h
  · rw [min_eq_left (Real.exp_le_exp.mpr h), max_eq_right (Real.exp_le_exp.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h), ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  · rw [min_eq_right (Real.exp_le_exp.mpr h), max_eq_left (Real.exp_le_exp.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring

private theorem memLp_interval {f : ℝ → ℝ} (hc : Continuous f) (L R : ℝ) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Ioc L R)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := L) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable C
  exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x ⟨hx.1.le,hx.2⟩

private theorem primitive_right {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun t => ∫ y in a..t, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem primitive_left {f : ℝ → ℝ} (hf : Continuous f) (x b : ℝ) :
    HasDerivAt (fun t => ∫ y in t..b, f y) (-f x) x :=
  intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Cubing removes all roots from the constant. The interval and its length
are arbitrary. No sharp convolution inequality is assumed. -/
theorem dipole_log_interval_bound {g : ℝ → ℝ} (hg : Continuous g)
    {L R : ℝ} (hLR : L ≤ R) (hn : ∀ x ∈ Icc L R, 0 ≤ g x) :
    (∫ x in L..R, g x * ∫ y in L..R, dipoleLogKernel x y * g y)^3 ≤
      (400/1089) * (∫ x in L..R, g x ^ (6/5 : ℝ))^5 := by
  let a : ℝ := 3/2
  let F := fun x => exp (a*x)*g x
  let G := fun x => exp (-a*x)*g x
  let left := fun x => exp (-a*x) * ∫ y in L..x, F y
  let right := fun x => exp (a*x) * ∫ y in x..R, G y
  let u := fun x => left x + right x
  let v := fun x => a*(right x - left x)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have ex (x : ℝ) : exp (-a*x) * exp (a*x) = 1 := by rw [← exp_add]; ring_nf; simp
  have dl (x) : HasDerivAt left (g x - a*left x) x := by
    convert ((((hasDerivAt_id x).const_mul (-a)).exp).mul (primitive_right hF L x)) using 1 <;> try rfl
    dsimp [F,left,id]
    linear_combination -(g x) * ex x
  have dr (x) : HasDerivAt right (a*right x - g x) x := by
    convert ((((hasDerivAt_id x).const_mul a).exp).mul (primitive_left hG x R)) using 1 <;> try rfl
    dsimp [G,right,id]
    linear_combination (g x) * ex x
  have du (x) : HasDerivAt u (v x) x := by
    convert (dl x).add (dr x) using 1
    dsimp [v]; ring
  have dv (x) : HasDerivAt v (9/4*u x-3*g x) x := by
    convert ((dr x).sub (dl x)).const_mul a using 1
    dsimp [u,a]; ring
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (dv x).continuousAt
  have reprU (x) (hx : x ∈ Icc L R) :
      (∫ y in L..R, dipoleLogKernel x y * g y) = u x := by
    have ck : Continuous (fun y => dipoleLogKernel x y * g y) := by unfold dipoleLogKernel; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (ck.intervalIntegrable L x) (ck.intervalIntegrable x R)]
    dsimp only [u,left,right]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply congrArg₂ (· + ·)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      intro y hy
      dsimp [dipoleLogKernel,F]
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2), ← mul_assoc, ← exp_add]
      congr 2
      dsimp [a]
      ring
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.2]
      intro y hy
      dsimp [dipoleLogKernel,G]
      rw [abs_of_nonpos (sub_nonpos.mpr hy.1), ← mul_assoc, ← exp_add]
      congr 2
      dsimp [a]
      ring
  have un (x) (hx : x ∈ Icc L R) : 0 ≤ u x := by
    rw [← reprU x hx]
    exact intervalIntegral.integral_nonneg hLR fun y hy => mul_nonneg (exp_pos _).le (hn y hy)
  have hProd (x) : HasDerivAt (fun y => u y*v y)
      ((v x^2+9/4*u x^2)-3*(g x*u x)) x := by
    convert (du x).mul (dv x) using 1
    ring
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := L) (b := R) (fun x _ => hProd x) (by apply Continuous.intervalIntegrable; fun_prop)
  have veL : v L = a*u L := by simp [v,u,left]
  have veR : v R = -a*u R := by simp [v,u,right]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, veL, veR] at hd
  let H := ∫ x in L..R, g x*u x
  let N := ∫ x in L..R, g x ^ (6/5 : ℝ)
  let U := ∫ x in L..R, u x ^ 6
  have hE : ((∫ x in L..R, v x ^ 2+9/4*u x^2) + 3/2*(u L^2+u R^2)) = 3*H := by
    dsimp [H,a] at *
    linarith only [hd]
  have sob := dipole_robin_sobolev hLR du cv un
  rw [hE] at sob
  change 29403/400*U ≤ _ at sob
  have hH : 0 ≤ H := intervalIntegral.integral_nonneg hLR fun x hx => mul_nonneg (hn x hx) (un x hx)
  have hN : 0 ≤ N := intervalIntegral.integral_nonneg hLR fun x hx => rpow_nonneg (hn x hx) _
  have hU : 0 ≤ U := intervalIntegral.integral_nonneg hLR fun _ _ => by positivity
  have aeN {f : ℝ → ℝ} (hf : ∀ x ∈ Icc L R, 0 ≤ f x) : 0 ≤ᵐ[volume.restrict (Ioc L R)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hf x ⟨hx.1.le,hx.2⟩
  have hold := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.holderConjugate_iff.mpr
    (show (1 : ℝ) < 6/5 ∧ (6/5 : ℝ)⁻¹ + (6:ℝ)⁻¹ = 1 by norm_num))
    (aeN hn) (aeN un) (memLp_interval hg L R _) (memLp_interval cu L R _)
  simp only [← intervalIntegral.integral_of_le hLR, Real.rpow_ofNat] at hold
  change H ≤ N ^ (1/(6/5) : ℝ) * U ^ (1/6 : ℝ) at hold
  have six := pow_le_pow_left₀ hH hold 6
  rw [mul_pow, ← rpow_mul_natCast hN, ← rpow_mul_natCast hU] at six
  norm_num at six
  have reprH : (∫ x in L..R, g x * ∫ y in L..R, dipoleLogKernel x y*g y) = H := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hLR]
    exact fun x hx => congrArg (g x * ·) (reprU x hx)
  rw [reprH]
  change H^3 ≤ 400/1089*N^5
  rcases hH.eq_or_lt with hz | hp
  · rw [← hz]; nlinarith only [pow_nonneg hN 5]
  apply le_of_mul_le_mul_right (a := H^3)
  · nlinarith only [mul_le_mul_of_nonneg_left sob (pow_nonneg hN 5), six]
  · positivity

end
end PerdewSunFx.N2
