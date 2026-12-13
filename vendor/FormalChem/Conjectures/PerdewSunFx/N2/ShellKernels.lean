import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Real Set MeasureTheory

noncomputable section

/-- The cosine of the relative angle is uniform on [-1,1] for the normalized
solid angle. These are its monopole and dipole integrals. -/
def shellAverage (r s : ℝ) (P : ℝ → ℝ) : ℝ :=
  (1/2) * ∫ z in (-1:ℝ)..1, P z / √(r^2+s^2-2*r*s*z)

theorem shellAverage_monopole_dipole (r s : ℝ) (hs : 0 < s) (hr : s < r) :
    shellAverage r s (fun _ => 1) = 1/r ∧
    shellAverage r s id = s/(3*r^2) := by
  let Q := fun z => r^2+s^2-2*r*s*z
  have hr₀ := hs.trans hr
  have hQ (z : ℝ) (hz : z ∈ uIcc (-1:ℝ) 1) : 0 < Q z := by
    rw [uIcc_of_le (by norm_num)] at hz
    dsimp [Q]
    nlinarith [mul_nonneg (mul_nonneg hr₀.le hs.le) (sub_nonneg.mpr hz.2),
      sq_pos_of_pos (sub_pos.mpr hr)]
  let v := fun z => √(Q z)
  have hD (z : ℝ) (hz : z ∈ uIcc (-1:ℝ) 1) : HasDerivAt v (-(r*s) / v z) z := by
    have q : HasDerivAt Q (-(2*r*s)) z := by
      dsimp [Q]
      convert (hasDerivAt_const z (r^2+s^2)).sub ((hasDerivAt_id z).const_mul (2*r*s)) using 1 <;> first | rfl | ring
    convert q.sqrt (hQ z hz).ne' using 1
    dsimp [v]
    ring
  have vp : v 1 = r-s := by
    dsimp [v,Q]
    rw [show r^2+s^2-2*r*s*1 = (r-s)^2 by ring, Real.sqrt_sq (sub_nonneg.mpr hr.le)]
  have vm : v (-1) = r+s := by
    dsimp [v,Q]
    rw [show r^2+s^2-2*r*s*(-1) = (r+s)^2 by ring, Real.sqrt_sq (by positivity)]
  have hc : ContinuousOn (fun z => (1:ℝ)/v z) (uIcc (-1:ℝ) 1) := by
    apply continuousOn_const.div (by dsimp [v,Q]; fun_prop)
    exact fun z hz => (Real.sqrt_pos.2 (hQ z hz)).ne'
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => -v z / (r*s))
    (f' := fun z => 1/v z) (fun z hz => by
      convert (hD z hz).neg.div_const (r*s) using 1
      field_simp [((Real.sqrt_pos.2 (hQ z hz)).ne' : v z ≠ 0), hr₀.ne', hs.ne'])
    hc.intervalIntegrable
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => (v z ^ 3 / 3 - (r^2+s^2)*v z) / (2*r^2*s^2))
    (f' := fun z => z/v z) (fun z hz => by
      convert (((((hD z hz).pow 3).div_const 3).sub ((hD z hz).const_mul (r^2+s^2))).div_const
        (2*r^2*s^2)) using 1
      have hv : v z ^ 2 = Q z := Real.sq_sqrt (hQ z hz).le
      dsimp [Q] at hv
      norm_num only [Nat.reduceSub, Nat.cast_ofNat]
      rw [hv]
      field_simp [((Real.sqrt_pos.2 (hQ z hz)).ne' : v z ≠ 0), hr₀.ne', hs.ne']
      ring)
    (ContinuousOn.intervalIntegrable (by
      apply continuousOn_id.div (by dsimp [v,Q]; fun_prop)
      exact fun z hz => (Real.sqrt_pos.2 (hQ z hz)).ne'))
  rw [vp, vm] at h0 h1
  change (1/2)*(∫ z in (-1:ℝ)..1, 1/v z) = _ ∧ (1/2)*(∫ z in (-1:ℝ)..1, z/v z) = _
  rw [h0,h1]
  constructor <;> field_simp <;> ring

/-- Coulomb self-energy in shell variables for the mass-two uniform unit ball.
The triangle s < r absorbs the self-energy factor one half. -/
def uniformBallShellEnergy (P : ℝ → ℝ) : ℝ :=
  ∫ r in (0:ℝ)..1, ∫ s in (0:ℝ)..r, (6*r^2)*(6*s^2)*shellAverage r s P

theorem uniformBall_monopole_hedgehog :
    uniformBallShellEnergy (fun _ => 1) = 12/5 ∧
    uniformBallShellEnergy id = 3/5 := by
  constructor
  · unfold uniformBallShellEnergy
    calc
      _ = ∫ r in (0:ℝ)..1, 12*r^4 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro r hr
        calc
          _ = ∫ s in (0:ℝ)..r, (36*r)*s^2 := by
            apply intervalIntegral.integral_congr_Ioo_of_le hr.1.le
            intro s hs
            dsimp only
            rw [(shellAverage_monopole_dipole _ _ hs.1 hs.2).1]
            field_simp [hr.1.ne']
            ring
          _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  · unfold uniformBallShellEnergy
    calc
      _ = ∫ r in (0:ℝ)..1, 3*r^4 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro r hr
        calc
          _ = ∫ s in (0:ℝ)..r, 12*s^3 := by
            apply intervalIntegral.integral_congr_Ioo_of_le hr.1.le
            intro s hs
            dsimp only
            rw [(shellAverage_monopole_dipole _ _ hs.1 hs.2).2]
            field_simp [hr.1.ne']
            ring
          _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

theorem uniformBall_hedgehog_exchange :
    (uniformBallShellEnergy (fun _ => 1) + uniformBallShellEnergy id)/2 = 3/2 := by
  rw [uniformBall_monopole_hedgehog.1, uniformBall_monopole_hedgehog.2]
  norm_num

end
end PerdewSunFx.N2
