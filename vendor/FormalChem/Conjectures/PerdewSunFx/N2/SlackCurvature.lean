import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Real Set Filter
open scoped Topology

noncomputable section

private def leftMass (x : ℝ) := (1+√x)/2
private def rightMass (x : ℝ) := (1-√x)/2
private def cubeRoot (x : ℝ) := x^(1/3 : ℝ)
private def rootSum (x : ℝ) := cubeRoot (leftMass x)^2 +
  cubeRoot (leftMass x)*cubeRoot (rightMass x) + cubeRoot (rightMass x)^2

def splitProfile (x : ℝ) := ((1+√x)/2) ^ (4/3 : ℝ) + ((1-√x)/2) ^ (4/3 : ℝ)

private theorem roots_positive {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < leftMass x ∧ 0 < rightMass x := by
  have h : √x < 1 := by nlinarith [Real.sq_sqrt hx.1.le, hx.2, sqrt_nonneg x]
  dsimp [leftMass,rightMass]
  exact ⟨by positivity, by linarith⟩

private theorem mass_derivatives {x : ℝ} (hx : 0 < x) :
    HasDerivAt leftMass (1/(4*√x)) x ∧ HasDerivAt rightMass (-1/(4*√x)) x := by
  have h := Real.hasDerivAt_sqrt hx.ne'
  constructor
  · convert (((hasDerivAt_const x (1:ℝ)).add h).div_const 2) using 1 <;> first | rfl | ring
  · convert (((hasDerivAt_const x (1:ℝ)).sub h).div_const 2) using 1 <;> first | rfl | ring

private theorem root_cube {t : ℝ} (ht : 0 ≤ t) : cubeRoot t ^ 3 = t := by
  unfold cubeRoot
  rw [← Real.rpow_mul_natCast ht]
  norm_num

private theorem root_deriv {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hf : 0 < f x) :
    HasDerivAt (fun t => cubeRoot (f t)) (d/(3*cubeRoot (f x)^2)) x := by
  convert h.rpow_const (p := (1/3:ℝ)) (Or.inl hf.ne') using 1 <;> try rfl
  unfold cubeRoot
  rw [show (1/3:ℝ)-1 = -((1/3)*((2:ℕ):ℝ)) by norm_num, Real.rpow_neg hf.le, Real.rpow_mul_natCast hf.le]
  ring

private theorem profile_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt splitProfile (1/(3*rootSum x)) x := by
  obtain ⟨ha,hb⟩ := roots_positive hx
  obtain ⟨da,db⟩ := mass_derivatives hx.1
  have h := (da.rpow_const (p := (4/3 : ℝ)) (Or.inl ha.ne')).add
    (db.rpow_const (p := (4/3 : ℝ)) (Or.inl hb.ne'))
  have hp : 0 < cubeRoot (leftMass x) := Real.rpow_pos_of_pos ha _
  have hq : 0 < cubeRoot (rightMass x) := Real.rpow_pos_of_pos hb _
  have hD : 0 < rootSum x := by unfold rootSum; positivity
  have diff : (cubeRoot (leftMass x)-cubeRoot (rightMass x))*rootSum x = √x := by
    calc
      _ = cubeRoot (leftMass x)^3 - cubeRoot (rightMass x)^3 := by unfold rootSum; ring
      _ = _ := by rw [root_cube ha.le, root_cube hb.le]; unfold leftMass rightMass; ring
  convert h using 1 <;> try rfl
  rw [show (4/3:ℝ)-1 = 1/3 by norm_num]
  change 1/(3*rootSum x) = _ * _ * cubeRoot (leftMass x) + _ * _ * cubeRoot (rightMass x)
  field_simp [hD.ne', (sqrt_pos.2 hx.1).ne']
  linarith only [diff]

theorem splitProfile_second_deriv_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < deriv (deriv splitProfile) x := by
  obtain ⟨ha,hb⟩ := roots_positive hx
  obtain ⟨da,db⟩ := mass_derivatives hx.1
  let p := cubeRoot (leftMass x)
  let q := cubeRoot (rightMass x)
  have hp : 0 < p := Real.rpow_pos_of_pos ha _
  have hq : 0 < q := Real.rpow_pos_of_pos hb _
  have hqp : q < p := Real.rpow_lt_rpow hb.le
    (by dsimp [leftMass,rightMass]; linarith [sqrt_pos.2 hx.1]) (by norm_num)
  have ds := sqrt_pos.2 hx.1
  let d := -((p-q)*(p^2+3*p*q+q^2))/(12*√x*p^2*q^2)
  have hd : d < 0 := by
    dsimp only [d]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr hqp) (by positivity))) (by positivity)
  have dp := root_deriv da ha
  have dq := root_deriv db hb
  have hdD : HasDerivAt rootSum d x := by
    convert (((dp.pow 2).add (dp.mul dq)).add (dq.pow 2)) using 1 <;> try rfl
    change d = _ * p ^ _ * _ + (_ * _ + _ * _) + _ * q ^ _ * _
    dsimp only [d]
    change _ = 2*p^(2-1:ℕ)*(1/(4*√x)/(3*p^2)) +
      (1/(4*√x)/(3*p^2)*q+p*(-1/(4*√x)/(3*q^2))) + 2*q^(2-1:ℕ)*(-1/(4*√x)/(3*q^2))
    field_simp [hp.ne',hq.ne',ds.ne']
    ring
  have sumpos : 0 < rootSum x := by change 0 < p^2+p*q+q^2; positivity
  have de := (hasDerivAt_const x (1:ℝ)).div (hdD.const_mul 3) (by positivity : 3 * rootSum x ≠ 0)
  have heq : deriv splitProfile =ᶠ[𝓝 x] fun y => 1/(3*rootSum y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (profile_deriv hy).deriv
  rw [heq.deriv_eq]
  change 0 < deriv ((fun _ : ℝ => (1:ℝ)) / fun y => 3 * rootSum y) x
  rw [de.deriv]
  simp only [zero_mul,one_mul,zero_sub]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) hd)) (sq_pos_of_pos (by positivity))

theorem splitProfile_strictConvexOn : StrictConvexOn ℝ (Icc 0 1) splitProfile := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (by unfold splitProfile; fun_prop (disch := norm_num))
  rw [interior_Icc]
  exact fun x hx => splitProfile_second_deriv_pos hx

end
end PerdewSunFx.N2
