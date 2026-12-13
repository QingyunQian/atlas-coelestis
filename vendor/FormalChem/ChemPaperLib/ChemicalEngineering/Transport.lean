import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Internal effectiveness factors for porous catalysts

## ModelAssumptions

An isothermal slab or sphere supports a first-order irreversible reaction with constant
rate constant and effective diffusivity. Diffusion is Fickian and quasi-steady. The catalyst
retains its activity, and the surface concentration equals the bulk concentration (negligible
external mass-transfer resistance). The Thiele modulus uses the slab half-thickness or the
sphere radius as its length scale. Its physical domain is strictly positive, with the
small-modulus limit taken from the right.
-/

namespace ChemPaperLib.ChemicalEngineering.Transport

open Filter Set Topology
noncomputable section

/-- Internal effectiveness factor for a slab with Thiele modulus `φ`. -/
def etaSlab (φ : ℝ) : ℝ := Real.tanh φ / φ

/-- Internal effectiveness factor for a sphere with Thiele modulus `φ`. -/
def etaSphere (φ : ℝ) : ℝ := (3 / φ) * (Real.cosh φ / Real.sinh φ - 1 / φ)

/-- Single-fraction form of the spherical effectiveness factor. -/
def etaSphereFrac (φ : ℝ) : ℝ :=
  3 * (φ * Real.cosh φ - Real.sinh φ) / (φ ^ 2 * Real.sinh φ)

/-- The numerator common to the slab bound and the spherical effectiveness factor. -/
def sinhHelper (φ : ℝ) : ℝ := φ * Real.cosh φ - Real.sinh φ

private theorem hasDerivAt_sinhHelper (x : ℝ) :
    HasDerivAt sinhHelper (x * Real.sinh x) x := by
  exact (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
    (Real.hasDerivAt_sinh x)).congr_deriv (by simp)

/-- The mean value theorem on the closed ray includes the value at its endpoint. -/
private theorem pos_of_pos_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hzero : f 0 = 0) (hd : ∀ x > 0, 0 < d x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (f := f) (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(hf u).deriv]
      exact hd u (by simpa using hu))
  simpa only [hzero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) hx.le hx

private theorem neg_of_neg_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hzero : f 0 = 0) (hd : ∀ x > 0, d x < 0) {x : ℝ} (hx : 0 < x) : f x < 0 := by
  have hm := strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
    (f := f) (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(hf u).deriv]
      exact hd u (by simpa using hu))
  simpa only [hzero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) hx.le hx

private theorem sinhHelper_pos {x : ℝ} (hx : 0 < x) : 0 < sinhHelper x :=
  pos_of_pos_deriv hasDerivAt_sinhHelper (by simp [sinhHelper])
    (fun _ hu => mul_pos hu (Real.sinh_pos_iff.mpr hu)) hx

private theorem lt_sinh_mul_cosh {x : ℝ} (hx : 0 < x) : x < Real.sinh x * Real.cosh x := by
  apply sub_pos.mp
  apply pos_of_pos_deriv (f := fun u => Real.sinh u * Real.cosh u - u)
    (d := fun u => 2 * Real.sinh u ^ 2) _ (by simp) _ hx
  · intro u
    apply (((Real.hasDerivAt_sinh u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
      (hasDerivAt_id u)).congr_deriv
    nlinarith only [Real.cosh_sq_sub_sinh_sq u]
  · intro u hu
    exact mul_pos (by norm_num) (pow_pos (Real.sinh_pos_iff.mpr hu) 2)

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from
    funext Real.tanh_eq_sinh_div_cosh]
  apply ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

theorem etaSlab_pos {φ : ℝ} (hφ : 0 < φ) : 0 < etaSlab φ := by
  rw [etaSlab, Real.tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (Real.sinh_pos_iff.mpr hφ) (Real.cosh_pos φ)) hφ

theorem etaSlab_lt_one {φ : ℝ} (hφ : 0 < φ) : etaSlab φ < 1 := by
  rw [etaSlab, Real.tanh_eq_sinh_div_cosh, div_lt_one hφ, div_lt_iff₀ (Real.cosh_pos φ)]
  exact sub_pos.mp (sinhHelper_pos hφ)

theorem etaSlab_strictAntiOn : StrictAntiOn etaSlab (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := (hasDerivAt_tanh x).fun_div (hasDerivAt_id x) hx.ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hpos : 0 < x := interior_subset hx
  rw [(hd x hpos).deriv]
  simp only [id_eq, mul_one]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hpos)
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos x
  field_simp
  nlinarith only [lt_sinh_mul_cosh hpos]

theorem tendsto_etaSlab_nhdsGT_zero : Tendsto etaSlab (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (fun x => Real.tanh x / x) _ _
  simpa [div_eq_inv_mul] using (hasDerivAt_tanh 0).tendsto_slope_zero_right

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_add
      tendsto_const_nhds
  have hi := tendsto_inv_atTop_zero.comp he
  have hl := (hi.const_mul 2).const_sub 1
  simp only [mul_zero, sub_zero] at hl
  apply hl.congr (fun x => ?_)
  change 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ = Real.tanh x
  rw [Real.tanh_eq, two_mul x, Real.exp_add, Real.exp_neg]
  have hp := Real.exp_pos x
  field_simp
  ring

theorem tendsto_phi_mul_etaSlab_atTop :
    Tendsto (fun φ => φ * etaSlab φ) atTop (𝓝 1) := by
  apply tendsto_tanh_atTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with φ hφ
  unfold etaSlab
  field_simp

theorem etaSphere_eq_frac {φ : ℝ} (hs : Real.sinh φ ≠ 0) : etaSphere φ = etaSphereFrac φ := by
  unfold etaSphere etaSphereFrac
  field_simp [Real.sinh_ne_zero.mp hs]

theorem etaSphere_pos {φ : ℝ} (hφ : 0 < φ) : 0 < etaSphere φ := by
  have hs := Real.sinh_pos_iff.mpr hφ
  rw [etaSphere_eq_frac hs.ne']
  exact div_pos (mul_pos (by norm_num) (sinhHelper_pos hφ)) (mul_pos (sq_pos_of_pos hφ) hs)

theorem etaSphere_lt_one {φ : ℝ} (hφ : 0 < φ) : etaSphere φ < 1 := by
  let g (u : ℝ) := (3 + u ^ 2) * Real.sinh u - 3 * u * Real.cosh u
  have hd (u : ℝ) : HasDerivAt g (u * sinhHelper u) u := by
    apply (((((hasDerivAt_id u).fun_pow 2).const_add 3).fun_mul (Real.hasDerivAt_sinh u)).fun_sub
      (((hasDerivAt_id u).const_mul 3).fun_mul (Real.hasDerivAt_cosh u))).congr_deriv
    dsimp [sinhHelper]
    ring
  have hg := pos_of_pos_deriv hd (by simp [g]) (fun _ hu => mul_pos hu (sinhHelper_pos hu)) hφ
  have hs := Real.sinh_pos_iff.mpr hφ
  rw [etaSphere_eq_frac hs.ne', etaSphereFrac, div_lt_one (mul_pos (sq_pos_of_pos hφ) hs)]
  dsimp [g] at hg
  linarith only [hg]

/-- Every derivative through order three vanishes at the origin. Integrating the sign
of the fourth derivative along the positive ray gives the sign of the original function. -/
private theorem sphere_deriv_numerator_neg {u : ℝ} (hu : 0 < u) :
    4 * Real.cosh u - 4 - u ^ 2 - u * Real.sinh u < 0 := by
  let f (t : ℝ) := 4 * Real.cosh t - 4 - t ^ 2 - t * Real.sinh t
  let d₁ (t : ℝ) := 3 * Real.sinh t - 2 * t - t * Real.cosh t
  let d₂ (t : ℝ) := 2 * Real.cosh t - 2 - t * Real.sinh t
  let d₃ (t : ℝ) := Real.sinh t - t * Real.cosh t
  have h₁ (t : ℝ) : HasDerivAt f (d₁ t) t := by
    apply (((((Real.hasDerivAt_cosh t).const_mul 4).sub_const 4).fun_sub
      ((hasDerivAt_id t).fun_pow 2)).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t))).congr_deriv
    dsimp [d₁]
    ring
  have h₂ (t : ℝ) : HasDerivAt d₁ (d₂ t) t := by
    apply ((((Real.hasDerivAt_sinh t).const_mul 3).fun_sub ((hasDerivAt_id t).const_mul 2)).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv
    dsimp [d₂]
    ring
  have h₃ (t : ℝ) : HasDerivAt d₂ (d₃ t) t := by
    apply ((((Real.hasDerivAt_cosh t).const_mul 2).sub_const 2).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t))).congr_deriv
    dsimp [d₃]
    ring
  have h₄ (t : ℝ) : HasDerivAt d₃ (-t * Real.sinh t) t := by
    apply ((Real.hasDerivAt_sinh t).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv
    dsimp
    ring
  apply neg_of_neg_deriv h₁ (by simp [f]) _ hu
  intro x hx
  apply neg_of_neg_deriv h₂ (by simp [d₁]) _ hx
  intro y hy
  apply neg_of_neg_deriv h₃ (by simp [d₂]) _ hy
  intro z hz
  exact neg_of_neg_deriv h₄ (by simp [d₃])
    (fun _ ht => mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (Real.sinh_pos_iff.mpr ht)) hz

theorem etaSphere_strictAntiOn : StrictAntiOn etaSphere (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt etaSphere
      (3 * (2 * Real.sinh x ^ 2 - x ^ 2 - x * Real.sinh x * Real.cosh x) /
        (x ^ 3 * Real.sinh x ^ 2)) x := by
    have hs := (Real.sinh_pos_iff.mpr hx).ne'
    have hcoth : HasDerivAt (fun u => Real.cosh u / Real.sinh u) (-1 / Real.sinh x ^ 2) x := by
      apply ((Real.hasDerivAt_cosh x).fun_div (Real.hasDerivAt_sinh x) hs).congr_deriv
      congr 1
      nlinarith only [Real.cosh_sq_sub_sinh_sq x]
    have hdiv (c : ℝ) := (hasDerivAt_const x c).fun_div (hasDerivAt_id x) hx.ne'
    apply ((hdiv 3).fun_mul (hcoth.fun_sub (hdiv 1))).congr_deriv
    dsimp
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hd x hp).deriv]
  apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) _) (by
    exact mul_pos (pow_pos hp 3) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hp)))
  have hf := sphere_deriv_numerator_neg (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
  rw [Real.cosh_two_mul, Real.sinh_two_mul] at hf
  nlinarith only [hf, Real.cosh_sq_sub_sinh_sq x]

theorem etaSphere_eq_helper_div {φ : ℝ} (hφ : φ ≠ 0) (hs : Real.sinh φ ≠ 0) :
    etaSphere φ = 3 * ((sinhHelper φ / φ ^ 3) / (Real.sinh φ / φ)) := by
  rw [etaSphere_eq_frac hs, etaSphereFrac, sinhHelper]
  field_simp

theorem tendsto_etaSphere_nhdsGT_zero : Tendsto etaSphere (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hH : Tendsto (fun x => sinhHelper x / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => x * Real.sinh x)
      (g' := fun x => 3 * x ^ 2) (Eventually.of_forall hasDerivAt_sinhHelper)
    · exact Eventually.of_forall fun x => by simpa using (hasDerivAt_id x).fun_pow 3
    · filter_upwards [hpos] with x hx
      positivity
    · simpa [sinhHelper] using (hasDerivAt_sinhHelper 0).continuousAt.continuousWithinAt
        (s := Ioi 0) |>.tendsto
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 3
    · apply (hs.div_const 3).congr'
      filter_upwards [hpos] with x hx
      field_simp
  have hl := (hH.div hs one_ne_zero).const_mul 3
  norm_num at hl
  apply hl.congr'
  filter_upwards [hpos] with x hx
  exact (etaSphere_eq_helper_div hx.ne' (Real.sinh_pos_iff.mpr hx).ne').symm

theorem tendsto_phi_mul_etaSphere_atTop :
    Tendsto (fun φ => φ * etaSphere φ) atTop (𝓝 3) := by
  have hc : Tendsto (fun x => Real.cosh x / Real.sinh x) atTop (𝓝 1) := by
    simpa [Real.tanh_eq_sinh_div_cosh, inv_div] using tendsto_tanh_atTop.inv₀ one_ne_zero
  have hl := (hc.sub tendsto_inv_atTop_zero).const_mul 3
  simp only [sub_zero, mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [etaSphere]
  field_simp

end
end ChemPaperLib.ChemicalEngineering.Transport
