import Conjectures.PerdewSunFx.Core.SlaterExchange
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

noncomputable section

def localScale (lam : ℝ) (ρ : Point3 → ℝ) (x : Point3) := lam * (ρ x) ^ (1 / 3 : ℝ)

theorem density_aemeasurable {N : ℕ} (φ : SlaterOrbitals N) : AEMeasurable (density φ) volume := by
  exact Finset.aemeasurable_fun_sum _ fun i _ => (φ.measurable i).norm.aemeasurable.pow_const 2

theorem scale_meas {N : ℕ} (φ : SlaterOrbitals N) (lam : ℝ) :
    AEMeasurable (localScale lam (density φ)) volume :=
  (aemeasurable_const (b := lam)).mul ((density_aemeasurable φ).pow_const (1 / 3 : ℝ))

theorem density_mul_scale {N : ℕ} (φ : SlaterOrbitals N) (lam : ℝ) (x : Point3) :
    density φ x * localScale lam (density φ) x = lam * (density φ x)^(4/3 : ℝ) := by
  rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num, Real.rpow_add_of_nonneg (density_nonneg φ x)
    (by norm_num) (by norm_num), Real.rpow_one]
  unfold localScale; ring

private theorem localScale_pow {N : ℕ} (φ : SlaterOrbitals N) (lam : ℝ) (x : Point3) (n : ℕ) :
    localScale lam (density φ) x ^ n = lam^n * (density φ x)^((1/3:ℝ)*n) := by
  rw [localScale, mul_pow, Real.rpow_mul_natCast (density_nonneg φ x)]

private def endTerm (s : Point3 → ℝ) (f : ℝ → ℝ) (x y : Point3) :=
  s x ^ 7 * (f ‖s x • (y-x)‖ / ‖s x • (y-x)‖ ^ 7)

private theorem endTerm_nonneg {s : Point3 → ℝ} (hs : ∀ x, 0 ≤ s x) {f : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ f r) (x y : Point3) : 0 ≤ endTerm s f x y :=
  mul_nonneg (pow_nonneg (hs _) _) (div_nonneg (hf _) (by positivity))

private theorem endTerm_meas {s : Point3 → ℝ} (hs : Measurable s) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : Point3 × Point3 => endTerm s f p.1 p.2) := by
  unfold endTerm; fun_prop

private theorem endTerm_mass {s : Point3 → ℝ} (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r)
    (hJ : Integrable (fun z : Point3 => f ‖z‖ / ‖z‖^7)) :
    (∫⁻ p : Point3 × Point3, ENNReal.ofReal (endTerm s f p.1 p.2) ∂pairVolume) =
      ∫⁻ x, ENNReal.ofReal (s x ^ 4 * ∫ z : Point3, f ‖z‖ / ‖z‖^7) := by
  rw [lintegral_prod _ (endTerm_meas hs hf).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : s x = 0
  · simp [endTerm,hx]
  let g (z : Point3) := f ‖z‖ / ‖z‖^7
  have hrow : Integrable (fun y => endTerm s f x y) :=
    ((hJ.comp_smul hx).comp_sub_right x).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hrow (ae_of_all _ (endTerm_nonneg hs0 hf0 x))]
  congr 1
  change (∫ y, s x ^ 7 * (fun z => g (s x • z)) (y-x)) = _
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => g (s x • z)) x, Measure.integral_comp_smul_of_nonneg volume g _ (hR := hs0 x)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  dsimp only [g]
  field_simp

private theorem endTerm_off {s : Point3 → ℝ} (f : ℝ → ℝ) {x y : Point3} (hs : 0 < s x)
    (h : x ≠ y) : endTerm s f x y = f (s x * dist x y) / dist x y ^ 7 := by
  rw [endTerm, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← dist_eq_norm, dist_comm y x, mul_pow]
  field_simp [hs.ne', (dist_pos.mpr h).ne']

/-- A dimensionless pointwise bound implies the exchange estimate for every integrable
signed correction with nonnegative Slater pairing. -/
theorem exchange_bound_of_dimensionless_kernel {N : ℕ} (φ : SlaterOrbitals N)
    {lam : ℝ} (hl : 0 < lam) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r)
    (hJ : Integrable (fun z : Point3 => f ‖z‖ / ‖z‖^7))
    (K : Point3 × Point3 → ℝ)
    (hI : Integrable (fun p : Point3 × Point3 => exchangeKernel φ p.1 p.2 * K p) pairVolume)
    (hP : 0 ≤ ∫ p : Point3 × Point3, exchangeKernel φ p.1 p.2 * K p ∂pairVolume)
    (hq : ∀ x y : Point3, x ≠ y → 0 < density φ x → 0 < density φ y →
      let r := dist x y
      let a := localScale lam (density φ) x * r
      let b := localScale lam (density φ) y * r
      a^3 * b^3 * (1-a-b+r*K (x,y)) ≤ f a + f b) :
    negExchangeEnergy φ ≤ ENNReal.ofReal (lam + (∫ z : Point3, f ‖z‖ / ‖z‖^7)/lam^2) *
        densityFourThirds (density φ) := by
  let s := localScale lam (density φ)
  have sm : AEMeasurable s volume := scale_meas φ lam
  let u (x) := max (sm.mk s x) 0
  have um : Measurable u := sm.measurable_mk.max measurable_const
  have un (x) : 0 ≤ u x := le_max_right _ _
  have su : s =ᵐ[volume] u := by
    filter_upwards [sm.ae_eq_mk] with x hx
    dsimp only [u]
    rw [← hx]
    exact (max_eq_left (show 0 ≤ s x from mul_nonneg hl.le (Real.rpow_nonneg (density_nonneg φ x) _))).symm
  let J := ∫ z : Point3, f ‖z‖ / ‖z‖^7
  have Jn : 0 ≤ J := integral_nonneg fun _ => div_nonneg (hf0 _) (by positivity)
  let L := ENNReal.ofReal lam
  let Q := ENNReal.ofReal (J / lam^2)
  let T (p : Point3 × Point3) := ENNReal.ofReal (endTerm u f p.1 p.2 / lam^6)
  have tmeas : Measurable T := ((endTerm_meas um hf).div_const _).ennreal_ofReal
  have single : (∫⁻ p, T p ∂pairVolume) = Q * densityFourThirds (density φ) := by
    have eq (p : Point3 × Point3) : T p = ENNReal.ofReal ((lam^6)⁻¹) *
        ENNReal.ofReal (endTerm u f p.1 p.2) := by
      dsimp only [T]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    simp_rw [eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, endTerm_mass um un hf hf0 hJ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold densityFourThirds
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [su] with x hx
    rw [← hx, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (div_nonneg Jn (sq_nonneg _))]
    change ENNReal.ofReal ((lam^6)⁻¹ * (localScale lam (density φ) x ^ 4 * J)) = _
    rw [localScale_pow]
    norm_num
    congr 1
    field_simp
  have first : (∫⁻ x, ENNReal.ofReal (density φ x * u x)) = L * densityFourThirds (density φ) := by
    rw [densityFourThirds, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [su] with x hx
    rw [← hx, density_mul_scale, ENNReal.ofReal_mul hl.le]
  have diag : ∀ᵐ p : Point3 × Point3 ∂pairVolume, p.1 ≠ p.2 := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact ae_of_all _ fun x => (volume.ae_ne x).mono fun y hy => Ne.symm hy
  have pw : ∀ᵐ p : Point3 × Point3 ∂pairVolume,
      ENNReal.ofReal (density φ p.1 * density φ p.2) * dualResidual u K p ≤ T p + T p.swap := by
    filter_upwards [diag, quasiMeasurePreserving_fst.ae_eq_comp su,
      quasiMeasurePreserving_snd.ae_eq_comp su] with ⟨x,y⟩ hxy hx hy
    change s x = u x at hx
    change s y = u y at hy
    by_cases h1 : density φ x = 0
    · simp [h1]
    by_cases h2 : density φ y = 0
    · simp [h2]
    have dx := lt_of_le_of_ne (density_nonneg φ x) (Ne.symm h1)
    have dy := lt_of_le_of_ne (density_nonneg φ y) (Ne.symm h2)
    have sx : 0 < s x := mul_pos hl (Real.rpow_pos_of_pos dx _)
    have sy : 0 < s y := mul_pos hl (Real.rpow_pos_of_pos dy _)
    let r := dist x y
    have hr : 0 < r := dist_pos.mpr hxy
    have hc (z : Point3) : s z ^ 3 = lam^3 * density φ z := by
      rw [show s z ^ 3 = _ from localScale_pow φ lam z 3]; norm_num
    have h := hq x y hxy dx dy
    change (s x * r)^3 * (s y*r)^3 * (1-s x*r-s y*r+r*K (x,y)) ≤ f (s x*r) + f (s y*r) at h
    rw [mul_pow,mul_pow, hc,hc] at h
    rw [dualResidual_off_diagonal u un K _ hxy, ← ENNReal.ofReal_mul (mul_nonneg dx.le dy.le)]
    change _ ≤ ENNReal.ofReal (endTerm u f x y / lam^6) + ENNReal.ofReal (endTerm u f y x / lam^6)
    rw [← ENNReal.ofReal_add (div_nonneg (endTerm_nonneg un hf0 _ _) (by positivity))
      (div_nonneg (endTerm_nonneg un hf0 _ _) (by positivity)), endTerm_off f (hx ▸ sx) hxy,
      endTerm_off f (hy ▸ sy) (Ne.symm hxy), dist_comm y x, ← hx, ← hy]
    apply ENNReal.ofReal_le_ofReal
    change density φ x * density φ y * (r⁻¹ + K (x,y) - (s x+s y)) ≤
      f (s x*r)/r^7/lam^6 + f (s y*r)/r^7/lam^6
    rw [← add_div, ← add_div]
    apply (le_div_iff₀ (pow_pos hl 6)).2
    apply (le_div_iff₀ (pow_pos hr 7)).2
    calc
      _ = lam^3 * density φ x * r^3 * (lam^3 * density φ y * r^3) *
            (1-s x*r-s y*r+r*K (x,y)) := by field_simp; ring
      _ ≤ _ := h
  have hsum : (∫⁻ p, (T p + T p.swap) ∂pairVolume) =
      Q * densityFourThirds (density φ) + Q * densityFourThirds (density φ) := by
    rw [lintegral_add_left tmeas, lintegral_prod_swap T, single]
  have hm := compensated_exchange_master_bound φ u um un K hI hP
  rw [first] at hm
  refine hm.trans ((add_le_add le_rfl (mul_le_mul_right (lintegral_mono_ae pw) (1/2))).trans_eq ?_)
  dsimp only [L,Q,J]
  rw [hsum, ← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul, ← add_mul, ← ENNReal.ofReal_add hl.le (div_nonneg Jn (sq_nonneg _))]

end
end PerdewSunFx
