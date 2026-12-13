import Conjectures.PerdewSunFx.N2Bridge.DipoleOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

private theorem kernel_dist (b : ℝ) (p : SpherePair) :
    unitShellKernel b p = (dist p.1.val (b • p.2.val))⁻¹ := by
  have e := sphere_shell_distance (r := 1) (s := b) p.1 p.2
  simp only [one_smul, one_pow, mul_one] at e
  rw [e]; rfl

private theorem row_equal (w : UnitSphere3) :
    (∫ η : UnitSphere3, (dist w.val η.val)⁻¹ ∂sphereProbability) = 1 := by
  simpa using sphereProbability_newton_shell (r := 1) (s := 1) one_pos one_pos w

private theorem unequal_ae : ∀ᵐ p ∂spherePairMeasure, p.1.val ≠ p.2.val := by
  apply (Measure.ae_prod_iff_ae_ae (isClosed_eq (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).isOpen_compl.measurableSet).2
  apply Filter.Eventually.of_forall
  intro w
  have zero : sphereArea ((fun η : UnitSphere3 => ⟪η.val,w.val⟫_ℝ) ⁻¹' {1}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton (1:ℝ)), sphereArea_map_inner]
    simp
  have ae : ∀ᵐ η ∂sphereArea, ⟪η.val,w.val⟫_ℝ ≠ 1 := by
    apply ae_iff.mpr
    simpa only [Classical.not_not, preimage, mem_singleton_iff] using zero
  apply Measure.ae_smul_measure
  filter_upwards [ae] with η hη
  rintro hw
  change w.val = η.val at hw
  exact hη (by rw [← hw, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp w.2]; norm_num)

private def diagKernel (p : SpherePair) := (dist p.1.val p.2.val)⁻¹

private theorem kernel_times_sq {f : UnitSphere3 → ℝ} (hf : MemLp f 2 sphereProbability) :
    Integrable (fun p : SpherePair => diagKernel p * f p.1^2) spherePairMeasure := by
  have hm : Measurable diagKernel := by unfold diagKernel; fun_prop
  apply (integrable_prod_iff (f := fun p : SpherePair => diagKernel p * f p.1^2)
    (hm.aestronglyMeasurable.mul hf.integrable_sq.aestronglyMeasurable.comp_fst)).2
  constructor
  · apply Filter.Eventually.of_forall
    intro w
    have hi : Integrable (fun η : UnitSphere3 => (dist w.val η.val)⁻¹) sphereProbability :=
      Integrable.of_integral_ne_zero ((row_equal w).trans_ne one_ne_zero)
    exact hi.mul_const (f w^2)
  · apply hf.integrable_sq.congr
    exact .of_forall fun w => by
      change f w^2 = ∫ η : UnitSphere3, ‖(dist w.val η.val)⁻¹ * f w^2‖ ∂sphereProbability
      simp_rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr dist_nonneg) (sq_nonneg _)),integral_mul_const,row_equal,one_mul]

private theorem weighted_integrable {f g : UnitSphere3 → ℝ} (hf : MemLp f 2 sphereProbability)
    (hg : MemLp g 2 sphereProbability) :
    Integrable (fun p : SpherePair => diagKernel p * (|f p.1| * |g p.2|)) spherePairMeasure := by
  have h₁ := kernel_times_sq hf
  have h₂ : Integrable (fun p : SpherePair => diagKernel p*g p.2^2) spherePairMeasure := by
    apply (kernel_times_sq hg).swap.congr
    exact .of_forall fun p => by simp [diagKernel,dist_comm p.2.val p.1.val]
  have mk : Measurable diagKernel := by unfold diagKernel; fun_prop
  apply (h₁.add h₂).mono' (mk.aestronglyMeasurable.mul
    (hf.aestronglyMeasurable.norm.comp_fst.mul hg.aestronglyMeasurable.norm.comp_snd))
  filter_upwards with p
  have hp : 0 ≤ diagKernel p := inv_nonneg.mpr dist_nonneg
  change ‖diagKernel p*(|f p.1| * |g p.2|)‖ ≤ diagKernel p*f p.1^2+diagKernel p*g p.2^2
  rw [Real.norm_of_nonneg (by positivity), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp
  nlinarith only [sq_nonneg (|f p.1|-|g p.2|), sq_abs (f p.1), sq_abs (g p.2), mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (g p.2))]

private def truncateAt (n : ℕ) (x : ℝ) := if |x| ≤ (n:ℝ) then x else 0

private theorem cut_abs (n : ℕ) (x : ℝ) : |truncateAt n x| ≤ |x| := by
  unfold truncateAt; split_ifs <;> simp

private theorem cut_limit (x : ℝ) : Tendsto (fun n => truncateAt n x) atTop (𝓝 x) := by
  obtain ⟨k,hk⟩ := exists_nat_ge |x|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [truncateAt, hk.trans (Nat.cast_le.mpr hn)]

private theorem cut_mem {f : UnitSphere3 → ℝ} (hf : MemLp f 2 sphereProbability) (n : ℕ) :
    MemLp (fun x => truncateAt n (f x)) ∞ sphereProbability := by
  have h : Measurable (truncateAt n) :=
    Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const
  apply memLp_top_of_bound (h.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable n
  exact .of_forall fun x => by dsimp [truncateAt]; split_ifs with h <;> simp [h]

private theorem cut_mean_limit {f : UnitSphere3 → ℝ} (hf : MemLp f 2 sphereProbability) :
    Tendsto (fun n => ∫ x, truncateAt n (f x) ∂sphereProbability) atTop (𝓝 (∫ x, f x ∂sphereProbability)) :=
  tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => (cut_mem hf n).aestronglyMeasurable) (hf.integrable (by norm_num)).abs
    (fun n => .of_forall fun x => cut_abs n _) (.of_forall fun x => cut_limit _)

private theorem cut_var {f : UnitSphere3 → ℝ} (hf : MemLp f 2 sphereProbability) (n : ℕ) :
    (∫ x, (truncateAt n (f x) - ∫ y, truncateAt n (f y) ∂sphereProbability)^2 ∂sphereProbability) ≤
      ∫ x, f x^2 ∂sphereProbability := by
  let F := fun x => truncateAt n (f x)
  let m := ∫ x, F x ∂sphereProbability
  have hi := cut_mem hf n
  have iS : Integrable (fun x => F x^2) sphereProbability := by simp only [sq]; exact (hi.mul (r := ∞) hi).integrable le_top
  have sub (x) : (F x-m)^2 = (F x^2-(2*m)*F x)+m^2 := by ring
  change (∫ x, (F x-m)^2 ∂sphereProbability) ≤ _
  simp_rw [sub]
  rw [integral_add (f := fun x => F x^2-(2*m)*F x) (iS.sub ((hi.integrable le_top).const_mul _)) (integrable_const _),
    integral_sub iS ((hi.integrable le_top).const_mul _), integral_const_mul, integral_const]
  have B := integral_mono iS hf.integrable_sq (fun x => (sq_le_sq).mpr (cut_abs n (f x)))
  change (∫ x, F x^2 ∂sphereProbability) - 2*m*m + _ ≤ _
  simpa using (show (∫ x, F x^2 ∂sphereProbability) - 2*m*m + m^2 ≤ _ by nlinarith only [B,sq_nonneg m])

private theorem kernel_dom {b t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hb : t/2 ≤ b)
    (p : SpherePair) (hp : p.1.val ≠ p.2.val) :
    |unitShellKernel b p| ≤ (2/t)*diagKernel p := by
  let d := dist p.1.val p.2.val
  have hd : 0 < d := dist_pos.mpr hp
  have d2 : d^2 = 2-2*⟪p.2.val,p.1.val⟫_ℝ := by
    dsimp [d]; rw [dist_eq_norm,norm_sub_sq_real,real_inner_comm p.2.val p.1.val,
      mem_sphere_zero_iff_norm.mp p.1.2,mem_sphere_zero_iff_norm.mp p.2.2]; ring
  let e := dist p.1.val (b • p.2.val)
  have e2 : e^2 = (1-b)^2+b*d^2 := by
    dsimp [e]; rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,real_inner_comm p.2.val p.1.val,
      norm_smul,mem_sphere_zero_iff_norm.mp p.1.2,mem_sphere_zero_iff_norm.mp p.2.2,d2]
    simp only [one_pow,mul_one,Real.norm_eq_abs,sq_abs]; ring
  have s : (t/2)*d ≤ e := by
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [mul_pow,e2]
    nlinarith only [sq_nonneg (1-b),mul_nonneg (sq_nonneg d) (show 0 ≤ b-(t/2)^2 by
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)])]
  rw [kernel_dist,abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
  change e⁻¹ ≤ (2/t)*d⁻¹
  calc
    _ ≤ ((t/2)*d)⁻¹ := inv_anti₀ (by positivity) s
    _ = _ := by field_simp

theorem unitShellKernel_L2_bound {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {f g : UnitSphere3 → ℝ} (hf : MemLp f 2 sphereProbability) (hg : MemLp g 2 sphereProbability)
    (fz : (∫ x, f x ∂sphereProbability) = 0) (gz : (∫ x, g x ∂sphereProbability) = 0) :
    |shellForm (unitShellKernel t) f g| ≤ t/3*
      √(∫ x, f x^2 ∂sphereProbability)*√(∫ x, g x^2 ∂sphereProbability) := by
  let b := fun n : ℕ => t*(1-(1/2)*(1/((n:ℝ)+1)))
  have bn (n : ℕ) : t/2 ≤ b n ∧ b n < t := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have small : 1/((n:ℝ)+1) ≤ 1 := (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have nz : 0 < 1/((n:ℝ)+1) := by positivity
    dsimp [b]
    constructor <;> nlinarith [mul_nonneg ht.le (sub_nonneg.mpr small), mul_pos ht nz]
  have bpos (n) : 0 < b n := (half_pos ht).trans_le (bn n).1
  have lim : Tendsto b atTop (𝓝 t) := by
    simpa [b] using (tendsto_const_nhds (x := t)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (1/2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat))
  let F := fun (n : ℕ) (x : UnitSphere3) => truncateAt n (f x)
  let G := fun (n : ℕ) (x : UnitSphere3) => truncateAt n (g x)
  have limits : Tendsto (fun n => shellForm (unitShellKernel (b n)) (F n) (G n)) atTop
      (𝓝 (shellForm (unitShellKernel t) f g)) := by
    apply tendsto_integral_of_dominated_convergence (fun p : SpherePair => (2/t)*(diagKernel p*(|f p.1| * |g p.2|)))
    · intro n
      exact (shellForm_integrable (unitShellKernel_continuous (bpos n) ((bn n).2.trans_le ht₁))
        (cut_mem hf n) (cut_mem hg n)).aestronglyMeasurable
    · exact (weighted_integrable hf hg).const_mul _
    · intro n; filter_upwards [unequal_ae] with p hp
      change ‖unitShellKernel (b n) p*(F n p.1*G n p.2)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_mul,← mul_assoc (2/t)]
      exact mul_le_mul (kernel_dom ht ht₁ (bn n).1 p hp)
        (mul_le_mul (cut_abs n _) (cut_abs n _) (abs_nonneg _) (abs_nonneg _))
        (by positivity) (mul_nonneg (by positivity) (inv_nonneg.mpr dist_nonneg))
    · filter_upwards [unequal_ae] with p hp
      have hd : dist p.1.val (t • p.2.val) ≠ 0 := by
        intro H
        have he := dist_eq_zero.mp H
        have hnorm := congrArg norm he
        rw [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp p.1.2,mem_sphere_zero_iff_norm.mp p.2.2,mul_one] at hnorm
        exact hp (by simpa [← hnorm] using he)
      have hdist := (tendsto_const_nhds (x := p.1.val)).dist (lim.smul (tendsto_const_nhds (x := p.2.val)))
      simp only [kernel_dist]
      exact (hdist.inv₀ hd).mul ((cut_limit _).mul (cut_limit _))
  have zero := (limits.sub ((cut_mean_limit hf).mul (cut_mean_limit hg))).abs
  rw [fz,gz,zero_mul,sub_zero] at zero
  apply le_of_tendsto_of_tendsto' zero (by
    simpa only [div_eq_mul_inv] using (((lim.mul_const (3:ℝ)⁻¹).mul_const
      (√(∫ x, f x^2 ∂sphereProbability))).mul_const (√(∫ x, g x^2 ∂sphereProbability))))
  intro n
  have h := shellForm_covariance_dipole (bpos n) ((bn n).2.trans_le ht₁) (cut_mem hf n) (cut_mem hg n)
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (cut_var hf n)) (by have := bpos n; positivity : 0 ≤ b n/3))
    (sqrt_le_sqrt (cut_var hg n)) (sqrt_nonneg _) (by have := bpos n; positivity))

private def shellK (r s : ℝ) (p : SpherePair) := (dist (r • p.1.val) (s • p.2.val))⁻¹

private theorem physical_L2_ordered {r s : ℝ} (hs : 0 < s) (hrs : s ≤ r) {f g : UnitSphere3 → ℝ}
    (hf : MemLp f 2 sphereProbability) (hg : MemLp g 2 sphereProbability)
    (fz : (∫ x, f x ∂sphereProbability) = 0) (gz : (∫ x, g x ∂sphereProbability) = 0) :
    |shellForm (shellK r s) f g| ≤ (s/(3*r^2))*√(∫ x, f x^2 ∂sphereProbability)*√(∫ x, g x^2 ∂sphereProbability) := by
  have hr := hs.trans_le hrs
  have h := unitShellKernel_L2_bound (div_pos hs hr) ((div_le_one hr).2 hrs) hf hg fz gz
  have eq (p : SpherePair) : shellK r s p = r⁻¹*unitShellKernel (s/r) p := by
    have e : s • p.2.val = r • ((s/r) • p.2.val) := by rw [smul_smul, show r*(s/r) = s by field_simp]
    rw [shellK,e,dist_smul₀, Real.norm_of_nonneg hr.le, mul_inv_rev,kernel_dist, mul_comm]
  have form : shellForm (shellK r s) f g = r⁻¹*shellForm (unitShellKernel (s/r)) f g := by
    unfold shellForm
    simp_rw [eq, mul_assoc, integral_const_mul]
  rw [form, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  apply le_trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)) (le_of_eq ?_)
  ring

private theorem physical_L2 {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f g : UnitSphere3 → ℝ}
    (hf : MemLp f 2 sphereProbability) (hg : MemLp g 2 sphereProbability)
    (fz : (∫ x, f x ∂sphereProbability) = 0) (gz : (∫ x, g x ∂sphereProbability) = 0) :
    |shellForm (shellK r s) f g| ≤ (min r s/(3*(max r s)^2))*√(∫ x, f x^2 ∂sphereProbability)*√(∫ x, g x^2 ∂sphereProbability) := by
  rcases le_total s r with h | h
  · simpa only [min_eq_right h,max_eq_left h] using physical_L2_ordered hs h hf hg fz gz
  · have e : shellForm (shellK r s) f g = shellForm (shellK s r) g f := by
      unfold shellForm
      rw [← integral_prod_swap (f := fun p : SpherePair => shellK s r p * (g p.1 * f p.2))]
      apply integral_congr_ae
      exact .of_forall fun p => by dsimp [shellK]; rw [dist_comm, mul_comm (g _)]
    rw [e,min_eq_left h,max_eq_right h]
    linarith only [physical_L2_ordered hr h hg hf gz fz]

/-- Sharp Coulomb operator bound on mean-zero surface-area L², including coincident radii. -/
theorem sphereArea_coulomb_L2_dipole {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f g : UnitSphere3 → ℝ}
    (hf : MemLp f 2 sphereArea) (hg : MemLp g 2 sphereArea)
    (fz : (∫ x, f x ∂sphereArea) = 0) (gz : (∫ x, g x ∂sphereArea) = 0) :
    |∫ p : SpherePair, f p.1 * g p.2 / dist (r • p.1.val) (s • p.2.val) ∂sphereArea.prod sphereArea| ≤
      (4*π/3)*(min r s/(max r s)^2)*√(∫ x, f x^2 ∂sphereArea)*√(∫ x, g x^2 ∂sphereArea) := by
  let c := (4*π)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have h := physical_L2 hr hs (f := f) (g := g) (hf.smul_measure ENNReal.ofReal_ne_top) (hg.smul_measure ENNReal.ofReal_ne_top)
    (by rw [integral_sphereProbability,fz,mul_zero]) (by rw [integral_sphereProbability,gz,mul_zero])
  let I := ∫ p : SpherePair, f p.1 * g p.2 / dist (r • p.1.val) (s • p.2.val) ∂sphereArea.prod sphereArea
  have he : shellForm (shellK r s) f g = c*(c*I) := by
    unfold shellForm spherePairMeasure sphereProbability
    rw [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul, smul_eq_mul]
    congr 2
    apply integral_congr_ae
    exact .of_forall fun p => by dsimp [shellK]; ring
  simp only [he,integral_sphereProbability,abs_mul,abs_of_pos hc] at h
  change c*(c*|I|) ≤ _*√(c*(∫ x, f x^2 ∂sphereArea))*√(c*(∫ x, g x^2 ∂sphereArea)) at h
  simp only [sqrt_mul hc.le] at h
  have H : c*c*|I| ≤ c*((min r s/(3*(max r s)^2))*√(∫ x, f x^2 ∂sphereArea)*√(∫ x, g x^2 ∂sphereArea)) := by
    calc
      _ ≤ _ := (mul_assoc _ _ _).le.trans h
      _ = _ := by linear_combination (min r s/(3*(max r s)^2)*√(∫ x, f x^2 ∂sphereArea)*√(∫ x, g x^2 ∂sphereArea)) * sq_sqrt hc.le
  rw [mul_assoc] at H
  have H' := le_of_mul_le_mul_left H hc
  change |I| ≤ _
  calc
    _ = (4*π)*(c*|I|) := by dsimp [c]; field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left H' (by positivity : 0 ≤ 4*π)).trans_eq (by ring)

end
end PerdewSunFx.N2
