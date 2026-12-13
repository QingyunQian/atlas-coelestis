import Conjectures.PerdewSunFx.N2.LogKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Set MeasureTheory Real Filter
open scoped ENNReal Topology

noncomputable section

private abbrev P : ℝ≥0∞ := ENNReal.ofReal (6/5)
private instance : Fact (1 ≤ P) := ⟨by norm_num [P]⟩

private def pairValue (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (‖g p.1‖ * ‖g p.2‖) * dipoleLogKernel p.1 p.2

private def kernelConstant : ℝ := (400/1089 : ℝ) ^ (1/3 : ℝ)

private theorem compact_bound {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    (hm : MemLp g P volume) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (pairValue g p)) ≤
      ENNReal.ofReal (kernelConstant * ‖hm.toLp g‖^2) := by
  obtain ⟨l,hl⟩ := hs.bddBelow
  obtain ⟨r,hr⟩ := hs.bddAbove
  let L := min l 0
  let R := max r 0
  have hLR : L ≤ R := (min_le_right _ _).trans (le_max_right _ _)
  have supp (x) (hx : x ∉ Icc L R) : g x = 0 := by
    by_contra h
    have hs' := subset_tsupport g h
    exact hx ⟨(min_le_left _ _).trans (hl hs'), (hr hs').trans (le_max_left _ _)⟩
  have extendI {f : ℝ → ℝ} (hf : ∀ x, x ∉ Icc L R → f x = 0) :
      (∫ x in L..R, f x) = ∫ x, f x := by
    rw [intervalIntegral.integral_of_le hLR, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hf
  have hi : Integrable (fun x => ‖g x‖) volume := (hg.integrable_of_hasCompactSupport hs).norm
  have hk : Integrable (pairValue g) (volume.prod volume) := by
    apply (hi.mul_prod hi).mul_bdd (c := 1) (by unfold dipoleLogKernel; fun_prop)
    filter_upwards with p
    simp only [dipoleLogKernel, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)
  have h := dipole_log_interval_bound hg.norm hLR (fun _ _ => norm_nonneg _)
  have inner (x) : (∫ y in L..R, dipoleLogKernel x y * ‖g y‖) =
      ∫ y, dipoleLogKernel x y * ‖g y‖ := extendI fun y hy => by simp [supp y hy]
  simp_rw [inner] at h
  rw [extendI (f := fun x => ‖g x‖ * _) (fun x hx => by simp [supp x hx]),
    extendI (f := fun x => ‖g x‖ ^ (6/5 : ℝ)) (fun x hx => by simp [supp x hx, Real.zero_rpow])] at h
  have hPair : (∫ p, pairValue g p ∂(volume.prod volume)) =
      ∫ x, ‖g x‖ * ∫ y, dipoleLogKernel x y * ‖g y‖ := by
    rw [integral_prod _ hk]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by dsimp [pairValue]; ring)
  have power : ‖hm.toLp g‖^6 = (∫ x, ‖g x‖ ^ (6/5 : ℝ))^5 := by
    rw [Lp.norm_toLp, hm.eLpNorm_eq_integral_rpow_norm (by norm_num [P]) (by simp [P])]
    norm_num [P, ENNReal.toReal_ofReal, Real.rpow_nonneg]
    have hn : 0 ≤ ∫ x, |g x| ^ (6/5 : ℝ) := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), ← Real.rpow_mul_natCast hn]
    norm_num
  have p0 (p : ℝ × ℝ) : 0 ≤ pairValue g p :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (exp_pos _).le
  have hc : kernelConstant^3 = 400/1089 := by
    dsimp [kernelConstant]; rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  rw [← hPair, ← power] at h
  change (∫⁻ p, ENNReal.ofReal (pairValue g p) ∂(volume.prod volume)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hk (.of_forall p0)]
  apply ENNReal.ofReal_le_ofReal
  apply (Odd.pow_le_pow (by decide : Odd 3)).mp
  rw [mul_pow, hc, ← pow_mul]
  exact h

/-- The positive exponential-kernel quadratic form on the whole real line.
Taking absolute values includes signed or nonnegative inputs. -/
theorem dipole_log_Lp_bound {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal (6/5)) volume) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((‖g p.1‖*‖g p.2‖)*dipoleLogKernel p.1 p.2)) ≤
      ENNReal.ofReal ((400/1089 : ℝ)^(1/3 : ℝ) *
        ((eLpNorm g (ENNReal.ofReal (6/5)) volume).toReal)^2) := by
  let ε := fun n : ℕ => ENNReal.ofReal ((1/2 : ℝ)^n)
  have approx (n : ℕ) := hg.exists_hasCompactSupport_eLpNorm_sub_le
      (by simp : P ≠ ⊤) (show ε n ≠ 0 by dsimp [ε]; positivity)
  choose f fs fd fc fm using approx
  have ht : Tendsto (fun n => eLpNorm (f n - g) P volume) atTop (𝓝 0) := by
    have he : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le)
    exact fun n => (eLpNorm_sub_comm _ _ _ _).le.trans (fd n)
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num [P] : P ≠ 0) ht).exists_seq_tendsto_ae
  have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f fm g hg).2 ht
  let F := fun n (p : ℝ × ℝ) => ENNReal.ofReal (pairValue (f (ns n)) p)
  have hconv : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n => F n p) atTop (𝓝 (ENNReal.ofReal (pairValue g p))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with p h₁ h₂
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((h₁.norm.mul h₂.norm).mul_const (dipoleLogKernel p.1 p.2))
  have fat := lintegral_liminf_le (μ := (volume : Measure (ℝ × ℝ))) (u := atTop)
    (f := F) (fun n => by dsimp [F,pairValue,dipoleLogKernel]; fun_prop)
  have hpair : (∫⁻ p, ENNReal.ofReal (pairValue g p)) = ∫⁻ p, liminf (fun n => F n p) atTop :=
    lintegral_congr_ae (hconv.mono fun _ hp => hp.liminf_eq.symm)
  rw [← hpair] at fat
  refine fat.trans ((liminf_le_liminf (.of_forall fun n => compact_bound (fc (ns n)) (fs (ns n)) (fm (ns n)))).trans_eq ?_)
  rw [← Lp.norm_toLp g hg]
  apply Tendsto.liminf_eq
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul ((hlp.comp hns.tendsto_atTop).norm.pow 2))

end
end PerdewSunFx.N2
