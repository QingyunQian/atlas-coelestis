import Conjectures.ZZUnimodality.Catacondensed.BoxBands

namespace ZZCatacondensedUnimod
open Polynomial Set

noncomputable def tiltedMean (P : ℝ[X]) (t : ℝ) :=
  (∑ i ∈ P.support, P.coeff i*t^i*i)/P.eval t

noncomputable def tiltedVariance (P : ℝ[X]) (t : ℝ) :=
  (∑ i ∈ P.support, P.coeff i*t^i*((i:ℝ)-tiltedMean P t)^2)/P.eval t

private theorem shifted_coeff_real (P : ℝ[X]) (j : ℕ) :
    (P.comp (X+1)).coeff j = ∑ i ∈ P.support, P.coeff i*i.choose j := by
  rw [comp_eq_sum_left,sum_def,finsetSum_coeff]
  simp [coeff_C_mul,coeff_X_add_one_pow]

theorem low_rank_real_unimodal_step (P : ℝ[X]) (nn : ∀ i, 0 ≤ P.coeff i)
    {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ} (lo : 4/3 ≤ t) (hi : t ≤ 10/3)
    (tune : (t-1)/t*tiltedMean P t = k)
    (varianceBound : ∀ A, ZZUnimodalityProof.band t A → tiltedVariance P t ≤ A*tiltedMean P t) :
    let c := (P.comp (X+1)).coeff
    ∃ b ∈ rankBoxes k, (b.lo:ℝ) ≤ t ∧ t ≤ b.hi ∧ b.Valid ∧
      (b.w:ℝ)*c (k-1)+(1-(b.w:ℝ))*c (k+1) < c k ∧ ¬(c k ≤ c (k-1) ∧ c k ≤ c (k+1)) := by
  obtain ⟨b,hb,ok,rfl,bl,bh⟩ := rank_boxes_cover hk lo hi
  have ne : P ≠ 0 := by
    rintro rfl
    simp [tiltedMean] at tune
    have hz : b.k = 0 := by exact_mod_cast tune.symm
    simp [hz] at hk
  have tp : 0 < t := by linarith
  have pos i (h : i ∈ P.support) : 0 < P.coeff i := lt_of_le_of_ne (nn i) (mem_support_iff.mp h).symm
  have expan : P.eval t = ∑ i ∈ P.support, P.coeff i*t^i := by simp [eval_eq_sum,sum_def]
  have zp : 0 < P.eval t := by
    rw [expan]
    exact Finset.sum_pos (fun i hi => mul_pos (pos i hi) (pow_pos tp i)) (support_nonempty.mpr ne)
  have mu : (b.k:ℝ)*t/(t-1) = tiltedMean P t := by
    apply (div_eq_iff (by linarith : t-1 ≠ 0)).mpr
    field_simp at tune; linarith only [tune]
  have gap := box_shift_gap b ok P.support P.coeff (fun i _ => nn i)
    (by obtain ⟨i,h⟩ := support_nonempty.mpr ne; exact ⟨i,h,pos i h⟩) bl bh
  dsimp only at gap
  rw [mu] at gap
  have first : ∑ i ∈ P.support, P.coeff i*t^i*i = P.eval t*tiltedMean P t := by
    unfold tiltedMean; field_simp
  have second := (div_le_iff₀ zp).mp (varianceBound _ (box_band hk hb bl bh))
  specialize gap (expan ▸ first) (by rw [← expan,mul_comm]; exact second)
  simp only [← shifted_coeff_real] at gap
  refine ⟨b,hb,bl,bh,ok,gap,?_⟩
  rintro ⟨left,right⟩
  have w0 : (0:ℝ) ≤ b.w := by exact_mod_cast ok.2.2.2.2.1
  have w1 : (b.w:ℝ) ≤ 1 := by exact_mod_cast ok.2.2.2.2.2.1
  linarith only [gap,mul_le_mul_of_nonneg_left left w0,mul_le_mul_of_nonneg_left right (sub_nonneg.mpr w1)]

end ZZCatacondensedUnimod
