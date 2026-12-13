import Conjectures.CatalysisHopfERK.ERK.CurveDifferentiation

namespace CatalysisHopfERK.ERK.Parameters
open Filter Set
open scoped Topology
noncomputable section

private def largeRoot (K J E : ℝ) := (K+J+E+Real.sqrt ((K+E-J)^2+4*J*E))/(2*J)

private theorem largeRoot_gt_one {K J E : ℝ} (_hK : 0 < K) (hJ : 0 < J) (hE : 0 < E) :
    1 < largeRoot K J E := by
  apply (lt_div_iff₀ (by positivity : 0 < 2*J)).2
  have h := Real.sq_sqrt (by positivity : 0 ≤ (K+E-J)^2+4*J*E)
  have hm := Real.sqrt_nonneg ((K+E-J)^2+4*J*E)
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ J-K-E-Real.sqrt ((K+E-J)^2+4*J*E) by linarith)
    (show 0 ≤ J-K-E+Real.sqrt ((K+E-J)^2+4*J*E) by linarith),mul_pos hJ hE]

def negativeFraction (a : Parameters) (s c u : ℝ) :=
  largeRoot (s*a.B u) (c*(a.A u+a.B u)) (a.H u)
def negativeBound (a : Parameters) (s c u : ℝ) := c*a.negativeFraction s c u/a.B u
def negativeKinase (a : Parameters) (s c u : ℝ) :=
  u*(c*(1-a.negativeFraction s c u))+a.A u*a.negativeBound s c u

theorem negativeBound_gt {a : Parameters} (ha : a.Valid) {s c u : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) : c/a.B u < a.negativeBound s c u := by
  obtain ⟨hA,hB,hH⟩ := positive_factors ha hu
  have h := largeRoot_gt_one (mul_pos hs hB) (mul_pos hc (add_pos hA hB)) hH
  exact div_lt_div_of_pos_right ((lt_mul_iff_one_lt_right hc).2 h) hB

theorem negativeBound_continuous {a : Parameters} (ha : a.Valid) {s c : ℝ} (hc : 0 < c) :
    ContinuousOn (a.negativeBound s c) (Ioi 0) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  obtain ⟨hA,hB,hH⟩ := weights_differentiable ha hu
  obtain ⟨hAp,hBp,_⟩ := positive_factors ha hu
  have A := hA.continuousAt
  have B := hB.continuousAt
  have H := hH.continuousAt
  unfold negativeBound negativeFraction largeRoot
  fun_prop (disch := positivity)

theorem negativeKinase_continuous {a : Parameters} (ha : a.Valid) {s c : ℝ} (hc : 0 < c) :
    ContinuousOn (a.negativeKinase s c) (Ioi 0) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  obtain ⟨hA,hB,hH⟩ := weights_differentiable ha hu
  obtain ⟨hAp,hBp,_⟩ := positive_factors ha hu
  have A := hA.continuousAt
  have B := hB.continuousAt
  have H := hH.continuousAt
  unfold negativeKinase negativeBound negativeFraction largeRoot
  fun_prop (disch := positivity)

private theorem scale_weights_at_zero {a : Parameters} (ha : a.Valid) :
    ContinuousAt a.A 0 ∧ ContinuousAt a.B 0 ∧ 0 < a.A 0 ∧ 0 < a.B 0 ∧
    Tendsto a.H (𝓝[>] 0) atTop := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  have h6' : ContinuousAt a.r6 0 := by unfold r6; fun_prop (disch := norm_num)
  have h8' : ContinuousAt a.r8 0 := by unfold r8; fun_prop (disch := positivity)
  have h11' : ContinuousAt a.r11 0 := by unfold r11; fun_prop
  have h4' : ContinuousAt a.r4 0 := by unfold r4; fun_prop
  have hR : 0 < a.r11 0 := by simp [r11,r6]; positivity
  have hR8 : a.r8 0 = 0 := by simp [r8]
  have hp : 0 < a.r11 0/a.a10+a.r8 0/a.a11 := by rw [hR8]; positivity
  have hu : ContinuousAt (fun u => a.r11 u/a.a10+a.r8 u/a.a11) 0 := by fun_prop
  have hw : ContinuousAt (fun u => a.r6 u/a.a13+a.r4 u/a.a12) 0 := by fun_prop
  refine ⟨by unfold A; fun_prop,by unfold B; fun_prop,by unfold A; rw [hR8]; positivity,
    by simp [B,r4,r6,hR8]; positivity,?_⟩
  unfold H
  simpa only [div_eq_mul_inv,add_assoc] using!
    (hu.continuousWithinAt.tendsto.pos_mul_atTop hp tendsto_inv_nhdsGT_zero).atTop_add
      (hw.continuousWithinAt (s:=Ioi 0)).tendsto

theorem negativeKinase_at_zero {a : Parameters} (ha : a.Valid) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (a.negativeKinase s c) (𝓝[>] 0) atTop := by
  obtain ⟨hA,hB,hAp,hBp,hH⟩ := scale_weights_at_zero ha
  have ht : Tendsto (a.negativeFraction s c) (𝓝[>] 0) atTop := by
    have hJ : ContinuousAt (fun u => 2*(c*(a.A u+a.B u))) 0 := by fun_prop
    apply tendsto_atTop_mono' _ _ (hH.atTop_mul_pos (inv_pos.mpr (by positivity : 0 < 2*(c*(a.A 0+a.B 0))))
      (hJ.inv₀ (by positivity)).continuousWithinAt.tendsto)
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with u hu
    obtain ⟨hA,hB,_⟩ := positive_factors ha hu
    change a.H u*(2*(c*(a.A u+a.B u)))⁻¹ ≤ largeRoot _ _ _
    unfold largeRoot
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_pos hs hB,mul_pos hc (add_pos hA hB),Real.sqrt_nonneg
      ((s*a.B u+a.H u-c*(a.A u+a.B u))^2+4*(c*(a.A u+a.B u))*a.H u)]
  have hy : Tendsto (a.negativeBound s c) (𝓝[>] 0) atTop := by
    unfold negativeBound
    simpa only [div_eq_mul_inv,Pi.inv_apply] using! (ht.const_mul_atTop hc).atTop_mul_pos
      (inv_pos.mpr hBp) ((hB.inv₀ hBp.ne').continuousWithinAt.tendsto)
  have hfac : ContinuousAt (fun u => a.A u-u*a.B u) 0 := by fun_prop
  have hfc : 0 < a.A 0-0*a.B 0 := by simpa
  have hlim : Tendsto (fun u => (a.A u-u*a.B u)*a.negativeBound s c u+u*c) (𝓝[>] 0) atTop :=
    (hfac.continuousWithinAt.tendsto.pos_mul_atTop hfc hy).atTop_add
      (show Tendsto (fun u : ℝ => u*c) (𝓝[>] 0) (𝓝 (0*c)) from
        (continuousAt_id.mul continuousAt_const).continuousWithinAt.tendsto)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with u hu
  have hb := (positive_factors ha hu).2.1.ne'
  change (a.A u-u*a.B u)*a.negativeBound s c u+u*c = _
  unfold negativeKinase negativeBound
  field_simp [hb]
  ring

private theorem weights_at_infty {a : Parameters} (ha : a.Valid) :
    ∃ A B H : ℝ, 0 < A ∧ 0 < B ∧ 0 < H ∧ Tendsto a.A atTop (𝓝 A) ∧
      Tendsto a.B atTop (𝓝 B) ∧ Tendsto a.H atTop (𝓝 H) := by
  have h6 : ∃ v : ℝ, 0 ≤ v ∧ Tendsto a.r6 atTop (𝓝 v) := by
    rcases ha.h8.eq_or_lt with h | h
    · exact ⟨a.a1*a.a9,(mul_pos ha.h1 ha.h9).le,by unfold r6; simp [h.symm]⟩
    · have ht := (tendsto_id.const_mul_atTop h).atTop_div_const ha.h13
      exact ⟨0,le_rfl,tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop ht)⟩
  obtain ⟨v,hv,hlim⟩ := h6
  have h8 : Tendsto a.r8 atTop (𝓝 a.a7) := by
    have h := (tendsto_const_nhds (x:=a.a7*a.shift)).div_atTop
      ((tendsto_const_nhds (x:=a.shift)).add_atTop tendsto_id)
    apply (show Tendsto (fun u : ℝ => a.a7-a.a7*a.shift/(a.shift+u)) atTop (𝓝 a.a7) from
      by simpa only [sub_zero,id_eq] using (tendsto_const_nhds (x:=a.a7)).sub h).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    change _ = a.a7*u/(a.shift+u)
    have hd : a.shift+u ≠ 0 := (add_pos (div_pos ha.h6 ha.h11) hu).ne'
    field_simp [hd]
    ring
  let l4 := (1+a.a2*a.a7)/a.a3
  let l11 := (a.a1+a.a4*v)/a.a5
  have h4 : Tendsto a.r4 atTop (𝓝 l4) := (tendsto_const_nhds.add (tendsto_const_nhds.mul h8)).div_const _
  have h11 : Tendsto a.r11 atTop (𝓝 l11) := (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)).div_const _
  have hl4 : 0 < l4 := div_pos (add_pos zero_lt_one (mul_pos ha.h2 ha.h7)) ha.h3
  have hl11 : 0 < l11 := div_pos (add_pos_of_pos_of_nonneg ha.h1 (mul_nonneg ha.h4.le hv)) ha.h5
  refine ⟨a.a1+a.a7+l11,1+l4+v,v/a.a13+l4/a.a12,add_pos (add_pos ha.h1 ha.h7) hl11,
    add_pos_of_pos_of_nonneg (add_pos zero_lt_one hl4) hv,
    add_pos_of_nonneg_of_pos (div_nonneg hv ha.h13.le) (div_pos hl4 ha.h12),
    (tendsto_const_nhds.add h8).add h11,(tendsto_const_nhds.add h4).add hlim,?_⟩
  unfold Parameters.H
  simpa only [zero_add,id_eq] using!
    (((h11.div_const a.a10).add (h8.div_const a.a11)).div_atTop tendsto_id).add
      (hlim.div_const a.a13) |>.add (h4.div_const a.a12)

theorem negativeKinase_at_infty {a : Parameters} (ha : a.Valid) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (a.negativeKinase s c) atTop atBot := by
  obtain ⟨A,B,H,hA,hB,hH,hAl,hBl,hHl⟩ := weights_at_infty ha
  let t := largeRoot (s*B) (c*(A+B)) H
  have ht : 1 < t := largeRoot_gt_one (mul_pos hs hB) (mul_pos hc (add_pos hA hB)) hH
  have htlim : Tendsto (a.negativeFraction s c) atTop (𝓝 t) := by
    unfold negativeFraction t largeRoot
    have hk := (tendsto_const_nhds (x:=s)).mul hBl
    have hj := (tendsto_const_nhds (x:=c)).mul (hAl.add hBl)
    exact (((hk.add hj).add hHl).add ((((hk.add hHl).sub hj).pow 2).add
      (((tendsto_const_nhds (x:=(4:ℝ))).mul hj).mul hHl)).sqrt).div
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hj) (by positivity)
  exact (tendsto_id.atTop_mul_neg (mul_neg_of_pos_of_neg hc (sub_neg.mpr ht))
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub htlim))).atBot_add
      (hAl.mul ((tendsto_const_nhds.mul htlim).div hBl hB.ne'))

private theorem largeRoot_equation {K J E : ℝ} (hj : 0 < J) (he : 0 < E) :
    J*(largeRoot K J E)^2-(K+J+E)*largeRoot K J E+K = 0 := by
  have hd := Real.sq_sqrt (by positivity : 0 ≤ (K+E-J)^2+4*J*E)
  have ht : largeRoot K J E*(2*J) = K+J+E+Real.sqrt ((K+E-J)^2+4*J*E) :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) hj).ne'
  apply mul_left_cancel₀ (mul_pos (by norm_num : 0 < (4:ℝ)) hj).ne'
  linear_combination (2*J*largeRoot K J E-(K+J+E)+Real.sqrt ((K+E-J)^2+4*J*E))*ht+hd

theorem negativeBranch_totals {a : Parameters} (ha : a.Valid) {s c u : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    let z := c*(1-a.negativeFraction s c u)
    z < 0 ∧ totals (a.lift u z (a.negativeBound s c u)) = (s,a.negativeKinase s c u,c) := by
  obtain ⟨hA,hB,hH⟩ := positive_factors ha hu
  have ht : 1 < a.negativeFraction s c u :=
    largeRoot_gt_one (mul_pos hs hB) (mul_pos hc (add_pos hA hB)) hH
  have hz := mul_neg_of_pos_of_neg hc (sub_neg.mpr ht)
  have hq := largeRoot_equation (K:=s*a.B u) (mul_pos hc (add_pos hA hB)) hH
  change c*(a.A u+a.B u)*(a.negativeFraction s c u)^2-
    (s*a.B u+c*(a.A u+a.B u)+a.H u)*a.negativeFraction s c u+s*a.B u=0 at hq
  refine ⟨hz,?_⟩
  rw [totals_lift_of_ne ha hu hz.ne]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [negativeBound]
  · field_simp [hc.ne',hB.ne',(sub_neg.mpr ht).ne]
    linear_combination -hq
  · field_simp [hB.ne']
    ring

theorem exists_negativeKinase {a : Parameters} (ha : a.Valid) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (e : ℝ) :
    ∃ u > 0, a.negativeKinase s c u = e := by
  have hpos : ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  have hlarge : ∀ᶠ v in 𝓝[>] (0:ℝ), e < a.negativeKinase s c v :=
    (negativeKinase_at_zero ha hs hc).eventually_gt_atTop e
  obtain ⟨v,hv,hv'⟩ := Filter.Eventually.exists (Filter.Eventually.and hpos hlarge)
  obtain ⟨w,hw,hw'⟩ := ((eventually_gt_atTop v).and
    ((negativeKinase_at_infty ha hs hc).eventually_lt_atBot e)).exists
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo' hw.le
    ((negativeKinase_continuous ha hc).mono fun _ h => hv.trans_le h.1) ⟨hw',hv'⟩
  exact ⟨u,hv.trans hu.1,he⟩

end
end CatalysisHopfERK.ERK.Parameters
