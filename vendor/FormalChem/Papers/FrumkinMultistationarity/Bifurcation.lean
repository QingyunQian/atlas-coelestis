import Papers.FrumkinMultistationarity.Monostability

namespace Papers.FrumkinMultistationarity.Bifurcation

open Set Filter Matrix ChemPaperLib.SurfaceAndCatalysis ChemPaperLib.Dynamics
open scoped BigOperators Topology Matrix

noncomputable section

/-! ## Cycle affinity and identification with the adsorption network -/

theorem twoInterm_cycle_affinity (a η : ℝ) (θ : Fin 2 → ℝ)
    (hθ : ReducedOpenSimplex θ) :
    twoIntermCycleAffinity a η θ = Real.log 9 + η ∧
      (twoIntermCycleAffinity a η θ ≠ 0 ↔ η ≠ -Real.log 9) := by
  have hx := hθ.1 0
  have hv := hθ.2
  have he : η / 2 + a * θ 0 - 3 = η / 2 + (a * θ 0 - 3) := by ring
  have hratio : twoIntermForward a η θ 0 / twoIntermReverse η θ 0 /
      (twoIntermForward a η θ 1 / twoIntermReverse η θ 1) = 9 * Real.exp η := by
    simp [twoIntermForward, twoIntermReverse, he, Real.exp_add,
      neg_div, Real.exp_neg, show Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [ne_of_gt hx, ne_of_gt hv]
    ring
  have haff : twoIntermCycleAffinity a η θ = Real.log 9 + η := by
    unfold twoIntermCycleAffinity
    rw [← Real.log_div, hratio, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    all_goals simp [twoIntermForward, twoIntermReverse, hx.ne', hv.ne']
  rw [haff]
  exact ⟨rfl, not_congr (by constructor <;> intro h <;> linarith)⟩

theorem twoInterm_network_identification (a η : ℝ) (θ : Fin 2 → ℝ) :
    frumkinVF (twoIntermNetwork a) η θ = twoIntermVF a η θ ∧
      frumkinCurrent (twoIntermNetwork a) η θ = twoIntermCurrent a η θ := by
  constructor
  · ext i
    fin_cases i <;>
      simp [frumkinVF, frumkinForward, frumkinReverse, twoIntermNetwork, twoIntermG,
        twoIntermOffset, twoIntermVF, twoIntermFlux, twoIntermForward, twoIntermReverse,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf
  · simp [frumkinCurrent, frumkinForward, frumkinReverse, twoIntermNetwork, twoIntermG,
      twoIntermOffset, twoIntermCurrent, twoIntermFlux, twoIntermForward, twoIntermReverse,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf

theorem twoInterm_matrix_threshold (a : ℝ) :
    FrumkinMonostableMatrix (twoIntermG a) ↔ a ≤ 4 := by
  constructor
  · intro h
    have hv := h ![1, 0]
    norm_num [twoIntermG, Matrix.mulVec, dotProduct, Fin.sum_univ_two, frumkinL1] at hv
    linarith
  · intro ha v
    have htri := abs_add_le (v 0 + v 1) (-(v 1))
    simp only [add_neg_cancel_right, abs_neg] at htri
    have hbound : 2 * |v 0| ≤ frumkinL1 v := by
      simp only [frumkinL1, Fin.sum_univ_two]
      linarith
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |v 0|) hbound
    have ha' := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (v 0))
    simp [twoIntermG, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_abs (v 0)]

theorem twoInterm_monostable_of_le_four {a : ℝ} (_ha : 0 ≤ a) (ha4 : a ≤ 4) :
    ∀ η : ℝ, ∃! θ, ReducedOpenSimplex θ ∧ twoIntermVF a η θ = 0 := by
  intro η
  have hvf := funext fun θ => (twoInterm_network_identification a η θ).1
  have h := (Monostability.frumkin_network_global_convergence (twoIntermNetwork a)
    (by decide) ((twoInterm_matrix_threshold a).2 ha4) η).1
  rwa [hvf] at h

theorem twoInterm_global_convergence_of_le_four {a : ℝ} (_ha : 0 ≤ a) (ha4 : a ≤ 4)
    (η : ℝ) :
    ∃ θStar, ReducedOpenSimplex θStar ∧
      UniquelyGloballyConvergesTo {θ | ReducedClosedSimplex θ} (twoIntermVF a η) θStar ∧
      (∀ θ₀, ReducedClosedSimplex θ₀ → ∀ θ,
        IsGlobalForwardSolution (twoIntermVF a η) θ₀ θ →
        ∀ t ≥ 0, ReducedClosedSimplex (θ t)) ∧
      (∀ θ, ReducedOpenSimplex θ → twoIntermVF a η θ = 0 →
        twoIntermCurrent a η θ = twoIntermCurrent a η θStar) := by
  have hvf := funext fun θ => (twoInterm_network_identification a η θ).1
  have h := Monostability.frumkin_network_global_convergence (twoIntermNetwork a)
    (by decide) ((twoInterm_matrix_threshold a).2 ha4) η
  rw [hvf] at h
  obtain ⟨hu, ⟨star, hs, hconv⟩, hinv, _⟩ := h
  refine ⟨star, hs, hconv, hinv, ?_⟩
  intro θ hθ hzero
  exact congrArg (twoIntermCurrent a η) (hu.unique ⟨hθ, hzero⟩ ⟨hs, hconv.1.2.1⟩)

/-! ## Fréchet derivative, monotone branches, and scalar root count -/

section

abbrev State := Fin 2 → ℝ

theorem vf_first (a e : ℝ) (z : State) :
    twoIntermVF a e z 0 = vacancy z * twoIntermAdsorptionFactor a e z -
      z 0 * twoIntermDesorptionFactor e := by
  simp [twoIntermVF, twoIntermFlux, twoIntermForward, twoIntermReverse,
    twoIntermAdsorptionFactor, twoIntermDesorptionFactor, sub_eq_add_neg, Real.exp_add]
  ring

theorem vf_second (a e : ℝ) (z : State) :
    twoIntermVF a e z 1 = vacancy z - z 1 := by
  simp [twoIntermVF, twoIntermFlux, twoIntermForward, twoIntermReverse]

theorem twoInterm_hasFDerivAt (a e : ℝ) (z : State) :
    HasFDerivAt (twoIntermVF a e)
      ((twoIntermJac a e z).toLin'.toContinuousLinearMap) z := by
  let P (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z
  have hs : HasFDerivAt vacancy (-(P 0 + P 1)) z := by
    change HasFDerivAt (fun x : State => 1 - ∑ i, x i) _ z
    simpa [Fin.sum_univ_two, P] using (h0.add h1).const_sub (1 : ℝ)
  have hA := (((h0.const_mul a).sub_const 3).exp).const_mul
    ((3/2 : ℝ) * Real.exp (e/2) + 1/2)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · convert (hs.mul hA).sub (h0.mul_const (twoIntermDesorptionFactor e)) using 1
    · funext v
      exact vf_first a e v
    · ext v
      simp [P, twoIntermJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two,
        twoIntermAdsorptionFactor, smul_eq_mul]
      ring
  · convert hs.sub h1 using 1
    · funext v
      exact vf_second a e v
    · ext v
      simp [P, twoIntermJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring

theorem twoIntermJac_is_derivative (a e : ℝ) (x v : State) :
    HasDerivAt (fun t : ℝ => twoIntermVF a e (x + t • v)) (twoIntermJac a e x *ᵥ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have h := (twoInterm_hasFDerivAt a e (x + (0:ℝ) • v)).comp_hasDerivAt 0 hline
  simpa only [zero_smul, add_zero, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply] using h

theorem fold_deriv (a : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hFold a) ((1 - a*x*(1-x))/(x*(1-x))) x := by
  have h0 := hx.1.ne'
  have h1 : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hid := hasDerivAt_id x
  have hd := (((hid.div (hid.const_sub 1) h1).log (div_ne_zero h0 h1)).sub (hid.const_mul a))
  convert hd using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem fold_geometry {a : ℝ} (ha : 4 < a) :
    0 < foldXMinus a ∧ foldXMinus a < foldXPlus a ∧ foldXPlus a < 1 ∧
    (∀ x, 1-a*x*(1-x) = a*(x-foldXMinus a)*(x-foldXPlus a)) := by
  have h : 0 < a := by linarith
  have hd : 0 < 1-4/a := by rw [sub_pos, div_lt_one h]; exact ha
  have hs := Real.sq_sqrt hd.le
  have he := Real.sqrt_pos.2 hd
  have hl : Real.sqrt (1-4/a) < 1 := by nlinarith [div_pos (show (0:ℝ)<4 by norm_num) h]
  unfold foldXMinus foldXPlus
  refine ⟨by linarith, by linarith, by linarith, fun x => ?_⟩
  have hsq := congrArg (fun u : ℝ => a*u) hs
  have heq : a*(1-4/a) = a-4 := by field_simp
  rw [heq] at hsq
  nlinarith [hsq]

theorem fold_branches {a : ℝ} (ha : 4 < a) :
    StrictMonoOn (hFold a) (Ioc 0 (foldXMinus a)) ∧
    StrictAntiOn (hFold a) (Icc (foldXMinus a) (foldXPlus a)) ∧
    StrictMonoOn (hFold a) (Ico (foldXPlus a) 1) := by
  obtain ⟨hl, hm, hr, hf⟩ := fold_geometry ha
  have hpos : 0 < a := by linarith
  have cont : ContinuousOn (hFold a) (Ioo 0 1) := fun x hx =>
    (fold_deriv a hx).continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioc ..) (cont.mono (fun x hx =>
    ⟨hx.1, lt_of_le_of_lt hx.2 (hm.trans hr)⟩)) ?_,
    strictAntiOn_of_deriv_neg (convex_Icc ..) (cont.mono (fun x hx =>
    ⟨lt_of_lt_of_le hl hx.1, lt_of_le_of_lt hx.2 hr⟩)) ?_,
    strictMonoOn_of_deriv_pos (convex_Ico ..) (cont.mono (fun x hx =>
    ⟨lt_of_lt_of_le (hl.trans hm) hx.1, hx.2⟩)) ?_⟩
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(fold_deriv a ⟨hx.1, hx.2.trans (hm.trans hr)⟩).deriv, hf]
    exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hx.2))
      (sub_neg.mpr (hx.2.trans hm))) (mul_pos hx.1 (sub_pos.mpr (hx.2.trans (hm.trans hr))))
  · intro x hx
    rw [interior_Icc] at hx
    rw [(fold_deriv a ⟨hl.trans hx.1, hx.2.trans hr⟩).deriv, hf]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hpos (sub_pos.mpr hx.1))
      (sub_neg.mpr hx.2)) (mul_pos (hl.trans hx.1) (sub_pos.mpr (hx.2.trans hr)))
  · intro x hx
    rw [interior_Ico] at hx
    rw [(fold_deriv a ⟨(hl.trans hm).trans hx.1, hx.2⟩).deriv, hf]
    exact div_pos (mul_pos (mul_pos hpos (sub_pos.mpr (hm.trans hx.1))) (sub_pos.mpr hx.1))
      (mul_pos ((hl.trans hm).trans hx.1) (sub_pos.mpr hx.2))

theorem fold_limits (a : ℝ) :
    Tendsto (hFold a) (𝓝[>] 0) atBot ∧ Tendsto (hFold a) (𝓝[<] 1) atTop := by
  have he {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      hFold a x = Real.log x - Real.log (1-x) - a*x := by
    simp [hFold, Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne']
  constructor
  · have h := Real.tendsto_log_nhdsGT_zero.atBot_add
      (show Tendsto (fun x : ℝ => -Real.log (1-x)-a*x) (𝓝[>] 0) (𝓝 (-Real.log (1-0)-a*0)) from
        (show ContinuousAt (fun x : ℝ => -Real.log (1-x)-a*x) 0 by fun_prop (disch := norm_num)).continuousWithinAt)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with x hx hx'
    rw [he ⟨hx, hx'⟩]
    ring
  · have hlin : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using ((show ContinuousAt (fun x : ℝ => 1-x) 1 by fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ))))
      · filter_upwards [self_mem_nhdsWithin] with x hx using (show 0 < 1 - x from sub_pos.mpr hx)
    have h := (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hlin)).atTop_add
      (show Tendsto (fun x : ℝ => Real.log x-a*x) (𝓝[<] 1) (𝓝 (Real.log 1-a*1)) from
        (show ContinuousAt (fun x : ℝ => Real.log x-a*x) 1 by fun_prop (disch := norm_num)).continuousWithinAt)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with x hx hx'
    rw [he ⟨hx', hx⟩]
    simp [Function.comp_def]
    ring

theorem fold_three_roots {a e : ℝ} (ha : 4 < a)
    (hw : foldEtaLower a < e ∧ e < foldEtaUpper a) :
    ∃ l m r, l ∈ Ioo 0 (foldXMinus a) ∧ m ∈ Ioo (foldXMinus a) (foldXPlus a) ∧
      r ∈ Ioo (foldXPlus a) 1 ∧ hFold a l = e/2-3 ∧ hFold a m = e/2-3 ∧
      hFold a r = e/2-3 ∧ ∀ x ∈ Ioo 0 1, hFold a x = e/2-3 → x=l ∨ x=m ∨ x=r := by
  obtain ⟨hl, hm, hr, _⟩ := fold_geometry ha
  obtain ⟨ml, mm, mr⟩ := fold_branches ha
  let y := e/2-3
  have hlow : hFold a (foldXPlus a) < y := by dsimp [y]; unfold foldEtaLower at hw; linarith [hw.1]
  have hupp : y < hFold a (foldXMinus a) := by dsimp [y]; unfold foldEtaUpper at hw; linarith [hw.2]
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have lt1 : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
  obtain ⟨u, hu, hus, huy⟩ := (pos.and ((eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hl)).and ((fold_limits a).1.eventually (eventually_lt_atBot y)))).exists
  obtain ⟨v, hv, hsv, hyv⟩ := (lt1.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hr)).and ((fold_limits a).2.eventually (eventually_gt_atTop y)))).exists
  have cont {j k : ℝ} (hj : 0 < j) (hk : k < 1) : ContinuousOn (hFold a) (Icc j k) :=
    fun x hx => (fold_deriv a ⟨hj.trans_le hx.1, hx.2.trans_lt hk⟩).continuousAt.continuousWithinAt
  obtain ⟨l, hli, el⟩ := intermediate_value_Ioo hus.le (cont hu (hm.trans hr)) ⟨huy, hupp⟩
  obtain ⟨m, hmi, em⟩ := intermediate_value_Ioo' hm.le (cont hl hr) ⟨hlow, hupp⟩
  obtain ⟨r, hri, er⟩ := intermediate_value_Ioo hsv.le (cont (hl.trans hm) hv) ⟨hlow, hyv⟩
  refine ⟨l,m,r,⟨hu.trans hli.1,hli.2⟩,hmi,⟨hri.1,hri.2.trans hv⟩,el,em,er,?_⟩
  intro x hx ex
  by_cases h : x ≤ foldXMinus a
  · exact Or.inl (ml.injOn ⟨hx.1,h⟩ ⟨hu.trans hli.1,hli.2.le⟩ (ex.trans el.symm))
  by_cases h' : x ≤ foldXPlus a
  · exact Or.inr (Or.inl (mm.injOn ⟨(lt_of_not_ge h).le,h'⟩ ⟨hmi.1.le,hmi.2.le⟩ (ex.trans em.symm)))
  exact Or.inr (Or.inr (mr.injOn ⟨(lt_of_not_ge h').le,hx.2⟩ ⟨hri.1.le,hri.2.trans hv⟩ (ex.trans er.symm)))

end

/-! ## Equivalence of scalar roots and open steady states -/

section

theorem des_pos (e : ℝ) : 0 < twoIntermDesorptionFactor e := by
  unfold twoIntermDesorptionFactor
  positivity

theorem ads_factor (a e : ℝ) (z : State) :
    twoIntermAdsorptionFactor a e z =
      2 * twoIntermDesorptionFactor e * Real.exp (e/2 + a*z 0 - 3) := by
  have he : -e/2 = -(e/2) := by ring
  have ht : e/2+a*z 0-3 = e/2+(a*z 0-3) := by ring
  simp [twoIntermAdsorptionFactor, twoIntermDesorptionFactor, he, ht, Real.exp_add, Real.exp_neg]
  field_simp
  ring

theorem vf_normal (a e : ℝ) (z : State) :
    twoIntermVF a e z 0 = twoIntermDesorptionFactor e *
      (2 * vacancy z * Real.exp (e/2+a*z 0-3) - z 0) := by
  rw [vf_first, ads_factor]
  ring

theorem state_vac (x : ℝ) : vacancy (twoIntermState x) = (1-x)/2 := by
  simp [vacancy, twoIntermState, Fin.sum_univ_two]
  ring

theorem exp_root_iff (a e : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (1-x)*Real.exp (e/2+a*x-3) = x ↔ hFold a x = e/2-3 := by
  have h1 := sub_pos.mpr hx.2
  have he : (1-x)*Real.exp (e/2+a*x-3) = x ↔ Real.exp (e/2+a*x-3) = x/(1-x) := by
    rw [eq_div_iff h1.ne', mul_comm]
  rw [he, ← Real.exp_log (x := x / (1-x)) (div_pos hx.1 h1), Real.exp_injective.eq_iff]
  unfold hFold
  constructor <;> intro h <;> linarith

theorem state_iff (a e : ℝ) (z : State) :
    (ReducedOpenSimplex z ∧ twoIntermVF a e z = 0) ↔
      (z 0 ∈ Ioo (0:ℝ) 1 ∧ z = twoIntermState (z 0) ∧ hFold a (z 0) = e/2-3) := by
  have hsecond : twoIntermVF a e z 1 = 1-z 0-2*z 1 := by
    rw [vf_second]; simp [vacancy, Fin.sum_univ_two]; ring
  constructor
  · rintro ⟨ho,hf⟩
    have h1 := congrFun hf 1
    rw [hsecond] at h1
    change 1 - z 0 - 2*z 1 = 0 at h1
    have h0 : z 0 ∈ Ioo (0:ℝ) 1 := ⟨ho.1 0, by linarith [ho.1 1]⟩
    have he : z = twoIntermState (z 0) := by
      ext i; fin_cases i <;> simp [twoIntermState]
      linarith
    refine ⟨h0,he,(exp_root_iff a e h0).1 ?_⟩
    have h := congrFun hf 0
    rw [vf_normal] at h
    change _ = (0:ℝ) at h
    have h := (mul_eq_zero.mp h).resolve_left (des_pos e).ne'
    have hv : vacancy z = (1-z 0)/2 := by conv_lhs => rw [he]; exact state_vac _
    rw [hv] at h
    linarith
  · rintro ⟨h0,he,hr⟩
    have hv : vacancy z = (1-z 0)/2 := by conv_lhs => rw [he]; exact state_vac _
    have hy : z 1 = (1-z 0)/2 := congrFun he 1
    refine ⟨⟨fun i => ?_, by rw [hv]; linarith [h0.2]⟩,?_⟩
    · fin_cases i
      · exact h0.1
      · change 0 < z 1
        rw [hy]; linarith [h0.2]
    · ext i
      fin_cases i
      · change twoIntermVF a e z 0 = 0
        rw [vf_normal, hv]
        have h := (exp_root_iff a e h0).2 hr
        rw [show 2*((1-z 0)/2) = 1-z 0 by ring, h, sub_self, mul_zero]
      · change twoIntermVF a e z 1 = 0
        rw [vf_second, hv, hy, sub_self]

theorem twoInterm_steady_state_iff (a η : ℝ) (θ : Fin 2 → ℝ) :
    (ReducedOpenSimplex θ ∧ twoIntermVF a η θ = 0) ↔
      (0 < θ 0 ∧ θ 0 < 1 ∧ θ = twoIntermState (θ 0) ∧
        hFold a (θ 0) = η / 2 - 3) := by
  simpa only [Set.mem_Ioo, and_assoc] using state_iff a η θ

theorem at_root {a e x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hr : hFold a x = e/2-3) :
    ReducedOpenSimplex (twoIntermState x) ∧ twoIntermVF a e (twoIntermState x) = 0 :=
  (state_iff ..).2 ⟨hx,rfl,hr⟩

theorem exactly_three {a e : ℝ} (ha : 4 < a)
    (hw : foldEtaLower a < e ∧ e < foldEtaUpper a) :
    ∃ l m r, l ∈ Ioo 0 (foldXMinus a) ∧ m ∈ Ioo (foldXMinus a) (foldXPlus a) ∧
      r ∈ Ioo (foldXPlus a) 1 ∧
      HasExactlyThreeOpenSteadyStates a e (twoIntermState l) (twoIntermState m) (twoIntermState r) := by
  obtain ⟨hl,hm,hr,_⟩ := fold_geometry ha
  obtain ⟨l,m,r,hl',hm',hr',el,em,er,ex⟩ := fold_three_roots ha hw
  have hL := at_root ⟨hl'.1,hl'.2.trans (hm.trans hr)⟩ el
  have hM := at_root ⟨hl.trans hm'.1,hm'.2.trans hr⟩ em
  have hR := at_root ⟨(hl.trans hm).trans hr'.1,hr'.2⟩ er
  have ne {u v : ℝ} (h : u < v) : twoIntermState u ≠ twoIntermState v :=
    fun he => h.ne (congrFun he 0)
  refine ⟨l,m,r,hl',hm',hr',ne (hl'.2.trans hm'.1),ne (hm'.2.trans hr'.1),
    ne (hl'.2.trans (hm.trans hr'.1)),hL.1,hL.2,hM.1,hM.2,hR.1,hR.2,?_⟩
  intro z hz hzero
  obtain ⟨hx,he,hroot⟩ := (state_iff _ _ _).1 ⟨hz,hzero⟩
  rcases ex _ hx hroot with h|h|h
  · exact Or.inl (he.trans (congrArg twoIntermState h))
  · exact Or.inr (Or.inl (he.trans (congrArg twoIntermState h)))
  · exact Or.inr (Or.inr (he.trans (congrArg twoIntermState h)))

end

/-! ## Two-dimensional node, saddle, and fold conditions -/

section

def centerVec : State := ![1,-(1/2:ℝ)]
def expo (a e x : ℝ) := Real.exp (e/2+a*x-3)
def alongSlope (a e x : ℝ) : State :=
  ![twoIntermDesorptionFactor e * (((1-x)*a-1)*expo a e x-1),0]

theorem vf_state0 (a e x : ℝ) : twoIntermVF a e (twoIntermState x) 0 =
    twoIntermDesorptionFactor e * ((1-x)*expo a e x-x) := by
  rw [vf_normal, state_vac]
  change _ * (2 * ((1-x)/2) * _ - x) = _
  rw [show 2*((1-x)/2) = 1-x by ring]
  rfl

theorem vf_state1 (a e x : ℝ) : twoIntermVF a e (twoIntermState x) 1 = 0 := by
  rw [vf_second, state_vac]
  exact sub_self _

theorem along_center (a e x t : ℝ) :
    HasDerivAt (fun u : ℝ => twoIntermVF a e (twoIntermState x + u • centerVec))
      (alongSlope a e (x+t)) t := by
  have he u : twoIntermState x + u • centerVec = twoIntermState (x+u) := by
    ext i; fin_cases i <;> simp [twoIntermState,centerVec]
    ring
  have ht := (hasDerivAt_id t).const_add x
  have hE := ((((ht.const_mul a).const_add (e/2)).sub_const 3).exp)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun u => twoIntermVF a e (twoIntermState x + u • centerVec) 0) _ t
    simp only [he, vf_state0]
    convert ((((ht.const_sub 1).mul hE).sub ht).const_mul (twoIntermDesorptionFactor e)) using 1 <;>
      first | rfl | (simp [alongSlope,expo]; ring_nf; simp)
  · change HasDerivAt (fun u => twoIntermVF a e (twoIntermState x + u • centerVec) 1) 0 t
    simp only [he, vf_state1]
    exact hasDerivAt_const _ _

theorem quadratic_center (a e x : ℝ) :
    deriv (fun t : ℝ => deriv (fun u : ℝ => twoIntermVF a e (twoIntermState x + u • centerVec)) t) 0 =
      ![twoIntermDesorptionFactor e * a * ((1-x)*a-2) * expo a e x,0] := by
  simp only [(along_center a e x _).deriv]
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have ht := (hasDerivAt_id (0:ℝ)).const_add x
    have hE := ((((ht.const_mul a).const_add (e/2)).sub_const 3).exp)
    have hC := (((ht.const_sub 1).mul_const a).sub_const 1)
    convert (((hC.mul hE).sub_const 1).const_mul (twoIntermDesorptionFactor e)) using 1 <;>
      first | rfl | (simp [expo]; ring)
  · exact hasDerivAt_const _ _

theorem param_fold {a e x : ℝ} (hroot : (1-x)*expo a e x=x) :
    deriv (fun u => twoIntermVF a u (twoIntermState x)) e =
    ![twoIntermDesorptionFactor e * x / 2,0] := by
  have hE := (((((hasDerivAt_id e).div_const 2).add_const (a*x)).sub_const 3).exp)
  have hD := ((((hasDerivAt_id e).neg.div_const 2).exp.const_mul (1/4:ℝ)).add_const (3/4:ℝ))
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun u => twoIntermVF a u (twoIntermState x) 0) _ e
    simp only [vf_state0]
    convert hD.mul ((hE.const_mul (1-x)).sub_const x) using 1
    · rfl
    dsimp [expo] at hroot
    simp [twoIntermDesorptionFactor, hroot]
    linear_combination (-(1/4 * Real.exp (-e/2)+3/4)/2) * hroot
  · change HasDerivAt (fun u => twoIntermVF a u (twoIntermState x) 1) 0 e
    simp only [vf_state1]
    exact hasDerivAt_const _ _

theorem det_formula {a e x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hr : hFold a x=e/2-3) :
    (twoIntermJac a e (twoIntermState x)).det =
      twoIntermAdsorptionFactor a e (twoIntermState x) * (1-a*x*(1-x)) / x := by
  have h := congrFun (at_root hx hr).2 0
  rw [vf_first, state_vac] at h
  change (1-x)/2*_ - x*_ = 0 at h
  simp [twoIntermJac, Matrix.det_fin_two, state_vac]
  field_simp [hx.1.ne']
  nlinarith

theorem fold_node {a e x : ℝ} (hdet : 0 < (twoIntermJac a e (twoIntermState x)).det) :
    IsStableNode (twoIntermJac a e (twoIntermState x)) := by
  let A := twoIntermAdsorptionFactor a e (twoIntermState x)
  have hp : 0 < A := by dsimp [A,twoIntermAdsorptionFactor]; positivity
  let u := A*(a*vacancy (twoIntermState x)-1)-twoIntermDesorptionFactor e
  change 0 < (!![u,-A; -1,-2] : Matrix (Fin 2) (Fin 2) ℝ).det at hdet
  simp [Matrix.det_fin_two] at hdet
  change IsStableNode (!![u,-A; -1,-2])
  simp [IsStableNode, Matrix.det_fin_two, Matrix.trace_fin_two]
  exact ⟨by linarith, by linarith, by nlinarith [sq_nonneg (u+2)]⟩

theorem nondegenerate_at {a e x : ℝ} (ha : 4<a) (hx : x ∈ Ioo (0:ℝ) 1)
    (hr : hFold a x=e/2-3) (hf : 1-a*x*(1-x)=0) :
    IsNondegenerateSaddleNode a e (twoIntermState x) := by
  obtain ⟨ho,hzero⟩ := at_root hx hr
  have hd := det_formula hx hr
  rw [hf, mul_zero, zero_div] at hd
  let A := twoIntermAdsorptionFactor a e (twoIntermState x)
  have hA : 0 < A := by dsimp [A,twoIntermAdsorptionFactor]; positivity
  have hJ : twoIntermJac a e (twoIntermState x) = !![-A/2,-A;-1,-2] := by
    simp [twoIntermJac,Matrix.det_fin_two] at hd
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoIntermJac,A]
    linarith
  let c := 1+A/4
  have hc : 0 < c := by dsimp [c]; linarith
  let p : State := ![1/c,-A/(2*c)]
  have hpn : p ≠ 0 := fun h => (one_div_ne_zero hc.ne') (congrFun h 0)
  have hqn : centerVec ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have he := (exp_root_iff a e hx).2 hr
  have hnf : (1-x)*a-2 ≠ 0 := by
    intro h
    have hhalf : x = 1/2 := by nlinarith [congrArg (x*·) h]
    rw [hhalf] at hf
    linarith
  refine ⟨ho,hzero,?_,?_,p,centerVec,hpn,hqn,?_,?_,?_,?_,?_⟩
  · rw [hJ]; simp [Matrix.det_fin_two]
  · rw [hJ]; simp [Matrix.trace_fin_two]; linarith
  · simp [dotProduct, Fin.sum_univ_two, p, centerVec]; field_simp [hc.ne']; dsimp [c]; ring
  · rw [hJ]; ext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,centerVec]
    ring
  · rw [hJ]; ext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,p] <;>
      field_simp [hc.ne'] <;> ring
  · rw [param_fold he]; simp [p,dotProduct,Fin.sum_univ_two]
    simp_all [(des_pos e).ne', hx.1.ne', hc.ne']
  · rw [quadratic_center]; simp [p,dotProduct,Fin.sum_univ_two]
    exact ⟨hc.ne', ⟨⟨(des_pos e).ne', (show 0 < a by linarith).ne'⟩, hnf⟩, Real.exp_ne_zero _⟩

end

/-! ## Stability inside the window and both saddle-node endpoints -/

section

theorem twoInterm_tristable_window_of_gt_four {a : ℝ} (ha : 4 < a) :
    (∀ e : ℝ, foldEtaLower a < e ∧ e < foldEtaUpper a →
      ∃ l m r, HasExactlyThreeOpenSteadyStates a e l m r ∧ l 0 < m 0 ∧ m 0 < r 0 ∧
        IsStableNode (twoIntermJac a e l) ∧ (twoIntermJac a e m).det < 0 ∧
        IsStableNode (twoIntermJac a e r)) ∧
    foldEtaLower a < foldEtaUpper a ∧
    IsNondegenerateSaddleNode a (foldEtaLower a) (twoIntermState (foldXPlus a)) ∧
    IsNondegenerateSaddleNode a (foldEtaUpper a) (twoIntermState (foldXMinus a)) := by
  obtain ⟨hl,hm,hr,hfac⟩ := fold_geometry ha
  obtain ⟨_,mm,_⟩ := fold_branches ha
  have horder := mm (left_mem_Icc.mpr hm.le) (right_mem_Icc.mpr hm.le) hm
  have hpos : 0 < a := by linarith
  refine ⟨?_,by dsimp [foldEtaLower,foldEtaUpper]; linarith,?_,?_⟩
  · intro e hw
    obtain ⟨l,m,r,hL,hM,hR,h3⟩ := exactly_three ha hw
    have hcopy := h3
    obtain ⟨_,_,_,hoL,hvL,hoM,hvM,hoR,hvR,_⟩ := hcopy
    have hroot {x : ℝ} (ho : ReducedOpenSimplex (twoIntermState x))
        (hv : twoIntermVF a e (twoIntermState x) = 0) :
        (twoIntermJac a e (twoIntermState x)).det =
          twoIntermAdsorptionFactor a e (twoIntermState x)*(a*(x-foldXMinus a)*(x-foldXPlus a))/x := by
      obtain ⟨hx,_,he⟩ := (state_iff _ _ _).1 ⟨ho,hv⟩
      rw [det_formula (x := x) hx he,hfac]
    have hA (x : ℝ) : 0 < twoIntermAdsorptionFactor a e (twoIntermState x) := by
      unfold twoIntermAdsorptionFactor; positivity
    refine ⟨twoIntermState l,twoIntermState m,twoIntermState r,h3,hL.2.trans hM.1,hM.2.trans hR.1,fold_node ?_,?_,fold_node ?_⟩
    · rw [hroot hoL hvL]
      exact div_pos (mul_pos (hA _) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hL.2))
        (sub_neg.mpr (hL.2.trans hm)))) hL.1
    · rw [hroot hoM hvM]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hA _) (mul_neg_of_pos_of_neg
        (mul_pos hpos (sub_pos.mpr hM.1)) (sub_neg.mpr hM.2))) (hl.trans hM.1)
    · rw [hroot hoR hvR]
      exact div_pos (mul_pos (hA _) (mul_pos (mul_pos hpos (sub_pos.mpr (hm.trans hR.1))) (sub_pos.mpr hR.1)))
        ((hl.trans hm).trans hR.1)
  · apply nondegenerate_at ha ⟨hl.trans hm,hr⟩
    · unfold foldEtaLower; ring
    · rw [hfac]; ring
  · apply nondegenerate_at ha ⟨hl,hm.trans hr⟩
    · unfold foldEtaUpper; ring
    · rw [hfac]; ring

end

end
end Papers.FrumkinMultistationarity.Bifurcation
