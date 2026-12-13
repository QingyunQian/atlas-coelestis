import Papers.FrumkinMultistationarity.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace Papers.FrumkinMultistationarity.WitnessA6Eta0

open ChemPaperLib.SurfaceAndCatalysis Set Matrix
open scoped BigOperators Topology Matrix
noncomputable section

private def q (x : ℝ) : ℝ := (1 - x) * Real.exp (6 * x - 3) - x

private theorem q_continuous : Continuous q := by
  unfold q
  fun_prop

private theorem exists_zero_Ioo
    {f : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r)
    (hf : Continuous f)
    (hl : 0 < f l)
    (hr : f r < 0) :
    ∃ x ∈ Set.Ioo l r, f x = 0 := by
  obtain ⟨x, hx, hzero⟩ :=
    intermediate_value_Icc'
      hlr.le hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f r) (f l) from ⟨hr.le, hl.le⟩)

  have hlx : l < x := by
    by_contra h
    have hxl : x ≤ l := le_of_not_gt h
    have heq : x = l := le_antisymm hxl hx.1
    subst x
    linarith

  have hxr : x < r := by
    by_contra h
    have hrx : r ≤ x := le_of_not_gt h
    have heq : x = r := le_antisymm hx.2 hrx
    subst x
    linarith

  exact ⟨x, ⟨hlx, hxr⟩, hzero⟩

private theorem exp_lower64 (z : ℝ) (hz : -64 ≤ z) :
    (1 + z / 64) ^ 64 ≤ Real.exp z := by
  have hbound :=
    Real.one_sub_div_pow_le_exp_neg
      (n := 64) (t := -z) (by norm_num; linarith)
  simpa only [Nat.cast_ofNat, neg_div, sub_neg_eq_add, neg_neg] using hbound

section
set_option maxRecDepth 2048

private theorem exp_upper64 (z : ℝ) (hz : z < 64) :
    Real.exp z ≤ ((1 - z / 64) ^ 64)⁻¹ := by
  have hbase : 0 < 1 - z / 64 := by linarith
  have hp : 0 < (1 - z / 64) ^ 64 := pow_pos hbase 64
  have hbound :=
    Real.one_sub_div_pow_le_exp_neg
      (n := 64) (t := z) (by norm_num; linarith)
  have hbound' :
      (1 - z / 64) ^ 64 ≤ (Real.exp z)⁻¹ := by
    simpa only [Nat.cast_ofNat, Real.exp_neg] using hbound
  simpa only [one_div, inv_inv] using
    (one_div_le_one_div_of_le hp hbound')

set_option maxHeartbeats 2000000 in
private theorem left_endpoint_positive :
    0 < q (1 / 16) := by
  have hnum :
      (1 / 15 : ℝ) < (1 + (-(21 / 8 : ℝ)) / 64) ^ 64 := by
    norm_num
  have he :
      (1 / 15 : ℝ) < Real.exp (-(21 / 8 : ℝ)) :=
    lt_of_lt_of_le hnum
      (exp_lower64 (-(21 / 8 : ℝ)) (by norm_num))
  norm_num [q]
  nlinarith [he]

set_option maxHeartbeats 2000000 in
private theorem left_endpoint_negative :
    q (1 / 12) < 0 := by
  have hnum :
      (((1 - (-(5 / 2 : ℝ)) / 64) ^ 64)⁻¹) <
        (1 / 11 : ℝ) := by
    norm_num
  have he :
      Real.exp (-(5 / 2 : ℝ)) < (1 / 11 : ℝ) :=
    lt_of_le_of_lt
      (exp_upper64 (-(5 / 2 : ℝ)) (by norm_num))
      hnum
  norm_num [q]
  nlinarith [he]

set_option maxHeartbeats 2000000 in
private theorem right_endpoint_positive :
    0 < q (11 / 12) := by
  have hnum :
      (11 : ℝ) < (1 + (5 / 2 : ℝ) / 64) ^ 64 := by
    norm_num
  have he :
      (11 : ℝ) < Real.exp (5 / 2 : ℝ) :=
    lt_of_lt_of_le hnum
      (exp_lower64 (5 / 2 : ℝ) (by norm_num))
  norm_num [q]
  nlinarith [he]

set_option maxHeartbeats 2000000 in
private theorem right_endpoint_negative :
    q (15 / 16) < 0 := by
  have hnum :
      (((1 - (21 / 8 : ℝ) / 64) ^ 64)⁻¹) < (15 : ℝ) := by
    norm_num
  have he :
      Real.exp (21 / 8 : ℝ) < (15 : ℝ) :=
    lt_of_le_of_lt
      (exp_upper64 (21 / 8 : ℝ) (by norm_num))
      hnum
  norm_num [q]
  nlinarith [he]


end

private def q₁ (x : ℝ) : ℝ := (5 - 6 * x) * Real.exp (6 * x - 3) - 1
private def q₂ (x : ℝ) : ℝ := (24 - 36 * x) * Real.exp (6 * x - 3)

private theorem q_deriv (x : ℝ) : HasDerivAt q (q₁ x) x := by
  unfold q
  have he := (((hasDerivAt_id x).const_mul 6).sub_const 3).exp
  convert (((hasDerivAt_id x).const_sub 1).mul he).sub (hasDerivAt_id x) using 1 <;>
    first | rfl | (dsimp [q₁]; ring)

private theorem q₁_deriv (x : ℝ) : HasDerivAt q₁ (q₂ x) x := by
  unfold q₁
  have he := (((hasDerivAt_id x).const_mul 6).sub_const 3).exp
  convert (((((hasDerivAt_id x).const_mul 6).const_sub 5).mul he).sub_const 1) using 1 <;>
    first | rfl | (dsimp [q₂]; ring)

private theorem q₂_zero {x : ℝ} (hx : q₂ x = 0) : x = 2 / 3 := by
  have := (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)
  linarith

private theorem no_four_roots {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) (hd : q d = 0) : False := by
  obtain ⟨u, hu, hqu⟩ := exists_hasDerivAt_eq_zero hab q_continuous.continuousOn
    (ha.trans hb.symm) (fun x _ => q_deriv x)
  obtain ⟨v, hv, hqv⟩ := exists_hasDerivAt_eq_zero hbc q_continuous.continuousOn
    (hb.trans hc.symm) (fun x _ => q_deriv x)
  obtain ⟨w, hw, hqw⟩ := exists_hasDerivAt_eq_zero hcd q_continuous.continuousOn
    (hc.trans hd.symm) (fun x _ => q_deriv x)
  have hcont : Continuous q₁ := by unfold q₁; fun_prop
  obtain ⟨r, hr, hqr⟩ := exists_hasDerivAt_eq_zero (hu.2.trans hv.1) hcont.continuousOn
    (hqu.trans hqv.symm) (fun x _ => q₁_deriv x)
  obtain ⟨s, hs, hqs⟩ := exists_hasDerivAt_eq_zero (hv.2.trans hw.1) hcont.continuousOn
    (hqv.trans hqw.symm) (fun x _ => q₁_deriv x)
  have := q₂_zero hqr
  have := q₂_zero hqs
  linarith [hr.2, hs.1]

private theorem roots_exhaust {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) (hx : q x = 0) :
    x = a ∨ x = b ∨ x = c := by
  by_contra hn
  push Not at hn
  rcases lt_or_gt_of_ne hn.1 with hxa | hax
  · exact no_four_roots hxa hab hbc hx ha hb hc
  rcases lt_or_gt_of_ne hn.2.1 with hxb | hbx
  · exact no_four_roots hax hxb hbc ha hx hb hc
  rcases lt_or_gt_of_ne hn.2.2 with hxc | hcx
  · exact no_four_roots hab hbx hxc ha hb hx hc
  · exact no_four_roots hab hbc hcx ha hb hc hx

private theorem vacancy_state (x : ℝ) : vacancy (twoIntermState x) = (1 - x) / 2 := by
  simp [vacancy, twoIntermState, Fin.sum_univ_two]
  ring

private theorem state_open {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ReducedOpenSimplex (twoIntermState x) := by
  constructor
  · intro i
    fin_cases i <;> simp [twoIntermState] <;> linarith
  · rw [vacancy_state]
    linarith

private theorem state_vf (x : ℝ) : twoIntermVF 6 0 (twoIntermState x) = ![q x, 0] := by
  ext i
  fin_cases i <;>
    simp [twoIntermVF, twoIntermFlux, twoIntermForward, twoIntermReverse,
      vacancy, Fin.sum_univ_two, twoIntermState, q] <;> ring

private theorem state_steady {x : ℝ} (hx : q x = 0) :
    twoIntermVF 6 0 (twoIntermState x) = 0 := by
  rw [state_vf, hx]
  ext i
  fin_cases i <;> simp

private theorem steady_state {θ : Fin 2 → ℝ} (hθ : twoIntermVF 6 0 θ = 0) :
    θ = twoIntermState (θ 0) ∧ q (θ 0) = 0 := by
  have hy := congrFun hθ 1
  simp [twoIntermVF, twoIntermFlux, twoIntermForward, twoIntermReverse,
    vacancy, Fin.sum_univ_two] at hy
  have hs : θ = twoIntermState (θ 0) := by
    ext i
    fin_cases i <;> simp [twoIntermState]
    linarith
  refine ⟨hs, ?_⟩
  rw [hs, state_vf] at hθ
  exact congrFun hθ 0

private theorem current_at_root {x : ℝ} (hx : q x = 0) :
    twoIntermCurrent 6 0 (twoIntermState x) = x / 2 := by
  dsimp [q] at hx
  simp [twoIntermCurrent, twoIntermFlux, twoIntermForward, twoIntermReverse,
    vacancy, Fin.sum_univ_two, twoIntermState]
  nlinarith

private theorem invariants_at_root {x : ℝ} (hx : q x = 0) :
    Matrix.trace (twoIntermJac 6 0 (twoIntermState x)) =
      6 * x - 2 * Real.exp (6 * x - 3) - 3 ∧
    Matrix.det (twoIntermJac 6 0 (twoIntermState x)) =
      2 + 2 * Real.exp (6 * x - 3) - 12 * x := by
  dsimp [q] at hx
  constructor <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, twoIntermJac,
      twoIntermAdsorptionFactor, twoIntermDesorptionFactor, vacancy, Fin.sum_univ_two, twoIntermState] <;>
    nlinarith

private theorem discriminant_pos {x : ℝ} (hx : q x = 0) :
    0 < (Matrix.trace (twoIntermJac 6 0 (twoIntermState x))) ^ 2 -
      4 * Matrix.det (twoIntermJac 6 0 (twoIntermState x)) := by
  obtain ⟨ht, hd⟩ := invariants_at_root hx
  rw [ht, hd]
  nlinarith [sq_nonneg (6 * x - 2 * Real.exp (6 * x - 3) + 1),
    Real.exp_pos (6 * x - 3)]

private theorem left_node {x : ℝ} (hx : x ∈ Ioo (1 / 16 : ℝ) (1 / 12))
    (hq : q x = 0) : IsStableNode (twoIntermJac 6 0 (twoIntermState x)) := by
  obtain ⟨ht, hd⟩ := invariants_at_root hq
  have he := Real.exp_pos (6 * x - 3)
  refine ⟨?_, ?_, discriminant_pos hq⟩
  · rw [ht]; linarith [hx.2]
  · rw [hd]; linarith [hx.2]

private theorem right_node {x : ℝ} (hx : x ∈ Ioo (11 / 12 : ℝ) (15 / 16))
    (hq : q x = 0) : IsStableNode (twoIntermJac 6 0 (twoIntermState x)) := by
  obtain ⟨ht, hd⟩ := invariants_at_root hq
  have hroot : (1 - x) * Real.exp (6 * x - 3) = x := sub_eq_zero.mp hq
  have he : 11 < Real.exp (6 * x - 3) := by
    by_contra h
    have hnonneg : 0 ≤ (1 - x) * (11 - Real.exp (6 * x - 3)) :=
      mul_nonneg (by linarith [hx.2]) (by linarith)
    nlinarith [hx.1]
  refine ⟨?_, ?_, discriminant_pos hq⟩
  · rw [ht]; linarith [hx.2]
  · rw [hd]; linarith [hx.2]

theorem twoInterm_witness_a6_eta0 :
    ∃ θ₁ θ₂ θ₃ : Fin 2 → ℝ,
      HasExactlyThreeOpenSteadyStates 6 0 θ₁ θ₂ θ₃ ∧
      θ₂ = ![(1 / 2 : ℝ), 1 / 4] ∧
      Matrix.trace (twoIntermJac 6 0 θ₂) = -2 ∧
      Matrix.det (twoIntermJac 6 0 θ₂) = -2 ∧
      (1 / 16 : ℝ) < θ₁ 0 ∧ θ₁ 0 < 1 / 12 ∧
      IsStableNode (twoIntermJac 6 0 θ₁) ∧
      (1 / 32 : ℝ) < twoIntermCurrent 6 0 θ₁ ∧ twoIntermCurrent 6 0 θ₁ < 1 / 24 ∧
      (11 / 12 : ℝ) < θ₃ 0 ∧ θ₃ 0 < 15 / 16 ∧
      IsStableNode (twoIntermJac 6 0 θ₃) ∧
      (11 / 24 : ℝ) < twoIntermCurrent 6 0 θ₃ ∧ twoIntermCurrent 6 0 θ₃ < 15 / 32 := by
  obtain ⟨x₁, hx₁, hq₁⟩ := exists_zero_Ioo
    (by norm_num : (1 / 16 : ℝ) < 1 / 12) q_continuous
    left_endpoint_positive left_endpoint_negative
  obtain ⟨x₃, hx₃, hq₃⟩ := exists_zero_Ioo
    (by norm_num : (11 / 12 : ℝ) < 15 / 16) q_continuous
    right_endpoint_positive right_endpoint_negative
  have hqm : q (1 / 2) = 0 := by norm_num [q]
  have h12 : x₁ < 1 / 2 := by linarith [hx₁.2]
  have h23 : 1 / 2 < x₃ := by linarith [hx₃.1]
  have hinj : Function.Injective twoIntermState := by
    intro x y h
    exact congrFun h 0
  have hm : twoIntermState (1 / 2) = ![(1 / 2 : ℝ), 1 / 4] := by
    norm_num [twoIntermState]
  refine ⟨twoIntermState x₁, twoIntermState (1 / 2), twoIntermState x₃, ?_, hm, ?_⟩
  · refine ⟨fun h => h12.ne (hinj h), fun h => h23.ne (hinj h),
      fun h => (h12.trans h23).ne (hinj h),
      state_open (by linarith [hx₁.1]) (by linarith [hx₁.2]), state_steady hq₁,
      state_open (by norm_num) (by norm_num), state_steady hqm,
      state_open (by linarith [hx₃.1]) (by linarith [hx₃.2]), state_steady hq₃, ?_⟩
    intro θ _ hθ
    obtain ⟨hs, hq⟩ := steady_state hθ
    rcases roots_exhaust h12 h23 hq₁ hqm hq₃ hq with h | h | h
    · exact Or.inl (hs.trans (congrArg twoIntermState h))
    · exact Or.inr (Or.inl (hs.trans (congrArg twoIntermState h)))
    · exact Or.inr (Or.inr (hs.trans (congrArg twoIntermState h)))
  · refine ⟨?_, ?_, hx₁.1, hx₁.2, left_node hx₁ hq₁, ?_, ?_,
      hx₃.1, hx₃.2, right_node hx₃ hq₃, ?_, ?_⟩
    · norm_num [Matrix.trace_fin_two, twoIntermJac, twoIntermAdsorptionFactor,
        twoIntermDesorptionFactor, vacancy, Fin.sum_univ_two, twoIntermState]
    · norm_num [Matrix.det_fin_two, twoIntermJac, twoIntermAdsorptionFactor,
        twoIntermDesorptionFactor, vacancy, Fin.sum_univ_two, twoIntermState]
    · rw [current_at_root hq₁]; linarith [hx₁.1]
    · rw [current_at_root hq₁]; linarith [hx₁.2]
    · rw [current_at_root hq₃]; linarith [hx₃.1]
    · rw [current_at_root hq₃]; linarith [hx₃.2]

end
end Papers.FrumkinMultistationarity.WitnessA6Eta0
