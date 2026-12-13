import Papers.NonIdealCRNT.GeneralizedLyapunov

namespace Papers.NonIdealCRNT.Uniqueness

open ChemPaperLib.Kinetics GeneralizedLyapunov
open scoped BigOperators Matrix

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

private theorem logTerm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < Real.log (a / b) * (a - b) := by
  rw [Real.log_div ha.ne' hb.ne']
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.strictMonoOn_log ha hb h)) (sub_neg.mpr h)
  · exact mul_pos (sub_pos.mpr (Real.strictMonoOn_log hb ha h)) (sub_pos.mpr h)

theorem nonIdealComplexBalanced_unique_pos (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {k : Rates R} {c x : S → ℝ} (hk : PosRates k) (_hG : Gᵀ = G)
    (hpsd : ∀ v, 0 ≤ interQuad G v) (hc : IsPos c) (hcb : IsNonIdealComplexBalanced N G k c)
    (hx : IsPos x) (hxcb : IsNonIdealComplexBalanced N G k x)
    (hclass : x - c ∈ N.stoichSubspace) : x = c := by
  have stationary : nonIdealVF N G k x = 0 := by simp [nonIdealVF, hxcb.2]
  have edges := (dissipation_eq_zero_iff N G hk hc hcb hx).mp (by
    rw [← entropy_identity N G hcb hx]
    simp [stationary])
  let μ := fun i => Real.log (x i / c i) + (G *ᵥ (x - c)) i
  let L := ReactionNetwork.columnMap μ
  have eval (w : S → ℝ) : L w = ∑ i, w i * μ i := rfl
  have orth : N.stoichSubspace ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change L (N.rxnVec r) = 0
    have hr := congrArg Real.log (edges r)
    simp only [log_activityRatio_eq N G hc hx] at hr
    simpa only [eval, ReactionNetwork.rxnVec, sub_mul, Finset.sum_sub_distrib, μ,
      sub_eq_zero] using! hr
  have hz := LinearMap.mem_ker.mp (orth hclass)
  rw [eval] at hz
  simp only [μ, mul_add, Finset.sum_add_distrib] at hz
  have hquad := hpsd (x - c)
  unfold interQuad dotProduct at hquad
  have hn (i : S) : 0 ≤ (x - c) i * Real.log (x i / c i) := by
    change 0 ≤ (x i - c i) * _
    by_cases he : x i = c i
    · simp [he]
    · simpa only [mul_comm] using (logTerm_pos (hx i) (hc i) he).le
  have hzlog : (∑ i, (x - c) i * Real.log (x i / c i)) = 0 :=
    le_antisymm (by linarith only [hz, hquad]) (Finset.sum_nonneg (fun i _ => hn i))
  funext i
  by_contra he
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hzlog i (Finset.mem_univ i)
  exact (logTerm_pos (hx i) (hc i) he).ne' (by simpa only [mul_comm, Pi.sub_apply] using hi)

/-- At unit concentration the exchange network has activity exp(1) at both
complexes under the nonzero identity interaction. -/
theorem nonIdealBalanced_witness_identity :
    let G := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : Fin 2 → ℝ := fun _ => 1
    let k : Rates (Fin 2) := fun _ => 1
    G ≠ 0 ∧ Gᵀ = G ∧ (∀ v, 0 ≤ interQuad G v) ∧ PosRates k ∧ IsPos x ∧
      (∀ j, nonIdealActivity exchangeNetwork G x j = Real.exp 1) ∧
      IsNonIdealComplexBalanced exchangeNetwork G k x := by
  dsimp only
  have act (j : Fin 2) :
      nonIdealActivity exchangeNetwork 1 (fun _ => 1) j = Real.exp 1 := by
    fin_cases j <;> simp [nonIdealActivity, monomial, exchangeNetwork, Fin.sum_univ_two]
  refine ⟨one_ne_zero, Matrix.transpose_one, fun v => ?_, fun _ => zero_lt_one,
    fun _ => zero_lt_one, act, fun _ => zero_lt_one, ?_⟩
  · simp only [interQuad, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  · funext j
    rw [laplacian_eq_inflow_sub_outflow]
    simp only [act, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [exchangeNetwork]

end
end Papers.NonIdealCRNT.Uniqueness
