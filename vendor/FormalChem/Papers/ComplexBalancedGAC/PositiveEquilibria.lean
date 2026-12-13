import Papers.ComplexBalancedGAC.EntropyDissipation

namespace Papers.ComplexBalancedGAC.Core

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

omit [Fintype C] [DecidableEq R] in
private theorem factor_fiber (f : R → C) (j : C) (u v : R → ℝ) (b : ℝ)
    (h : ∀ r, f r = j → u r = b * v r) :
    (∑ r with f r = j, u r) = b * ∑ r with f r = j, v r := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r hr => h r (Finset.mem_filter.mp hr).2)

theorem balanced_of_edges {k : Rates R} {c x : S → ℝ}
    (hc : N.IsComplexBalanced k c) (hx : IsPos x)
    (he : ∀ r, activity N c x (N.source r) = activity N c x (N.target r)) :
    N.IsComplexBalanced k x := by
  refine ⟨hx, funext (fun j => ?_)⟩
  rw [laplacian_apply]
  change BalancedFlux.div N.source N.target (flux N k x) j = 0
  have hin := factor_fiber N.target j (flux N k x) (flux N k c) (activity N c x j)
    (fun r hr => by rw [flux_scale N k hc.1 x r, he r, hr, mul_comm])
  have hout := factor_fiber N.source j (flux N k x) (flux N k c) (activity N c x j)
    (fun r hr => by rw [flux_scale N k hc.1 x r, hr, mul_comm])
  rw [BalancedFlux.div, hin, hout, ← mul_sub, ← BalancedFlux.div, balance_div N hc, mul_zero]

theorem zero_of_stationary {k : Rates R} {c x : S → ℝ}
    (hc : N.IsComplexBalanced k c) (hx : IsPos x) (h : N.massActionVF k x = 0) :
    dissipation N k c x = 0 := by
  have hid := entropy_identity N hc hx
  simpa [h] using hid

theorem zero_iff_balanced {k : Rates R} {c x : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) (hx : IsPos x) :
    dissipation N k c x = 0 ↔ N.IsComplexBalanced k x :=
  ⟨fun h => balanced_of_edges N hc hx ((zero_iff_edges N hk hc.1 hx).mp h),
   fun h => zero_of_stationary N hc hx (ReactionNetwork.IsComplexBalanced.isPosEquilibrium N h).2⟩

theorem balanced_iff_stationary {k : Rates R} {c x : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) (hx : IsPos x) :
    N.IsComplexBalanced k x ↔ N.massActionVF k x = 0 :=
  ⟨fun h => (ReactionNetwork.IsComplexBalanced.isPosEquilibrium N h).2,
   fun h => (zero_iff_balanced N hk hc hx).mp (zero_of_stationary N hc hx h)⟩

private theorem log_product_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < (Real.log a - Real.log b) * (a - b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.strictMonoOn_log ha hb h)) (sub_neg.mpr h)
  · exact mul_pos (sub_pos.mpr (Real.strictMonoOn_log hb ha h)) (sub_pos.mpr h)

theorem unique_in_class {k : Rates R} {x₀ y z : S → ℝ} (hk : PosRates k)
    (hy : N.IsComplexBalanced k y) (hz : N.IsComplexBalanced k z)
    (hy₀ : N.PosCompatClass x₀ y) (hz₀ : N.PosCompatClass x₀ z) : y = z := by
  have hmem : y - z ∈ N.stoichSubspace := by
    simpa only [sub_sub_sub_cancel_right] using N.stoichSubspace.sub_mem hy₀.2 hz₀.2
  have hd := (zero_iff_balanced N hk hz hy.1).mpr hy
  have he := (zero_iff_edges N hk hz.1 hy.1).mp hd
  have h := (edges_iff_annihilates N hz.1 hy.1).mp he (y - z) hmem
  simp only [Pi.sub_apply, Real.log_div (hy.1 _).ne' (hz.1 _).ne'] at h
  have hn (i : S) : 0 ≤ (Real.log (y i) - Real.log (z i)) * (y i - z i) := by
    by_cases hi : y i = z i
    · simp [hi]
    · exact (log_product_pos (hy.1 i) (hz.1 i) hi).le
  funext i
  by_contra hne
  exact (log_product_pos (hy.1 i) (hz.1 i) hne).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp h i (Finset.mem_univ i))

end
end Papers.ComplexBalancedGAC.Core
