import Conjectures.ZZUnimodality.Catacondensed.LowRanks

namespace ZZCatacondensedUnimod
open ZZUnimodalityProof

private def rationalBands : List (ℚ × ℚ × ℚ) :=
  [(1,9/5,18/25),(9/5,2,3/5),(2,43/20,13/25),(43/20,23/10,23/50),
   (23/10,49/20,12/25),(49/20,13/5,7/16),(13/5,10/3,3/7)]

private def fits (b : RankBox) := rationalBands.any (fun (l,h,A) =>
  decide (l ≤ b.lo ∧ b.hi ≤ h ∧ A = b.A))

private theorem fits_all {k : ℕ} (hk : k ∈ [1,2,3]) : ∀ b ∈ rankBoxes k, fits b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl <;> decide +kernel

theorem box_band {k : ℕ} (hk : k ∈ [1,2,3]) {b : RankBox} (hb : b ∈ rankBoxes k)
    {t : ℝ} (hl : (b.lo:ℝ) ≤ t) (hr : t ≤ b.hi) : band t b.A := by
  obtain ⟨⟨l,h,A⟩,mem,ok⟩ := List.any_eq_true.mp (fits_all hk b hb)
  simp only [decide_eq_true_eq] at ok
  obtain ⟨ll,rr,eq⟩ := ok
  have L := (by exact_mod_cast ll : (l:ℝ) ≤ b.lo).trans hl
  have H := hr.trans (by exact_mod_cast rr : (b.hi:ℝ) ≤ h)
  rw [← eq]
  simp only [rationalBands,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  unfold band
  rcases mem with m|m|m|m|m|m|m <;> obtain ⟨rfl,rfl,rfl⟩ := m <;>
    norm_num at L H ⊢ <;> tauto

end ZZCatacondensedUnimod
