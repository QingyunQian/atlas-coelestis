import Conjectures.ZZUnimodality.Catacondensed.Boxes1
import Conjectures.ZZUnimodality.Catacondensed.Boxes2
import Conjectures.ZZUnimodality.Catacondensed.Boxes3

namespace ZZCatacondensedUnimod

def rankBoxes (k : ℕ) : List RankBox :=
  match k with
  | 1 => rank1Boxes
  | 2 => rank2Boxes
  | 3 => rank3Boxes
  | _ => []

private def chain (k : ℕ) (endpt : ℚ) : ℚ → List RankBox → Bool
  | left, [] => decide (left = endpt)
  | left, b :: bs => decide (b.k = k ∧ left = b.lo ∧ b.lo ≤ b.hi) &&
      chain k endpt b.hi bs

private theorem covered {k : ℕ} {q : ℚ} (bs : List RankBox) {l : ℚ} {t : ℝ}
    (ok : chain k q l bs) (lo : (l:ℝ) ≤ t) (hi : t ≤ q) (hne : bs ≠ []) :
    ∃ b ∈ bs, b.k = k ∧ (b.lo:ℝ) ≤ t ∧ t ≤ b.hi := by
  induction bs generalizing l with
  | nil => contradiction
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨rk,rfl,_⟩,tail⟩ := ok
    by_cases h : t ≤ b.hi
    · exact ⟨b,List.mem_cons_self,rk,lo,h⟩
    · cases bs with
      | nil =>
        simp [chain] at tail
        exact (h (tail ▸ hi)).elim
      | cons c cs =>
        obtain ⟨v,hv,hk,hlo,hhi⟩ := ih tail (le_of_not_ge h) (by simp)
        exact ⟨v,List.mem_cons_of_mem _ hv,hk,hlo,hhi⟩

theorem rank_boxes_cover {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ} (lo : 4/3 ≤ t) (hi : t ≤ 10/3) :
    ∃ b ∈ rankBoxes k, b.Valid ∧ b.k = k ∧ (b.lo:ℝ) ≤ t ∧ t ≤ b.hi := by
  have ok : chain k (10/3) (4/3) (rankBoxes k) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> decide +kernel
  have ne : rankBoxes k ≠ [] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> decide
  obtain ⟨b,hb,br,lh,rh⟩ := covered (t := t) (rankBoxes k) ok (by simpa using lo) (by simpa using hi) ne
  refine ⟨b,hb,?_,br,lh,rh⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact rank1_boxes_valid b hb
  · exact rank2_boxes_valid b hb
  · exact rank3_boxes_valid b hb

end ZZCatacondensedUnimod
