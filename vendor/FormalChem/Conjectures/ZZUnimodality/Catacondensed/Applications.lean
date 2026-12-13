import Conjectures.ZZUnimodality.BlockGraph.BlockGraphIdentity
import Conjectures.ZZUnimodality.ShiftedUnimodality.ShiftedWindowAndSmallOrders

namespace ZZCatacondensedUnimod
open Polynomial ZZUnimodality ZZBlockGraph ZZUnimodalityProof

abbrev IsWeaklyUnimodal := ZZUnimodalityProof.WeaklyUnimodal

theorem catacondensed_small_unimodal {H : Finset Cell} (tree : IsCatacondensedTree H)
    (size : H.card ≤ 24) : IsWeaklyUnimodal (zzPoly H) := by
  obtain ⟨V, inst, G, card, _, eqn⟩ := catacondensed_zzPoly_eq_blockGraph_indepPoly_shift tree
  exact eqn ▸ small_graph_unimodal G (card.trans_le size)

theorem catacondensed_small_no_valley {H : Finset Cell} (tree : IsCatacondensedTree H)
    (size : H.card ≤ 24) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    min ((zzPoly H).coeff i) ((zzPoly H).coeff k) ≤ (zzPoly H).coeff j := by
  obtain ⟨m, inc, dec⟩ := catacondensed_small_unimodal tree size
  rcases le_total j m with left | right
  · apply (min_le_left ..).trans
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ a _ ih => exact (ih (by omega) (by omega)).trans (inc a (by omega))
  · apply (min_le_right ..).trans
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ a ha ih => exact (dec a (right.trans ha)).trans ih

theorem catacondensed_right_half_antitone {H : Finset Cell} (tree : IsCatacondensedTree H)
    (k : ℕ) (h : (zzPoly H).natDegree ≤ 2*k+1) :
    (zzPoly H).coeff (k+1) ≤ (zzPoly H).coeff k := by
  obtain ⟨V, inst, G, _, _, eqn⟩ := catacondensed_zzPoly_eq_blockGraph_indepPoly_shift tree
  rw [eqn] at h ⊢
  apply right_half_antitone
  have hd : (X + 1 : ℕ[X]).natDegree = 1 := natDegree_X_add_C 1
  simpa only [natDegree_comp, hd, mul_one] using h

theorem acene_zzPoly_unimodal (n : ℕ) : IsWeaklyUnimodal (zzPoly (acene n)) := by
  rw [acene_zzPoly]
  refine ⟨0, by simp, ?_⟩
  intro k _
  cases k with
  | zero => simp [coeff_mul_X, coeff_one]
  | succ k => simp [coeff_mul_X, coeff_one]

end ZZCatacondensedUnimod
