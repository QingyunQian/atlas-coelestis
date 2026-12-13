import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection

namespace ZZUnimodalityProof
open ZZUnimodality

private instance (a b : Cell) : Decidable (Adj a b) := by unfold Adj; infer_instance

private def grow (H : Finset Cell) : List Cell → Finset Cell
  | [] => H
  | b::bs => grow (insert b H) bs

private def legal (H : Finset Cell) : List Cell → Bool
  | [] => true
  | b::bs => decide (b ∉ H ∧ (H.filter (Adj b)).card = 1) && legal (insert b H) bs

private theorem legal_grow (H : Finset Cell) (bs : List Cell) (tree : IsCatacondensedTree H)
    (ok : legal H bs) : IsCatacondensedTree (grow H bs) := by
  induction bs generalizing H with
  | nil => exact tree
  | cons b bs ih =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp ok.1.2
    have mem x : x ∈ H ∧ Adj b x ↔ x=a := by
      rw [← Finset.mem_filter,eq,Finset.mem_singleton]
    exact ih _ (tree.attach _ ok.1.1 ⟨a,(mem a).2 rfl,fun x hx => (mem x).1 hx⟩) ok.2

/-- Axial cell coordinates from Sellitto's C52, starting at (-3,1).
The remaining faces are in single-edge attachment order. -/
private def branches : List Cell := [
  (-2,1), (-1,0), (0,0), (-1,-1), (0,1), (0,-2), (1,1), (1,2),
  (2,2), (0,3), (2,3), (3,1), (-1,3), (3,3), (1,4), (4,1),
  (3,0), (-2,4), (3,4), (1,5), (5,0), (4,-1), (-3,4), (4,4),
  (0,6), (6,0), (4,-2), (-4,5), (-3,3), (4,5), (0,7), (7,-1),
  (5,-3), (-5,5), (-4,3), (5,5), (3,6), (1,7), (-1,8), (8,-1),
  (7,-2), (6,-3), (5,-4), (5,6), (3,7), (1,8), (-1,9), (8,0),
  (8,-3), (7,-4), (4,-4)]

def sellittoC52 : Finset Cell := grow {(-3,1)} branches

set_option maxRecDepth 20000 in
theorem sellitto_geometry : sellittoC52.card=52 ∧ IsCatacondensedTree sellittoC52 ∧ AlternatingSides sellittoC52 := by
  refine ⟨by decide +kernel, legal_grow _ _ (.single _) (by decide +kernel), ?_⟩
  let parity (a : Cell) : Fin 2 :=
    if a+dir 0 ∈ sellittoC52 ∨ a+dir 2 ∈ sellittoC52 ∨ a+dir 4 ∈ sellittoC52 then 0 else 1
  exact ⟨parity,by dsimp only [parity]; decide +kernel⟩

theorem sellitto_C52_counts : (verts sellittoC52).card = 210 ∧ (edges sellittoC52).card = 261 := by
  simpa only [sellitto_geometry.1] using sellitto_geometry.2.1.counts

end ZZUnimodalityProof
