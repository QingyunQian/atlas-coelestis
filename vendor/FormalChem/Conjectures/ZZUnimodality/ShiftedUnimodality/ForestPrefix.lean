import Conjectures.ZZUnimodality.ShiftedUnimodality.RootedTreeHardCore
import Mathlib.Tactic.LinearCombination

namespace ZZUnimodalityProof
open Polynomial
noncomputable section

private theorem order_node (cs : RForest) : order (.node cs) = forestOrder cs+1 := by rw [order]; rfl
private theorem order_cons (a : RTree) (cs : RForest) :
    forestOrder (a::cs) = order a+forestOrder cs := rfl
private theorem poly_cons (a : RTree) (cs : RForest) :
    forestPoly (a::cs) = indepPoly a*forestPoly cs := rfl
private theorem blocked_cons (a : RTree) (cs : RForest) :
    blockedPoly (a::cs) = deletedPoly a*blockedPoly cs := rfl
private theorem Pappend (F G : RForest) : forestPoly (F++G) = forestPoly F*forestPoly G := by
  simp [forestPoly]
private theorem Nappend (F G : RForest) : forestOrder (F++G) = forestOrder F+forestOrder G := by
  simp [forestOrder]

/-- Rotation across the edge between two roots preserves the unrooted polynomial. -/
private theorem rotate_poly (F G : RForest) :
    indepPoly (.node (.node F :: G)) = indepPoly (.node (.node G :: F)) := by
  simp only [(root_polynomials _).1, (root_polynomials _).2, poly_cons, blocked_cons]
  ring

private theorem reroot (a : RTree) (other : RForest) :
    ∃ b : RTree, indepPoly (.node (a::other)) = indepPoly (.node [b]) ∧
      order (.node (a::other)) = order (.node [b]) := by
  cases a with
  | node F =>
    cases F with
    | nil =>
      refine ⟨.node other, rotate_poly [] other, ?_⟩
      simp [order_node,forestOrder,Nat.add_comm]
    | cons c cs =>
      obtain ⟨b,p,n⟩ := reroot c (.node other::cs)
      refine ⟨b, (rotate_poly (c::cs) other).trans (?_ : _ = _), ?_⟩
      · rw [← p]
        simp only [(root_polynomials _).1,poly_cons,blocked_cons]
        ring
      · simp only [order_node,order_cons] at n ⊢; omega
termination_by sizeOf a
decreasing_by simp_wf; omega

/-- Polynomial witnesses avoid subtraction of natural coefficients. -/
def Prefix (n : ℕ) (P : ℕ[X]) : Prop :=
  ∃ E : ℕ[X], C n*P+E = (1+3*X)*derivative P

private theorem blocked_le (F : RForest) : ∃ E : ℕ[X], forestPoly F = blockedPoly F+E := by
  induction F with
  | nil => exact ⟨0, by simp [forestPoly,blockedPoly]⟩
  | cons a F ih =>
    obtain ⟨E,hE⟩ := ih
    cases a with | node cs =>
      refine ⟨forestPoly cs*E+X*blockedPoly cs*forestPoly F, ?_⟩
      rw [poly_cons,blocked_cons,(root_polynomials _).1,(root_polynomials _).2,hE]; ring

private theorem prefix_isolated {n : ℕ} {P : ℕ[X]} (hP : Prefix n P) :
    Prefix (n+1) ((1+X)*P) := by
  obtain ⟨E,e⟩ := hP
  refine ⟨(1+X)*E+2*X*P, ?_⟩
  simp only [map_add,map_one,derivative_mul,
    derivative_one,derivative_X,zero_add,one_mul]
  calc
    _ = (1+X)*(C n*P+E)+(1+3*X)*P := by ring
    _ = _ := by rw [e]; ring

private theorem prefix_pendant {n : ℕ} {P Q E : ℕ[X]} (hP : Prefix (n+1) P)
    (hQ : Prefix n Q) (e : P+E=(1+X)*Q) : Prefix (n+2) (P+X*Q) := by
  obtain ⟨U,u⟩ := hP
  obtain ⟨V,v⟩ := hQ
  refine ⟨U+X*V+E, ?_⟩
  simp only [map_add, map_ofNat, map_one] at u ⊢
  simp only [derivative_mul,derivative_X,one_mul]
  calc
    _ = ((C n+1)*P+U)+X*(C n*Q+V)+(P+E)+2*X*Q := by ring
    _ = _ := by rw [u,v,e]; ring

theorem forest_prefix (F : RForest) : Prefix (forestOrder F) (forestPoly F) := by
  match F with
  | [] => exact ⟨0, by simp [forestPoly,forestOrder]⟩
  | .node [] :: rem =>
    have eq : indepPoly (.node []) = 1+X := by
      simp [(root_polynomials _).1,forestPoly,blockedPoly]
    rw [poly_cons,eq,order_cons,order_node]
    have n0 : forestOrder [] = 0 := rfl
    rw [n0,zero_add,Nat.add_comm]
    exact prefix_isolated (forest_prefix rem)
  | .node (a::cs) :: rem =>
    obtain ⟨b,p,n⟩ := reroot a cs
    cases b with | node ts =>
      let u := RTree.node ts
      let P := forestPoly (u::rem)
      let Q := forestPoly (ts++rem)
      let n₀ := forestOrder (ts++rem)
      have np : forestOrder (u::rem) = n₀+1 := by
        dsimp [u,n₀]; rw [order_cons,order_node,Nappend]; omega
      have nF : forestOrder (.node (a::cs)::rem) = n₀+2 := by
        rw [order_cons,n]; dsimp [n₀]; rw [Nappend]
        simp only [order_node,order_cons,show forestOrder [] = 0 from rfl]; omega
      have pp : forestPoly (.node (a::cs)::rem) = P+X*Q := by
        rw [poly_cons,p,(root_polynomials _).1]
        dsimp [P,Q,u]; rw [poly_cons,Pappend]
        simp [forestPoly,blockedPoly,(root_polynomials ts).2]; ring
      have hp : Prefix (n₀+1) P := np ▸ forest_prefix (u::rem)
      have hq : Prefix n₀ Q := forest_prefix (ts++rem)
      obtain ⟨E,e⟩ := blocked_le ts
      rw [nF,pp]
      apply prefix_pendant hp hq (E := X*E*forestPoly rem)
      dsimp [P,Q,u]; rw [poly_cons,Pappend,(root_polynomials ts).1,e]; ring
termination_by forestOrder F
decreasing_by
  · rw [order_cons,order_node]; omega
  · change forestOrder (u::rem) < _; omega
  · change n₀ < _; omega

end
end ZZUnimodalityProof
