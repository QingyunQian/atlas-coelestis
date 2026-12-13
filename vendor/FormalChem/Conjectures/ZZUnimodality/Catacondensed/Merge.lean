import Conjectures.ZZUnimodality.Catacondensed.Geometry
import Conjectures.ZZUnimodality.Catacondensed.Enclosure

namespace ZZCatacondensedUnimod
open ZZBlockGraph ZZUnimodalityProof
noncomputable section

inductive AngularNode : BranchShape → List BranchShape → Prop
  | leaf : AngularNode .leaf []
  | unary (c : BranchShape) : AngularNode (.angular c) [c]
  | binary (c d : BranchShape) : AngularNode (.fork c d) [c,d]

theorem node_profile {s cs} (h : AngularNode s cs) : AngularProfile s cs := by
  cases h with
  | leaf => exact angular_profiles.1
  | unary _ => exact angular_profiles.2.1 _
  | binary _ _ => exact angular_profiles.2.2 _ _

theorem node_costs {s cs} (h : AngularNode s cs) (L : ℕ) :
    (grow s L).exposed.card = L+1 ∧ awayCost (grow s L) = (cs.map fullCost).sum ∧
    fullCost (grow s L) ≤ weight (L+1)+(cs.map fullCost).sum ∧
    ∀ a ∈ cs, fullCost (grow s L) ≤ weight L+weight (a.exposed.card+1)+
      (cs.map fullCost).sum-fullCost a+awayCost a := by
  obtain ⟨sz,aw,direct,alt⟩ := grow_costs s L
  have one : s.exposed.card = 1 := by cases h <;> simp [BranchShape.exposed]
  have away : awayCost s = (cs.map fullCost).sum := by
    cases h with
    | leaf => exact leaf_away_cost
    | unary c => simpa using (unary_costs c).1
    | binary c d => simpa using (binary_costs c d).1
  rw [one,Nat.add_comm 1] at sz direct
  refine ⟨sz,aw.trans away,by rwa [← away],?_⟩
  intro a mem
  apply alt.trans
  cases h with
  | leaf => contradiction
  | unary c =>
    obtain rfl : a = c := by simpa using mem
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [(unary_costs a).2]
  | binary c d =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rcases mem with rfl|rfl
    · linarith only [(binary_costs a d).2.1]
    · linarith only [(binary_costs c a).2.2]

def tailF (t : ℝ) (s : BranchShape) := mean t (total s)-(10/7)*fullCost s
def tailH (t : ℝ) (s : BranchShape) := mean t (vacant s)-(10/7)*awayCost s

private theorem vacant_mean {s cs} (h : AngularNode s cs) {t : ℝ} (ht : 0 < t) (L : ℕ) :
    mean t (vacant (grow s L)) = (cs.map (fun c => mean t (total c))).sum := by
  rw [grow_eq_iterate,(straight_polynomials s L).1,(node_profile h).1]
  generalize cs = xs
  induction xs with
  | nil => simp [mean,first]
  | cons c xs ih =>
    have hpos (ys : List BranchShape) : 0 < Z t (ys.map total).prod := by
      induction ys with
      | nil => simp
      | cons d ds ih => simpa using mul_pos (exposed_positive d ht).2 ih
    simp only [List.map_cons,List.sum_cons,List.prod_cons,mean_mul (exposed_positive c ht).2.ne' (hpos xs).ne']
    rw [ih]

theorem tail_merge {s cs} (h : AngularNode s cs) {t : ℝ} (ht : 0 < t) (L : ℕ) :
    let n := grow s L
    let f := (cs.map (tailF t)).sum
    let χ := excess t n
    tailH t n = f ∧
    f+χ-(10/7)*weight (L+1) ≤ tailF t n ∧
    ∀ a ∈ cs, f-tailF t a+tailH t a+excess t a+χ-
      (10/7)*(weight (a.exposed.card+1)+weight L) ≤ tailF t n := by
  obtain ⟨_,aw,direct,alt⟩ := node_costs h L
  have vm := vacant_mean h ht L
  have fs : (cs.map (tailF t)).sum = (cs.map (fun c => mean t (total c))).sum -
      (10/7)*(cs.map fullCost).sum := by
    generalize cs = xs
    induction xs with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons,List.sum_cons]; rw [ih]; unfold tailF; ring
  dsimp only
  unfold tailH tailF excess
  rw [show (cs.map (fun s => mean t (total s)-(10/7)*fullCost s)).sum = _ from fs,aw,vm]
  refine ⟨rfl,by linarith only [direct],?_⟩
  intro a ha
  linarith only [alt a ha]

theorem angular_induction {P : BranchShape → Prop}
    (step : ∀ s cs, AngularNode s cs → (∀ c ∈ cs, P c) → ∀ L, P (grow s L)) (s : BranchShape) : P s := by
  suffices h : ∀ L, P (grow s L) from h 0
  induction s with
  | leaf => exact step .leaf [] .leaf (by simp)
  | angular s ih => exact step _ _ (.unary s) (by simpa [grow] using ih 0)
  | fork s r ih jh =>
    apply step _ _ (.binary s r)
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact ih 0
    · exact jh 0
  | straight s ih =>
    intro L
    have eq : grow (.straight s) L = grow s (L+1) := by
      induction L with
      | zero => rfl
      | succ n h => exact congrArg BranchShape.straight h
    exact eq ▸ ih (L+1)

end
end ZZCatacondensedUnimod
