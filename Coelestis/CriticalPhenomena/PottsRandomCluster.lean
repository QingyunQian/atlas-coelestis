import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Finite Potts and random-cluster partition functions (CP-15)

The graph is finite, simple and undirected. All `q` spin values are available at
every vertex, with a uniform dimensionless interaction `K = βJ` and no external
field. The Potts partition function uses the Hamiltonian `−J Σₑ δₑ`,
where `δₑ` is the equality indicator of the endpoint spins. Multiplying its
Boltzmann weights by `e^{-K|E|}` gives the convention with Hamiltonian
`J Σₑ (1 − δₑ)`. For `p = 1-e^{-K}`, these shifted weights expand over
open edge sets `A`, with one independent spin choice per connected component of
the spanning graph `(V,A)`, including each isolated vertex.

The polynomial identity holds for every real `K` and natural `q`, with the
usual physical range `K ≥ 0`, `q ≥ 1`. The setting uses free boundary conditions.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Coelestis.CriticalPhenomena

variable {V : Type*}

/-- The spanning subgraph whose open edges are exactly the elements of `A`. -/
def pottsOpenGraph (G : SimpleGraph V) (A : Finset G.edgeSet) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))

/-- The endpoint spins agree on the unordered edge `e`. -/
def pottsEdgeAligned {q : ℕ} (σ : V → Fin q) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v => σ u = σ v, fun _ _ => propext eq_comm⟩ e

/-- Partition function for Boltzmann factors `exp (K * δ)` per edge. -/
noncomputable def pottsPartition [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) (K : ℝ) : ℝ :=
  ∑ σ : V → Fin q, ∏ e : G.edgeSet,
    Real.exp (if pottsEdgeAligned σ e.val then K else 0)

/-- The random-cluster polynomial in the Bernoulli edge parameter `p`. -/
noncomputable def randomClusterPartition [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) (p : ℝ) : ℝ :=
  ∑ A : Finset G.edgeSet, p ^ A.card * (1 - p) ^ (Fintype.card G.edgeSet - A.card) *
    (q : ℝ) ^ Nat.card (pottsOpenGraph G A).ConnectedComponent

private theorem pottsCompatible_iff_adj {q : ℕ} (G : SimpleGraph V)
    (A : Finset G.edgeSet) (σ : V → Fin q) :
    (∀ e ∈ A, pottsEdgeAligned σ e.val) ↔
      ∀ u v, (pottsOpenGraph G A).Adj u v → σ u = σ v := by
  constructor
  · intro h u v huv
    obtain ⟨⟨e, he⟩, hmem, rfl⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp huv).1
    exact h ⟨s(u, v), he⟩ hmem
  · intro h e he
    obtain ⟨e, hE⟩ := e
    revert hE he
    induction e using Sym2.inductionOn
    rename_i u v
    intro hE he
    apply h u v
    exact (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨⟨⟨s(u, v), hE⟩, he, rfl⟩, (G.mem_edgeSet.mp hE).ne⟩

private def pottsCompatibleEquiv {q : ℕ} (G : SimpleGraph V) (A : Finset G.edgeSet) :
    {σ : V → Fin q // ∀ e ∈ A, pottsEdgeAligned σ e.val} ≃
      ((pottsOpenGraph G A).ConnectedComponent → Fin q) where
  toFun σ := Quot.lift σ.val (by
    have hAdj := (pottsCompatible_iff_adj G A σ.val).mp σ.prop
    rintro u v ⟨walk⟩
    induction walk with
    | nil => rfl
    | cons huv _ ih => exact (hAdj _ _ huv).trans ih)
  invFun color := ⟨color ∘ (pottsOpenGraph G A).connectedComponentMk,
    (pottsCompatible_iff_adj G A _).mpr
      (fun _ _ huv => congrArg color (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv))⟩
  left_inv _ := rfl
  right_inv color := by
    funext component
    induction component using SimpleGraph.ConnectedComponent.ind
    rfl

/-- The number of spins compatible with the open edges is `q` to the component count. -/
theorem pottsCompatibleColorings_card [Finite V] (G : SimpleGraph V) (A : Finset G.edgeSet)
    (q : ℕ) :
    Nat.card {σ : V → Fin q // ∀ e ∈ A, pottsEdgeAligned σ e.val} =
      q ^ Nat.card (pottsOpenGraph G A).ConnectedComponent := by
  rw [Nat.card_congr (pottsCompatibleEquiv G A), Nat.card_fun]
  simp

private noncomputable def pottsCompatibleIndicator {q : ℕ} (G : SimpleGraph V)
    (A : Finset G.edgeSet) (σ : V → Fin q) : ℝ :=
  if (∀ e ∈ A, pottsEdgeAligned σ e.val) then 1 else 0

private theorem sum_pottsCompatible_indicator [Fintype V] (G : SimpleGraph V)
    (A : Finset G.edgeSet) (q : ℕ) :
    (∑ σ : V → Fin q, pottsCompatibleIndicator G A σ) =
      (q : ℝ) ^ Nat.card (pottsOpenGraph G A).ConnectedComponent := by
  let : Fintype {σ : V → Fin q // ∀ e ∈ A, pottsEdgeAligned σ e.val} := Fintype.ofFinite _
  have h := pottsCompatibleColorings_card G A q
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  calc
    ∑ σ : V → Fin q, pottsCompatibleIndicator G A σ =
        ∑ σ ∈ Finset.univ with (∀ e ∈ A, pottsEdgeAligned σ e.val), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [pottsCompatibleIndicator]
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h

private theorem pottsEdge_product {q : ℕ} (G : SimpleGraph V) (A : Finset G.edgeSet)
    (σ : V → Fin q) (p : ℝ) :
    (∏ e ∈ A, if pottsEdgeAligned σ e.val then p else 0) =
      p ^ A.card * pottsCompatibleIndicator G A σ := by
  unfold pottsCompatibleIndicator
  by_cases h : ∀ e ∈ A, pottsEdgeAligned σ e.val
  · rw [ite_eq_left h, mul_one, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he => ite_eq_left (h e he)
  · rw [ite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨e, he, hneq⟩ := h
    exact Finset.prod_eq_zero he (ite_eq_right hneq)

/-- The shifted Potts partition function equals the random-cluster partition function. -/
theorem shiftedPottsPartition_eq_randomCluster [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (q : ℕ) (K : ℝ) :
    Real.exp (-K * Fintype.card G.edgeSet) * pottsPartition G q K =
      randomClusterPartition G q (1 - Real.exp (-K)) := by
  let p : ℝ := 1 - Real.exp (-K)
  have hp : 1 - p = Real.exp (-K) := sub_sub_cancel 1 _
  have hEdge (σ : V → Fin q) (e : G.edgeSet) :
      Real.exp (-K) * Real.exp (if pottsEdgeAligned σ e.val then K else 0) =
        (if pottsEdgeAligned σ e.val then p else 0) + (1 - p) := by
    by_cases h : pottsEdgeAligned σ e.val
    · rw [ite_eq_left h, ite_eq_left h, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact (add_sub_cancel p 1).symm
    · rw [ite_eq_right h, ite_eq_right h, Real.exp_zero, mul_one, zero_add, hp]
  have hProd (σ : V → Fin q) :
      Real.exp (-K * Fintype.card G.edgeSet) *
          (∏ e : G.edgeSet, Real.exp (if pottsEdgeAligned σ e.val then K else 0)) =
        ∑ A : Finset G.edgeSet,
          (p ^ A.card * (1 - p) ^ (Fintype.card G.edgeSet - A.card)) *
            pottsCompatibleIndicator G A σ := by
    rw [mul_comm (-K), Real.exp_natCast_mul, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    simp only [Finset.card_univ, hEdge, Fintype.prod_add, Finset.prod_const, Finset.card_compl,
      pottsEdge_product]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ac_rfl
  change Real.exp (-K * Fintype.card G.edgeSet) * pottsPartition G q K =
    randomClusterPartition G q p
  unfold pottsPartition randomClusterPartition
  simp_rw [Finset.mul_sum, hProd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum, sum_pottsCompatible_indicator]

/-- The conventional Potts partition function retains the overall Boltzmann factor. -/
theorem pottsPartition_eq_randomCluster [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (q : ℕ) (K : ℝ) :
    pottsPartition G q K =
      Real.exp (K * Fintype.card G.edgeSet) * randomClusterPartition G q (1 - Real.exp (-K)) := by
  rw [← shiftedPottsPartition_eq_randomCluster G q K, ← mul_assoc, ← Real.exp_add]
  rw [neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

end Coelestis.CriticalPhenomena
