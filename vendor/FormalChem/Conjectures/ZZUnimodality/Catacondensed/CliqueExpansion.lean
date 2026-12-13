import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace ZZCatacondensedUnimod
open Polynomial
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- Partial configurations on R, in the presence of previously selected vertices U. -/
noncomputable def partialPoly (G : SimpleGraph V) (R U : Finset V) : ℕ[X] :=
  ∑ s ∈ R.powerset, if G.IsIndepSet (↑(U ∪ s) : Set V) then (1+X)^s.card else 0

theorem partialPoly_univ [Fintype V] (G : SimpleGraph V) :
    partialPoly G Finset.univ ∅ = (ZZUnimodality.indepPoly G).comp (X+1) := by
  classical
  simp [partialPoly,ZZUnimodality.indepPoly,ZZUnimodality.independentSets,
    SimpleGraph.IsIndepSet, sum_comp, Finset.sum_filter, add_comm]
  apply Finset.sum_congr rfl; intro i _; split <;> simp

private theorem split_subsets (D R : Finset V) (h : Disjoint D R) (f : Finset V → ℕ[X]) :
    ∑ s ∈ (D ∪ R).powerset, f s = ∑ a ∈ D.powerset, ∑ b ∈ R.powerset, f (a ∪ b) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp
  | @insert v D hv ih =>
    have dis := Finset.disjoint_insert_left.mp h
    rw [Finset.insert_union, Finset.sum_powerset_insert (by simpa using And.intro hv dis.1),
      Finset.sum_powerset_insert hv, ih dis.2, ih dis.2]
    simp [Finset.insert_union]

private theorem clique_subset_sum (G : SimpleGraph V) (D : Finset V) (cl : G.IsClique ↑D)
    (T U : Finset V) :
    let f (a : Finset V) := if G.IsIndepSet (↑(U ∪ (a ∪ T)) : Set V) then
        (1+X : ℕ[X])^(a.card+T.card) else 0
    ∑ a ∈ D.powerset, f a = f ∅ + ∑ x ∈ D, f {x} := by
  intro f
  let singles := D.image (fun x => ({x} : Finset V))
  have sub : insert ∅ singles ⊆ D.powerset := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      simpa using hx
  rw [← Finset.sum_subset sub]
  · rw [Finset.sum_insert (by simp [singles]), Finset.sum_image (by simp [Set.InjOn])]
  · intro a ha outside
    have ne : a ≠ ∅ := fun e => outside (e ▸ Finset.mem_insert_self ..)
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    have notone : a ≠ {x} := fun e => outside (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨x, Finset.mem_powerset.mp ha hx, e.symm⟩))
    obtain ⟨y,hy,hyx⟩ : ∃ y ∈ a, y ≠ x := by
      by_contra! bad
      exact notone (Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (bad y hy))
        (Finset.singleton_subset_iff.mpr hx))
    have no : ¬ G.IsIndepSet (↑(U ∪ (a ∪ T)) : Set V) := by
      intro ind
      exact ind (Finset.mem_union_right _ (Finset.mem_union_left _ hy))
        (Finset.mem_union_right _ (Finset.mem_union_left _ hx)) hyx
        (cl (Finset.mem_powerset.mp ha hy) (Finset.mem_powerset.mp ha hx) hyx)
    exact ite_eq_right no

theorem partialPoly_clique (G : SimpleGraph V) (D R U : Finset V) (cl : G.IsClique ↑D)
    (dis : Disjoint D R) :
    partialPoly G (D ∪ R) U = partialPoly G R U +
      (1+X) * ∑ v ∈ D, partialPoly G R (insert v U) := by
  unfold partialPoly
  rw [split_subsets _ _ dis, Finset.sum_comm]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := D) (t := R.powerset), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro T hT
  have subset := Finset.mem_powerset.mp hT
  calc
    _ = ∑ a ∈ D.powerset, if G.IsIndepSet (↑(U ∪ (a ∪ T)) : Set V) then
        (1+X : ℕ[X])^(a.card+T.card) else 0 := by
      apply Finset.sum_congr rfl; intro a ha
      rw [Finset.card_union_of_disjoint (dis.mono (Finset.mem_powerset.mp ha) subset)]
    _ = _ := by
      rw [clique_subset_sum G D cl T U]
      simp [Finset.insert_union, Finset.union_insert, pow_add, mul_ite]

theorem partialPoly_mono (G : SimpleGraph V) (R : Finset V) {S T : Finset V}
    (sub : S ⊆ T) (i : ℕ) : (partialPoly G R T).coeff i ≤ (partialPoly G R S).coeff i := by
  simp only [partialPoly,finsetSum_coeff]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : G.IsIndepSet (↑(T ∪ a) : Set V)
  · have h' := h.mono (show (↑(S ∪ a) : Set V) ⊆ ↑(T ∪ a) from Finset.union_subset_union_left sub)
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]; simp

end ZZCatacondensedUnimod
