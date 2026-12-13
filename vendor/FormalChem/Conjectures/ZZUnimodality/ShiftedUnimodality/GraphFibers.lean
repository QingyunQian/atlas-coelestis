import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection

namespace ZZUnimodalityProof
open Polynomial ZZUnimodality
noncomputable section
variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem mem_ind (G : SimpleGraph V) (S : Finset V) : S ∈ independentSets G ↔
    (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by classical simp [independentSets]

def freeVertices (G : SimpleGraph V) (I J : Finset V) : Finset V := by
  classical exact I.filter (fun i => ∀ j ∈ J, ¬G.Adj i j)

private theorem independent_sub {G : SimpleGraph V} {I J : Finset V}
    (hi : I ∈ independentSets G) (hj : J ⊆ I) : J ∈ independentSets G :=
  (mem_ind _ _).2 ((mem_ind _ _).1 hi |>.mono hj)

theorem free_union_independent {G : SimpleGraph V} {I J : Finset V}
    (hi : I ∈ independentSets G) (hj : J ∈ independentSets G) :
    J ∪ freeVertices G I J ∈ independentSets G := by
  classical
  apply (mem_ind _ _).2
  intro a ha b hb ne
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact (mem_ind _ _).1 hj ha hb ne
  · exact fun adj => (Finset.mem_filter.mp hb).2 a ha adj.symm
  · exact (Finset.mem_filter.mp ha).2 b hb
  · exact (mem_ind _ _).1 hi (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ne

private theorem fiber_identity {G : SimpleGraph V} {I J : Finset V}
    (hi : I ∈ independentSets G) (dis : Disjoint J I) :
    ∑ S ∈ (independentSets G).filter (fun S => S \ I = J), (X+1 : ℕ[X])^S.card =
      if J ∈ independentSets G then (X+1 : ℕ[X])^J.card*(X+2)^(freeVertices G I J).card else 0 := by
  classical
  by_cases hj : J ∈ independentSets G
  · simp only [hj, ↓reduceIte]
    let U := freeVertices G I J
    have sub : U ⊆ I := Finset.filter_subset _ _
    have du : Disjoint J U := dis.mono_right sub
    have sums : ∑ S ∈ (independentSets G).filter (fun S => S \ I = J), (X+1 : ℕ[X])^S.card =
        ∑ B ∈ U.powerset, (X+1 : ℕ[X])^J.card*(X+1)^B.card := by
      symm
      apply Finset.sum_bij (fun B _ => J∪B)
      · intro B hb
        have bu := Finset.mem_powerset.mp hb
        refine Finset.mem_filter.mpr ⟨independent_sub (free_union_independent hi hj) (Finset.union_subset_union_right bu), ?_⟩
        ext a
        simp only [Finset.mem_sdiff,Finset.mem_union]
        constructor
        · rintro ⟨aj|ab,nh⟩
          · exact aj
          · exact (nh (sub (bu ab))).elim
        · intro aj; exact ⟨Or.inl aj, Finset.disjoint_left.mp dis aj⟩
      · intro B hb C hc e
        have db := du.mono_right (Finset.mem_powerset.mp hb)
        have dc := du.mono_right (Finset.mem_powerset.mp hc)
        ext a
        constructor
        · intro ha
          have hu : a ∈ J∪C := e ▸ Finset.mem_union_right _ ha
          exact (Finset.mem_union.mp hu).resolve_left (fun H => Finset.disjoint_left.mp db H ha)
        · intro ha
          have hu : a ∈ J∪B := e.symm ▸ Finset.mem_union_right _ ha
          exact (Finset.mem_union.mp hu).resolve_left (fun H => Finset.disjoint_left.mp dc H ha)
      · intro S hs
        obtain ⟨si,eq⟩ := Finset.mem_filter.mp hs
        refine ⟨S∩I, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro a ha
          obtain ⟨ha,hI⟩ := Finset.mem_inter.mp ha
          apply Finset.mem_filter.mpr
          refine ⟨hI, ?_⟩
          intro j hJ
          rw [← eq] at hJ
          obtain ⟨hS,nI⟩ := Finset.mem_sdiff.mp hJ
          exact (mem_ind _ _).1 si ha hS (fun e => nI (e ▸ hI))
        · rw [← eq]; ext a; simp
      · intro B hb
        rw [Finset.card_union_of_disjoint (du.mono_right (Finset.mem_powerset.mp hb)),pow_add]
    rw [sums,← Finset.mul_sum]
    congr 1
    have e := Finset.sum_pow_mul_eq_add_pow (X+1 : ℕ[X]) 1 U
    simpa [show (X+1:ℕ[X])+1=X+2 by ring] using e
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro S hs
    obtain ⟨si,eq⟩ := Finset.mem_filter.mp hs
    exact (hj (eq ▸ independent_sub si Finset.sdiff_subset)).elim

theorem graph_fiber_expansion (G : SimpleGraph V) {I : Finset V} (hi : I ∈ independentSets G) :
    (ZZUnimodality.indepPoly G).comp (X+1) =
    ∑ J ∈ (Finset.univ \ I).powerset,
      if J ∈ independentSets G then (X+1 : ℕ[X])^J.card*(X+2)^(freeVertices G I J).card else 0 := by
  classical
  rw [ZZUnimodality.indepPoly,sum_comp]
  simp only [X_pow_comp]
  let O : Finset V := Finset.univ \ I
  have maps (S : Finset V) (_ : S ∈ independentSets G) : S \ I ∈ O.powerset :=
    Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left I (Finset.subset_univ _))
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro J hJ
  apply fiber_identity hi
  exact Finset.disjoint_left.mpr (fun j hj => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hJ hj)).2)

end
end ZZUnimodalityProof
