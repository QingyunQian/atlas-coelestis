import Conjectures.ZZUnimodality.ShiftedUnimodality.GraphDeletion
import Conjectures.ZZUnimodality.ShiftedUnimodality.ForestPrefix

namespace ZZUnimodalityProof
open Polynomial SimpleGraph
open scoped Sym2
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem bridge_cut {S : Finset V} {v u : V} (ac : G.IsAcyclic)
    (hv : v ∈ S) (hu : u ∈ S) (edge : G.Adj v u) :
    ∃ A B : Finset V, A∪B=S ∧ Disjoint A B ∧ v ∈ A ∧ u ∈ B ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a=v ∧ b=u := by
  let J := G.deleteEdges {s(v,u)}
  let A := S.filter (fun a => J.Reachable v a)
  let B := S \ A
  have e : ¬ J.Reachable v u := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac edge)
  have va : v ∈ A := Finset.mem_filter.mpr ⟨hv,Reachable.refl v⟩
  have na : u ∉ A := fun h => e (Finset.mem_filter.mp h).2
  refine ⟨A,B,Finset.union_sdiff_of_subset (Finset.filter_subset _ _),Finset.disjoint_sdiff,va,
    Finset.mem_sdiff.mpr ⟨hu,na⟩,?_⟩
  intro a ha b hb ab
  obtain ⟨bs,bn⟩ := Finset.mem_sdiff.mp hb
  have pair : s(a,b)=s(v,u) := by
    by_contra ne
    have je : J.Adj a b := deleteEdges_adj.mpr ⟨ab,by simpa using ne⟩
    exact bn (Finset.mem_filter.mpr ⟨bs,((Finset.mem_filter.mp ha).2 : J.Reachable v a).trans je.reachable⟩)
  rcases Sym2.eq_iff.mp pair with h|⟨rfl,_⟩
  · exact h
  · exact (na ha).elim

private def Represents (G : SimpleGraph V) (S : Finset V) (v : V) (cs rest : RForest) : Prop :=
  S.card = forestOrder cs+1+forestOrder rest ∧
  polyOn G (S.erase v) = forestPoly cs*forestPoly rest ∧
  polyOn G (withoutNeighbors G S v) = blockedPoly cs*forestPoly rest

private theorem rep_total {S : Finset V} {v : V} {cs rest : RForest} (hv : v ∈ S)
    (rep : Represents G S v cs rest) : polyOn G S = indepPoly (.node cs)*forestPoly rest := by
  rw [polyOn_delete G S hv,rep.2.1,rep.2.2,(root_polynomials cs).1]; ring

private theorem rooted_rep (ac : G.IsAcyclic) (S : Finset V) (v : V) (hv : v ∈ S) :
    ∃ cs rest : RForest, Represents G S v cs rest := by
  classical
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    by_cases neigh : ∃ u ∈ S, G.Adj v u
    · obtain ⟨u,hu,edge⟩ := neigh
      obtain ⟨A,B,part,dis,va,ub,cut⟩ := bridge_cut ac hv hu edge
      have nvb := Finset.disjoint_left.mp dis va
      have nua := Finset.disjoint_right.mp dis ub
      have ass : A ⊂ S := by
        rw [← part]
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left,fun eq => nua (eq ▸ Finset.mem_union_right A ub)⟩
      have bss : B ⊂ S := by
        rw [← part]
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_right,fun eq => nvb (eq ▸ Finset.mem_union_left B va)⟩
      obtain ⟨cs,rem,ra⟩ := ih _ ass v va
      obtain ⟨ts,more,rb⟩ := ih _ bss u ub
      refine ⟨.node ts :: cs, rem++more, ?_⟩
      have del : S.erase v = A.erase v ∪ B := by
        rw [← part]; ext a; simp; grind
      have un : withoutNeighbors G S v = withoutNeighbors G A v ∪ B.erase u := by
        ext a
        simp only [withoutNeighbors,Finset.mem_filter,Finset.mem_erase,Finset.mem_union,← part]
        grind [Finset.disjoint_left.mp dis]
      have no : ∀ a ∈ A.erase v, ∀ b ∈ B, ¬G.Adj a b := fun a ha b hb ab =>
        Finset.ne_of_mem_erase ha (cut a (Finset.mem_of_mem_erase ha) b hb ab).1
      have fd := dis.mono_left (Finset.erase_subset v A)
      have sub : withoutNeighbors G A v ⊆ A.erase v := Finset.filter_subset _ _
      refine ⟨?_,?_,?_⟩
      · rw [← part,Finset.card_union_of_disjoint dis,ra.1,rb.1]
        simp [forestOrder,order]; omega
      · rw [del,polyOn_union G fd no,ra.2.1,rep_total ub rb]
        simp [forestPoly]; ring
      · rw [un,polyOn_union G (fd.mono sub (Finset.erase_subset u B))
          (fun a ha b hb => no a (sub ha) b (Finset.mem_of_mem_erase hb)),ra.2.2,rb.2.1]
        simp [blockedPoly,forestPoly,(root_polynomials ts).2]; ring
    · let A := S.erase v
      have free : withoutNeighbors G S v = A := by ext a; simp [withoutNeighbors,A]; grind
      obtain ⟨rest,n,p⟩ : ∃ rest, A.card=forestOrder rest ∧ polyOn G A=forestPoly rest := by
        rcases A.eq_empty_or_nonempty with e|⟨u,hu⟩
        · exact ⟨[],by simp [e,forestOrder],by simp [e,forestPoly,polyOn_empty]⟩
        · obtain ⟨ts,rem,rep⟩ := ih A (Finset.erase_ssubset hv) u hu
          refine ⟨.node ts::rem,?_,rep_total hu rep⟩
          simpa [forestOrder,order] using rep.1
      have sz := Finset.card_erase_add_one hv
      refine ⟨[],rest,?_,?_,?_⟩
      · change _ = 0+1+_; change A.card+1=S.card at sz; omega
      · simpa [forestPoly] using p
      · rw [free,p]; simp [blockedPoly]

theorem forest_representation (G : SimpleGraph V) (ac : G.IsAcyclic) :
    ∃ F : RForest, forestOrder F=Fintype.card V ∧ forestPoly F=ZZUnimodality.indepPoly G := by
  let S : Finset V := Finset.univ
  rw [← polyOn_univ]
  change ∃ F, forestOrder F=S.card ∧ forestPoly F=polyOn G S
  rcases S.eq_empty_or_nonempty with e|⟨v,hv⟩
  · exact ⟨[],by simp [e,forestOrder],by simp [e,forestPoly,polyOn_empty]⟩
  · obtain ⟨cs,rest,rep⟩ := rooted_rep ac S v hv
    refine ⟨.node cs::rest,?_,(rep_total hv rep).symm⟩
    simpa [forestOrder,order] using rep.1.symm

end
end ZZUnimodalityProof
