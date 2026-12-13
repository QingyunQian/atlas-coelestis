import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection

namespace ZZUnimodalityProof
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def setsOn (S : Finset V) := S.powerset.filter (fun A => A ∈ ZZUnimodality.independentSets G)
def polyOn (S : Finset V) := ∑ A ∈ setsOn G S, (X : ℕ[X])^A.card
def withoutNeighbors (S : Finset V) (v : V) := (S.erase v).filter (fun a => ¬ G.Adj v a)

private theorem belongs {S A : Finset V} : A ∈ setsOn G S ↔ A ⊆ S ∧
    (A : Set V).Pairwise (fun a b => ¬G.Adj a b) := by simp [setsOn,ZZUnimodality.independentSets]

@[simp] theorem polyOn_empty : polyOn G ∅ = 1 := by
  have e : setsOn G ∅ = {∅} := by
    ext A; rw [belongs]; simp only [Finset.subset_empty, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl; simp
  simp [polyOn,e]

theorem polyOn_univ : polyOn G Finset.univ = ZZUnimodality.indepPoly G := by
  simp [polyOn,setsOn,ZZUnimodality.indepPoly]

theorem polyOn_delete (S : Finset V) {v : V} (hv : v ∈ S) :
    polyOn G S = polyOn G (S.erase v) + X*polyOn G (withoutNeighbors G S v) := by
  classical
  let U := withoutNeighbors G S v
  have nmem (B) (hb : B ∈ setsOn G U) : v ∉ B := fun h =>
    (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((belongs G).mp hb |>.1 h)).1) rfl
  have split : setsOn G S = setsOn G (S.erase v) ∪ (setsOn G U).image (insert v) := by
    ext A
    constructor
    · intro ha
      obtain ⟨aS,ai⟩ := (belongs G).mp ha
      by_cases va : v ∈ A
      · apply Finset.mem_union_right; apply Finset.mem_image.mpr
        refine ⟨A.erase v,(belongs G).mpr ⟨?_,ai.mono (Finset.erase_subset _ _)⟩,Finset.insert_erase va⟩
        intro b hb
        obtain ⟨ne,ba⟩ := Finset.mem_erase.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,aS ba⟩,ai va ba ne.symm⟩
      · exact Finset.mem_union_left _ ((belongs G).mpr ⟨fun b hb =>
          Finset.mem_erase.mpr ⟨fun e => va (e ▸ hb),aS hb⟩,ai⟩)
    · intro ha
      rcases Finset.mem_union.mp ha with h|h
      · obtain ⟨sub,ai⟩ := (belongs G).mp h
        exact (belongs G).mpr ⟨sub.trans (Finset.erase_subset _ _),ai⟩
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨bU,bi⟩ := (belongs G).mp hB
        apply (belongs G).mpr
        refine ⟨Finset.insert_subset hv (fun b hb => Finset.mem_of_mem_erase (Finset.mem_filter.mp (bU hb)).1),?_⟩
        intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with ea|ha' <;> rcases Finset.mem_insert.mp hb with eb|hb'
        · exact (ne (ea.trans eb.symm)).elim
        · exact ea ▸ (Finset.mem_filter.mp (bU hb')).2
        · subst b; exact fun e => (Finset.mem_filter.mp (bU ha')).2 e.symm
        · exact bi ha' hb' ne
  have dis : Disjoint (setsOn G (S.erase v)) ((setsOn G U).image (insert v)) := by
    apply Finset.disjoint_left.mpr
    rintro A ha hb
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.notMem_erase v S ((belongs G).mp ha |>.1 (Finset.mem_insert_self ..))
  rw [polyOn,split,Finset.sum_union dis,Finset.sum_image]
  · unfold polyOn; rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro A ha
    rw [Finset.card_insert_of_notMem (nmem _ ha),pow_succ]; ring
  · intro A ha B hb eq
    simpa [Finset.erase_insert (nmem _ ha),Finset.erase_insert (nmem _ hb)] using congrArg (fun s : Finset V => s.erase v) eq

theorem polyOn_union {A B : Finset V} (dis : Disjoint A B)
    (cut : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    polyOn G (A∪B) = polyOn G A*polyOn G B := by
  classical
  unfold polyOn; rw [Finset.sum_mul_sum]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun (p : Finset V × Finset V) _ => p.1∪p.2)
  · rintro ⟨s,t⟩ hp
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    obtain ⟨sa,si⟩ := (belongs G).mp hs
    obtain ⟨tb,ti⟩ := (belongs G).mp ht
    apply (belongs G).mpr
    refine ⟨Finset.union_subset_union sa tb, ?_⟩
    intro a ha b hb ne
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact si ha hb ne
    · exact cut a (sa ha) b (tb hb)
    · exact fun adj => cut _ (sa hb) _ (tb ha) adj.symm
    · exact ti ha hb ne
  · rintro ⟨s,t⟩ hp ⟨q,r⟩ hp' e
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    obtain ⟨hq,hr⟩ := Finset.mem_product.mp hp'
    have recover {u v : Finset V} (hu : u ∈ setsOn G A) (hv : v ∈ setsOn G B) :
        ((u∪v)∩A,(u∪v)∩B)=(u,v) := by
      obtain ⟨ua,_⟩ := (belongs G).mp hu
      obtain ⟨vb,_⟩ := (belongs G).mp hv
      ext a <;> simp only [Finset.mem_inter,Finset.mem_union] <;>
        grind [Finset.disjoint_left.mp dis]
    exact (recover hs ht).symm.trans ((congrArg (fun T => (T∩A,T∩B)) e).trans (recover hq hr))
  · intro T hT
    obtain ⟨sub,ind⟩ := (belongs G).mp hT
    refine ⟨(T∩A,T∩B),Finset.mem_product.mpr ⟨(belongs G).mpr ⟨Finset.inter_subset_right,
      ind.mono Finset.inter_subset_left⟩,(belongs G).mpr ⟨Finset.inter_subset_right,ind.mono Finset.inter_subset_left⟩⟩,?_⟩
    ext a; simp; grind
  · rintro ⟨s,t⟩ hp
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    rw [Finset.card_union_of_disjoint (dis.mono ((belongs G).mp hs).1 ((belongs G).mp ht).1),pow_add]

end
end ZZUnimodalityProof
