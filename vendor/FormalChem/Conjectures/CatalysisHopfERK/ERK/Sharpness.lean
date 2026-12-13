import Conjectures.CatalysisHopfERK.ERK.StableWitnesses

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics
noncomputable section

theorem full_witness_in_class : ∃ (x₀ : State) (x : Fin 5 → State),
    IsPos x₀ ∧ totals x₀ = (107/25,37/10,1) ∧ Function.Injective x ∧
    (∀ i, erkFullNet.PosCompatClass x₀ (x i) ∧ erkFullNet.IsPosEquilibrium FullWitness.rates (x i)) ∧
    (∀ i, i.val % 2 = 0 → IsHurwitzStable erkFullNet FullWitness.rates (x i)) := by
  obtain ⟨x,hi,h⟩ := FullWitness.stable_witness
  refine ⟨x 0,x,(h 0).1.1,(h 0).2.1,hi,fun i => ?_,fun i => (h i).2.2⟩
  exact ⟨⟨(h i).1.1,(erkFull_compat _ _).2 ((h i).2.1.trans (h 0).2.1.symm)⟩,(h i).1⟩

theorem konZero_witness_in_class : ∃ (x₀ : State) (x : Fin 3 → State),
    IsPos x₀ ∧ totals x₀ = (5,7/5,1) ∧ Function.Injective x ∧
    (∀ i, erkKonZeroNet.PosCompatClass x₀ (x i) ∧ erkKonZeroNet.IsPosEquilibrium KonZeroWitness.rates (x i)) ∧
    (∀ i, i.val % 2 = 0 → IsHurwitzStable erkKonZeroNet KonZeroWitness.rates (x i)) := by
  obtain ⟨x,hi,h⟩ := KonZeroWitness.stable_witness
  refine ⟨x 0,x,(h 0).1.1,(h 0).2.1,hi,fun i => ?_,fun i => (h i).2.2⟩
  exact ⟨⟨(h i).1.1,(erkKonZero_compat _ _).2 ((h i).2.1.trans (h 0).2.1.symm)⟩,(h i).1⟩

/-- A family attaining a global counting bound exhausts the set. -/
theorem exhaustive_family {n : ℕ} {x : Fin n → State} {P : State → Prop}
    (hinj : Function.Injective x) (hx : ∀ i, P (x i))
    (hmax : ∀ S : Finset State, (∀ t ∈ S, P t) → S.card ≤ n) :
    ∀ t, P t ↔ ∃ i, t=x i := by
  classical
  intro t
  constructor
  · intro ht
    let S := Finset.univ.image x
    have hcard : S.card = n := by simp [S,Finset.card_image_of_injective _ hinj]
    have hPt : ∀ v ∈ insert t S, P v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ht
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
        exact hx j
    have hm := hmax _ hPt
    have htS : t ∈ S := by
      by_contra h
      rw [Finset.card_insert_of_notMem h,hcard] at hm
      omega
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp htS
    exact ⟨i,he.symm⟩
  · rintro ⟨i,rfl⟩
    exact hx i

end
end CatalysisHopfERK.ERK
