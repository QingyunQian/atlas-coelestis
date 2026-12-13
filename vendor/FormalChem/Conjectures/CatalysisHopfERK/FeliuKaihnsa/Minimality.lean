import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Defs

namespace CatalysisHopfERK.FeliuKaihnsa
open ChemPaperLib.Kinetics Submodule
noncomputable section

theorem four_channels_needed {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {Y : S} {f r o : R} (H : IsIsolatedIntermediateMotif N Y f r o)
    {k : Rates R} {x : S → ℝ} (hk : PosRates k) (he : N.IsPosEquilibrium k x)
    (hd : 2 ≤ Module.finrank ℝ N.stoichSubspace) : 4 ≤ Fintype.card R := by
  classical
  by_contra! hcard
  obtain ⟨hfr,hfo,hro⟩ := H.distinct
  have all3 : (Finset.univ : Finset R) = {f,r,o} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [hfr,hfo,hro] using Nat.le_of_lt_succ hcard
  have hr : N.rxnVec r = -N.rxnVec f := by
    funext i
    simp [ReactionNetwork.rxnVec,H.endpoints]
  let F := flux N k x
  have hf : N.rxnVec f ∈ ℝ ∙ N.rxnVec f := mem_span_singleton_self _
  have hv := (flux_pos N hk he.1 o).ne'
  have ho : N.rxnVec o ∈ ℝ ∙ N.rxnVec f := by
    apply mem_span_singleton.mpr
    refine ⟨(F r - F f) / F o,?_⟩
    funext i
    have hb := equilibrium_balance N he i
    rw [all3] at hb
    simp [hfr,hfo,hro,hr] at hb
    change (F r-F f)/F o * N.rxnVec f i = N.rxnVec o i
    field_simp [show F o ≠ 0 from hv]
    dsimp [F]
    linarith only [hb,show (flux N k x r - flux N k x f)*N.rxnVec f i =
      flux N k x r*N.rxnVec f i - flux N k x f*N.rxnVec f i by ring,
      mul_comm (N.rxnVec o i) (flux N k x o)]
  have hle : N.stoichSubspace ≤ ℝ ∙ N.rxnVec f := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj := Finset.mem_univ j
    rw [all3] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hf
    · exact hr ▸ Submodule.neg_mem _ hf
    · exact ho
  have h1 : Module.finrank ℝ (ℝ ∙ N.rxnVec f) ≤ 1 :=
    (finrank_span_le_card ({N.rxnVec f} : Set (S → ℝ))).trans (by simp)
  exact (by omega : ¬ 2 ≤ 1) (hd.trans ((Submodule.finrank_mono hle).trans h1))

theorem removal_preserves_stoich {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {Y : S} {f r o : R} (H : IsIsolatedIntermediateMotif N Y f r o) :
    (removeReaction N r).stoichSubspace = N.stoichSubspace := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨j.val,rfl⟩
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = r
    · subst j
      have h : N.rxnVec r = -N.rxnVec f := by
        ext i
        simp [ReactionNetwork.rxnVec,H.endpoints]
      rw [h]
      exact Submodule.neg_mem _ (subset_span ⟨⟨f,H.distinct.1⟩,rfl⟩)
    · exact subset_span ⟨⟨j,hj⟩,rfl⟩

end
end CatalysisHopfERK.FeliuKaihnsa
