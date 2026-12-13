import Papers.ComplexBalancedGAC.BoundedSpeedDescent
import Papers.ComplexBalancedGAC.PersistenceTransport
import Papers.ComplexBalancedGAC.PositiveEquilibria
import Papers.ComplexBalancedGAC.StoichiometricClass

namespace Papers.ComplexBalancedGAC.GeneralGAC

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Papers.ComplexBalancedGAC.Core Set Filter
open scoped BigOperators Topology NNReal
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

private theorem continuousAt_dissipation (N : ReactionNetwork S C R) (k : Rates R)
    {c y : S → ℝ} (hc : IsPos c) (hy : IsPos y) : ContinuousAt (dissipation N k c) y := by
  have ha (j : C) : ContinuousAt (fun x => activity N c x j) y := by
    unfold activity monomial
    exact ((continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _)).div_const _).continuousAt
  have hl (j : C) : ContinuousAt (fun x => Real.log (activity N c x j)) y := (ha j).log (activity_pos N hc hy j).ne'
  unfold dissipation phi
  apply tendsto_finsetSum
  intro r _
  exact continuousAt_const.mul ((((ha _).mul ((hl _).sub (hl _))).sub (ha _)).add (ha _))

theorem general_complex_balanced_gac (N : ReactionNetwork S C R)
    (k : Rates R) (x₀ : S → ℝ) (hk : PosRates k)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀) :
    Papers.ComplexBalancedGAC.ComplexBalancedGACAt N k x₀ := by
  obtain ⟨c, _, hc⟩ := hcb
  obtain ⟨x, K, hs, hK, hpos, hconf⟩ := persistent_solution N hk (weaklyReversible N hk hc) hx₀
  have hxpos (t : ℝ) (ht : 0 ≤ t) : IsPos (x t) := hpos _ (hconf t ht)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (smooth_vf N k).continuous.continuousOn
  have hD := dissipation_tendsto_zero (x := x) (energy := hornJacksonEnergy c)
    (diss := dissipation N k c) {
      compactSet := K
      compact := hK
      confined := hconf
      speedBound := Real.toNNReal M
      speed := (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hs.1.2
        (fun t ht => show ‖N.massActionVF k (x t)‖ ≤ (M.toNNReal : ℝ) from
          (hM _ (hconf t ht)).trans (Real.le_coe_toNNReal _))
      continuousDissipation := fun y hy => (continuousAt_dissipation N k hc.1 (hpos y hy)).continuousWithinAt
      nonneg := fun y hy => dissipation_nonneg N hk hc.1 (hpos y hy)
      lowerBound := 0
      boundedBelow := fun t ht => hornJacksonEnergy_nonneg hc.1 (fun i => (hxpos t ht i).le)
      descent := fun t ht => energy_hasDerivWithinAt N hc hs.1 ht (hxpos t ht) }
  have hmem : ∀ᶠ t in atTop, x t ∈ K := (eventually_ge_atTop (0 : ℝ)).mono (fun t ht => hconf t ht)
  have hcluster (y : S → ℝ) (hy : y ∈ K) (hp : MapClusterPt y atTop x) :
      N.PosCompatClass x₀ y ∧ N.IsComplexBalanced k y := by
    obtain ⟨t, hxy, ht⟩ := hp.exists_seq_tendsto
    have hypos := hpos y hy
    refine ⟨⟨hypos, (affineClass_closed N x₀).mem_of_tendsto hxy ?_⟩,
      (zero_iff_balanced N hk hc hypos).mp ?_⟩
    · filter_upwards [ht.eventually_ge_atTop 0] with n hn using trajectory_mem N hs.1 hn
    · exact tendsto_nhds_unique ((continuousAt_dissipation N k hc.1 hypos).tendsto.comp hxy)
        (hD.comp ht)
  obtain ⟨y, hy, hp⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  obtain ⟨hyclass, hycb⟩ := hcluster y hy hp
  have unique (z) (hz : N.PosCompatClass x₀ z ∧ N.IsComplexBalanced k z) : z = y :=
    unique_in_class N hk hz.2 hycb hz.1 hyclass
  have hlim := hK.tendsto_nhds_of_unique_mapClusterPt hmem (fun z hz p => unique z (hcluster z hz p))
  refine ⟨y, ⟨hyclass, hycb⟩, unique, ⟨x, hs⟩, ?_, fun _ _ => forward_unique N⟩
  intro u hu
  have he := forward_unique N hs hu
  exact ⟨fun t ht => he ht ▸ hxpos t ht,
    hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => he ht)⟩

end
end Papers.ComplexBalancedGAC.GeneralGAC
