import Mathlib
import ChemPaperLib.Dynamics.Flow

namespace Papers.ComplexBalancedGAC.Core

open ChemPaperLib.Dynamics Set Filter
open scoped Topology
noncomputable section

variable {S : Type*} [Fintype S] {x : ℝ → S → ℝ} {energy diss : (S → ℝ) → ℝ}

/-- On a compact orbit, bounded speed makes the dissipation uniformly continuous.
Compare it with the mean energy loss over a fixed short interval. -/
theorem dissipation_tendsto_zero (h : BoundedSpeedDescent x energy diss) :
    Tendsto (diss ∘ x) atTop (𝓝 0) := by
  let E := energy ∘ x
  let D := diss ∘ x
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (-D t) (Ici 0) t := h.descent t ht
  have hc : ContinuousOn E (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have ha : AntitoneOn E (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht => neg_nonpos.mpr (h.nonneg _ (h.confined t (interior_subset ht))))
  let F (t : ℝ) := E (max t 0)
  have hF : Antitone F := fun t u htu =>
    ha (le_max_right t 0) (le_max_right u 0) (max_le_max_right 0 htu)
  have hB : BddBelow (range F) :=
    ⟨h.lowerBound, fun _ ⟨t, ht⟩ => ht ▸ h.boundedBelow _ (le_max_right t 0)⟩
  have hlim : Tendsto E atTop (𝓝 (⨅ t, F t)) :=
    (tendsto_atTop_ciInf hF hB).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [F, max_eq_left ht])
  have huc : UniformContinuousOn D (Ici 0) :=
    (h.compact.uniformContinuousOn_of_continuous h.continuousDissipation).comp
      h.speed.uniformContinuousOn (fun t ht => h.confined t ht)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  let a := δ / 2
  have ha₀ : 0 < a := half_pos hδ
  have hs : Tendsto (fun t => (E (t + a) - E t) / a) atTop (𝓝 0) := by
    simpa using ((hlim.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).sub hlim).div_const a
  filter_upwards [eventually_ge_atTop (0 : ℝ), Metric.tendsto_nhds.mp hs (ε / 2) (half_pos hε)]
    with t ht hsmall
  obtain ⟨u, huI, heq⟩ := exists_hasDerivAt_eq_slope E (fun v => -D v)
    (lt_add_of_pos_right t ha₀) (hc.mono (fun v hv => ht.trans hv.1))
    (fun v hv => (hd v (ht.trans hv.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hv.1)))
  rw [add_sub_cancel_left] at heq
  have htu : dist t u < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huI.1)]
    dsimp [a] at huI
    linarith [huI.2]
  have hu' := hu t ht u (ht.trans huI.1.le) htu
  change dist (D t) 0 < ε
  have hu0 : dist (D u) 0 < ε / 2 := by
    simpa [← heq, Real.dist_eq] using hsmall
  linarith [dist_triangle (D t) (D u) 0]

end
end Papers.ComplexBalancedGAC.Core
