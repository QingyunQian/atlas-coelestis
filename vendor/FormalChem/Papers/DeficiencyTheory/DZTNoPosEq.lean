import Papers.DeficiencyTheory.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Papers.DeficiencyTheory.DZTNoPosEq

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Set MeasureTheory
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R) (k : Rates R)

theorem eq_zero_of_deficiency_zero (hδ : N.deficiency = 0) {v : C → ℝ}
    (hr : v ∈ LinearMap.range N.incidenceMap) (hz : N.complexMap v = 0) : v = 0 := by
  have h : v ∈ LinearMap.ker N.complexMap ⊓ LinearMap.range N.incidenceMap := ⟨hz, hr⟩
  rwa [Submodule.finrank_eq_zero.mp hδ, Submodule.mem_bot] at h

theorem dzt_posEquilibrium_isComplexBalanced (hδ : N.deficiency = 0) {x : S → ℝ}
    (hx : N.IsPosEquilibrium k x) : N.IsComplexBalanced k x :=
  ⟨hx.1, eq_zero_of_deficiency_zero N hδ ⟨_, rfl⟩ hx.2⟩

omit [DecidableEq S] in
theorem monomial_pos {x : S → ℝ} (hx : IsPos x) (y : S → ℕ) : 0 < monomial y x :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

omit [DecidableEq S] in
theorem monomial_continuous (y : S → ℕ) : Continuous (monomial y) := by
  unfold monomial
  fun_prop

/-- Summing a circulation against any vertex potential cancels all edge differences. -/
theorem circulation_sum {w : R → ℝ} (hw : N.incidenceMap w = 0) (p : C → ℝ) :
    ∑ r, w r * (p (N.target r) - p (N.source r)) = 0 := by
  let L := ReactionNetwork.columnMap p
  have h := congrArg L hw
  change L (∑ r, w r • N.incidenceColumn r) = L 0 at h
  simpa [map_sum, ReactionNetwork.incidenceColumn, smul_eq_mul, L] using h

theorem weaklyReversible_of_circulation {w : R → ℝ} (hw : ∀ r, 0 < w r)
    (hb : N.incidenceMap w = 0) : N.IsWeaklyReversible := by
  classical
  intro r
  by_contra h
  let p (c : C) : ℝ := if N.Reaches (N.target r) c then 1 else 0
  have hn (e : R) : 0 ≤ w e * (p (N.target e) - p (N.source e)) := by
    apply mul_nonneg (hw e).le
    by_cases hs : N.Reaches (N.target r) (N.source e)
    · have ht := hs.tail (show N.HasEdge (N.source e) (N.target e) from ⟨e, rfl, rfl⟩)
      simp [p, hs, ht]
    · simp [p, hs]; split <;> norm_num
  have hpos : 0 < w r * (p (N.target r) - p (N.source r)) := by
    simpa [p, h, Relation.ReflTransGen.refl] using hw r
  exact (Finset.sum_pos' (fun e _ => hn e) ⟨r, Finset.mem_univ _, hpos⟩).ne'
    (circulation_sum N hb p)

theorem dzt_not_weaklyReversible_no_posEquilibrium
    (_hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : ¬ N.IsWeaklyReversible) : ¬ ∃ x, N.IsPosEquilibrium k x := by
  rintro ⟨x, hx⟩
  have hb := dzt_posEquilibrium_isComplexBalanced N k hδ hx
  exact hN (weaklyReversible_of_circulation N
    (w := fun r => k r * monomial (N.complexVec (N.source r)) x)
    (fun r => mul_pos (hk r) (monomial_pos hx.1 _)) hb.2)

/-- Integration over a period yields a positive vector in the Laplacian kernel. -/
theorem periodic_kernel (hδ : N.deficiency = 0) {x : ℝ → S → ℝ}
    (hx : IsPositivePeriodicSolution N k x) :
    ∃ b : C → ℝ, IsPos b ∧ N.laplacian k b = 0 := by
  obtain ⟨hs, hp, T, hT, hper⟩ := hx
  let z (t : ℝ) (c : C) := monomial (N.complexVec c) (x t)
  have hc : ContinuousOn x (Icc 0 T) := fun t ht =>
    ((hs.1.2 t ht.1).continuousWithinAt).mono (fun _ h => h.1)
  have hzc : ContinuousOn z (Icc 0 T) := continuousOn_pi.mpr fun c =>
    (monomial_continuous _).comp_continuousOn hc
  have hi := hzc.intervalIntegrable_of_Icc hT.le (μ := volume)
  let b := ∫ t in (0 : ℝ)..T, z t
  refine ⟨b, ?_, eq_zero_of_deficiency_zero N hδ ⟨_, rfl⟩ ?_⟩
  · intro c
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C => ℝ) c
    change 0 < L b
    rw [show L b = ∫ t in (0 : ℝ)..T, L (z t) from (L.intervalIntegral_comp_comm hi).symm]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((L.continuous.comp_continuousOn hzc).intervalIntegrable_of_Icc hT.le)
      (fun t ht => monomial_pos (hp t ht.1.le) _) hT
  · let L := (N.complexMap.comp (N.laplacian k)).toContinuousLinearMap
    change L b = 0
    rw [show L b = ∫ t in (0 : ℝ)..T, L (z t) from (L.intervalIntegral_comp_comm hi).symm]
    change (∫ t in (0 : ℝ)..T, N.massActionVF k (x t)) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hc
      (fun t ht => hs.2 t ht.1)
      ((L.continuous.comp_continuousOn hzc).intervalIntegrable_of_Icc hT.le)]
    simp [show x T = x 0 by simpa using hper 0 le_rfl]

theorem dzt_not_weaklyReversible_no_posPeriodic
    (_hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : ¬ N.IsWeaklyReversible) : ¬ HasPositivePeriodicSolution N k := by
  rintro ⟨x, hx⟩
  obtain ⟨b, hp, hb⟩ := periodic_kernel N k hδ hx
  exact hN (weaklyReversible_of_circulation N (w := fun r => k r * b (N.source r))
    (fun r => mul_pos (hk r) (hp _)) hb)

end
end Papers.DeficiencyTheory.DZTNoPosEq
