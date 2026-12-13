import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory Set
open scoped BigOperators Interval

noncomputable section

def band (l h : ℝ) : ℝ → ℝ := (Icc l h).indicator (fun _ => 1)

def bandOverlap (k lo hi : ℝ) : ℝ :=
  if lo < hi then ∫ t in lo..hi, Real.sinc (k*t) else 0

/-- Independent bins at the two endpoints give a cross term, including touching and empty bins. -/
theorem band_overlap_integral {a b l h L H : ℝ} (ha : 0 ≤ a)
    (hl : 0 < l) (hh : 0 < h) (hL : 0 < L) (hH : 0 < H) (k : ℝ) :
    let F := fun t : ℝ => band l h (a/t) * band L H (b/t) * Real.sinc (k*t)
    IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) =
      bandOverlap k (max (a/h) (b/H)) (min (a/l) (b/L)) := by
  intro F
  let lo := max (a/h) (b/H)
  let hi := min (a/l) (b/L)
  let G := (Icc lo hi).indicator (fun t => Real.sinc (k*t))
  have eq : F =ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have pos : 0 < t := ht
    have iff' : a/t ∈ Icc l h ∧ b/t ∈ Icc L H ↔ t ∈ Icc lo hi := by
      simp only [mem_Icc, le_div_iff₀ pos, div_le_iff₀ pos, lo, hi, max_le_iff, le_min_iff,
        div_le_iff₀ hh, div_le_iff₀ hH, le_div_iff₀ hl, le_div_iff₀ hL]
      simp only [mul_comm t]
      tauto
    by_cases hmem : t ∈ Icc lo hi
    · obtain ⟨h1,h2⟩ := iff'.2 hmem
      simp [F,G,band,hmem,h1,h2]
    · rcases not_and_or.mp (fun h => hmem (iff'.1 h)) with h1 | h2 <;> simp [F,G,band, *]
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Icc).2
    ((by fun_prop : Continuous (fun t : ℝ => Real.sinc (k*t))).continuousOn.integrableOn_Icc)
  refine ⟨hG.integrableOn.congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, ← integral_Ici_eq_integral_Ioi]
  dsimp only [G]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (show Icc lo hi ⊆ Ici 0 from
    fun _ ht => (div_nonneg ha hh.le).trans ((le_max_left _ _).trans ht.1)), integral_Icc_eq_integral_Ioc]
  change _ = if lo < hi then _ else _
  split_ifs with hlt
  · exact (intervalIntegral.integral_of_le hlt.le).symm
  · simp [Ioc_eq_empty_of_le (le_of_not_gt hlt)]

def stepProfile {ι : Type*} (S : Finset ι) (l h v : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ S, v i * band (l i) (h i) u

theorem stepProfile_integral {ι : Type*} (S : Finset ι) (l h v : ι → ℝ)
    (hl : ∀ i ∈ S, 0 < l i) (hh : ∀ i ∈ S, 0 < h i) {a : ℝ} (ha : 0 ≤ a) (b k : ℝ) :
    (∫ t in Ioi (0:ℝ), stepProfile S l h v (a/t) * stepProfile S l h v (b/t) * Real.sinc (k*t)) =
      ∑ i ∈ S, ∑ j ∈ S, (v i * v j) *
        bandOverlap k (max (a/h i) (b/h j)) (min (a/l i) (b/l j)) := by
  let F (i j : ι) (t : ℝ) := band (l i) (h i) (a/t) * band (l j) (h j) (b/t) * Real.sinc (k*t)
  have hf (i j) (hi : i ∈ S) (hj : j ∈ S) := band_overlap_integral (b := b) ha
    (hl i hi) (hh i hi) (hl j hj) (hh j hj) k
  have he (t : ℝ) : stepProfile S l h v (a/t) * stepProfile S l h v (b/t) * Real.sinc (k*t) =
      ∑ i ∈ S, ∑ j ∈ S, v i * v j * F i j t := by
    simp only [stepProfile,Finset.sum_mul,Finset.mul_sum,F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hI (i j) (hi : i ∈ S) (hj : j ∈ S) :
      IntegrableOn (fun t => (v i*v j)*F i j t) (Ioi 0) := (hf i j hi hj).1.const_mul _
  rw [integral_finsetSum S (fun i hi => integrable_finsetSum S (fun j hj => hI i j hi hj))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum S (fun j hj => hI i j hi hj)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, (hf i j hi hj).2]

end
end PerdewSunFx
