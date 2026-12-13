import Papers.ElectrocatalysisHER_OER.OERKingAltman
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Filter
open scoped BigOperators Topology

namespace Papers.ElectrocatalysisHER_OER

open OERKingAltman ChemPaperLib.Electrochemistry

namespace OERBVParams

variable (s : OERBVParams)

def U (x : ℝ) (i : I) : ℝ :=
  bvForward (s.a i) (s.α i) s.f x

def R (x : ℝ) (i : I) : ℝ :=
  bvReverse (s.b i) (s.α i) s.f x

def P (x : ℝ) : V := oerSteady (s.U x) (s.R x)

abbrev J := oerNetFluxBV s

def Admissible : Prop := ∀ i, 0 ≤ s.α i ∧ s.α i ≤ 1

theorem up (x : ℝ) : Positive (s.U x) :=
  fun i => bvForward_pos (s.a_pos i) _ _ _

theorem rp (x : ℝ) : Positive (s.R x) :=
  fun i => bvReverse_pos (s.b_pos i) _ _ _

theorem pp (x : ℝ) : Positive (s.P x) :=
  treeπ_pos (s.up x) (s.rp x)

theorem prob (x : ℝ) : IsProb (s.P x) :=
  treeπ_isProb (s.up x) (s.rp x)

theorem den (x : ℝ) : 0 < oerDenom (s.U x) (s.R x) :=
  denom_pos (s.up x) (s.rp x)

theorem edge_eq (x : ℝ) (i : I) :
    s.U x i * s.P x i - s.R x i * s.P x (i + 1) = s.J x :=
  stationary_flux (s.up x) (s.rp x) i

private theorem rateD (a k x : ℝ) :
    HasDerivAt (fun t => a * Real.exp (k * t))
      (k * (a * Real.exp (k * x))) x := by
  apply (((hasDerivAt_const_mul (x := x) k).exp).const_mul a).congr_deriv
  ring

theorem uD (x : ℝ) (i : I) :
    HasDerivAt (fun t => s.U t i) (s.α i * s.f * s.U x i) x :=
  rateD _ _ _

theorem rD (x : ℝ) (i : I) :
    HasDerivAt (fun t => s.R t i)
      (-(1 - s.α i) * s.f * s.R x i) x :=
  rateD _ _ _

private theorem weightDiff (x : ℝ) (i : I) :
    DifferentiableAt ℝ (fun t => oerTreeWeight (s.U t) (s.R t) i) x := by
  unfold oerTreeWeight U R bvForward bvReverse
  fun_prop

private theorem denDiff (x : ℝ) :
    DifferentiableAt ℝ (fun t => oerDenom (s.U t) (s.R t)) x := by
  exact DifferentiableAt.fun_sum (fun i _ => s.weightDiff x i)

theorem pDiff (x : ℝ) (i : I) :
    DifferentiableAt ℝ (fun t => s.P t i) x :=
  (s.weightDiff x i).div (s.denDiff x) (s.den x).ne'

theorem jDiff (x : ℝ) : DifferentiableAt ℝ s.J x := by
  change DifferentiableAt ℝ (fun η => oerNetFlux (s.U η) (s.R η)) x
  unfold oerNetFlux
  apply DifferentiableAt.div _ (s.denDiff x) (s.den x).ne'
  simp only [Fin.prod_univ_four, U, R, bvForward, bvReverse]
  fun_prop

-- A vector of sum zero cannot send every nonnegative coordinate
-- to a strictly positive successor on a four-cycle.
private theorem no_strict_cycle (w : V) (hs : (∑ i, w i) = 0)
    (step : ∀ i, 0 ≤ w i → 0 < w (i + 1)) : False := by
  rw [Fin.sum_univ_four] at hs
  have a : 0 ≤ w 0 → 0 < w 1 := step 0
  have b : 0 ≤ w 1 → 0 < w 2 := step 1
  have c : 0 ≤ w 2 → 0 < w 3 := step 2
  have d : 0 ≤ w 3 → 0 < w 0 := step 3
  by_cases h₀ : 0 ≤ w 0
  · have h₁ := a h₀
    have h₂ := b h₁.le
    have h₃ := c h₂.le
    linarith
  · have h₃ : w 3 < 0 := by
      by_contra! h
      exact h₀ (d h).le
    have h₂ : w 2 < 0 := by
      by_contra! h
      linarith [c h]
    have h₁ : w 1 < 0 := by
      by_contra! h
      linarith [b h]
    linarith

theorem deriv_pos (hα : s.Admissible) (x : ℝ) : 0 < deriv s.J x := by
  let w : V := fun i => deriv (fun t => s.P t i) x
  have dw (i : I) : HasDerivAt (fun t => s.P t i) (w i) x :=
    (s.pDiff x i).hasDerivAt
  have hsum : (∑ i, w i) = 0 := by
    have H : HasDerivAt (fun t => ∑ i, s.P t i) (∑ i, w i) x :=
      HasDerivAt.fun_sum (fun i _ => dw i)
    have he : (fun t => ∑ i, s.P t i) = fun _ : ℝ => (1 : ℝ) :=
      funext fun t => (s.prob t).2
    rw [he] at H
    exact H.unique (hasDerivAt_const x 1)
  by_contra! hJ
  apply no_strict_cycle w hsum
  intro i hi
  by_contra! hn
  have H := (((s.uD x i).mul (dw i)).sub
    ((s.rD x i).mul (dw (i + 1))))
  have he : (fun t => s.U t i * s.P t i -
      s.R t i * s.P t (i + 1)) = s.J :=
    funext fun t => s.edge_eq t i
  change HasDerivAt (fun t => s.U t i * s.P t i -
    s.R t i * s.P t (i + 1)) _ x at H
  rw [he] at H
  have H' := H.unique (s.jDiff x).hasDerivAt
  have hui := s.up x i
  have hri := s.rp x i
  have hpi := s.pp x i
  have hpn := s.pp x (i + 1)
  have hf := s.f_pos
  have hα₀ := (hα i).1
  have hα₁ : 0 ≤ 1 - s.α i := sub_nonneg.mpr (hα i).2
  have drive :
      0 < s.α i * s.f * s.U x i * s.P x i +
        (1 - s.α i) * s.f * s.R x i * s.P x (i + 1) := by
    rcases hα₀.eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      positivity
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  nlinarith only [H', hJ, drive, mul_nonneg hui.le hi,
    mul_nonpos_of_nonneg_of_nonpos hri.le hn]

theorem strictMono_flux (hα : s.Admissible) : StrictMono s.J :=
  strictMono_of_deriv_pos (s.deriv_pos hα)

private def threshold (i : I) : ℝ :=
  (Real.log (s.b i) - Real.log (s.a i)) / s.f

private theorem log_gap (x : ℝ) (i : I) :
    Real.log (s.U x i) - Real.log (s.R x i) =
      s.f * x - (Real.log (s.b i) - Real.log (s.a i)) := by
  simp only [U, R, bvForward, bvReverse, Real.log_mul (s.a_pos i).ne' (Real.exp_pos _).ne',
    Real.log_mul (s.b_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem flux_both_signs :
    (∃ x, 0 < s.J x) ∧ (∃ x, s.J x < 0) := by
  obtain ⟨imax, hmax⟩ := Finite.exists_max s.threshold
  obtain ⟨imin, hmin⟩ := Finite.exists_min s.threshold
  constructor
  · let x := s.threshold imax + 1
    have h (i : I) : s.R x i < s.U x i := by
      apply (Real.log_lt_log_iff (s.rp x i) (s.up x i)).mp
      have ht : s.threshold i < x := by dsimp [x]; linarith [hmax i]
      have hh := (div_lt_iff₀ s.f_pos).mp
        (show (Real.log (s.b i) - Real.log (s.a i)) / s.f < x from ht)
      nlinarith only [s.log_gap x i, hh]
    exact ⟨x, div_pos (sub_pos.mpr
      (Finset.prod_lt_prod_of_nonempty₀ (fun i _ => s.rp x i)
        (fun i _ => h i) Finset.univ_nonempty)) (s.den x)⟩
  · let x := s.threshold imin - 1
    have h (i : I) : s.U x i < s.R x i := by
      apply (Real.log_lt_log_iff (s.up x i) (s.rp x i)).mp
      have ht : x < s.threshold i := by dsimp [x]; linarith [hmin i]
      have hh := (lt_div_iff₀ s.f_pos).mp
        (show x < (Real.log (s.b i) - Real.log (s.a i)) / s.f from ht)
      nlinarith only [s.log_gap x i, hh]
    exact ⟨x, div_neg_of_neg_of_pos (sub_neg.mpr
      (Finset.prod_lt_prod_of_nonempty₀ (fun i _ => s.up x i)
        (fun i _ => h i) Finset.univ_nonempty)) (s.den x)⟩

private theorem flux_caps (x : ℝ) (i : I) :
    s.J x ≤ s.U x i ∧ -s.J x ≤ s.R x i := by
  have hp := s.prob x
  have a := mul_le_mul_of_nonneg_left (prob_le_one hp i) (s.up x i).le
  have b := mul_le_mul_of_nonneg_left
    (prob_le_one hp (i + 1)) (s.rp x i).le
  have c := mul_nonneg (s.up x i).le (hp.1 i)
  have d := mul_nonneg (s.rp x i).le (hp.1 (i + 1))
  constructor <;> nlinarith only [s.edge_eq x i, a, b, c, d]

theorem not_monotone_of_outside
    (hout : ∃ i, s.α i < 0 ∨ 1 < s.α i) : ¬ Monotone s.J := by
  rintro hm
  obtain ⟨i, hi | hi⟩ := hout
  · obtain ⟨y, hy⟩ := s.flux_both_signs.1
    have hk : s.α i * s.f < 0 := mul_neg_of_neg_of_pos hi s.f_pos
    have he := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg hk).2
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    have hr : Tendsto (fun x => s.U x i) atTop (𝓝 0) := by
      simpa [U, bvForward, Function.comp_def] using he.const_mul (s.a i)
    have hbound : s.J y ≤ 0 := ge_of_tendsto hr (by
      filter_upwards [eventually_ge_atTop y] with x hx
      exact (hm hx).trans (s.flux_caps x i).1)
    linarith
  · obtain ⟨y, hy⟩ := s.flux_both_signs.2
    have hk : 0 < -(1 - s.α i) * s.f :=
      mul_pos (by linarith) s.f_pos
    have he := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos hk).2
        (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot))
    have hr : Tendsto (fun x => s.R x i) atBot (𝓝 0) := by
      simpa [R, bvReverse, Function.comp_def] using he.const_mul (s.b i)
    have hbound : -s.J y ≤ 0 := ge_of_tendsto hr (by
      filter_upwards [eventually_le_atBot y] with x hx
      exact (neg_le_neg (hm hx)).trans (s.flux_caps x i).2)
    linarith

theorem exists_deriv_neg (hout : ∃ i, s.α i < 0 ∨ 1 < s.α i) :
    ∃ x : ℝ, deriv s.J x < 0 := by
  by_contra! hall
  exact s.not_monotone_of_outside hout
    (monotone_of_deriv_nonneg s.jDiff hall)

end OERBVParams

namespace OERMonotonicity

theorem oer_polarization_strictMono_of_alpha_mem_Icc (p : OERBVParams)
    (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1) :
    (∀ η, ∃ d > 0, HasDerivAt (oerNetFluxBV p) d η) ∧ StrictMono (oerNetFluxBV p) := by
  exact ⟨fun η => ⟨_, p.deriv_pos hα η, (p.jDiff η).hasDerivAt⟩, p.strictMono_flux hα⟩

theorem oer_polarization_ndc_of_alpha_not_mem_Icc (p : OERBVParams)
    (hα : ∃ i, p.α i < 0 ∨ 1 < p.α i) :
    ∃ η : ℝ, ∃ d < 0, HasDerivAt (oerNetFluxBV p) d η := by
  obtain ⟨η, hd⟩ := p.exists_deriv_neg hα
  exact ⟨η, _, hd, (p.jDiff η).hasDerivAt⟩

end OERMonotonicity
end Papers.ElectrocatalysisHER_OER
