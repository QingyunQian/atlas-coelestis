import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Pi
import Math.SCV.Analysis.BochnerTube

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
namespace Bochner
open Complex.HadamardThreeLines

lemma LShapeConvexHull_subset_box {r R : ℝ} (hR : r < R) :
    LShapeConvexHull r R ⊆ {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < R} :=
  convexHull_min (LShape_subset_box hR) (convex_box R)

lemma mem_LShapeConvexHull_bounds {r R : ℝ} (hR : r < R)
    {y : Fin 2 → ℝ} (hy : y ∈ LShapeConvexHull r R) :
    0 < y 0 ∧ y 0 < R ∧ 0 < y 1 ∧ y 1 < R := by
  have h := LShapeConvexHull_subset_box hR hy
  exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩

lemma LShape_subset_sum_lt {r R : ℝ} :
    LShape r R ⊆ {x : Fin 2 → ℝ | x 0 + x 1 < r + R} := by
  intro x hx
  dsimp
  rcases hx with ⟨h0, h0r, h1, h1R⟩ | ⟨h0, h0R, h1, h1r⟩
  · linarith
  · linarith

lemma convex_halfspace_sum (c : ℝ) :
    Convex ℝ {x : Fin 2 → ℝ | x 0 + x 1 < c} := by
  intro x hx y hy a b ha hb hab
  dsimp at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · have : b = 1 := by linarith
    subst this
    linarith
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have : a = 1 := by linarith
      subst this
      linarith
    · have h_ax : a * (x 0 + x 1) < a * c := mul_lt_mul_of_pos_left hx ha_pos
      have h_by : b * (y 0 + y 1) < b * c := mul_lt_mul_of_pos_left hy hb_pos
      have h_sum : a * (x 0 + x 1) + b * (y 0 + y 1) < c := by
        calc a * (x 0 + x 1) + b * (y 0 + y 1)
          _ < a * c + b * c := add_lt_add h_ax h_by
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
      have h_eq : a * x 0 + b * y 0 + (a * x 1 + b * y 1) =
          a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
      linarith

lemma mem_LShapeConvexHull_sum_lt {r R : ℝ}
    {y : Fin 2 → ℝ} (hy : y ∈ LShapeConvexHull r R) :
    y 0 + y 1 < r + R := by
  have h := convexHull_min LShape_subset_sum_lt (convex_halfspace_sum (r + R))
  exact h hy

lemma lshape_quadrant1_point {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {y' : Fin 2 → ℝ} (hy' : y' ∈ LShapeConvexHull r R) :
    ∃ y ∈ LShape r R, ∃ δ > 0, ∀ ξ : Fin 2 → ℝ,
      0 ≤ ξ 0 → 0 ≤ ξ 1 → (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1 ≤ -δ * (ξ 0 + ξ 1) := by
  have ⟨hy'0_pos, hy'0_R, hy'1_pos, hy'1_R⟩ := mem_LShapeConvexHull_bounds hR hy'
  let δ := min (y' 0 / 2) (min (y' 1 / 2) (r / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  let y : Fin 2 → ℝ := fun _ => δ
  have hy_LS : y ∈ LShape r R := by
    unfold LShape
    left
    have hδ_lt_r : δ < r := by
      have : δ ≤ r / 2 := by
        dsimp [δ]
        exact min_le_of_right_le (min_le_right _ _)
      linarith
    have hδ_lt_R : δ < R := hδ_lt_r.trans hR
    exact ⟨hδ_pos, hδ_lt_r, hδ_pos, hδ_lt_R⟩
  refine ⟨y, hy_LS, δ, hδ_pos, ?_⟩
  intro ξ hξ0 hξ1
  have hy0_le : y 0 - y' 0 ≤ -δ := by
    dsimp [y, δ]
    have : min (y' 0 / 2) (min (y' 1 / 2) (r / 2)) ≤ y' 0 / 2 := min_le_left _ _
    linarith
  have hy1_le : y 1 - y' 1 ≤ -δ := by
    dsimp [y, δ]
    have : min (y' 0 / 2) (min (y' 1 / 2) (r / 2)) ≤ y' 1 / 2 :=
      min_le_of_right_le (min_le_left _ _)
    linarith
  calc (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1
    _ ≤ (-δ) * ξ 0 + (-δ) * ξ 1 := by
      gcongr
    _ = -δ * (ξ 0 + ξ 1) := by ring

lemma lshape_quadrant2_point {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {y' : Fin 2 → ℝ} (hy' : y' ∈ LShapeConvexHull r R) :
    ∃ y ∈ LShape r R, ∃ δ > 0, ∀ ξ : Fin 2 → ℝ,
      ξ 0 ≤ 0 → 0 ≤ ξ 1 → (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1 ≤ -δ * (-ξ 0 + ξ 1) := by
  have ⟨hy'0_pos, hy'0_R, hy'1_pos, hy'1_R⟩ := mem_LShapeConvexHull_bounds hR hy'
  let δ := min ((R - y' 0) / 4) (min (y' 1 / 2) (r / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have : 0 < R - y' 0 := by linarith
    positivity
  let y : Fin 2 → ℝ := ![y' 0 + 2 * δ, δ]
  have hy0_val : y 0 = y' 0 + 2 * δ := rfl
  have hy1_val : y 1 = δ := rfl
  have hy_LS : y ∈ LShape r R := by
    unfold LShape
    right
    have hδ_le1 : δ ≤ (R - y' 0) / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ r / 2 := min_le_of_right_le (min_le_right _ _)
    have hy0_lt : y 0 < R := by
      rw [hy0_val]
      linarith
    have hy0_gt : 0 < y 0 := by
      rw [hy0_val]
      linarith
    have hy1_lt : y 1 < r := by
      rw [hy1_val]
      linarith
    exact ⟨hy0_gt, hy0_lt, hy1_val.symm ▸ hδ_pos, hy1_lt⟩
  refine ⟨y, hy_LS, δ, hδ_pos, ?_⟩
  intro ξ hξ0 hξ1
  have hy0_ge : δ ≤ y 0 - y' 0 := by
    rw [hy0_val]
    linarith
  have hy1_le : y 1 - y' 1 ≤ -δ := by
    rw [hy1_val]
    have : δ ≤ y' 1 / 2 := min_le_of_right_le (min_le_left _ _)
    linarith
  have h_term0 : (y 0 - y' 0) * ξ 0 ≤ δ * ξ 0 := by
    nlinarith
  have h_term1 : (y 1 - y' 1) * ξ 1 ≤ (-δ) * ξ 1 := by
    nlinarith
  calc (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1
    _ ≤ δ * ξ 0 + (-δ) * ξ 1 := add_le_add h_term0 h_term1
    _ = -δ * (-ξ 0 + ξ 1) := by ring

lemma lshape_quadrant4_point {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {y' : Fin 2 → ℝ} (hy' : y' ∈ LShapeConvexHull r R) :
    ∃ y ∈ LShape r R, ∃ δ > 0, ∀ ξ : Fin 2 → ℝ,
      0 ≤ ξ 0 → ξ 1 ≤ 0 → (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1 ≤ -δ * (ξ 0 - ξ 1) := by
  have ⟨hy'0_pos, hy'0_R, hy'1_pos, hy'1_R⟩ := mem_LShapeConvexHull_bounds hR hy'
  let δ := min (y' 0 / 2) (min ((R - y' 1) / 4) (r / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have : 0 < R - y' 1 := by linarith
    positivity
  let y : Fin 2 → ℝ := ![δ, y' 1 + 2 * δ]
  have hy0_val : y 0 = δ := rfl
  have hy1_val : y 1 = y' 1 + 2 * δ := rfl
  have hy_LS : y ∈ LShape r R := by
    unfold LShape
    left
    have hδ_le1 : δ ≤ r / 2 := min_le_of_right_le (min_le_right _ _)
    have hδ_le2 : δ ≤ (R - y' 1) / 4 := min_le_of_right_le (min_le_left _ _)
    have hy0_lt : y 0 < r := by
      rw [hy0_val]
      linarith
    have hy1_gt : 0 < y 1 := by
      rw [hy1_val]
      linarith
    have hy1_lt : y 1 < R := by
      rw [hy1_val]
      linarith
    exact ⟨hy0_val.symm ▸ hδ_pos, hy0_lt, hy1_gt, hy1_lt⟩
  refine ⟨y, hy_LS, δ, hδ_pos, ?_⟩
  intro ξ hξ0 hξ1
  have hy0_le : y 0 - y' 0 ≤ -δ := by
    rw [hy0_val]
    have : δ ≤ y' 0 / 2 := min_le_left _ _
    linarith
  have hy1_ge : δ ≤ y 1 - y' 1 := by
    rw [hy1_val]
    linarith
  have h_term0 : (y 0 - y' 0) * ξ 0 ≤ (-δ) * ξ 0 := by
    nlinarith
  have h_term1 : (y 1 - y' 1) * ξ 1 ≤ δ * ξ 1 := by
    nlinarith
  calc (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1
    _ ≤ (-δ) * ξ 0 + δ * ξ 1 := add_le_add h_term0 h_term1
    _ = -δ * (ξ 0 - ξ 1) := by ring

lemma lshape_quadrant3_point {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {y' : Fin 2 → ℝ} (hy' : y' ∈ LShapeConvexHull r R) :
    ∃ y₁ ∈ LShape r R, ∃ y₂ ∈ LShape r R, ∃ δ > 0, ∀ ξ : Fin 2 → ℝ,
      ξ 0 ≤ 0 → ξ 1 ≤ 0 →
        ((y₁ 0 - y' 0) * ξ 0 + (y₁ 1 - y' 1) * ξ 1 ≤ -δ * (-ξ 0 - ξ 1) ∨
         (y₂ 0 - y' 0) * ξ 0 + (y₂ 1 - y' 1) * ξ 1 ≤ -δ * (-ξ 0 - ξ 1)) := by
  have ⟨hy'0_pos, hy'0_R, hy'1_pos, hy'1_R⟩ := mem_LShapeConvexHull_bounds hR hy'
  have h_sum := mem_LShapeConvexHull_sum_lt hy'
  let rem := r + R - (y' 0 + y' 1)
  have h_rem_pos : 0 < rem := by linarith
  have h_rem_eq : y' 0 + y' 1 = r + R - rem := by dsimp [rem]; ring
  let ε := min (rem / 8) (min ((R - y' 0) / 4) (min ((R - y' 1) / 4) (r / 6)))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have : 0 < R - y' 0 := by linarith
    have : 0 < R - y' 1 := by linarith
    positivity
  have hε_rem : 4 * ε ≤ rem := by
    have : ε ≤ rem / 8 := min_le_left _ _
    linarith
  have hε_R0 : 2 * ε ≤ R - y' 0 := by
    have : ε ≤ (R - y' 0) / 4 := min_le_of_right_le (min_le_left _ _)
    linarith
  have hε_R1 : 2 * ε ≤ R - y' 1 := by
    have : ε ≤ (R - y' 1) / 4 := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
    linarith
  have hε_r : 3 * ε ≤ r := by
    have : ε ≤ r / 6 := min_le_of_right_le (min_le_of_right_le (min_le_right _ _))
    linarith
  let y₁ : Fin 2 → ℝ := ![r - 2 * ε, R - ε]
  let y₂ : Fin 2 → ℝ := ![R - ε, r - 2 * ε]
  have hy1_LS : y₁ ∈ LShape r R := by
    unfold LShape
    left
    dsimp [y₁]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hy2_LS : y₂ ∈ LShape r R := by
    unfold LShape
    right
    dsimp [y₂]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  let δ := ε / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  refine ⟨y₁, hy1_LS, y₂, hy2_LS, δ, hδ_pos, ?_⟩
  intro ξ hξ0 hξ1
  let u0 := -ξ 0
  let u1 := -ξ 1
  have hu0 : 0 ≤ u0 := by dsimp [u0]; linarith
  have hu1 : 0 ≤ u1 := by dsimp [u1]; linarith
  by_cases h_order : u0 ≤ u1
  · left
    have h_diff1 : ε ≤ y₁ 1 - y' 1 := by
      change ε ≤ R - ε - y' 1
      linarith
    have h_sum1 : ε ≤ (y₁ 0 - y' 0) + (y₁ 1 - y' 1) := by
      change ε ≤ (r - 2 * ε - y' 0) + (R - ε - y' 1)
      linarith
    have h_ineq : δ * (u0 + u1) ≤ (y₁ 0 - y' 0) * u0 + (y₁ 1 - y' 1) * u1 := by
      calc δ * (u0 + u1)
        _ ≤ δ * (2 * u1) := by
          dsimp [δ]
          nlinarith
        _ = ε * u1 := by dsimp [δ]; ring
        _ = ((y₁ 0 - y' 0) + (y₁ 1 - y' 1)) * u0 + (y₁ 1 - y' 1) * (u1 - u0) -
            (((y₁ 0 - y' 0) + (y₁ 1 - y' 1)) - ε) * u0 - ((y₁ 1 - y' 1) - ε) * (u1 - u0) := by ring
        _ ≤ ((y₁ 0 - y' 0) + (y₁ 1 - y' 1)) * u0 + (y₁ 1 - y' 1) * (u1 - u0) := by
          have : 0 ≤ (((y₁ 0 - y' 0) + (y₁ 1 - y' 1)) - ε) * u0 := by nlinarith
          have : 0 ≤ ((y₁ 1 - y' 1) - ε) * (u1 - u0) := by nlinarith
          linarith
        _ = (y₁ 0 - y' 0) * u0 + (y₁ 1 - y' 1) * u1 := by ring
    dsimp [u0, u1] at h_ineq
    linarith
  · right
    have hu_le : u1 ≤ u0 := le_of_not_ge h_order
    have h_diff0 : ε ≤ y₂ 0 - y' 0 := by
      change ε ≤ R - ε - y' 0
      linarith
    have h_sum2 : ε ≤ (y₂ 0 - y' 0) + (y₂ 1 - y' 1) := by
      change ε ≤ (R - ε - y' 0) + (r - 2 * ε - y' 1)
      linarith
    have h_ineq : δ * (u0 + u1) ≤ (y₂ 0 - y' 0) * u0 + (y₂ 1 - y' 1) * u1 := by
      calc δ * (u0 + u1)
        _ ≤ δ * (2 * u0) := by
          dsimp [δ]
          nlinarith
        _ = ε * u0 := by dsimp [δ]; ring
        _ = ((y₂ 0 - y' 0) + (y₂ 1 - y' 1)) * u1 + (y₂ 0 - y' 0) * (u0 - u1) -
            (((y₂ 0 - y' 0) + (y₂ 1 - y' 1)) - ε) * u1 - ((y₂ 0 - y' 0) - ε) * (u0 - u1) := by ring
        _ ≤ ((y₂ 0 - y' 0) + (y₂ 1 - y' 1)) * u1 + (y₂ 0 - y' 0) * (u0 - u1) := by
          have : 0 ≤ (((y₂ 0 - y' 0) + (y₂ 1 - y' 1)) - ε) * u1 := by nlinarith
          have : 0 ≤ ((y₂ 0 - y' 0) - ε) * (u0 - u1) := by nlinarith
          linarith
        _ = (y₂ 0 - y' 0) * u0 + (y₂ 1 - y' 1) * u1 := by ring
    dsimp [u0, u1] at h_ineq
    linarith

lemma bochner_c_eps_local_exp_decay (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y' : Fin 2 → ℝ) (hy' : y' ∈ LShapeConvexHull r R) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ ξ : Fin 2 → ℝ,
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
        ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖ *
        Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1)) ≤
      C * Real.exp (-δ * (|ξ 0| + |ξ 1|)) := by
  rcases lshape_quadrant1_point hr hR hy' with ⟨y1, hy1, δ1, hδ1_pos, hq1⟩
  rcases lshape_quadrant2_point hr hR hy' with ⟨y2, hy2, δ2, hδ2_pos, hq2⟩
  rcases lshape_quadrant4_point hr hR hy' with ⟨y4, hy4, δ4, hδ4_pos, hq4⟩
  rcases lshape_quadrant3_point hr hR hy' with ⟨y3a, hy3a, y3b, hy3b, δ3, hδ3_pos, hq3⟩
  rcases bochner_c_eps_bound_of_y r R hr hR f hf_holo hf_bound ε hε y1 hy1 with
    ⟨C1, hC1_nonneg, h_bd1⟩
  rcases bochner_c_eps_bound_of_y r R hr hR f hf_holo hf_bound ε hε y2 hy2 with
    ⟨C2, hC2_nonneg, h_bd2⟩
  rcases bochner_c_eps_bound_of_y r R hr hR f hf_holo hf_bound ε hε y4 hy4 with
    ⟨C4, hC4_nonneg, h_bd4⟩
  rcases bochner_c_eps_bound_of_y r R hr hR f hf_holo hf_bound ε hε y3a hy3a with
    ⟨C3a, hC3a_nonneg, h_bd3a⟩
  rcases bochner_c_eps_bound_of_y r R hr hR f hf_holo hf_bound ε hε y3b hy3b with
    ⟨C3b, hC3b_nonneg, h_bd3b⟩
  let C := max C1 (max C2 (max C4 (max C3a C3b)))
  have hC_nonneg : 0 ≤ C := le_trans hC1_nonneg (le_max_left _ _)
  let δ := min δ1 (min δ2 (min δ4 δ3))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hC_ge1 : C1 ≤ C := le_max_left _ _
  have hC_ge2 : C2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge4 : C4 ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC_ge3a : C3a ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC_ge3b : C3b ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, δ, hC_nonneg, hδ_pos, ?_⟩
  intro ξ
  let c_norm :=
    ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖
  have h_combine (y : Fin 2 → ℝ) (Cy : ℝ) (hCy : Cy ≤ C)
      (h_bdy : c_norm ≤ Cy * Real.exp (y 0 * ξ 0 + y 1 * ξ 1))
      (h_geom : (y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1 ≤ -δ * (|ξ 0| + |ξ 1|)) :
      c_norm * Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1)) ≤ C * Real.exp (-δ * (|ξ 0| + |ξ 1|)) := by
    calc c_norm * Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1))
      _ ≤ (Cy * Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) * Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1)) := by
        nlinarith [Real.exp_pos (-(y' 0 * ξ 0 + y' 1 * ξ 1))]
      _ = Cy * (Real.exp (y 0 * ξ 0 + y 1 * ξ 1) * Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1))) := by ring
      _ = Cy * Real.exp ((y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1) := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ C * Real.exp (-δ * (|ξ 0| + |ξ 1|)) := by
        have h_exp : Real.exp ((y 0 - y' 0) * ξ 0 + (y 1 - y' 1) * ξ 1) ≤
            Real.exp (-δ * (|ξ 0| + |ξ 1|)) :=
          Real.exp_le_exp.mpr h_geom
        exact mul_le_mul hCy h_exp (Real.exp_pos _).le hC_nonneg
  by_cases h0 : 0 ≤ ξ 0
  · by_cases h1 : 0 ≤ ξ 1
    · have habs0 : |ξ 0| = ξ 0 := abs_of_nonneg h0
      have habs1 : |ξ 1| = ξ 1 := abs_of_nonneg h1
      have hg : (y1 0 - y' 0) * ξ 0 + (y1 1 - y' 1) * ξ 1 ≤ -δ * (|ξ 0| + |ξ 1|) := by
        rw [habs0, habs1]
        have hq := hq1 ξ h0 h1
        have : -δ1 * (ξ 0 + ξ 1) ≤ -δ * (ξ 0 + ξ 1) := by
          have : δ ≤ δ1 := min_le_left _ _
          nlinarith
        linarith
      exact h_combine y1 C1 hC_ge1 (h_bd1 ξ) hg
    · have h1' : ξ 1 ≤ 0 := le_of_not_ge h1
      have habs0 : |ξ 0| = ξ 0 := abs_of_nonneg h0
      have habs1 : |ξ 1| = -ξ 1 := abs_of_nonpos h1'
      have hg : (y4 0 - y' 0) * ξ 0 + (y4 1 - y' 1) * ξ 1 ≤ -δ * (|ξ 0| + |ξ 1|) := by
        have h_sum : |ξ 0| + |ξ 1| = ξ 0 - ξ 1 := by linarith
        rw [h_sum]
        have hq := hq4 ξ h0 h1'
        have : -δ4 * (ξ 0 - ξ 1) ≤ -δ * (ξ 0 - ξ 1) := by
          have : δ ≤ δ4 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          nlinarith
        linarith
      exact h_combine y4 C4 hC_ge4 (h_bd4 ξ) hg
  · have h0' : ξ 0 ≤ 0 := le_of_not_ge h0
    by_cases h1 : 0 ≤ ξ 1
    · have habs0 : |ξ 0| = -ξ 0 := abs_of_nonpos h0'
      have habs1 : |ξ 1| = ξ 1 := abs_of_nonneg h1
      have hg : (y2 0 - y' 0) * ξ 0 + (y2 1 - y' 1) * ξ 1 ≤ -δ * (|ξ 0| + |ξ 1|) := by
        have h_sum : |ξ 0| + |ξ 1| = -ξ 0 + ξ 1 := by linarith
        rw [h_sum]
        have hq := hq2 ξ h0' h1
        have : -δ2 * (-ξ 0 + ξ 1) ≤ -δ * (-ξ 0 + ξ 1) := by
          have : δ ≤ δ2 := le_trans (min_le_right _ _) (min_le_left _ _)
          nlinarith
        linarith
      exact h_combine y2 C2 hC_ge2 (h_bd2 ξ) hg
    · have h1' : ξ 1 ≤ 0 := le_of_not_ge h1
      have habs0 : |ξ 0| = -ξ 0 := abs_of_nonpos h0'
      have habs1 : |ξ 1| = -ξ 1 := abs_of_nonpos h1'
      have h_sum : |ξ 0| + |ξ 1| = -ξ 0 - ξ 1 := by linarith
      rcases hq3 ξ h0' h1' with hq3a | hq3b
      · have hg : (y3a 0 - y' 0) * ξ 0 + (y3a 1 - y' 1) * ξ 1 ≤ -δ * (|ξ 0| + |ξ 1|) := by
          rw [h_sum]
          have : -δ3 * (-ξ 0 - ξ 1) ≤ -δ * (-ξ 0 - ξ 1) := by
            have : δ ≤ δ3 :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            nlinarith
          linarith
        exact h_combine y3a C3a hC_ge3a (h_bd3a ξ) hg
      · have hg : (y3b 0 - y' 0) * ξ 0 + (y3b 1 - y' 1) * ξ 1 ≤ -δ * (|ξ 0| + |ξ 1|) := by
          rw [h_sum]
          have : -δ3 * (-ξ 0 - ξ 1) ≤ -δ * (-ξ 0 - ξ 1) := by
            have : δ ≤ δ3 :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            nlinarith
          linarith
        exact h_combine y3b C3b hC_ge3b (h_bd3b ξ) hg

lemma exp_im_diff_le {z w : Fin 2 → ℂ} {η : ℝ} (hw : w ∈ Metric.closedBall z η) (ξ : Fin 2 → ℝ) :
    -(w 0).im * ξ 0 - (w 1).im * ξ 1 ≤
      -(z 0).im * ξ 0 - (z 1).im * ξ 1 + η * (|ξ 0| + |ξ 1|) := by
  have hw_dist : ‖w - z‖ ≤ η := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hw
  have h_im0 : |(w 0).im - (z 0).im| ≤ η := by
    calc |(w 0).im - (z 0).im|
      _ = |(w 0 - z 0).im| := by rw [sub_im]
      _ ≤ ‖w 0 - z 0‖ := abs_im_le_norm _
      _ ≤ ‖w - z‖ := norm_le_pi_norm (w - z) 0
      _ ≤ η := hw_dist
  have h_im1 : |(w 1).im - (z 1).im| ≤ η := by
    calc |(w 1).im - (z 1).im|
      _ = |(w 1 - z 1).im| := by rw [sub_im]
      _ ≤ ‖w 1 - z 1‖ := abs_im_le_norm _
      _ ≤ ‖w - z‖ := norm_le_pi_norm (w - z) 1
      _ ≤ η := hw_dist
  have h_term0 : (-(w 0).im + (z 0).im) * ξ 0 ≤ η * |ξ 0| := by
    have : -(w 0).im + (z 0).im = -((w 0).im - (z 0).im) := by ring
    rw [this]
    calc -((w 0).im - (z 0).im) * ξ 0
      _ ≤ |-((w 0).im - (z 0).im) * ξ 0| := le_abs_self _
      _ = |(w 0).im - (z 0).im| * |ξ 0| := by rw [abs_mul, abs_neg]
      _ ≤ η * |ξ 0| := mul_le_mul_of_nonneg_right h_im0 (abs_nonneg _)
  have h_term1 : (-(w 1).im + (z 1).im) * ξ 1 ≤ η * |ξ 1| := by
    have : -(w 1).im + (z 1).im = -((w 1).im - (z 1).im) := by ring
    rw [this]
    calc -((w 1).im - (z 1).im) * ξ 1
      _ ≤ |-((w 1).im - (z 1).im) * ξ 1| := le_abs_self _
      _ = |(w 1).im - (z 1).im| * |ξ 1| := by rw [abs_mul, abs_neg]
      _ ≤ η * |ξ 1| := mul_le_mul_of_nonneg_right h_im1 (abs_nonneg _)
  calc -(w 0).im * ξ 0 - (w 1).im * ξ 1
    _ = -(z 0).im * ξ 0 - (z 1).im * ξ 1 +
        ((-(w 0).im + (z 0).im) * ξ 0 + (-(w 1).im + (z 1).im) * ξ 1) := by ring
    _ ≤ -(z 0).im * ξ 0 - (z 1).im * ξ 1 + (η * |ξ 0| + η * |ξ 1|) := by linarith
    _ = -(z 0).im * ξ 0 - (z 1).im * ξ 1 + η * (|ξ 0| + |ξ 1|) := by ring

lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have h_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Ioi 0) := by
    refine h_Ioi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have : |x| = x := abs_of_pos (mem_Ioi.mp hx)
    rw [this]
  have h_Iic : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Iic 0) :=
    integrableOn_exp_mul_Iic hc 0
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0) := by
    refine h_Iic.congr_fun (fun x hx => ?_) measurableSet_Iic
    have : |x| = -x := abs_of_nonpos (mem_Iic.mp hx)
    rw [this, show -c * -x = c * x by ring]
  have h_union : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0 ∪ Ioi 0) :=
    h2.union h1
  have h_univ : (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) = univ := Iic_union_Ioi
  rw [h_univ, integrableOn_univ] at h_union
  exact h_union

lemma integrable_exp_neg_abs_2d (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Fin 2 → ℝ => Real.exp (-c * (|x 0| + |x 1|))) := by
  have h_eq : (fun x : Fin 2 → ℝ => Real.exp (-c * (|x 0| + |x 1|))) =
      (fun p : ℝ × ℝ => Real.exp (-c * |p.1|) * Real.exp (-c * |p.2|)) ∘
      (⇑MeasurableEquiv.finTwoArrow) := by
    ext x
    simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_eq]
  have h_pres := volume_preserving_finTwoArrow ℝ
  have h_emb := (@MeasurableEquiv.finTwoArrow ℝ _).measurableEmbedding
  rw [h_pres.integrable_comp_emb h_emb]
  have h1 : Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := integrable_exp_neg_abs hc
  have h_prod :
      Integrable (fun p : ℝ × ℝ => Real.exp (-c * |p.1|) * Real.exp (-c * |p.2|)) volume :=
    Integrable.mul_prod h1 h1
  exact h_prod

lemma poly_le_exp_half (c : ℝ) (hc : 0 < c) (x : ℝ) :
    |x| + 1 ≤ (2 / c + 1) * Real.exp (c / 2 * |x|) := by
  have h_exp : c / 2 * |x| ≤ Real.exp (c / 2 * |x|) := by
    have : 0 ≤ c / 2 * |x| := by positivity
    linarith [Real.add_one_le_exp (c / 2 * |x|)]
  have h_pos : 0 < c / 2 := by linarith
  have h_one : 1 ≤ Real.exp (c / 2 * |x|) := by
    have : 0 ≤ c / 2 * |x| := by positivity
    exact Real.one_le_exp this
  have h_div : |x| ≤ (2 / c) * Real.exp (c / 2 * |x|) := by
    have h_cancel : (c / 2) * ((2 / c) * Real.exp (c / 2 * |x|)) = Real.exp (c / 2 * |x|) := by
      have : (c / 2) * (2 / c) = 1 := by field_simp
      calc (c / 2) * ((2 / c) * Real.exp (c / 2 * |x|))
        _ = ((c / 2) * (2 / c)) * Real.exp (c / 2 * |x|) := by ring
        _ = 1 * Real.exp (c / 2 * |x|) := by rw [this]
        _ = Real.exp (c / 2 * |x|) := by ring
    have : (c / 2) * |x| ≤ (c / 2) * ((2 / c) * Real.exp (c / 2 * |x|)) := by
      rw [h_cancel]
      exact h_exp
    exact le_of_mul_le_mul_left this h_pos
  have : (2 / c + 1) * Real.exp (c / 2 * |x|) =
      (2 / c) * Real.exp (c / 2 * |x|) + Real.exp (c / 2 * |x|) := by ring
  rw [this]
  linarith

lemma exp_poly_2d_le (c : ℝ) (hc : 0 < c) (ξ : Fin 2 → ℝ) :
    Real.exp (-c * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1) ≤
      (2 / c + 1) ^ 2 * Real.exp (-(c / 2) * (|ξ 0| + |ξ 1|)) := by
  have h0 := poly_le_exp_half c hc (ξ 0)
  have h1 := poly_le_exp_half c hc (ξ 1)
  have h_poly : |ξ 0| + |ξ 1| + 1 ≤ (|ξ 0| + 1) * (|ξ 1| + 1) := by
    nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
  have h_prod : (|ξ 0| + 1) * (|ξ 1| + 1) ≤
      ((2 / c + 1) * Real.exp (c / 2 * |ξ 0|)) * ((2 / c + 1) * Real.exp (c / 2 * |ξ 1|)) := by
    have : 0 ≤ |ξ 0| + 1 := by positivity
    have : 0 ≤ |ξ 1| + 1 := by positivity
    gcongr
  have h_comb : |ξ 0| + |ξ 1| + 1 ≤ (2 / c + 1) ^ 2 * Real.exp (c / 2 * (|ξ 0| + |ξ 1|)) := by
    calc |ξ 0| + |ξ 1| + 1
      _ ≤ ((2 / c + 1) * Real.exp (c / 2 * |ξ 0|)) * ((2 / c + 1) * Real.exp (c / 2 * |ξ 1|)) :=
        h_poly.trans h_prod
      _ = (2 / c + 1) ^ 2 * (Real.exp (c / 2 * |ξ 0|) * Real.exp (c / 2 * |ξ 1|)) := by ring
      _ = (2 / c + 1) ^ 2 * Real.exp (c / 2 * |ξ 0| + c / 2 * |ξ 1|) := by rw [← Real.exp_add]
      _ = (2 / c + 1) ^ 2 * Real.exp (c / 2 * (|ξ 0| + |ξ 1|)) := by ring_nf
  calc Real.exp (-c * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1)
    _ ≤ Real.exp (-c * (|ξ 0| + |ξ 1|)) *
        ((2 / c + 1) ^ 2 * Real.exp (c / 2 * (|ξ 0| + |ξ 1|))) := by
      gcongr
    _ = (2 / c + 1) ^ 2 *
        (Real.exp (-c * (|ξ 0| + |ξ 1|)) * Real.exp (c / 2 * (|ξ 0| + |ξ 1|))) := by ring
    _ = (2 / c + 1) ^ 2 *
        Real.exp (-c * (|ξ 0| + |ξ 1|) + c / 2 * (|ξ 0| + |ξ 1|)) := by rw [← Real.exp_add]
    _ = (2 / c + 1) ^ 2 * Real.exp (-(c / 2) * (|ξ 0| + |ξ 1|)) := by ring_nf

lemma integrable_exp_neg_abs_poly_2d (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Fin 2 → ℝ => Real.exp (-c * (|x 0| + |x 1|)) * (|x 0| + |x 1| + 1)) := by
  have h_bound : Integrable
      (fun x : Fin 2 → ℝ => (2 / c + 1) ^ 2 * Real.exp (-(c / 2) * (|x 0| + |x 1|))) :=
    (integrable_exp_neg_abs_2d (c / 2) (by linarith)).const_mul _
  have h_cont :
      Continuous (fun x : Fin 2 → ℝ => Real.exp (-c * (|x 0| + |x 1|)) * (|x 0| + |x 1| + 1)) := by
    apply Continuous.mul
    · apply Real.continuous_exp.comp
      apply continuous_const.mul
      apply Continuous.add
      · exact (continuous_apply 0).abs
      · exact (continuous_apply 1).abs
    · apply Continuous.add
      · apply Continuous.add
        · exact (continuous_apply 0).abs
        · exact (continuous_apply 1).abs
      · exact continuous_const
  have h_meas : AEStronglyMeasurable
      (fun x : Fin 2 → ℝ => Real.exp (-c * (|x 0| + |x 1|)) * (|x 0| + |x 1| + 1)) volume :=
    h_cont.aestronglyMeasurable
  have h_le : ∀ᵐ x : Fin 2 → ℝ,
      ‖Real.exp (-c * (|x 0| + |x 1|)) * (|x 0| + |x 1| + 1)‖ ≤
        (2 / c + 1) ^ 2 * Real.exp (-(c / 2) * (|x 0| + |x 1|)) := by
    apply ae_of_all
    intro x
    have h_nonneg : 0 ≤ Real.exp (-c * (|x 0| + |x 1|)) * (|x 0| + |x 1| + 1) := by positivity
    rw [Real.norm_of_nonneg h_nonneg]
    exact exp_poly_2d_le c hc x
  exact Integrable.mono' h_bound h_meas h_le

lemma fourier_inversion_integrand_cancel (x y ξ : Fin 2 → ℝ) :
    (↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) : ℂ) *
      Complex.exp (I * ((↑(x 0) + I * ↑(y 0)) * ↑(ξ 0) + (↑(x 1) + I * ↑(y 1)) * ↑(ξ 1))) =
    Complex.exp (I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1))) := by
  have h_exp_real : (↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) : ℂ) =
      Complex.exp (↑(y 0 * ξ 0 + y 1 * ξ 1)) :=
    ofReal_exp (y 0 * ξ 0 + y 1 * ξ 1)
  rw [h_exp_real, ← Complex.exp_add]
  congr 1
  push_cast
  have h_I2 : I ^ 2 = -1 := I_sq
  linear_combination (↑(y 0) * ↑(ξ 0) + ↑(y 1) * ↑(ξ 1)) * h_I2

noncomputable def bochner_F_eps (f : (Fin 2 → ℂ) → ℂ) (ε r _R : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ (ξ : Fin 2 → ℝ),
    (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
    Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))

lemma bochner_fourier_integrand_differentiable (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) :
    Differentiable ℂ
      (fun z : Fin 2 → ℂ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) := by
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.comp Complex.differentiable_exp
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.add
  · exact (differentiable_apply 0).mul (differentiable_const _)
  · exact (differentiable_apply 1).mul (differentiable_const _)

lemma fourier_integrand_deriv0 (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    HasDerivAt (fun w : ℂ => c ξ * Complex.exp (I * (w * ↑(ξ 0) + z 1 * ↑(ξ 1))))
      (c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 0)))) (z 0) := by
  have h1 : HasDerivAt (fun w : ℂ => I * (w * ↑(ξ 0) + z 1 * ↑(ξ 1))) (I * ↑(ξ 0)) (z 0) := by
    have h_inner : HasDerivAt (fun w : ℂ => w * ↑(ξ 0) + z 1 * ↑(ξ 1)) (1 * ↑(ξ 0) + 0) (z 0) := by
      apply HasDerivAt.add
      · exact (hasDerivAt_id (z 0)).mul_const (ξ 0 : ℂ)
      · exact hasDerivAt_const (z 0) (z 1 * (ξ 1 : ℂ))
    have h_inner2 : HasDerivAt (fun w : ℂ => w * ↑(ξ 0) + z 1 * ↑(ξ 1)) (ξ 0 : ℂ) (z 0) := by
      simpa using h_inner
    have h_mul := h_inner2.const_mul I
    simpa [mul_comm] using h_mul
  have h_exp := h1.cexp
  exact h_exp.const_mul (c ξ)

lemma fourier_integrand_deriv1 (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    HasDerivAt (fun w : ℂ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + w * ↑(ξ 1))))
      (c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 1)))) (z 1) := by
  have h1 : HasDerivAt (fun w : ℂ => I * (z 0 * ↑(ξ 0) + w * ↑(ξ 1))) (I * ↑(ξ 1)) (z 1) := by
    have h_inner : HasDerivAt (fun w : ℂ => z 0 * ↑(ξ 0) + w * ↑(ξ 1)) (0 + 1 * ↑(ξ 1)) (z 1) := by
      apply HasDerivAt.add
      · exact hasDerivAt_const (z 1) (z 0 * (ξ 0 : ℂ))
      · exact (hasDerivAt_id (z 1)).mul_const (ξ 1 : ℂ)
    have h_inner2 : HasDerivAt (fun w : ℂ => z 0 * ↑(ξ 0) + w * ↑(ξ 1)) (ξ 1 : ℂ) (z 1) := by
      simpa using h_inner
    have h_mul := h_inner2.const_mul I
    simpa [mul_comm] using h_mul
  have h_exp := h1.cexp
  exact h_exp.const_mul (c ξ)

lemma bochner_fourier_integral_deriv0_of_bound (c : (Fin 2 → ℝ) → ℂ) (z : Fin 2 → ℂ)
    (bound : (Fin 2 → ℝ) → ℝ) (s : Set ℂ) (hs : s ∈ 𝓝 (z 0))
    (hF_meas : ∀ᶠ (w : ℂ) in 𝓝 (z 0),
      AEStronglyMeasurable (fun ξ => c ξ * Complex.exp (I * (w * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume)
    (hF_int : Integrable (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun ξ => c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 0)))) volume)
    (h_bound : ∀ᵐ (ξ : Fin 2 → ℝ), ∀ w ∈ s,
      ‖c ξ * (Complex.exp (I * (w * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 0)))‖ ≤ bound ξ)
    (bound_int : Integrable bound volume) :
    HasDerivAt (fun w : ℂ => ∫ (ξ : Fin 2 → ℝ), c ξ * Complex.exp (I * (w * ↑(ξ 0) + z 1 * ↑(ξ 1))))
      (∫ (ξ : Fin 2 → ℝ),
        c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 0)))) (z 0) := by
  have h_diff : ∀ᵐ (ξ : Fin 2 → ℝ), ∀ w ∈ s,
      HasDerivAt (fun w' => c ξ * Complex.exp (I * (w' * ↑(ξ 0) + z 1 * ↑(ξ 1))))
        (c ξ * (Complex.exp (I * (w * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 0)))) w := by
    apply ae_of_all
    intro ξ w _hw
    exact fourier_integrand_deriv0 c ξ ![w, z 1]
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff
  exact h_res.2

lemma bochner_fourier_integral_deriv1_of_bound (c : (Fin 2 → ℝ) → ℂ) (z : Fin 2 → ℂ)
    (bound : (Fin 2 → ℝ) → ℝ) (s : Set ℂ) (hs : s ∈ 𝓝 (z 1))
    (hF_meas : ∀ᶠ (w : ℂ) in 𝓝 (z 1),
      AEStronglyMeasurable (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + w * ↑(ξ 1)))) volume)
    (hF_int : Integrable (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun ξ => c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 1)))) volume)
    (h_bound : ∀ᵐ (ξ : Fin 2 → ℝ), ∀ w ∈ s,
      ‖c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + w * ↑(ξ 1))) * (I * ↑(ξ 1)))‖ ≤ bound ξ)
    (bound_int : Integrable bound volume) :
    HasDerivAt (fun w : ℂ => ∫ (ξ : Fin 2 → ℝ), c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + w * ↑(ξ 1))))
      (∫ (ξ : Fin 2 → ℝ),
        c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * (I * ↑(ξ 1)))) (z 1) := by
  have h_diff : ∀ᵐ (ξ : Fin 2 → ℝ), ∀ w ∈ s,
      HasDerivAt (fun w' => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + w' * ↑(ξ 1))))
        (c ξ * (Complex.exp (I * (z 0 * ↑(ξ 0) + w * ↑(ξ 1))) * (I * ↑(ξ 1)))) w := by
    apply ae_of_all
    intro ξ w _hw
    exact fourier_integrand_deriv1 c ξ ![z 0, w]
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff
  exact h_res.2

lemma bochner_fourier_integral_holo_of_bound (c : (Fin 2 → ℝ) → ℂ) (U : Set (Fin 2 → ℂ))
    (h_dom : ∀ z ∈ U, ∃ (bound : (Fin 2 → ℝ) → ℝ), Integrable bound volume ∧ ∃ s ∈ 𝓝 z,
      (∀ᶠ w in 𝓝 z, AEStronglyMeasurable
        (fun ξ => c ξ * Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) volume) ∧
      Integrable (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume ∧
      AEStronglyMeasurable
        (fun ξ => fderiv ℂ
          (fun w => c ξ * Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) z) volume ∧
      (∀ᵐ ξ, ∀ w ∈ s,
        ‖fderiv ℂ
          (fun w' => c ξ * Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1)))) w‖ ≤ bound ξ)) :
    DifferentiableOn ℂ
      (fun z : Fin 2 → ℂ =>
        ∫ (ξ : Fin 2 → ℝ), c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) U := by
  have h_diff_integrand : ∀ (ξ : Fin 2 → ℝ) (w : Fin 2 → ℂ),
      HasFDerivAt (fun w' => c ξ * Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1))))
        (fderiv ℂ (fun w' => c ξ * Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1)))) w) w :=
    fun ξ w => (bochner_fourier_integrand_differentiable c ξ w).hasFDerivAt
  intro z hz
  rcases h_dom z hz with ⟨bound, bound_int, s, hs, hF_meas, hF_int, hF'_meas, h_le⟩
  have h_diff_s : ∀ᵐ ξ, ∀ w ∈ s,
      HasFDerivAt (fun w' => c ξ * Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1))))
        (fderiv ℂ (fun w' => c ξ * Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1)))) w) w :=
    ae_of_all _ (fun ξ w _hw => h_diff_integrand ξ w)
  have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    h_le bound_int h_diff_s
  exact h_res.differentiableAt.differentiableWithinAt

lemma continuous_exp_fourier_kernel (x : Fin 2 → ℝ) :
    Continuous (fun (ξ : Fin 2 → ℝ) => Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))) := by
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply Continuous.add
  · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))
  · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1))

lemma continuous_exp_fourier_kernel_x (ξ : Fin 2 → ℝ) :
    Continuous (fun (x : Fin 2 → ℝ) => Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))) := by
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply Continuous.add
  · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).mul continuous_const
  · exact (Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const

lemma norm_exp_fourier_kernel_le_one (x ξ : Fin 2 → ℝ) :
    ‖Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))‖ ≤ 1 := by
  have h_re : (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1))).re = 0 := by simp
  rw [Complex.norm_exp, h_re, Real.exp_zero]

lemma continuous_bochner_fourier_transform_eps (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y : Fin 2 → ℝ)
    (hint : Integrable
      (fun x : Fin 2 → ℝ => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))) volume) :
    Continuous (fun (ξ : Fin 2 → ℝ) => bochner_fourier_transform_eps f ε y ξ) := by
  unfold bochner_fourier_transform_eps
  have h_bound : ∀ (ξ : Fin 2 → ℝ), ∀ᵐ (x : Fin 2 → ℝ),
      ‖bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i)) *
        Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))‖ ≤
      ‖bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))‖ := by
    intro ξ
    apply ae_of_all
    intro x
    rw [norm_mul]
    have h1 := norm_exp_fourier_kernel_le_one x ξ
    calc ‖bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))‖ *
        ‖Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))‖
      _ ≤ ‖bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))‖ := mul_one _
  have h_cont : ∀ᵐ (x : Fin 2 → ℝ),
      Continuous (fun (ξ : Fin 2 → ℝ) =>
        bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i)) *
        Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))) := by
    apply ae_of_all
    intro x
    exact continuous_const.mul (continuous_exp_fourier_kernel x)
  have h_meas : ∀ (ξ : Fin 2 → ℝ), AEStronglyMeasurable
      (fun (x : Fin 2 → ℝ) =>
        bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i)) *
        Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))) volume := by
    intro ξ
    apply AEStronglyMeasurable.mul hint.aestronglyMeasurable
    apply Continuous.aestronglyMeasurable
    exact continuous_exp_fourier_kernel_x ξ
  exact continuous_of_dominated h_meas h_bound hint.norm h_cont

lemma continuous_fourier_exp_phase (w : Fin 2 → ℂ) :
    Continuous (fun (ξ : Fin 2 → ℝ) => Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) := by
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply Continuous.add
  · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))
  · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1))

lemma continuous_real_exp_phase (r : ℝ) :
    Continuous (fun (ξ : Fin 2 → ℝ) => Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) := by
  apply Real.continuous_exp.comp
  apply Continuous.add
  · exact continuous_const.mul (continuous_apply 0)
  · exact continuous_const.mul (continuous_apply 1)

lemma bochner_f_eps_eq_bochner_integrand_F_zero (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (z : Fin 2 → ℂ) :
    bochner_f_eps f ε z = bochner_integrand_F f ε 0 z := by
  unfold bochner_integrand_F
  simp

lemma continuous_bochner_c_eps (r R : ℝ) (_hr : 0 < r) (_hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun (ξ : Fin 2 → ℝ) =>
      bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
        Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) := by
  have hy0 : (fun _ : Fin 2 => r / 2) ∈ LShape r R := by
    unfold LShape
    left
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hint0 := bochner_integrand_integrable_2d r R f hf_holo hf_bound ε hε 0 (fun _ => r/2) hy0
  have hint : Integrable
      (fun x : Fin 2 → ℝ =>
        bochner_f_eps f ε (fun i => ↑(x i) + I * ↑((fun _ : Fin 2 => r / 2) i))) volume := by
    refine hint0.congr (ae_of_all _ fun x => ?_)
    dsimp only
    exact (bochner_f_eps_eq_bochner_integrand_F_zero f ε _).symm
  have h_cont_ft := continuous_bochner_fourier_transform_eps f ε (fun _ => r/2) hint
  apply Continuous.mul h_cont_ft
  exact Complex.continuous_ofReal.comp (continuous_real_exp_phase r)

lemma bochner_F_eps_integrand_aestronglyMeasurable (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (w : Fin 2 → ℂ) :
    AEStronglyMeasurable (fun ξ =>
      (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
      Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) volume := by
  have h_c_cont := continuous_bochner_c_eps r R hr hR f hf_holo hf_bound ε hε
  apply Continuous.aestronglyMeasurable
  exact h_c_cont.mul (continuous_fourier_exp_phase w)

noncomputable def fourier_proj (i : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) i

lemma smulRight_eq_smul (i : Fin 2) (c : ℂ) :
    (fourier_proj i).smulRight c = c • fourier_proj i := by
  ext v
  simp only [fourier_proj, ContinuousLinearMap.smulRight_apply, smul_apply, proj_apply, smul_eq_mul]
  exact mul_comm _ _

lemma continuous_smulRight_fourier_proj (i : Fin 2) :
    Continuous (fun ξ : Fin 2 → ℝ => (fourier_proj i).smulRight (ξ i : ℂ)) := by
  have heq : (fun ξ : Fin 2 → ℝ => (fourier_proj i).smulRight (ξ i : ℂ)) =
      (fun ξ : Fin 2 → ℝ => (ξ i : ℂ) • fourier_proj i) := by
    funext ξ
    exact smulRight_eq_smul i (ξ i : ℂ)
  rw [heq]
  exact (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const

noncomputable def fourier_integrand_fderiv_clm
    (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * I) •
    ((fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ))

lemma continuous_fourier_integrand_fderiv_clm
    (c : (Fin 2 → ℝ) → ℂ) (hc : Continuous c) (z : Fin 2 → ℂ) :
    Continuous (fun ξ : Fin 2 → ℝ => fourier_integrand_fderiv_clm c ξ z) := by
  unfold fourier_integrand_fderiv_clm
  have h1 : Continuous
      (fun ξ : Fin 2 → ℝ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * I) := by
    apply Continuous.mul
    · apply Continuous.mul hc
      apply Complex.continuous_exp.comp
      apply continuous_const.mul
      apply Continuous.add
      · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))
      · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1))
    · exact continuous_const
  have h2 : Continuous (fun ξ : Fin 2 → ℝ =>
      (fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ)) :=
    (continuous_smulRight_fourier_proj 0).add (continuous_smulRight_fourier_proj 1)
  exact h1.smul h2

lemma hasFDerivAt_phase (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    HasFDerivAt (fun w : Fin 2 → ℂ => w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1))
      ((fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ)) z := by
  have h0 : HasFDerivAt (fun w : Fin 2 → ℂ => w 0 * (ξ 0 : ℂ))
      ((fourier_proj 0).smulRight (ξ 0 : ℂ)) z := by
    have h := (fourier_proj 0).hasFDerivAt (x := z)
    exact h.smul_const (ξ 0 : ℂ)
  have h1 : HasFDerivAt (fun w : Fin 2 → ℂ => w 1 * (ξ 1 : ℂ))
      ((fourier_proj 1).smulRight (ξ 1 : ℂ)) z := by
    have h := (fourier_proj 1).hasFDerivAt (x := z)
    exact h.smul_const (ξ 1 : ℂ)
  exact h0.add h1

lemma fourier_integrand_hasFDerivAt (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    HasFDerivAt (fun w : Fin 2 → ℂ => c ξ * Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1))))
      (fourier_integrand_fderiv_clm c ξ z) z := by
  have h_phase : HasFDerivAt (fun w : Fin 2 → ℂ => I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))
      (I • ((fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ))) z :=
    (hasFDerivAt_phase ξ z).const_mul I
  have h_exp := h_phase.cexp
  have h_mul := h_exp.const_mul (c ξ)
  unfold fourier_integrand_fderiv_clm
  have heq : c ξ • (Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) •
      (I • ((fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ)))) =
      (c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * I) •
        ((fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ)) := by
    rw [smul_smul, smul_smul, mul_assoc]
  rw [heq] at h_mul
  exact h_mul

lemma fourier_integrand_fderiv_eq (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    fderiv ℂ (fun w : Fin 2 → ℂ => c ξ * Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) z =
      fourier_integrand_fderiv_clm c ξ z :=
  (fourier_integrand_hasFDerivAt c ξ z).fderiv

lemma bochner_F_eps_integrand_fderiv_aestronglyMeasurable (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℂ) :
    AEStronglyMeasurable (fun ξ => fderiv ℂ (fun (w : Fin 2 → ℂ) =>
      (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
      Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) z) volume := by
  let c : (Fin 2 → ℝ) → ℂ := fun ξ =>
    bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)
  have hc : Continuous c := continuous_bochner_c_eps r R hr hR f hf_holo hf_bound ε hε
  have heq : (fun ξ => fderiv ℂ (fun (w : Fin 2 → ℂ) =>
      c ξ * Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) z) =
      (fun ξ => fourier_integrand_fderiv_clm c ξ z) := by
    funext ξ
    exact fourier_integrand_fderiv_eq c ξ z
  rw [heq]
  exact (continuous_fourier_integrand_fderiv_clm c hc z).aestronglyMeasurable

lemma norm_proj_fin2_le (i : Fin 2) :
    ‖ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) i‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  simp only [proj_apply, one_mul]
  exact norm_le_pi_norm v i

lemma clm_fin2_norm_le (a b : ℂ) :
    ‖(fourier_proj 0).smulRight a + (fourier_proj 1).smulRight b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [smulRight_eq_smul 0 a, smulRight_eq_smul 1 b]
  refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
  have ha : ‖a • fourier_proj 0‖ ≤ ‖a‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    calc ‖a‖ * ‖fourier_proj 0‖
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (norm_proj_fin2_le 0) (norm_nonneg _)
      _ = ‖a‖ := mul_one _
  have hb : ‖b • fourier_proj 1‖ ≤ ‖b‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    calc ‖b‖ * ‖fourier_proj 1‖
      _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left (norm_proj_fin2_le 1) (norm_nonneg _)
      _ = ‖b‖ := mul_one _
  linarith

lemma norm_fourier_integrand_fderiv_clm_le (c : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    ‖fourier_integrand_fderiv_clm c ξ z‖ ≤
      ‖c ξ‖ * Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) * (|ξ 0| + |ξ 1|) := by
  unfold fourier_integrand_fderiv_clm
  have h_smul := ContinuousLinearMap.opNorm_smul_le
    (c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * I)
    ((fourier_proj 0).smulRight (ξ 0 : ℂ) + (fourier_proj 1).smulRight (ξ 1 : ℂ))
  have h_clm := clm_fin2_norm_le (ξ 0 : ℂ) (ξ 1 : ℂ)
  have h_I : ‖I‖ = 1 := norm_I
  have h_exp : ‖Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ =
      Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) := by
    have h_re : (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))).re = - (z 0).im * ξ 0 - (z 1).im * ξ 1 := by
      simp
      ring
    rw [Complex.norm_exp, h_re]
  have h_scalar : ‖c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) * I‖ =
      ‖c ξ‖ * Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) := by
    rw [norm_mul, norm_mul, h_I, mul_one, h_exp]
  rw [h_scalar] at h_smul
  have h_xi0 : ‖(ξ 0 : ℂ)‖ = |ξ 0| := Complex.norm_real (ξ 0)
  have h_xi1 : ‖(ξ 1 : ℂ)‖ = |ξ 1| := Complex.norm_real (ξ 1)
  rw [h_xi0, h_xi1] at h_clm
  refine h_smul.trans ?_
  exact mul_le_mul_of_nonneg_left h_clm (by positivity)

lemma closedBall_im_le (z : Fin 2 → ℂ) (w : Fin 2 → ℂ)
    (hw : w ∈ Metric.closedBall z 1) (i : Fin 2) :
    |(w i).im| ≤ |(z i).im| + 1 := by
  have h_dist : dist w z ≤ 1 := Metric.mem_closedBall.mp hw
  rw [dist_eq_norm] at h_dist
  have h_coord : ‖w i - z i‖ ≤ ‖w - z‖ := norm_le_pi_norm (w - z) i
  have h_le_one : ‖w i - z i‖ ≤ 1 := h_coord.trans h_dist
  have h_im_le : |(w i - z i).im| ≤ ‖w i - z i‖ := abs_im_le_norm (w i - z i)
  have h_diff_im : (w i - z i).im = (w i).im - (z i).im := by simp
  rw [h_diff_im] at h_im_le
  have h_sub_le : |(w i).im - (z i).im| ≤ 1 := h_im_le.trans h_le_one
  calc |(w i).im|
    _ = |(z i).im + ((w i).im - (z i).im)| := by ring_nf
    _ ≤ |(z i).im| + |(w i).im - (z i).im| := abs_add_le _ _
    _ ≤ |(z i).im| + 1 := by linarith

lemma exp_im_le (z : Fin 2 → ℂ) (w : Fin 2 → ℂ) (hw : w ∈ Metric.closedBall z 1) (ξ : Fin 2 → ℝ) :
    Real.exp (- (w 0).im * ξ 0 - (w 1).im * ξ 1) ≤
      Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) := by
  apply Real.exp_le_exp.mpr
  have h0 : - (w 0).im * ξ 0 ≤ (|(z 0).im| + 1) * |ξ 0| := by
    have h_abs : - (w 0).im * ξ 0 ≤ |(w 0).im| * |ξ 0| := by
      calc - (w 0).im * ξ 0
        _ ≤ |- (w 0).im * ξ 0| := le_abs_self _
        _ = |(w 0).im| * |ξ 0| := by rw [abs_mul, abs_neg]
    have h_im := closedBall_im_le z w hw 0
    have h_le : |(w 0).im| * |ξ 0| ≤ (|(z 0).im| + 1) * |ξ 0| :=
      mul_le_mul_of_nonneg_right h_im (abs_nonneg _)
    exact h_abs.trans h_le
  have h1 : - (w 1).im * ξ 1 ≤ (|(z 1).im| + 1) * |ξ 1| := by
    have h_abs : - (w 1).im * ξ 1 ≤ |(w 1).im| * |ξ 1| := by
      calc - (w 1).im * ξ 1
        _ ≤ |- (w 1).im * ξ 1| := le_abs_self _
        _ = |(w 1).im| * |ξ 1| := by rw [abs_mul, abs_neg]
    have h_im := closedBall_im_le z w hw 1
    have h_le : |(w 1).im| * |ξ 1| ≤ (|(z 1).im| + 1) * |ξ 1| :=
      mul_le_mul_of_nonneg_right h_im (abs_nonneg _)
    exact h_abs.trans h_le
  linarith

lemma bochner_F_eps_integrand_norm_le_master (c : (Fin 2 → ℝ) → ℂ) (z : Fin 2 → ℂ) (ξ : Fin 2 → ℝ) :
    ‖(c ξ) * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ ≤
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1) := by
  have h_exp : ‖Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ =
      Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) := by
    have h_re : (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))).re = - (z 0).im * ξ 0 - (z 1).im * ξ 1 := by
      simp
      ring
    rw [Complex.norm_exp, h_re]
  have h_norm : ‖(c ξ) * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ =
      ‖c ξ‖ * Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) := by
    rw [norm_mul, h_exp]
  rw [h_norm]
  have h0 : - (z 0).im * ξ 0 ≤ |(z 0).im| * |ξ 0| := by
    calc - (z 0).im * ξ 0
      _ ≤ |- (z 0).im * ξ 0| := le_abs_self _
      _ = |(z 0).im| * |ξ 0| := by rw [abs_mul, abs_neg]
  have h0_le : |(z 0).im| * |ξ 0| ≤ (|(z 0).im| + 1) * |ξ 0| := by
    nlinarith [abs_nonneg (z 0).im, abs_nonneg (ξ 0)]
  have h0_trans : - (z 0).im * ξ 0 ≤ (|(z 0).im| + 1) * |ξ 0| := h0.trans h0_le
  have h1 : - (z 1).im * ξ 1 ≤ |(z 1).im| * |ξ 1| := by
    calc - (z 1).im * ξ 1
      _ ≤ |- (z 1).im * ξ 1| := le_abs_self _
      _ = |(z 1).im| * |ξ 1| := by rw [abs_mul, abs_neg]
  have h1_le : |(z 1).im| * |ξ 1| ≤ (|(z 1).im| + 1) * |ξ 1| := by
    nlinarith [abs_nonneg (z 1).im, abs_nonneg (ξ 1)]
  have h1_trans : - (z 1).im * ξ 1 ≤ (|(z 1).im| + 1) * |ξ 1| := h1.trans h1_le
  have h_sum :
      - (z 0).im * ξ 0 - (z 1).im * ξ 1 ≤
        (|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1| := by
    linarith
  have h_exp_le : Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) ≤
      Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) :=
    Real.exp_le_exp.mpr h_sum
  have h_mul_le : ‖c ξ‖ * Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1) ≤
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) :=
    mul_le_mul_of_nonneg_left h_exp_le (norm_nonneg _)
  have h_pos : 1 ≤ |ξ 0| + |ξ 1| + 1 := by
    have : 0 ≤ |ξ 0| + |ξ 1| := by positivity
    linarith
  calc ‖c ξ‖ * Real.exp (- (z 0).im * ξ 0 - (z 1).im * ξ 1)
    _ ≤ ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) * 1 := by
      rw [mul_one]
      exact h_mul_le
    _ ≤ ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1) := by
      refine mul_le_mul_of_nonneg_left h_pos ?_
      positivity

lemma bochner_F_eps_bound_le_master (c : (Fin 2 → ℝ) → ℂ) (z : Fin 2 → ℂ) (ξ : Fin 2 → ℝ) :
    ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) * (|ξ 0| + |ξ 1|) ≤
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1) := by
  have h_pos : |ξ 0| + |ξ 1| ≤ |ξ 0| + |ξ 1| + 1 := by linarith
  refine mul_le_mul_of_nonneg_left h_pos ?_
  positivity

lemma bochner_F_eps_bound_integrable_of_master (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℂ)
    (h_master : Integrable (fun ξ =>
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
        Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1)) volume) :
    Integrable (fun ξ =>
      (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
      Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume ∧
    Integrable (fun ξ =>
      ‖(bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
        Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖ *
        Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1|)) volume := by
  let c : (Fin 2 → ℝ) → ℂ := fun ξ =>
    bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)
  have h_meas1 := bochner_F_eps_integrand_aestronglyMeasurable r R hr hR f hf_holo hf_bound ε hε z
  have h_le1 : ∀ᵐ ξ, ‖c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ ≤
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1) := by
    apply ae_of_all
    intro ξ
    exact bochner_F_eps_integrand_norm_le_master c z ξ
  have hint1 : Integrable (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume :=
    Integrable.mono' h_master h_meas1 h_le1
  have h_cont_c : Continuous c :=
    continuous_bochner_c_eps r R hr hR f hf_holo hf_bound ε hε
  have h_cont_bound : Continuous (fun ξ =>
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1|)) := by
    apply Continuous.mul
    · apply Continuous.mul h_cont_c.norm
      apply Real.continuous_exp.comp
      apply Continuous.add
      · exact continuous_const.mul (continuous_apply 0).abs
      · exact continuous_const.mul (continuous_apply 1).abs
    · apply Continuous.add
      · exact (continuous_apply 0).abs
      · exact (continuous_apply 1).abs
  have h_meas2 : AEStronglyMeasurable (fun ξ =>
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1|)) volume :=
    h_cont_bound.aestronglyMeasurable
  have h_le2 : ∀ᵐ ξ,
      ‖‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1|)‖ ≤
        ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
          (|ξ 0| + |ξ 1| + 1) := by
    apply ae_of_all
    intro ξ
    have h_nonneg : 0 ≤
        ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
          (|ξ 0| + |ξ 1|) := by
      positivity
    rw [Real.norm_of_nonneg h_nonneg]
    exact bochner_F_eps_bound_le_master c z ξ
  have hint2 : Integrable (fun ξ =>
      ‖c ξ‖ * Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1|)) volume :=
    Integrable.mono' h_master h_meas2 h_le2
  exact ⟨hint1, hint2⟩

lemma poly_le_exp_add (x y : ℝ) :
    |x| + |y| + 1 ≤ Real.exp (|x| + |y|) := by
  have h_add : |x| + |y| + 1 ≤ (|x| + 1) * (|y| + 1) := by
    nlinarith [abs_nonneg x, abs_nonneg y]
  have h_exp_x : |x| + 1 ≤ Real.exp |x| := Real.add_one_le_exp |x|
  have h_exp_y : |y| + 1 ≤ Real.exp |y| := Real.add_one_le_exp |y|
  have h_mul_exp : (|x| + 1) * (|y| + 1) ≤ Real.exp |x| * Real.exp |y| :=
    mul_le_mul h_exp_x h_exp_y (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add] at h_mul_exp
  exact h_add.trans h_mul_exp

lemma exp_neg_sq_add_mul_le (α K x : ℝ) (hα : 0 < α) :
    - α * x ^ 2 + K * |x| ≤ - (α / 2) * x ^ 2 + K ^ 2 / (2 * α) := by
  have h_sq : 0 ≤ (Real.sqrt (α / 2) * |x| - K / (2 * Real.sqrt (α / 2))) ^ 2 := sq_nonneg _
  have h_pos : 0 < α / 2 := by linarith
  have h_sqrt_pos : 0 < Real.sqrt (α / 2) := Real.sqrt_pos.mpr h_pos
  have h_sqrt_sq : (Real.sqrt (α / 2)) ^ 2 = α / 2 := Real.sq_sqrt (by linarith)
  have h_expand : (Real.sqrt (α / 2) * |x| - K / (2 * Real.sqrt (α / 2))) ^ 2 =
      (α / 2) * x ^ 2 - K * |x| + K ^ 2 / (2 * α) := by
    calc (Real.sqrt (α / 2) * |x| - K / (2 * Real.sqrt (α / 2))) ^ 2
      _ = (Real.sqrt (α / 2) * |x|) ^ 2 -
          2 * (Real.sqrt (α / 2) * |x|) * (K / (2 * Real.sqrt (α / 2))) +
          (K / (2 * Real.sqrt (α / 2))) ^ 2 := by ring
      _ = (Real.sqrt (α / 2)) ^ 2 * (|x|) ^ 2 -
          (2 * (K / 2)) * ((Real.sqrt (α / 2) / Real.sqrt (α / 2)) * |x|) +
          K ^ 2 / (4 * (Real.sqrt (α / 2)) ^ 2) := by ring
      _ = (α / 2) * x ^ 2 - K * |x| + K ^ 2 / (2 * α) := by
        rw [h_sqrt_sq, sq_abs]
        have h_div : Real.sqrt (α / 2) / Real.sqrt (α / 2) = 1 := div_self (ne_of_gt h_sqrt_pos)
        rw [h_div]
        ring
  rw [h_expand] at h_sq
  linarith

lemma gaussian_mul_exp_poly_le (α K₀ K₁ : ℝ) (hα : 0 < α) (ξ : Fin 2 → ℝ) :
    Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
      Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1) ≤
      Real.exp ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) *
      Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
  have h_poly := poly_le_exp_add (ξ 0) (ξ 1)
  have h1 : Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1) ≤
      Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * Real.exp (|ξ 0| + |ξ 1|) :=
    mul_le_mul_of_nonneg_left h_poly (by positivity)
  have h_le0 := exp_neg_sq_add_mul_le α (K₀ + 1) (ξ 0) hα
  have h_le1 := exp_neg_sq_add_mul_le α (K₁ + 1) (ξ 1) hα
  have h_sum : (- α * ξ 0 ^ 2 + (K₀ + 1) * |ξ 0|) + (- α * ξ 1 ^ 2 + (K₁ + 1) * |ξ 1|) ≤
      ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) + (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
    linarith
  have h_exp_le :
      Real.exp ((- α * ξ 0 ^ 2 + (K₀ + 1) * |ξ 0|) + (- α * ξ 1 ^ 2 + (K₁ + 1) * |ξ 1|)) ≤
        Real.exp (((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) +
          (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2))) :=
    Real.exp_le_exp.mpr h_sum
  have h_exp_left :
      Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) * Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) *
        Real.exp (|ξ 0| + |ξ 1|) =
      Real.exp ((- α * ξ 0 ^ 2 + (K₀ + 1) * |ξ 0|) + (- α * ξ 1 ^ 2 + (K₁ + 1) * |ξ 1|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h_exp_right :
      Real.exp (((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) +
        (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2))) =
      Real.exp ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) *
        Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
    rw [Real.exp_add]
  calc Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) * Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1)
    _ ≤ Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) * Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) *
        Real.exp (|ξ 0| + |ξ 1|) := h1
    _ = Real.exp ((- α * ξ 0 ^ 2 + (K₀ + 1) * |ξ 0|) +
        (- α * ξ 1 ^ 2 + (K₁ + 1) * |ξ 1|)) := h_exp_left
    _ ≤ Real.exp (((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) +
        (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2))) := h_exp_le
    _ = Real.exp ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) *
        Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2)) := h_exp_right


end Bochner

end QFT
