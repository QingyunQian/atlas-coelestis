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
import Math.SCV.Analysis.CauchyIntegral

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}

lemma eow_nd_compat (V_plus U : Set (Fin n → ℝ))
    (f : (Fin n → ℂ) → ℂ)
    (r : (Fin n → ℝ) → ℝ)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ)
    (hF_eq : ∀ x ∈ U, EqOn (F_loc x) f (Metric.ball (fun i => (x i : ℂ)) (r x) ∩
      WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (hF_compat : ∀ (x y : U), EqOn (F_loc x.1) (F_loc y.1)
      (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩ Metric.ball (fun i => (y.1 i : ℂ)) (r y.1))) :
    ∀ i j : WedgeCoverIdx U, EqOn (coverFun U f F_loc i) (coverFun U f F_loc j)
      (coverSet V_plus U r i ∩ coverSet V_plus U r j) := by
  intro i j z hz
  cases i with
  | plus =>
    cases j with
    | plus => rfl
    | minus => rfl
    | loc x =>
      rcases x with ⟨x, hx⟩
      have hz_loc : z ∈ Metric.ball (fun i => (x i : ℂ)) (r x) := hz.2
      have hz_plus : z ∈ TubeDomain V_plus := hz.1
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v => -v) '' V_plus) U := by
        left; left; exact hz_plus
      have h := hF_eq x hx ⟨hz_loc, hz_wedge⟩
      exact h.symm
  | minus =>
    cases j with
    | plus => rfl
    | minus => rfl
    | loc x =>
      rcases x with ⟨x, hx⟩
      have hz_loc : z ∈ Metric.ball (fun i => (x i : ℂ)) (r x) := hz.2
      have hz_minus : z ∈ TubeDomain ((fun v => -v) '' V_plus) := hz.1
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v => -v) '' V_plus) U := by
        left; right; exact hz_minus
      have h := hF_eq x hx ⟨hz_loc, hz_wedge⟩
      exact h.symm
  | loc x =>
    cases j with
    | plus =>
      rcases x with ⟨x, hx⟩
      have hz_loc : z ∈ Metric.ball (fun i => (x i : ℂ)) (r x) := hz.1
      have hz_plus : z ∈ TubeDomain V_plus := hz.2
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v => -v) '' V_plus) U := by
        left; left; exact hz_plus
      exact hF_eq x hx ⟨hz_loc, hz_wedge⟩
    | minus =>
      rcases x with ⟨x, hx⟩
      have hz_loc : z ∈ Metric.ball (fun i => (x i : ℂ)) (r x) := hz.1
      have hz_minus : z ∈ TubeDomain ((fun v => -v) '' V_plus) := hz.2
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v => -v) '' V_plus) U := by
        left; right; exact hz_minus
      exact hF_eq x hx ⟨hz_loc, hz_wedge⟩
    | loc y =>
      exact hF_compat x y hz

lemma eow_nd_glue (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (_hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (_hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (_h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (r : (Fin n → ℝ) → ℝ) (hr : ∀ x ∈ U, 0 < r x)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ)
    (hF_holo : ∀ x ∈ U, DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x)))
    (hF_eq : ∀ x ∈ U, EqOn (F_loc x) f (Metric.ball (fun i => (x i : ℂ)) (r x) ∩
      WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (hF_compat : ∀ (x y : U), EqOn (F_loc x.1) (F_loc y.1)
      (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩ Metric.ball (fun i => (y.1 i : ℂ)) (r y.1))) :
    ∃ F : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ F (TubeDomain V_plus ∪ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) ∪
        ⋃ x ∈ U, Metric.ball (fun i => (x i : ℂ)) (r x)) ∧
      EqOn F f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  have hs_open : ∀ i : WedgeCoverIdx U, IsOpen (coverSet V_plus U r i) := by
    intro i
    cases i with
    | plus => exact isOpen_TubeDomain hV_plus_open
    | minus => exact isOpen_TubeDomain_minus V_plus hV_plus_open
    | loc x => exact Metric.isOpen_ball
  have h_diff : ∀ i : WedgeCoverIdx U,
      DifferentiableOn ℂ (coverFun U f F_loc i) (coverSet V_plus U r i) := by
    intro i
    cases i with
    | plus => exact h_holo_plus
    | minus => exact h_holo_minus
    | loc x => exact hF_holo x.1 x.2
  have h_compat : ∀ i j : WedgeCoverIdx U, EqOn (coverFun U f F_loc i) (coverFun U f F_loc j)
      (coverSet V_plus U r i ∩ coverSet V_plus U r j) :=
    eow_nd_compat V_plus U f r F_loc hF_eq hF_compat
  rcases differentiableOn_iUnion_of_locally_differentiable (coverSet V_plus U r) hs_open
    (coverFun U f F_loc) h_diff h_compat with ⟨F, hF_diff, hF_eq_i⟩
  rw [iUnion_coverSet] at hF_diff
  refine ⟨F, hF_diff, ?_⟩
  intro z hz
  simp only [WedgeDomain, mem_union, mem_ofPred_eq] at hz
  rcases hz with ((h_plus | h_minus) | ⟨hx_re, hx_im⟩)
  · exact hF_eq_i .plus h_plus
  · exact hF_eq_i .minus h_minus
  · let x : Fin n → ℝ := fun i => (z i).re
    have hx_U : x ∈ U := hx_re
    have hx_eq : z = fun i => (x i : ℂ) := by
      ext i
      have h_im : (z i).im = 0 := congr_fun hx_im i
      exact Complex.ext rfl (by simp [x, h_im])
    have hz_ball : z ∈ coverSet V_plus U r (.loc ⟨x, hx_U⟩) := by
      dsimp [coverSet]
      rw [hx_eq]
      exact Metric.mem_ball_self (hr x hx_U)
    have h1 := hF_eq_i (.loc ⟨x, hx_U⟩) hz_ball
    have h2 := hF_eq x hx_U ⟨hz_ball, by
      simp only [WedgeDomain, mem_union, mem_ofPred_eq]
      right; exact ⟨hx_re, hx_im⟩⟩
    exact h1.trans h2

lemma eow_nd_continuation {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus))) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧
      (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) ⊆ W ∧
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F W ∧
      EqOn F f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  rcases eow_nd_local_extension hn_le V_plus U hV_plus_open hV_plus_convex hV_plus_cone hV_plus_ne
    hU_open f h_cont h_holo_plus h_holo_minus with
    ⟨r, hr, F_loc, hF_holo, hF_eq, hF_compat⟩
  let W : Set (Fin n → ℂ) :=
    TubeDomain V_plus ∪ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) ∪
    ⋃ x ∈ U, Metric.ball (fun i => (x i : ℂ)) (r x)
  have hW_open : IsOpen W := isOpen_wedge_neighborhood V_plus U hV_plus_open r
  have hW_sub : WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U ⊆ W :=
    wedge_subset_union_balls V_plus U r hr
  refine ⟨W, hW_open, hW_sub, ?_⟩
  exact eow_nd_glue V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus r hr F_loc hF_holo hF_eq hF_compat

theorem eow_le_one_dim {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus))) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧
      (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) ⊆ W ∧
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F W ∧
      EqOn F f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  exact eow_nd_continuation hn_le V_plus U hV_plus_open hV_plus_convex hV_plus_cone hV_plus_ne
    hU_open f h_cont h_holo_plus h_holo_minus

open Analysis

def consFin {k : ℕ} (w' : Fin k → ℂ) (wk : ℂ) : Fin (k + 1) → ℂ :=
  Fin.snoc w' wk

def initFin {k : ℕ} (w : Fin (k + 1) → ℂ) : Fin k → ℂ :=
  fun i => w (Fin.castSucc i)

def lastFin {k : ℕ} (w : Fin (k + 1) → ℂ) : ℂ :=
  w (Fin.last k)

def lastFinR {k : ℕ} (r : Fin (k + 1) → ℝ) : ℝ :=
  r (Fin.last k)

def initFinR {k : ℕ} (r : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun i => r (Fin.castSucc i)

lemma consFin_init_last {k : ℕ} (w : Fin (k + 1) → ℂ) :
    consFin (initFin w) (lastFin w) = w := by
  ext i
  dsimp [consFin, initFin, lastFin]
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    rfl

lemma initFin_consFin {k : ℕ} (w' : Fin k → ℂ) (wk : ℂ) :
    initFin (consFin w' wk) = w' := by
  ext i
  dsimp [initFin, consFin]
  rw [Fin.snoc_castSucc]

lemma lastFin_consFin {k : ℕ} (w' : Fin k → ℂ) (wk : ℂ) :
    lastFin (consFin w' wk) = wk := by
  dsimp [lastFin, consFin]
  rw [Fin.snoc_last]

lemma continuous_initFin {k : ℕ} :
    Continuous (initFin (k := k)) := by
  apply continuous_pi
  intro i
  exact continuous_apply (Fin.castSucc i)

lemma continuous_lastFin {k : ℕ} :
    Continuous (lastFin (k := k)) :=
  continuous_apply (Fin.last k)

lemma continuous_consFin {k : ℕ} :
    Continuous (fun (p : (Fin k → ℂ) × ℂ) => consFin p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ ?_ i
  · have h : (fun (p : (Fin k → ℂ) × ℂ) => consFin p.1 p.2 (Fin.last k)) = Prod.snd := by
      ext p; dsimp [consFin]; rw [Fin.snoc_last]
    rw [h]
    exact continuous_snd
  · intro j
    have h : (fun (p : (Fin k → ℂ) × ℂ) => consFin p.1 p.2 (Fin.castSucc j)) =
        (fun p => p.1 j) := by
      ext p; dsimp [consFin]; rw [Fin.snoc_castSucc]
    rw [h]
    exact (continuous_apply j).comp continuous_fst

lemma consFin_mem_pos_orthant_iff {k : ℕ} (w : Fin (k + 1) → ℂ) :
    w ∈ TubeDomain (PosOrthant (k + 1)) ↔
      initFin w ∈ TubeDomain (PosOrthant k) ∧ 0 < (lastFin w).im := by
  constructor
  · intro hw
    refine ⟨fun i => hw (Fin.castSucc i), hw (Fin.last k)⟩
  · intro ⟨hw', hwk⟩ j
    refine Fin.lastCases ?_ ?_ j
    · exact hwk
    · intro i
      exact hw' i

lemma consFin_mem_neg_orthant_iff {k : ℕ} (w : Fin (k + 1) → ℂ) :
    w ∈ TubeDomain (NegOrthant (k + 1)) ↔
      initFin w ∈ TubeDomain (NegOrthant k) ∧ (lastFin w).im < 0 := by
  constructor
  · intro hw
    refine ⟨fun i => hw (Fin.castSucc i), hw (Fin.last k)⟩
  · intro ⟨hw', hwk⟩ j
    refine Fin.lastCases ?_ ?_ j
    · exact hwk
    · intro i
      exact hw' i

lemma consFin_mem_ball {k : ℕ} {r : ℝ} (hr : 0 < r)
    {w' : Fin k → ℂ} (hw' : w' ∈ Metric.ball (0 : Fin k → ℂ) r)
    {wk : ℂ} (hwk : wk ∈ Metric.ball (0 : ℂ) r) :
    consFin w' wk ∈ Metric.ball (0 : Fin (k + 1) → ℂ) r := by
  rw [Metric.mem_ball]
  apply (dist_pi_lt_iff hr).mpr
  intro i
  refine Fin.lastCases ?_ ?_ i
  · dsimp [consFin]
    rw [Fin.snoc_last]
    exact Metric.mem_ball.mp hwk
  · intro j
    have hj : consFin w' wk (Fin.castSucc j) = w' j := by
      dsimp [consFin]; rw [Fin.snoc_castSucc]
    rw [hj]
    exact (dist_le_pi_dist w' 0 j).trans_lt (Metric.mem_ball.mp hw')

lemma initFin_mem_ball {k : ℕ} {r : ℝ}
    {w : Fin (k + 1) → ℂ} (hw : w ∈ Metric.ball (0 : Fin (k + 1) → ℂ) r) :
    initFin w ∈ Metric.ball (0 : Fin k → ℂ) r := by
  rw [Metric.mem_ball] at hw ⊢
  apply (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hw)).mpr
  intro i
  dsimp [initFin]
  exact (dist_le_pi_dist w 0 (Fin.castSucc i)).trans_lt hw

lemma lastFin_mem_ball {k : ℕ} {r : ℝ}
    {w : Fin (k + 1) → ℂ} (hw : w ∈ Metric.ball (0 : Fin (k + 1) → ℂ) r) :
    lastFin w ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball] at hw ⊢
  dsimp [lastFin]
  exact (dist_le_pi_dist w 0 (Fin.last k)).trans_lt hw

def prodOpenSet {k : ℕ} (W' : Set (Fin k → ℂ)) (D : Set ℂ) : Set (Fin (k + 1) → ℂ) :=
  initFin ⁻¹' W' ∩ lastFin ⁻¹' D

lemma isOpen_prodOpenSet {k : ℕ} {W' : Set (Fin k → ℂ)} (hW' : IsOpen W')
    {D : Set ℂ} (hD : IsOpen D) :
    IsOpen (prodOpenSet W' D) :=
  (hW'.preimage continuous_initFin).inter (hD.preimage continuous_lastFin)

lemma nonempty_prodOpenSet {k : ℕ} {W' : Set (Fin k → ℂ)} (hW' : W'.Nonempty)
    {D : Set ℂ} (hD : D.Nonempty) :
    (prodOpenSet W' D).Nonempty := by
  rcases hW' with ⟨w', hw'⟩
  rcases hD with ⟨z, hz⟩
  refine ⟨consFin w' z, ?_⟩
  dsimp [prodOpenSet]
  rw [mem_inter_iff, mem_preimage, mem_preimage, initFin_consFin, lastFin_consFin]
  exact ⟨hw', hz⟩

lemma prodOpenSet_subset_pos_orthant {k : ℕ}
    {W' : Set (Fin k → ℂ)} (hW' : W' ⊆ TubeDomain (PosOrthant k))
    {D : Set ℂ} (hD : D ⊆ {z : ℂ | 0 < z.im}) :
    prodOpenSet W' D ⊆ TubeDomain (PosOrthant (k + 1)) := by
  intro w hw
  dsimp [prodOpenSet] at hw
  rw [mem_inter_iff, mem_preimage, mem_preimage] at hw
  have hw' := hW' hw.1
  have hwk := hD hw.2
  exact (consFin_mem_pos_orthant_iff w).mpr ⟨hw', hwk⟩

lemma prodOpenSet_subset_neg_orthant {k : ℕ}
    {W' : Set (Fin k → ℂ)} (hW' : W' ⊆ TubeDomain (NegOrthant k))
    {D : Set ℂ} (hD : D ⊆ {z : ℂ | z.im < 0}) :
    prodOpenSet W' D ⊆ TubeDomain (NegOrthant (k + 1)) := by
  intro w hw
  dsimp [prodOpenSet] at hw
  rw [mem_inter_iff, mem_preimage, mem_preimage] at hw
  have hw' := hW' hw.1
  have hwk := hD hw.2
  exact (consFin_mem_neg_orthant_iff w).mpr ⟨hw', hwk⟩

lemma prodOpenSet_subset_ball {k : ℕ} {r : ℝ} (hr : 0 < r)
    {W' : Set (Fin k → ℂ)} (hW' : W' ⊆ Metric.ball 0 r)
    {D : Set ℂ} (hD : D ⊆ Metric.ball 0 r) :
    prodOpenSet W' D ⊆ Metric.ball 0 r := by
  intro w hw
  dsimp [prodOpenSet] at hw
  rw [mem_inter_iff, mem_preimage, mem_preimage] at hw
  have hw' := hW' hw.1
  have hwk := hD hw.2
  have heq : w = consFin (initFin w) (lastFin w) := (consFin_init_last w).symm
  rw [heq]
  exact consFin_mem_ball hr hw' hwk

noncomputable def iteratedCauchyIntegral2
    (g : (Fin 2 → ℂ) → ℂ) (c : Fin 2 → ℂ) (r : Fin 2 → ℝ) (w : Fin 2 → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₀ in C(c 0, r 0), (ζ₀ - w 0)⁻¹ •
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₁ in C(c 1, r 1), (ζ₁ - w 1)⁻¹ •
      g (fun i => if i = 0 then ζ₀ else ζ₁))

noncomputable def cauchySlice1
    (g : (Fin 2 → ℂ) → ℂ) (c1 : ℂ) (r1 : ℝ) (ζ₀ : ℂ) (w1 : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₁ in C(c1, r1), (ζ₁ - w1)⁻¹ •
    g (fun i => if i = 0 then ζ₀ else ζ₁)

lemma analyticAt_cauchySlice1
    (g : (Fin 2 → ℂ) → ℂ) (c1 : ℂ) (r1 : ℝ) (hr1 : 0 < r1) (ζ₀ : ℂ)
    (h_int : CircleIntegrable (fun ζ₁ => g (fun i => if i = 0 then ζ₀ else ζ₁)) c1 r1)
    {w1 : ℂ} (hw1 : w1 ∈ Metric.ball c1 r1) :
    AnalyticAt ℂ (fun u => cauchySlice1 g c1 r1 ζ₀ u) w1 := by
  dsimp [cauchySlice1]
  lift r1 to NNReal using hr1.le with R1
  have hw' : w1 ∈ Metric.eball c1 R1 := by
    rw [Metric.eball_coe]
    exact hw1
  have h_series := hasFPowerSeriesOn_cauchy_integral h_int hr1
  exact h_series.analyticAt_of_mem hw'

lemma analyticAt_iteratedCauchyIntegral2_slice0
    (g : (Fin 2 → ℂ) → ℂ) (c : Fin 2 → ℂ) (r : Fin 2 → ℝ) (hr0 : 0 < r 0)
    (w1 : ℂ)
    (h_int : CircleIntegrable (fun ζ₀ => cauchySlice1 g (c 1) (r 1) ζ₀ w1) (c 0) (r 0))
    {w0 : ℂ} (hw0 : w0 ∈ Metric.ball (c 0) (r 0)) :
    AnalyticAt ℂ (fun u => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ ζ₀ in C(c 0, r 0), (ζ₀ - u)⁻¹ • cauchySlice1 g (c 1) (r 1) ζ₀ w1) w0 := by
  lift (r 0) to NNReal using hr0.le with R0
  have hw' : w0 ∈ Metric.eball (c 0) R0 := by
    rw [Metric.eball_coe]
    exact hw0
  have h_series := hasFPowerSeriesOn_cauchy_integral h_int hr0
  exact h_series.analyticAt_of_mem hw'

lemma iteratedCauchyIntegral2_eq
    (g : (Fin 2 → ℂ) → ℂ) (c : Fin 2 → ℂ) (r : Fin 2 → ℝ)
    (hr0 : 0 < r 0) (_hr1 : 0 < r 1)
    (w : Fin 2 → ℂ)
    (hw0 : w 0 ∈ Metric.ball (c 0) (r 0))
    (hw1 : w 1 ∈ Metric.ball (c 1) (r 1))
    (h_diff1 : ∀ ζ₀ ∈ Metric.sphere (c 0) (r 0),
      DifferentiableOn ℂ (fun ζ₁ => g (fun i => if i = 0 then ζ₀ else ζ₁))
        (Metric.closedBall (c 1) (r 1)))
    (h_diff0 : DifferentiableOn ℂ (fun ζ₀ => g (fun i => if i = 0 then ζ₀ else w 1))
        (Metric.closedBall (c 0) (r 0))) :
    iteratedCauchyIntegral2 g c r w = g w := by
  have h_inner_eq : ∀ ζ₀ ∈ Metric.sphere (c 0) (r 0),
      ((2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₁ in C(c 1, r 1), (ζ₁ - w 1)⁻¹ •
        g (fun i => if i = 0 then ζ₀ else ζ₁)) =
      g (fun i => if i = 0 then ζ₀ else w 1) := by
    intro ζ₀ hζ₀
    have h_diff := h_diff1 ζ₀ hζ₀
    have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_diff hw1
    have h_2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero, Real.pi_ne_zero]
    calc (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₁ in C(c 1, r 1), (ζ₁ - w 1)⁻¹ •
            g (fun i => if i = 0 then ζ₀ else ζ₁)
      _ = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ((2 * ↑Real.pi * Complex.I : ℂ) •
            (fun ζ₁ => g (fun i => if i = 0 then ζ₀ else ζ₁)) (w 1)) := by rw [← h_cauchy]
      _ = (fun ζ₁ => g (fun i => if i = 0 then ζ₀ else ζ₁)) (w 1) := by
        rw [← mul_smul, inv_mul_cancel₀ h_2piI_ne, one_smul]
      _ = g (fun i => if i = 0 then ζ₀ else w 1) := rfl
  have h_int_congr : (∮ ζ₀ in C(c 0, r 0), (ζ₀ - w 0)⁻¹ •
        ((2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₁ in C(c 1, r 1), (ζ₁ - w 1)⁻¹ •
          g (fun i => if i = 0 then ζ₀ else ζ₁))) =
      ∮ ζ₀ in C(c 0, r 0), (ζ₀ - w 0)⁻¹ • g (fun i => if i = 0 then ζ₀ else w 1) := by
    apply circleIntegral.integral_congr hr0.le
    intro ζ₀ hζ₀
    dsimp only
    rw [h_inner_eq ζ₀ hζ₀]
  have h_cauchy0 := DifferentiableOn.circleIntegral_sub_inv_smul h_diff0 hw0
  have h_2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  unfold iteratedCauchyIntegral2
  rw [h_int_congr]
  calc (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ₀ in C(c 0, r 0), (ζ₀ - w 0)⁻¹ •
          g (fun i => if i = 0 then ζ₀ else w 1)
    _ = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ((2 * ↑Real.pi * Complex.I : ℂ) •
          (fun ζ₀ => g (fun i => if i = 0 then ζ₀ else w 1)) (w 0)) := by rw [← h_cauchy0]
    _ = (fun ζ₀ => g (fun i => if i = 0 then ζ₀ else w 1)) (w 0) := by
      rw [← mul_smul, inv_mul_cancel₀ h_2piI_ne, one_smul]
    _ = g w := by
      have heq : (fun i : Fin 2 => if i = 0 then w 0 else w 1) = w := by
        ext i; fin_cases i <;> rfl
      exact congr_arg g heq

lemma analyticAt_inv_sub {ζ w : ℂ} (h : ζ ≠ w) :
    AnalyticAt ℂ (fun u => (ζ - u)⁻¹) w := by
  have h_sub : AnalyticAt ℂ (fun u => ζ - u) w :=
    analyticAt_const.sub analyticAt_id
  have h_ne : ζ - w ≠ 0 := sub_ne_zero.mpr h
  exact h_sub.inv h_ne

lemma analyticAt_cauchy_kernel_proj0 {ζ₀ : ℂ} {w : Fin 2 → ℂ} (h : ζ₀ ≠ w 0) :
    AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹) w := by
  let P : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hP : AnalyticAt ℂ P w := P.analyticAt w
  have h1 : AnalyticAt ℂ (fun u => (ζ₀ - u)⁻¹) (P w) := analyticAt_inv_sub h
  exact h1.comp hP

lemma analyticAt_cauchy_kernel_proj1 {ζ₁ : ℂ} {w : Fin 2 → ℂ} (h : ζ₁ ≠ w 1) :
    AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₁ - u 1)⁻¹) w := by
  let P : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have hP : AnalyticAt ℂ P w := P.analyticAt w
  have h1 : AnalyticAt ℂ (fun u => (ζ₁ - u)⁻¹) (P w) := analyticAt_inv_sub h
  exact h1.comp hP

lemma analyticAt_cauchy_kernel_prod {ζ₀ ζ₁ : ℂ} {w : Fin 2 → ℂ}
    (h0 : ζ₀ ≠ w 0) (h1 : ζ₁ ≠ w 1) :
    AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹ * (ζ₁ - u 1)⁻¹) w :=
  (analyticAt_cauchy_kernel_proj0 h0).mul (analyticAt_cauchy_kernel_proj1 h1)

noncomputable def iteratedCauchy (k : ℕ) (g : (Fin k → ℂ) → ℂ)
    (c : Fin k → ℂ) (r : Fin k → ℝ) (w : Fin k → ℂ) : ℂ :=
  match k with
  | 0 => g w
  | m + 1 =>
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(lastFin c, lastFinR r),
      (ζ - lastFin w)⁻¹ •
        iteratedCauchy m (fun w' => g (consFin w' ζ)) (initFin c) (initFinR r) (initFin w)

lemma iteratedCauchy_zero (g : (Fin 0 → ℂ) → ℂ) (c : Fin 0 → ℂ) (r : Fin 0 → ℝ) (w : Fin 0 → ℂ) :
    iteratedCauchy 0 g c r w = g w := rfl

lemma continuous_deriv_circleMap' (c : ℂ) (R : ℝ) :
    Continuous (deriv (circleMap c R)) := by
  have heq : (deriv (circleMap c R)) = fun θ : ℝ => circleMap 0 R θ * I := by
    ext θ
    exact deriv_circleMap c R θ
  rw [heq]
  exact (continuous_circleMap 0 R).mul continuous_const

lemma tendsto_circleIntegral_cauchy_of_dominated
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (F_eps : ι → ℂ → ℂ) (F_lim : ℂ → ℂ)
    (h_cont : ∀ᶠ n in l, ContinuousOn (F_eps n) (Metric.sphere c R))
    (M : ℝ) (hM : ∀ᶠ n in l, ∀ z ∈ Metric.sphere c R, ‖F_eps n z‖ ≤ M)
    (h_pt : ∀ z ∈ Metric.sphere c R, Filter.Tendsto (fun n => F_eps n z) l (nhds (F_lim z)))
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    Filter.Tendsto
      (fun n => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • F_eps n ζ) l
      (nhds ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • F_lim ζ)) := by
  have h_2piI : Continuous (fun (I_val : ℂ) => (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • I_val) := by
    fun_prop
  apply h_2piI.continuousAt.tendsto.comp
  change Filter.Tendsto
    (fun n => ∫ θ in (0:ℝ)..(2 * Real.pi),
      deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • F_eps n (circleMap c R θ))) l
    (nhds (∫ θ in (0:ℝ)..(2 * Real.pi),
      deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • F_lim (circleMap c R θ))))
  have hd_pos : 0 < R - dist w c := sub_pos.mpr (Metric.mem_ball.mp hw)
  let bound : ℝ → ℝ := fun _ => R * (R - dist w c)⁻¹ * max M 0
  have h_bound_int : IntervalIntegrable bound MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have h_cm_sphere : ∀ θ : ℝ, circleMap c R θ ∈ Metric.sphere c R := by
    intro θ
    rw [Metric.mem_sphere, circleMap, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h_diff_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
    intro θ h_sub
    have heq : circleMap c R θ = w := sub_eq_zero.mp h_sub
    have h_dist1 : dist (circleMap c R θ) c = R := by
      have := h_cm_sphere θ
      rwa [Metric.mem_sphere] at this
    rw [heq] at h_dist1
    have h_dist2 : dist w c < R := Metric.mem_ball.mp hw
    linarith
  have h_inv_le : ∀ θ : ℝ, ‖(circleMap c R θ - w)⁻¹‖ ≤ (R - dist w c)⁻¹ := by
    intro θ
    rw [norm_inv]
    have h1 : dist (circleMap c R θ) c ≤ dist (circleMap c R θ) w + dist w c := dist_triangle _ _ _
    have h2 : dist (circleMap c R θ) c = R := by
      have := h_cm_sphere θ
      rwa [Metric.mem_sphere] at this
    rw [h2] at h1
    have h_norm : dist (circleMap c R θ) w = ‖circleMap c R θ - w‖ := dist_eq_norm _ _
    rw [h_norm, dist_comm w c] at h1
    have h_le : R - dist c w ≤ ‖circleMap c R θ - w‖ := by linarith
    rw [dist_comm c w] at h_le
    have h_norm_pos : 0 < ‖circleMap c R θ - w‖ := by
      rw [norm_pos_iff]
      exact h_diff_ne θ
    exact (inv_le_inv₀ h_norm_pos hd_pos).mpr h_le
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [h_cont] with n hn
    have h_cont_on : Continuous (fun θ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • F_eps n (circleMap c R θ))) := by
      have h_cm_cont : Continuous (circleMap c R) := continuous_circleMap c R
      have h_der_cont : Continuous (deriv (circleMap c R)) := continuous_deriv_circleMap' c R
      have h_inv_cont : Continuous (fun θ => (circleMap c R θ - w)⁻¹) := by
        exact (h_cm_cont.sub continuous_const).inv₀ h_diff_ne
      have h_F_cont : Continuous (fun θ => F_eps n (circleMap c R θ)) :=
        hn.comp_continuous h_cm_cont h_cm_sphere
      exact h_der_cont.smul (h_inv_cont.smul h_F_cont)
    exact h_cont_on.aestronglyMeasurable
  · filter_upwards [hM] with n hMn
    refine ae_of_all _ ?_
    intro θ _hθ
    dsimp [bound]
    rw [norm_mul, norm_mul]
    have h_deriv_norm : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, circleMap,
        zero_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    rw [h_deriv_norm]
    have h_fn_le : ‖F_eps n (circleMap c R θ)‖ ≤ max M 0 :=
      (hMn _ (h_cm_sphere θ)).trans (le_max_left _ _)
    have h_mul1 : R * ‖(circleMap c R θ - w)⁻¹‖ ≤ R * (R - dist w c)⁻¹ :=
      mul_le_mul_of_nonneg_left (h_inv_le θ) hR.le
    have h_mul2 : R * ‖(circleMap c R θ - w)⁻¹‖ * ‖F_eps n (circleMap c R θ)‖ ≤
        R * (R - dist w c)⁻¹ * max M 0 :=
      mul_le_mul h_mul1 h_fn_le (norm_nonneg _) (mul_nonneg hR.le (inv_nonneg.mpr hd_pos.le))
    rw [← mul_assoc]
    exact h_mul2
  · exact h_bound_int
  · refine ae_of_all _ ?_
    intro θ _hθ
    refine Tendsto.smul tendsto_const_nhds ?_
    refine Tendsto.smul tendsto_const_nhds ?_
    exact h_pt (circleMap c R θ) (h_cm_sphere θ)

lemma limUnder_circleIntegral_cauchy_of_dominated
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (F_eps : ι → ℂ → ℂ) (F_lim : ℂ → ℂ)
    (h_cont : ∀ᶠ n in l, ContinuousOn (F_eps n) (Metric.sphere c R))
    (M : ℝ) (hM : ∀ᶠ n in l, ∀ z ∈ Metric.sphere c R, ‖F_eps n z‖ ≤ M)
    (h_pt : ∀ z ∈ Metric.sphere c R, Filter.Tendsto (fun n => F_eps n z) l (nhds (F_lim z)))
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    limUnder l (fun n => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • F_eps n ζ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • F_lim ζ := by
  have h := tendsto_circleIntegral_cauchy_of_dominated hR F_eps F_lim h_cont M hM h_pt hw
  exact h.limUnder_eq

lemma posOrthant_ball_inter_nonempty (n : ℕ) (ρ : ℝ) (hρ_pos : 0 < ρ) :
    (Metric.ball (0 : Fin n → ℂ) ρ ∩ TubeDomain (PosOrthant n)).Nonempty := by
  let z : Fin n → ℂ := fun _ => ((ρ / 2 : ℝ) : ℂ) * Complex.I
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_ball]
    apply (dist_pi_lt_iff hρ_pos).mpr
    intro i
    dsimp [z]
    rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hρ_pos).le]
    exact half_lt_self hρ_pos
  · intro i
    dsimp [z]
    simp [Complex.mul_im, half_pos hρ_pos]

lemma negOrthant_ball_inter_nonempty (n : ℕ) (ρ : ℝ) (hρ_pos : 0 < ρ) :
    (Metric.ball (0 : Fin n → ℂ) ρ ∩ TubeDomain (NegOrthant n)).Nonempty := by
  let z : Fin n → ℂ := fun _ => - (((ρ / 2 : ℝ) : ℂ) * Complex.I)
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_ball]
    apply (dist_pi_lt_iff hρ_pos).mpr
    intro i
    dsimp [z]
    rw [dist_zero_right, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hρ_pos).le]
    exact half_lt_self hρ_pos
  · intro i
    dsimp [z]
    simp [Complex.mul_im, half_pos hρ_pos]

lemma analyticAt_circleIntegral_cauchy {K : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hK : CircleIntegrable K c R) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    AnalyticAt ℂ (fun u => (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ ζ in C(c, R), (ζ - u)⁻¹ • K ζ) w := by
  lift R to NNReal using hR.le
  have hw' : w ∈ Metric.eball c R := by
    rw [Metric.eball_coe]
    exact hw
  have h_series := hasFPowerSeriesOn_cauchy_integral hK hR
  exact h_series.analyticAt_of_mem hw'

lemma orthant_sum_mem_cone_2d
    (V_plus : Set (Fin 2 → ℝ)) (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    (∑ j, v j) ∈ V_plus := by
  have hk_pos : 0 < (2 : ℕ) := by decide
  have h_ones : ∀ j : Fin 2, 0 < (1 : ℝ) := fun _ => by positivity
  have h_sum := sum_pos_smul_mem_of_convex_cone hk_pos hV_plus_convex hV_plus_cone
    v hv (fun _ => 1) h_ones
  have heq_sum : (∑ j, (1 : ℝ) • v j) = ∑ j, v j := by simp
  rwa [heq_sum] at h_sum

lemma orthant_slice_analytic_2d
    (V_plus U : Set (Fin 2 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 2 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 2 → ℝ => -v) '' V_plus)))
    (x : Fin 2 → ℝ) (hx_U : x ∈ U)
    (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    ∃ ρ > 0, AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 ρ) := by
  have hu_mem := orthant_sum_mem_cone_2d V_plus hV_plus_convex hV_plus_cone v hv
  have h_slice := slice_analytic_at_zero V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U (∑ j, v j) hu_mem
  exact Metric.mem_nhds_iff.mp h_slice.eventually_analyticAt

lemma orthant_slice0_analytic_2d
    (V_plus U : Set (Fin 2 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 2 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 2 → ℝ => -v) '' V_plus)))
    (x : Fin 2 → ℝ) (hx_U : x ∈ U)
    (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    AnalyticAt ℂ (slice_fun f (fun i => (x i : ℂ)) (v 0)) 0 :=
  slice_analytic_at_zero V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U (v 0) (hv 0)

lemma orthant_slice1_analytic_2d
    (V_plus U : Set (Fin 2 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 2 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 2 → ℝ => -v) '' V_plus)))
    (x : Fin 2 → ℝ) (hx_U : x ∈ U)
    (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    AnalyticAt ℂ (slice_fun f (fun i => (x i : ℂ)) (v 1)) 0 :=
  slice_analytic_at_zero V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U (v 1) (hv 1)

lemma orthant_kernel_holo_plus_2d
    (V_plus : Set (Fin 2 → ℝ)) (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (f : (Fin 2 → ℂ) → ℂ) (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    DifferentiableOn ℂ (f ∘ cAffine (Matrix.of fun i j => v j i) x)
      (TubeDomain (PosOrthant 2)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => v j i
  have hn : 0 < (2 : ℕ) := by decide
  exact h_holo_plus.comp (differentiable_cAffine M x).differentiableOn
    (fun w hw => cAffine_mem_tube_plus hn hV_plus_convex hV_plus_cone v hv x w hw)

lemma orthant_kernel_holo_minus_2d
    (V_plus : Set (Fin 2 → ℝ)) (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 2 → ℝ => -v) '' V_plus)))
    (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    DifferentiableOn ℂ (f ∘ cAffine (Matrix.of fun i j => v j i) x)
      (TubeDomain (NegOrthant 2)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => v j i
  have hn : 0 < (2 : ℕ) := by decide
  exact h_holo_minus.comp (differentiable_cAffine M x).differentiableOn
    (fun w hw => cAffine_mem_tube_minus hn hV_plus_convex hV_plus_cone v hv x w hw)

lemma orthant_kernel_slice0_analytic_2d
    (V_plus U : Set (Fin 2 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 2 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 2 → ℝ => -v) '' V_plus)))
    (x : Fin 2 → ℝ) (hx_U : x ∈ U)
    (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    AnalyticAt ℂ
      (fun t : ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x)
        (fun i => if i = 0 then t else 0)) 0 := by
  have heq :
      (fun t : ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x)
        (fun i => if i = 0 then t else 0)) =
      slice_fun f (fun i => (x i : ℂ)) (v 0) := by
    ext t
    dsimp [Function.comp, slice_fun]
    congr 1
    ext i
    fin_cases i
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp; ring
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp; ring
  rw [heq]
  exact orthant_slice0_analytic_2d V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U v hv

lemma orthant_kernel_slice1_analytic_2d
    (V_plus U : Set (Fin 2 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 2 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 2 → ℝ => -v) '' V_plus)))
    (x : Fin 2 → ℝ) (hx_U : x ∈ U)
    (v : Fin 2 → (Fin 2 → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    AnalyticAt ℂ
      (fun t : ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x)
        (fun i => if i = 1 then t else 0)) 0 := by
  have heq :
      (fun t : ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x)
        (fun i => if i = 1 then t else 0)) =
      slice_fun f (fun i => (x i : ℂ)) (v 1) := by
    ext t
    dsimp [Function.comp, slice_fun]
    congr 1
    ext i
    fin_cases i
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp; ring
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp; ring
  rw [heq]
  exact orthant_slice1_analytic_2d V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U v hv

lemma orthant_kernel_diag_analytic_2d
    (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ))
    (ρ : ℝ)
    (hg_an : AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 ρ)) :
    AnalyticOnNhd ℂ (fun t : ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => t))
      (Metric.ball 0 ρ) := by
  have heq : (fun t : ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => t)) =
      slice_fun f (fun i => (x i : ℂ)) (∑ j, v j) := by
    ext t
    dsimp [Function.comp, slice_fun]
    congr 1
    ext i
    fin_cases i
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp [Fin.sum_univ_two]; ring
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp [Fin.sum_univ_two]; ring
  rw [heq]
  exact hg_an

lemma orthant_kernel_diag_analytic_nd (n : ℕ) (hn : 0 < n)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (v : Fin n → (Fin n → ℝ))
    (ρ : ℝ)
    (hg_an : AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 ρ))
    (w : Fin n → ℂ) (hw : w ∈ Metric.ball 0 ρ) (hdiag : ∀ i, w i = w ⟨0, hn⟩) :
    ∃ F : (Fin n → ℂ) → ℂ, AnalyticAt ℂ F w ∧
      F w = (f ∘ cAffine (Matrix.of fun i j => v j i) x) w := by
  have hw0 : w ⟨0, hn⟩ ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball] at hw ⊢
    have hle := dist_le_pi_dist w 0 ⟨0, hn⟩
    exact lt_of_le_of_lt hle hw
  let P : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ⟨0, hn⟩
  have hP : AnalyticAt ℂ P w := P.analyticAt w
  let G1 : ℂ → ℂ := slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)
  have hG1 : AnalyticAt ℂ G1 (P w) := hg_an (w ⟨0, hn⟩) hw0
  have h_comp : AnalyticAt ℂ (G1 ∘ P) w := hG1.comp hP
  use (G1 ∘ P)
  refine ⟨h_comp, ?_⟩
  dsimp [G1, Function.comp, slice_fun, P]
  congr 1
  ext i
  dsimp [cAffine, Matrix.mulVec, dotProduct]
  have heq : (∑ j : Fin n, (v j i : ℂ) * w j) = (∑ j : Fin n, (v j i : ℂ) * w ⟨0, hn⟩) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hdiag j]
  rw [heq, ← Finset.sum_mul]
  have hsum : ((∑ j : Fin n, v j) i : ℂ) = ∑ j : Fin n, (v j i : ℂ) := by
    simp [Finset.sum_apply]
  rw [hsum]
  ring

lemma orthant_kernel_analytic_1d
    (f : (Fin 1 → ℂ) → ℂ) (x : Fin 1 → ℝ) (v : Fin 1 → (Fin 1 → ℝ))
    (ρ : ℝ)
    (hg_an : AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 ρ)) :
    AnalyticOnNhd ℂ (f ∘ cAffine (Matrix.of fun i j => v j i) x) (Metric.ball 0 ρ) := by
  intro w hw
  have hw0 : w 0 ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball] at hw ⊢
    have hle := dist_le_pi_dist w 0 0
    exact lt_of_le_of_lt hle hw
  let P : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hP : AnalyticAt ℂ P w := P.analyticAt w
  let G1 : ℂ → ℂ := slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)
  have hG1 : AnalyticAt ℂ G1 (P w) := hg_an (w 0) hw0
  have h_comp : AnalyticAt ℂ (G1 ∘ P) w := hG1.comp hP
  have heq : (f ∘ cAffine (Matrix.of fun i j => v j i) x) = G1 ∘ P := by
    ext u
    dsimp [G1, Function.comp, slice_fun, P]
    congr 1
    ext i
    fin_cases i
    dsimp [cAffine, Matrix.mulVec, dotProduct]
    simp
    ring
  rw [heq]
  exact h_comp

lemma orthant_kernel_diag_pullback_2d
    (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ))
    (ρ : ℝ)
    (hg_an : AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 ρ))
    (w : Fin 2 → ℂ) (hw : w ∈ Metric.ball 0 ρ) :
    AnalyticAt ℂ
      (fun u : Fin 2 → ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => u 0)) w := by
  have hw0 : w 0 ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball] at hw ⊢
    have hle := dist_le_pi_dist w 0 0
    exact lt_of_le_of_lt hle hw
  let P : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hP : AnalyticAt ℂ P w := P.analyticAt w
  let G1 : ℂ → ℂ := slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)
  have hG1 : AnalyticAt ℂ G1 (P w) := hg_an (w 0) hw0
  have h_comp : AnalyticAt ℂ (G1 ∘ P) w := hG1.comp hP
  have heq :
      (fun u : Fin 2 → ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => u 0)) =
      G1 ∘ P := by
    ext u
    dsimp [G1, Function.comp, slice_fun, P]
    congr 1
    ext i; fin_cases i
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp [Fin.sum_univ_two]; ring
    · dsimp [cAffine, Matrix.mulVec, dotProduct]; simp [Fin.sum_univ_two]; ring
  rw [heq]
  exact h_comp

lemma cAffine_consFin_eq {k : ℕ} (v : Fin (k + 1) → (Fin (k + 1) → ℝ)) (x : Fin (k + 1) → ℝ)
    (w' : Fin k → ℂ) (z : ℂ) (i : Fin (k + 1)) :
    cAffine (Matrix.of fun i j => v j i) x (consFin w' z) i =
      (x i : ℂ) + (∑ j : Fin k, (v (Fin.castSucc j) i : ℂ) * w' j) +
        (v (Fin.last k) i : ℂ) * z := by
  dsimp [cAffine, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp [consFin]
  ring

lemma orthant_kernel_polydisc_radius_nd (n : ℕ) (w : Fin n → ℂ) (ρ : ℝ) (hw : w ∈ Metric.ball 0 ρ) :
    let r : Fin n → ℝ := fun i => (ρ - dist (w i) 0) / 2
    (∀ i, 0 < r i) ∧ (∀ i, dist (w i) 0 + r i < ρ) ∧
    (∀ i, Metric.closedBall (w i) (r i) ⊆ Metric.ball (0 : ℂ) ρ) := by
  intro r
  have hr_pos : ∀ i, 0 < r i := by
    intro i
    have hwi : dist (w i) 0 < ρ := lt_of_le_of_lt (dist_le_pi_dist w 0 i) (Metric.mem_ball.mp hw)
    dsimp [r]; linarith
  have hr_sum : ∀ i, dist (w i) 0 + r i < ρ := by
    intro i
    have hwi : dist (w i) 0 < ρ := lt_of_le_of_lt (dist_le_pi_dist w 0 i) (Metric.mem_ball.mp hw)
    dsimp [r]; linarith
  have h_sub : ∀ i, Metric.closedBall (w i) (r i) ⊆ Metric.ball (0 : ℂ) ρ := by
    intro i z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have h_tri := dist_triangle z (w i) 0
    have hwi : dist (w i) 0 < ρ := lt_of_le_of_lt (dist_le_pi_dist w 0 i) (Metric.mem_ball.mp hw)
    dsimp [r] at hz ⊢
    linarith
  exact ⟨hr_pos, hr_sum, h_sub⟩

lemma orthant_kernel_torus_analytic_2d
    (w : Fin 2 → ℂ) (ρ : ℝ) (hw : w ∈ Metric.ball 0 ρ) :
    let c : Fin 2 → ℂ := w
    let r : Fin 2 → ℝ := fun i => (ρ - dist (w i) 0) / 2
    ∀ ζ₀ ∈ Metric.sphere (c 0) (r 0), ∀ ζ₁ ∈ Metric.sphere (c 1) (r 1),
      AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹ * (ζ₁ - u 1)⁻¹) w := by
  intro c r ζ₀ h0 ζ₁ h1
  rcases orthant_kernel_polydisc_radius_nd 2 w ρ hw with ⟨hr_pos, _, _⟩
  have h_ne0 : ζ₀ ≠ w 0 := by
    rw [Metric.mem_sphere] at h0
    intro h_eq
    dsimp [c] at h0; subst h_eq; rw [dist_self] at h0
    have hr0 := hr_pos 0; dsimp [r] at h0; linarith
  have h_ne1 : ζ₁ ≠ w 1 := by
    rw [Metric.mem_sphere] at h1
    intro h_eq
    dsimp [c] at h1; subst h_eq; rw [dist_self] at h1
    have hr1 := hr_pos 1; dsimp [r] at h1; linarith
  exact analyticAt_cauchy_kernel_prod h_ne0 h_ne1

lemma analyticAt_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g F : E → ℂ} {w : E} (hF : AnalyticAt ℂ F w) (h_eq : F =ᶠ[nhds w] g) :
    AnalyticAt ℂ g w := hF.congr h_eq

lemma cAffine_diag_eq (n : ℕ) (_hn : 0 < n)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (v : Fin n → (Fin n → ℝ)) (t : ℂ) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => t) =
      slice_fun f (fun i => (x i : ℂ)) (∑ j, v j) t := by
  dsimp [slice_fun, Function.comp]
  congr 1
  ext i
  dsimp [cAffine, Matrix.mulVec, dotProduct]
  congr 1
  rw [← Finset.sum_mul]
  have hsum : ((∑ j : Fin n, v j) i : ℂ) = ∑ j : Fin n, (v j i : ℂ) := by
    simp [Finset.sum_apply]
  rw [hsum, mul_comm]

lemma orthant_kernel_analytic_2d_cauchy_rep
    (w : Fin 2 → ℂ) (ρ : ℝ) (hw : w ∈ Metric.ball 0 ρ) :
    let c : Fin 2 → ℂ := w
    let r : Fin 2 → ℝ := fun i => (ρ - dist (w i) 0) / 2
    (∀ i : Fin 2, 0 < r i) ∧
    (∀ i : Fin 2, w i ∈ Metric.ball (c i) (r i)) ∧
    (∀ ζ₀ ∈ Metric.sphere (c 0) (r 0), ∀ ζ₁ ∈ Metric.sphere (c 1) (r 1),
      AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹ * (ζ₁ - u 1)⁻¹) w) := by
  intro c r
  rcases orthant_kernel_polydisc_radius_nd 2 w ρ hw with ⟨hr_pos, _, _⟩
  have hw_in : ∀ i : Fin 2, w i ∈ Metric.ball (c i) (r i) := by
    intro i; dsimp [c]; rw [Metric.mem_ball, dist_self]; exact hr_pos i
  have h_torus := orthant_kernel_torus_analytic_2d w ρ hw
  exact ⟨hr_pos, hw_in, h_torus⟩

lemma orthant_kernel_analytic_nd_cauchy_rep (n : ℕ) (_hn : 0 < n)
    (w : Fin n → ℂ) (ρ : ℝ) (hw : w ∈ Metric.ball 0 ρ) :
    let c : Fin n → ℂ := w
    let r : Fin n → ℝ := fun i => (ρ - dist (w i) 0) / 2
    (∀ i : Fin n, 0 < r i) ∧
    (∀ i : Fin n, w i ∈ Metric.ball (c i) (r i)) ∧
    (∀ i : Fin n, ∀ ζ ∈ Metric.sphere (c i) (r i), ζ ≠ w i) := by
  intro c r
  rcases orthant_kernel_polydisc_radius_nd n w ρ hw with ⟨hr_pos, _, _⟩
  have hw_in : ∀ i : Fin n, w i ∈ Metric.ball (c i) (r i) := by
    intro i; dsimp [c]; rw [Metric.mem_ball, dist_self]; exact hr_pos i
  have h_ne : ∀ i : Fin n, ∀ ζ ∈ Metric.sphere (c i) (r i), ζ ≠ w i := by
    intro i ζ hζ h_eq
    rw [Metric.mem_sphere] at hζ
    dsimp [c] at hζ; subst h_eq; rw [dist_self] at hζ
    have hri := hr_pos i; dsimp [r] at hζ; linarith
  exact ⟨hr_pos, hw_in, h_ne⟩

lemma orthant_kernel_2d_diag_ident
    (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)) (t : ℂ) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => t) =
      slice_fun f (fun i => (x i : ℂ)) (∑ j, v j) t := by
  dsimp [slice_fun, Function.comp]
  congr 1
  ext i
  dsimp [cAffine, Matrix.mulVec, dotProduct]
  congr 1
  rw [← Finset.sum_mul]
  have hsum : ((∑ j : Fin 2, v j) i : ℂ) = ∑ j : Fin 2, (v j i : ℂ) := by
    simp [Finset.sum_apply]
  rw [hsum, mul_comm]

lemma orthant_kernel_2d_diag_proj_comp
    (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)) :
    (fun u : Fin 2 → ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => u 0)) =
      ((slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) ∘
        ((ContinuousLinearMap.proj ⟨0, by decide⟩ : (Fin 2 → ℂ) →L[ℂ] ℂ))) := by
  ext u
  dsimp [Function.comp]
  exact orthant_kernel_2d_diag_ident f x v (u 0)

lemma orthant_kernel_2d_diag_eval_eq
    (w : Fin 2 → ℂ) (hdiag : w 0 = w 1) :
    (fun _ => w 0) = w := by
  ext i; fin_cases i
  · rfl
  · exact hdiag

lemma orthant_kernel_2d_eval_on_diag
    (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ))
    (w : Fin 2 → ℂ) (hdiag : w 0 = w 1) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) w =
      ((slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) ∘
        ((ContinuousLinearMap.proj ⟨0, by decide⟩ : (Fin 2 → ℂ) →L[ℂ] ℂ))) w := by
  have heq := orthant_kernel_2d_diag_eval_eq w hdiag
  rw [← heq]
  have hcomp := congr_fun (orthant_kernel_2d_diag_proj_comp f x v) w
  exact hcomp

lemma orthant_kernel_nd_diag_ident (n : ℕ) (_hn : 0 < n)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (v : Fin n → (Fin n → ℝ)) (t : ℂ) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => t) =
      slice_fun f (fun i => (x i : ℂ)) (∑ j, v j) t := by
  dsimp [slice_fun, Function.comp]
  congr 1
  ext i
  dsimp [cAffine, Matrix.mulVec, dotProduct]
  congr 1
  rw [← Finset.sum_mul]
  have hsum : ((∑ j : Fin n, v j) i : ℂ) = ∑ j : Fin n, (v j i : ℂ) := by
    simp [Finset.sum_apply]
  rw [hsum, mul_comm]

lemma orthant_kernel_nd_diag_proj_comp (n : ℕ) (hn : 0 < n)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (v : Fin n → (Fin n → ℝ)) :
    (fun u : Fin n → ℂ => (f ∘ cAffine (Matrix.of fun i j => v j i) x) (fun _ => u ⟨0, hn⟩)) =
      ((slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) ∘
        ((ContinuousLinearMap.proj ⟨0, hn⟩ : (Fin n → ℂ) →L[ℂ] ℂ))) := by
  ext u
  dsimp [Function.comp]
  exact orthant_kernel_nd_diag_ident n hn f x v (u ⟨0, hn⟩)


end QFT
