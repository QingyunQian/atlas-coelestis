import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# PT-09 · Miscibility gap of the regular solution (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/RegularSolution.lean`, under
the same names. Catalogue id PT-09.

**Proof sketch.** Direct differentiation gives `f'(c) = Ω(1 − 2c) + kT(ln c − ln(1 − c))` and
`f''(c) = −2Ω + kT/(c(1 − c))` on `(0, 1)`. Since `0 < c(1 − c) ≤ 1/4` with equality only at
`c = 1/2`, the spinodal equation `c(1 − c) = kT/(2Ω)` has a solution iff `kT ≤ Ω/2`; its roots are
`(1 ± √(1 − 2kT/Ω))/2`, a double root `1/2` when `kT = Ω/2`. If `kT ≥ Ω/2` then `f'' ≥ 0` and `f`
is convex. If `kT < Ω/2`, the bound `ln((1 − c)/c) ≤ (1 − 2c)/c` gives `f' > 0` on
`(kT/Ω, 1/2)`, so `f(kT/Ω) < f(1/2) = (f(kT/Ω) + f(1 − kT/Ω))/2`, which violates convexity. For
the binodal, `f' < 0` on `(0, c₀]` with `c₀ = e^{−Ω/kT}/2`; a minimizer `m` of `f` on
`[c₀, 1/2]` (extreme value theorem) is then, using the symmetry `f(c) = f(1 − c)`, a global
minimizer on `(0, 1)`, hence `f'(m) = 0`, and `m ≠ 1/2` because `f(kT/Ω) < f(1/2)`.
-/

namespace Coelestis.PhaseTransformations

open Real Set

/-- Regular-solution (Bragg–Williams, Hildebrand) free energy of mixing per site, in energy units:
`f(c) = Ω c(1 − c) + kT [c ln c + (1 − c) ln(1 − c)]`, with `Ω` the interaction parameter and
`kT` the thermal energy. Meaningful for `0 < c < 1`. -/
noncomputable def regularSolutionFreeEnergy (Ω kT c : ℝ) : ℝ :=
  Ω * c * (1 - c) + kT * (c * log c + (1 - c) * log (1 - c))

/-- The smaller spinodal composition `(1 − √(1 − 2kT/Ω))/2`, root of `c(1 − c) = kT/(2Ω)`. -/
noncomputable def spinodalComposition (Ω kT : ℝ) : ℝ := (1 - √(1 - 2 * kT / Ω)) / 2

/-- Symmetry of the regular-solution free energy under exchange of the two components. -/
theorem regularSolutionFreeEnergy_one_sub (Ω kT c : ℝ) :
    regularSolutionFreeEnergy Ω kT (1 - c) = regularSolutionFreeEnergy Ω kT c := by
  unfold regularSolutionFreeEnergy
  rw [sub_sub_cancel]
  ring

/-- First derivative: `f'(c) = Ω(1 − 2c) + kT(ln c − ln(1 − c))` on `(0, 1)`. -/
theorem hasDerivAt_regularSolutionFreeEnergy (Ω kT : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (regularSolutionFreeEnergy Ω kT)
      (Ω * (1 - 2 * c) + kT * (log c - log (1 - c))) c := by
  have h0 : c ≠ 0 := hc.1.ne'
  have h1 : (1 - c) ≠ 0 := (sub_pos.mpr hc.2).ne'
  have hA := ((hasDerivAt_id c).const_mul Ω).mul ((hasDerivAt_id c).const_sub 1)
  have hB : HasDerivAt (fun x => x * log x) (log c + 1) c := Real.hasDerivAt_mul_log h0
  have hC := (Real.hasDerivAt_mul_log h1).comp c ((hasDerivAt_id c).const_sub 1)
  have := hA.add ((hB.add hC).const_mul kT)
  convert this using 1
  · funext x; simp [regularSolutionFreeEnergy, Function.comp]
  · simp; ring

private theorem hasDerivAt_fd (Ω kT : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => Ω * (1 - 2 * x) + kT * (log x - log (1 - x)))
      (-2 * Ω + kT / (c * (1 - c))) c := by
  have h0 : c ≠ 0 := hc.1.ne'
  have h1 : (1 - c) ≠ 0 := (sub_pos.mpr hc.2).ne'
  have hA := (((hasDerivAt_id c).const_mul 2).const_sub 1).const_mul Ω
  have hB := ((Real.hasDerivAt_log h0).sub (((hasDerivAt_id c).const_sub 1).log h1)).const_mul kT
  refine (hA.add hB).congr_deriv ?_
  simp
  field_simp
  ring

private theorem deriv_eventually (Ω kT : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    deriv (regularSolutionFreeEnergy Ω kT) =ᶠ[nhds c]
      fun x => Ω * (1 - 2 * x) + kT * (log x - log (1 - x)) := by
  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
  exact (hasDerivAt_regularSolutionFreeEnergy Ω kT hx).deriv

/-- Second derivative: `f''(c) = −2Ω + kT/(c(1 − c))` on `(0, 1)`. -/
theorem deriv_deriv_regularSolutionFreeEnergy (Ω kT : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = -2 * Ω + kT / (c * (1 - c)) := by
  rw [(deriv_eventually Ω kT hc).deriv_eq, (hasDerivAt_fd Ω kT hc).deriv]

/-- Spinodal condition: for `Ω > 0`, `f''(c) = 0` iff `c(1 − c) = kT/(2Ω)`. -/
theorem regularSolution_spinodal_iff {Ω kT c : ℝ} (hΩ : 0 < Ω) (hc : c ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0 ↔ c * (1 - c) = kT / (2 * Ω) := by
  rw [deriv_deriv_regularSolutionFreeEnergy Ω kT hc, eq_div_iff (by positivity : (2 * Ω) ≠ 0)]
  have hp : 0 < c * (1 - c) := mul_pos hc.1 (sub_pos.mpr hc.2)
  constructor
  · intro h
    have : kT / (c * (1 - c)) = 2 * Ω := by linarith
    rw [div_eq_iff hp.ne'] at this
    linarith
  · intro h
    have : kT / (c * (1 - c)) = 2 * Ω := by
      rw [div_eq_iff hp.ne']; linarith
    linarith

private theorem spinodalComposition_spec {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hle : kT ≤ Ω / 2) :
    spinodalComposition Ω kT ∈ Ioo (0 : ℝ) 1 ∧ spinodalComposition Ω kT ≤ 1 / 2 ∧
      spinodalComposition Ω kT * (1 - spinodalComposition Ω kT) = kT / (2 * Ω) := by
  set s := √(1 - 2 * kT / Ω) with hs
  have harg0 : 0 ≤ 1 - 2 * kT / Ω := by
    rw [sub_nonneg, div_le_one hΩ]; linarith
  have harg1 : 1 - 2 * kT / Ω < 1 := by
    have : 0 < 2 * kT / Ω := by positivity
    linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 - 2 * kT / Ω := Real.sq_sqrt harg0
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using harg1
  unfold spinodalComposition
  rw [← hs]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_⟩
  have : (1 - s) / 2 * (1 - (1 - s) / 2) = (1 - s ^ 2) / 4 := by ring
  rw [this, hsq]
  field_simp
  ring

private theorem spinodalComposition_lt_half {Ω kT : ℝ} (hΩ : 0 < Ω) (hlt : kT < Ω / 2) :
    spinodalComposition Ω kT < 1 / 2 := by
  have harg : 0 < 1 - 2 * kT / Ω := by
    rw [sub_pos, div_lt_one hΩ]; linarith
  have : 0 < √(1 - 2 * kT / Ω) := Real.sqrt_pos.mpr harg
  unfold spinodalComposition
  linarith

/-- The smaller spinodal composition lies in `(0, 1/2)` when `0 < kT < Ω/2`. -/
theorem spinodalComposition_mem {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) (hlt : kT < Ω / 2) :
    spinodalComposition Ω kT ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨(spinodalComposition_spec hΩ hkT hlt.le).1.1, spinodalComposition_lt_half hΩ hlt⟩

/-- Spinodal points exist iff `kT ≤ Ω/2`. -/
theorem regularSolution_exists_spinodal_iff {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) :
    (∃ c ∈ Ioo (0 : ℝ) 1, deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0) ↔
      kT ≤ Ω / 2 := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [regularSolution_spinodal_iff hΩ hc] at h
    have hq : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * c - 1)]
    rw [h, div_le_iff₀ (by positivity)] at hq
    linarith
  · intro hle
    obtain ⟨hmem, -, heq⟩ := spinodalComposition_spec hΩ hkT hle
    exact ⟨_, hmem, (regularSolution_spinodal_iff hΩ hmem).mpr heq⟩

/-- Below the critical temperature (`0 < kT < Ω/2`) the spinodal points are exactly the two
distinct compositions `c_s` and `1 − c_s`, with `c_s = spinodalComposition Ω kT`. -/
theorem regularSolution_spinodal_set_of_lt {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hlt : kT < Ω / 2) :
    {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0} =
      {spinodalComposition Ω kT, 1 - spinodalComposition Ω kT} := by
  obtain ⟨hmem, -, heq⟩ := spinodalComposition_spec hΩ hkT hlt.le
  set cs := spinodalComposition Ω kT
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hc, h⟩
    rw [regularSolution_spinodal_iff hΩ hc, ← heq] at h
    have : (c - cs) * (c - (1 - cs)) = 0 := by linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact ⟨hmem, (regularSolution_spinodal_iff hΩ hmem).mpr heq⟩
    · have hmem' : 1 - cs ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      refine ⟨hmem', (regularSolution_spinodal_iff hΩ hmem').mpr ?_⟩
      rw [← heq]; ring

/-- At the critical temperature `kT = Ω/2` the two spinodal points merge into the double root
`c = 1/2`: the critical point. -/
theorem regularSolution_spinodal_set_critical {Ω : ℝ} (hΩ : 0 < Ω) :
    {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy Ω (Ω / 2))) c = 0} =
      {1 / 2} := by
  ext c
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hc, h⟩
    rw [regularSolution_spinodal_iff hΩ hc] at h
    have h' : c * (1 - c) = 1 / 4 := by rw [h]; field_simp; ring
    have : (2 * c - 1) ^ 2 = 0 := by linear_combination (-4 : ℝ) * h'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · rintro rfl
    have hc : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨hc, (regularSolution_spinodal_iff hΩ hc).mpr ?_⟩
    field_simp; ring

/-- The critical temperature `kT_c = Ω/2` is the highest temperature at which a spinodal point
exists. -/
theorem regularSolution_isGreatest_spinodal_temperature {Ω : ℝ} (hΩ : 0 < Ω) :
    IsGreatest {kT | 0 < kT ∧ ∃ c ∈ Ioo (0 : ℝ) 1,
      deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0} (Ω / 2) := by
  refine ⟨⟨by positivity,
    (regularSolution_exists_spinodal_iff hΩ (by positivity)).mpr le_rfl⟩, ?_⟩
  rintro kT ⟨hkT, hex⟩
  exact (regularSolution_exists_spinodal_iff hΩ hkT).mp hex

private theorem continuousOn_f (Ω kT : ℝ) {s : Set ℝ} (hs : s ⊆ Ioo (0 : ℝ) 1) :
    ContinuousOn (regularSolutionFreeEnergy Ω kT) s := fun _x hx =>
  (hasDerivAt_regularSolutionFreeEnergy Ω kT (hs hx)).continuousAt.continuousWithinAt

/-- Below `T_c`, `f` is strictly increasing on `[kT/Ω, 1/2]`. -/
private theorem strictMonoOn_near_half {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hlt : kT < Ω / 2) :
    StrictMonoOn (regularSolutionFreeEnergy Ω kT) (Icc (kT / Ω) (1 / 2)) := by
  have hc1 : 0 < kT / Ω := by positivity
  have hc1' : kT / Ω < 1 / 2 := by rw [div_lt_iff₀ hΩ]; linarith
  have hsub : Icc (kT / Ω) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_f Ω kT hsub)
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  rw [(hasDerivAt_regularSolutionFreeEnergy Ω kT ⟨hx0, by linarith [hx.2]⟩).deriv]
  have hlog : log (1 - x) - log x ≤ (1 - 2 * x) / x := by
    rw [← Real.log_div hx1.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
    have e : (1 - x) / x - 1 = (1 - 2 * x) / x := by field_simp; ring
    linarith
  have hu : 0 < 1 - 2 * x := by linarith [hx.2]
  have hkx : kT < Ω * x := by
    have := hx.1; rw [div_lt_iff₀ hΩ] at this; linarith
  have key : kT * ((1 - 2 * x) / x) < Ω * (1 - 2 * x) := by
    rw [mul_div_assoc', div_lt_iff₀ hx0]; nlinarith
  nlinarith

/-- For `0 < kT < Ω/2`, `f(kT/Ω) < f(1/2)`, with `kT/Ω ∈ (0, 1/2)`. -/
private theorem f_lt_half {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) (hlt : kT < Ω / 2) :
    kT / Ω ∈ Ioo (0 : ℝ) (1 / 2) ∧
      regularSolutionFreeEnergy Ω kT (kT / Ω) < regularSolutionFreeEnergy Ω kT (1 / 2) := by
  have hc1 : 0 < kT / Ω := by positivity
  have hc1' : kT / Ω < 1 / 2 := by rw [div_lt_iff₀ hΩ]; linarith
  exact ⟨⟨hc1, hc1'⟩, strictMonoOn_near_half hΩ hkT hlt ⟨le_rfl, hc1'.le⟩
    ⟨hc1'.le, le_rfl⟩ hc1'⟩

/-- `f` is convex on `(0, 1)` iff `kT ≥ Ω/2`: above the critical temperature there is no
miscibility gap. -/
theorem regularSolution_convexOn_iff {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (regularSolutionFreeEnergy Ω kT) ↔ Ω / 2 ≤ kT := by
  constructor
  · intro hconv
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h0, h1⟩, hlt⟩ := f_lt_half hΩ hkT hcon
    have hm := hconv.2 (⟨h0, by linarith⟩ : kT / Ω ∈ Ioo (0 : ℝ) 1)
      (⟨by linarith, by linarith⟩ : 1 - kT / Ω ∈ Ioo (0 : ℝ) 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • (kT / Ω) + (1 / 2 : ℝ) • (1 - kT / Ω) = 1 / 2 := by
      simp only [smul_eq_mul]; ring
    rw [e, smul_eq_mul, smul_eq_mul, regularSolutionFreeEnergy_one_sub] at hm
    linarith
  · intro hle
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1) (continuousOn_f Ω kT subset_rfl)
      (f' := fun x => Ω * (1 - 2 * x) + kT * (log x - log (1 - x)))
      (f'' := fun x => -2 * Ω + kT / (x * (1 - x)))
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_regularSolutionFreeEnergy Ω kT hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_fd Ω kT hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hq : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
      have : 4 * kT ≤ kT / (x * (1 - x)) := by
        rw [le_div_iff₀ hp]; nlinarith
      show 0 ≤ -2 * Ω + kT / (x * (1 - x))
      linarith

/-- Binodal (common-tangent) condition: for `kT > 0` and `c ∈ (0, 1)`, `f'(c) = 0` iff
`ln((1 − c)/c) = Ω(1 − 2c)/kT`. -/
theorem regularSolution_binodal_iff {Ω kT c : ℝ} (hkT : 0 < kT) (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 c ↔
      log ((1 - c) / c) = Ω * (1 - 2 * c) / kT := by
  have hd := hasDerivAt_regularSolutionFreeEnergy Ω kT hc
  rw [Real.log_div (sub_pos.mpr hc.2).ne' hc.1.ne', eq_div_iff hkT.ne']
  constructor
  · intro h
    have := hd.unique h
    linarith
  · intro h
    convert hd using 1
    linarith

/-- `f' < 0` on `(0, c₀]`, `c₀ = e^{−Ω/kT}/2`. -/
private theorem deriv_neg_small {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) {x : ℝ}
    (hx0 : 0 < x) (hx : x ≤ exp (-(Ω / kT)) / 2) :
    Ω * (1 - 2 * x) + kT * (log x - log (1 - x)) < 0 := by
  have hE : exp (-(Ω / kT)) < 1 := by rw [Real.exp_lt_one_iff]; have := div_pos hΩ hkT; linarith
  have hxh : x < 1 / 2 := by linarith
  have h1 : log x ≤ -(Ω / kT) - log 2 := by
    have := Real.log_le_log hx0 hx
    rw [Real.log_div (exp_pos _).ne' two_ne_zero, Real.log_exp] at this
    exact this
  have h2 : -log 2 ≤ log (1 - x) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - x)
    rwa [one_div, Real.log_inv] at this
  have h3 : log x - log (1 - x) ≤ -(Ω / kT) := by linarith
  have h4 : kT * (log x - log (1 - x)) ≤ -Ω := by
    have := mul_le_mul_of_nonneg_left h3 hkT.le
    rw [mul_neg, mul_div_cancel₀ _ hkT.ne'] at this
    exact this
  nlinarith

/-- Below the critical temperature (`0 < kT < Ω/2`) there is a binodal composition
`c_b ∈ (0, 1/2)`: `f'(c_b) = f'(1 − c_b) = 0`, `f(c_b) = f(1 − c_b)`, so the horizontal line at
height `f(c_b)` is a common tangent touching `f` at `c_b` and `1 − c_b`; `c_b` solves
`ln((1 − c)/c) = Ω(1 − 2c)/kT`; and `f(c_b) ≤ f(c)` for every `c ∈ (0, 1)`, so the tangent lies
below the whole curve (the two coexisting phases are the global equilibrium). -/
theorem regularSolution_exists_binodal {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hlt : kT < Ω / 2) :
    ∃ cb ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 cb ∧
      HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 (1 - cb) ∧
      regularSolutionFreeEnergy Ω kT (1 - cb) = regularSolutionFreeEnergy Ω kT cb ∧
      log ((1 - cb) / cb) = Ω * (1 - 2 * cb) / kT ∧
      ∀ c ∈ Ioo (0 : ℝ) 1,
        regularSolutionFreeEnergy Ω kT cb ≤ regularSolutionFreeEnergy Ω kT c := by
  set f := regularSolutionFreeEnergy Ω kT with hf
  set c0 := exp (-(Ω / kT)) / 2 with hc0
  have hc0pos : 0 < c0 := by positivity
  have hE : exp (-(Ω / kT)) < 1 := by rw [Real.exp_lt_one_iff]; have := div_pos hΩ hkT; linarith
  have hc0h : c0 < 1 / 2 := by rw [hc0]; linarith
  have hsub : Icc c0 (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := c0) (b := 1 / 2)).exists_isMinOn
    ⟨c0, le_rfl, hc0h.le⟩ (continuousOn_f Ω kT hsub)
  -- `f` is antitone on `(0, c₀]`
  have hanti : AntitoneOn f (Ioc 0 c0) := by
    have hs' : Ioc 0 c0 ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (continuousOn_f Ω kT hs')
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_regularSolutionFreeEnergy Ω kT
        ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_regularSolutionFreeEnergy Ω kT ⟨hx.1, by linarith [hx.2]⟩).deriv]
      exact (deriv_neg_small hΩ hkT hx.1 hx.2.le).le
  -- global minimality on `(0, 1/2]`, then on `(0, 1)` by symmetry
  have hhalf : ∀ c ∈ Ioc (0 : ℝ) (1 / 2), f m ≤ f c := by
    intro c hc
    rcases le_or_gt c c0 with h | h
    · exact (hmin ⟨le_rfl, hc0h.le⟩).trans
        (hanti ⟨hc.1, h⟩ ⟨hc0pos, le_rfl⟩ h)
    · exact hmin ⟨h.le, hc.2⟩
  have hglob : ∀ c ∈ Ioo (0 : ℝ) 1, f m ≤ f c := by
    intro c hc
    rcases le_or_gt c (1 / 2) with h | h
    · exact hhalf c ⟨hc.1, h⟩
    · rw [hf, ← regularSolutionFreeEnergy_one_sub Ω kT c]
      exact hhalf (1 - c) ⟨by linarith [hc.2], by linarith⟩
  have hmIoo : m ∈ Ioo (0 : ℝ) 1 := hsub hm
  have hloc : IsLocalMin f m :=
    IsMinOn.isLocalMin (s := Ioo (0 : ℝ) 1) (fun c hc => hglob c hc) (isOpen_Ioo.mem_nhds hmIoo)
  have hd := hasDerivAt_regularSolutionFreeEnergy Ω kT hmIoo
  have hzero := hloc.hasDerivAt_eq_zero hd
  have hm_ne : m ≠ 1 / 2 := by
    rintro rfl
    obtain ⟨⟨h0, h1⟩, hlt'⟩ := f_lt_half hΩ hkT hlt
    have := hglob (kT / Ω) ⟨h0, by linarith⟩
    linarith
  have hmlt : m < 1 / 2 := lt_of_le_of_ne hm.2 hm_ne
  have hD0 : HasDerivAt f 0 m := hzero ▸ hd
  refine ⟨m, ⟨hmIoo.1, hmlt⟩, hD0, ?_, regularSolutionFreeEnergy_one_sub Ω kT m,
    (regularSolution_binodal_iff hkT hmIoo).mp hD0, hglob⟩
  have hm' : 1 - m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmIoo.2], by linarith [hmIoo.1]⟩
  convert hasDerivAt_regularSolutionFreeEnergy Ω kT hm' using 1
  rw [sub_sub_cancel]
  linarith

end Coelestis.PhaseTransformations
