import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# EL-03 · Two-beam interference: intensity formula and fringe visibility (proof)

Proof of the statements in `CoelestisStatements/Electromagnetism/TwoBeamInterference.lean`, under the
same names and with the same definitions.

Proof sketch:
1. `intensity_add` is Mathlib's `Complex.normSq_add`; `intensity_add_vector` is `norm_add_sq`.
2. For `E_k = √I_k e^{iφ_k}`, `|E_k|² = I_k` and `Re(E₁ E₂*) = √I₁ √I₂ cos(φ₁ − φ₂)`
   (`exp(iφ₁) exp(−iφ₂) = exp(i(φ₁ − φ₂))`, real part `cos`); `√I₁ √I₂ = √(I₁ I₂)`.
3. `−1 ≤ cos δ ≤ 1` with `cos 0 = 1`, `cos π = −1` gives the brightest and darkest fringe, hence
   `sSup` and `sInf` of the fringe pattern, hence `V = 4√(I₁I₂) / (2(I₁ + I₂))`.
4. `V ≤ 1` and the equality case are `(√I₁ − √I₂)² ≥ 0`, zero exactly when `√I₁ = √I₂`.

Catalogue id EL-03 (propositions EL-03.1 – EL-03.10).
-/

namespace Coelestis.Electromagnetism

open Complex

/-- The (cycle-averaged, up to a constant factor) intensity of a scalar complex field amplitude:
`I = |E|²`. -/
noncomputable def intensity (E : ℂ) : ℝ := Complex.normSq E

/-- The two-beam fringe pattern: the intensity `I₁ + I₂ + 2√(I₁ I₂) cos δ` as a function of the
phase difference `δ`. -/
noncomputable def fringe (I₁ I₂ δ : ℝ) : ℝ := I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos δ

/-- Michelson fringe visibility `V = (I_max − I_min) / (I_max + I_min)`, where `I_max` and `I_min`
are the supremum and infimum of the fringe pattern over all phase differences. -/
noncomputable def visibility (I₁ I₂ : ℝ) : ℝ :=
  (sSup (Set.range (fringe I₁ I₂)) - sInf (Set.range (fringe I₁ I₂))) /
    (sSup (Set.range (fringe I₁ I₂)) + sInf (Set.range (fringe I₁ I₂)))

theorem intensity_common_phase (E : ℂ) (θ : ℝ) :
    intensity (Complex.exp (θ * Complex.I) * E) = intensity E := by
  unfold intensity
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  ring

theorem intensity_add (E₁ E₂ : ℂ) :
    intensity (E₁ + E₂) = intensity E₁ + intensity E₂ + 2 * (E₁ * (starRingEnd ℂ) E₂).re :=
  Complex.normSq_add E₁ E₂

theorem two_beam_intensity {I₁ I₂ : ℝ} (h₁ : 0 ≤ I₁) (h₂ : 0 ≤ I₂) (φ₁ φ₂ : ℝ) :
    intensity (Real.sqrt I₁ * Complex.exp (φ₁ * Complex.I) +
      Real.sqrt I₂ * Complex.exp (φ₂ * Complex.I)) = fringe I₁ I₂ (φ₁ - φ₂) := by
  have hk : ∀ (I φ : ℝ), 0 ≤ I → intensity (Real.sqrt I * Complex.exp (φ * Complex.I)) = I := by
    intro I φ hI
    unfold intensity
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I, Real.mul_self_sqrt hI]
    ring
  rw [intensity_add, hk I₁ φ₁ h₁, hk I₂ φ₂ h₂, fringe, Real.sqrt_mul h₁]
  have hconj : (starRingEnd ℂ) (Complex.exp (φ₂ * Complex.I)) = Complex.exp ((-φ₂ : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hprod : (Real.sqrt I₁ * Complex.exp (φ₁ * Complex.I) *
      (starRingEnd ℂ) (Real.sqrt I₂ * Complex.exp (φ₂ * Complex.I))) =
      ((Real.sqrt I₁ * Real.sqrt I₂ : ℝ) : ℂ) * Complex.exp ((φ₁ - φ₂ : ℝ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, hconj]
    push_cast
    rw [show ((φ₁ : ℂ) - φ₂) * Complex.I = φ₁ * Complex.I + (-φ₂ : ℂ) * Complex.I by ring,
      Complex.exp_add]
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

theorem fringe_isGreatest (I₁ I₂ : ℝ) :
    IsGreatest (Set.range (fringe I₁ I₂)) (I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂)) := by
  refine ⟨⟨0, by simp [fringe]⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  have := Real.cos_le_one δ
  have hs := Real.sqrt_nonneg (I₁ * I₂)
  simp only [fringe]
  nlinarith

theorem fringe_isLeast (I₁ I₂ : ℝ) :
    IsLeast (Set.range (fringe I₁ I₂)) (I₁ + I₂ - 2 * Real.sqrt (I₁ * I₂)) := by
  refine ⟨⟨Real.pi, by simp [fringe]; ring⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  have := Real.neg_one_le_cos δ
  have hs := Real.sqrt_nonneg (I₁ * I₂)
  simp only [fringe]
  nlinarith

theorem visibility_eq (I₁ I₂ : ℝ) :
    visibility I₁ I₂ = 2 * Real.sqrt (I₁ * I₂) / (I₁ + I₂) := by
  rw [visibility, (fringe_isGreatest I₁ I₂).csSup_eq, (fringe_isLeast I₁ I₂).csInf_eq,
    show I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) - (I₁ + I₂ - 2 * Real.sqrt (I₁ * I₂)) =
      2 * (2 * Real.sqrt (I₁ * I₂)) by ring,
    show I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) + (I₁ + I₂ - 2 * Real.sqrt (I₁ * I₂)) =
      2 * (I₁ + I₂) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

/-- `2√(I₁ I₂) ≤ I₁ + I₂` (AM–GM), with the gap `(√I₁ − √I₂)²`. -/
private lemma gap {I₁ I₂ : ℝ} (h₁ : 0 ≤ I₁) (h₂ : 0 ≤ I₂) :
    I₁ + I₂ - 2 * Real.sqrt (I₁ * I₂) = (Real.sqrt I₁ - Real.sqrt I₂) ^ 2 := by
  rw [Real.sqrt_mul h₁, sub_sq, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  ring

theorem visibility_nonneg {I₁ I₂ : ℝ} (h₁ : 0 ≤ I₁) (h₂ : 0 ≤ I₂) :
    0 ≤ visibility I₁ I₂ := by
  rw [visibility_eq]
  have := Real.sqrt_nonneg (I₁ * I₂)
  positivity

theorem visibility_le_one {I₁ I₂ : ℝ} (h₁ : 0 ≤ I₁) (h₂ : 0 ≤ I₂) :
    visibility I₁ I₂ ≤ 1 := by
  rw [visibility_eq]
  apply div_le_one_of_le₀ _ (by linarith)
  nlinarith [gap h₁ h₂, sq_nonneg (Real.sqrt I₁ - Real.sqrt I₂)]

theorem visibility_eq_one_iff {I₁ I₂ : ℝ} (h₁ : 0 ≤ I₁) (h₂ : 0 ≤ I₂) (hpos : 0 < I₁ + I₂) :
    visibility I₁ I₂ = 1 ↔ I₁ = I₂ := by
  rw [visibility_eq, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro h
    have hg := gap h₁ h₂
    have h0 : (Real.sqrt I₁ - Real.sqrt I₂) ^ 2 = 0 := by rw [← hg, h]; ring
    have : Real.sqrt I₁ = Real.sqrt I₂ := by nlinarith [sq_eq_zero_iff.mp h0]
    exact (Real.sqrt_inj h₁ h₂).mp this
  · rintro rfl
    rw [Real.sqrt_mul_self h₁]
    ring

theorem intensity_add_vector {n : ℕ} (E₁ E₂ : EuclideanSpace ℂ (Fin n)) :
    ‖E₁ + E₂‖ ^ 2 = ‖E₁‖ ^ 2 + ‖E₂‖ ^ 2 + 2 * (inner ℂ E₁ E₂).re := by
  rw [@norm_add_sq ℂ, RCLike.re_to_complex]
  ring

end Coelestis.Electromagnetism
