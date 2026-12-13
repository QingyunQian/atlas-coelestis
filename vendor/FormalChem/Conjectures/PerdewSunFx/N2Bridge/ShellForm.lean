import Conjectures.PerdewSunFx.N2Bridge.AngularMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

noncomputable section

abbrev SpherePair := UnitSphere3 × UnitSphere3
abbrev spherePairMeasure := sphereProbability.prod sphereProbability

def shellForm (K : SpherePair → ℝ) (f g : UnitSphere3 → ℝ) :=
  ∫ p, K p * (f p.1 * g p.2) ∂spherePairMeasure

private theorem compactBound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : X → ℝ} (hk : Continuous k) : MemLp k ∞ μ :=
  hk.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem mulTop {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) : MemLp (fun x => f x*g x) ∞ μ :=
  hf.mul hg

theorem shellForm_integrable {K : SpherePair → ℝ} (hk : Continuous K) {f g : UnitSphere3 → ℝ}
    (hf : MemLp f ∞ sphereProbability) (hg : MemLp g ∞ sphereProbability) :
    Integrable (fun p : SpherePair => K p*(f p.1*g p.2)) spherePairMeasure :=
  (mulTop (compactBound hk) (mulTop (hf.comp_measurePreserving measurePreserving_fst)
    (hg.comp_measurePreserving measurePreserving_snd))).integrable le_top

theorem shellForm_symmetric {K : SpherePair → ℝ} (sym : ∀ x y, K (x,y) = K (y,x))
    (f g : UnitSphere3 → ℝ) : shellForm K f g = shellForm K g f := by
  unfold shellForm
  rw [← integral_prod_swap (f := fun p : SpherePair => K p * (g p.1 * f p.2))]
  apply integral_congr_ae
  exact .of_forall fun p => by simp only [Prod.swap]; rw [sym p.1 p.2, mul_comm (f p.1)]

/-- The Schur estimate in quadratic form for signed spherical kernels. -/
theorem shellForm_schur_add {K : SpherePair → ℝ} (hk : Continuous K) (sym : ∀ x y, K (x,y) = K (y,x))
    {c : ℝ} (row : ∀ w, (∫ η, |K (w,η)| ∂sphereProbability) ≤ c)
    {f g : UnitSphere3 → ℝ} (hf : MemLp f ∞ sphereProbability) (hg : MemLp g ∞ sphereProbability) :
    2*shellForm K f g ≤ c*((∫ ω, f ω^2 ∂sphereProbability)+(∫ ω, g ω^2 ∂sphereProbability)) := by
  let H := fun p : SpherePair => |K p|
  have hc : Continuous H := hk.abs
  let one := fun _ : UnitSphere3 => (1:ℝ)
  have h1 : MemLp one ∞ sphereProbability := memLp_const _
  have hsq {u : UnitSphere3 → ℝ} (hu : MemLp u ∞ sphereProbability) :
      MemLp (fun x => u x^2) ∞ sphereProbability := by simpa only [sq] using mulTop hu hu
  have marg {u : UnitSphere3 → ℝ} (hu : MemLp u ∞ sphereProbability) :
      shellForm H (fun x => u x^2) one ≤ c*∫ x, u x^2 ∂sphereProbability := by
    unfold shellForm
    rw [integral_prod _ (shellForm_integrable hc (hsq hu) h1), ← integral_const_mul]
    simp only [one, mul_one, integral_mul_const]
    apply integral_mono_of_nonneg
    · exact .of_forall fun x => mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)
    · exact ((hsq hu).integrable le_top).const_mul c
    · exact .of_forall fun x => mul_le_mul_of_nonneg_right (row x) (sq_nonneg _)
  have M := marg hf
  have N := marg hg
  rw [← shellForm_symmetric (K := H) (fun x y => congrArg abs (sym x y)) one (fun x => g x^2)] at N
  have B : 2*shellForm K f g ≤ shellForm H (fun x => f x^2) one + shellForm H one (fun x => g x^2) := by
    unfold shellForm
    rw [← integral_const_mul, ← integral_add (shellForm_integrable hc (hsq hf) h1) (shellForm_integrable hc h1 (hsq hg))]
    apply integral_mono ((shellForm_integrable hk hf hg).const_mul _) ((shellForm_integrable hc (hsq hf) h1).add (shellForm_integrable hc h1 (hsq hg)))
    rintro ⟨x,y⟩
    simp only [one, H, mul_one, one_mul]
    change 2*(K (x,y)*(f x*g y)) ≤ |K (x,y)| * f x^2 + |K (x,y)| * g y^2
    have b := le_abs_self (K (x,y)*(f x*g y))
    rw [abs_mul, abs_mul] at b
    nlinarith only [b, mul_nonneg (abs_nonneg (K (x,y))) (sq_nonneg (|f x|-|g y|)),
      sq_abs (f x), sq_abs (g y), show |K (x,y)| *(|f x|-|g y|)^2 =
        |K (x,y)| *(f x^2+g y^2-2*|f x| *|g y|) by rw [sub_sq, sq_abs, sq_abs]; ring]
  linarith

end
end PerdewSunFx.N2
