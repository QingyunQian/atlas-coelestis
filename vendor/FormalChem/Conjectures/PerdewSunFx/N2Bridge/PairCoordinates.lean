import Conjectures.PerdewSunFx.N2Bridge.PolarTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Set

noncomputable section

private theorem interleave {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b c d).symm
  have h₃ := (MeasurePreserving.id a).prod ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

def shellPairPoint (p : (UnitSphere3 × UnitSphere3) × (ℝ × ℝ)) : Point3 × Point3 :=
  (p.2.1 • p.1.1.val,p.2.2 • p.1.2.val)

theorem measurePreserving_shellPairPoint : MeasurePreserving shellPairPoint
    ((sphereProbability.prod sphereProbability).prod (radialVolume.prod radialVolume)) pairVolume :=
  (measurePreserving_sphereRadius.prod measurePreserving_sphereRadius).comp
    (interleave sphereProbability sphereProbability radialVolume radialVolume)

theorem integral_shellPairPoint {f : Point3 × Point3 → ℝ} (hf : Integrable f pairVolume) :
    (∫ p, f p ∂pairVolume) = ∫ rs, ∫ ωη, f (shellPairPoint (ωη,rs))
      ∂sphereProbability.prod sphereProbability ∂radialVolume.prod radialVolume := by
  have P := measurePreserving_shellPairPoint
  have hi := (P.integrable_comp hf.aestronglyMeasurable).2 hf
  calc
    _ = ∫ p, f (shellPairPoint p) ∂(sphereProbability.prod sphereProbability).prod (radialVolume.prod radialVolume) := by
      conv_lhs => rw [← P.map_eq, integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact hf.aestronglyMeasurable)]
    _ = _ := integral_prod_symm _ hi

end
end PerdewSunFx.N2
