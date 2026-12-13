import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# PT-04 · Ehrenfest relations for a continuous transition (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/Ehrenfest.lean`, under the
same names. Catalogue id PT-04.

**Proof sketch.** For a quantity `F = S` or `F = V`, the function `t ↦ F₁(t, P(t)) − F₂(t, P(t))`
vanishes on the open interval, so its derivative at `T` is `0`. By the chain rule along the curve
`t ↦ (t, P(t))`, whose velocity is `(1, P')`, that derivative is
`(F₁T − F₂T) + (F₁P − F₂P) P'`. For the entropy, the Maxwell relations `SᵢP = −VᵢT` turn this into
`S₁T − S₂T = (V₁T − V₂T) P'`; multiplying by `T` and writing `VᵢT = v αᵢ` with the common volume
`v` gives `Δc_p = T v Δα P'`. For the volume it reads `V₁T − V₂T = −(V₁P − V₂P) P'`; dividing by
`v` gives `Δα = Δκ_T P'`. The slope forms follow by dividing by the nonzero factor.
-/

namespace Coelestis.PhaseTransformations

/-- Isobaric heat capacity `c_p = T ∂S/∂T` from the temperature derivative `dSdT` of the
entropy. -/
noncomputable def heatCapacityP (T dSdT : ℝ) : ℝ := T * dSdT

/-- Thermal expansion coefficient `α = (1/V) ∂V/∂T` from the volume `V` and its temperature
derivative `dVdT`. -/
noncomputable def thermalExpansion (V dVdT : ℝ) : ℝ := dVdT / V

/-- Isothermal compressibility `κ_T = −(1/V) ∂V/∂P` from the volume `V` and its pressure
derivative `dVdP`. -/
noncomputable def compressibility (V dVdP : ℝ) : ℝ := -(dVdP / V)

/-- Differentiating `F₁(t, P(t)) = F₂(t, P(t))` along the line: the directional derivatives in
direction `(1, P')` agree. -/
private theorem line_deriv_eq {F₁ F₂ : ℝ → ℝ → ℝ} {P : ℝ → ℝ} {a b T P' A₁ B₁ A₂ B₂ : ℝ}
    (hT : T ∈ Set.Ioo a b) (hP : HasDerivAt P P' T)
    (hF₁ : HasFDerivAt (fun q : ℝ × ℝ => F₁ q.1 q.2)
      (A₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + B₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hF₂ : HasFDerivAt (fun q : ℝ × ℝ => F₂ q.1 q.2)
      (A₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + B₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hline : ∀ t ∈ Set.Ioo a b, F₁ t (P t) = F₂ t (P t)) :
    A₁ + B₁ * P' = A₂ + B₂ * P' := by
  have hc : HasDerivAt (fun t => (t, P t)) ((1 : ℝ), P') T := HasDerivAt.prodMk (hasDerivAt_id T) hP
  have hd := HasDerivAt.sub (hF₁.comp_hasDerivAt T hc) (hF₂.comp_hasDerivAt T hc)
  have h0 : HasDerivAt (fun t => F₁ t (P t) - F₂ t (P t)) 0 T := by
    refine (hasDerivAt_const T (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht
    simp [hline t ht]
  have h := hd.unique h0
  simp at h
  linarith

/-- **First Ehrenfest relation, product form.** Equal entropies along the line and the Maxwell
relations give `Δc_p = T v Δα · dP/dT`. -/
theorem ehrenfest_heatCapacity_eq {S₁ S₂ V₁ V₂ : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    {a b T P' S₁T S₁P S₂T S₂P V₁T V₂T : ℝ}
    (hT : T ∈ Set.Ioo a b) (hP : HasDerivAt P P' T)
    (hS₁ : HasFDerivAt (fun q : ℝ × ℝ => S₁ q.1 q.2)
      (S₁T • ContinuousLinearMap.fst ℝ ℝ ℝ + S₁P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hS₂ : HasFDerivAt (fun q : ℝ × ℝ => S₂ q.1 q.2)
      (S₂T • ContinuousLinearMap.fst ℝ ℝ ℝ + S₂P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hSline : ∀ t ∈ Set.Ioo a b, S₁ t (P t) = S₂ t (P t))
    (hVline : ∀ t ∈ Set.Ioo a b, V₁ t (P t) = V₂ t (P t))
    (hMaxwell₁ : S₁P = -V₁T) (hMaxwell₂ : S₂P = -V₂T) (hVpos : 0 < V₁ T (P T)) :
    heatCapacityP T S₁T - heatCapacityP T S₂T =
      T * V₁ T (P T) *
        (thermalExpansion (V₁ T (P T)) V₁T - thermalExpansion (V₂ T (P T)) V₂T) * P' := by
  have h := line_deriv_eq hT hP hS₁ hS₂ hSline
  rw [← hVline T hT]
  subst hMaxwell₁ hMaxwell₂
  unfold heatCapacityP thermalExpansion
  rw [show T * V₁ T (P T) * (V₁T / V₁ T (P T) - V₂T / V₁ T (P T)) = T * (V₁T - V₂T) by
    field_simp]
  linear_combination T * h

/-- **First Ehrenfest relation.** `dP/dT = Δc_p / (T v Δα)` when `Δα ≠ 0`. -/
theorem ehrenfest_first {S₁ S₂ V₁ V₂ : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    {a b T P' S₁T S₁P S₂T S₂P V₁T V₂T : ℝ}
    (hT : T ∈ Set.Ioo a b) (hP : HasDerivAt P P' T)
    (hS₁ : HasFDerivAt (fun q : ℝ × ℝ => S₁ q.1 q.2)
      (S₁T • ContinuousLinearMap.fst ℝ ℝ ℝ + S₁P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hS₂ : HasFDerivAt (fun q : ℝ × ℝ => S₂ q.1 q.2)
      (S₂T • ContinuousLinearMap.fst ℝ ℝ ℝ + S₂P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hSline : ∀ t ∈ Set.Ioo a b, S₁ t (P t) = S₂ t (P t))
    (hVline : ∀ t ∈ Set.Ioo a b, V₁ t (P t) = V₂ t (P t))
    (hMaxwell₁ : S₁P = -V₁T) (hMaxwell₂ : S₂P = -V₂T) (hVpos : 0 < V₁ T (P T))
    (hTpos : 0 < T)
    (hΔα : thermalExpansion (V₁ T (P T)) V₁T - thermalExpansion (V₂ T (P T)) V₂T ≠ 0) :
    P' = (heatCapacityP T S₁T - heatCapacityP T S₂T) /
      (T * V₁ T (P T) *
        (thermalExpansion (V₁ T (P T)) V₁T - thermalExpansion (V₂ T (P T)) V₂T)) := by
  have hX : T * V₁ T (P T) *
      (thermalExpansion (V₁ T (P T)) V₁T - thermalExpansion (V₂ T (P T)) V₂T) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hTpos.ne' hVpos.ne') hΔα
  rw [ehrenfest_heatCapacity_eq hT hP hS₁ hS₂ hSline hVline hMaxwell₁ hMaxwell₂ hVpos]
  exact (mul_div_cancel_left₀ P' hX).symm

/-- **Second Ehrenfest relation, product form.** Equal volumes along the line give
`Δα = Δκ_T · dP/dT`. -/
theorem ehrenfest_thermalExpansion_eq {V₁ V₂ : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    {a b T P' V₁T V₁P V₂T V₂P : ℝ}
    (hT : T ∈ Set.Ioo a b) (hP : HasDerivAt P P' T)
    (hV₁ : HasFDerivAt (fun q : ℝ × ℝ => V₁ q.1 q.2)
      (V₁T • ContinuousLinearMap.fst ℝ ℝ ℝ + V₁P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hV₂ : HasFDerivAt (fun q : ℝ × ℝ => V₂ q.1 q.2)
      (V₂T • ContinuousLinearMap.fst ℝ ℝ ℝ + V₂P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hVline : ∀ t ∈ Set.Ioo a b, V₁ t (P t) = V₂ t (P t)) :
    thermalExpansion (V₁ T (P T)) V₁T - thermalExpansion (V₂ T (P T)) V₂T =
      (compressibility (V₁ T (P T)) V₁P - compressibility (V₂ T (P T)) V₂P) * P' := by
  have h := line_deriv_eq hT hP hV₁ hV₂ hVline
  rw [← hVline T hT]
  unfold thermalExpansion compressibility
  rw [show V₁T / V₁ T (P T) - V₂T / V₁ T (P T) = (V₁T - V₂T) / V₁ T (P T) by ring,
    show (-(V₁P / V₁ T (P T)) - -(V₂P / V₁ T (P T))) * P' =
      (-(V₁P - V₂P) * P') / V₁ T (P T) by ring]
  congr 1
  linarith

/-- **Second Ehrenfest relation.** `dP/dT = Δα / Δκ_T` when `Δκ_T ≠ 0`. -/
theorem ehrenfest_second {V₁ V₂ : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    {a b T P' V₁T V₁P V₂T V₂P : ℝ}
    (hT : T ∈ Set.Ioo a b) (hP : HasDerivAt P P' T)
    (hV₁ : HasFDerivAt (fun q : ℝ × ℝ => V₁ q.1 q.2)
      (V₁T • ContinuousLinearMap.fst ℝ ℝ ℝ + V₁P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hV₂ : HasFDerivAt (fun q : ℝ × ℝ => V₂ q.1 q.2)
      (V₂T • ContinuousLinearMap.fst ℝ ℝ ℝ + V₂P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, P T))
    (hVline : ∀ t ∈ Set.Ioo a b, V₁ t (P t) = V₂ t (P t))
    (hΔκ : compressibility (V₁ T (P T)) V₁P - compressibility (V₂ T (P T)) V₂P ≠ 0) :
    P' = (thermalExpansion (V₁ T (P T)) V₁T - thermalExpansion (V₂ T (P T)) V₂T) /
      (compressibility (V₁ T (P T)) V₁P - compressibility (V₂ T (P T)) V₂P) := by
  rw [ehrenfest_thermalExpansion_eq hT hP hV₁ hV₂ hVline]
  exact (mul_div_cancel_left₀ P' hΔκ).symm

end Coelestis.PhaseTransformations
