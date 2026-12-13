import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# PT-04 · Ehrenfest relations for a continuous transition (statement)

**Theory.** Along the coexistence line `P(T)` of a continuous (second-order in Ehrenfest's sense)
transition, the molar entropy and the molar volume, the first derivatives of the Gibbs energy,
are equal in the two phases. Differentiating these equalities along the line gives the two
Ehrenfest relations
`dP/dT = Δc_p / (T v Δα)` and `dP/dT = Δα / Δκ_T`,
where `c_p = T ∂S/∂T`, `α = (1/V) ∂V/∂T` and `κ_T = −(1/V) ∂V/∂P` are evaluated in each phase on
the line and `Δ` is the difference phase 1 minus phase 2.

**Setting.** Two phases `i = 1, 2` with molar entropy `Sᵢ(T, P)` and molar volume `Vᵢ(T, P)`,
given as functions `ℝ → ℝ → ℝ`. The transition line is a function `P : ℝ → ℝ`. Everything is
stated at one temperature `T` of an open interval `(a, b)` on which the line is defined.

**Assumptions** (all explicit hypotheses).
* `P` has derivative `P'` at `T` (`HasDerivAt P P' T`).
* Each `Sᵢ` and `Vᵢ` is (jointly, Fréchet) differentiable at `(T, P(T))`, with partial
  derivatives `∂Sᵢ/∂T = SᵢT`, `∂Sᵢ/∂P = SᵢP`, `∂Vᵢ/∂T = VᵢT`, `∂Vᵢ/∂P = VᵢP`; this is written as
  `HasFDerivAt` with the derivative `SᵢT • fst + SᵢP • snd`.
* Continuity of the first derivatives of `G` on the line:
  `S₁(t, P(t)) = S₂(t, P(t))` and `V₁(t, P(t)) = V₂(t, P(t))` for every `t ∈ (a, b)`.
* The Maxwell relation `∂Sᵢ/∂P = −∂Vᵢ/∂T` in each phase is a **hypothesis** (`SᵢP = −VᵢT`),
  not derived from a twice-differentiable Gibbs energy with symmetric second derivatives.
* For the first relation, the common molar volume `v = V₁(T, P(T))` is positive, and `T > 0`
  for its slope form. The second relation needs neither: with Lean's `x / 0 = 0` it holds as
  stated even at `v = 0`.
* The response functions are defined from the partial-derivative values:
  `heatCapacityP T SᵢT = T SᵢT`, `thermalExpansion Vᵢ VᵢT = VᵢT / Vᵢ`,
  `compressibility Vᵢ VᵢP = −VᵢP / Vᵢ`, each phase with its own volume on the line.

The relations come in a product form, valid without any nondegeneracy condition
(`Δc_p = T v Δα · P'` and `Δα = Δκ_T · P'`), and a slope form, valid when `Δα ≠ 0`,
respectively `Δκ_T ≠ 0`.

**Not covered here.** Lambda transitions with divergent `c_p` and the Pippard relations; the
derivation from Landau theory; existence of the transition line; first-order transitions
(Clausius–Clapeyron, TH-07).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/Ehrenfest.lean` under the same names.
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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Coelestis.PhaseTransformations
