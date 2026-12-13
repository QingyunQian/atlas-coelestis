import Coelestis.PhaseTransformations.Ehrenfest

/-!
# Tests for PT-04 · Ehrenfest relations

1. **The hypotheses can hold together**: on the line `P(t) = t`, phase 1 with
   `S₁(T, P) = T − P`, `V₁(T, P) = 1 + T − P` and phase 2 with `S₂ = 0`, `V₂ = 1` have equal
   entropies and volumes on the line, satisfy the Maxwell relations, and have `Δα = 1 ≠ 0` and
   `Δκ_T = 1 ≠ 0` at `T = 2`. Both slope theorems then return `dP/dT = 1`, the true slope.
2. **Known answers** for the response functions: `c_p = T ∂S/∂T`, `α = (∂V/∂T)/V` and
   `κ_T = −(∂V/∂P)/V` with concrete numbers, and the slopes `Δc_p/(T v Δα)` and `Δα/Δκ_T` of the
   model above at `T = 2`.
-/

namespace Coelestis.PhaseTransformations.Test

open Coelestis.PhaseTransformations

/-- Phase 1 entropy `S₁(T, P) = T − P`. -/
def S₁ (T P : ℝ) : ℝ := T - P
/-- Phase 1 volume `V₁(T, P) = 1 + T − P`. -/
def V₁ (T P : ℝ) : ℝ := 1 + T - P
/-- Phase 2 entropy `S₂ = 0`. -/
def S₂ (_ _ : ℝ) : ℝ := 0
/-- Phase 2 volume `V₂ = 1`. -/
def V₂ (_ _ : ℝ) : ℝ := 1
/-- Transition line `P(t) = t`. -/
def P (t : ℝ) : ℝ := t

theorem hasFDerivAt_S₁ (x : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => S₁ q.1 q.2)
    ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => q.1 - q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  refine h.congr_fderiv ?_
  ext <;> simp

theorem hasFDerivAt_V₁ (x : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => V₁ q.1 q.2)
    ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => 1 + q.1 - q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (hasFDerivAt_fst.const_add 1).sub hasFDerivAt_snd
  refine h.congr_fderiv ?_
  ext <;> simp

theorem hasFDerivAt_const_zero_partials (c : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (fun _ : ℝ × ℝ => c)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  simpa using hasFDerivAt_const c x

/-- Test 1: all hypotheses of `ehrenfest_first` hold together for the model, and the theorem
returns the true slope `1 = Δc_p / (T v Δα)`. -/
example : (1 : ℝ) = (heatCapacityP 2 1 - heatCapacityP 2 0) /
    (2 * 1 * (thermalExpansion 1 1 - thermalExpansion 1 0)) := by
  have h := ehrenfest_first (S₁ := S₁) (S₂ := S₂) (V₁ := V₁) (V₂ := V₂) (P := P)
    (a := 0) (b := 3) (T := 2) (P' := 1) (S₁T := 1) (S₁P := -1) (S₂T := 0) (S₂P := 0)
    (V₁T := 1) (V₂T := 0)
    (by norm_num) (hasDerivAt_id 2) (hasFDerivAt_S₁ _) (hasFDerivAt_const_zero_partials 0 _)
    (fun t _ => by simp [S₁, S₂, P]) (fun t _ => by simp [V₁, V₂, P]) rfl (by norm_num)
    (by norm_num [V₁, P]) (by norm_num)
    (by norm_num [thermalExpansion, V₁, V₂, P])
  simpa [V₁, V₂, P] using h

/-- Test 1 (second relation): the theorem returns the true slope `1 = Δα / Δκ_T`. -/
example : (1 : ℝ) = (thermalExpansion 1 1 - thermalExpansion 1 0) /
    (compressibility 1 (-1) - compressibility 1 0) := by
  have h := ehrenfest_second (V₁ := V₁) (V₂ := V₂) (P := P)
    (a := 0) (b := 3) (T := 2) (P' := 1) (V₁T := 1) (V₁P := -1) (V₂T := 0) (V₂P := 0)
    (by norm_num) (hasDerivAt_id 2) (hasFDerivAt_V₁ _) (hasFDerivAt_const_zero_partials 1 _)
    (fun t _ => by simp [V₁, V₂, P])
    (by norm_num [compressibility, V₁, V₂, P])
  simpa [V₁, V₂, P] using h

/-- Test 2: known answers for the response functions. -/
example : heatCapacityP 300 (1 / 10) = 30 := by norm_num [heatCapacityP]
example : thermalExpansion 2 (1 / 1000) = 1 / 2000 := by norm_num [thermalExpansion]
example : compressibility 2 (-4) = 2 := by norm_num [compressibility]

/-- Test 2: the two slope expressions of the model at `T = 2` both equal `1`. -/
example : (heatCapacityP 2 1 - heatCapacityP 2 0) /
    (2 * 1 * (thermalExpansion 1 1 - thermalExpansion 1 0)) = 1 := by
  norm_num [heatCapacityP, thermalExpansion]
example : (thermalExpansion 1 1 - thermalExpansion 1 0) /
    (compressibility 1 (-1) - compressibility 1 0) = 1 := by
  norm_num [thermalExpansion, compressibility]

end Coelestis.PhaseTransformations.Test
