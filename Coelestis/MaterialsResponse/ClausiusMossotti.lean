import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# MR-01 · Clausius–Mossotti relation (proof)

In one real component of the static isotropic linear dielectric model in SI units, assume
the Lorentz local-field law and the induced and macroscopic polarization laws of the statement.
Multiply the local-field equation by `3 ε₀` and substitute both expressions for the polarization.
Cancel the nonzero product `ε₀ E` to obtain `(εr − 1) (3 ε₀) = N α (εr + 2)`.
This forces `εr + 2 ≠ 0`, so the ratio follows. The Lorentz local field is assumed.
-/

namespace Coelestis.MaterialsResponse

/-- Clausius–Mossotti relation from the Lorentz local field and the two polarization laws. -/
theorem clausius_mossotti {N α ε₀ εr E Eloc P : ℝ}
    (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (hLocal : Eloc = E + P / (3 * ε₀))
    (hInduced : P = N * α * Eloc)
    (hMacro : P = ε₀ * (εr - 1) * E) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) := by
  have hVacuumDenom : 3 * ε₀ ≠ 0 := mul_ne_zero (by norm_num) hVacuum.ne'
  have hScaledLocal : Eloc * (3 * ε₀) = E * (ε₀ * (εr + 2)) := calc
    Eloc * (3 * ε₀) = E * (3 * ε₀) + P := by
      rw [hLocal, add_mul, div_mul_cancel₀ _ hVacuumDenom]
    _ = E * (ε₀ * (εr + 2)) := by linear_combination hMacro
  have hBalance : (εr - 1) * (3 * ε₀) = N * α * (εr + 2) := by
    apply mul_right_cancel₀ (mul_ne_zero hVacuum.ne' hField)
    linear_combination -(3 * ε₀) * hMacro + (3 * ε₀) * hInduced + N * α * hScaledLocal
  have hRatioDenom : εr + 2 ≠ 0 := by
    intro hZero
    have hNumerator : εr - 1 = 0 := by
      rw [hZero, mul_zero] at hBalance
      exact (mul_eq_zero.mp hBalance).resolve_right hVacuumDenom
    have hImpossible : (-3 : ℝ) = 0 := by linear_combination hNumerator - hZero
    norm_num at hImpossible
  exact ⟨hRatioDenom, (div_eq_div_iff hRatioDenom hVacuumDenom).mpr hBalance⟩

end Coelestis.MaterialsResponse
