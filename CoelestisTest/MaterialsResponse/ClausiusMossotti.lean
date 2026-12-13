import Coelestis.MaterialsResponse.ClausiusMossotti

/-! Non-vacuity and a zero-density check for the scalar Clausius–Mossotti model (MR-01). -/

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse

-- At N = 2, α = 1, ε₀ = 2, E = 3 and εr = 5/2, the equations admit P = 9 and Eloc = 9/2.
example : ∃ P Eloc : ℝ,
    Eloc = 3 + P / (3 * 2) ∧ P = 2 * 1 * Eloc ∧ P = 2 * (5 / 2 - 1) * 3 := by
  exact ⟨9, 9 / 2, by norm_num, by norm_num, by norm_num⟩

-- With zero number density, the relative permittivity is unity for any nonzero field.
example {α ε₀ εr E Eloc P : ℝ}
    (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (hLocal : Eloc = E + P / (3 * ε₀))
    (hInduced : P = 0 * α * Eloc)
    (hMacro : P = ε₀ * (εr - 1) * E) : εr = 1 := by
  obtain ⟨hDenom, hRatio⟩ := clausius_mossotti hVacuum hField hLocal hInduced hMacro
  simp only [zero_mul, zero_div] at hRatio
  apply sub_eq_zero.mp
  exact (div_eq_zero_iff.mp hRatio).resolve_right hDenom

end CoelestisTest.MaterialsResponse
