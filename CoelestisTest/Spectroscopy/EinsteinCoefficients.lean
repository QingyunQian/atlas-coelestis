import Coelestis.Spectroscopy.EinsteinCoefficients
import Stoodfast.Physics.StatMech.Planck

/-!
# Tests for SP-04 · Einstein A and B coefficients

1. **Known answer**: at `h = c = k = ν = T = 1`, `ρ = 8π/(e − 1)`.
2. **Known answer**: `detailedBalance` with `A₂₁ = B₂₁ = ρ = N₁ = N₂ = 1` and `B₁₂ = 2` holds
   (`2 = 1 + 1`), and fails for `B₁₂ = 1`.
3. **Agreement with Stoodfast**: `planckDensity` equals Stoodfast's Planck spectral energy
   density `Stoodfast.Physics.StatMech.Planck.energyDensity` for positive parameters.
4. **The hypotheses can hold together**: units `h = c = k = ν = 1`, degeneracies `g₁ = 1`,
   `g₂ = 3`, `B₂₁ = 1`, `B₁₂ = 3`, `A₂₁ = 8π`, populations `N₁ = 1`, `N₂ = 3e^{−1/T}` satisfy
   every hypothesis of `einstein_relations`, including detailed balance at every `T > 0`.
-/

namespace Coelestis.Spectroscopy.Test

open Coelestis.Spectroscopy

/-- Test 1: Planck density in units `h = c = k = 1` at `ν = T = 1`. -/
example : planckDensity 1 1 1 1 1 = 8 * Real.pi / (Real.exp 1 - 1) := by
  norm_num [planckDensity]

/-- Test 2: a balanced instance. -/
example : detailedBalance 1 2 1 1 1 1 := by norm_num [detailedBalance]

/-- Test 2: an unbalanced instance. -/
example : ¬ detailedBalance 1 1 1 1 1 1 := by norm_num [detailedBalance]

/-- Test 3: agreement with Stoodfast's Planck energy density. -/
example {h c k ν T : ℝ} (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    planckDensity h c k ν T = Stoodfast.Physics.StatMech.Planck.energyDensity h c k ν T := by
  rw [Stoodfast.Physics.StatMech.Planck.energyDensity_eq hh hk hν hT, planckDensity]

/-- Boltzmann populations for `g₁ = 1`, `g₂ = 3`, `hν = k = 1`. -/
noncomputable def N₁ : ℝ → ℝ := fun _ => 1
noncomputable def N₂ : ℝ → ℝ := fun T => 3 * Real.exp (-(1 / T))

theorem hBoltz : ∀ T, 0 < T →
    N₂ T = 3 / 1 * Real.exp (-(1 * 1 / (1 * T))) * N₁ T := by
  intro T _; simp [N₁, N₂]

/-- Detailed balance at every temperature, from the converse theorem. -/
theorem hBal : ∀ T, 0 < T →
    detailedBalance (8 * Real.pi) 3 1 (planckDensity 1 1 1 1 T) (N₁ T) (N₂ T) :=
  detailedBalance_of_einstein_relations (c := 1) N₁ N₂ one_pos one_pos one_pos one_pos hBoltz
    (by norm_num) (by norm_num)

/-- Test 4: every hypothesis of `einstein_relations` holds for this instance, and the
conclusion is the expected one. -/
example : (∀ T, 0 < T → 0 < N₁ T) ∧
    (∀ T, 0 < T → N₂ T = 3 / 1 * Real.exp (-(1 * 1 / (1 * T))) * N₁ T) ∧
    (∀ T, 0 < T → detailedBalance (8 * Real.pi) 3 1 (planckDensity 1 1 1 1 T) (N₁ T) (N₂ T)) ∧
    ((1 : ℝ) * 3 = 3 * 1 ∧ 8 * Real.pi = 8 * Real.pi * 1 * 1 ^ 3 / 1 ^ 3 * 1) :=
  ⟨fun _ _ => one_pos, hBoltz, hBal,
    einstein_relations N₁ N₂ one_pos one_pos one_pos one_pos one_pos (by norm_num)
      (fun _ _ => one_pos) hBoltz hBal⟩

end Coelestis.Spectroscopy.Test
