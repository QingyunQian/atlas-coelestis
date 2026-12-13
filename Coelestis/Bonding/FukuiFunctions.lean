import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# CB-08 · Finite-difference Fukui functions

In conceptual density-functional theory the Fukui function describes the change in electron
density with particle number at fixed external potential. Here `ρm`, `ρ`, and `ρp` are three
vectors of cell electron populations at particle numbers `N - 1`, `N`, and `N + 1` on the same
finite grid and at the same external potential. Cell volumes or quadrature weights are absorbed
into the populations. The sum rules require the stated particle-number identities for the
relevant sectors. They are algebraic and require no pointwise nonnegativity assumption.

The addition and removal functions are `ρp - ρ` and `ρ - ρm`. Their mean is the radical
Fukui function, `(ρp - ρm) / 2`. Each totals one electron by linearity. Summing the same
populations over the fibers of a fixed cell-to-atom assignment preserves the total.

Under piecewise affine interpolation between adjacent integer-sector densities, the two
unit differences are exactly the right and left density derivatives of that interpolant. The
integer-sector normalization alone gives no derivative formula for the physical fractional-number
density. These statements concern finite differences and fixed partitions of the grid.
-/

open scoped BigOperators

namespace Coelestis.Bonding

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Electron-addition Fukui function `f⁺ = ρ(N+1) - ρ(N)`. -/
def fukuiPlus (ρ ρp : ι → ℝ) (i : ι) : ℝ := ρp i - ρ i

/-- Electron-removal Fukui function `f⁻ = ρ(N) - ρ(N−1)`. -/
def fukuiMinus (ρm ρ : ι → ℝ) (i : ι) : ℝ := ρ i - ρm i

/-- Radical Fukui function, the mean of the addition and removal functions. -/
noncomputable def fukuiRadical (ρm ρ ρp : ι → ℝ) (i : ι) : ℝ :=
  (fukuiPlus ρ ρp i + fukuiMinus ρm ρ i) / 2

/-- Condense a grid Fukui function by assigning each cell to exactly one atom. -/
def condenseFukui [DecidableEq α] (atomOf : ι → α) (f : ι → ℝ) (a : α) : ℝ :=
  ∑ i ∈ Finset.univ with atomOf i = a, f i

/-- **(CB-08.1)** The addition Fukui function sums to one. -/
theorem fukuiPlus_sum (N : ℕ) (ρ ρp : ι → ℝ)
    (hCentral : ∑ i, ρ i = (N : ℝ)) (hUpper : ∑ i, ρp i = (N : ℝ) + 1) :
    ∑ i, fukuiPlus ρ ρp i = 1 := by
  unfold fukuiPlus
  rw [Finset.sum_sub_distrib, hUpper, hCentral, add_sub_cancel_left]

/-- **(CB-08.2)** The removal Fukui function sums to one. -/
theorem fukuiMinus_sum (N : ℕ) (ρm ρ : ι → ℝ)
    (hLower : ∑ i, ρm i = (N : ℝ) - 1) (hCentral : ∑ i, ρ i = (N : ℝ)) :
    ∑ i, fukuiMinus ρm ρ i = 1 := by
  unfold fukuiMinus
  rw [Finset.sum_sub_distrib, hCentral, hLower, sub_sub_cancel]

/-- **(CB-08.3)** The radical Fukui function sums to one. -/
theorem fukuiRadical_sum (N : ℕ) (ρm ρ ρp : ι → ℝ)
    (hLower : ∑ i, ρm i = (N : ℝ) - 1) (hCentral : ∑ i, ρ i = (N : ℝ))
    (hUpper : ∑ i, ρp i = (N : ℝ) + 1) :
    ∑ i, fukuiRadical ρm ρ ρp i = 1 := by
  unfold fukuiRadical
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    fukuiPlus_sum N ρ ρp hCentral hUpper, fukuiMinus_sum N ρm ρ hLower hCentral,
    one_add_one_eq_two, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- **(CB-08.4)** Condensation over a fixed cell partition preserves all three unit totals. -/
theorem condenseFukui_sums [DecidableEq α] (atomOf : ι → α) (N : ℕ) (ρm ρ ρp : ι → ℝ)
    (hLower : ∑ i, ρm i = (N : ℝ) - 1) (hCentral : ∑ i, ρ i = (N : ℝ))
    (hUpper : ∑ i, ρp i = (N : ℝ) + 1) :
    (∑ a, condenseFukui atomOf (fukuiPlus ρ ρp) a) = 1 ∧
      (∑ a, condenseFukui atomOf (fukuiMinus ρm ρ) a) = 1 ∧
      (∑ a, condenseFukui atomOf (fukuiRadical ρm ρ ρp) a) = 1 := by
  have hCondense (f : ι → ℝ) : (∑ a, condenseFukui atomOf f a) = ∑ i, f i :=
    Finset.sum_fiberwise Finset.univ atomOf f
  simp only [hCondense]
  exact ⟨fukuiPlus_sum N ρ ρp hCentral hUpper, fukuiMinus_sum N ρm ρ hLower hCentral,
    fukuiRadical_sum N ρm ρ ρp hLower hCentral hUpper⟩

end Coelestis.Bonding
