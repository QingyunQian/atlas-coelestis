import Coelestis.Nonequilibrium.KolmogorovCriterion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Tests for NE-10 · Kolmogorov criterion

1. **The hypotheses can hold together (reversible chain)**: three states with rates
   `k₀₁ = 2, k₁₀ = 1, k₀₂ = 3, k₂₀ = 1, k₁₂ = 3, k₂₁ = 2` are nonnegative, microscopically reversible
   and irreducible, and `π = (1, 2, 3)` is in detailed balance; by the criterion every cycle
   product is symmetric (checked directly on the triangle `0 → 1 → 2 → 0`: `2·3·1 = 6 = 1·2·3`).
2. **Known answer for the construction**: the path-product weight from base state `0` is
   `π = (1, k₀₁/k₁₀, k₀₂/k₂₀) = (1, 2, 3)`.
3. **Violating chain**: the cyclic drift `kᵢ,ᵢ₊₁ = 2`, `kᵢ₊₁,ᵢ = 1` (indices mod 3) satisfies the
   same hypotheses, but the triangle has forward product `8` and backward product `1`, so no
   positive distribution is in detailed balance.
-/

namespace Coelestis.Nonequilibrium.Test

open Finset

/-- Reversible three-state chain. -/
def kRev : Fin 3 → Fin 3 → ℝ := ![![0, 2, 3], ![1, 0, 3], ![1, 2, 0]]

/-- Cyclic three-state chain with drift `0 → 1 → 2 → 0`. -/
def kCyc : Fin 3 → Fin 3 → ℝ := ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

/-- The triangle `0 → 1 → 2 → 0` (only `c 0, …, c 3` are used). -/
def triangle : ℕ → Fin 3 := fun t => if t = 1 then 1 else if t = 2 then 2 else 0

theorem kRev_nonneg : ∀ i j, 0 ≤ kRev i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [kRev]

theorem kRev_rev : ∀ i j, kRev i j = 0 ↔ kRev j i = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [kRev]

theorem kRev_irr : ∀ i, Relation.ReflTransGen (fun a b => 0 < kRev a b) 0 i := by
  intro i; fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by norm_num [kRev])
  · exact Relation.ReflTransGen.single (by norm_num [kRev])

theorem kCyc_nonneg : ∀ i j, 0 ≤ kCyc i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [kCyc]

theorem kCyc_rev : ∀ i j, kCyc i j = 0 ↔ kCyc j i = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [kCyc]

/-- Test 1: `π = (1, 2, 3)` is in detailed balance for `kRev`. -/
theorem kRev_detailedBalance : ∀ i j, ![(1 : ℝ), 2, 3] i * kRev i j = ![(1 : ℝ), 2, 3] j * kRev j i := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [kRev]

/-- Test 1: hence `kRev` satisfies the Kolmogorov cycle condition. -/
theorem kRev_cycle : KolmogorovCycleCondition kRev :=
  (kolmogorov_criterion kRev kRev_nonneg kRev_rev).mp
    ⟨_, fun i => by fin_cases i <;> norm_num, kRev_detailedBalance⟩

/-- Test 1, direct check on the triangle: both products are `6`. -/
example : pathForward kRev triangle 3 = 6 ∧ pathBackward kRev triangle 3 = 6 := by
  constructor <;> simp [pathForward, pathBackward, prod_range_succ, triangle, kRev] <;> norm_num

/-- Test 2: the path-product construction from base `0` returns `π = (1, 2, 3)`. -/
example : ∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ (∀ i j, π i * kRev i j = π j * kRev j i) ∧
    π = ![1, 2, 3] := by
  obtain ⟨π, hpos, h0, hdb, hpath⟩ :=
    exists_detailedBalance_of_cycleCondition kRev kRev_nonneg kRev_rev kRev_cycle 0 kRev_irr
  refine ⟨π, hpos, hdb, ?_⟩
  -- one-step paths `0 → 1` and `0 → 2`
  have h1 := hpath (fun t => if t = 0 then 0 else 1) 1 rfl
    (fun t ht => by interval_cases t; norm_num [kRev])
  have h2 := hpath (fun t => if t = 0 then 0 else 2) 1 rfl
    (fun t ht => by interval_cases t; norm_num [kRev])
  simp [pathForward, pathBackward, kRev] at h1 h2
  funext i; fin_cases i
  · simpa using h0
  · simp; linarith
  · simp; linarith

/-- Test 3: the triangle of the cyclic chain has forward product `8` and backward product `1`. -/
theorem kCyc_triangle : pathForward kCyc triangle 3 = 8 ∧ pathBackward kCyc triangle 3 = 1 := by
  constructor <;> simp [pathForward, pathBackward, prod_range_succ, triangle, kCyc]
  norm_num

/-- Test 3: the cyclic chain violates the cycle condition, so no positive `π` is in detailed
balance. -/
example : ¬ ∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, π i * kCyc i j = π j * kCyc j i := by
  rw [kolmogorov_criterion kCyc kCyc_nonneg kCyc_rev]
  intro hcyc
  have h := hcyc 3 triangle rfl
  rw [kCyc_triangle.1, kCyc_triangle.2] at h
  norm_num at h

end Coelestis.Nonequilibrium.Test
