import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PhaseEqThermo
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def PosOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

def OpenSimplex (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

theorem convex_posOrthant (n : ℕ) : Convex ℝ (PosOrthant n) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

theorem convex_openSimplex (n : ℕ) : Convex ℝ (OpenSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_posOrthant n hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

def tpdFromChemPot (μ : (Fin n → ℝ) → Fin n → ℝ) (x z : Fin n → ℝ) : ℝ :=
  ∑ i, x i * (μ x i - μ z i)

def tpdFromGrad (g : (Fin n → ℝ) → ℝ) (grad : (Fin n → ℝ) → Fin n → ℝ)
    (x z : Fin n → ℝ) : ℝ := g x - g z - ∑ i, grad z i * (x i - z i)

theorem tpdFromGrad_eq_tpdFromChemPot {g : (Fin n → ℝ) → ℝ}
    {μ : (Fin n → ℝ) → Fin n → ℝ} (he : ∀ w ∈ PosOrthant n, g w = ∑ i, w i * μ w i)
    {x z : Fin n → ℝ} (hx : x ∈ PosOrthant n) (hz : z ∈ PosOrthant n) :
    tpdFromGrad g μ x z = tpdFromChemPot μ x z := by
  rw [tpdFromGrad, tpdFromChemPot, he x hx, he z hz, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def IsPhaseSplit (g : (Fin n → ℝ) → ℝ) (k : ℕ) (α : Fin k → ℝ)
    (phases : Fin k → Fin n → ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ r, 0 < α r) ∧ (∑ r, α r = 1) ∧ (∀ r, phases r ∈ OpenSimplex n) ∧
  (∑ r, α r • phases r = z) ∧ (∃ r s, phases r ≠ phases s) ∧
  ∑ r, α r * g (phases r) ≤ g z

def IsCommonTangentEquilibrium (μ : (Fin n → ℝ) → Fin n → ℝ) (x y : Fin n → ℝ) : Prop :=
  x ∈ OpenSimplex n ∧ y ∈ OpenSimplex n ∧ x ≠ y ∧ (∀ i, μ x i = μ y i) ∧
  ∀ w ∈ OpenSimplex n, 0 ≤ tpdFromChemPot μ w x

theorem StrictConvexOn_no_phase_split {g : (Fin n → ℝ) → ℝ}
    (hg : StrictConvexOn ℝ (OpenSimplex n) g) {k : ℕ} {α : Fin k → ℝ}
    {phases : Fin k → Fin n → ℝ} {z : Fin n → ℝ} : ¬ IsPhaseSplit g k α phases z := by
  rintro ⟨ha, hsum, hp, rfl, ⟨i, j, hij⟩, hle⟩
  exact hle.not_gt (hg.map_sum_lt (t := Finset.univ) (fun r _ => ha r) hsum
    (fun r _ => hp r) ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij⟩)

end
end PhaseEqThermo
