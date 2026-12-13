import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ComparatorChallenges.ComplexBalancedGAC

open scoped Topology BigOperators
noncomputable section

abbrev Complex (d : ℕ) := Fin d → ℕ
abbrev State (d : ℕ) := Fin d → ℝ

/-- Reactions have independent labels, so parallel reactions may carry different rates. -/
structure Network (d n : ℕ) where
  source : Fin n → Complex d
  target : Fin n → Complex d

variable {d n : ℕ} (N : Network d n) (k : Fin n → ℝ)

def Positive (x : State d) : Prop := ∀ i, 0 < x i

def flux (x : State d) (r : Fin n) : ℝ := k r * ∏ i, x i ^ N.source r i

def netChange (r : Fin n) : State d := fun i => (N.target r i : ℝ) - (N.source r i : ℝ)

def field (x : State d) : State d := ∑ r, flux N k x r • netChange N r

def Balanced (x : State d) : Prop := Positive x ∧ ∀ y : Complex d,
  (∑ r, if N.source r = y then flux N k x r else 0) =
  (∑ r, if N.target r = y then flux N k x r else 0)

def ForwardSolution (x₀ : State d) (u : ℝ → State d) : Prop :=
  u 0 = x₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (field N k (u t)) (Set.Ici 0) t

def GlobalAttractor : Prop :=
  (∀ r, 0 < k r) → (∃ c, Balanced N k c) → ∀ x₀, Positive x₀ →
    ∃ xStar, (Balanced N k xStar ∧ xStar - x₀ ∈ Submodule.span ℝ (Set.range (netChange N))) ∧
      (∀ y, Balanced N k y → y - x₀ ∈ Submodule.span ℝ (Set.range (netChange N)) → y = xStar) ∧
      (∃ u, ForwardSolution N k x₀ u) ∧
      (∀ u, ForwardSolution N k x₀ u →
        (∀ t ≥ 0, Positive (u t)) ∧ Filter.Tendsto u Filter.atTop (𝓝 xStar)) ∧
      ∀ u v, ForwardSolution N k x₀ u → ForwardSolution N k x₀ v → Set.EqOn u v (Set.Ici 0)

end
end ComparatorChallenges.ComplexBalancedGAC
