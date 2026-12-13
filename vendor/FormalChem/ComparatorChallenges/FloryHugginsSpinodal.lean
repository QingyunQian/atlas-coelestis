import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
# Multi-component Flory–Huggins spinodal criterion

Stationarity of the multi-component Flory–Huggins free energy on the open composition simplex,
together with positive definiteness of the Hessian restricted to the tangent space of the simplex,
is a **sufficient** condition for the composition to be a strict local minimum of the free energy.

Two points of care are built into the statement.

1. The self-interaction contacts are normalised away: `chi i i = 0`. This is a physical
   normalisation of the interaction matrix, namely that a component does not interact with
   itself, and it is carried as a model assumption rather than derived. With it the handwritten
   Hessian reads `1 / (N_i * phi_i) + chi i j` on the diagonal and `chi i j` off the diagonal, and
   the diagonal entry is the second derivative of the ideal-mixing term `phi_i * log (phi_i) / N_i`
   alone. The agreement term by term is with this normalised form: if `chi i i` were allowed to be
   nonzero the diagonal entry would have to read `1 / (N_i * phi_i) + chi i i` instead.

2. The implication is one-directional. "Stationary and tangentially positive definite" implies
   strict local minimality, but not conversely: at a binary critical point with `u = 1/2` the
   tangential second derivative can vanish while the composition is still a strict local minimum,
   because higher-order terms dominate. Stating a biconditional would therefore be false, so the
   criterion is stated as the sufficient condition `(stationary and tangentially positive
   definite) → locally stable`.
-/

namespace ComparatorChallenges.FloryHugginsSpinodal

open scoped BigOperators

noncomputable section

/-- Open composition simplex of an `n`-component mixture. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {φ | (∀ i, 0 < φ i) ∧ ∑ i, φ i = 1}

/-- Multi-component Flory–Huggins free energy: combinatorial entropy with degree-of-polymerisation
weights `Ncap` plus pairwise interaction terms `chi`. -/
def freeEnergy (n : ℕ) (Ncap : Fin n → ℝ) (chi : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) : ℝ :=
  ∑ i, φ i * Real.log (φ i) / Ncap i + (1 / 2) * ∑ i, ∑ j, chi i j * φ i * φ j

/-- Chemical-potential gradient of the Flory–Huggins free energy. -/
def gradient (n : ℕ) (Ncap : Fin n → ℝ) (chi : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (Real.log (φ i) + 1) / Ncap i + ∑ j, chi i j * φ j

/-- Hessian of the Flory–Huggins free energy on the open simplex, including the self-interaction
diagonal entries `chi i i`. -/
def hessian (n : ℕ) (Ncap : Fin n → ℝ) (chi : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  (if i = j then 1 / (Ncap i * φ i) else 0) + chi i j

/-- Local stability of a composition: `φ` lies in the open composition simplex and is a strict
local minimum of the free energy within a **uniform** neighbourhood of `φ` in the simplex. The
quantifier order is the point: a single radius `ε > 0` is chosen once, and every admissible
composition `ψ ≠ φ` of the open simplex at Euclidean distance below `ε` from `φ` has strictly larger
free energy. This is the simplex-relative form of a strict local minimum, not a per-direction
statement. -/
def LocallyStable (n : ℕ) (Ncap : Fin n → ℝ) (chi : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) : Prop :=
  φ ∈ simplex n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ ψ : Fin n → ℝ, (∀ i, 0 < ψ i) → (∑ i, ψ i = 1) → ψ ≠ φ →
      (∑ i, (ψ i - φ i) ^ 2 < ε ^ 2) → freeEnergy n Ncap chi φ < freeEnergy n Ncap chi ψ

/-- Model assumptions of the multi-component Flory–Huggins mixture: strictly positive
degree-of-polymerisation weights, a symmetric interaction matrix with vanishing self-contacts, and
a composition in the open simplex. -/
structure ModelAssumptions (n : ℕ) (Ncap : Fin n → ℝ) (chi : Fin n → Fin n → ℝ)
    (φ : Fin n → ℝ) : Prop where
  /-- Degree-of-polymerisation weights are strictly positive. -/
  degreeOfPolymerisation_pos : ∀ i, 0 < Ncap i
  /-- Contact interactions are symmetric. -/
  interaction_symm : ∀ i j, chi i j = chi j i
  /-- Self-contacts are normalised to zero, so only unlike contacts contribute. -/
  interaction_diagonal : ∀ i, chi i i = 0
  /-- The composition lies in the open simplex. -/
  composition_mem_simplex : φ ∈ simplex n

/-- **Multi-component Flory–Huggins spinodal criterion (sufficient form).** On the composition
simplex, stationarity with respect to all admissible composition changes, together with tangential
positive definiteness of the Hessian, guarantees strict local stability. -/
def SpinodalCriterion : Prop :=
  ∀ (n : ℕ) (Ncap : Fin n → ℝ) (chi : Fin n → Fin n → ℝ) (φ : Fin n → ℝ),
    ModelAssumptions n Ncap chi φ →
    (∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∑ i, v i * gradient n Ncap chi φ i) = 0) →
    (∀ v : Fin n → ℝ, v ≠ 0 → (∑ i, v i = 0) →
      0 < ∑ i, v i * (∑ j, hessian n Ncap chi φ i j * v j)) →
    LocallyStable n Ncap chi φ

/-! ## Non-vacuity witness: the ideal two-component equimolar mixture -/

/-- Unit degree-of-polymerisation weights. -/
def idealNcap : Fin 2 → ℝ := fun _ => 1

/-- Vanishing interactions: an ideal mixture. -/
def idealChi : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

/-- The equimolar composition `φ = (1/2, 1/2)`. -/
def equimolar : Fin 2 → ℝ := fun _ => 1 / 2

/-- **Non-vacuity witness.** The ideal binary equimolar mixture satisfies every model assumption,
is stationary on the simplex, and has a tangentially positive definite Hessian `2 * δ`, so the
hypothesis of the spinodal criterion is realised non-trivially. -/
theorem spinodalCriterion_witness :
    ModelAssumptions 2 idealNcap idealChi equimolar ∧
      (∀ v : Fin 2 → ℝ, (∑ i, v i = 0) →
        (∑ i, v i * gradient 2 idealNcap idealChi equimolar i) = 0) ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → (∑ i, v i = 0) →
        0 < ∑ i, v i * (∑ j, hessian 2 idealNcap idealChi equimolar i j * v j)) := by
  have hgrad : ∀ i : Fin 2, gradient 2 idealNcap idealChi equimolar i = Real.log (1 / 2) + 1 := by
    intro i
    fin_cases i <;> simp [gradient, idealNcap, idealChi, equimolar]
  have hhess : ∀ i j : Fin 2,
      hessian 2 idealNcap idealChi equimolar i j = if i = j then 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [hessian, idealNcap, idealChi, equimolar]
    · simp [hessian, idealChi, hij]
  refine ⟨⟨fun _ => zero_lt_one, fun _ _ => rfl, fun _ => rfl, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ => by simp [equimolar], ?_⟩
    simp [equimolar]
  · intro v hv
    simp only [hgrad]
    rw [← Finset.sum_mul]
    simp [hv]
  · intro v hvne _
    have hquad : ∑ i : Fin 2,
        v i * (∑ j : Fin 2, hessian 2 idealNcap idealChi equimolar i j * v j) =
        2 * (v 0 * v 0) + 2 * (v 1 * v 1) := by
      simp [hhess, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_cases h0 : v 0 = 0
      · refine Or.inr fun h1 => hvne ?_
        funext i
        fin_cases i <;> simp [h0, h1]
      · exact Or.inl h0
    rcases hne with h | h
    · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (v 1)]
    · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (v 0)]

end

end ComparatorChallenges.FloryHugginsSpinodal
