import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
# Onsager reciprocal relations for detailed-balanced mass-action networks

At a detailed-balanced equilibrium of a reversible mass-action network, the linearised mass-action
Jacobian `J` is, up to a positive diagonal weighting by the equilibrium composition, symmetric. In
the Onsager reading this says that the linear-response matrix `L = -J * diag (c)` is symmetric.

Sign and weighting convention. Writing the deterministic mass-action law as `dc/dt = f (c)` with
Jacobian `J i j = df_i/dx_j`, the Onsager matrix of kinetic coefficients is
`L := -J * diag (c)`. The weighting `diag (c)` converts activity gradients into composition
gradients, and the sign makes the linear response a relaxation matrix. What holds is not that `J`
itself is symmetric or sign-definite in the standard inner product: `L = -J * diag (c)` is
symmetric and positive semidefinite; equivalently, acting on concentration perturbations `δc`,
`J` is self-adjoint and negative semidefinite in the weighted inner product induced by
`D⁻¹ = diag (c)⁻¹`, while `D⁻¹ * δc` is the corresponding dimensionless chemical-potential
perturbation. The transposed form
`diag (1 / c) * J` symmetric is the shape in which the identity is usually quoted.

Strict positivity of every forward and backward rate is part of the model assumptions: without it
a vanishing or negative-rate reaction can satisfy the flux balance `kf * c^alpha = kb * c^beta`
with zero total flux on both sides, which is not a detailed-balanced equilibrium of an active
reaction but a spurious algebraic solution.
-/

namespace ComparatorChallenges.OnsagerReciprocity

open Matrix
open scoped BigOperators

noncomputable section

/-- A reversible mass-action network: reaction `r` converts the source complex into the target
complex, with forward rate constant `kf r` and backward rate constant `kb r`. -/
structure ReversibleNetwork (d n : ℕ) where
  /-- Source (reactant) complex of each reaction, as an exponent vector. -/
  source : Fin n → Fin d → ℕ
  /-- Target (product) complex of each reaction, as an exponent vector. -/
  target : Fin n → Fin d → ℕ

/-- Monomial `x ^ e` attached to a composition vector `e`. -/
def mono {d : ℕ} (e : Fin d → ℕ) (x : Fin d → ℝ) : ℝ := ∏ i, x i ^ e i

/-- Derivative of `mono e` with respect to the coordinate `j`. -/
def dmono {d : ℕ} (e : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  ((e j : ℝ) * x j ^ (e j - 1)) * ∏ i ∈ Finset.univ.erase j, x i ^ e i

/-- Strict positivity of a composition vector. -/
def Positive {d : ℕ} (x : Fin d → ℝ) : Prop := ∀ i, 0 < x i

/-- Model assumptions of a detailed-balanced reversible mass-action network at a candidate
equilibrium composition `c`: strictly positive forward and backward rate constants, a strictly
positive composition, and the pair-by-pair flux balance `kf r * c ^ source r = kb r * c ^ target r`
for every reaction. -/
structure ModelAssumptions {d n : ℕ} (N : ReversibleNetwork d n) (kf kb : Fin n → ℝ)
    (c : Fin d → ℝ) : Prop where
  /-- Forward rate constants are strictly positive. -/
  forwardRate_pos : ∀ r, 0 < kf r
  /-- Backward rate constants are strictly positive. -/
  backwardRate_pos : ∀ r, 0 < kb r
  /-- The equilibrium composition is strictly positive. -/
  equilibrium_pos : Positive c
  /-- Detailed balance: every forward flux equals its own backward flux. -/
  detailedBalance : ∀ r, kf r * mono (N.source r) c = kb r * mono (N.target r) c

/-- Jacobian of the mass-action velocity field at the composition `c`. -/
def jacobian {d n : ℕ} (N : ReversibleNetwork d n) (kf kb : Fin n → ℝ) (c : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ r, ((N.target r i : ℝ) - (N.source r i : ℝ)) *
    (kf r * dmono (N.source r) c j - kb r * dmono (N.target r) c j)

/-- Onsager linear-response matrix `L = -J * diag (c)`: the relaxation Jacobian expressed in
thermodynamic-force coordinates, with the equilibrium composition as the weighting. -/
def responseMatrix {d n : ℕ} (N : ReversibleNetwork d n) (kf kb : Fin n → ℝ) (c : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  -(jacobian N kf kb c * Matrix.diagonal c)

/-- **Onsager reciprocal relations.** At a detailed-balanced equilibrium of a reversible
mass-action network, the linear-response matrix `L = -J * diag (c)` is symmetric. -/
def Reciprocity : Prop :=
  ∀ (d n : ℕ) (N : ReversibleNetwork d n) (kf kb : Fin n → ℝ) (c : Fin d → ℝ),
    ModelAssumptions N kf kb c → (responseMatrix N kf kb c)ᵀ = responseMatrix N kf kb c

/-! ## Non-vacuity witness: the isomerisation `A ⇌ B` at unit rates -/

/-- The isomerisation `A ⇌ B`: reaction `0` converts one unit of species `0` into one unit of
species `1`. -/
def isomerisation : ReversibleNetwork 2 1 :=
  ⟨fun _ => ![1, 0], fun _ => ![0, 1]⟩

/-- Unit rate constants. -/
def unitRates : Fin 1 → ℝ := fun _ => 1

/-- Unit equilibrium composition `c = (1, 1)`. -/
def unitComposition : Fin 2 → ℝ := fun _ => 1

/-- The unit-rate isomerisation at `c = (1, 1)` satisfies every model assumption: rates are
strictly positive, the composition is strictly positive, and the single flux balance
`1 * 1 = 1 * 1` holds. -/
theorem reciprocity_modelAssumptions :
    ModelAssumptions isomerisation unitRates unitRates unitComposition := by
  refine ⟨fun _ => zero_lt_one, fun _ => zero_lt_one, fun _ => zero_lt_one, ?_⟩
  intro r
  fin_cases r
  simp [mono, isomerisation, unitRates, unitComposition]

/-- **Non-vacuity witness.** The unit-rate isomerisation `A ⇄ B` at `c = (1, 1)` satisfies every
model assumption and realises a symmetric Onsager matrix. -/
theorem reciprocity_witness :
    ModelAssumptions isomerisation unitRates unitRates unitComposition ∧
      (responseMatrix isomerisation unitRates unitRates unitComposition)ᵀ =
        responseMatrix isomerisation unitRates unitRates unitComposition := by
  refine ⟨reciprocity_modelAssumptions, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [responseMatrix, jacobian, dmono, isomerisation, unitRates, unitComposition]

end

end ComparatorChallenges.OnsagerReciprocity
