import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Nernst–Planck zero-flux equilibrium for a single species

A single ionic species in a one-dimensional cell carries the Nernst–Planck flux

`J = -D * (c' + kappa * z * c * phi')`,

with concentration `c`, charge number `z`, electrostatic potential `phi`, diffusion coefficient
`D > 0`, and `kappa = F / (R T)`. The zero-flux condition `J = 0` reduces, after division by the
strictly positive `D`, to the ordinary differential equation `c' = -kappa * z * c * phi'`, whose
solution is the Boltzmann distribution `c (x) = c (0) * exp (-(kappa * z * (phi x - phi 0)))`.

Scope of the claim. This is the vanishing of the flux of **one** species, and it is not the
vanishing of the total electric current: the total current sums the Nernst–Planck fluxes of all
charged species and is zero under quite different conditions. No electroneutrality constraint
(`sum z_i c_i = 0`) is assumed anywhere in this statement, and none is needed: the identity below
is a statement about the profile of the tracked species alone. The charge number `z` may be zero
(an uncharged solute), in which case the profile is uniform.
-/

namespace ComparatorChallenges.NernstPlanckEquilibrium

open Set

noncomputable section

/-- Model assumptions of the one-dimensional Nernst–Planck cell: positive cell length and a
positive mobility factor `kappa = F / (R T)`. The tracked species may carry any charge number,
including `z = 0`. -/
structure ModelAssumptions (L κ z : ℝ) : Prop where
  /-- The cell has positive length. -/
  cellLength_pos : 0 < L
  /-- The mobility factor `kappa = F / (R T)` is positive. -/
  mobility_pos : 0 < κ

/-- **Single-species Nernst–Planck zero-flux equilibrium.** If the flux of one species vanishes
throughout the cell, its concentration profile is the Boltzmann distribution in the electrostatic
potential. -/
def ZeroFluxEquilibrium : Prop :=
  ∀ (L κ z : ℝ) (c φ φ' : ℝ → ℝ), ModelAssumptions L κ z →
    (∀ x : ℝ, HasDerivAt φ (φ' x) x) →
    (∀ x ∈ Icc 0 L, HasDerivAt c (-(κ * z * c x * φ' x)) x) →
    ∀ x ∈ Icc 0 L, c x = c 0 * Real.exp (-(κ * z * (φ x - φ 0)))

/-! ## Non-vacuity witness: linear potential with its Boltzmann profile -/

/-- The linear potential `phi (x) = x` of a unit electric field. -/
def linearPotential : ℝ → ℝ := fun x => x

/-- The Boltzmann profile of a unit-charge, unit-mobility species in the unit field:
`c (x) = exp (-x)`, which is non-constant. -/
def boltzmannProfile : ℝ → ℝ := fun x => Real.exp (-x)

/-- **Non-vacuity witness.** In a unit cell with a unit linear potential the non-constant profile
`exp (-x)` satisfies the zero-flux law exactly, and the profile and potential are both
non-constant, so the hypothesis set of the statement is realised by a non-trivial solution. -/
theorem zeroFluxEquilibrium_witness :
    ModelAssumptions 1 1 1 ∧
      (∀ x : ℝ, HasDerivAt linearPotential 1 x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt boltzmannProfile (-(1 * 1 * boltzmannProfile x * 1)) x) ∧
      boltzmannProfile 0 ≠ boltzmannProfile 1 := by
  have hderiv : ∀ x : ℝ, HasDerivAt boltzmannProfile (-(boltzmannProfile x)) x := by
    intro x
    have h : HasDerivAt boltzmannProfile (Real.exp (-x) * (-1)) x := (hasDerivAt_id x).neg.exp
    convert h using 1
    simp [boltzmannProfile]
  refine ⟨⟨one_pos, one_pos⟩, fun x => hasDerivAt_id x, ?_, ?_⟩
  · intro x _
    simpa using hderiv x
  · have hlt : Real.exp (-1) < (1 : ℝ) := by
      have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      simp
    simp only [boltzmannProfile, neg_zero, Real.exp_zero]
    exact Ne.symm (ne_of_lt hlt)

end

end ComparatorChallenges.NernstPlanckEquilibrium
