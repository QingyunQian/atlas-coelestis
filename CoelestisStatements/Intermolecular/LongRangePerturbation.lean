import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger
import Mathlib.Data.Fintype.BigOperators

/-!
# IM-02 · Long-range intermolecular perturbation theory

The unperturbed Hamiltonian is `H_A ⊗ I + I ⊗ H_B`, expressed in the
orthonormal product eigenbasis of the monomers. Each monomer has a unique ground
label strictly below all its other levels, and the intermolecular perturbation
is represented by a Hermitian matrix `V`. For an electrostatic `V`, the
ground-state expectation is the first-order electrostatic energy, while the
second-order energy separates into induction on A, induction on B and dispersion.

The proof uses the finite Rayleigh–Schrödinger coefficient equations from QM-06.
The strict monomer minima imply a simple product ground level. In the quadratic
sum, exciting only A or only B gives induction, and exciting both gives
dispersion. Each non-ground denominator is strictly negative.

The statements concern formal coefficients in the coupling parameter, with
intermediate normalization. Exchange, multipole and distance asymptotics,
and analytic eigenvalue branches are outside this finite-basis treatment.
-/

namespace Coelestis.Intermolecular

open FQChem.StatePrep.PerturbationTheory

variable {α β : Type*} (eA : α → ℝ) (eB : β → ℝ)
  (V : Matrix (α × β) (α × β) ℂ) (gA : α) (gB : β)

/-- The unperturbed excited or ground energy in the product eigenbasis. -/
def productEnergy (p : α × β) : ℝ :=
  eA p.1 + eB p.2

/-- The contribution of a non-ground product label to the second-order shift. -/
noncomputable def longRangeTerm (p : α × β) : ℝ :=
  Complex.normSq (V p (gA, gB)) / (productEnergy eA eB (gA, gB) - productEnergy eA eB p)

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Induction on A: only monomer A is excited. -/
noncomputable def inductionEnergyA : ℝ :=
  ∑ a ∈ Finset.univ.erase gA, longRangeTerm eA eB V gA gB (a, gB)

/-- Induction on B: only monomer B is excited. -/
noncomputable def inductionEnergyB : ℝ :=
  ∑ b ∈ Finset.univ.erase gB, longRangeTerm eA eB V gA gB (gA, b)

/-- Dispersion: both monomers are excited. -/
noncomputable def dispersionEnergy : ℝ :=
  ∑ a ∈ Finset.univ.erase gA, ∑ b ∈ Finset.univ.erase gB, longRangeTerm eA eB V gA gB (a, b)

/-- **IM-02.1.** The product-ground coefficient equations admit a solution. Every solution
has first-order energy equal to the ground-state matrix element of `V` and second-order
energy equal to the sum of the two induction energies and the dispersion energy. -/
theorem longRangePerturbation_coefficients
    (hGroundA : ∀ a, a ≠ gA → eA gA < eA a)
    (hGroundB : ∀ b, b ≠ gB → eB gB < eB b) (hHerm : V.IsHermitian) :
    (∃ a b E₁ E₂, CoefficientEquations (productEnergy eA eB) V (gA, gB) a b E₁ E₂) ∧
    ∀ a b E₁ E₂, CoefficientEquations (productEnergy eA eB) V (gA, gB) a b E₁ E₂ →
      E₁ = V (gA, gB) (gA, gB) ∧
      E₂ = ((inductionEnergyA eA eB V gA gB + inductionEnergyB eA eB V gA gB +
        dispersionEnergy eA eB V gA gB : ℝ) : ℂ) := by
  sorry

/-- **IM-02.2.** Each induction contribution and the dispersion contribution are
nonpositive when both monomers start in their respective unique ground states. -/
theorem longRangePerturbation_nonpos
    (hGroundA : ∀ a, a ≠ gA → eA gA < eA a)
    (hGroundB : ∀ b, b ≠ gB → eB gB < eB b) :
    inductionEnergyA eA eB V gA gB ≤ 0 ∧ inductionEnergyB eA eB V gA gB ≤ 0 ∧
      dispersionEnergy eA eB V gA gB ≤ 0 := by
  sorry

end Coelestis.Intermolecular
