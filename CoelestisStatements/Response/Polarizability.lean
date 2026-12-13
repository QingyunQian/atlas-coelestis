import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field

/-!
# RS-02, RS-03 · Static polarizability: sum over states, positive semidefinite (statement)

**Theory.** A molecule with Hamiltonian `H₀` in a static uniform electric field `F` has the
Hamiltonian `H(F) = H₀ − Σ_a F_a μ_a`, where `μ_a` (`a = x, y, z`) are the components of the
dipole operator. The ground-state energy expands as
`E₀(F) = E₀ − Σ_a F_a ⟨0|μ_a|0⟩ − ½ Σ_ab F_a α_ab F_b + O(F³)`, and the quadratic coefficient
defines the static polarizability tensor `α`. Second-order Rayleigh–Schrödinger perturbation
theory gives the sum-over-states formula (RS-02)

  `α_ab = 2 Σ_{n≠0} Re(⟨0|μ_a|n⟩⟨n|μ_b|0⟩) / (E_n − E₀) = 2 Re ⟨0|μ_a R μ_b|0⟩`,

with the reduced resolvent `R = Q [(H₀ − E₀)|_{Q}]⁻¹ Q`, where `Q = 1 − |0⟩⟨0|`
and the inverse acts on the orthogonal complement of the non-degenerate reference state. For a non-degenerate ground state every
denominator is positive, so (RS-03) `α` is real symmetric and positive semidefinite:
`Σ_ab F_a α_ab F_b = 2 Σ_{n≠0} |⟨n|F·μ|0⟩|² / (E_n − E₀) ≥ 0`, and in particular `α_aa ≥ 0`.

**Setting.** Finite-dimensional, in the orthonormal eigenbasis of `H₀` (as in QM-06, whose
fqchem definitions are reused): basis states are indexed by a finite type `ι`, `H₀` is
`diagonal e` with real energies `e : ι → ℝ`, and the ground state is the basis vector `g`.
`IsSimpleGround e g` says `e g < e n` for every `n ≠ g`: a non-degenerate lowest level. Field
components are indexed by a finite type `κ` (`Fin 3` for a molecule); `μ a : Matrix ι ι ℂ` is the
matrix of the dipole component `a` in the eigenbasis, so `μ a g n = ⟨0|μ_a|n⟩`, and each is
Hermitian. Any Hermitian `H₀` on `ℂⁿ` can be brought to this form by the spectral theorem
(conjugating `H₀` and every `μ_a` by the same unitary `U`); the entries of `Uᴴ μ_a U` are then the
matrix elements `⟨m|μ_a|n⟩` between eigenvectors that appear in the formulas below.

**Which version of "polarizability".** Here `α` is defined through the second-order
Rayleigh–Schrödinger energy, not as the second derivative of the exact eigenvalue.
`secondOrderFieldEnergy e μ g F` is fqchem's `quadraticShift` (QM-06), the second-order energy
`E⁽²⁾ = Σ_{n≠0} |⟨n|V|0⟩|² / (E₀ − E_n)` for the perturbation `V(F) = dipoleCoupling μ F =
−Σ_a F_a μ_a`. A matrix `α` is *the static polarizability* (`IsStaticPolarizability`) if it is
symmetric and `E⁽²⁾(F) = −½ Fᵀ α F` for every real field `F`; this fixes `α` uniquely. For an exact
simple eigenvalue `E₀(F)` (analytic near `F = 0`) this `α` equals `−∂²E₀/∂F_a∂F_b` at
`F = 0`, but that identification needs the differentiability of the eigenvalue branch and is not
proved here; it is the content of RS-04 (properties as energy derivatives).

**Statements.**
* RS-02.1 `secondOrderFieldEnergy_eq`: `E⁽²⁾(F) = −½ Fᵀ α^SOS F` with the sum-over-states matrix.
* RS-02.2 `sosPolarizability_isSymm`: `α^SOS` is symmetric.
* RS-02.3 `isStaticPolarizability_iff`: a matrix is the static polarizability iff it is `α^SOS`.
* RS-02.4 `coefficientEquations_sosPolarizability`: in fqchem's Rayleigh–Schrödinger coefficient
  equations for `H₀ + V(F)` (QM-06.1), a solution exists and every solution has quadratic energy
  coefficient `E₂ = −½ Fᵀ α^SOS F`.
* RS-02.5 `sosPolarizability_eq_reducedResolvent`: `α^SOS_ab = 2 Re ⟨0|μ_a R μ_b|0⟩`.
* RS-03.1 `sosPolarizability_quadratic_form`: `Fᵀ α^SOS F = 2 Σ_{n≠0} |⟨n|F·μ|0⟩|² / (E_n − E₀)`.
* RS-03.2 `sosPolarizability_posSemidef`: `α^SOS` is positive semidefinite (Mathlib's
  `Matrix.PosSemidef`, which includes symmetry).
* RS-03.3 `sosPolarizability_diag_nonneg`: `α^SOS_aa ≥ 0`.

RS-02.1–02.3 and 02.5 are algebraic identities and need only Hermitian `μ_a`; they hold for any
reference level `g`. For a non-degenerate excited level these formulas have the corresponding
perturbative interpretation. At degeneracy Lean uses `x / 0 = 0`; the resulting algebraic expression
is not by itself a physical polarizability. The ground-state hypothesis enters RS-02.4
(non-degeneracy) and RS-03.

**Not covered here.** The exact eigenvalue `E₀(F)` and its second derivative (RS-04); convergence
of the perturbation series; degenerate ground states; frequency-dependent (dynamic)
polarizabilities and hyperpolarizabilities (RS-10); infinite-dimensional (continuum) Hamiltonians.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Response/Polarizability.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue ids RS-02
(propositions RS-02.1–RS-02.5) and RS-03 (RS-03.1–RS-03.3).
-/

namespace Coelestis.Response

open Matrix FQChem.StatePrep.PerturbationTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The reference level `g` is a non-degenerate ground state: every other eigenvalue of `H₀`
lies strictly above `e g`. -/
def IsSimpleGround (e : ι → ℝ) (g : ι) : Prop := ∀ n, n ≠ g → e g < e n

/-- The dipole coupling to a static uniform field `F`: `V(F) = −Σ_a F_a μ_a`, so that
`H(F) = H₀ + V(F)`. -/
noncomputable def dipoleCoupling (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) : Matrix ι ι ℂ :=
  -∑ a, (F a : ℂ) • μ a

/-- The second-order Rayleigh–Schrödinger energy of level `g` in the field `F`,
`E⁽²⁾(F) = Σ_{n≠g} |⟨n|V(F)|g⟩|² / (e g − e n)`: fqchem's `quadraticShift` (QM-06) applied to
`V(F) = dipoleCoupling μ F`. -/
noncomputable def secondOrderFieldEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (F : κ → ℝ) :
    ℝ :=
  quadraticShift e (dipoleCoupling μ F) g

/-- The sum-over-states polarizability
`α_ab = 2 Σ_{n≠g} Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩) / (e n − e g)`. -/
noncomputable def sosPolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) : Matrix κ κ ℝ :=
  Matrix.of fun a b => 2 * ∑ n ∈ Finset.univ.erase g, (μ a g n * μ b n g).re / (e n - e g)

/-- The reduced resolvent in the eigenbasis: diagonal, with entry
`1 / (e n − e g)` for `n ≠ g` and `0` on the reference state. For a non-degenerate
reference, this is the inverse of `H₀ − E₀` on the range of `Q = 1 − |g⟩⟨g|`, extended
by zero. For additional zero gaps, Lean sets the corresponding inverse to zero. -/
noncomputable def reducedResolvent (e : ι → ℝ) (g : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun n => if n = g then 0 else (((e n - e g)⁻¹ : ℝ) : ℂ)

/-- `α` is the static polarizability of level `g`: a real symmetric matrix with
`E⁽²⁾(F) = −½ Σ_ab F_a α_ab F_b` for every real field `F`. -/
def IsStaticPolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (α : Matrix κ κ ℝ) : Prop :=
  α.IsSymm ∧ ∀ F : κ → ℝ, secondOrderFieldEnergy e μ g F = -(1 / 2) * (F ⬝ᵥ α *ᵥ F)

/-- **RS-02.1 · Second-order field energy as a sum over states.** For Hermitian dipole
components, `E⁽²⁾(F) = −½ Fᵀ α F` with `α` the sum-over-states polarizability. -/
theorem secondOrderFieldEnergy_eq (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    secondOrderFieldEnergy e μ g F = -(1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F) := by
  sorry

omit [Fintype κ] in
/-- **RS-02.2 · Symmetry.** For Hermitian dipole components the sum-over-states polarizability
is a real symmetric matrix, `α_ab = α_ba`. -/
theorem sosPolarizability_isSymm (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) : (sosPolarizability e μ g).IsSymm := by
  sorry

/-- **RS-02.3 · Sum-over-states expression for the static polarizability.** For Hermitian dipole
components, a matrix `α` is the static polarizability (symmetric, with `E⁽²⁾(F) = −½ Fᵀ α F`) if
and only if `α_ab = 2 Σ_{n≠g} Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩) / (e n − e g)`. -/
theorem isStaticPolarizability_iff (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (α : Matrix κ κ ℝ) :
    IsStaticPolarizability e μ g α ↔ α = sosPolarizability e μ g := by
  sorry

/-- **RS-02.4 · Link to the Rayleigh–Schrödinger coefficient equations (QM-06).** For a
non-degenerate ground state and Hermitian dipole components, fqchem's second-order coefficient
equations for `diagonal e + V(F)` have a solution, and every solution has quadratic energy
coefficient `E₂ = −½ Fᵀ α F` with the sum-over-states `α`. -/
theorem coefficientEquations_sosPolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (F : κ → ℝ) :
    (∃ c₁ c₂ E₁ E₂, CoefficientEquations e (dipoleCoupling μ F) g c₁ c₂ E₁ E₂) ∧
    ∀ c₁ c₂ E₁ E₂, CoefficientEquations e (dipoleCoupling μ F) g c₁ c₂ E₁ E₂ →
      E₂ = ((-(1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F) : ℝ) : ℂ) := by
  sorry

omit [Fintype κ] in
/-- **RS-02.5 · Reduced-resolvent form.** `α_ab = 2 Re ⟨g|μ_a R μ_b|g⟩` with the reduced
resolvent `R = Q (H₀ − E₀)⁻¹ Q`. -/
theorem sosPolarizability_eq_reducedResolvent (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (a b : κ) :
    sosPolarizability e μ g a b = 2 * ((μ a * reducedResolvent e g * μ b) g g).re := by
  sorry

/-- **RS-03.1 · Quadratic form as a sum of squares.** For Hermitian dipole components,
`Σ_ab F_a α_ab F_b = 2 Σ_{n≠g} |⟨n|F·μ|g⟩|² / (e n − e g)`, where `⟨n|F·μ|g⟩ = Σ_a F_a μ_a n g`. -/
theorem sosPolarizability_quadratic_form (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    F ⬝ᵥ sosPolarizability e μ g *ᵥ F =
      2 * ∑ n ∈ Finset.univ.erase g,
        Complex.normSq (∑ a, (F a : ℂ) * μ a n g) / (e n - e g) := by
  sorry

/-- **RS-03.2 · The static ground-state polarizability is positive semidefinite.** For a
non-degenerate ground state and Hermitian dipole components, `α` is real symmetric and
`Σ_ab F_a α_ab F_b ≥ 0` for every real `F`. -/
theorem sosPolarizability_posSemidef (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    (sosPolarizability e μ g).PosSemidef := by
  sorry

/-- **RS-03.3 · Diagonal polarizabilities are nonnegative.** Under the same hypotheses,
`α_aa ≥ 0` for every field direction `a`. -/
theorem sosPolarizability_diag_nonneg (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (a : κ) :
    0 ≤ sosPolarizability e μ g a a := by
  sorry

end Coelestis.Response
