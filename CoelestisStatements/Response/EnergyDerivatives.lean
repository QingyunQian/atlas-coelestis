import CoelestisStatements.Response.Polarizability
import QM.Finite.Gibbs

/-!
# RS-04 · Properties as energy derivatives: finite-field dipole and polarizability (statement)

**Theory.** In the finite-field method (Cohen and Roothaan, 1965) the response properties of a
molecule are read off from its energy in a static uniform electric field `F`. With
`H(F) = H₀ − Σ_a F_a μ_a` and `E₀(F)` the exact ground-state energy (lowest eigenvalue of `H(F)`),

  `E₀(F) = E₀(0) − Σ_a F_a d_a − ½ Σ_ab F_a α_ab F_b + O(F³)`,

where the permanent dipole moment is `d_a = −∂E₀/∂F_a (0) = ⟨0|μ_a|0⟩` (Hellmann–Feynman) and the
static polarizability is `α_ab = −∂²E₀/∂F_a∂F_b (0)`. For an exact, non-degenerate ground state this
`α` is the sum-over-states polarizability of RS-02,
`α_ab = 2 Σ_{n≠0} Re(⟨0|μ_a|n⟩⟨n|μ_b|0⟩) / (E_n − E₀)`. In practice the derivatives are taken by
finite differences: `d·F ≈ −[E₀(hF) − E₀(−hF)] / (2h)` and
`Fᵀ α G ≈ −[E₀(h(F+G)) − E₀(h(F−G)) − E₀(h(G−F)) + E₀(−h(F+G))] / (4h²)`.

**Setting.** As RS-02 (whose definitions are reused): finite-dimensional, in the orthonormal
eigenbasis of `H₀ = diagonal e` (`e : ι → ℝ`), with the non-degenerate ground state `g`
(`IsSimpleGround e g`: `e g < e n` for `n ≠ g`), field components indexed by a finite type `κ`
(`Fin 3` for a molecule), Hermitian dipole matrices `μ a`, and `V(F) = dipoleCoupling μ F =
−Σ_a F_a μ_a`. The field space `κ → ℝ` carries Mathlib's sup norm `‖F‖ = max_a |F_a|`.

* `fieldHamiltonian e μ F = diagonal e + V(F)`, the matrix of `H(F)` (equal to fqchem's
  `perturbedHamiltonian e (dipoleCoupling μ F) 1`).
* `fieldGroundEnergy e μ F = E₀(F)`: lean_dft's `QM.Finite.groundEnergy` (the infimum of the real
  spectrum, i.e. the lowest eigenvalue) of `H(F)`. It is the exact eigenvalue, not a perturbative
  approximation, and it is defined for every `F`, including fields large enough to reorder levels.
* `permanentDipole μ g a = Re ⟨g|μ_a|g⟩` (real for Hermitian `μ_a`).
* `IsFieldPolarizability e μ α`: `α` is symmetric and is minus twice the quadratic Taylor
  coefficient of `E₀` at `F = 0`, i.e. for some vector `d`,
  `E₀(F) = E₀(0) − d·F − ½ Fᵀ α F + o(‖F‖²)`. This is the energy-derivative definition of the
  polarizability, in Peano (Taylor-expansion) form.

**Statements.**
* RS-04.1 `fieldGroundEnergy_zero`: `E₀(0) = e g`.
* RS-04.2 `fieldGroundEnergy_isBigO`: second-order Taylor expansion of the exact ground energy with
  cubic remainder, `E₀(F) − (e g − d·F − ½ Fᵀ α^SOS F) = O(‖F‖³)` as `F → 0`, with `d` the
  permanent dipole and `α^SOS` the sum-over-states matrix of RS-02.
* RS-04.3 `hasFDerivAt_fieldGroundEnergy`: `E₀` is (Fréchet) differentiable at `F = 0` with
  derivative `F ↦ −d·F` (Hellmann–Feynman for a field).
* RS-04.4 `fderiv_fieldGroundEnergy_single`: component form, `−∂E₀/∂F_a (0) = ⟨g|μ_a|g⟩` as complex
  numbers.
* RS-04.5 `tendsto_finiteField_dipole`: the central finite-field difference converges to the
  dipole, `[E₀(hF) − E₀(−hF)] / (2h) → −d·F` as `h → 0`, `h ≠ 0`.
* RS-04.6 `tendsto_finiteField_polarizability`: the four-point finite-field difference converges to
  the polarizability, `[E₀(h(F+G)) − E₀(h(F−G)) − E₀(h(G−F)) + E₀(−h(F+G))] / (4h²) → −Fᵀ α^SOS G`.
  With `F = G = e_a` this is `[E₀(2h e_a) − 2E₀(0) + E₀(−2h e_a)] / (4h²) → −α_aa`; with
  `F = e_a`, `G = e_b` it is the mixed difference for `−∂²E₀/∂F_a∂F_b = α_ab`.
* RS-04.7 `isFieldPolarizability_iff_isStaticPolarizability`: equivalence with RS-02, the
  energy-derivative polarizability is exactly the static polarizability defined by the second-order
  Rayleigh–Schrödinger energy.
* RS-04.8 `isFieldPolarizability_iff`: the energy-derivative polarizability is the sum-over-states
  matrix, `α = α^SOS`.

**Hypotheses.** Hermitian dipole components and a non-degenerate ground state of `H₀` (RS-04.1
needs only the latter). Without the gap the energy is not differentiable in general (a crossing of
two levels gives `E₀(F) = −|F|` type kinks), so the hypothesis cannot be dropped.

**Not covered.** The second derivative is given as the coefficient of a second-order Taylor
expansion (with `O(‖F‖³)` remainder) and as the limit of finite differences, not as Mathlib's
iterated Fréchet derivative: twice differentiability of `E₀` on a neighbourhood of `0` (which holds,
since a simple eigenvalue is analytic in `F`) is not proved. Nor are: the analyticity or higher
derivatives (hyperpolarizabilities, RS-10); degenerate ground states; excited states; approximate,
non-variational methods, for which the finite-field and response values may differ; dynamic
(frequency-dependent) properties; continuum Hamiltonians. The general-purpose Hellmann–Feynman
results of QM-04 (lean_dft `hellmann_feynman_of_gap`, FormalChem `hellmann_feynman`) are not used:
the first needs a uniform spectral gap for all real coupling strengths and the second a given
differentiable eigenvector branch; here the derivative is obtained from two-sided variational bounds
at `F = 0`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Response/EnergyDerivatives.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id RS-04
(propositions RS-04.1–RS-04.8).
-/

namespace Coelestis.Response

open Matrix Filter Asymptotics
open scoped Topology

/-- The Hamiltonian in the static field `F`, in the eigenbasis of `H₀`:
`H(F) = diagonal e − Σ_a F_a μ_a`. -/
noncomputable def fieldHamiltonian {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun n => (e n : ℂ)) + dipoleCoupling μ F

/-- The exact ground-state energy in the field `F`: the lowest eigenvalue of `H(F)`, lean_dft's
`QM.Finite.groundEnergy` (infimum of the real spectrum). -/
noncomputable def fieldGroundEnergy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) : ℝ :=
  QM.Finite.groundEnergy (fieldHamiltonian e μ F)

/-- The permanent dipole moment of level `g`, `d_a = Re ⟨g|μ_a|g⟩`. -/
def permanentDipole {ι κ : Type*} (μ : κ → Matrix ι ι ℂ) (g : ι) : κ → ℝ :=
  fun a => (μ a g g).re

/-- `α` is the polarizability as an energy derivative: a symmetric matrix such that, for some
linear coefficient `d`, `E₀(F) = E₀(0) − d·F − ½ Fᵀ α F + o(‖F‖²)` as `F → 0`. -/
def IsFieldPolarizability {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (α : Matrix κ κ ℝ) : Prop :=
  α.IsSymm ∧ ∃ d : κ → ℝ,
    (fun F => fieldGroundEnergy e μ F -
      (fieldGroundEnergy e μ 0 - d ⬝ᵥ F - (1 / 2) * (F ⬝ᵥ α *ᵥ F))) =o[𝓝 0] fun F => ‖F‖ ^ 2

/-- **RS-04.1 · Zero-field energy.** For a non-degenerate ground level `g` of `H₀`, the ground-state
energy at zero field is `e g`. -/
theorem fieldGroundEnergy_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (hGround : IsSimpleGround e g) :
    fieldGroundEnergy e μ 0 = e g := by
  sorry

/-- **RS-04.2 · Second-order expansion of the exact ground-state energy in the field.** For
Hermitian dipole components and a non-degenerate ground state,
`E₀(F) = e g − d·F − ½ Fᵀ α^SOS F + O(‖F‖³)` as `F → 0`. -/
theorem fieldGroundEnergy_isBigO {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    (fun F => fieldGroundEnergy e μ F - (e g - permanentDipole μ g ⬝ᵥ F -
        (1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F))) =O[𝓝 0] fun F => ‖F‖ ^ 3 := by
  sorry

/-- **RS-04.3 · Dipole moment as the first energy derivative.** Under the same hypotheses the exact
ground-state energy is differentiable at zero field, with derivative `F ↦ −Σ_a d_a F_a`. -/
theorem hasFDerivAt_fieldGroundEnergy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    HasFDerivAt (fieldGroundEnergy e μ)
      (-∑ a, permanentDipole μ g a • (ContinuousLinearMap.proj a : (κ → ℝ) →L[ℝ] ℝ)) 0 := by
  sorry

/-- **RS-04.4 · Hellmann–Feynman form of the dipole.** `−∂E₀/∂F_a (0) = ⟨g|μ_a|g⟩`. -/
theorem fderiv_fieldGroundEnergy_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (a : κ) :
    ((-fderiv ℝ (fieldGroundEnergy e μ) 0 (Pi.single a 1) : ℝ) : ℂ) = μ a g g := by
  sorry

/-- **RS-04.5 · Finite-field dipole moment.** The central difference of the exact energy along a
field direction `F` converges to minus the dipole component, `[E₀(hF) − E₀(−hF)] / (2h) → −d·F`. -/
theorem tendsto_finiteField_dipole {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (F : κ → ℝ) :
    Tendsto (fun h : ℝ =>
        (fieldGroundEnergy e μ (h • F) - fieldGroundEnergy e μ ((-h) • F)) / (2 * h))
      (𝓝[≠] 0) (𝓝 (-(permanentDipole μ g ⬝ᵥ F))) := by
  sorry

/-- **RS-04.6 · Finite-field polarizability.** The four-point second difference of the exact
energy converges to minus the polarizability form,
`[E₀(h(F+G)) − E₀(h(F−G)) − E₀(h(G−F)) + E₀(−h(F+G))] / (4h²) → −Fᵀ α^SOS G`. -/
theorem tendsto_finiteField_polarizability {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (F G : κ → ℝ) :
    Tendsto (fun h : ℝ =>
        (fieldGroundEnergy e μ (h • (F + G)) - fieldGroundEnergy e μ (h • (F - G)) -
          fieldGroundEnergy e μ (h • (G - F)) + fieldGroundEnergy e μ (h • -(F + G))) /
          (4 * h ^ 2))
      (𝓝[≠] 0) (𝓝 (-(F ⬝ᵥ sosPolarizability e μ g *ᵥ G))) := by
  sorry

/-- **RS-04.7 · Energy-derivative and perturbative polarizabilities agree (equivalence with
RS-02).** For Hermitian dipole components and a non-degenerate ground state, `α` is minus twice the
quadratic Taylor coefficient of the exact energy iff it is the static polarizability defined by
the second-order Rayleigh–Schrödinger energy. -/
theorem isFieldPolarizability_iff_isStaticPolarizability {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (α : Matrix κ κ ℝ) :
    IsFieldPolarizability e μ α ↔ IsStaticPolarizability e μ g α := by
  sorry

/-- **RS-04.8 · The energy-derivative polarizability is the sum over states.** Under the same
hypotheses, `α` is minus twice the quadratic Taylor coefficient of `E₀` iff
`α_ab = 2 Σ_{n≠g} Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩) / (e n − e g)`. -/
theorem isFieldPolarizability_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (α : Matrix κ κ ℝ) :
    IsFieldPolarizability e μ α ↔ α = sosPolarizability e μ g := by
  sorry

end Coelestis.Response
