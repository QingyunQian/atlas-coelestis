import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# AM-04 · Linear Stark effect of the hydrogen n = 2 level (statement)

**Theory.** In a uniform electric field `F` along `z` the hydrogen atom gets the perturbation
`V = e F z`. The `n = 2` level `E₂` is fourfold degenerate (2s, 2p₀, 2p₊₁, 2p₋₁, spin ignored), so
degenerate perturbation theory (QM-07) applies: the first-order shifts are the eigenvalues of the
4 × 4 matrix of `V` on the level. Because `z` connects only `2s` and `2p₀`, with
`⟨2s|z|2p₀⟩ = ⟨2p₀|z|2s⟩ = −3a₀`, the level splits into `E₂ + 3ea₀F` on `(2s − 2p₀)/√2`,
`E₂ − 3ea₀F` on `(2s + 2p₀)/√2` (the parabolic states), and `E₂` twice on `2p₊₁`, `2p₋₁`.
The splitting is linear in `F` (Schrödinger 1926). For a nondegenerate state with vanishing
permanent dipole moment, the first-order shift vanishes and the leading shift is typically quadratic.

**Version stated here (finite-dimensional, the `n = 2` block as input).**
* The basis is `Fin 4` with `0 = 2s`, `1 = 2p₀`, `2 = 2p₊₁`, `3 = 2p₋₁`; on this block
  `H₀ = E₂ · 1`, so the projector on the degenerate level is the identity and `PVP = V`.
* The dipole matrix `starkZ a₀` of `z` is **taken as input**: its only nonzero entries are
  `⟨2s|z|2p₀⟩ = ⟨2p₀|z|2s⟩ = −3a₀`. The selection rules (`Δm = 0` for `z`, so `2p±1` decouple; parity,
  so `⟨2s|z|2s⟩ = ⟨2p|z|2p⟩ = 0`) enter only as this zero pattern; they are not derived.
* `starkV e a₀ = e z` is the perturbation per unit field and `starkH E₂ e a₀ F = E₂ · 1 + F e z`
  the Hamiltonian on the block. `e`, `a₀`, `E₂`, `F` are real; `e` may carry either sign (electron
  charge convention), the formulas are the same.
* AM-04.1: eigenvectors and eigenvalues `±3ea₀F`, `0`, `0` of `PVP = F e z`; AM-04.2: the secular
  determinant `det(μ − F e z) = (μ − 3ea₀F)(μ + 3ea₀F)μ²`; AM-04.3: first-order energies
  `E₂ ± 3ea₀F`, `E₂` (twice), distinct for `ea₀F ≠ 0` (via QM-07.6); AM-04.4: via QM-07.2 every
  differentiable eigenbranch of `H(F)` through `E₂` has `E′(0) ∈ {3ea₀, −3ea₀, 0}`; AM-04.5: via
  QM-07.1 its zeroth-order state is the corresponding parabolic combination (or lies in
  `span{2p₊₁, 2p₋₁}`); AM-04.6: the exact spectrum of the block Hamiltonian is
  `{E₂ + 3ea₀F, E₂ − 3ea₀F, E₂}`, linear in `F`.

**Not covered here.** Computing `⟨2s|z|2p₀⟩ = −3a₀` from the hydrogen wavefunctions (AM-02) and
deriving the selection rules; coupling to other `n` levels, hence the quadratic Stark effect and
field ionization; levels other than `n = 2`; fine structure, Lamb shift and spin. Within the block
model the first-order energies are exact, which is why AM-04.6 is an exact statement.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/LinearStark.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

/-- Matrix of `z` on the hydrogen `n = 2` block in the basis `0 = 2s`, `1 = 2p₀`, `2 = 2p₊₁`,
`3 = 2p₋₁`: only `⟨2s|z|2p₀⟩ = ⟨2p₀|z|2s⟩ = −3a₀` (Bohr radius `a₀`) are nonzero. Input, not derived. -/
noncomputable def starkZ (a₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -3 * (a₀ : ℂ), 0, 0; -3 * (a₀ : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The Stark perturbation per unit field, `e z`. -/
noncomputable def starkV (e a₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (e : ℂ) • starkZ a₀

/-- The `n = 2` block Hamiltonian in the field `F`: `H(F) = E₂ · 1 + F e z`. -/
noncomputable def starkH (E₂ e a₀ F : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (E₂ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (F : ℂ) • starkV e a₀

/-- Parabolic state `(2s − 2p₀)/√2`. -/
noncomputable def stateSMinusP0 : Fin 4 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ), -((Real.sqrt 2)⁻¹ : ℝ), 0, 0]

/-- Parabolic state `(2s + 2p₀)/√2`. -/
noncomputable def stateSPlusP0 : Fin 4 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ), 0, 0]

/-- The state `2p₊₁`. -/
def state2p1 : Fin 4 → ℂ := ![0, 0, 1, 0]

/-- The state `2p₋₁`. -/
def state2pm1 : Fin 4 → ℂ := ![0, 0, 0, 1]

/-- **AM-04.1 (eigenvectors of the degenerate block `PVP`).** On the `n = 2` block `P = 1`, so
`PVP = F e z`. Its eigenvalues are `+3ea₀F` on `(2s − 2p₀)/√2`, `−3ea₀F` on `(2s + 2p₀)/√2`, and
`0` on `2p₊₁` and on `2p₋₁`. -/
theorem stark_block_eigenvectors (e a₀ F : ℝ) :
    ((F : ℂ) • starkV e a₀) *ᵥ stateSMinusP0 = (3 * e * a₀ * F : ℂ) • stateSMinusP0 ∧
      ((F : ℂ) • starkV e a₀) *ᵥ stateSPlusP0 = (-(3 * e * a₀ * F) : ℂ) • stateSPlusP0 ∧
      ((F : ℂ) • starkV e a₀) *ᵥ state2p1 = (0 : ℂ) • state2p1 ∧
      ((F : ℂ) • starkV e a₀) *ᵥ state2pm1 = (0 : ℂ) • state2pm1 := by
  sorry

/-- **AM-04.2 (secular equation).** `det(μ · 1 − F e z) = (μ − 3ea₀F)(μ + 3ea₀F) μ²`: the
first-order shifts are `±3ea₀F` (simple) and `0` (double). -/
theorem stark_secular_det (e a₀ F : ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (F : ℂ) • starkV e a₀).det =
      (μ - 3 * e * a₀ * F) * (μ + 3 * e * a₀ * F) * μ ^ 2 := by
  sorry

/-- **AM-04.3 (first-order energies and splitting).** The block Hamiltonian
`H(F) = E₂ + F e z` has energy `E₂ + 3ea₀F` on `(2s − 2p₀)/√2`, `E₂ − 3ea₀F` on `(2s + 2p₀)/√2`
and `E₂` on `2p₊₁` and `2p₋₁`; for `e a₀ F ≠ 0` the three energies are pairwise distinct, so the
field partly lifts the degeneracy (a doubly degenerate `E₂` remains). -/
theorem stark_first_order_energies (E₂ e a₀ F : ℝ) :
    starkH E₂ e a₀ F *ᵥ stateSMinusP0 = ((E₂ : ℂ) + 3 * e * a₀ * F) • stateSMinusP0 ∧
      starkH E₂ e a₀ F *ᵥ stateSPlusP0 = ((E₂ : ℂ) - 3 * e * a₀ * F) • stateSPlusP0 ∧
      starkH E₂ e a₀ F *ᵥ state2p1 = (E₂ : ℂ) • state2p1 ∧
      starkH E₂ e a₀ F *ᵥ state2pm1 = (E₂ : ℂ) • state2pm1 ∧
      (e * a₀ * F ≠ 0 →
        (E₂ : ℂ) + 3 * e * a₀ * F ≠ (E₂ : ℂ) - 3 * e * a₀ * F ∧
          (E₂ : ℂ) + 3 * e * a₀ * F ≠ (E₂ : ℂ) ∧ (E₂ : ℂ) - 3 * e * a₀ * F ≠ (E₂ : ℂ)) := by
  sorry

/-- **AM-04.4 (first-order shifts of any eigenbranch).** Let `ψ(F)`, `E(F)` be an eigenpair branch
of the block Hamiltonian `H(F) = E₂ + F e z` near `F = 0`, differentiable at `0` with derivatives
`ψ′`, `E′`, starting at the level (`E(0) = E₂`) with `ψ(0) ≠ 0`. Then
`E′ ∈ {3ea₀, −3ea₀, 0}`: per unit field the first-order shift is `±3ea₀` or `0`. -/
theorem stark_branch_derivative (E₂ e a₀ : ℝ) (ψ : ℝ → Fin 4 → ℂ) (ψ' : Fin 4 → ℂ)
    (E : ℝ → ℂ) (E' : ℂ) (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ F : ℝ in 𝓝 0, starkH E₂ e a₀ F *ᵥ ψ F = E F • ψ F)
    (hE0 : E 0 = E₂) (hne : ψ 0 ≠ 0) :
    E' = 3 * e * a₀ ∨ E' = -(3 * e * a₀) ∨ E' = 0 := by
  sorry

/-- **AM-04.5 (zeroth-order states are the parabolic combinations).** Under the hypotheses of
AM-04.4 (without `ψ(0) ≠ 0`) and `e a₀ ≠ 0`: if `E′ = 3ea₀` then `ψ(0)` is a multiple of
`(2s − 2p₀)/√2`; if `E′ = −3ea₀` then of `(2s + 2p₀)/√2`; if `E′ = 0` then `ψ(0)` lies in
`span{2p₊₁, 2p₋₁}`. -/
theorem stark_zeroth_order_states (E₂ e a₀ : ℝ) (hea : e * a₀ ≠ 0) (ψ : ℝ → Fin 4 → ℂ)
    (ψ' : Fin 4 → ℂ) (E : ℝ → ℂ) (E' : ℂ) (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ F : ℝ in 𝓝 0, starkH E₂ e a₀ F *ᵥ ψ F = E F • ψ F)
    (hE0 : E 0 = E₂) :
    (E' = 3 * e * a₀ → ∃ c : ℂ, ψ 0 = c • stateSMinusP0) ∧
      (E' = -(3 * e * a₀) → ∃ c : ℂ, ψ 0 = c • stateSPlusP0) ∧
      (E' = 0 → ∃ c d : ℂ, ψ 0 = c • state2p1 + d • state2pm1) := by
  sorry

/-- **AM-04.6 (spectrum of the block Hamiltonian, linear in `F`).** `E` is an eigenvalue of
`H(F) = E₂ + F e z` iff `E = E₂ + 3ea₀F`, `E = E₂ − 3ea₀F` or `E = E₂`: the `n = 2` level splits
linearly in the field, with outer components `6ea₀F` apart. -/
theorem stark_spectrum (E₂ e a₀ F : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (toLin' (starkH E₂ e a₀ F)) μ ↔
      μ = (E₂ : ℂ) + 3 * e * a₀ * F ∨ μ = (E₂ : ℂ) - 3 * e * a₀ * F ∨ μ = (E₂ : ℂ) := by
  sorry

end Coelestis.AMOPhysics
