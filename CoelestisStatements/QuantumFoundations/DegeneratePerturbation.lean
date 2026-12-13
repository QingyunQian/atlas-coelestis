import CoelestisStatements.Correlation.LowdinPartitioning
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# QM-07 · Degenerate perturbation theory (statement)

**Theory.** For `H(λ) = H₀ + λV` with an unperturbed level `E₀` that is `g`-fold degenerate
(eigenspace with projector `P`), Schrödinger's degenerate perturbation theory (1926) says that the
first-order energy corrections are the eigenvalues of `V` restricted to the degenerate level, i.e. of
the `g × g` matrix `PVP` (the secular equation `det(PVP − E⁽¹⁾) = 0` on the level), and that the
"correct" zeroth-order states are the corresponding eigenvectors. Distinct eigenvalues of `PVP`
lift the degeneracy at first order. At second order the level is described by the effective
Hamiltonian `E₀ + λ PVP + λ² PVQ (E₀ − QH₀Q)⁻¹ QVP`, which is the leading part of Löwdin's exact
partitioned Hamiltonian (CR-03).

**Version stated here (finite-dimensional, eigenvalue-branch form).**
* QM-07.1–07.4: a differentiable eigenpair branch `ψ(λ)`, `E(λ)` of `H(λ)` for real `λ` near `0`
  (`H(λ) ψ(λ) = E(λ) ψ(λ)` on a neighbourhood of `0`), starting in the level (`E(0) = E₀`,
  `P ψ(0) = ψ(0)`). Then `(PVP) ψ(0) = E′(0) ψ(0)`; so for `ψ(0) ≠ 0`, `E′(0)` is an eigenvalue of
  `PVP`; for self-adjoint `P`, `E′(0)⟨ψ(0)|ψ(0)⟩ = ⟨ψ(0)|V|ψ(0)⟩`; and for Hermitian `V`, branches
  with different first-order shifts have orthogonal zeroth-order states. The existence of such
  branches is assumed, not proved (see "Not covered").
* QM-07.5–07.7: `P H(λ) P = E₀ P + λ PVP`; the corresponding eigenvalue equations hold for
  vectors fixed by `P`, with distinct scalars `E₀ + λμ ≠ E₀ + λν` when `μ ≠ ν` and `λ ≠ 0`;
  nonzero vectors are additionally required to interpret these as eigenvalues. Two branches with
  `E′(0) ≠ F′(0)` have `E(λ) ≠ F(λ)` for small `λ ≠ 0`.
* QM-07.8–07.9: in block form (level `G`, complement `Q`), the exact eigenvalue problem of `H(λ)` is
  equivalent to Löwdin's effective Hamiltonian for the degenerate block, and this effective
  Hamiltonian equals the second-order degenerate effective Hamiltonian plus an explicit exact
  remainder.

**Setting.** Complex matrices indexed by a finite type `ι` (or `G ⊕ Q` for the block form); `λ` is
real in the branch statements and complex in the algebraic ones; `E(λ)` and `E′` are complex
(for a nonzero initial state and Hermitian `V`, QM-07.3 implies that `E′` is real). The degenerate level enters only
through the hypotheses actually used: `P H₀ = E₀ P` (i.e. `P (H₀ − E₀) = 0`; for Hermitian `H₀` and
the orthogonal projector `P` on the eigenspace this holds), `P² = P` and `Pᴴ = P` where needed,
Hermitian `V` where needed. Hermiticity of `H₀` itself is never needed. `⟨x|y⟩ = star x ⬝ᵥ y`.
In the block form `H₀ = fromBlocks (E₀ • 1) 0 0 D₀`, i.e. a basis in which `H₀` is `E₀` on the
level and has no level–complement coupling; `effHam` is CR-03's `H_PP + H_PQ (E − H_QQ)⁻¹ H_QP`.

**Not covered here.** Existence and analyticity of eigenvalue branches through a degenerate level
(Rellich–Kato analytic perturbation theory); the converse that every eigenvalue of `PVP` is the
derivative of some branch; higher-order corrections and the case where the degeneracy is not
lifted at first order (only the exact second-order effective-Hamiltonian identity is stated, not
the resulting asymptotic `O(λ³)` statement for the energies); convergence of the perturbation
series; quasi-degenerate (near-degenerate) perturbation theory; infinite-dimensional operators.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumFoundations/DegeneratePerturbation.lean` under the same
names, and `lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.QuantumFoundations

open Matrix Filter Topology Coelestis.Correlation
open scoped ComplexOrder

/-- **QM-07.1 (first-order secular equation).** Let `ψ(λ)`, `E(λ)` be an eigenpair branch of
`H(λ) = H₀ + λV` near `λ = 0` (real parameter `λ`), differentiable at `0` with derivatives `ψ′`,
`E′`, starting in the degenerate level: `E(0) = E₀` and `P ψ(0) = ψ(0)`, where `P H₀ = E₀ P`. Then
`(P V P) ψ(0) = E′(0) ψ(0)`: the zeroth-order state is an eigenvector of the degenerate block
`PVP` and the first-order energy correction is the corresponding eigenvalue. -/
theorem degenerate_first_order {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ)
    (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) (hψ0 : P *ᵥ ψ 0 = ψ 0) :
    (P * V * P) *ᵥ ψ 0 = E' • ψ 0 := by
  sorry

/-- **QM-07.2 (first-order shifts are eigenvalues of `PVP`).** Under the hypotheses of QM-07.1
and `ψ(0) ≠ 0`, `E′(0)` is an eigenvalue of `PVP` as a map on the full space, witnessed by
the nonzero vector `ψ(0)` fixed by `P`. A separately restricted map on the level is not defined. -/
theorem degenerate_first_order_hasEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ)
    (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) (hψ0 : P *ᵥ ψ 0 = ψ 0) (hne : ψ 0 ≠ 0) :
    Module.End.HasEigenvalue (toLin' (P * V * P)) E' := by
  sorry

/-- **QM-07.3 (first-order shift as an expectation value).** If in addition `P` is self-adjoint
(`Pᴴ = P`), then `E′(0) ⟨ψ(0)|ψ(0)⟩ = ⟨ψ(0)|V|ψ(0)⟩`. For a nonzero state, division by its
norm squared gives the normalized expectation value (degenerate Hellmann–Feynman at `λ = 0`). -/
theorem degenerate_first_order_expectation {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ)
    (E₀ : ℂ) (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) (hPH : Pᴴ = P) (hψ0 : P *ᵥ ψ 0 = ψ 0) :
    E' * (star (ψ 0) ⬝ᵥ ψ 0) = star (ψ 0) ⬝ᵥ (V *ᵥ ψ 0) := by
  sorry

/-- **QM-07.4 (correct zeroth-order states are orthogonal).** For Hermitian `V` and self-adjoint
`P` with `P H₀ = E₀ P`, two branches `ψ`, `φ` emanating from the level `E₀` (as in QM-07.1, with
`φ(0) ≠ 0`) whose first-order shifts differ, `E′ ≠ F′`, have orthogonal zeroth-order states:
`⟨φ(0)|ψ(0)⟩ = 0`. -/
theorem degenerate_zeroth_order_orthogonal {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ)
    (E₀ : ℂ) (hV : V.IsHermitian) (hP : P * H₀ = E₀ • P) (hPH : Pᴴ = P)
    (ψ φ : ℝ → ι → ℂ) (ψ' φ' : ι → ℂ) (E F : ℝ → ℂ) (E' F' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hφ : HasDerivAt φ φ' 0)
    (hE : HasDerivAt E E' 0) (hF : HasDerivAt F F' 0)
    (heigψ : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (heigφ : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ φ t = F t • φ t)
    (hE0 : E 0 = E₀) (hF0 : F 0 = E₀) (hψ0 : P *ᵥ ψ 0 = ψ 0) (hφ0 : P *ᵥ φ 0 = φ 0)
    (hφne : φ 0 ≠ 0) (hdiff : E' ≠ F') :
    star (φ 0) ⬝ᵥ ψ 0 = 0 := by
  sorry

/-- **QM-07.5 (Hamiltonian projected on the degenerate level).** If `P² = P` and `P H₀ = E₀ P`,
then `P H(λ) P = E₀ P + λ PVP` for every complex `λ`: on the level the problem is exactly the
first-order matrix `E₀ + λ PVP`. -/
theorem degenerate_block_hamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ) (hIdem : P * P = P) (hP : P * H₀ = E₀ • P) (t : ℂ) :
    P * (H₀ + t • V) * P = E₀ • P + t • (P * V * P) := by
  sorry

/-- **QM-07.6 (first-order splitting of the degenerate block).** With `P² = P`, `P H₀ = E₀ P`,
`λ ≠ 0`, and vectors `x`, `y` fixed by `P` satisfying the displayed eigenvalue equations for
`μ ≠ ν`, the corresponding projected equations hold with distinct scalars `E₀ + λμ` and
`E₀ + λν`. Interpreting these scalars as eigenvalues additionally requires nonzero vectors. -/
theorem degenerate_block_splitting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ) (hIdem : P * P = P) (hP : P * H₀ = E₀ • P) (t : ℂ)
    (ht : t ≠ 0) (x y : ι → ℂ) (μ ν : ℂ) (hx : P *ᵥ x = x) (hy : P *ᵥ y = y)
    (hxμ : (P * V * P) *ᵥ x = μ • x) (hyν : (P * V * P) *ᵥ y = ν • y) (hμν : μ ≠ ν) :
    (P * (H₀ + t • V) * P) *ᵥ x = (E₀ + t * μ) • x ∧
      (P * (H₀ + t • V) * P) *ᵥ y = (E₀ + t * ν) • y ∧ E₀ + t * μ ≠ E₀ + t * ν := by
  sorry

/-- **QM-07.7 (branches with different first-order shifts separate).** If two energy branches
`E(λ)`, `F(λ)` are differentiable at `0` with `E′(0) ≠ F′(0)` (e.g. two branches from the level
`E₀` whose QM-07.2 eigenvalues of `PVP` differ), then `E(λ) ≠ F(λ)` for all `λ ≠ 0` close to `0`.
(No hypothesis on `E(0)`, `F(0)` is needed; the interesting case is `E(0) = F(0) = E₀`.) -/
theorem degenerate_branches_separate (E F : ℝ → ℂ) (E' F' : ℂ)
    (hE : HasDerivAt E E' 0) (hF : HasDerivAt F F' 0) (hdiff : E' ≠ F') :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), E t ≠ F t := by
  sorry

/-- **QM-07.8 (exact effective-Hamiltonian equation for the degenerate block).** In the
eigenbasis split `G ⊕ Q` (degenerate level `G`, `H₀ = E₀` on `G`, `H₀ = D₀` on `Q`, no
`G`–`Q` coupling in `H₀`), if `E` is not an eigenvalue of `QH(λ)Q = D₀ + λ V_QQ`, then
`H(λ)(x, y) = E (x, y)` iff
`[E₀ + λ V_GG + λ² V_GQ (E − D₀ − λ V_QQ)⁻¹ V_QG] x = E x` and
`y = (E − D₀ − λ V_QQ)⁻¹ λ V_QG x`. This is Löwdin's `effHam` (CR-03) for the degenerate block. -/
theorem degenerate_effHam_eigenvector_iff {G Q : Type*} [Fintype G] [Fintype Q]
    [DecidableEq G] [DecidableEq Q] (E₀ : ℂ) (D₀ : Matrix Q Q ℂ)
    (V : Matrix (G ⊕ Q) (G ⊕ Q) ℂ) (t E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂)).det ≠ 0)
    (x : G → ℂ) (y : Q → ℂ) :
    (fromBlocks (E₀ • (1 : Matrix G G ℂ)) 0 0 D₀ + t • V) *ᵥ Sum.elim x y =
        E • Sum.elim x y ↔
      effHam (E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁) (t • V.toBlocks₁₂)
          (t • V.toBlocks₂₁) (D₀ + t • V.toBlocks₂₂) E *ᵥ x = E • x ∧
        y = (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂))⁻¹ *ᵥ
          ((t • V.toBlocks₂₁) *ᵥ x) := by
  sorry

/-- **QM-07.9 (second-order effective Hamiltonian with exact remainder).** If moreover `E₀` is
not an eigenvalue of `D₀`, then
`H_eff(E, λ) = E₀ + λ V_GG + λ² V_GQ (E₀ − D₀)⁻¹ V_QG
  + λ² V_GQ (E₀ − D₀)⁻¹ (λ V_QQ − (E − E₀)) (E − D₀ − λ V_QQ)⁻¹ V_QG`.
The first three terms are the textbook degenerate second-order effective Hamiltonian; the last is
the exact remainder, which is `O(λ³)` when `E − E₀ = O(λ)` and the resolvent stays bounded (that
asymptotic consequence is not stated). -/
theorem degenerate_effHam_second_order {G Q : Type*} [Fintype G] [Fintype Q]
    [DecidableEq G] [DecidableEq Q] (E₀ : ℂ) (D₀ : Matrix Q Q ℂ)
    (V : Matrix (G ⊕ Q) (G ⊕ Q) ℂ) (t E : ℂ)
    (hE₀ : (E₀ • (1 : Matrix Q Q ℂ) - D₀).det ≠ 0)
    (hE : (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂)).det ≠ 0) :
    effHam (E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁) (t • V.toBlocks₁₂)
        (t • V.toBlocks₂₁) (D₀ + t • V.toBlocks₂₂) E =
      E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁ +
        t ^ 2 • (V.toBlocks₁₂ * (E₀ • (1 : Matrix Q Q ℂ) - D₀)⁻¹ * V.toBlocks₂₁) +
        t ^ 2 • (V.toBlocks₁₂ * (E₀ • (1 : Matrix Q Q ℂ) - D₀)⁻¹ *
          (t • V.toBlocks₂₂ - (E - E₀) • (1 : Matrix Q Q ℂ)) *
          (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂))⁻¹ * V.toBlocks₂₁) := by
  sorry

end Coelestis.QuantumFoundations
