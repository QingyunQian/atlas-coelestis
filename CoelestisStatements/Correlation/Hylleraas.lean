import Mathlib.Analysis.Matrix.Spectrum

/-!
# CR-05 · Hylleraas functional: upper bound on the second-order energy (statement)

**Theory.** In Rayleigh–Schrödinger perturbation theory for `H = H₀ + V` about a ground state `ψ₀`
of `H₀` with energy `E₀`, the Hylleraas functional
`J[φ] = ⟨φ, (H₀ − E₀) φ⟩ + 2 Re ⟨φ, (V − E₁) ψ₀⟩`, with `E₁ = ⟨ψ₀, V ψ₀⟩`,
is bounded below by the second-order energy `E₂ = ⟨ψ₀, V ψ₁⟩`, and the bound is attained at the
first-order wavefunction `ψ₁`. So `E₂` is the minimum of `J`, and every trial `φ` gives an upper
bound on `E₂`.

**Setting.** Finite-dimensional: states in `EuclideanSpace ℂ (Fin n)` with `n ≥ 1`, Hermitian
matrices `H₀` and `V`. `E₀` is the ground-state energy of `H₀`, its least eigenvalue
`⨅ i, hH₀.eigenvalues i`. `ψ₁` is a solution of the first-order equation
`(H₀ − E₀) ψ₁ = −(V − E₁) ψ₀` orthogonal to `ψ₀` (intermediate normalization). Its existence is a
hypothesis; it holds when the ground state is nondegenerate.
The functional is written `Re ⟨φ, H₀ φ⟩ − E₀ ‖φ‖² + 2 Re ⟨φ, V ψ₀ − E₁ ψ₀⟩`, which equals the
form above.

The bound uses only that `E₀` is the least eigenvalue; it holds for every trial vector `φ`, not
only for `φ ⟂ ψ₀`. The identity at `ψ₁` holds for any real `E₀`. Neither needs `ψ₀` to be
normalized or to be an eigenvector. Interpreting `E₂` as the standard nondegenerate
Rayleigh–Schrödinger second-order energy requires a normalized nondegenerate ground state
and the usual perturbation-theory assumptions.

**Not covered here.** Degenerate perturbation theory, the Møller–Plesset partitioning (CR-04),
higher orders, and unbounded Hamiltonians.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Correlation/Hylleraas.lean` under the same names.
-/

namespace Coelestis.Correlation

/-- First-order energy `E₁ = Re ⟨ψ₀, V ψ₀⟩`. -/
noncomputable def firstOrderEnergy {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ ψ₀ (V.toEuclideanLin ψ₀)).re

/-- Hylleraas functional `J[φ] = Re ⟨φ, H₀ φ⟩ − E₀ ‖φ‖² + 2 Re ⟨φ, V ψ₀ − E₁ ψ₀⟩`. -/
noncomputable def hylleraas {n : ℕ} (H₀ V : Matrix (Fin n) (Fin n) ℂ) (E₀ : ℝ)
    (ψ₀ φ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ φ (H₀.toEuclideanLin φ)).re - E₀ * ‖φ‖ ^ 2 +
    2 * (inner ℂ φ (V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀)).re

/-- **Hylleraas, upper bound.** With `E₀` the ground-state energy of `H₀` and `ψ₁` the first-order
wavefunction orthogonal to `ψ₀`, every trial vector gives `E₂ ≤ J[φ]`. -/
theorem hylleraas_ge_secondOrder {n : ℕ} [Nonempty (Fin n)]
    (H₀ V : Matrix (Fin n) (Fin n) ℂ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (ψ₀ ψ₁ φ : EuclideanSpace ℂ (Fin n))
    (hψ₁ : H₀.toEuclideanLin ψ₁ - ((⨅ i, hH₀.eigenvalues i : ℝ) : ℂ) • ψ₁ =
      -(V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀))
    (horth : inner ℂ ψ₀ ψ₁ = 0) :
    (inner ℂ ψ₀ (V.toEuclideanLin ψ₁)).re ≤ hylleraas H₀ V (⨅ i, hH₀.eigenvalues i) ψ₀ φ := by
  sorry

/-- **Hylleraas, the bound is attained.** At the first-order wavefunction the functional equals the
second-order energy `E₂ = Re ⟨ψ₀, V ψ₁⟩`. -/
theorem hylleraas_firstOrder {n : ℕ}
    (H₀ V : Matrix (Fin n) (Fin n) ℂ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (E₀ : ℝ)
    (ψ₀ ψ₁ : EuclideanSpace ℂ (Fin n))
    (hψ₁ : H₀.toEuclideanLin ψ₁ - (E₀ : ℂ) • ψ₁ =
      -(V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀))
    (horth : inner ℂ ψ₀ ψ₁ = 0) :
    hylleraas H₀ V E₀ ψ₀ ψ₁ = (inner ℂ ψ₀ (V.toEuclideanLin ψ₁)).re := by
  sorry

end Coelestis.Correlation
