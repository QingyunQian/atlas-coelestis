import Mathlib.Analysis.Matrix.Spectrum

/-!
# QM-02 · Rayleigh–Ritz variational principle (statement)

**Theory.** The energy of any trial state is an upper bound on the ground-state energy, and the bound
is reached by a ground state.

**Setting.** Finite-dimensional: states are nonzero vectors of `ℂⁿ` with the Euclidean inner product
(`EuclideanSpace ℂ (Fin n)`, `n ≥ 1`), the Hamiltonian is a Hermitian matrix `H`, and its action is
`H.toEuclideanLin`. The ground-state energy is the least eigenvalue `⨅ i, hH.eigenvalues i`.
The energy of `ψ` is the Rayleigh quotient `Re ⟨ψ, H ψ⟩ / ‖ψ‖²`.

**Not covered here.** Unbounded Hamiltonians on infinite-dimensional spaces (separate entry), and the
excited-state (Hylleraas–Undheim–MacDonald) bounds, catalogued as QM-03.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumFoundations/Variational.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.QuantumFoundations

/-- **Rayleigh–Ritz, upper bound.** Every nonzero trial state has energy at least the least
eigenvalue of `H`. -/
theorem rayleigh_ritz {n : ℕ} [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    (⨅ i, hH.eigenvalues i) ≤ (inner ℂ ψ (H.toEuclideanLin ψ)).re / ‖ψ‖ ^ 2 := by
  sorry

/-- **Rayleigh–Ritz, the bound is attained.** Some normalized state has energy equal to the least
eigenvalue, so the ground-state energy is the minimum of the energy over all trial states. -/
theorem rayleigh_ritz_attained {n : ℕ} [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 ∧
      (inner ℂ ψ (H.toEuclideanLin ψ)).re = ⨅ i, hH.eigenvalues i := by
  sorry

end Coelestis.QuantumFoundations
