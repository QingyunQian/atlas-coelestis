import QM.ManyBody.QuasiFree

/-!
# MB-07 · Single determinant iff idempotent one-particle density matrix (statement)

**Theory (Löwdin 1955).** A normalized `N`-electron state is a single Slater determinant exactly
when its one-particle reduced density matrix `γ` is idempotent, `γ² = γ`. For a determinant of
orthonormal orbitals `φ₁, …, φ_N`, `γᵀ` is the orthogonal projector onto their span (so `γ² = γ` and
`rank γ = N`); conversely, if `γ² = γ`, the state is, up to a phase, a determinant of
orthonormal orbitals spanning the range of `γᵀ`.

**Setting.** Finite basis of `M` orthonormal spin orbitals (modes), second quantization as in the
vendored `lean_dft` library (catalogue entries MB-02, MB-03, MB-05, MB-06):

* the state space is the fermionic Fock space `QM.ManyBody.Fock M` (complex amplitudes on occupation
  patterns, i.e. antisymmetric wavefunctions of any particle number);
* an `N`-electron state is `QM.ManyBody.IsNState N Ψ`: `‖Ψ‖ = 1` and `N̂ Ψ = N Ψ`;
* an orbital is a coefficient vector `φ : Fin M → ℂ`; orthonormality is
  `star (Φ a) ⬝ᵥ Φ b = δ_ab`;
* the Slater determinant of orbitals `Φ 0, …, Φ (N-1)` is `QM.ManyBody.strV Φ`, the creation string
  `c†(φ₀) ⋯ c†(φ_{N-1}) |vac⟩` (overlaps of two such strings are determinants of orbital overlaps,
  `QM.ManyBody.strV_overlap`); `WithLp.toLp 2` views it as a vector of `Fock M`;
* the one-particle density matrix is `QM.ManyBody.rdm1 Ψ`, with entries `γ_ij = ⟨Ψ, c_i† c_j Ψ⟩`;
* `QM.ManyBody.orbProj Φ = Σ_a φ_a φ_a†` is the orthogonal projector onto the span of the orbitals.

**Index convention.** With `γ_ij = ⟨c_i† c_j⟩` (lean_dft's convention) one has
`γ_ij = Σ_a conj(φ_a(i)) φ_a(j)`, so the projector onto the occupied orbitals is the transpose `γᵀ`
(equal to the complex conjugate of `γ`). In the chemists' convention `γ(x, x') = Σ_a φ_a(x) φ_a*(x')`
this is `γ` itself. Idempotency and rank do not depend on the convention.

**Assumptions.** Finite-dimensional one-particle space; pure states; "up to a phase" means a factor
`c` with `‖c‖ = 1`.

**Not covered here.** Infinite-dimensional one-particle spaces, mixed states, the spin-adapted
(restricted) version, and first-quantized wavefunctions `Ψ(x₁, …, x_N)`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/ManyBody/SlaterIdempotent.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody

/-- **MB-07.1 (determinant ⇒ idempotent).** Let `Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1}) |vac⟩` be a Slater
determinant of `N` orthonormal orbitals times a phase `c`. Then `Ψ` is a normalized `N`-electron
state, the transpose of its one-particle density matrix is the projector `Σ_a φ_a φ_a†` onto the
occupied orbitals, `γ² = γ`, and `rank γ = N`. -/
theorem rdm1_idempotent_of_slater {M N : ℕ} {Ψ : Fock M} (Φ : Fin N → Fin M → ℂ)
    (hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0)
    (c : ℂ) (hPhase : ‖c‖ = 1) (hSlater : Ψ = c • WithLp.toLp 2 (strV Φ)) :
    IsNState N Ψ ∧ (rdm1 Ψ)ᵀ = orbProj Φ ∧ rdm1 Ψ * rdm1 Ψ = rdm1 Ψ ∧ (rdm1 Ψ).rank = N := by
  sorry

/-- **MB-07.2 (idempotent ⇒ determinant).** If a normalized `N`-electron state `Ψ` has an
idempotent one-particle density matrix, `γ² = γ`, then there are `N` orthonormal orbitals `φ_a`
spanning the occupied space (`γᵀ = Σ_a φ_a φ_a†`) and a phase `c` with
`Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1}) |vac⟩`: `Ψ` is a single Slater determinant. -/
theorem slater_of_rdm1_idempotent {M N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ) :
    ∃ Φ : Fin N → Fin M → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
      (rdm1 Ψ)ᵀ = orbProj Φ ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ = c • WithLp.toLp 2 (strV Φ) := by
  sorry

/-- **MB-07.3 (Löwdin's criterion).** A normalized `N`-electron state is, up to a phase, a single
Slater determinant of `N` orthonormal orbitals if and only if its one-particle density matrix is
idempotent. -/
theorem slater_iff_rdm1_idempotent {M N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ) :
    rdm1 Ψ * rdm1 Ψ = rdm1 Ψ ↔
      ∃ Φ : Fin N → Fin M → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ = c • WithLp.toLp 2 (strV Φ) := by
  sorry

end Coelestis.ManyBody
