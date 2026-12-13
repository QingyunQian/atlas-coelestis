import QM.ManyBody.QuasiFree
import QM.ManyBody.Lattice.Hubbard

/-!
# CR-01 · Full configuration interaction is exact in a finite basis (statement)

**Theory.** In a finite one-particle basis of `K` orthonormal spin-orbitals, the `N`-electron
Slater determinants built from those orbitals (one for each choice of `N` occupied orbitals) form
an orthonormal basis of the whole `N`-electron space, which therefore has dimension `C(K, N)`.
Hence diagonalizing the Hamiltonian in the determinant basis (full CI) loses nothing: the lowest
eigenvalue of the FCI matrix is the exact ground-state energy in that basis (the minimum of
`⟨Ψ|H|Ψ⟩` over all normalized `N`-electron states), the FCI eigenvector, expanded in determinants,
is an exact eigenstate, and the FCI matrix has exactly the spectrum (with multiplicities) of the
Hamiltonian on the `N`-electron space. Any truncated CI (a subset of the determinants) gives an
upper bound to the FCI energy. (Helgaker, Jørgensen, Olsen, *Molecular Electronic-Structure
Theory*, 2000, ch. 11.)

**Setting.** Second quantization as in the vendored `lean_dft` library (catalogue entries MB-01,
MB-03, MB-07):

* `QM.ManyBody.Fock K`: the fermionic Fock space of `K` modes (spin-orbitals), complex amplitudes
  on occupation patterns `s : Finset (Fin K)`;
* `QM.ManyBody.numSector K N`: the `N`-electron space, the eigenspace `N̂ Ψ = N Ψ` of the total
  number operator;
* the `K` orthonormal spin-orbitals are the columns `φ_p = u_{·p}` of a unitary `K × K` matrix `u`
  (orbital coefficients in the reference modes; `u = 1` gives the modes themselves);
* `QM.ManyBody.slaterState u s`: the Slater determinant `c†(φ_{s₁}) ⋯ c†(φ_{s_N}) |vac⟩` occupying the
  orbitals `φ_p, p ∈ s` (in increasing order of `p`); determinants are indexed by
  `QM.ManyBody.Conf K N = {s // s.card = N}`;
* the Hamiltonian is an operator `H` on Fock space (a matrix `QM.ManyBody.FockOp K`, acting as
  `QM.ManyBody.toFockCLM H`). Hermiticity enters through `hCI : (fciMatrix N u H).IsHermitian`, which
  `fciMatrix_isHermitian` supplies for Hermitian `H`; it is taken as the hypothesis because the
  eigenvalues `hCI.eigenvalues` are defined from it, so the theorems also cover any `H` whose FCI
  matrix happens to be Hermitian. For the ground-state energy nothing more is needed (`H` is seen
  only through `⟨Ψ|H|Ψ⟩` on `N`-electron states); statements about eigenvectors and the spectrum
  assume that `H` maps the `N`-electron space into itself (`hMaps`), which holds when `H` conserves
  electron number (`numSector_invariant`);
* `fciMatrix N u H` is the FCI matrix `⟨D_S|H|D_T⟩` over all `N`-electron determinants; its lowest
  eigenvalue (the FCI energy) is `⨅ i, hCI.eigenvalues i` for a proof `hCI` of Hermiticity.

**Not covered here.** The basis-set limit `K → ∞` (FCI is exact only within the chosen basis),
spin adaptation (CR-12), first-quantized wavefunctions `Ψ(x₁, …, x_N)` (the equivalence with
the Fock-space sector is not formalized here), and non-orthonormal orbitals.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Correlation/FullCI.lean` under the same names, and `lake comparator`
checks that they prove exactly these statements.
-/

namespace Coelestis.Correlation

open Matrix QM.ManyBody

/-- The **FCI matrix** `⟨D_S|H|D_T⟩` of the Hamiltonian `H` between all `N`-electron Slater
determinants `D_S = slaterState u S` built from the orbitals (columns) of `u`. -/
noncomputable def fciMatrix (N : ℕ) {K : ℕ} (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (Conf K N) (Conf K N) ℂ :=
  Matrix.of fun S T => inner ℂ (slaterState u S.1) (toFockCLM H (slaterState u T.1))

/-! ### 1. The determinants are an orthonormal basis of the `N`-electron space -/

/-- **CR-01.1 (determinants are `N`-electron states).** Every Slater determinant of `N` of the
orbitals lies in the `N`-electron space. -/
theorem slaterState_mem_numSector {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) (S : Conf K N) :
    slaterState u S.1 ∈ numSector K N := by
  sorry

/-- **CR-01.2 (orthonormality).** The `N`-electron Slater determinants built from `K` orthonormal
spin-orbitals are orthonormal: `⟨D_S|D_T⟩ = δ_ST`. -/
theorem slaterState_orthonormal {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) :
    Orthonormal ℂ (fun S : Conf K N => slaterState u S.1) := by
  sorry

/-- **CR-01.3 (completeness).** The `N`-electron Slater determinants span the whole `N`-electron
space: every `N`-electron state is a linear combination of determinants. -/
theorem span_slaterState {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) :
    Submodule.span ℂ (Set.range fun S : Conf K N => slaterState u S.1) = numSector K N := by
  sorry

/-- **CR-01.4 (dimension of the FCI space).** The `N`-electron space of `K` spin-orbitals has
dimension `C(K, N)`, the number of determinants. -/
theorem finrank_numSector (K N : ℕ) :
    Module.finrank ℂ (numSector K N) = K.choose N := by
  sorry

/-! ### 2. FCI is exact -/

/-- **CR-01.5 (the FCI matrix is Hermitian).** -/
theorem fciMatrix_isHermitian {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hHerm : H.IsHermitian) : (fciMatrix N u H).IsHermitian := by
  sorry

/-- **CR-01.6 (FCI energy = exact ground-state energy).** For `N ≤ K` (so that there is at least
one determinant), the lowest eigenvalue of the FCI matrix (`hCI` is any proof that it is Hermitian,
e.g. `fciMatrix_isHermitian` for Hermitian `H`) is the minimum of the real part `Re ⟨Ψ|H|Ψ⟩` over all
normalized `N`-electron states `Ψ`: it is attained by some normalized `N`-electron state and is a
lower bound for every one. -/
theorem fci_energy_isLeast {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) (hNK : N ≤ K)
    (hCI : (fciMatrix N u H).IsHermitian) :
    IsLeast {E : ℝ | ∃ Ψ ∈ numSector K N, ‖Ψ‖ = 1 ∧ (inner ℂ Ψ (toFockCLM H Ψ)).re = E}
      (⨅ i, hCI.eigenvalues i) := by
  sorry

/-- **CR-01.7 (FCI eigenvectors are exact eigenstates).** If `H` maps the `N`-electron space into
itself, a coefficient vector `c` solves the FCI eigenvalue problem `𝐇 c = E c` exactly when the
CI wavefunction `Ψ = Σ_S c_S D_S` solves the Schrödinger equation `H Ψ = E Ψ`. -/
theorem fci_eigenvector_iff {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N)
    (c : Conf K N → ℂ) (E : ℂ) :
    fciMatrix N u H *ᵥ c = E • c ↔
      toFockCLM H (∑ S, c S • slaterState u S.1) = E • ∑ S, c S • slaterState u S.1 := by
  sorry

/-- **CR-01.8 (the FCI ground state is the exact ground state).** If `H` maps the `N`-electron space
into itself and `c ≠ 0` is an eigenvector of the FCI matrix for its lowest eigenvalue `E_FCI`, then
`Ψ = Σ_S c_S D_S` is a nonzero `N`-electron state with `H Ψ = E_FCI Ψ`, and no nonzero `N`-electron
state has a lower energy (Rayleigh quotient). -/
theorem fci_ground_state {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N)
    (hCI : (fciMatrix N u H).IsHermitian) (c : Conf K N → ℂ) (hc : c ≠ 0)
    (hEig : fciMatrix N u H *ᵥ c = ((⨅ i, hCI.eigenvalues i : ℝ) : ℂ) • c) :
    (∑ S, c S • slaterState u S.1) ∈ numSector K N ∧ (∑ S, c S • slaterState u S.1) ≠ 0 ∧
      toFockCLM H (∑ S, c S • slaterState u S.1) =
        ((⨅ i, hCI.eigenvalues i : ℝ) : ℂ) • ∑ S, c S • slaterState u S.1 ∧
      ∀ Φ ∈ numSector K N, Φ ≠ 0 →
        (⨅ i, hCI.eigenvalues i) ≤ (inner ℂ Φ (toFockCLM H Φ)).re / ‖Φ‖ ^ 2 := by
  sorry

/-- **CR-01.9 (a number-conserving Hamiltonian acts on the `N`-electron space).** If `H` commutes
with the total number operator `N̂`, it maps the `N`-electron space into itself. -/
theorem numSector_invariant {K N : ℕ} {H : FockOp K} (hNum : Commute H numTot) :
    ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N := by
  sorry

/-- **CR-01.10 (same spectrum).** If `H` maps the `N`-electron space into itself, the FCI matrix and
`H` restricted to the `N`-electron space have the same characteristic polynomial, hence the same
eigenvalues with the same multiplicities. -/
theorem fci_charpoly {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N) :
    (fciMatrix N u H).charpoly = ((toFockCLM H).toLinearMap.restrict hMaps).charpoly := by
  sorry

/-- **CR-01.11 (same spectrum, as sets).** Under the same hypothesis the spectrum of the FCI matrix
equals the spectrum of `H` on the `N`-electron space. -/
theorem fci_spectrum {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (hMaps : ∀ Ψ ∈ numSector K N, toFockCLM H Ψ ∈ numSector K N) :
    spectrum ℂ (fciMatrix N u H) = spectrum ℂ ((toFockCLM H).toLinearMap.restrict hMaps) := by
  sorry

/-! ### 3. Truncated CI is variational -/

/-- **CR-01.12 (truncated CI is an upper bound).** Restricting the CI expansion to a nonempty subset
`P` of the determinants (CIS, CISD, CAS-CI, …) gives a lowest eigenvalue that is at least the FCI
energy. This is a statement about the CI matrices alone: no property of `H` beyond the Hermiticity
of the FCI matrix is needed. -/
theorem truncated_ci_ge_fci {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} {H : FockOp K}
    (hCI : (fciMatrix N u H).IsHermitian) (P : Finset (Conf K N)) [Nonempty P]
    (hTrunc : ((fciMatrix N u H).submatrix ((↑) : P → Conf K N) (↑)).IsHermitian) :
    (⨅ i, hCI.eigenvalues i) ≤ ⨅ i, hTrunc.eigenvalues i := by
  sorry

end Coelestis.Correlation
