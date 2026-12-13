import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# CR-02 · Size inconsistency of truncated CI (statement)

**Theory.** A method is *size-consistent* if, for two non-interacting subsystems `A` and `B`, the
energy of the combined system is `E(A + B) = E(A) + E(B)`. The exact (full CI) energy has this
property: the Hamiltonian of the pair is `H = H_A ⊗ 1 + 1 ⊗ H_B`, whose lowest eigenvalue is the sum
of the lowest eigenvalues. Truncated CI does not. CISD (all determinants up to double excitations
from a reference) is exact for a two-electron subsystem, but for the four-electron pair it lacks the
product of the two subsystem double excitations, a *quadruple* excitation, so the CISD energy of the
pair lies strictly above twice the CISD energy of one subsystem (Pople, Binkley and Seeger 1976,
who made size consistency a requirement for a model chemistry).

**Setting.** Finite matrices over `ℂ`, in the same form as CR-01 (`Correlation.FullCI`): a CI method
is the lowest eigenvalue `⨅ i, h.eigenvalues i` of a Hermitian CI matrix (`h` a proof of Hermiticity),
and a truncated CI is a principal submatrix of the full CI matrix on a set of configurations, as in
CR-01's `truncated_ci_ge_fci`.

* **Non-interacting subsystems.** If `A` (configurations `ι`) and `B` (configurations `κ`) are the CI
  matrices of the subsystems, the CI matrix of the pair in the product configurations `|i⟩_A |k⟩_B`
  is the Kronecker sum `kronSum A B = A ⊗ 1 + 1 ⊗ B`. (For a pair of molecules on disjoint sets of
  spin-orbitals, the determinant `|i⟩_A |k⟩_B` is the product determinant and the matrix elements of
  `H_A + H_B` between them are exactly those of `kronSum`; this second-quantized identification is
  *not* formalized here, see below.)
* **Truncation by excitation rank.** Each configuration carries an excitation rank `r` relative to
  the reference (the number of electrons moved out of the reference determinant); `rankLE r n` is
  the set of configurations with `r ≤ n` and `truncCI M r n` the CI matrix restricted to it. CISD is
  `n = 2`. In the pair, the rank of `|i⟩_A |k⟩_B` is the sum of the subsystem ranks.
* **The model subsystem** (minimal-basis H₂ at any geometry, or any two-electron two-orbital
  closed-shell system restricted to its two `¹Σ_g⁺`-type configurations): `pairCI g Δ` on the
  reference `|0⟩ = |σ²⟩` (excitation rank 0, energy shifted to `0`) and the double excitation
  `|1⟩ = |σ*²⟩` (rank 2, energy `Δ`), coupled by `g` (the exchange integral `K_{σσ*}` for H₂).
  In minimal-basis H₂ the singly excited and open-shell determinants have a different spatial or
  spin symmetry and do not couple, so the 2 × 2 matrix is the full CI = CISD matrix of the
  subsystem's ground-state symmetry block. Likewise in the dimer, `H_A ⊗ 1 + 1 ⊗ H_B` preserves the
  local symmetry of each subsystem, so the ground state lies in the block spanned by
  `|00⟩, |10⟩, |01⟩, |11⟩`; its CISD space is `{|00⟩, |10⟩, |01⟩}` (reference, double excitation on
  `A`, double excitation on `B`), and `|11⟩`, of rank 4, is excluded.

**Results.** Exact (FCI) energies are additive for any pair of Hermitian subsystems (CR-02.2). For
the model with `g ≠ 0` and any real `Δ` (the physical case is `Δ > 0`):
`E_CISD(A) = E_FCI(A) = (Δ - √(Δ² + 4g²))/2`, `E_FCI(A + A) = Δ - √(Δ² + 4g²) = 2 E_CISD(A)`, but
`E_CISD(A + A) = (Δ - √(Δ² + 8g²))/2`, which is strictly higher (CR-02.11).

**Not covered here.** The second-quantized derivation of the Kronecker-sum form from a Fock-space
Hamiltonian `H_A + H_B` on disjoint mode sets (the fermionic Fock space of `K_A + K_B` modes as a
tensor product, with its sign conventions), and the derivation of the 2 × 2 model from molecular
integrals: the matrix model stands for them. Not covered either: general (non-model) subsystems
for the negative result, other truncations (CISDT, …), and the size-extensivity scaling for `M`
copies (CID correlation energy `~ √M` instead of `~ M`). Size consistency of coupled-cluster or
perturbation theory is a different entry.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Correlation/SizeConsistency.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.Correlation

open Matrix
open scoped Kronecker

/-- The CI matrix of two **non-interacting subsystems** `A` and `B` in the product basis
`|i⟩_A |k⟩_B`: the Kronecker sum `H_A ⊗ 1 + 1 ⊗ H_B`. -/
def kronSum {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B

/-- The configurations of excitation rank at most `n`, for an excitation-rank function `r`. -/
def rankLE {ι : Type} [Fintype ι] (r : ι → ℕ) (n : ℕ) : Finset ι :=
  Finset.univ.filter fun i => r i ≤ n

/-- The **truncated CI matrix**: the CI matrix restricted to the configurations of excitation rank
`≤ n` (as in CR-01's `truncated_ci_ge_fci`, a principal submatrix of the full CI matrix). -/
def truncCI {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (r : ι → ℕ) (n : ℕ) :
    Matrix (rankLE r n) (rankLE r n) ℂ :=
  M.submatrix (↑) (↑)

/-- The two-configuration CI matrix of one two-electron subsystem (minimal-basis H₂-like): the
reference determinant `|0⟩ = |σ²⟩` (energy `0`) and the doubly excited determinant `|1⟩ = |σ*²⟩`
(energy `Δ`), coupled by the exchange-type integral `g`. -/
noncomputable def pairCI (g Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (g : ℂ); (g : ℂ), (Δ : ℂ)]

/-- Excitation rank of the two configurations of a subsystem: `0` for the reference, `2` for the
double excitation. -/
def pairRank : Fin 2 → ℕ := ![0, 2]

/-- Excitation rank of a dimer configuration `|i⟩_A |k⟩_B`: the sum of the subsystem ranks. -/
def dimerRank : Fin 2 × Fin 2 → ℕ := fun p => pairRank p.1 + pairRank p.2

/-! ### 1. Exact (FCI) energies of non-interacting subsystems are additive -/

/-- **CR-02.1 (the pair Hamiltonian is Hermitian).** The Kronecker sum of Hermitian matrices is
Hermitian. -/
theorem kronSum_isHermitian {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kronSum A B).IsHermitian := by
  sorry

/-- **CR-02.2 (FCI is size-consistent).** For Hermitian CI matrices `A`, `B` of two non-interacting
subsystems (each with at least one configuration), the lowest eigenvalue of `A ⊗ 1 + 1 ⊗ B` is the
sum of the lowest eigenvalues: `E(A + B) = E(A) + E(B)`. -/
theorem kronSum_lowest_eigenvalue {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (kronSum A B).IsHermitian) :
    (⨅ i, hAB.eigenvalues i) = (⨅ i, hA.eigenvalues i) + ⨅ k, hB.eigenvalues k := by
  sorry

/-! ### 2. Truncation by excitation rank -/

/-- **CR-02.3 (truncated CI matrices are Hermitian).** -/
theorem truncCI_isHermitian {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (r : ι → ℕ) (n : ℕ) : (truncCI M r n).IsHermitian := by
  sorry

/-- **CR-02.4 (no truncation, no error).** If every configuration has excitation rank `≤ n`, the
truncated CI energy equals the full CI energy. -/
theorem truncCI_eq_fci_of_rank_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℂ} {r : ι → ℕ} {n : ℕ}
    (hM : M.IsHermitian) (hT : (truncCI M r n).IsHermitian) (hfull : ∀ i, r i ≤ n) :
    (⨅ i, hT.eigenvalues i) = ⨅ i, hM.eigenvalues i := by
  sorry

/-! ### 3. The two-level subsystem and its non-interacting dimer -/

/-- **CR-02.5 (the model subsystem is Hermitian).** -/
theorem pairCI_isHermitian (g Δ : ℝ) : (pairCI g Δ).IsHermitian := by
  sorry

/-- **CR-02.6 (FCI energy of one subsystem).** For `g ≠ 0`, the ground-state energy of the
two-configuration subsystem is `(Δ - √(Δ² + 4g²))/2`. -/
theorem pair_fci_energy (g Δ : ℝ) (hg : g ≠ 0) (h : (pairCI g Δ).IsHermitian) :
    (⨅ i, h.eigenvalues i) = (Δ - Real.sqrt (Δ ^ 2 + 4 * g ^ 2)) / 2 := by
  sorry

/-- **CR-02.7 (CISD is exact for a two-electron subsystem).** Both configurations have excitation
rank `≤ 2`, so CISD of one subsystem is its full CI. -/
theorem pair_cisd_eq_fci (g Δ : ℝ) (hT : (truncCI (pairCI g Δ) pairRank 2).IsHermitian)
    (h : (pairCI g Δ).IsHermitian) :
    (⨅ i, hT.eigenvalues i) = ⨅ i, h.eigenvalues i := by
  sorry

/-- **CR-02.8 (FCI energy of the dimer).** For `g ≠ 0`, the exact energy of two non-interacting
copies is `Δ - √(Δ² + 4g²)`, twice the subsystem energy. -/
theorem dimer_fci_energy (g Δ : ℝ) (hg : g ≠ 0)
    (h : (kronSum (pairCI g Δ) (pairCI g Δ)).IsHermitian) :
    (⨅ i, h.eigenvalues i) = Δ - Real.sqrt (Δ ^ 2 + 4 * g ^ 2) := by
  sorry

/-- **CR-02.9 (the dimer CISD space).** The configurations of the dimer with excitation rank `≤ 2` are
the reference `|00⟩` and the two local double excitations `|10⟩`, `|01⟩`; the simultaneous double
excitation `|11⟩` is a quadruple excitation and is left out. -/
theorem dimer_cisd_space :
    rankLE dimerRank 2 = {(0, 0), (1, 0), (0, 1)} ∧ dimerRank (1, 1) = 4 := by
  sorry

/-- **CR-02.10 (CISD energy of the dimer).** For `g ≠ 0`, the lowest eigenvalue of the dimer CISD
matrix `[[0, g, g], [g, Δ, 0], [g, 0, Δ]]` is `(Δ - √(Δ² + 8g²))/2`. -/
theorem dimer_cisd_energy (g Δ : ℝ) (hg : g ≠ 0)
    (h : (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2).IsHermitian) :
    (⨅ i, h.eigenvalues i) = (Δ - Real.sqrt (Δ ^ 2 + 8 * g ^ 2)) / 2 := by
  sorry

/-- **CR-02.11 (CISD is not size-consistent).** For two identical non-interacting two-electron
subsystems coupled internally by `g ≠ 0` (any real `Δ`): CISD is exact for one subsystem, the exact
dimer energy is the sum of the subsystem energies, but the CISD energy of the dimer is strictly
above the sum of the subsystem CISD energies, `E_CISD(A) + E_CISD(A) < E_CISD(A + A)`. -/
theorem cisd_not_size_consistent (g Δ : ℝ) (hg : g ≠ 0)
    (hMon : (truncCI (pairCI g Δ) pairRank 2).IsHermitian)
    (hMonFCI : (pairCI g Δ).IsHermitian)
    (hDimFCI : (kronSum (pairCI g Δ) (pairCI g Δ)).IsHermitian)
    (hDim : (truncCI (kronSum (pairCI g Δ) (pairCI g Δ)) dimerRank 2).IsHermitian) :
    (⨅ i, hMon.eigenvalues i) = (⨅ i, hMonFCI.eigenvalues i) ∧
      (⨅ i, hDimFCI.eigenvalues i) = (⨅ i, hMonFCI.eigenvalues i) + (⨅ i, hMonFCI.eigenvalues i) ∧
      (⨅ i, hMon.eigenvalues i) + (⨅ i, hMon.eigenvalues i) < ⨅ i, hDim.eigenvalues i := by
  sorry

end Coelestis.Correlation
