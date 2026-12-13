import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# EM-02 · DMET bath dimension bound (statement)

**Theory.** In density-matrix embedding theory (DMET), the orbitals of a system are split into a
fragment `A` and its environment `E`. For a mean-field (single-determinant) state, the environment
block `P_EE` of the one-particle density matrix `P` has eigenvalues in `[0, 1]`: eigenvalue `1` marks
fully occupied core orbitals, `0` empty virtual orbitals, and the eigenvalues strictly between `0` and
`1` mark the bath orbitals that are entangled with the fragment. The theorem: the number of bath
orbitals, counted with multiplicity, is at most the number of fragment orbitals `|A|`. Hence the
embedding problem (fragment plus bath) has at most `2|A|` orbitals.

**Setting.** Finite-dimensional. Orbitals are indexed by the finite type `A ⊕ E` (fragment first,
then environment; any bipartition of the orbitals can be written this way). Matrix entries are real
or complex (`𝕜` with `RCLike 𝕜`). `P` is an orthogonal projector: Hermitian (`P = Pᴴ`) and
idempotent (`P * P = P`), as for the closed-shell mean-field density matrix `P = γ / 2` (Hartree–Fock,
or the mean-field state of a lattice model). The environment block `P_EE` is
`P.submatrix Sum.inr Sum.inr`, Hermitian by `hP.submatrix Sum.inr`, and its eigenvalues are
`(hP.submatrix Sum.inr).eigenvalues : E → ℝ`, one per environment orbital (so counting indices counts
with multiplicity).

**Not covered here.** Correlated (non-idempotent) density matrices, for which the count of eigenvalues
outside `{0, 1}` is not bounded by `|A|`; open-shell (UHF) states, which follow by applying this to
each spin block; the facts that all eigenvalues of `P_EE` lie in `[0, 1]` and that the bound
`≤ |E|` holds (the latter is immediate, the count being over environment orbitals); the exact count
(it equals `rank P_EA`).

This file is a statement only: the proof is `sorry` and it is never part of the default build.
The proof lives in `Coelestis/Embedding/BathDimension.lean` under the same name, and
`lake comparator` checks that it proves exactly this statement. Catalogue id EM-02 (proposition
EM-02.1).
-/

namespace Coelestis.Embedding

open Matrix

/-- **DMET bath dimension bound.** Let `P` be a Hermitian idempotent one-particle density matrix
(an orthogonal projector) on fragment orbitals `A` and environment orbitals `E`. Then the number of
eigenvalues of the environment block `P_EE` that are neither `0` nor `1` — the number of bath
orbitals, counted with multiplicity — is at most the number of fragment orbitals `|A|`. -/
theorem bath_dimension_le_fragment {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    Nat.card {i : E // (hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
      (hP.submatrix Sum.inr).eigenvalues i ≠ 1} ≤ Fintype.card A := by
  sorry

end Coelestis.Embedding
