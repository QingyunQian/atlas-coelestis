import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import QM.ManyBody.QuasiFree

/-!
# EM-01 · Schmidt bath from a mean-field one-particle density matrix (statement)

**Theory (Knizia & Chan 2012, density-matrix embedding theory).** Split the orbitals of a system
into a fragment `A` and its environment `E`, and let `P` be the one-particle density matrix of a
mean-field (single-determinant) state, an orthogonal projector onto the occupied orbitals. Diagonalize
the environment block `P_EE`. Its eigenvalues lie in `[0, 1]` and sort the environment orbitals into
three kinds:

* **core** orbitals (eigenvalue `1`): fully occupied and disentangled from the fragment
  (`P` acts on them as the identity and they are orthogonal to the embedding space);
* **virtual** environment orbitals (eigenvalue `0`): empty and disentangled (`P` annihilates them);
* **bath** orbitals (eigenvalue strictly between `0` and `1`): the environment orbitals entangled
  with the fragment.

The *embedding space* is spanned by the fragment orbitals and the bath orbitals. It is invariant
under `P` and has dimension at most `2|A|` (at most `|A|` bath orbitals, EM-02). The occupied space
splits orthogonally into its part inside the embedding space and the core, so the Slater determinant
factorizes as (a determinant of orbitals of the embedding space) ∧ (the core determinant), and the
embedding part carries `N − #core` electrons. This embedding–core factorization is related to the
fragment–environment Schmidt decomposition (MB-11), but does not explicitly give its coefficients
or Schmidt states.

**Setting.**

* Matrix level (EM-01.1 to EM-01.5): orbitals indexed by `A ⊕ E` (fragment first), real or complex
  coefficients (`RCLike 𝕜`), `P` Hermitian and idempotent (`P = Pᴴ`, `P * P = P`), as for the
  closed-shell mean-field density matrix `P = γ / 2`. Vectors are coefficient vectors
  `A ⊕ E → 𝕜`. The environment block is `P.submatrix Sum.inr Sum.inr`; its eigenvalues `ev i` and
  orthonormal eigenvectors `u i` (one per environment orbital, so counts are with multiplicity) are
  Mathlib's `(hP.submatrix Sum.inr).eigenvalues` and `.eigenvectorBasis`. An environment eigenvector
  `u i` is placed in the full orbital space as `Sum.elim 0 (u i)` (zero on the fragment). The
  fragment orbitals are the unit vectors `Pi.single (Sum.inl a) 1`. The embedding space `S` is the
  span of the fragment orbitals and the bath eigenvectors (`ev i ≠ 0 ∧ ev i ≠ 1`, which by EM-01.1
  is `0 < ev i < 1`).
* State level (EM-01.6): the fermionic Fock space of `M` spin orbitals of the vendored `lean_dft`
  library, as in MB-07. A normalized `N`-electron state `Ψ` (`QM.ManyBody.IsNState N Ψ`) with
  idempotent one-particle density matrix `γ = QM.ManyBody.rdm1 Ψ` (a single determinant by MB-07).
  The modes `Fin M` are identified with `A ⊕ E` by an equivalence `e`, and `P` is the projector onto
  the occupied orbitals in that ordering, `P = (γᵀ)` reindexed (lean_dft's convention
  `γ_ij = ⟨c_i† c_j⟩` makes the projector the transpose of `γ`, see MB-07). A determinant of orbitals
  `χ₀, …, χ_{n-1}` is the creation string `QM.ManyBody.strV χ = c†(χ₀) ⋯ c†(χ_{n-1}) |vac⟩`; for a
  concatenation `Fin.append χ ξ` this is `c†(χ₀) ⋯ c†(χ_{n-1})` applied to the determinant of `ξ`,
  i.e. the antisymmetrized product (wedge) of the two determinants.

**Not covered here.** Correlated states with non-idempotent density matrices and their many-body Schmidt baths; open-shell (UHF) states, which follow by applying this to each spin block; the
exact bath count `rank P_EA` and the statement that every bath orbital is matched with a fragment
orbital (the singular-value pairing); the embedding Hamiltonian (EM-04) and DMET's exactness for
non-interacting systems (EM-03); infinite-dimensional or continuum orbitals; uniqueness of the bath
orbitals (only the bath *space* is canonical; within a degenerate eigenvalue any orthonormal
eigenbasis serves).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Embedding/SchmidtBath.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EM-01 (propositions
EM-01.1 to EM-01.6).
-/

namespace Coelestis.Embedding

open Matrix QM.ManyBody

/-- **EM-01.1 (occupations of environment orbitals).** For a Hermitian idempotent density matrix `P`
on fragment `A` and environment `E`, every eigenvalue of the environment block `P_EE` lies in
`[0, 1]`. -/
theorem env_eigenvalue_mem_Icc {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (i : E) :
    0 ≤ (hP.submatrix Sum.inr).eigenvalues i ∧ (hP.submatrix Sum.inr).eigenvalues i ≤ 1 := by
  sorry

/-- **EM-01.2 (core orbitals are occupied and disentangled).** An eigenvector `u` of the environment
block `P_EE` with eigenvalue `1`, placed in the full orbital space, is fully occupied (`P u = u`) and
orthogonal to the embedding space spanned by the fragment orbitals and the bath orbitals. -/
theorem core_orbital_occupied {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    ∀ i, ev i = 1 → P *ᵥ u i = u i ∧ ∀ v ∈ S, star (u i) ⬝ᵥ v = 0 := by
  sorry

/-- **EM-01.3 (virtual environment orbitals are empty and disentangled).** An eigenvector `u` of the
environment block `P_EE` with eigenvalue `0`, placed in the full orbital space, is empty (`P u = 0`)
and orthogonal to the embedding space. -/
theorem virtual_orbital_empty {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    ∀ i, ev i = 0 → P *ᵥ u i = 0 ∧ ∀ v ∈ S, star (u i) ⬝ᵥ v = 0 := by
  sorry

/-- **EM-01.4 (the embedding space is closed under `P` and has at most `2|A|` orbitals).** The span
`S` of the fragment orbitals and the bath orbitals is invariant under the density matrix `P`, and
`dim S ≤ 2|A|`. -/
theorem embedding_space_invariant {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    (∀ v ∈ S, P *ᵥ v ∈ S) ∧ Module.finrank 𝕜 S ≤ 2 * Fintype.card A := by
  sorry

/-- **EM-01.5 (the occupied space splits into an embedding part and the core).** Let
`Q = Σ_{core i} u_i u_i†` be the projector onto the core orbitals. Then `P = (P - Q) + Q`, where
`P - Q` is again an orthogonal projector (Hermitian and idempotent), orthogonal to `Q`, with range
inside the embedding space `S`, and its trace (the number of electrons in the embedding space) is
`tr P - #core`. -/
theorem occupied_space_split {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → 𝕜))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    (P - Q).IsHermitian ∧ (P - Q) * (P - Q) = P - Q ∧ Q * Q = Q ∧ (P - Q) * Q = 0 ∧
      (∀ v, (P - Q) *ᵥ v ∈ S) ∧
      (P - Q).trace = P.trace - (Fintype.card {i : E // ev i = 1} : 𝕜) := by
  sorry

/-- **EM-01.6 (the determinant factorizes into an embedding determinant and a core
determinant).** Let `Ψ` be a normalized `N`-electron state of `M` spin orbitals whose one-particle
density matrix is idempotent (a single determinant, MB-07), and identify the modes with fragment and
environment orbitals by `e : A ⊕ E ≃ Fin M`, so that `P = γᵀ` in this ordering. Then, up to a phase
`c`, `Ψ` is the determinant of `nE + nC = N` orthonormal orbitals: `nE` orbitals of the embedding
space `S` (occupied, `P χ = χ`, with `nE ≤ 2|A|`), followed by the `nC` core orbitals (all
environment eigenvectors with eigenvalue `1`, in some order `σ`). That is,
`Ψ = c · c†(χ₀) ⋯ c†(χ_{nE-1}) · |core determinant⟩`, with `N − nC` electrons in the embedding
space. -/
theorem slater_factorizes_embedding_core {M N : ℕ} {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (e : A ⊕ E ≃ Fin M) {Ψ : Fock M} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ) (P : Matrix (A ⊕ E) (A ⊕ E) ℂ) (hP : P.IsHermitian)
    (hγ : (rdm1 Ψ)ᵀ.submatrix e e = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → ℂ := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let S : Submodule ℂ (A ⊕ E → ℂ) := Submodule.span ℂ (Set.range (Sum.elim
      (fun a : A => (Pi.single (Sum.inl a) 1 : A ⊕ E → ℂ))
      (fun i : {i : E // ev i ≠ 0 ∧ ev i ≠ 1} => u i)))
    ∃ (nE nC : ℕ) (hN : nE + nC = N) (σ : Fin nC ≃ {i : E // ev i = 1})
      (χ : Fin nE → A ⊕ E → ℂ) (c : ℂ),
      (∀ a b, star (χ a) ⬝ᵥ χ b = if a = b then 1 else 0) ∧ (∀ a, χ a ∈ S) ∧
      (∀ a, P *ᵥ χ a = χ a) ∧ nE ≤ 2 * Fintype.card A ∧ ‖c‖ = 1 ∧
      Ψ = c • WithLp.toLp 2 (strV (Fin.append (fun a => χ a ∘ e.symm)
        (fun k => u (σ k) ∘ e.symm) ∘ Fin.cast hN.symm)) := by
  sorry

end Coelestis.Embedding
