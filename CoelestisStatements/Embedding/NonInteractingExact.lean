import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import QM.ManyBody.QuasiFree
import QM.ManyBody.OneBody

/-!
# EM-03 · DMET is exact for non-interacting systems (statement)

**Theory (Knizia & Chan 2012).** Let `h` be a one-body Hamiltonian (orbital matrix) on fragment
orbitals `A` and environment orbitals `E`, and let `P` be the one-particle density matrix of its
`N`-electron ground-state determinant: the orthogonal projector onto the `N` lowest orbitals of
`h`, with a gap between the occupied and the empty orbital energies. Build the DMET bath and core
from `P` as in EM-01: the embedding (impurity) space `S` is spanned by the fragment orbitals and
the bath orbitals, `Q` is the projector onto the core orbitals, and `Π_S` (`PS` below) is the
orthogonal projector onto `S`. The embedding Hamiltonian is the projected one-body operator
`h_emb = Π_S h Π_S`, filled with `n_emb = tr P − #core` electrons. Then the embedding problem is
exact: its ground state is the impurity determinant, its one-particle density matrix is `P − Q`,
adding back the core gives `P`, and in particular the fragment block of the embedded density
matrix is the exact fragment block `P_AA`.

The mechanism: `Π_S` commutes with `P` and `Π_S P = P − Q` (EM-01), so `h_emb`, which inherits the
commutation of `h` with `P`, is block diagonal between the occupied part `ran (P − Q)` and the
empty part of `S`. Its occupied block lies at or below the Fermi level `μ` and its empty block
strictly above, so the gap selects `P − Q` as the unique ground state.

**Setting and hypotheses.**

* Orbitals `A ⊕ E` (fragment first), real or complex coefficients (`RCLike 𝕜`; the Fock-space
  statement is over `ℂ`). `P` Hermitian and idempotent; `ev`, `u`, `S`, `Q` exactly as in EM-01
  (`CoelestisStatements/Embedding/SchmidtBath.lean`). `PS = Σ_s s s†`, the sum running over the
  orthonormal spanning family of `S` (fragment unit vectors and bath eigenvectors).
* `h` Hermitian with `h * P = P * h` (`P` is a spectral projector of `h`).
* Gap at a Fermi level `μ : ℝ`: every occupied orbital (`P v = v`) has
  `Re ⟨v, h v⟩ ≤ μ ⟨v, v⟩` and every nonzero empty orbital (`P w = 0`) has
  `μ ⟨w, w⟩ < Re ⟨w, h w⟩`. Together with the commutation this says that `P` projects onto the
  eigenvectors of `h` with eigenvalue `≤ μ` and all other eigenvalues are `> μ`: the aufbau
  determinant with a strict HOMO–LUMO gap, i.e. a nondegenerate non-interacting ground state.
  EM-03.1 checks that these hypotheses make `P` the unique ground-state 1-RDM of `h`.
* Ground state of a one-body problem: the energy of any (pure or ensemble) state is `tr(h γ)` in
  terms of its one-particle density matrix, and the 1-RDMs of `n`-electron states are exactly the
  Hermitian `γ` with `0 ≤ γ ≤ 1`, `tr γ = n` (we use only the easy direction, true for every state:
  `γ` and `1 − γ` positive semidefinite). The matrix statements therefore minimize `Re tr(h R)`
  over `0 ≤ R ≤ 1` with fixed trace, which covers determinants, correlated pure states and
  ensembles at once. For the embedding problem `R` is moreover supported on `S` (`PS * R = R`),
  i.e. all electrons are in embedding orbitals.
* Fock space (EM-03.6): `lean_dft`'s fermionic Fock space as in EM-01.6; modes identified with
  `A ⊕ E` by `e`; a state's density matrix in this ordering is `(rdm1 Φ)ᵀ.submatrix e e`; the
  embedding Hamiltonian is the second-quantized one-body operator `Σ_ij (h_emb)_ij c_i† c_j`
  (`QM.ManyBody.oneBody`), and the energy is `Re ⟨Φ, Ĥ_emb Φ⟩`.

**Not covered here.** Interacting Hamiltonians (where the embedded 1-RDM differs from the mean-field
one and must be matched by the self-consistency of EM-05); the degenerate (gapless) case, where the
uniqueness of the embedded ground state is not guaranteed; the interacting-bath embedding Hamiltonian of EM-04 (with a
two-body term and the core's mean field): here the core enters only as a constant energy
`tr(h Q)`; continuum or infinite systems; any error bound for interacting cases. The embedded
problem is posed inside the full Fock space (states whose 1-RDM lives on `S`) rather than on a
separately built Fock space of the embedding orbitals.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Embedding/NonInteractingExact.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EM-03
(propositions EM-03.1 to EM-03.6).
-/

namespace Coelestis.Embedding

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- **EM-03.1 (the gap hypothesis makes `P` the non-interacting ground state).** If the Hermitian
idempotent `P` commutes with the Hermitian one-body matrix `h` and the occupied orbitals lie at or
below `μ` while the empty ones lie strictly above, then `P` is the unique minimizer of the
one-body energy `Re tr(h R)` over all admissible one-particle density matrices
(`0 ≤ R ≤ 1`) with the same electron number `tr R = tr P`. -/
theorem aufbau_unique_ground_state {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : Matrix ι ι 𝕜) (hP : P.IsHermitian) (hidem : P * P = P)
    (h : Matrix ι ι 𝕜) (hh : h.IsHermitian) (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    P.PosSemidef ∧ (1 - P).PosSemidef ∧
    ∀ R : Matrix ι ι 𝕜, R.PosSemidef → (1 - R).PosSemidef → R.trace = P.trace →
      RCLike.re (h * P).trace ≤ RCLike.re (h * R).trace ∧
      (RCLike.re (h * R).trace ≤ RCLike.re (h * P).trace → R = P) := by
  sorry

/-- **EM-03.2 (the impurity projector).** `PS = Σ_s s s†` over the fragment orbitals and the bath
orbitals is the orthogonal projector onto the embedding space `S`; it commutes with the density
matrix, cuts out exactly its embedding part, `PS P = P PS = P − Q`, and annihilates the core,
`PS Q = 0`. -/
theorem impurity_projector {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let S : Submodule 𝕜 (A ⊕ E → 𝕜) := Submodule.span 𝕜 (Set.range f)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    PS.IsHermitian ∧ PS * PS = PS ∧ (∀ v, PS *ᵥ v ∈ S) ∧ (∀ v ∈ S, PS *ᵥ v = v) ∧
      PS * P = P - Q ∧ P * PS = P - Q ∧ PS * Q = 0 := by
  sorry

/-- **EM-03.3 (the embedding Hamiltonian is block diagonal).** If `h` commutes with `P`, the
projected one-body Hamiltonian `h_emb = PS h PS` commutes with the embedding density matrix
`P − Q`: it does not mix the occupied and the empty orbitals of the embedding space. -/
theorem embedding_hamiltonian_commutes {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A]
    [Fintype E] [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜)
    (hP : P.IsHermitian) (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) 𝕜)
    (hcomm : h * P = P * h) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    (PS * h * PS) * (P - Q) = (P - Q) * (PS * h * PS) := by
  sorry

/-- **EM-03.4 (the embedded ground state is the embedding part of `P`).** Under the gap
hypotheses, `P − Q` is an admissible density matrix of the embedding problem
(`0 ≤ P − Q ≤ 1`, supported on `S`), and it is the unique minimizer of the embedding energy
`Re tr(h_emb R)`, `h_emb = PS h PS`, over all admissible `R` supported on `S`
(`0 ≤ R ≤ 1`, `PS R = R`) with the embedding electron number `tr R = tr(P − Q)`
(`= tr P − #core`, EM-01.5). -/
theorem embedding_ground_state {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hh : h.IsHermitian)
    (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    (P - Q).PosSemidef ∧ (1 - (P - Q)).PosSemidef ∧ PS * (P - Q) = P - Q ∧
    ∀ R : Matrix (A ⊕ E) (A ⊕ E) 𝕜, R.PosSemidef → (1 - R).PosSemidef → PS * R = R →
      R.trace = (P - Q).trace →
      RCLike.re (PS * h * PS * (P - Q)).trace ≤ RCLike.re (PS * h * PS * R).trace ∧
      (RCLike.re (PS * h * PS * R).trace ≤ RCLike.re (PS * h * PS * (P - Q)).trace →
        R = P - Q) := by
  sorry

/-- **EM-03.5 (DMET is exact).** Under the gap hypotheses, every ground state of the embedding
problem reproduces the exact mean-field answer: if `R` minimizes the embedding energy among all
admissible embedding density matrices (as in EM-03.4), then adding back the core gives the exact
density matrix, `R + Q = P`; the fragment block of `R` is the exact fragment block `P_AA`; and the
embedding energy plus the core energy is the exact energy, `tr(h_emb R) + tr(h Q) = tr(h P)`. -/
theorem dmet_exact_noninteracting {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hh : h.IsHermitian)
    (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → 𝕜 := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → 𝕜 :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) 𝕜 := ∑ s, vecMulVec (f s) (star (f s))
    let adm : Matrix (A ⊕ E) (A ⊕ E) 𝕜 → Prop := fun R =>
      R.PosSemidef ∧ (1 - R).PosSemidef ∧ PS * R = R ∧ R.trace = P.trace -
        (Fintype.card {i : E // ev i = 1} : 𝕜)
    ∀ R, adm R → (∀ R', adm R' →
        RCLike.re (PS * h * PS * R).trace ≤ RCLike.re (PS * h * PS * R').trace) →
      R + Q = P ∧ R.submatrix Sum.inl Sum.inl = P.submatrix Sum.inl Sum.inl ∧
      (PS * h * PS * R).trace + (h * Q).trace = (h * P).trace := by
  sorry

/-- **EM-03.6 (Fock-space form: the impurity determinant is the embedded ground state).** Let `Ψ`
be the `N`-electron ground-state determinant of `h` (a normalized `N`-electron state with
idempotent 1-RDM, `P = γᵀ` in the ordering `e`), under the gap hypotheses. Then (EM-01.6) `Ψ` is, up
to a phase, `c†(χ₀) ⋯ c†(χ_{nE−1})` applied to the core determinant, with `χ` orthonormal orbitals of
the embedding space; and the impurity determinant `Φ_imp = c†(χ₀) ⋯ c†(χ_{nE−1}) |vac⟩`

* is a normalized `nE`-electron state whose density matrix is `P − Q` (supported on `S`);
* has the lowest energy `Re ⟨Φ, Ĥ_emb Φ⟩` of the embedding Hamiltonian
  `Ĥ_emb = Σ (PS h PS)_ij c_i† c_j` among all normalized `nE`-electron states `Φ` whose density
  matrix is supported on `S` (all electrons in embedding orbitals);
* and every such `Φ` with this lowest energy has density matrix `P − Q`, hence the exact fragment
  block `P_AA`. -/
theorem impurity_determinant_ground_state {M N : ℕ} {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (e : A ⊕ E ≃ Fin M) {Ψ : Fock M} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ) (P : Matrix (A ⊕ E) (A ⊕ E) ℂ) (hP : P.IsHermitian)
    (hγ : (rdm1 Ψ)ᵀ.submatrix e e = P) (h : Matrix (A ⊕ E) (A ⊕ E) ℂ) (hh : h.IsHermitian)
    (hcomm : h * P = P * h) (μ : ℝ)
    (hocc : ∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v))
    (hvir : ∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → ℂ := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → ℂ :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let S : Submodule ℂ (A ⊕ E → ℂ) := Submodule.span ℂ (Set.range f)
    let Q : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ s, vecMulVec (f s) (star (f s))
    let γ : Fock M → Matrix (A ⊕ E) (A ⊕ E) ℂ := fun Φ => (rdm1 Φ)ᵀ.submatrix e e
    let energy : Fock M → ℝ := fun Φ =>
      (inner ℂ Φ (toFockCLM (oneBody ((PS * h * PS).submatrix e.symm e.symm)) Φ)).re
    ∃ (nE nC : ℕ) (hN : nE + nC = N) (σ : Fin nC ≃ {i : E // ev i = 1})
      (χ : Fin nE → A ⊕ E → ℂ) (c : ℂ),
      (∀ a b, star (χ a) ⬝ᵥ χ b = if a = b then 1 else 0) ∧ (∀ a, χ a ∈ S) ∧ ‖c‖ = 1 ∧
      Ψ = c • WithLp.toLp 2 (strV (Fin.append (fun a => χ a ∘ e.symm)
        (fun k => u (σ k) ∘ e.symm) ∘ Fin.cast hN.symm)) ∧
      IsNState nE (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) ∧
      γ (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) = P - Q ∧
      PS * γ (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) =
        γ (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) ∧
      ∀ Φ : Fock M, IsNState nE Φ → PS * γ Φ = γ Φ →
        energy (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) ≤ energy Φ ∧
        (energy Φ ≤ energy (WithLp.toLp 2 (strV fun a => χ a ∘ e.symm)) →
          γ Φ = P - Q ∧ (γ Φ).submatrix Sum.inl Sum.inl = P.submatrix Sum.inl Sum.inl) := by
  sorry

end Coelestis.Embedding
