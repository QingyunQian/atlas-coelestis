import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QM.ManyBody.HartreeFockAufbau
import QM.ManyBody.QuasiFree

/-!
# EM-04 · Interacting-bath embedding Hamiltonian (statement)

**Theory (Wouters, Jiménez-Hoyos, Sun & Chan 2016, interacting-bath DMET; Knizia & Chan 2012).**
Take the full interacting Hamiltonian
`H = Σ_pr h_pr c_p† c_r + ½ Σ_pqrs ⟨pq|rs⟩ c_p† c_q† c_s c_r` on the orbitals of a fragment `A` and
its environment `E`. Build the DMET bath from a mean-field density matrix `P` as in EM-01: the
embedding (impurity) space `S` is spanned by the fragment and bath orbitals, and the core orbitals
(environment eigenvectors of `P_EE` with eigenvalue `1`) form the core determinant with density
matrix `Q`. On the variational family `Ψ = Φ ∧ (core determinant)`, with `Φ` any state of the
embedding orbitals, the energy is exactly

`⟨Ψ, H Ψ⟩ = E_core + ⟨Φ, H_emb Φ⟩`,

where `H_emb` keeps the two-electron integrals restricted to the embedding orbitals (the
"interacting bath") and the one-body term `h + J[Q] − K[Q]` restricted to them (the frozen core
enters only through its Coulomb and exchange potential), and `E_core = tr(h Q) + ½ tr((J − K) Q)`.
Minimizing over `Φ` is a correlated calculation on at most `2|A|` orbitals (EM-01.4).

The proof splits into two general facts about the lean_dft Fock space:

* EM-04.1, the frozen-core (frozen-orbital) identity: for orthonormal core orbitals `ξ` and any
  normalized `Φ` with no amplitude in them, the product state `Ψ = c†(ξ₀) ⋯ c†(ξ_{n−1}) Φ` has
  `rdm1 Ψ = rdm1 Φ + Γ`; its two-body matrix includes the arbitrary `rdm2 Φ` plus
  core and cross terms of Wick type. Consequently
  `⟨Ψ, H Ψ⟩ = (tr(h Γ) + ½ tr((J − K) Γ)) + ⟨Φ, H[F(Γ), V] Φ⟩` with `F(Γ)` lean_dft's Fock matrix,
  valid for arbitrary (not necessarily symmetric) `h` and `V`;
* EM-04.2, restriction: if the density matrix of `Φ` lives in the range of a projector `Pr`, its
  energy is unchanged when the one- and two-electron integrals are projected onto that range.

EM-04.3 specializes both to the DMET core (`ξ` = core orbitals `u_i`) and the embedding space
(`Pr = PS`), and identifies `F(Γ)` with `h + J − K` using the exchange symmetry of `V`.

**Setting and conventions.**

* Fock space, creation/annihilation operators, `oneBody`, `twoBody`, `ham h V`
  (`Σ h_ij c_i† c_j + ½ Σ V_{ij,kl} c_i† c_j† c_l c_k`), `rdm1` (`γ_ij = ⟨c_i† c_j⟩`), `pairForm`
  and `fockMat` are those of the vendored `lean_dft` (`QM.ManyBody.HartreeFock`,
  `QM.ManyBody.HartreeFockAufbau`). Orbital operators `c†(φ) = Σ φ_j c_j†` are `creV`, `annV`.
* `V (p, q) (r, s)` multiplies `c_p† c_q† c_s c_r`, i.e. it is the physicist's integral `⟨pq|rs⟩`
  (`= (pr|qs)` in chemist's notation). EM-04.3 assumes only `⟨pq|rs⟩ = ⟨qp|sr⟩` (true for any
  interaction symmetric under exchange of the two electrons); neither Hermiticity nor real
  orbitals are needed. EM-04.1 and EM-04.2 assume nothing about `h` or `V`.
* `P`, `ev`, `u`, `f`, `Q`, `PS` exactly as in EM-01 / EM-03 (`P` Hermitian idempotent over `ℂ`);
  the density matrix of a state in the ordering `e : A ⊕ E ≃ Fin M` is
  `γ(Φ) = (rdm1 Φ)ᵀ.submatrix e e`, as in EM-01.6 and EM-03.6. Matrices on `A ⊕ E` act on the
  Fock space after reindexing by `e.symm`. `J`, `K`, `E_core` are written in the projector
  convention of `Q`, with `(PS ⊗ₖ PS) V (PS ⊗ₖ PS)` the two-body matrix with all four indices
  projected onto `S`.
* "`Φ` is a state of the embedding orbitals" is the hypothesis `PS γ(Φ) = γ(Φ)` used in EM-03.6;
  it implies `c(w) Φ = 0` for every orbital `w ⟂ S` (EM-04.2). The electron number of `Φ` is not
  needed for the identity; when `Φ` has `n` electrons, `Ψ` has `n + #core`.
* The product `Φ ∧ core` is written with the core creation operators in front:
  `Ψ = c†(u_{σ 0}) ⋯ c†(u_{σ(nC−1)}) Φ`, for an arbitrary ordering `σ` of the core orbitals. For
  `Φ` a determinant this differs from EM-01.6's ordering (embedding orbitals first) only by a
  sign, which does not affect the energy or the density matrix.

**Not covered here.** The fragment-energy partition (democratic partitioning of the 2-RDM);
the self-consistent correlation potential and chemical potential (EM-05); correlation between the
embedding space and the core (the core is frozen by construction); a separately constructed Fock
space of the embedding orbitals (the embedded problem is posed inside the full Fock space as states
whose density matrix lives in `S`, as in EM-03.6); the variational statement that minimizing
`⟨Φ, H_emb Φ⟩` minimizes `⟨Ψ, H Ψ⟩` over the family, which is immediate from the identity but not
stated separately; the explicit sign relating `Ψ` to EM-01.6's ordering when `Φ` is a
determinant (only remarked above, not proved); spin-adapted (restricted, `2 × spatial`) bookkeeping, which
is a special case of the spin-orbital statement.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Embedding/InteractingBath.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EM-04
(propositions EM-04.1 to EM-04.3).
-/

namespace Coelestis.Embedding

open Matrix QM.ManyBody
open scoped Kronecker

/-- **EM-04.1 (frozen-core energy identity, general two-body interaction).** Let `ξ₀, …, ξ_{n−1}` be
orthonormal orbitals (the frozen core) and `Φ` a normalized state with no amplitude in them
(`c(ξ_a) Φ = 0`). Put `Ψ = c†(ξ₀) ⋯ c†(ξ_{n−1}) Φ`, the antisymmetrized product of `Φ` with the
core determinant, and `Γ = Σ_a ξ̄_a ξ_aᵀ`, the core one-particle density matrix in lean_dft's
convention `Γ_ij = ⟨c_i† c_j⟩`. Then `Ψ` is normalized, its density matrix is `rdm1 Φ + Γ`, it has
`n` more electrons than `Φ`, and for every one-body matrix `h` and every two-body matrix `V`
(`H = Σ h_ij c_i† c_j + ½ Σ V_{ij,kl} c_i† c_j† c_l c_k`, no symmetry assumed)

`⟨Ψ, H Ψ⟩ = (Σ_ij h_ij Γ_ij + ½ Σ V_{ij,kl} (Γ_ik Γ_jl − Γ_il Γ_jk)) + ⟨Φ, H[F(Γ), V] Φ⟩`,

where `F(Γ) = fockMat h V Γ` is the Fock matrix of the core density (`h + J[Γ] − K[Γ]` for the
usual symmetric integrals): the core enters only through a constant and a one-body potential. -/
theorem frozen_core_energy {M n : ℕ} (ξ : Fin n → Fin M → ℂ)
    (hξ : ∀ a b, star (ξ a) ⬝ᵥ ξ b = if a = b then 1 else 0) (Φ : Fock M) (hΦ : ‖Φ‖ = 1)
    (hΦξ : ∀ a, toFockCLM (annV (ξ a)) Φ = 0) (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    let Ψ : Fock M := toFockCLM (List.ofFn fun a => creV (ξ a)).prod Φ
    let Γ : Matrix (Fin M) (Fin M) ℂ := ∑ a, vecMulVec (star (ξ a)) (ξ a)
    ‖Ψ‖ = 1 ∧ rdm1 Ψ = rdm1 Φ + Γ ∧ (∀ N, IsNState N Φ → IsNState (N + n) Ψ) ∧
      inner ℂ Ψ (toFockCLM (ham h V) Ψ) =
        (∑ i, ∑ j, h i j * Γ i j + pairForm V Γ Γ) +
          inner ℂ Φ (toFockCLM (ham (fockMat h V Γ) V) Φ) := by
  sorry

/-- **EM-04.2 (restriction to the embedding orbitals).** Let `Pr` be an orthogonal projector on the
orbital space (Hermitian, idempotent) and `Φ` a state whose density matrix lives in its range,
`Pr γᵀ = γᵀ` with `γ = rdm1 Φ`. Then `Φ` has no amplitude in any orbital `w` orthogonal to the
range (`Pr w = 0 → c(w) Φ = 0`), and for every one-body `F` and two-body `V` the energy of `Φ`
is unchanged when both are projected onto the range:
`⟨Φ, H[F, V] Φ⟩ = ⟨Φ, H[Pr F Pr, (Pr ⊗ Pr) V (Pr ⊗ Pr)] Φ⟩`
(one- and two-electron integrals restricted to the orbitals of `ran Pr`). -/
theorem energy_projected_of_support {M : ℕ} (Pr : Matrix (Fin M) (Fin M) ℂ) (hPr : Pr.IsHermitian)
    (hPP : Pr * Pr = Pr) (Φ : Fock M) (hΦ : Pr * (rdm1 Φ)ᵀ = (rdm1 Φ)ᵀ)
    (F : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (∀ w, Pr *ᵥ w = 0 → toFockCLM (annV w) Φ = 0) ∧
      inner ℂ Φ (toFockCLM (ham F V) Φ) =
        inner ℂ Φ (toFockCLM (ham (Pr * F * Pr)
          ((Pr ⊗ₖ Pr) * V * (Pr ⊗ₖ Pr))) Φ) := by
  sorry

/-- **EM-04.3 (the interacting-bath DMET embedding Hamiltonian).** Let `P` be the Hermitian
idempotent mean-field density matrix on fragment `A` and environment `E`, with core orbitals `u_i`
(environment eigenvectors of eigenvalue `1`), core projector `Q`, embedding space `S` (fragment
plus bath orbitals) and its projector `PS`, all as in EM-01/EM-03. Let `h` be a one-body matrix and
`V(p,q)(r,s) = ⟨pq|rs⟩` a two-body matrix with the usual particle-exchange symmetry
`⟨pq|rs⟩ = ⟨qp|sr⟩`, `H = Σ h_pr c_p† c_r + ½ Σ ⟨pq|rs⟩ c_p† c_q† c_s c_r` on `A ⊕ E` (modes
ordered by `e`). Define the Coulomb and exchange matrices of the core,
`J[Q]_pr = Σ_qs ⟨pq|rs⟩ Q_sq`, `K[Q]_ps = Σ_qr ⟨pq|rs⟩ Q_rq`, the core energy
`E_core = tr(h Q) + ½ tr((J − K) Q)` and the embedding Hamiltonian
`H_emb = Σ (PS (h + J − K) PS)_pr c_p† c_r + ½ Σ ((PS ⊗ PS) V (PS ⊗ PS))_{pq,rs} c_p† c_q† c_s c_r`
(one- and two-electron integrals restricted to the embedding orbitals). Then for any ordering `σ`
of the core orbitals and any normalized state `Φ` whose density matrix lives in `S`
(`PS γ(Φ) = γ(Φ)`), the product `Ψ = c†(u_{σ 0}) ⋯ c†(u_{σ(nC−1)}) Φ` of `Φ` with the core
determinant is normalized, has density matrix `γ(Φ) + Q`, has `nC` more electrons than `Φ`, and

`⟨Ψ, H Ψ⟩ = E_core + ⟨Φ, H_emb Φ⟩`. -/
theorem interacting_bath_embedding {M : ℕ} {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (e : A ⊕ E ≃ Fin M) (P : Matrix (A ⊕ E) (A ⊕ E) ℂ)
    (hP : P.IsHermitian) (hidem : P * P = P) (h : Matrix (A ⊕ E) (A ⊕ E) ℂ)
    (V : Matrix ((A ⊕ E) × (A ⊕ E)) ((A ⊕ E) × (A ⊕ E)) ℂ)
    (hV : ∀ p q r s, V (p, q) (r, s) = V (q, p) (s, r)) :
    let ev := (hP.submatrix Sum.inr).eigenvalues
    let u : E → A ⊕ E → ℂ := fun i => Sum.elim 0 ⇑((hP.submatrix Sum.inr).eigenvectorBasis i)
    let f : A ⊕ {i : E // ev i ≠ 0 ∧ ev i ≠ 1} → A ⊕ E → ℂ :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let Q : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ i : {i : E // ev i = 1}, vecMulVec (u i) (star (u i))
    let PS : Matrix (A ⊕ E) (A ⊕ E) ℂ := ∑ s, vecMulVec (f s) (star (f s))
    let J : Matrix (A ⊕ E) (A ⊕ E) ℂ := Matrix.of fun p r => ∑ q, ∑ s, V (p, q) (r, s) * Q s q
    let K : Matrix (A ⊕ E) (A ⊕ E) ℂ := Matrix.of fun p s => ∑ q, ∑ r, V (p, q) (r, s) * Q r q
    let eP : Fin M × Fin M → (A ⊕ E) × (A ⊕ E) := Prod.map e.symm e.symm
    let H : FockOp M := ham (h.submatrix e.symm e.symm) (V.submatrix eP eP)
    let Hemb : FockOp M := ham ((PS * (h + J - K) * PS).submatrix e.symm e.symm)
      (((PS ⊗ₖ PS) * V * (PS ⊗ₖ PS)).submatrix eP eP)
    let Ecore : ℂ := (h * Q).trace + 2⁻¹ * ((J - K) * Q).trace
    let γ : Fock M → Matrix (A ⊕ E) (A ⊕ E) ℂ := fun Φ => (rdm1 Φ)ᵀ.submatrix e e
    ∀ (σ : Fin (Fintype.card {i : E // ev i = 1}) ≃ {i : E // ev i = 1}) (Φ : Fock M),
      ‖Φ‖ = 1 → PS * γ Φ = γ Φ →
      let Ψ : Fock M := toFockCLM (List.ofFn fun k => creV (u (σ k) ∘ e.symm)).prod Φ
      ‖Ψ‖ = 1 ∧ γ Ψ = γ Φ + Q ∧
        (∀ n, IsNState n Φ → IsNState (n + Fintype.card {i : E // ev i = 1}) Ψ) ∧
        inner ℂ Ψ (toFockCLM H Ψ) = Ecore + inner ℂ Φ (toFockCLM Hemb Φ) := by
  sorry

end Coelestis.Embedding
