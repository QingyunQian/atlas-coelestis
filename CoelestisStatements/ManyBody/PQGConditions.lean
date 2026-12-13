import QM.ManyBody.RDM2

/-!
# MB-09 · P, Q, G positivity conditions for the 2-RDM (statement)

**Theory (Garrod and Percus 1964).** The two-particle reduced density matrix `D` of any
`N`-electron state, pure or mixed, satisfies three necessary conditions of `N`-representability.
Each of the matrices

* `P = D`, `D_{ij,kl} = ⟨c_i† c_j† c_l c_k⟩` (two-particle matrix),
* `Q_{ij,kl} = ⟨c_i c_j c_l† c_k†⟩` (two-hole matrix),
* `G_{ij,kl} = ⟨c_i† c_j c_l† c_k⟩` (particle–hole matrix)

is a Gram matrix `⟨A_p Ψ, A_q Ψ⟩` for a pure state. For an ensemble it is the nonnegative
weighted sum of the corresponding Gram matrices, and is therefore positive semidefinite. By the
canonical anticommutation relations `Q` and `G` are affine functions of `D` and the one-particle
density matrix `γ_ij = ⟨c_i† c_j⟩`, and for `N ≥ 2` the contraction `Σ_k D_{ik,jk} = (N - 1) γ_ij`
expresses `γ` through `D`. So `D ⪰ 0`, `Q(D) ⪰ 0`, `G(D) ⪰ 0` are linear-matrix-inequality
constraints on `D` alone, the basis of variational 2-RDM methods.

**Setting.** Finite basis of `M` orthonormal spin orbitals, second quantization as in the vendored
`lean_dft` library (catalogue entries MB-02, MB-05):

* the state space is the fermionic Fock space `QM.ManyBody.Fock M`; `creOp i`, `annOp i` are
  `c_i†`, `c_i`;
* `QM.ManyBody.rdm1 Ψ` is `γ_ij = ⟨Ψ, c_i† c_j Ψ⟩`;
* `QM.ManyBody.rdm2 Ψ` is `D_{ij,kl} = ⟨Ψ, c_i† c_j† c_l c_k Ψ⟩`, indexed by ordered pairs
  `p = (i, j)`, `q = (k, l)` (no `1/2` and no restriction to `i < j`);
* `QM.ManyBody.qMat γ D` is the affine expression
  `Q_{ij,kl} = δ_ik δ_jl - δ_il δ_jk - δ_jl γ_ki + δ_jk γ_li + δ_il γ_kj - δ_ik γ_lj + D_{kl,ij}`;
* `QM.ManyBody.gMat γ D` is the affine expression `G_{ij,kl} = δ_jl γ_ik - D_{il,kj}`;
* ensembles: `QM.ManyBody.IsNEnsemble N w Ψ` (weights `w k ≥ 0` summing to one, each `Ψ k` a
  normalized `N`-electron state), with `rdm1Ens`, `rdm2Ens` the weighted sums.

**Relation to MB-05.** `lean_dft` already proves `D ⪰ 0` (`rdm2_posSemidef`, MB-05.4) and the
ensemble Q and G conditions (`qMatEns_posSemidef`, `gMatEns_posSemidef`, MB-05.5, MB-05.6), as well
as the pure-state Q and G conditions and the operator identities behind `qMat` and `gMat`. MB-09
packages the three conditions together and adds the Garrod–Percus form in terms of `D` alone
(MB-09.5): for an `N`-electron ensemble with `N ≥ 2`, `γ` is recovered from `D` by contraction and
the three conditions hold with that `γ`.

**Not covered here.** Sufficiency (P, Q, G are necessary, not sufficient, for `N`-representability);
the three-index conditions `T1`, `T2`, `T2'` (Erdahl 1978, Zhao et al. 2004) and higher `(2,2)`/`k`
positivity; the spin-adapted and spin-summed forms; the variational 2-RDM method itself; infinite
one-particle bases.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/ManyBody/PQGConditions.lean` under the same names, and `lake comparator`
checks that they prove exactly these statements.
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- **MB-09.1 (P, Q, G conditions, pure state).** For a normalized state `Ψ` (in particular any
`N`-electron state), the two-particle matrix `D`, the two-hole matrix `Q(γ, D)` and the
particle–hole matrix `G(γ, D)` are all positive semidefinite. -/
theorem pqg_posSemidef {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) :
    (rdm2 Ψ).PosSemidef ∧ (qMat (rdm1 Ψ) (rdm2 Ψ)).PosSemidef ∧
      (gMat (rdm1 Ψ) (rdm2 Ψ)).PosSemidef := by
  sorry

/-- **MB-09.2 (Q and G as expectation values).** For a normalized state the affine expressions
`qMat γ D` and `gMat γ D` are exactly the two-hole and particle–hole expectation values:
`Q_{ij,kl} = ⟨Ψ, c_i c_j c_l† c_k† Ψ⟩` and `G_{ij,kl} = ⟨Ψ, c_i† c_j c_l† c_k Ψ⟩`
(the linear relations follow from the anticommutation relations; `Q` needs `⟨Ψ, Ψ⟩ = 1`). -/
theorem qMat_gMat_eq_expectation {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (p q : Fin M × Fin M) :
    qMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ Ψ (annOp p.1 (annOp p.2 (creOp q.2 (creOp q.1 Ψ)))) ∧
      gMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ Ψ (creOp p.1 (annOp p.2 (creOp q.2 (annOp q.1 Ψ)))) := by
  sorry

/-- **MB-09.3 (Gram form).** For a normalized state, `D`, `Q` and `G` are Gram matrices:
`D_{ij,kl} = ⟨c_j c_i Ψ, c_l c_k Ψ⟩`, `Q_{ij,kl} = ⟨c_j† c_i† Ψ, c_l† c_k† Ψ⟩`,
`G_{ij,kl} = ⟨c_j† c_i Ψ, c_l† c_k Ψ⟩`. This is why each is positive semidefinite. -/
theorem pqg_eq_gram {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (p q : Fin M × Fin M) :
    rdm2 Ψ p q = inner ℂ (annOp p.2 (annOp p.1 Ψ)) (annOp q.2 (annOp q.1 Ψ)) ∧
      qMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ (creOp p.2 (creOp p.1 Ψ)) (creOp q.2 (creOp q.1 Ψ)) ∧
      gMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ (creOp p.2 (annOp p.1 Ψ)) (creOp q.2 (annOp q.1 Ψ)) := by
  sorry

/-- **MB-09.4 (P, Q, G conditions, ensembles).** For an `N`-electron ensemble (convex combination
of normalized `N`-electron states), the ensemble `D`, `Q(γ, D)` and `G(γ, D)` are positive
semidefinite. -/
theorem pqg_posSemidef_ens {M N : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock M}
    (h : IsNEnsemble N w Ψ) :
    (rdm2Ens w Ψ).PosSemidef ∧ (qMat (rdm1Ens w Ψ) (rdm2Ens w Ψ)).PosSemidef ∧
      (gMat (rdm1Ens w Ψ) (rdm2Ens w Ψ)).PosSemidef := by
  sorry

/-- **MB-09.5 (Garrod–Percus conditions on `D` alone).** Let `D` be the two-particle matrix of an
`N`-electron ensemble with `N ≥ 2`, and let `γ_D = (N - 1)⁻¹ Σ_k D_{ik,jk}` be its contraction.
Then `γ_D` is the ensemble's one-particle density matrix, and `D ⪰ 0`, `Q(γ_D, D) ⪰ 0` and
`G(γ_D, D) ⪰ 0`: three positivity conditions that refer to `D` only. -/
theorem pqg_conditions_of_rdm2 {M N : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock M}
    (hN : 2 ≤ N) (h : IsNEnsemble N w Ψ) :
    rdm1Ens w Ψ = ((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)) ∧
      (rdm2Ens w Ψ).PosSemidef ∧
      (qMat (((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)))
        (rdm2Ens w Ψ)).PosSemidef ∧
      (gMat (((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)))
        (rdm2Ens w Ψ)).PosSemidef := by
  sorry

end Coelestis.ManyBody
