import QM.ManyBody.RDM2

/-!
# MB-09 · P, Q, G positivity conditions for the 2-RDM (proof)

Proofs of the statements in `CoelestisStatements/ManyBody/PQGConditions.lean`, under the same
names, on top of the vendored `lean_dft` library (`QM.ManyBody.RDM`, `QM.ManyBody.RDM2`).

**Proof sketch.** Most of the content is already in `lean_dft`: `rdm2_posSemidef`,
`qMat_posSemidef`, `gMat_posSemidef` (pure states, via `quad_rdm2`, `quad_qMat`, `quad_gMat`:
`x† A x = ‖Σ_q x_q A_q Ψ‖²`), `qMat_eq_inner`, `gMat_eq_inner` (normal ordering with the
anticommutation relation `c_a c_b† = δ_ab - c_b† c_a`), `rdm2_eq_inner`, `qMat_eq_inner'`,
`inner_creOp`/`inner_annOp` (Gram forms), and the ensemble versions `rdm2Ens_posSemidef`,
`qMatEns_posSemidef`, `gMatEns_posSemidef`. MB-09.1–MB-09.4 package these. MB-09.5 is new: by
`sum_rdm2Ens_contract`, `Σ_k D_{ik,jk} = (N - 1) γ_ij`; for `N ≥ 2` the factor `N - 1` is nonzero,
so `γ = (N - 1)⁻¹ Σ_k D_{ik,jk}`, and rewriting with this identity turns MB-09.4 into conditions on
`D` alone.
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- **MB-09.1 (P, Q, G conditions, pure state).** For a normalized state `Ψ` (in particular any
`N`-electron state), the two-particle matrix `D`, the two-hole matrix `Q(γ, D)` and the
particle–hole matrix `G(γ, D)` are all positive semidefinite. -/
theorem pqg_posSemidef {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) :
    (rdm2 Ψ).PosSemidef ∧ (qMat (rdm1 Ψ) (rdm2 Ψ)).PosSemidef ∧
      (gMat (rdm1 Ψ) (rdm2 Ψ)).PosSemidef :=
  ⟨rdm2_posSemidef Ψ, qMat_posSemidef hΨ, gMat_posSemidef Ψ⟩

/-- **MB-09.2 (Q and G as expectation values).** For a normalized state the affine expressions
`qMat γ D` and `gMat γ D` are exactly the two-hole and particle–hole expectation values:
`Q_{ij,kl} = ⟨Ψ, c_i c_j c_l† c_k† Ψ⟩` and `G_{ij,kl} = ⟨Ψ, c_i† c_j c_l† c_k Ψ⟩`
(the linear relations follow from the anticommutation relations; `Q` needs `⟨Ψ, Ψ⟩ = 1`). -/
theorem qMat_gMat_eq_expectation {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (p q : Fin M × Fin M) :
    qMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ Ψ (annOp p.1 (annOp p.2 (creOp q.2 (creOp q.1 Ψ)))) ∧
      gMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ Ψ (creOp p.1 (annOp p.2 (creOp q.2 (annOp q.1 Ψ)))) :=
  ⟨qMat_eq_inner hΨ p q, gMat_eq_inner Ψ p q⟩

/-- **MB-09.3 (Gram form).** For a normalized state, `D`, `Q` and `G` are Gram matrices:
`D_{ij,kl} = ⟨c_j c_i Ψ, c_l c_k Ψ⟩`, `Q_{ij,kl} = ⟨c_j† c_i† Ψ, c_l† c_k† Ψ⟩`,
`G_{ij,kl} = ⟨c_j† c_i Ψ, c_l† c_k Ψ⟩`. This is why each is positive semidefinite. -/
theorem pqg_eq_gram {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (p q : Fin M × Fin M) :
    rdm2 Ψ p q = inner ℂ (annOp p.2 (annOp p.1 Ψ)) (annOp q.2 (annOp q.1 Ψ)) ∧
      qMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ (creOp p.2 (creOp p.1 Ψ)) (creOp q.2 (creOp q.1 Ψ)) ∧
      gMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ (creOp p.2 (annOp p.1 Ψ)) (creOp q.2 (annOp q.1 Ψ)) := by
  refine ⟨rdm2_eq_inner Ψ p q, qMat_eq_inner' hΨ p q, ?_⟩
  rw [gMat_eq_inner, inner_creOp, inner_annOp]

/-- **MB-09.4 (P, Q, G conditions, ensembles).** For an `N`-electron ensemble (convex combination
of normalized `N`-electron states), the ensemble `D`, `Q(γ, D)` and `G(γ, D)` are positive
semidefinite. -/
theorem pqg_posSemidef_ens {M N : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock M}
    (h : IsNEnsemble N w Ψ) :
    (rdm2Ens w Ψ).PosSemidef ∧ (qMat (rdm1Ens w Ψ) (rdm2Ens w Ψ)).PosSemidef ∧
      (gMat (rdm1Ens w Ψ) (rdm2Ens w Ψ)).PosSemidef :=
  ⟨rdm2Ens_posSemidef h.1 Ψ, qMatEns_posSemidef h, gMatEns_posSemidef h.1 Ψ⟩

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
  have hN1 : ((N : ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show N ≠ 1 by omega)
  have hγ : rdm1Ens w Ψ =
      ((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.of_apply, sum_rdm2Ens_contract h, smul_eq_mul,
      inv_mul_cancel_left₀ hN1]
  rw [← hγ]
  exact ⟨rfl, pqg_posSemidef_ens h⟩

end Coelestis.ManyBody
