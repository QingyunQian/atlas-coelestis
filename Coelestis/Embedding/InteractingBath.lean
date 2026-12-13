import Coelestis.Embedding.NonInteractingExact
import QM.ManyBody.HartreeFockAufbau

/-!
# EM-04 · Interacting-bath embedding Hamiltonian (proof)

Proofs of the statements in `CoelestisStatements/Embedding/InteractingBath.lean`, under the same
names (Wouters et al. 2016).

**Proof sketch.**

1. *One core orbital* (`rdm1_step`, `rdm2_step`, `energy_step`). For a unit orbital `ξ` with
   `c(ξ) Φ = 0`, the CAR give `c_i c†(ξ) Φ = ξ_i Φ − c†(ξ) c_i Φ`, and every cross term
   `⟨c_x Φ, c†(ξ) y⟩ = ⟨c(ξ) c_x Φ, y⟩` vanishes because `c(ξ)` anticommutes with `c_x`. Hence
   `γ(c†(ξ)Φ) = γ(Φ) + ξ̄ ξᵀ` and
   `D_{ij,kl}(c†(ξ)Φ) = D_{ij,kl}(Φ) + X_ik γ_jl − X_il γ_jk − X_jk γ_il + X_jl γ_ik`, `X = ξ̄ ξᵀ`.
   Inserting this in lean_dft's `energy_eq_rdm` gives
   `E(c†(ξ)Φ) = E(Φ) + tr-term(X) + pairForm V X γ + pairForm V γ X`.
2. *Induction over the core* (`frozen_core_aux`). Adding the core orbitals one by one,
   using bilinearity of `pairForm` and `pairForm V X X = 0` (no self-interaction of one orbital);
   lean_dft's `linear_eq_fockMat` turns the linear terms into the Fock matrix (EM-04.1).
3. *Restriction* (EM-04.2). From `Pr γᵀ = γᵀ`, `‖c(w)Φ‖² = Σ w_i w̄_j γ_ij = 0` when `Pr w = 0`;
   then `c_k Φ = Σ_j Pr_kj c_j Φ`, which gives `(Pr ⊗ Pr) Dᵀ = Dᵀ`. Both energy terms are traces,
   `tr(F γᵀ)` and `tr(V Dᵀ)`, and cyclicity moves the projectors onto `γᵀ`, `Dᵀ`.
4. *DMET* (EM-04.3). Core orbitals are orthonormal and orthogonal to `S` (EM-01.2), hence killed
   by `PS`; `PS` is a Hermitian projector (EM-03.2); `Γ = Qᵀ` after reindexing; the symmetry
   `⟨pq|rs⟩ = ⟨qp|sr⟩` turns `fockMat` into `h + J − K`; the constant is
   `tr(h Q) + ½ tr((J − K) Q)` by reindexing the sums from `Fin M` to `A ⊕ E`.

Catalogue id EM-04 (propositions EM-04.1 to EM-04.3).
-/

namespace Coelestis.Embedding
open Matrix QM.ManyBody
open scoped Kronecker

section FockLevel

variable {M : ℕ}

private lemma annV_eq_adj (φ : Fin M → ℂ) :
    toFockCLM (annV φ) = ContinuousLinearMap.adjoint (toFockCLM (creV φ)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  rfl

private lemma inner_annV_right (φ : Fin M → ℂ) (x y : Fock M) :
    inner ℂ x (toFockCLM (annV φ) y) = inner ℂ (toFockCLM (creV φ) x) y := by
  rw [annV_eq_adj, ContinuousLinearMap.adjoint_inner_right]

private lemma inner_creV_right (φ : Fin M → ℂ) (x y : Fock M) :
    inner ℂ x (toFockCLM (creV φ) y) = inner ℂ (toFockCLM (annV φ) x) y := by
  rw [annV_eq_adj, ContinuousLinearMap.adjoint_inner_left]

private lemma annV_creV_apply (χ φ : Fin M → ℂ) (x : Fock M) :
    toFockCLM (annV χ) (toFockCLM (creV φ) x) =
      (star χ ⬝ᵥ φ) • x - toFockCLM (creV φ) (toFockCLM (annV χ) x) := by
  have h := congrArg (fun A : FockOp M => toFockCLM A x) (annV_mul_creV_add χ φ)
  simp only [map_add, map_mul, map_smul, map_one, _root_.add_apply,
    _root_.mul_apply_eq_comp, _root_.smul_apply, _root_.one_apply_eq_self] at h
  rw [← h, add_sub_cancel_right]

private lemma annOp_creV_apply (i : Fin M) (φ : Fin M → ℂ) (x : Fock M) :
    annOp i (toFockCLM (creV φ) x) = φ i • x - toFockCLM (creV φ) (annOp i x) := by
  have h := congrArg (fun A : FockOp M => toFockCLM A x) (creV_mul_ann φ i)
  simp only [map_sub, map_mul, map_smul, map_one, _root_.sub_apply,
    _root_.mul_apply_eq_comp, _root_.smul_apply,
    _root_.one_apply_eq_self] at h
  unfold annOp
  rw [h]; abel

private lemma annV_annOp_apply (φ : Fin M → ℂ) (i : Fin M) (x : Fock M) :
    toFockCLM (annV φ) (annOp i x) = -annOp i (toFockCLM (annV φ) x) := by
  have h0 : ann i * annV φ = -(annV φ * ann i) := by
    have h1 := congrArg Matrix.conjTranspose (creV_mul_cre φ i)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul] at h1
    exact h1
  have h := congrArg (fun A : FockOp M => toFockCLM A x) h0
  simp only [map_neg, map_mul, _root_.neg_apply, _root_.mul_apply_eq_comp] at h
  unfold annOp
  rw [h, neg_neg]

private lemma inner_creV_left_zero (ξ : Fin M → ℂ) {z : Fock M} (hz : toFockCLM (annV ξ) z = 0)
    (y : Fock M) : inner ℂ (toFockCLM (creV ξ) y) z = 0 := by
  rw [← inner_annV_right, hz, inner_zero_right]

private lemma inner_creV_right_zero (ξ : Fin M → ℂ) {z : Fock M} (hz : toFockCLM (annV ξ) z = 0)
    (y : Fock M) : inner ℂ z (toFockCLM (creV ξ) y) = 0 := by
  rw [inner_creV_right, hz, inner_zero_left]

private lemma inner_creV_creV {ξ : Fin M → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) {y : Fock M}
    (hy : toFockCLM (annV ξ) y = 0) (y' : Fock M) :
    inner ℂ (toFockCLM (creV ξ) y) (toFockCLM (creV ξ) y') = inner ℂ y y' := by
  rw [← inner_annV_right, annV_creV_apply, hξ, one_smul, inner_sub_right, inner_creV_right, hy,
    inner_zero_left, sub_zero]

private lemma rdm1_eq_inner' (Φ : Fock M) (a b : Fin M) :
    rdm1 Φ a b = inner ℂ (annOp a Φ) (annOp b Φ) := by
  simp only [rdm1, inner_creOp]

private lemma annV_annOp_zero {ξ : Fin M → ℂ} {Φ : Fock M} (hΦ : toFockCLM (annV ξ) Φ = 0)
    (i : Fin M) : toFockCLM (annV ξ) (annOp i Φ) = 0 := by
  rw [annV_annOp_apply, hΦ, map_zero, neg_zero]

private lemma rdm1_step {ξ : Fin M → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) {Φ : Fock M}
    (hΦ : toFockCLM (annV ξ) Φ = 0) (i j : Fin M) :
    rdm1 (toFockCLM (creV ξ) Φ) i j = rdm1 Φ i j + inner ℂ Φ Φ * (star (ξ i) * ξ j) := by
  rw [rdm1_eq_inner', rdm1_eq_inner', annOp_creV_apply, annOp_creV_apply]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_creV_creV hξ (annV_annOp_zero hΦ i), inner_creV_left_zero ξ hΦ,
    inner_creV_right_zero ξ hΦ, Complex.star_def]
  ring

private lemma rdm2_step {ξ : Fin M → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) {Φ : Fock M}
    (hΦ : toFockCLM (annV ξ) Φ = 0) (i j k l : Fin M) :
    rdm2 (toFockCLM (creV ξ) Φ) (i, j) (k, l) = rdm2 Φ (i, j) (k, l)
      + star (ξ i) * ξ k * rdm1 Φ j l - star (ξ i) * ξ l * rdm1 Φ j k
      - star (ξ j) * ξ k * rdm1 Φ i l + star (ξ j) * ξ l * rdm1 Φ i k := by
  have z1 := annV_annOp_zero hΦ
  have z2 : ∀ a b, toFockCLM (annV ξ) (annOp a (annOp b Φ)) = 0 := fun a b =>
    annV_annOp_zero (z1 b) a
  rw [rdm2_eq_inner, rdm2_eq_inner]
  simp only [rdm1_eq_inner']
  simp only [annOp_creV_apply, map_sub, map_smul]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_creV_creV hξ (z2 _ _), inner_creV_left_zero ξ (z1 _), inner_creV_right_zero ξ (z1 _),
    Complex.star_def]
  ring

private lemma pairForm_add_left' (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (A B C : Matrix (Fin M) (Fin M) ℂ) :
    pairForm V (A + B) C = pairForm V A C + pairForm V B C := by
  simp only [pairForm, Matrix.add_apply, mul_add, add_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma pairForm_add_right' (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (A B C : Matrix (Fin M) (Fin M) ℂ) :
    pairForm V A (B + C) = pairForm V A B + pairForm V A C := by
  simp only [pairForm, Matrix.add_apply, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma pairForm_vecMulVec_self (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (ξ : Fin M → ℂ) : pairForm V (vecMulVec (star ξ) ξ) (vecMulVec (star ξ) ξ) = 0 := by
  simp only [pairForm]
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  simp only [vecMulVec_apply]; ring

private lemma energy_step {ξ : Fin M → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) {Φ : Fock M}
    (hΦ : toFockCLM (annV ξ) Φ = 0) (hn : inner ℂ Φ Φ = 1) (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    inner ℂ (toFockCLM (creV ξ) Φ) (toFockCLM (ham h V) (toFockCLM (creV ξ) Φ)) =
      inner ℂ Φ (toFockCLM (ham h V) Φ) + ∑ i, ∑ j, h i j * vecMulVec (star ξ) ξ i j
        + pairForm V (vecMulVec (star ξ) ξ) (rdm1 Φ) + pairForm V (rdm1 Φ) (vecMulVec (star ξ) ξ) := by
  set X := vecMulVec (star ξ) ξ with hX
  have h1 : ∑ i, ∑ j, h i j * rdm1 (toFockCLM (creV ξ) Φ) i j =
      ∑ i, ∑ j, h i j * rdm1 Φ i j + ∑ i, ∑ j, h i j * X i j := by
    simp only [rdm1_step hξ hΦ, hn, one_mul, ← Finset.sum_add_distrib, hX, vecMulVec_apply,
      Pi.star_apply, mul_add]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * rdm2 (toFockCLM (creV ξ) Φ) (i, j) (k, l) =
      ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * rdm2 Φ (i, j) (k, l)
      + ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * (X i k * rdm1 Φ j l - X i l * rdm1 Φ j k)
      + ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * (rdm1 Φ i k * X j l - rdm1 Φ i l * X j k) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [rdm2_step hξ hΦ]
    simp only [hX, vecMulVec_apply, Pi.star_apply]
    ring
  rw [energy_eq_rdm, energy_eq_rdm, h1, h2]
  simp only [pairForm]
  ring

private lemma coreStr_succ {n : ℕ} (ξ : Fin (n + 1) → Fin M → ℂ) (x : Fock M) :
    toFockCLM (List.ofFn fun a => creV (ξ a)).prod x =
      toFockCLM (creV (ξ 0)) (toFockCLM (List.ofFn fun a : Fin n => creV (ξ a.succ)).prod x) := by
  rw [List.ofFn_succ, List.prod_cons, map_mul, _root_.mul_apply_eq_comp]

private lemma annV_coreStr_zero {n : ℕ} (χ : Fin M → ℂ) (ξ : Fin n → Fin M → ℂ)
    (hχ : ∀ a, star χ ⬝ᵥ ξ a = 0) {x : Fock M} (hx : toFockCLM (annV χ) x = 0) :
    toFockCLM (annV χ) (toFockCLM (List.ofFn fun a => creV (ξ a)).prod x) = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [coreStr_succ, annV_creV_apply, hχ 0, zero_smul, zero_sub,
      ih (fun a => ξ a.succ) (fun a => hχ a.succ), map_zero, neg_zero]

private lemma numTot_mul_cre (j : Fin M) : numTot * cre j = cre j * numTot + cre j := by
  have h := congrArg Matrix.conjTranspose (numTot_mul_ann j)
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, numTot_isHermitian.eq] at h
  have hc : (ann j)ᴴ = cre j := conjTranspose_conjTranspose _
  rw [hc] at h
  rw [h]; abel

private lemma numTot_mul_creV (φ : Fin M → ℂ) : numTot * creV φ = creV φ * numTot + creV φ := by
  simp only [creV, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, numTot_mul_cre,
    smul_add, Finset.sum_add_distrib]

private lemma numTotOp_creV {N : ℕ} {x : Fock M} (hx : numTotOp x = (N : ℂ) • x) (φ : Fin M → ℂ) :
    numTotOp (toFockCLM (creV φ) x) = ((N + 1 : ℕ) : ℂ) • toFockCLM (creV φ) x := by
  have h := congrArg (fun A : FockOp M => toFockCLM A x) (numTot_mul_creV φ)
  simp only [map_add, map_mul, _root_.add_apply, _root_.mul_apply_eq_comp] at h
  change toFockCLM numTot (toFockCLM (creV φ) x) = _
  rw [h]
  change toFockCLM (creV φ) (numTotOp x) + _ = _
  rw [hx, map_smul]; push_cast; rw [add_smul, one_smul]

private lemma frozen_core_aux (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (Φ : Fock M) (hn : inner ℂ Φ Φ = 1) :
    ∀ (n : ℕ) (ξ : Fin n → Fin M → ℂ), (∀ a b, star (ξ a) ⬝ᵥ ξ b = if a = b then 1 else 0) →
    (∀ a, toFockCLM (annV (ξ a)) Φ = 0) →
    inner ℂ (toFockCLM (List.ofFn fun a => creV (ξ a)).prod Φ)
        (toFockCLM (List.ofFn fun a => creV (ξ a)).prod Φ) = 1 ∧
    rdm1 (toFockCLM (List.ofFn fun a => creV (ξ a)).prod Φ) =
        rdm1 Φ + ∑ a, vecMulVec (star (ξ a)) (ξ a) ∧
    inner ℂ (toFockCLM (List.ofFn fun a => creV (ξ a)).prod Φ)
        (toFockCLM (ham h V) (toFockCLM (List.ofFn fun a => creV (ξ a)).prod Φ)) =
      inner ℂ Φ (toFockCLM (ham h V) Φ)
        + ∑ i, ∑ j, h i j * (∑ a, vecMulVec (star (ξ a)) (ξ a)) i j
        + pairForm V (∑ a, vecMulVec (star (ξ a)) (ξ a)) (∑ a, vecMulVec (star (ξ a)) (ξ a))
        + pairForm V (∑ a, vecMulVec (star (ξ a)) (ξ a)) (rdm1 Φ)
        + pairForm V (rdm1 Φ) (∑ a, vecMulVec (star (ξ a)) (ξ a)) := by
  intro n
  induction n with
  | zero =>
    intro ξ _ _
    simp only [List.ofFn_zero, List.prod_nil, map_one, _root_.one_apply_eq_self,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨hn, trivial, by simp [pairForm]⟩
  | succ n ih =>
    intro ξ hξ hΦ
    obtain ⟨i1, i2, i3⟩ := ih (fun a => ξ a.succ)
      (fun a b => by rw [hξ]; simp [Fin.succ_inj]) (fun a => hΦ a.succ)
    set Ψ' := toFockCLM (List.ofFn fun a : Fin n => creV (ξ a.succ)).prod Φ with hΨ'
    set Γ' := ∑ a : Fin n, vecMulVec (star (ξ a.succ)) (ξ a.succ) with hΓ'
    have h00 : star (ξ 0) ⬝ᵥ ξ 0 = 1 := by rw [hξ]; simp
    have hz : toFockCLM (annV (ξ 0)) Ψ' = 0 :=
      annV_coreStr_zero (ξ 0) (fun a => ξ a.succ)
        (fun a => by rw [hξ]; simp [(Fin.succ_ne_zero a).symm]) (hΦ 0)
    have hΓ : ∑ a, vecMulVec (star (ξ a)) (ξ a) = vecMulVec (star (ξ 0)) (ξ 0) + Γ' := by
      rw [Fin.sum_univ_succ]
    simp only [coreStr_succ]
    rw [← hΨ', hΓ]
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_creV_creV h00 hz, i1]
    · ext i j
      rw [rdm1_step h00 hz, i1, one_mul, i2]
      simp only [Matrix.add_apply, vecMulVec_apply, Pi.star_apply]
      ring
    · rw [energy_step h00 hz i1, i3, i2]
      simp only [pairForm_add_left', pairForm_add_right', pairForm_vecMulVec_self,
        Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      ring

private lemma annV_zero_of_supp {Pr : Matrix (Fin M) (Fin M) ℂ} (hPr : Pr.IsHermitian) {x : Fock M}
    (hx : Pr * (rdm1 x)ᵀ = (rdm1 x)ᵀ) {w : Fin M → ℂ} (hw : Pr *ᵥ w = 0) :
    toFockCLM (annV w) x = 0 := by
  have hk : ∀ k, ∑ j, star (w j) * Pr j k = 0 := by
    intro k
    have h0 : ∑ j, Pr k j * w j = 0 := by
      have h1 : (Pr *ᵥ w) k = 0 := by rw [hw]; rfl
      exact h1
    calc ∑ j, star (w j) * Pr j k = star (∑ j, Pr k j * w j) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [star_mul', hPr.apply j k, mul_comm]
      _ = 0 := by rw [h0, star_zero]
  have hrow : ∀ i, ∑ j, star (w j) * rdm1 x i j = 0 := by
    intro i
    have e1 : ∀ j, rdm1 x i j = ∑ k, Pr j k * rdm1 x i k := fun j => by
      have := congrFun (congrFun hx j) i
      simp only [Matrix.mul_apply, transpose_apply] at this
      exact this.symm
    rw [Finset.sum_congr rfl fun j _ => congrArg (star (w j) * ·) (e1 j)]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, hk k, zero_mul]
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← inner_creV_right]
  simp only [creV, annV_eq, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, inner_sum, inner_smul_right]
  have hr : ∀ i j, inner ℂ x (toFockCLM (cre i) (toFockCLM (ann j) x)) = rdm1 x i j :=
    fun _ _ => rfl
  simp_rw [hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (∑ j, star (w j) * (w i * rdm1 x i j)) = w i * ∑ j, star (w j) * rdm1 x i j from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hrow i, mul_zero]

private lemma annOp_decomp {Pr : Matrix (Fin M) (Fin M) ℂ} (hPr : Pr.IsHermitian) (hPP : Pr * Pr = Pr)
    {x : Fock M} (hx : ∀ w, Pr *ᵥ w = 0 → toFockCLM (annV w) x = 0) (k : Fin M) :
    annOp k x = ∑ j, Pr k j • annOp j x := by
  set ek : Fin M → ℂ := Pi.single k 1 with hek
  have hw : Pr *ᵥ (ek - Pr *ᵥ ek) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hPP, sub_self]
  have h0 := hx _ hw
  rw [annV_sub, map_sub, _root_.sub_apply, sub_eq_zero] at h0
  have h1 : annOp k x = toFockCLM (annV ek) x := by
    unfold annOp; rw [ann_eq_annV]
  rw [h1, h0, annV_eq, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pr *ᵥ ek) j = Pr j k := by
    simp [hek, mulVec, dotProduct, Pi.single_apply]
  rw [this, hPr.apply k j]
  rfl

private lemma supp_annOp {Pr : Matrix (Fin M) (Fin M) ℂ} {x : Fock M}
    (hx : ∀ w, Pr *ᵥ w = 0 → toFockCLM (annV w) x = 0) (p : Fin M) :
    ∀ w, Pr *ᵥ w = 0 → toFockCLM (annV w) (annOp p x) = 0 := fun w hw => by
  rw [annV_annOp_apply, hx w hw, map_zero, neg_zero]

private lemma kron_rdm2 {Pr : Matrix (Fin M) (Fin M) ℂ} (hPr : Pr.IsHermitian) (hPP : Pr * Pr = Pr)
    {x : Fock M} (hx : ∀ w, Pr *ᵥ w = 0 → toFockCLM (annV w) x = 0) :
    (Pr ⊗ₖ Pr) * (rdm2 x)ᵀ = (rdm2 x)ᵀ := by
  have hD : ∀ i j k l, rdm2 x (i, j) (k, l) =
      ∑ p, ∑ q, Pr k p * Pr l q * rdm2 x (i, j) (p, q) := by
    intro i j k l
    rw [rdm2_eq_inner]
    dsimp only
    rw [annOp_decomp hPr hPP hx k, map_sum]
    simp only [map_smul]
    rw [Finset.sum_congr rfl fun p _ => by rw [annOp_decomp hPr hPP (supp_annOp hx p) l]]
    simp only [inner_sum, inner_smul_right, Finset.mul_sum, rdm2_eq_inner, mul_assoc]
  ext ⟨k, l⟩ ⟨i, j⟩
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
  exact (hD i j k l).symm

private lemma numTotOp_coreStr {N : ℕ} {x : Fock M} (hx : numTotOp x = (N : ℂ) • x) :
    ∀ (n : ℕ) (ξ : Fin n → Fin M → ℂ), numTotOp (toFockCLM (List.ofFn fun a => creV (ξ a)).prod x) =
      ((N + n : ℕ) : ℂ) • toFockCLM (List.ofFn fun a => creV (ξ a)).prod x := by
  intro n
  induction n with
  | zero => intro ξ; simpa using hx
  | succ n ih =>
    intro ξ
    rw [coreStr_succ, numTotOp_creV (ih fun a => ξ a.succ)]
    rfl

private lemma sum_eq_trace₁ (F γ : Matrix (Fin M) (Fin M) ℂ) :
    ∑ i, ∑ j, F i j * γ i j = (F * γᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

private lemma sum_eq_trace₂ (V D : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * D (i, j) (k, l) = (V * Dᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma trace_sandwich {ι : Type*} [Fintype ι] {Pr G : Matrix ι ι ℂ} (F : Matrix ι ι ℂ)
    (h1 : Pr * G = G) (h2 : G * Pr = G) : (Pr * F * Pr * G).trace = (F * G).trace := by
  calc (Pr * F * Pr * G).trace = (Pr * (F * (Pr * G))).trace := by simp only [Matrix.mul_assoc]
    _ = (F * (Pr * G) * Pr).trace := Matrix.trace_mul_comm _ _
    _ = (F * G).trace := by rw [h1, Matrix.mul_assoc, h2]

private lemma right_of_left {ι : Type*} [Fintype ι] {Pr G : Matrix ι ι ℂ} (hPr : Pr.IsHermitian)
    (hG : G.IsHermitian) (h : Pr * G = G) : G * Pr = G := by
  have := congrArg conjTranspose h
  rwa [conjTranspose_mul, hG.eq, hPr.eq] at this

private lemma norm_one_of_inner {x : Fock M} (h : inner ℂ x x = 1) : ‖x‖ = 1 := by
  have h2 : ‖x‖ ^ 2 = 1 := by rw [@norm_sq_eq_re_inner ℂ, h, RCLike.one_re]
  nlinarith [norm_nonneg x]

end FockLevel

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
  intro Ψ Γ
  have hn : inner ℂ Φ Φ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΦ]; simp
  obtain ⟨i1, i2, i3⟩ := frozen_core_aux h V Φ hn n ξ hξ hΦξ
  refine ⟨?_, i2, ?_, ?_⟩
  · exact norm_one_of_inner i1
  · intro N hN
    exact ⟨norm_one_of_inner i1, numTotOp_coreStr hN.2 n ξ⟩
  · rw [i3, energy_eq_rdm, energy_eq_rdm, ← linear_eq_fockMat]
    ring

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
  have hx : ∀ w, Pr *ᵥ w = 0 → toFockCLM (annV w) Φ = 0 := fun w hw =>
    annV_zero_of_supp hPr hΦ hw
  refine ⟨hx, ?_⟩
  have hK : ((Pr ⊗ₖ Pr)).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_kronecker, hPr.eq]
  have hG : ((rdm1 Φ)ᵀ).IsHermitian := (rdm1_isHermitian Φ).transpose
  have hD : ((rdm2 Φ)ᵀ).IsHermitian := (rdm2_isHermitian Φ).transpose
  have k1 := kron_rdm2 hPr hPP hx
  rw [energy_eq_rdm, energy_eq_rdm, sum_eq_trace₁, sum_eq_trace₁, sum_eq_trace₂, sum_eq_trace₂,
    trace_sandwich F hΦ (right_of_left hPr hG hΦ),
    trace_sandwich V k1 (right_of_left hK hD k1)]

private lemma fock_reindex {M : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin M)
    (h Q : Matrix ι ι ℂ) (V : Matrix (ι × ι) (ι × ι) ℂ)
    (hV : ∀ p q r s, V (p, q) (r, s) = V (q, p) (s, r)) :
    fockMat (h.submatrix e.symm e.symm) (V.submatrix (Prod.map e.symm e.symm) (Prod.map e.symm e.symm))
      (Q.submatrix e.symm e.symm)ᵀ =
    (h + Matrix.of (fun p r => ∑ q, ∑ s, V (p, q) (r, s) * Q s q)
      - Matrix.of (fun p s => ∑ q, ∑ r, V (p, q) (r, s) * Q r q)).submatrix e.symm e.symm := by
  ext a b
  simp only [fockMat, of_apply, submatrix_apply, transpose_apply, Prod.map_apply]
  simp only [← e.sum_comp, Equiv.symm_apply_apply]
  rw [Matrix.sub_apply, Matrix.add_apply, of_apply, of_apply, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hV q (e.symm a) s (e.symm b), hV q (e.symm a) (e.symm b) s]
  ring

private lemma ecore_reindex {M : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin M)
    (h Q : Matrix ι ι ℂ) (V : Matrix (ι × ι) (ι × ι) ℂ) :
    ∑ i, ∑ j, h.submatrix e.symm e.symm i j * (Q.submatrix e.symm e.symm)ᵀ i j +
      pairForm (V.submatrix (Prod.map e.symm e.symm) (Prod.map e.symm e.symm))
        (Q.submatrix e.symm e.symm)ᵀ (Q.submatrix e.symm e.symm)ᵀ =
    (h * Q).trace + 2⁻¹ * ((Matrix.of (fun p r => ∑ q, ∑ s, V (p, q) (r, s) * Q s q)
      - Matrix.of (fun p s => ∑ q, ∑ r, V (p, q) (r, s) * Q r q)) * Q).trace := by
  simp only [pairForm, submatrix_apply, transpose_apply, Prod.map_apply, trace,
    diag_apply, Matrix.mul_apply]
  simp only [← e.sum_comp, Equiv.symm_apply_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.sub_apply, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  · rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring

private lemma onb_dot₄ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i j : ι) :
    star ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma dot_comp_equiv₄ {M : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin M) (f g : ι → ℂ) :
    star (f ∘ e.symm) ⬝ᵥ (g ∘ e.symm) = star f ⬝ᵥ g := by
  simp only [dotProduct, Pi.star_apply, Function.comp]
  exact Equiv.sum_comp e.symm (fun x => star (f x) * g x)

private lemma submatrix_mul₃ {ι κ : Type*} [Fintype ι] [Fintype κ] (X Y Z : Matrix κ κ ℂ)
    (g : ι ≃ κ) : X.submatrix g g * Y.submatrix g g * Z.submatrix g g = (X * Y * Z).submatrix g g := by
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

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
  intro ev u f Q PS J K eP H Hemb Ecore γ σ Φ hΦ hsupp Ψ
  obtain ⟨hPSh, hPSi, -, -, -, -, -⟩ := impurity_projector (𝕜 := ℂ) P hP hidem
  have hocc := core_orbital_occupied (𝕜 := ℂ) P hP hidem
  set ξ : Fin (Fintype.card {i : E // ev i = 1}) → Fin M → ℂ := fun k => u (σ k) ∘ e.symm with hξdef
  set Pm := PS.submatrix e.symm e.symm with hPmdef
  have hPm : Pm.IsHermitian := hPSh.submatrix e.symm
  have hPmi : Pm * Pm = Pm := by rw [hPmdef, submatrix_mul_equiv, hPSi]
  have hγ : (rdm1 Φ)ᵀ = (γ Φ).submatrix e.symm e.symm := by
    ext a b; simp [γ]
  have hsupp' : Pm * (rdm1 Φ)ᵀ = (rdm1 Φ)ᵀ := by
    rw [hγ, hPmdef, submatrix_mul_equiv, hsupp]
  have hcore : ∀ c : {i : E // ev i = 1}, PS *ᵥ u c = 0 := by
    intro c
    rw [sum_vecMulVec_mulVec']
    refine Finset.sum_eq_zero fun s _ => ?_
    have h0 := (hocc c c.2).2 (f s) (Submodule.subset_span ⟨s, rfl⟩)
    have h1 : star (f s) ⬝ᵥ u c = star (star (u c) ⬝ᵥ f s) := by
      simp [dotProduct, mul_comm]
    rw [h1, h0, star_zero, zero_smul]
  have hann : ∀ k, toFockCLM (annV (ξ k)) Φ = 0 := by
    intro k
    refine annV_zero_of_supp hPm hsupp' ?_
    rw [hPmdef, submatrix_mulVec_equiv]
    have : (ξ k ∘ ⇑e.symm.symm) = u (σ k) := by
      funext x; simp [hξdef]
    rw [this, hcore, Pi.zero_comp]
  have hon : ∀ a b, star (ξ a) ⬝ᵥ ξ b = if a = b then 1 else 0 := by
    intro a b
    rw [hξdef]
    dsimp only
    rw [dot_comp_equiv₄]
    simp only [u, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
      Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have := onb_dot₄ (hP.submatrix Sum.inr).eigenvectorBasis (σ a) (σ b)
    simp only [dotProduct, Pi.star_apply] at this
    rw [this]
    simp only [Subtype.coe_inj, σ.injective.eq_iff]
  obtain ⟨n1, r1, num1, en1⟩ := frozen_core_energy ξ hon Φ hΦ hann (h.submatrix e.symm e.symm)
    (V.submatrix eP eP)
  have hΓ : ∑ k, vecMulVec (star (ξ k)) (ξ k) = (Q.submatrix e.symm e.symm)ᵀ := by
    ext a b
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, transpose_apply, submatrix_apply,
      Q, hξdef, Function.comp]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨n1, ?_, num1, ?_⟩
  · change (rdm1 Ψ)ᵀ.submatrix e e = (rdm1 Φ)ᵀ.submatrix e e + Q
    rw [r1, hΓ]
    ext x y
    simp
  · obtain ⟨-, hproj⟩ := energy_projected_of_support Pm hPm hPmi Φ hsupp'
      (fockMat (h.submatrix e.symm e.symm) (V.submatrix eP eP) (Q.submatrix e.symm e.symm)ᵀ)
      (V.submatrix eP eP)
    change _ = _ at en1
    rw [hΓ] at en1
    change inner ℂ Ψ (toFockCLM (ham (h.submatrix e.symm e.symm) (V.submatrix eP eP)) Ψ) = _
    rw [en1, ecore_reindex, hproj, fock_reindex e h Q V hV, hPmdef, submatrix_mul₃]
    have hk : (PS.submatrix e.symm e.symm ⊗ₖ PS.submatrix e.symm e.symm) =
        (PS ⊗ₖ PS).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm) := rfl
    rw [hk, show V.submatrix eP eP = V.submatrix (e.symm.prodCongr e.symm)
      (e.symm.prodCongr e.symm) from rfl, submatrix_mul₃]
    rfl

end Coelestis.Embedding
