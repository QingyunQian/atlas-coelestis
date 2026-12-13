import Coelestis.Embedding.InteractingBath
import QM.ManyBody.Wavefunction.SlaterCondon

/-!
# Tests for EM-04 · Interacting-bath embedding Hamiltonian

1. **Known answer (EM-04.1).** Two spin orbitals with energies `ε₀ = −1`, `ε₁ = −2` and a direct
   Coulomb repulsion `U = 5` between them (`⟨01|01⟩ = ⟨10|10⟩ = 5`, all other integrals `0`).
   Freeze orbital `1` as the core and put one electron in orbital `0`, `Φ = |{0}⟩`. The product
   `Ψ = c₁† |{0}⟩` is the two-electron determinant, whose energy is `ε₀ + ε₁ + U = 2`. EM-04.1
   computes it as `E_core + ⟨Φ, H_emb Φ⟩ = ε₁ + (ε₀ + U) = −2 + 4`: the core orbital contributes
   its own energy and shifts the energy of orbital `0` by its Coulomb potential `U`.
2. **The hypotheses of EM-04.3 can hold with a nonempty core and nonzero integral matrix.** One
   fragment and one environment orbital, `P = diag(0, 1)` (the environment orbital is occupied),
   all two-electron integrals equal to `1` (symmetric and nonzero). This choice yields a zero
   fermionic two-body operator; the example does not test a nonzero interaction energy. The environment block of `P`
   has eigenvalue `1`, so there is exactly one core orbital, and the vacuum of the embedding space
   is an admissible `Φ`; EM-04.3 then applies.
-/

namespace Coelestis.Embedding.InteractingBathTest

open Matrix QM.ManyBody

/-! ### Known answer: two orbitals with a direct Coulomb repulsion -/

/-- Orbital energies `ε₀ = −1`, `ε₁ = −2`. -/
def h2 : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, -2]

/-- Direct Coulomb integrals `⟨01|01⟩ = ⟨10|10⟩ = 5`, all others zero. -/
def V2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q =>
  if (p = (0, 1) ∧ q = (0, 1)) ∨ (p = (1, 0) ∧ q = (1, 0)) then 5 else 0

/-- The one-electron state `|{0}⟩`. -/
noncomputable def Φ2 : Fock 2 := EuclideanSpace.single {0} 1

/-- The frozen core: orbital `1`. -/
def ξ2 : Fin 1 → Fin 2 → ℂ := fun _ => Pi.single 1 1

theorem ξ2_orthonormal : ∀ a b, star (ξ2 a) ⬝ᵥ ξ2 b = if a = b then 1 else 0 := by
  intro a b
  fin_cases a; fin_cases b
  simp [ξ2, dotProduct, Fin.sum_univ_two]

theorem Φ2_norm : ‖Φ2‖ = 1 := by simp [Φ2]

theorem Φ2_no_core : ∀ a, toFockCLM (annV (ξ2 a)) Φ2 = 0 := by
  intro a
  rw [ξ2, ← ann_eq_annV, Φ2, EuclideanSpace.single, PiLp.single, toEuclideanCLM_toLp,
    ann_mulVec_single]
  simp

theorem Φ2_isNState : IsNState 1 Φ2 := by
  unfold Φ2
  simpa using isNState_single ({0} : Finset (Fin 2))

theorem rdm2_Φ2 : rdm2 Φ2 = 0 := by
  ext p q
  rw [rdm2_eq_inner]
  have h1 : ∀ s : Finset (Fin 2), s.card ≠ 0 → annOp q.1 Φ2 s = 0 := fun s hs =>
    annOp_apply_eq_zero (fun t ht => isNState_apply_eq_zero Φ2_isNState ht) q.1 (by omega)
  have h2 : annOp q.2 (annOp q.1 Φ2) = 0 := by
    ext t
    exact annOp_apply_eq_zero h1 q.2 (by omega)
  rw [h2, inner_zero_right]
  rfl

/-- **Known answer.** The two-electron determinant `c₁† |{0}⟩` has energy `ε₀ + ε₁ + U = 2`,
obtained from EM-04.1 as `E_core + ⟨Φ, H_emb Φ⟩ = −2 + 4`. -/
theorem known_answer :
    inner ℂ (toFockCLM (List.ofFn fun a => creV (ξ2 a)).prod Φ2)
      (toFockCLM (ham h2 V2) (toFockCLM (List.ofFn fun a => creV (ξ2 a)).prod Φ2)) = 2 ∧
    (∑ i, ∑ j, h2 i j * (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a)) i j +
      pairForm V2 (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a)) (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a))) = -2 ∧
    inner ℂ Φ2 (toFockCLM (ham (fockMat h2 V2 (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a))) V2) Φ2)
      = 4 := by
  obtain ⟨-, -, -, hE⟩ := frozen_core_energy ξ2 ξ2_orthonormal Φ2 Φ2_norm Φ2_no_core h2 V2
  have hc : (∑ i, ∑ j, h2 i j * (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a)) i j +
      pairForm V2 (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a)) (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a))) =
      -2 := by
    simp [h2, V2, ξ2, pairForm, Fin.sum_univ_two, vecMulVec_apply]
  have he : inner ℂ Φ2 (toFockCLM (ham (fockMat h2 V2 (∑ a, vecMulVec (star (ξ2 a)) (ξ2 a)))
      V2) Φ2) = 4 := by
    rw [energy_eq_rdm, rdm2_Φ2, Φ2, rdm1_single]
    simp [fockMat, h2, V2, ξ2, Fin.sum_univ_two, vecMulVec_apply]
    norm_num
  refine ⟨?_, hc, he⟩
  rw [hE, hc, he]
  norm_num

/-- The constructed product is the occupied two-orbital configuration up to sign. -/
theorem product_is_det : toFockCLM (List.ofFn fun a => creV (ξ2 a)).prod Φ2 =
    -QM.ManyBody.det ({0, 1} : Finset (Fin 2)) := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have hv : creV (ξ2 0) = cre (1 : Fin 2) := by simp [ξ2, creV]
  rw [hv, Φ2, EuclideanSpace.single, PiLp.single, toEuclideanCLM_toLp, cre_mulVec_single]
  simp only [jwSign, below, QM.ManyBody.det, EuclideanSpace.single]
  have hc : ({x ∈ ({0} : Finset (Fin 2)) | x < 1}).card = 1 := by decide
  have hs : ({1, 0} : Finset (Fin 2)) = {0, 1} := by decide
  simp only [Finset.mem_singleton, one_ne_zero, not_false_eq_true, ite_true, hc, hs, pow_one,
    neg_one_smul]
  rfl

/-- Direct Slater–Condon evaluation, independent of EM-04.1. -/
theorem direct_energy : inner ℂ (QM.ManyBody.det ({0, 1} : Finset (Fin 2)))
    (toFockCLM (ham h2 V2) (QM.ManyBody.det ({0, 1} : Finset (Fin 2)))) = 2 := by
  rw [QM.ManyBody.slaterCondon_diag]
  norm_num [h2, V2]

/-- The EM-04.1 product energy, checked without using EM-04.1. -/
example : inner ℂ (toFockCLM (List.ofFn fun a => creV (ξ2 a)).prod Φ2)
    (toFockCLM (ham h2 V2) (toFockCLM (List.ofFn fun a => creV (ξ2 a)).prod Φ2)) = 2 := by
  rw [product_is_det]
  simpa using direct_energy

/-! ### Non-vacuity of EM-04.3: a nonempty core and a nonzero integral matrix -/

/-- `P = diag(0, 1)`: the fragment orbital is empty, the environment orbital occupied. -/
def Pw : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := diagonal (Sum.elim (fun _ => 0) (fun _ => 1))

theorem Pw_isHermitian : Pw.IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Pw, conjTranspose_apply]

theorem Pw_idem : Pw * Pw = Pw := by
  rw [Pw, diagonal_mul_diagonal]
  congr 1
  funext x
  rcases x with x | x <;> simp

/-- All two-electron integrals equal to `1`. -/
def Vw : Matrix ((Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1)) ℂ :=
  Matrix.of fun _ _ => 1

theorem Vw_symm : ∀ p q r s, Vw (p, q) (r, s) = Vw (q, p) (s, r) := fun _ _ _ _ => rfl

theorem Vw_ne_zero : Vw ≠ 0 := by
  intro h
  have := congrFun (congrFun h (Sum.inl 0, Sum.inl 0)) (Sum.inl 0, Sum.inl 0)
  simp [Vw] at this

/-- The environment block of `P` has the single eigenvalue `1`: exactly one core orbital. -/
theorem card_core :
    Fintype.card {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i = 1} = 1 := by
  have ht := (Pw_isHermitian.submatrix Sum.inr).trace_eq_sum_eigenvalues
  have h0 : (Pw_isHermitian.submatrix Sum.inr).eigenvalues 0 = 1 := by
    simp [Pw, Matrix.trace] at ht
    exact_mod_cast ht.symm
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨0, h0⟩, fun ⟨i, _⟩ => Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- The vacuum: a normalized state with zero density matrix (trivially supported on `S`). -/
noncomputable def vac2 : Fock (1 + 1) := EuclideanSpace.single ∅ 1

theorem vac2_norm : ‖vac2‖ = 1 := by simp [vac2]

theorem rdm1_vac2 : rdm1 vac2 = 0 := by
  rw [vac2, rdm1_single]
  ext i j
  simp

/-- **Non-vacuity of EM-04.3.** For `P = diag(0, 1)` and all-ones integrals (nonzero), there is
exactly one core orbital, and the vacuum of the embedding space with the unique ordering of the
core satisfies every hypothesis of EM-04.3 (for any one-body `h`, see the example below). -/
theorem interacting_bath_nonvacuous :
    Vw ≠ 0 ∧
    Fintype.card {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i = 1} = 1 ∧
    ∃ (_σ : Fin (Fintype.card {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i = 1})
        ≃ {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i = 1}) (Φ : Fock (1 + 1)),
      ‖Φ‖ = 1 ∧ rdm1 Φ = 0 :=
  ⟨Vw_ne_zero, card_core, (Fintype.equivFin _).symm, vac2, vac2_norm, rdm1_vac2⟩

/-- EM-04.3 applied to this instance (all hypotheses discharged). -/
example (h : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) :=
  interacting_bath_embedding finSumFinEquiv Pw Pw_isHermitian Pw_idem h Vw Vw_symm
    (Fintype.equivFin _).symm vac2 vac2_norm (by simp [rdm1_vac2])

/-- The occupied fragment state is supported in the embedding space. -/
theorem Φ2_supported :
    (∑ s : (Fin 1 ⊕ {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
          (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 1}),
       vecMulVec ((Sum.elim (fun a : Fin 1 => Pi.single (Sum.inl a) (1 : ℂ))
         (fun i : {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 0 ∧ (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 1} => Sum.elim 0 ⇑((Pw_isHermitian.submatrix Sum.inr).eigenvectorBasis i.val))) s)
        (star ((Sum.elim (fun a : Fin 1 => Pi.single (Sum.inl a) (1 : ℂ))
         (fun i : {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 0 ∧ (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 1} => Sum.elim 0 ⇑((Pw_isHermitian.submatrix Sum.inr).eigenvectorBasis i.val))) s))) *
      (rdm1 Φ2)ᵀ.submatrix finSumFinEquiv finSumFinEquiv =
      (rdm1 Φ2)ᵀ.submatrix finSumFinEquiv finSumFinEquiv := by
  have hev : ∀ i : Fin 1, (Pw_isHermitian.submatrix Sum.inr).eigenvalues i = 1 := by
    intro i
    have ht := (Pw_isHermitian.submatrix Sum.inr).trace_eq_sum_eigenvalues
    fin_cases i
    simp [Pw, Matrix.trace] at ht
    exact_mod_cast ht.symm
  let : IsEmpty {i : Fin 1 // (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
          (Pw_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 1} :=
    ⟨fun i => i.property.2 (hev i.val)⟩
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_empty, add_zero, Fin.sum_univ_one, Sum.elim_inl]
  rw [Φ2, rdm1_single, diagonal_transpose]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, vecMulVec_apply, finSumFinEquiv, Sum.elim]

/-- The direct Coulomb integral transported to the fragment/environment labelling. -/
def Vphysical : Matrix ((Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1)) ℂ :=
  V2.submatrix (Prod.map finSumFinEquiv finSumFinEquiv) (Prod.map finSumFinEquiv finSumFinEquiv)

theorem Vphysical_symm : ∀ p q r s, Vphysical (p, q) (r, s) = Vphysical (q, p) (s, r) := by
  intro p q r s
  rcases p with p | p <;> rcases q with q | q <;> rcases r with r | r <;> rcases s with s | s <;>
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> norm_num [Vphysical, V2, finSumFinEquiv]

/-- EM-04.3 applies to a filled fragment and a nonzero physical two-body interaction. -/
example (h : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) :=
  interacting_bath_embedding finSumFinEquiv Pw Pw_isHermitian Pw_idem h Vphysical Vphysical_symm
    (Fintype.equivFin _).symm Φ2 Φ2_norm Φ2_supported

end Coelestis.Embedding.InteractingBathTest
