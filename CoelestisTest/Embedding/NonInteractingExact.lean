import Coelestis.Embedding.NonInteractingExact

/-!
# Tests for EM-03 · DMET is exact for non-interacting systems

1. **The hypotheses can hold together** (the statements are not vacuous):
   * matrix level (EM-03.1 to EM-03.5): the two-site tight-binding dimer, one fragment site and one
     environment site, `h = [[0, −1], [−1, 0]]`, with its bonding orbital `(|A⟩ + |E⟩)/√2` filled,
     `P = ½ [[1, 1], [1, 1]]`, and Fermi level `μ = 0` (orbital energies `−1` and `+1`, gap 2);
   * Fock-space level (EM-03.6): two spin orbitals, both filled, `|{0, 1}⟩`, with `P = 1` and
     `h = −1` (no empty orbitals, so the strict-gap condition is vacuous but the statement is
     still informative: the embedding problem must return the identity density matrix).
2. **Known answers** for the dimer:
   * EM-03.1: the non-interacting ground-state energy is the bonding orbital energy,
     `tr(h P) = −1`, and every admissible one-electron density matrix has energy `≥ −1`;
   * EM-03.5: there is no core orbital, so every ground state `R` of the embedding problem is the
     exact density matrix, and its fragment entry is `R_AA = ½`.
-/

namespace Coelestis.Embedding.NonInteractingExactTest

open Matrix QM.ManyBody
open scoped ComplexOrder

/-! ### The tight-binding dimer -/

/-- The bonding-orbital projector `½ [[1, 1], [1, 1]]`. -/
noncomputable def Pd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ _ => 1 / 2

/-- The hopping Hamiltonian `[[0, −1], [−1, 0]]`. -/
def hd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun x y => if x = y then 0 else -1

theorem Pd_isHermitian : Pd.IsHermitian := by
  ext i j; simp [Pd, conjTranspose_apply]

theorem Pd_idem : Pd * Pd = Pd := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Pd]
  norm_num

theorem hd_isHermitian : hd.IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [hd]

/-- `h P = −P = P h`. -/
theorem hd_mul_Pd : hd * Pd = -Pd := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases i with i | i <;> fin_cases i <;> simp [hd, Pd]

theorem Pd_mul_hd : Pd * hd = -Pd := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases j with j | j <;> fin_cases j <;> simp [hd, Pd]

theorem hd_comm : hd * Pd = Pd * hd := by rw [hd_mul_Pd, Pd_mul_hd]

private lemma Pd_mulVec (v : Fin 1 ⊕ Fin 1 → ℝ) (x : Fin 1 ⊕ Fin 1) :
    (Pd *ᵥ v) x = (v (Sum.inl 0) + v (Sum.inr 0)) / 2 := by
  simp [Pd, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

private lemma hd_quad (v : Fin 1 ⊕ Fin 1 → ℝ) :
    star v ⬝ᵥ (hd *ᵥ v) = -2 * (v (Sum.inl 0) * v (Sum.inr 0)) := by
  simp [hd, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

private lemma dot_self (v : Fin 1 ⊕ Fin 1 → ℝ) :
    star v ⬝ᵥ v = v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type]
  ring

/-- Occupied orbitals (`P v = v`) have energy `≤ 0`. -/
theorem hd_occ : ∀ v, Pd *ᵥ v = v →
    RCLike.re (star v ⬝ᵥ (hd *ᵥ v)) ≤ (0 : ℝ) * RCLike.re (star v ⬝ᵥ v) := by
  intro v hv
  have h1 := congrFun hv (Sum.inl 0)
  have h2 := congrFun hv (Sum.inr 0)
  rw [Pd_mulVec] at h1 h2
  have he : v (Sum.inl 0) = v (Sum.inr 0) := by linarith
  simp only [RCLike.re_to_real, hd_quad, zero_mul, he]
  nlinarith [sq_nonneg (v (Sum.inr 0))]

/-- Nonzero empty orbitals (`P w = 0`) have energy `> 0`. -/
theorem hd_vir : ∀ w, Pd *ᵥ w = 0 → w ≠ 0 →
    (0 : ℝ) * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (hd *ᵥ w)) := by
  intro w hw hne
  have h1 := congrFun hw (Sum.inl 0)
  rw [Pd_mulVec] at h1
  have he : w (Sum.inr 0) = -w (Sum.inl 0) := by simp at h1; linarith
  have hne' : w (Sum.inl 0) ≠ 0 := by
    intro h0
    apply hne
    funext x
    rcases x with x | x <;> fin_cases x
    · exact h0
    · simp [he, h0]
  simp only [RCLike.re_to_real, hd_quad, zero_mul, he]
  have := sq_pos_of_ne_zero hne'
  nlinarith

/-- Test 1a: the hypotheses of EM-03.1 to EM-03.5 hold together. -/
example : ∃ (P h : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (μ : ℝ), P.IsHermitian ∧
    P * P = P ∧ h.IsHermitian ∧ h * P = P * h ∧
    (∀ v, P *ᵥ v = v → RCLike.re (star v ⬝ᵥ (h *ᵥ v)) ≤ μ * RCLike.re (star v ⬝ᵥ v)) ∧
    (∀ w, P *ᵥ w = 0 → w ≠ 0 →
      μ * RCLike.re (star w ⬝ᵥ w) < RCLike.re (star w ⬝ᵥ (h *ᵥ w))) :=
  ⟨Pd, hd, 0, Pd_isHermitian, Pd_idem, hd_isHermitian, hd_comm, hd_occ, hd_vir⟩

/-- Test 2a (known answer, EM-03.1): the ground-state energy is the bonding energy `−1`, and no
admissible one-electron density matrix goes below it. -/
example : (hd * Pd).trace = -1 ∧ ∀ R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
    R.PosSemidef → (1 - R).PosSemidef → R.trace = 1 → -1 ≤ (hd * R).trace := by
  have htr : (hd * Pd).trace = -1 := by
    rw [hd_mul_Pd, trace_neg]
    simp [Pd, trace]
  refine ⟨htr, fun R hR hR1 hRtr => ?_⟩
  have hPtr : Pd.trace = 1 := by simp [Pd, trace]
  have h := ((aufbau_unique_ground_state Pd Pd_isHermitian Pd_idem hd hd_isHermitian hd_comm 0
    hd_occ hd_vir).2.2 R hR hR1 (by rw [hRtr, hPtr])).1
  simpa [htr] using h

/-- The single eigenvalue of `P_EE = [½]` is `½`: no core orbital. -/
theorem Pd_eigenvalue (i : Fin 1) : (Pd_isHermitian.submatrix Sum.inr).eigenvalues i = 1 / 2 := by
  have h := (Pd_isHermitian.submatrix Sum.inr).eigenvalues_mem_spectrum_real i
  have hEE : Pd.submatrix Sum.inr Sum.inr =
      algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Pd, algebraMap_matrix_apply]
  generalize (Pd_isHermitian.submatrix Sum.inr).eigenvalues i = x at h ⊢
  rwa [hEE, spectrum.scalar_eq, Set.mem_singleton_iff] at h

/-- Test 2b (known answer, EM-03.5): every ground state `R` of the embedding problem of the dimer
has the exact fragment occupation `R_AA = ½`. -/
example :
    let ev := (Pd_isHermitian.submatrix Sum.inr).eigenvalues
    let u : Fin 1 → Fin 1 ⊕ Fin 1 → ℝ :=
      fun i => Sum.elim 0 ⇑((Pd_isHermitian.submatrix Sum.inr).eigenvectorBasis i)
    let f : Fin 1 ⊕ {i : Fin 1 // ev i ≠ 0 ∧ ev i ≠ 1} → Fin 1 ⊕ Fin 1 → ℝ :=
      Sum.elim (fun a => Pi.single (Sum.inl a) 1) (fun i => u i)
    let PS : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := ∑ s, vecMulVec (f s) (star (f s))
    let adm : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ → Prop := fun R =>
      R.PosSemidef ∧ (1 - R).PosSemidef ∧ PS * R = R ∧ R.trace = Pd.trace -
        (Fintype.card {i : Fin 1 // ev i = 1} : ℝ)
    ∀ R, adm R → (∀ R', adm R' →
        RCLike.re (PS * hd * PS * R).trace ≤ RCLike.re (PS * hd * PS * R').trace) →
      R (Sum.inl 0) (Sum.inl 0) = 1 / 2 := by
  intro ev u f PS adm R hadm hmin
  have h := (dmet_exact_noninteracting Pd Pd_isHermitian Pd_idem hd hd_isHermitian hd_comm 0
    hd_occ hd_vir R hadm hmin).2.1
  have h0 := congrFun (congrFun h 0) 0
  simpa [Pd] using h0

/-! ### Fock-space witness -/

/-- The configuration `|{0, 1}⟩`: both spin orbitals filled. -/
noncomputable def conf₀₁ : Fock 2 := EuclideanSpace.single ({0, 1} : Finset (Fin 2)) 1

/-- Mode `0` is the fragment orbital, mode `1` the environment orbital. -/
def eAE : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

theorem rdm1_conf₀₁ : rdm1 conf₀₁ = 1 := by
  rw [conf₀₁, rdm1_single, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Test 1b: the hypotheses of `impurity_determinant_ground_state` hold together, with
`P = 1`, `h = −1`, `μ = 0`. -/
example : IsNState 2 conf₀₁ ∧ rdm1 conf₀₁ * rdm1 conf₀₁ = rdm1 conf₀₁ ∧
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).IsHermitian ∧
    (rdm1 conf₀₁)ᵀ.submatrix eAE eAE = 1 ∧
    (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).IsHermitian ∧
    (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * 1 = 1 * -1 ∧
    (∀ v : Fin 1 ⊕ Fin 1 → ℂ, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *ᵥ v = v →
      RCLike.re (star v ⬝ᵥ ((-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *ᵥ v)) ≤
        (0 : ℝ) * RCLike.re (star v ⬝ᵥ v)) ∧
    (∀ w : Fin 1 ⊕ Fin 1 → ℂ, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *ᵥ w = 0 →
      w ≠ 0 → (0 : ℝ) * RCLike.re (star w ⬝ᵥ w) <
        RCLike.re (star w ⬝ᵥ ((-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *ᵥ w))) := by
  refine ⟨?_, by rw [rdm1_conf₀₁, one_mul], isHermitian_one, ?_, isHermitian_one.neg,
    by rw [mul_one, one_mul], ?_, ?_⟩
  · have h := isNState_single (M := 2) ({0, 1} : Finset (Fin 2))
    rwa [Finset.card_pair (by decide)] at h
  · rw [rdm1_conf₀₁, transpose_one, submatrix_one_equiv]
  · intro v _
    rw [neg_mulVec, one_mulVec, dotProduct_neg, map_neg, zero_mul, neg_nonpos]
    simpa using (PosSemidef.one (n := Fin 1 ⊕ Fin 1) (R := ℂ)).re_dotProduct_nonneg v
  · intro w hw hne
    rw [one_mulVec] at hw
    exact absurd hw hne

end Coelestis.Embedding.NonInteractingExactTest
