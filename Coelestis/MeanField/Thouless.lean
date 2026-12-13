import QM.ManyBody.Wavefunction.Brillouin
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Coelestis.ManyBody.SlaterIdempotent

/-!
# MF-06 · Thouless theorem (proof)

Proofs of the statements in `CoelestisStatements/MeanField/Thouless.lean`, under the same names, on
top of the vendored `lean_dft` second-quantization library (`QM.ManyBody`) and MB-07
(`Coelestis.ManyBody.SlaterIdempotent`).

**Proof sketch.**

1. With the CAR, `E_ai c†(φ) = c†(φ) E_ai + φ_i c_a†` for `E_ai = c_a† c_i` (`a` virtual, `i`
   occupied, so `a ≠ i`). Hence `E_ai² = 0`, the `E_ai` commute, `exp(s E_ai) = 1 + s E_ai` (the
   exponential series stops), and `exp(T₁) = Π_{ai} (1 + t_ai E_ai)` in any order
   (`Matrix.exp_add_of_commute`).
2. `(1 + s E_ai) c†(φ) = c†(φ + s φ_i e_a) (1 + s E_ai)` and `(1 + s E_ai)|∅⟩ = |∅⟩`, so each factor
   maps a creation string to the string of the orbitals `φ_k + s φ_k(i) e_a`. A factor changes only
   virtual coefficients, so after all factors `e_k ↦ e_k + Σ_a t_ak e_a`:
   `exp(T₁)|Φ₀⟩ = c†(φ̃₀) ⋯ c†(φ̃_{N-1})|∅⟩` with the Thouless orbitals `φ̃_k`.
3. A creation string is multilinear and alternating: `c†(Σ_j A_j0 ψ_j) ⋯ |∅⟩ = det A · c†(ψ₀) ⋯ |∅⟩`
   (compare coefficients on each configuration `|s⟩` with `strV_overlap` and `det_mul`). Since
   `φ_b = Σ_j (C_occ)_jb φ̃_j` for `t = C_vir C_occ⁻¹`, `c†(φ₀) ⋯ |∅⟩ = det C_occ · exp(T₁)|Φ₀⟩`.
4. Uniqueness: `⟨Φ₀ | exp(T₁) Φ₀⟩ = 1` fixes the prefactor, and the overlap of `exp(T₁)|Φ₀⟩`
   with the singly substituted determinant `Φ_i^a` is `t_ai` (a determinant of the identity with one row
   replaced).
5. States: MB-07.2 turns a normalized state with idempotent `γ` into a creation string; for the
   converse the Thouless orbitals are linearly independent, Gram–Schmidt gives orthonormal orbitals
   with the same span, step 3 gives the prefactor, and MB-07.1 gives `IsNState` and `γ² = γ`.
-/

namespace Coelestis.MeanField

open Matrix QM.ManyBody

/-- The occupied reference orbitals `e_i`, `i ∈ occ = {0, …, N-1}`, in `N + V` spin orbitals. -/
noncomputable def refOrb (N V : ℕ) (i : Fin N) : Fin (N + V) → ℂ := Pi.single (Fin.castAdd V i) 1

/-- The reference determinant `|Φ₀⟩ = c₀† c₁† ⋯ c_{N-1}† |∅⟩` (lowest `N` modes occupied). -/
noncomputable def refDet (N V : ℕ) : Finset (Fin (N + V)) → ℂ := strV (refOrb N V)

/-- The single excitation operator `E_ai = c_a† c_i`, virtual `a` (mode `N + a`), occupied `i`. -/
noncomputable def excOp {N V : ℕ} (a : Fin V) (i : Fin N) : FockOp (N + V) :=
  cre (Fin.natAdd N a) * ann (Fin.castAdd V i)

/-- The single-excitation cluster operator `T₁ = Σ_{a,i} t_ai c_a† c_i`. -/
noncomputable def clusterOp {N V : ℕ} (t : Matrix (Fin V) (Fin N) ℂ) : FockOp (N + V) :=
  ∑ a, ∑ i, t a i • excOp a i

/-- The Thouless orbitals `φ̃_i = e_i + Σ_a t_ai e_a`. -/
noncomputable def thoulessOrb {N V : ℕ} (t : Matrix (Fin V) (Fin N) ℂ) (i : Fin N) :
    Fin (N + V) → ℂ :=
  Pi.single (Fin.castAdd V i) 1 + ∑ a, t a i • Pi.single (Fin.natAdd N a) 1

/-- The occupied block `C_occ` of the orbital coefficient matrix: `(C_occ)_ib = φ_b(i)`. -/
def occBlock {N V : ℕ} (Φ : Fin N → Fin (N + V) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i b => Φ b (Fin.castAdd V i)

/-- The virtual block `C_vir` of the orbital coefficient matrix: `(C_vir)_ab = φ_b(N + a)`. -/
def virBlock {N V : ℕ} (Φ : Fin N → Fin (N + V) → ℂ) : Matrix (Fin V) (Fin N) ℂ :=
  Matrix.of fun a b => Φ b (Fin.natAdd N a)

variable {N V : ℕ}

/-! ### Excitation operators -/

private lemma castAdd_ne_natAdd (i : Fin N) (a : Fin V) : Fin.castAdd V i ≠ Fin.natAdd N a := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private lemma natAdd_ne_castAdd (i : Fin N) (a : Fin V) : Fin.natAdd N a ≠ Fin.castAdd V i :=
  (castAdd_ne_natAdd i a).symm

private lemma ann_mul_creV {M : ℕ} (i : Fin M) (φ : Fin M → ℂ) :
    ann i * creV φ = φ i • (1 : FockOp M) - creV φ * ann i := by
  have h := annV_mul_creV_add (Pi.single i 1) φ
  rw [← ann_eq_annV] at h
  have hd : star (Pi.single i (1 : ℂ) : Fin M → ℂ) ⬝ᵥ φ = φ i := by
    simp [dotProduct, Pi.single_apply]
  rw [hd] at h
  rw [← h]; abel

/-- `E_ai c†(φ) = c†(φ) E_ai + φ_i c_a†`. -/
private lemma excOp_mul_creV (a : Fin V) (i : Fin N) (φ : Fin (N + V) → ℂ) :
    excOp a i * creV φ = creV φ * excOp a i + φ (Fin.castAdd V i) • cre (Fin.natAdd N a) := by
  unfold excOp
  have h : cre (Fin.natAdd N a) * creV φ = -(creV φ * cre (Fin.natAdd N a)) := by
    rw [creV_mul_cre, neg_neg]
  rw [mul_assoc, ann_mul_creV, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, h, neg_mul, mul_assoc]
  abel

private lemma cre_mul_excOp (a : Fin V) (i : Fin N) :
    cre (Fin.natAdd N a) * excOp a i = 0 := by
  rw [excOp, ← mul_assoc, cre_mul_self, zero_mul]

private lemma ann_mul_cre_ov (i : Fin N) (a : Fin V) :
    ann (Fin.castAdd V i) * cre (Fin.natAdd N a) =
      -(cre (Fin.natAdd N a) * ann (Fin.castAdd V i)) := by
  rw [ann_mul_cre_eq, ite_eq_right_iff.mpr (fun h => absurd h (castAdd_ne_natAdd i a)), zero_sub]

/-- **MF-06.1 (nilpotency).** A single excitation squares to zero: `(c_a† c_i)² = 0` for every
virtual `a` and occupied `i`. -/
theorem excOp_mul_self (a : Fin V) (i : Fin N) : excOp a i * excOp a i = 0 := by
  simp only [excOp, mul_assoc]
  rw [← mul_assoc (ann _), ann_mul_cre_ov]
  simp only [neg_mul, mul_neg, ← mul_assoc, cre_mul_self, zero_mul, neg_zero]

/-- **MF-06.2 (commutation).** Occupied-to-virtual excitations commute:
`[c_a† c_i, c_b† c_j] = 0` for virtual `a, b` and occupied `i, j`. -/
theorem excOp_commute (a b : Fin V) (i j : Fin N) :
    excOp a i * excOp b j = excOp b j * excOp a i := by
  simp only [excOp, mul_assoc]
  rw [← mul_assoc (ann _), ann_mul_cre_ov, ← mul_assoc (ann (Fin.castAdd V j)), ann_mul_cre_ov]
  simp only [neg_mul, mul_neg, mul_assoc, neg_inj]
  rw [← mul_assoc, cre_mul_cre_eq, ann_mul_ann_eq (Fin.castAdd V j)]
  simp only [neg_mul, mul_neg, mul_assoc]

/-- The exponential of a square-zero matrix is `1 + x`. -/
private lemma exp_of_sq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {x : Matrix ι ι ℂ}
    (hx : x * x = 0) : NormedSpace.exp x = 1 + x := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  show ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • x ^ n = 1 + x
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, sq, hx, zero_mul, smul_zero]

/-- **MF-06.3 (the exponential series terminates).** `exp(s c_a† c_i) = 1 + s c_a† c_i`. -/
theorem exp_smul_excOp (s : ℂ) (a : Fin V) (i : Fin N) :
    NormedSpace.exp (s • excOp a i) = 1 + s • excOp a i :=
  exp_of_sq_eq_zero (by rw [smul_mul_smul_comm, excOp_mul_self, smul_zero])

private lemma one_add_mul_creV (s : ℂ) (a : Fin V) (i : Fin N) (φ : Fin (N + V) → ℂ) :
    (1 + s • excOp a i) * creV φ =
      creV (φ + (s * φ (Fin.castAdd V i)) • Pi.single (Fin.natAdd N a) 1) *
        (1 + s • excOp a i) := by
  rw [creV_add, creV_smul, creV_single, add_mul, one_mul, smul_mul_assoc, excOp_mul_creV, mul_add,
    mul_one, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, cre_mul_excOp, smul_add,
    smul_smul]
  simp only [smul_zero, add_zero]
  abel

private lemma excOp_mulVec_vac (a : Fin V) (i : Fin N) :
    excOp a i *ᵥ (vac : Finset (Fin (N + V)) → ℂ) = 0 := by
  rw [excOp, ← mulVec_mulVec, ann_mulVec_vac, mulVec_zero]

private lemma one_add_mulVec_strV (s : ℂ) (a : Fin V) (i : Fin N) :
    ∀ {n : ℕ} (Φ : Fin n → Fin (N + V) → ℂ), (1 + s • excOp a i) *ᵥ strV Φ =
      strV (fun k => Φ k + (s * Φ k (Fin.castAdd V i)) • Pi.single (Fin.natAdd N a) 1)
  | 0, Φ => by
    rw [strV_zero, strV_zero, add_mulVec, smul_mulVec, excOp_mulVec_vac, one_mulVec, smul_zero,
      add_zero]
  | n + 1, Φ => by
    rw [strV_succ, mulVec_mulVec, one_add_mul_creV, ← mulVec_mulVec, one_add_mulVec_strV s a i,
      strV_succ]
    rfl

private lemma exp_sum_mulVec_strV (t : Matrix (Fin V) (Fin N) ℂ) {n : ℕ}
    (S : Finset (Fin V × Fin N)) (Φ : Fin n → Fin (N + V) → ℂ) :
    NormedSpace.exp (∑ p ∈ S, t p.1 p.2 • excOp p.1 p.2) *ᵥ strV Φ =
      strV (fun k => Φ k + ∑ p ∈ S, (t p.1 p.2 * Φ k (Fin.castAdd V p.2)) •
        Pi.single (Fin.natAdd N p.1) 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.sum_insert hq, Matrix.exp_add_of_commute, exp_smul_excOp, ← mulVec_mulVec, ih,
      one_add_mulVec_strV]
    · congr 1
      funext k
      have hocc : (Φ k + ∑ p ∈ S, (t p.1 p.2 * Φ k (Fin.castAdd V p.2)) •
          (Pi.single (Fin.natAdd N p.1) 1 : Fin (N + V) → ℂ)) (Fin.castAdd V q.2) =
          Φ k (Fin.castAdd V q.2) := by
        simp [Finset.sum_apply, castAdd_ne_natAdd]
      rw [hocc, Finset.sum_insert hq]
      abel
    · refine Commute.sum_right _ _ _ fun p _ => ?_
      exact (Commute.smul_left (excOp_commute q.1 p.1 q.2 p.2 : Commute _ _) _).smul_right _

private lemma clusterOp_eq_sum (t : Matrix (Fin V) (Fin N) ℂ) :
    clusterOp t = ∑ p : Fin V × Fin N, t p.1 p.2 • excOp p.1 p.2 := by
  rw [clusterOp, Fintype.sum_prod_type]

/-- **MF-06.4 (exp(T₁) as a finite product).** For any ordering `L` of all pairs `(a, i)` (each
pair exactly once), `exp(T₁) = Π_{(a,i) ∈ L} (1 + t_ai c_a† c_i)`. -/
theorem exp_clusterOp_eq_prod (t : Matrix (Fin V) (Fin N) ℂ) (L : List (Fin V × Fin N))
    (hL : L.Nodup) (hall : ∀ p, p ∈ L) :
    NormedSpace.exp (clusterOp t) = (L.map fun p => 1 + t p.1 p.2 • excOp p.1 p.2).prod := by
  classical
  have hsum : clusterOp t = (L.map fun p => t p.1 p.2 • excOp p.1 p.2).sum := by
    rw [clusterOp_eq_sum, ← List.sum_toFinset _ hL]
    congr 1
    ext p
    simp [hall p]
  rw [hsum]
  clear hsum hL hall
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, Matrix.exp_add_of_commute, exp_smul_excOp, ih, List.map_cons,
      List.prod_cons]
    refine Commute.list_sum_right _ _ fun b hb => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
    exact (Commute.smul_left (excOp_commute q.1 p.1 q.2 p.2 : Commute _ _) _).smul_right _

/-- **MF-06.5 (Thouless state is a determinant of Thouless orbitals).**
`exp(T₁)|Φ₀⟩ = Π_i (c_i† + Σ_a t_ai c_a†)|∅⟩`, the creation string of the orbitals
`e_i + Σ_a t_ai e_a`. -/
theorem exp_clusterOp_mulVec_refDet (t : Matrix (Fin V) (Fin N) ℂ) :
    NormedSpace.exp (clusterOp t) *ᵥ refDet N V = strV (thoulessOrb t) := by
  rw [refDet, clusterOp_eq_sum, exp_sum_mulVec_strV]
  congr 1
  funext k
  rw [thoulessOrb, refOrb, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Fin.castAdd_inj, hj]
  · simp

/-! ### Determinants of linear combinations of orbitals -/

private lemma apply_eq_star_single_dot {M : ℕ} (v : Finset (Fin M) → ℂ) (s : Finset (Fin M)) :
    v s = star (Pi.single s 1 : Finset (Fin M) → ℂ) ⬝ᵥ v := by
  rw [dotProduct, Finset.sum_eq_single s]
  · simp
  · intro u _ hu; simp [hu]
  · simp

/-- `c†(Σ_j A_j0 ψ_j) ⋯ c†(Σ_j A_j,n-1 ψ_j)|∅⟩ = det A · c†(ψ_0) ⋯ c†(ψ_{n-1})|∅⟩`. -/
private lemma strV_comb {M n : ℕ} (ψ : Fin n → Fin M → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    strV (fun b => ∑ j, A j b • ψ j) = A.det • strV ψ := by
  funext s
  by_cases hs : s.card = n
  · have hsingle : (Pi.single s 1 : Finset (Fin M) → ℂ) =
        strV (fun k => Pi.single (s.orderEmbOfFin hs k) (1 : ℂ)) := by
      rw [strV_single, slaterVec_orderEmbOfFin]
    rw [Pi.smul_apply, apply_eq_star_single_dot (strV (fun b => ∑ j, A j b • ψ j)) s,
      apply_eq_star_single_dot (strV ψ) s, hsingle,
      strV_overlap, strV_overlap, smul_eq_mul, mul_comm, ← det_mul]
    congr 1
    ext k b
    simp only [of_apply, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Matrix.mul_apply]
    simp [mul_comm]
  · rw [strV_apply_eq_zero _ hs, Pi.smul_apply, strV_apply_eq_zero _ hs, smul_zero]

/-! ### Overlaps with the reference and singly substituted determinants -/

/-- **MF-06.6 (overlap with the reference).** `⟨Φ₀ | c†(φ₀) ⋯ c†(φ_{N-1})|∅⟩ = det C_occ`; in
particular `⟨Φ₀|Φ⟩ ≠ 0` iff the occupied block of the orbital coefficients is invertible. -/
theorem refDet_overlap (Φ : Fin N → Fin (N + V) → ℂ) :
    star (refDet N V) ⬝ᵥ strV Φ = (occBlock Φ).det := by
  rw [refDet, strV_overlap]
  congr 1
  ext i b
  simp [refOrb, occBlock, dotProduct, Pi.single_apply]

private lemma occBlock_thoulessOrb (t : Matrix (Fin V) (Fin N) ℂ) :
    occBlock (thoulessOrb t) = 1 := by
  ext i b
  simp [occBlock, thoulessOrb, Finset.sum_apply, castAdd_ne_natAdd, Matrix.one_apply,
    Pi.single_apply,    Fin.castAdd_inj]

private lemma refDet_overlap_thoulessOrb (t : Matrix (Fin V) (Fin N) ℂ) :
    star (refDet N V) ⬝ᵥ strV (thoulessOrb t) = 1 := by
  rw [refDet_overlap, occBlock_thoulessOrb, det_one]

/-- Orbitals of the singly substituted determinant `Φ_i^a` (occupied `i` replaced by virtual
`a`). -/
private noncomputable def excOrb (a : Fin V) (i : Fin N) : Fin N → Fin (N + V) → ℂ :=
  Function.update (refOrb N V) i (Pi.single (Fin.natAdd N a) 1)

private lemma excOrb_overlap_thoulessOrb (t : Matrix (Fin V) (Fin N) ℂ) (a : Fin V) (i : Fin N) :
    star (strV (excOrb a i)) ⬝ᵥ strV (thoulessOrb t) = t a i := by
  rw [strV_overlap]
  have hM : (Matrix.of fun k b => star (excOrb a i k) ⬝ᵥ thoulessOrb t b) =
      (1 : Matrix (Fin N) (Fin N) ℂ).updateRow i
        (∑ k, t a k • (1 : Matrix (Fin N) (Fin N) ℂ) k) := by
    ext k b
    by_cases hk : k = i
    · subst hk
      simp [excOrb, thoulessOrb, dotProduct, Pi.single_apply, Finset.sum_apply, Matrix.one_apply,
        natAdd_ne_castAdd, Fin.natAdd_inj]
    · simp [excOrb, refOrb, thoulessOrb, hk, dotProduct, Pi.single_apply, Finset.sum_apply,
        Matrix.one_apply, castAdd_ne_natAdd, Fin.castAdd_inj]
  rw [hM, det_updateRow_sum, det_one, smul_eq_mul, mul_one]

/-! ### Thouless' theorem -/

private lemma orb_decomp (Φ : Fin N → Fin (N + V) → ℂ) (hdet : (occBlock Φ).det ≠ 0) :
    Φ = fun b => ∑ j, Φ b (Fin.castAdd V j) • thoulessOrb (virBlock Φ * (occBlock Φ)⁻¹) j := by
  have hinv : (occBlock Φ)⁻¹ * occBlock Φ = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  funext b x
  refine Fin.addCases (fun i => ?_) (fun a => ?_) x
  · simp [thoulessOrb, Finset.sum_apply, Pi.single_apply, castAdd_ne_natAdd, Fin.castAdd_inj]
  · have h : virBlock Φ * (occBlock Φ)⁻¹ * occBlock Φ = virBlock Φ := by
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    have h' := congrFun (congrFun h a) b
    rw [Matrix.mul_apply] at h'
    have hv : Φ b (Fin.natAdd N a) = virBlock Φ a b := rfl
    rw [hv, ← h']
    simp only [thoulessOrb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, natAdd_ne_castAdd, ite_false, Fin.natAdd_inj, mul_ite, mul_one, mul_zero,
      zero_add, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl

/-- **MF-06.7 (Thouless amplitudes).** If `det C_occ ≠ 0`, then
`c†(φ₀) ⋯ c†(φ_{N-1})|∅⟩ = c · exp(T₁(t))|Φ₀⟩` holds exactly for `t = C_vir C_occ⁻¹` and
`c = det C_occ`. -/
theorem thouless_amplitudes (Φ : Fin N → Fin (N + V) → ℂ) (hdet : (occBlock Φ).det ≠ 0)
    (t : Matrix (Fin V) (Fin N) ℂ) (c : ℂ) :
    strV Φ = c • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) ↔
      t = virBlock Φ * (occBlock Φ)⁻¹ ∧ c = (occBlock Φ).det := by
  have hex : strV Φ = (occBlock Φ).det • strV (thoulessOrb (virBlock Φ * (occBlock Φ)⁻¹)) := by
    conv_lhs => rw [orb_decomp Φ hdet]
    exact strV_comb _ (occBlock Φ)
  rw [exp_clusterOp_mulVec_refDet]
  constructor
  · intro h
    have hc : c = (occBlock Φ).det := by
      have := congrArg (star (refDet N V) ⬝ᵥ ·) (hex.symm.trans h)
      simpa [dotProduct_smul, refDet_overlap_thoulessOrb] using this.symm
    subst hc
    refine ⟨?_, rfl⟩
    have h2 : strV (thoulessOrb t) = strV (thoulessOrb (virBlock Φ * (occBlock Φ)⁻¹)) :=
      smul_right_injective _ hdet (h.symm.trans hex)
    ext a i
    have := congrArg (star (strV (excOrb a i)) ⬝ᵥ ·) h2
    simpa [excOrb_overlap_thoulessOrb] using this
  · rintro ⟨rfl, rfl⟩
    exact hex

/-- **MF-06.8 (Thouless theorem).** Every Slater determinant `|Φ⟩ = c†(φ₀) ⋯ c†(φ_{N-1})|∅⟩` with
`⟨Φ₀|Φ⟩ ≠ 0` is `c · exp(T₁)|Φ₀⟩` for a nonzero `c` and a unique amplitude matrix `t`. (The orbitals
need not be orthonormal.) -/
theorem thouless_theorem (Φ : Fin N → Fin (N + V) → ℂ)
    (hOv : star (refDet N V) ⬝ᵥ strV Φ ≠ 0) :
    ∃! t : Matrix (Fin V) (Fin N) ℂ, ∃ c : ℂ, c ≠ 0 ∧
      strV Φ = c • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) := by
  rw [refDet_overlap] at hOv
  refine ⟨virBlock Φ * (occBlock Φ)⁻¹, ⟨(occBlock Φ).det, hOv,
    ((thouless_amplitudes Φ hOv _ _).mpr ⟨rfl, rfl⟩)⟩, ?_⟩
  rintro t ⟨c, -, hc⟩
  exact ((thouless_amplitudes Φ hOv t c).mp hc).1

/-! ### States: normalized determinants and the converse -/

private lemma smul_toLp {M : ℕ} (c : ℂ) (v : Finset (Fin M) → ℂ) :
    c • (WithLp.toLp 2 v : Fock M) = WithLp.toLp 2 (c • v) := rfl

/-- **MF-06.9 (Thouless theorem for normalized determinants).** A normalized `N`-electron state `Ψ`
that is a single determinant (idempotent one-particle density matrix, MB-07) and is not orthogonal
to `|Φ₀⟩` equals `c · exp(T₁)|Φ₀⟩` for a nonzero `c` and a unique `t`. -/
theorem thouless_slater_state {Ψ : Fock (N + V)} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ)
    (hOv : inner ℂ (WithLp.toLp 2 (refDet N V) : Fock (N + V)) Ψ ≠ 0) :
    ∃! t : Matrix (Fin V) (Fin N) ℂ, ∃ c : ℂ, c ≠ 0 ∧
      Ψ = c • WithLp.toLp 2 (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) := by
  obtain ⟨Φ, -, -, c₁, hc₁, rfl⟩ := Coelestis.ManyBody.slater_of_rdm1_idempotent hΨ hIdem
  have hc₁0 : c₁ ≠ 0 := fun h => by rw [h, norm_zero] at hc₁; exact zero_ne_one hc₁
  have hOv' : star (refDet N V) ⬝ᵥ strV Φ ≠ 0 := by
    intro h
    apply hOv
    rw [smul_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [dotProduct_smul, h]
  obtain ⟨t, ⟨c, hc, he⟩, huniq⟩ := thouless_theorem Φ hOv'
  refine ⟨t, ⟨c₁ * c, mul_ne_zero hc₁0 hc, ?_⟩, ?_⟩
  · rw [he, smul_toLp, smul_toLp, smul_smul]
  · rintro t' ⟨c', hc', he'⟩
    refine huniq t' ⟨c₁⁻¹ * c', mul_ne_zero (inv_ne_zero hc₁0) hc', ?_⟩
    have h := congrArg (fun x : Fock (N + V) => c₁⁻¹ • WithLp.ofLp x) he'
    simp only [WithLp.ofLp_smul, smul_smul, inv_mul_cancel₀ hc₁0, one_smul] at h
    exact h

private lemma thoulessOrb_linearIndependent (t : Matrix (Fin V) (Fin N) ℂ) :
    LinearIndependent ℂ
      (fun j => (WithLp.toLp 2 (thoulessOrb t j) : EuclideanSpace ℂ (Fin (N + V)))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun x : EuclideanSpace ℂ (Fin (N + V)) => WithLp.ofLp x (Fin.castAdd V i)) hg
  simpa [thoulessOrb, Finset.sum_apply, Pi.single_apply, castAdd_ne_natAdd, Fin.castAdd_inj]
    using h

/-- **MF-06.10 (converse).** For every `t`, `exp(T₁)|Φ₀⟩ = c · c†(ξ₀) ⋯ c†(ξ_{N-1})|∅⟩` for
orthonormal orbitals `ξ` and some `c ≠ 0`; the rescaled state `c⁻¹ exp(T₁)|Φ₀⟩` is a normalized
`N`-electron state with idempotent one-particle density matrix (a single determinant, MB-07). -/
theorem thouless_state_isSlater (t : Matrix (Fin V) (Fin N) ℂ) :
    ∃ Ξ : Fin N → Fin (N + V) → ℂ, (∀ a b, star (Ξ a) ⬝ᵥ Ξ b = if a = b then 1 else 0) ∧
      ∃ c : ℂ, c ≠ 0 ∧ NormedSpace.exp (clusterOp t) *ᵥ refDet N V = c • strV Ξ ∧
        IsNState N
          (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V)) : Fock (N + V)) ∧
        rdm1 (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V)) : Fock (N + V)) *
            rdm1 (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V))) =
          rdm1 (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V))) := by
  set f : Fin N → EuclideanSpace ℂ (Fin (N + V)) := fun j => WithLp.toLp 2 (thoulessOrb t j)
  have hf : LinearIndependent ℂ f := thoulessOrb_linearIndependent t
  set e := InnerProductSpace.gramSchmidtNormed ℂ f
  have he : Orthonormal ℂ e := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  set Ξ : Fin N → Fin (N + V) → ℂ := fun k => WithLp.ofLp (e k)
  have hΞ : ∀ a b, star (Ξ a) ⬝ᵥ Ξ b = if a = b then 1 else 0 := by
    intro a b
    have h := orthonormal_iff_ite.mp he a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  -- each Thouless orbital is a combination of the orthonormalized ones
  have hspan : ∀ j, ∃ r : Fin N → ℂ, ∑ k, r k • e k = f j := by
    intro j
    rw [← Submodule.mem_span_range_iff_exists_fun, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose r hr using hspan
  set R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k j => r j k
  have hcomb : thoulessOrb t = fun j => ∑ k, R k j • Ξ k := by
    funext j
    have := congrArg WithLp.ofLp (hr j)
    simpa [f, R, Ξ, WithLp.ofLp_sum, WithLp.ofLp_smul] using this.symm
  have hstr : NormedSpace.exp (clusterOp t) *ᵥ refDet N V = R.det • strV Ξ := by
    rw [exp_clusterOp_mulVec_refDet, hcomb]
    exact strV_comb Ξ R
  have hR : R.det ≠ 0 := by
    intro h0
    have h1 := refDet_overlap_thoulessOrb t
    rw [← exp_clusterOp_mulVec_refDet, hstr, h0, zero_smul, dotProduct_zero] at h1
    exact zero_ne_one h1
  refine ⟨Ξ, hΞ, R.det, hR, hstr, ?_⟩
  rw [hstr, smul_smul, inv_mul_cancel₀ hR, one_smul]
  have h := Coelestis.ManyBody.rdm1_idempotent_of_slater
    (Ψ := (1 : ℂ) • (WithLp.toLp 2 (strV Ξ) : Fock (N + V))) Ξ hΞ 1 (by simp) rfl
  rw [one_smul] at h
  exact ⟨h.1, h.2.2.1⟩

end Coelestis.MeanField
