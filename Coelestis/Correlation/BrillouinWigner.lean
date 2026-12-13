import Coelestis.Correlation.LowdinPartitioning

/-!
# CR-06 · Brillouin–Wigner perturbation theory (proof)

Proofs of the statements in `CoelestisStatements/Correlation/BrillouinWigner.lean`, under the same
names; see that file for the theory, the setting and what is not covered.

**Proof sketch.**
1. Hermiticity of `H₀` and `H₀ |0⟩ = E₀ |0⟩` force the column and the row of `H₀` through `|0⟩` to
   vanish off the diagonal, so the `P`–`Q` blocks of `H = H₀ + V` are those of `V` and
   `H₀₀ = E₀`. Writing `H = fromBlocks H_PP H_PQ H_QP H_QQ` (`Matrix.fromBlocks_toBlocks`) with the
   one-dimensional model space `P = Unit`, Löwdin's eigenvector correspondence (CR-03.1,
   `lowdin_eigenvector_iff`) with model part `x = 1` (intermediate normalization) gives exactly the
   Brillouin–Wigner energy equation `E = H_eff(E)₀₀ = E₀ + V₀₀ + V_0Q (E − H_QQ)⁻¹ V_Q0` and the
   wavefunction `Ψ = |0⟩ + (E − H_QQ)⁻¹ V_Q0`.
2. The resolvent identity `(A − W)⁻¹ = A⁻¹ + A⁻¹ W (A − W)⁻¹`, iterated `N` times, gives the
   Brillouin–Wigner series with an exact remainder; with `A = E − H₀_QQ = E − diag(E_n⁽⁰⁾)` its
   zeroth term is the second-order sum `Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`.
3. If `V_QQ = 0` the remainder vanishes, so the second-order equation is exact.
4. The two-level case is `det(E − H) = (E − a)(E − d) − b b̄` (`Matrix.det_fin_two_of`) together
   with `Matrix.exists_mulVec_eq_zero_iff`.
-/

namespace Coelestis.Correlation

open Matrix

/-- The reference state `|0⟩ = (1, 0)` on `Unit ⊕ Q`: the model space is the first summand. -/
def refState (Q : Type*) : Unit ⊕ Q → ℂ := Sum.elim (fun _ => 1) 0

/-- The couplings `⟨0|V|n⟩` from the reference state to the complement states `n ∈ Q`. -/
def couplingTo {Q : Type*} (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) : Q → ℂ :=
  fun n => V (Sum.inl ()) (Sum.inr n)

/-- The couplings `⟨n|V|0⟩` from the complement states `n ∈ Q` to the reference state. -/
def couplingFrom {Q : Type*} (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) : Q → ℂ :=
  fun n => V (Sum.inr n) (Sum.inl ())

/-- The `Q`-space resolvent `(E − QHQ)⁻¹`, with `QHQ = H_QQ` the complement block of `H`. -/
noncomputable def qResolvent {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : Matrix Q Q ℂ :=
  (E • (1 : Matrix Q Q ℂ) - H.toBlocks₂₂)⁻¹

/-- The Brillouin–Wigner **level shift** beyond first order,
`⟨0| V Q (E − Q H Q)⁻¹ Q V |0⟩` with `H = H₀ + V`. -/
noncomputable def bwLevelShift {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : ℂ :=
  couplingTo V ⬝ᵥ (qResolvent (H₀ + V) E *ᵥ couplingFrom V)

/-- The Brillouin–Wigner wavefunction in intermediate normalization,
`Ψ(E) = |0⟩ + Q (E − Q H Q)⁻¹ Q V |0⟩`. -/
noncomputable def bwWave {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : Unit ⊕ Q → ℂ :=
  Sum.elim (fun _ => 1) (qResolvent (H₀ + V) E *ᵥ couplingFrom V)

/-- The second-order Brillouin–Wigner energy expression
`E₀ + V₀₀ + Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`, where `e n = E_n⁽⁰⁾` are the unperturbed energies of
the complement states. -/
noncomputable def bwSecondOrder {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : ℂ :=
  E₀ + V (Sum.inl ()) (Sum.inl ()) +
    ∑ n, V (Sum.inl ()) (Sum.inr n) * V (Sum.inr n) (Sum.inl ()) / (E - e n)

/-- The Rayleigh–Schrödinger energy through second order,
`E₀ + V₀₀ + Σ_n V_0n V_n0 / (E₀ − E_n⁽⁰⁾)`. -/
noncomputable def rsSecondOrder {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) : ℂ :=
  E₀ + V (Sum.inl ()) (Sum.inl ()) +
    ∑ n, V (Sum.inl ()) (Sum.inr n) * V (Sum.inr n) (Sum.inl ()) / (E₀ - e n)

/-! ### Helper lemmas -/

private theorem h0_col {Q : Type*} [Fintype Q] (H₀ : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ)
    (i : Unit ⊕ Q) : (H₀ *ᵥ refState Q) i = H₀ i (Sum.inl ()) := by
  simp [mulVec, dotProduct, refState, Fintype.sum_sum_type]

private theorem h0_blocks {Q : Type*} [Fintype Q] (H₀ : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ)
    (hH₀ : H₀.IsHermitian) (E₀ : ℂ) (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) :
    (∀ n, H₀ (Sum.inr n) (Sum.inl ()) = 0) ∧ (∀ n, H₀ (Sum.inl ()) (Sum.inr n) = 0) ∧
      H₀ (Sum.inl ()) (Sum.inl ()) = E₀ := by
  have hc : ∀ i, H₀ i (Sum.inl ()) = E₀ * refState Q i := fun i => by
    rw [← h0_col H₀ i, h0]; rfl
  have hcol : ∀ n, H₀ (Sum.inr n) (Sum.inl ()) = 0 := fun n => by
    rw [hc]; simp [refState]
  refine ⟨hcol, fun n => ?_, by rw [hc]; simp [refState]⟩
  rw [← hH₀.apply, hcol, star_zero]

/-- The `(0,0)` entry of Löwdin's effective Hamiltonian with the one-dimensional model space is the
first-order energy plus the Brillouin–Wigner level shift. -/
private theorem effHam_unit {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E₀ : ℂ)
    (hcol : ∀ n, H₀ (Sum.inr n) (Sum.inl ()) = 0) (hrow : ∀ n, H₀ (Sum.inl ()) (Sum.inr n) = 0)
    (hdiag : H₀ (Sum.inl ()) (Sum.inl ()) = E₀) (E : ℂ) :
    effHam (H₀ + V).toBlocks₁₁ (H₀ + V).toBlocks₁₂ (H₀ + V).toBlocks₂₁ (H₀ + V).toBlocks₂₂ E () () =
      E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E := by
  unfold effHam bwLevelShift qResolvent
  rw [Matrix.add_apply]
  congr 1
  · simp [toBlocks₁₁, hdiag]
  · simp only [Matrix.mul_apply, dotProduct, mulVec, toBlocks₁₂, toBlocks₂₁, of_apply,
      Matrix.add_apply, hcol, hrow, zero_add, couplingTo, couplingFrom, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-! ### 1. The exact Brillouin–Wigner energy equation and its converse -/

/-- **CR-06.1 (exact Brillouin–Wigner equations).** Let `H₀` be Hermitian with
`H₀ |0⟩ = E₀ |0⟩`, and let `E` not be an eigenvalue of `QHQ = H_QQ` for `H = H₀ + V`. Then `Ψ` is an
eigenvector of `H` with eigenvalue `E` in intermediate normalization `⟨0|Ψ⟩ = 1` iff `E` solves the
Brillouin–Wigner equation `E = E₀ + ⟨0|V|0⟩ + ⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩` and
`Ψ = |0⟩ + (E − QHQ)⁻¹ Q V |0⟩`. -/
theorem bw_eigen_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (Ψ : Unit ⊕ Q → ℂ) :
    ((H₀ + V) *ᵥ Ψ = E • Ψ ∧ Ψ (Sum.inl ()) = 1) ↔
      (E = E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E ∧ Ψ = bwWave H₀ V E) := by
  obtain ⟨hcol, hrow, hdiag⟩ := h0_blocks H₀ hH₀ E₀ h0
  set H := H₀ + V with hHdef
  have hC : H.toBlocks₂₁ *ᵥ (fun _ : Unit => (1 : ℂ)) = couplingFrom V := by
    funext n
    simp [mulVec, dotProduct, toBlocks₂₁, hHdef, hcol, couplingFrom]
  have hΨ : Ψ = Sum.elim (Ψ ∘ Sum.inl) (Ψ ∘ Sum.inr) := by funext i; cases i <;> rfl
  have key := lowdin_eigenvector_iff H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ E hE
    (Ψ ∘ Sum.inl) (Ψ ∘ Sum.inr)
  rw [fromBlocks_toBlocks, ← hΨ] at key
  have hunit := effHam_unit H₀ V E₀ hcol hrow hdiag E
  rw [key]
  constructor
  · rintro ⟨⟨h1, h2⟩, hn⟩
    have hx : Ψ ∘ Sum.inl = fun _ => 1 := funext fun u => by cases u; exact hn
    rw [hx, hC] at h2
    rw [hx] at h1
    have h1' := congrFun h1 ()
    simp only [mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton, mul_one,
      Pi.smul_apply, smul_eq_mul] at h1'
    refine ⟨by rw [← hunit, h1'], ?_⟩
    rw [hΨ, hx, h2]; rfl
  · rintro ⟨hEq, rfl⟩
    have hx : bwWave H₀ V E ∘ Sum.inl = fun _ => 1 := rfl
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [hx]
      funext u
      simp only [mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton, mul_one,
        Pi.smul_apply, smul_eq_mul]
      cases u
      rw [hunit, ← hEq]
    · rw [hx, hC]; rfl

/-- **CR-06.2 (Brillouin–Wigner energy equation).** An exact eigenpair `H Ψ = E Ψ` with
`⟨0|Ψ⟩ = 1` and `E` not an eigenvalue of `QHQ` satisfies
`E = E₀ + ⟨0|V|0⟩ + ⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩`. -/
theorem bw_energy {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (Ψ : Unit ⊕ Q → ℂ)
    (hΨ : (H₀ + V) *ᵥ Ψ = E • Ψ) (hnorm : Ψ (Sum.inl ()) = 1) :
    E = E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E :=
  ((bw_eigen_iff H₀ V hH₀ E₀ h0 E hE Ψ).mp ⟨hΨ, hnorm⟩).1

/-- **CR-06.3 (converse: a root gives an eigenvector).** If `E` (not an eigenvalue of `QHQ`)
solves the Brillouin–Wigner equation, then `Ψ = |0⟩ + (E − QHQ)⁻¹ Q V |0⟩` is an eigenvector of
`H = H₀ + V` with eigenvalue `E`, in intermediate normalization. -/
theorem bw_wave_eigen {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0)
    (hroot : E = E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E) :
    (H₀ + V) *ᵥ bwWave H₀ V E = E • bwWave H₀ V E ∧ bwWave H₀ V E (Sum.inl ()) = 1 :=
  (bw_eigen_iff H₀ V hH₀ E₀ h0 E hE _).mpr ⟨hroot, rfl⟩

/-- **CR-06.4 (link to Löwdin partitioning, CR-03).** With the one-dimensional model space
`P = span{|0⟩}`, the right-hand side of the Brillouin–Wigner equation is Löwdin's effective
Hamiltonian `H_eff(E) = H_PP + H_PQ (E − H_QQ)⁻¹ H_QP` of `H = H₀ + V`. -/
theorem bw_effHam {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ) :
    effHam (H₀ + V).toBlocks₁₁ (H₀ + V).toBlocks₁₂ (H₀ + V).toBlocks₂₁ (H₀ + V).toBlocks₂₂ E () () =
      E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E := by
  obtain ⟨hcol, hrow, hdiag⟩ := h0_blocks H₀ hH₀ E₀ h0
  exact effHam_unit H₀ V E₀ hcol hrow hdiag E

/-! ### 2. The Brillouin–Wigner series with exact remainder -/

/-- **CR-06.5 (resolvent expansion with exact remainder).** For invertible `A` and `A − W`,
`(A − W)⁻¹ = Σ_{k<N} (A⁻¹ W)ᵏ A⁻¹ + (A⁻¹ W)ᴺ (A − W)⁻¹` for every `N`. With `A = E − QH₀Q` and
`W = QVQ` this generates the Brillouin–Wigner series. -/
theorem bw_resolvent_expansion {Q : Type*} [Fintype Q] [DecidableEq Q] (A W : Matrix Q Q ℂ)
    (hA : A.det ≠ 0) (hAW : (A - W).det ≠ 0) (N : ℕ) :
    (A - W)⁻¹ = ∑ k ∈ Finset.range N, (A⁻¹ * W) ^ k * A⁻¹ + (A⁻¹ * W) ^ N * (A - W)⁻¹ := by
  have hAl : A⁻¹ * A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)
  have hR : (A - W) * (A - W)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAW)
  -- resolvent identity R = A⁻¹ + A⁻¹ W R
  have hres : (A - W)⁻¹ = A⁻¹ + A⁻¹ * W * (A - W)⁻¹ := by
    have : A * (A - W)⁻¹ = 1 + W * (A - W)⁻¹ := by
      rw [← hR, Matrix.sub_mul]; abel
    calc (A - W)⁻¹ = A⁻¹ * (A * (A - W)⁻¹) := by rw [← Matrix.mul_assoc, hAl, Matrix.one_mul]
      _ = A⁻¹ + A⁻¹ * W * (A - W)⁻¹ := by
        rw [this, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  induction N with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    conv_lhs => rw [hres]
    rw [Matrix.mul_add, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **CR-06.6 (Brillouin–Wigner series for the level shift, exact remainder).** With
`R₀(E) = (E − QH₀Q)⁻¹`, for every order `N`,
`⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩ = Σ_{k<N} ⟨0|V (R₀ V_QQ)ᵏ R₀ V|0⟩ + ⟨0|V (R₀ V_QQ)ᴺ (E − QHQ)⁻¹ V|0⟩`;
the `k`-th term is the Brillouin–Wigner energy of order `k + 2`. -/
theorem bw_levelShift_series {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ)
    (hE₀ : (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂).det ≠ 0)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (N : ℕ) :
    bwLevelShift H₀ V E =
      ∑ k ∈ Finset.range N, couplingTo V ⬝ᵥ
          ((((E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂)⁻¹ * V.toBlocks₂₂) ^ k *
            (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂)⁻¹) *ᵥ couplingFrom V) +
        couplingTo V ⬝ᵥ
          ((((E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂)⁻¹ * V.toBlocks₂₂) ^ N *
            qResolvent (H₀ + V) E) *ᵥ couplingFrom V) := by
  have hsplit : E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂ =
      (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂) - V.toBlocks₂₂ := by
    ext i j; simp [toBlocks₂₂]; ring
  have hexp := bw_resolvent_expansion (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂) V.toBlocks₂₂ hE₀
    (hsplit ▸ hE) N
  unfold bwLevelShift
  rw [qResolvent, hsplit]
  conv_lhs => rw [hexp]
  rw [add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]

/-! ### 3. Second-order Brillouin–Wigner -/

private theorem diag_resolvent {Q : Type*} [Fintype Q] [DecidableEq Q] (e : Q → ℂ) (E : ℂ)
    (hE : ∀ n, E ≠ e n) :
    (E • (1 : Matrix Q Q ℂ) - diagonal e)⁻¹ = diagonal fun n => (E - e n)⁻¹ := by
  have hd : E • (1 : Matrix Q Q ℂ) - diagonal e = diagonal fun n => E - e n := by
    rw [smul_one_eq_diagonal, diagonal_sub]
  rw [hd]
  apply inv_eq_left_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext n
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (hE n))

/-- **CR-06.7 (the leading term is the second-order sum).** If `QH₀Q = diag(E_n⁽⁰⁾)` and `E`
differs from every `E_n⁽⁰⁾`, then `⟨0|V R₀(E) V|0⟩ = Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`. -/
theorem bw_secondOrder_term {Q : Type*} [Fintype Q] [DecidableEq Q]
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (e : Q → ℂ) (E : ℂ) (hE : ∀ n, E ≠ e n) :
    couplingTo V ⬝ᵥ ((E • (1 : Matrix Q Q ℂ) - diagonal e)⁻¹ *ᵥ couplingFrom V) =
      ∑ n, V (Sum.inl ()) (Sum.inr n) * V (Sum.inr n) (Sum.inl ()) / (E - e n) := by
  rw [diag_resolvent e E hE]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mulVec_diagonal]
  simp only [couplingTo, couplingFrom]
  field_simp [sub_ne_zero.mpr (hE n)]

/-- **CR-06.8 (second-order Brillouin–Wigner plus exact remainder).** With `QH₀Q = diag(E_n⁽⁰⁾)`
and `E` different from every `E_n⁽⁰⁾` and not an eigenvalue of `QHQ`, an exact eigenpair in
intermediate normalization satisfies
`E = E₀ + V₀₀ + Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾) + ⟨0|V R₀(E) V_QQ (E − QHQ)⁻¹ V|0⟩`. -/
theorem bw_secondOrder_remainder {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (e : Q → ℂ) (hdiag : H₀.toBlocks₂₂ = diagonal e)
    (E : ℂ) (hEn : ∀ n, E ≠ e n)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (Ψ : Unit ⊕ Q → ℂ)
    (hΨ : (H₀ + V) *ᵥ Ψ = E • Ψ) (hnorm : Ψ (Sum.inl ()) = 1) :
    E = bwSecondOrder E₀ e V E +
      couplingTo V ⬝ᵥ (((E • (1 : Matrix Q Q ℂ) - diagonal e)⁻¹ * V.toBlocks₂₂ *
        qResolvent (H₀ + V) E) *ᵥ couplingFrom V) := by
  have hE₀ : (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂).det ≠ 0 := by
    rw [hdiag]
    have hd : E • (1 : Matrix Q Q ℂ) - diagonal e = diagonal fun n => E - e n := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun n _ => sub_ne_zero.mpr (hEn n)
  have h := bw_energy H₀ V hH₀ E₀ h0 E hE Ψ hΨ hnorm
  rw [bw_levelShift_series H₀ V E hE₀ hE 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.one_mul, pow_one, hdiag] at h
  rw [bw_secondOrder_term V e E hEn] at h
  refine h.trans ?_
  unfold bwSecondOrder
  ring

/-- **CR-06.9 (second order is exact when `V` has no `Q`–`Q` block).** If `QH₀Q = diag(E_n⁽⁰⁾)`,
`QVQ = 0` and `E` differs from every `E_n⁽⁰⁾`, then `H = H₀ + V` has an eigenvector with eigenvalue
`E` in intermediate normalization iff `E = E₀ + V₀₀ + Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`. -/
theorem bw_secondOrder_exact {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (e : Q → ℂ) (hdiag : H₀.toBlocks₂₂ = diagonal e)
    (hVQQ : V.toBlocks₂₂ = 0) (E : ℂ) (hEn : ∀ n, E ≠ e n) :
    (∃ Ψ : Unit ⊕ Q → ℂ, (H₀ + V) *ᵥ Ψ = E • Ψ ∧ Ψ (Sum.inl ()) = 1) ↔
      E = bwSecondOrder E₀ e V E := by
  have hQQ : (H₀ + V).toBlocks₂₂ = diagonal e := by
    have : (H₀ + V).toBlocks₂₂ = H₀.toBlocks₂₂ + V.toBlocks₂₂ := rfl
    rw [this, hdiag, hVQQ, add_zero]
  have hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0 := by
    rw [hQQ, smul_one_eq_diagonal, diagonal_sub, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun n _ => sub_ne_zero.mpr (hEn n)
  have hshift : E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E =
      bwSecondOrder E₀ e V E := by
    unfold bwLevelShift qResolvent bwSecondOrder
    rw [hQQ, bw_secondOrder_term V e E hEn]
  constructor
  · rintro ⟨Ψ, hΨ, hnorm⟩
    rw [← hshift]
    exact bw_energy H₀ V hH₀ E₀ h0 E hE Ψ hΨ hnorm
  · intro hroot
    exact ⟨_, bw_wave_eigen H₀ V hH₀ E₀ h0 E hE (hroot.trans hshift.symm)⟩

/-- **CR-06.10 (Hermitian form of the second-order term).** For Hermitian `V`,
`V_0n V_n0 = |V_n0|²`, so the second-order expression is `E₀ + V₀₀ + Σ_n |V_n0|² / (E − E_n⁽⁰⁾)`. -/
theorem bwSecondOrder_hermitian {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hV : V.IsHermitian) (E : ℂ) :
    bwSecondOrder E₀ e V E = E₀ + V (Sum.inl ()) (Sum.inl ()) +
      ∑ n, (Complex.normSq (V (Sum.inr n) (Sum.inl ())) : ℂ) / (E - e n) := by
  unfold bwSecondOrder
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← hV.apply (Sum.inl ()) (Sum.inr n), Complex.normSq_eq_conj_mul_self]
  rfl

/-! ### 4. Relation to Rayleigh–Schrödinger -/

/-- **CR-06.11 (relation to Rayleigh–Schrödinger).** Replacing the exact energy `E` in the
second-order Brillouin–Wigner denominators by `E₀` gives the Rayleigh–Schrödinger energy through
second order, `E₀ + V₀₀ + Σ_n V_0n V_n0 / (E₀ − E_n⁽⁰⁾)` (a definitional identity). -/
theorem bwSecondOrder_at_E₀ {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) :
    bwSecondOrder E₀ e V E₀ = rsSecondOrder E₀ e V := rfl

/-! ### 5. The two-level system -/

/-- **CR-06.12 (two-level system).** For `H = [[a, b], [b̄, d]]` and `E ≠ d`, `E` is an
eigenvalue of `H` iff `E = a + |b|² / (E − d)`: second-order Brillouin–Wigner is exact. -/
theorem bw_two_level (a b d E : ℂ) (hEd : E ≠ d) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ !![a, b; star b, d] *ᵥ v = E • v) ↔
      E = a + b * star b / (E - d) := by
  have hsub : E - d ≠ 0 := sub_ne_zero.mpr hEd
  have hiff : ∀ v : Fin 2 → ℂ, !![a, b; star b, d] *ᵥ v = E • v ↔
      (E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![a, b; star b, d]) *ᵥ v = 0 := fun v => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  simp_rw [hiff]
  rw [exists_mulVec_eq_zero_iff]
  have hm : E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![a, b; star b, d] =
      !![E - a, -b; -star b, E - d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hm, det_fin_two_of]
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    field_simp at h
    linear_combination h

end Coelestis.Correlation
