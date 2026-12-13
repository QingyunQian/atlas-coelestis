import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-!
# CD-16 · Kitaev chain: unpaired Majorana zero modes (proof)

Proofs of the statements in `CoelestisStatements/CondensedMatter/KitaevChain.lean`, under the
same names. Catalogue id CD-16. The setting, the Majorana convention and what is not covered are
described in the statement file.

**Proof sketch.** At `μ = 0`, `Δ = t` the only nonzero entries of `A` are
`A_{(j,1),(j+1,0)} = 2t` and `A_{(j+1,0),(j,1)} = −2t` (`entry_sweet`). The left end `(0,0)`
has no left neighbour and the right end `(N,1)` has no right neighbour, so their columns vanish.
Each other Majorana has exactly one partner, so `(A²)_{pq} = Σ_r A_{pr} A_{rq}` is zero unless
`p = q`. On the diagonal it is `−(2t)²` times the number of partners of `p`, and that number is
`1` except at the two ends. The count reduces to the cardinality of a filter of `Fin (N + 1)`,
which is `0` or `1` (`card_pred`, `card_succ`).
-/

namespace Coelestis.CondensedMatter

open Matrix

/-- Majorana operators of an open chain with `N + 1` sites: `(j, 0) = a_j + a†_j`,
`(j, 1) = (a_j − a†_j)/i`. -/
abbrev Majorana (N : ℕ) := Fin (N + 1) × Fin 2

/-- Upper entries of the Majorana coupling matrix: the on-site term `−μ` between `(j,0)` and
`(j,1)`, and the bond terms `t + Δ` between `(j,1)` and `(j+1,0)` and `Δ − t` between `(j,0)` and
`(j+1,1)`. -/
def kitaevBond {N : ℕ} (μ t Δ : ℝ) (p q : Majorana N) : ℝ :=
  if p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 1 then -μ
  else if p.1.val + 1 = q.1.val ∧ p.2 = 1 ∧ q.2 = 0 then t + Δ
  else if p.1.val + 1 = q.1.val ∧ p.2 = 0 ∧ q.2 = 1 then Δ - t
  else 0

/-- The real antisymmetric Majorana coupling matrix `A` of the open Kitaev chain,
`H = (i/4) Σ_{p,q} A_{pq} c_p c_q`. -/
def kitaevMatrix (N : ℕ) (μ t Δ : ℝ) : Matrix (Majorana N) (Majorana N) ℝ :=
  fun p q => kitaevBond μ t Δ p q - kitaevBond μ t Δ q p

/-- The Majorana `c_1 = a_0 + a†_0` at the left end of the chain. -/
def leftEnd (N : ℕ) : Majorana N := (0, 0)

/-- The Majorana `c_{2N+2} = (a_N − a†_N)/i` at the right end of the chain. -/
def rightEnd (N : ℕ) : Majorana N := (Fin.last N, 1)

/-- The diagonal projector onto the two end Majoranas. -/
def endProjector (N : ℕ) : Matrix (Majorana N) (Majorana N) ℝ :=
  Matrix.diagonal fun p => if p = leftEnd N ∨ p = rightEnd N then 1 else 0

/-- Closed form of the entries at `μ = 0`, `Δ = t`. -/
private theorem entry_sweet {N : ℕ} (t : ℝ) (p r : Majorana N) :
    kitaevMatrix N 0 t t p r =
      (if p.2 = 1 ∧ r.2 = 0 ∧ p.1.val + 1 = r.1.val then 2 * t else 0) -
      (if p.2 = 0 ∧ r.2 = 1 ∧ r.1.val + 1 = p.1.val then 2 * t else 0) := by
  obtain ⟨j, a⟩ := p; obtain ⟨k, b⟩ := r
  fin_cases a <;> fin_cases b <;> simp [kitaevMatrix, kitaevBond] <;> split_ifs <;> ring

/-- A site has a left neighbour shared with `k` exactly when `j = k ≠ 0`. -/
private theorem card_pred {N : ℕ} (j k : Fin (N + 1)) :
    (Finset.univ.filter fun x : Fin (N + 1) => x.val + 1 = k.val ∧ x.val + 1 = j.val).card =
      if j = k ∧ j.val ≠ 0 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    ext x; simp [Fin.ext_iff]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx; apply h; constructor
    · ext; omega
    · omega

/-- A site has a right neighbour shared with `k` exactly when `j = k ≠ N`. -/
private theorem card_succ {N : ℕ} (j k : Fin (N + 1)) :
    (Finset.univ.filter fun x : Fin (N + 1) => k.val + 1 = x.val ∧ j.val + 1 = x.val).card =
      if j = k ∧ j ≠ Fin.last N then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj⟩ := h
    have hj' : j.val < N := Fin.val_lt_last hj
    rw [Finset.card_eq_one]
    refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
    ext x; simp [Fin.ext_iff]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx; apply h; constructor
    · ext; omega
    · intro hl; subst hl; simp at hx; omega

/-- The coupling matrix is antisymmetric, as it must be for a Hermitian `(i/4) Σ A c c`. -/
theorem kitaevMatrix_transpose (N : ℕ) (μ t Δ : ℝ) :
    (kitaevMatrix N μ t Δ)ᵀ = -kitaevMatrix N μ t Δ := by
  ext p q; simp [kitaevMatrix]

/-- **Left Majorana zero mode.** At `μ = 0`, `Δ = t` the left end Majorana `c_1` is in the
kernel of `A`. -/
theorem kitaevMatrix_mulVec_leftEnd (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t) :
    kitaevMatrix N μ t Δ *ᵥ Pi.single (leftEnd N) 1 = 0 := by
  subst hμ hΔ
  ext p
  simp [mulVec_single, entry_sweet, leftEnd]

/-- **Right Majorana zero mode.** At `μ = 0`, `Δ = t` the right end Majorana `c_{2N+2}` is in
the kernel of `A`. -/
theorem kitaevMatrix_mulVec_rightEnd (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t) :
    kitaevMatrix N μ t Δ *ᵥ Pi.single (rightEnd N) 1 = 0 := by
  subst hμ hΔ
  ext p
  have hp := p.1.isLt
  simp only [mulVec_single, rightEnd, Pi.smul_apply, Matrix.col_apply, MulOpposite.op_one,
    one_smul, Pi.zero_apply, entry_sweet]
  split_ifs <;> simp_all; omega

/-- **Bulk gap.** At `μ = 0`, `Δ = t`, `A² = −(2t)² (1 − P_end)`: zero on the two end Majoranas
and `−(2t)²` on their orthogonal complement. -/
theorem kitaevMatrix_mul_self (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t) :
    kitaevMatrix N μ t Δ * kitaevMatrix N μ t Δ = -(2 * t) ^ 2 • (1 - endProjector N) := by
  subst hμ hΔ
  refine Matrix.ext fun p q => ?_
  obtain ⟨j, a⟩ := p; obtain ⟨k, b⟩ := q
  rw [Matrix.mul_apply]
  simp only [entry_sweet, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [endProjector, leftEnd, rightEnd, Finset.sum_ite, Finset.filter_filter, card_pred,
      card_succ]
  all_goals
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.one_apply_eq, diagonal_apply_eq]
      split_ifs <;> simp_all; ring
    · have hne : ∀ c : Fin 2, ((j, c) : Majorana N) ≠ (k, c) :=
        fun c h => hjk (congrArg Prod.fst h)
      simp [hjk, Matrix.one_apply_ne (hne _)]

/-- **Bulk modes have energy `2|t|`.** At `μ = 0`, `Δ = t`, every vector with no weight on the two
end Majoranas satisfies `A² v = −(2t)² v`. -/
theorem kitaevMatrix_sq_mulVec_bulk (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t)
    (v : Majorana N → ℝ) (hvLeft : v (leftEnd N) = 0) (hvRight : v (rightEnd N) = 0) :
    kitaevMatrix N μ t Δ *ᵥ (kitaevMatrix N μ t Δ *ᵥ v) = -(2 * t) ^ 2 • v := by
  have hP : endProjector N *ᵥ v = 0 := by
    ext p
    simp only [endProjector, mulVec_diagonal, Pi.zero_apply]
    split_ifs with hp
    · rcases hp with rfl | rfl <;> simp [hvLeft, hvRight]
    · simp
  rw [mulVec_mulVec, kitaevMatrix_mul_self N hμ hΔ, smul_mulVec, sub_mulVec, one_mulVec,
    hP, sub_zero]

end Coelestis.CondensedMatter
