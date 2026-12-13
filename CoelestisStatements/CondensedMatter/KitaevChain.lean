import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-!
# CD-16 · Kitaev chain: unpaired Majorana zero modes (statement)

**Theory.** Kitaev's open chain of spinless fermions with nearest-neighbour hopping `t` and
p-wave pairing `Δ` has, at the "sweet spot" `μ = 0`, `Δ = t`, one Majorana operator at each end
that does not appear in the Hamiltonian. These two unpaired Majoranas are exact zero modes of
the single-particle (Bogoliubov–de Gennes) problem. For `t ≠ 0` and at least one bond, the
remaining Majoranas pair across bonds with excitation energy `2|t|`.

**Setting and convention.** The chain has `N + 1` sites `j = 0, …, N` (so it is never empty) and
open boundaries:
`H = Σ_j [−t (a†_j a_{j+1} + a†_{j+1} a_j) + Δ (a_j a_{j+1} + a†_{j+1} a†_j)] − μ Σ_j (a†_j a_j − ½)`,
where the bond sums run over `j = 0, …, N − 1`, and `t`, `Δ`, `μ` are real. This is the
Hamiltonian of Kitaev (2001), with his `w` written `t` and the pairing taken real. Each site has
two Majorana operators, indexed by `Fin (N + 1) × Fin 2`:
`(j, 0) = c_{2j+1} = a_j + a†_j` and `(j, 1) = c_{2j+2} = (a_j − a†_j)/i`.
Substituting gives `H = (i/4) Σ_{p,q} A_{pq} c_p c_q`, where `A = kitaevMatrix N μ t Δ` is the real
antisymmetric matrix with these entries:
* on-site: `A_{(j,0),(j,1)} = −μ`;
* bond `j → j+1`: `A_{(j,1),(j+1,0)} = t + Δ` and `A_{(j,0),(j+1,1)} = Δ − t`;
* the transposed entries carry the opposite sign, and every other entry is `0`.

`kitaevBond` lists the upper entries and `kitaevMatrix = kitaevBond − kitaevBondᵀ`. With
`H = (i/4) Σ A c c`, the single-particle energies are the moduli of the eigenvalues of `iA`.
So a vector in the kernel of `A` is a Majorana zero mode. If `A² = −ε²` on a subspace, that
subspace carries energy `ε`.

**Statements.**
* `kitaevMatrix_transpose`: `Aᵀ = −A` for all real `μ, t, Δ`.
* `kitaevMatrix_mulVec_leftEnd`, `kitaevMatrix_mulVec_rightEnd`: at `μ = 0`, `Δ = t`, the left
  end Majorana `(0, 0) = c_1` and the right end Majorana `(N, 1) = c_{2N+2}` are in the kernel
  of `A`. They are the two unpaired Majorana zero modes.
* `kitaevMatrix_mul_self`: at `μ = 0`, `Δ = t`, `A² = −(2t)² (1 − P_end)`, where `P_end` is the
  diagonal projector onto the two end Majoranas.
* `kitaevMatrix_sq_mulVec_bulk`: on every vector orthogonal to both ends, `A² v = −(2t)² v`.
  Together with antisymmetry this means that `iA` has eigenvalue `0` on the two end Majoranas and
  eigenvalues `±2t` on the other `2N`: one zero-energy fermion mode built from the two ends, and
  `N` bulk modes of energy `2|t|`. When `t ≠ 0` and `N ≥ 1`, this gives a nonzero bulk gap;
  when `t = 0`, the whole matrix vanishes and every Majorana is a zero mode. The eigenvalue
  count is this reading of the theorems, not a separate Lean statement.

The physical assumptions `μ = 0` and `Δ = t` are hypotheses of the theorems. They are not built
into the definition.

**Not covered here.** The general topological phase `|μ| < 2|t|` with `Δ ≠ t` or `μ ≠ 0`, where the
end modes are only exponentially localized and their splitting is exponentially small in `N`.
The thermodynamic limit, the bulk winding or Pfaffian invariant, and the trivial phase
`|μ| > 2|t|`. The many-body Fock space, the twofold ground-state degeneracy and fermion parity.
Only the single-particle Majorana coupling matrix is treated, and the step from `H` to `A` is the
convention above, not a Lean theorem.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CondensedMatter/KitaevChain.lean` under the same names.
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

/-- The coupling matrix is antisymmetric, as it must be for a Hermitian `(i/4) Σ A c c`. -/
theorem kitaevMatrix_transpose (N : ℕ) (μ t Δ : ℝ) :
    (kitaevMatrix N μ t Δ)ᵀ = -kitaevMatrix N μ t Δ := by
  sorry

/-- **Left Majorana zero mode.** At `μ = 0`, `Δ = t` the left end Majorana `c_1` is in the
kernel of `A`. -/
theorem kitaevMatrix_mulVec_leftEnd (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t) :
    kitaevMatrix N μ t Δ *ᵥ Pi.single (leftEnd N) 1 = 0 := by
  sorry

/-- **Right Majorana zero mode.** At `μ = 0`, `Δ = t` the right end Majorana `c_{2N+2}` is in
the kernel of `A`. -/
theorem kitaevMatrix_mulVec_rightEnd (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t) :
    kitaevMatrix N μ t Δ *ᵥ Pi.single (rightEnd N) 1 = 0 := by
  sorry

/-- **Bulk gap.** At `μ = 0`, `Δ = t`, `A² = −(2t)² (1 − P_end)`: zero on the two end Majoranas
and `−(2t)²` on their orthogonal complement. -/
theorem kitaevMatrix_mul_self (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t) :
    kitaevMatrix N μ t Δ * kitaevMatrix N μ t Δ = -(2 * t) ^ 2 • (1 - endProjector N) := by
  sorry

/-- **Bulk modes have energy `2|t|`.** At `μ = 0`, `Δ = t`, every vector with no weight on the two
end Majoranas satisfies `A² v = −(2t)² v`. -/
theorem kitaevMatrix_sq_mulVec_bulk (N : ℕ) {μ t Δ : ℝ} (hμ : μ = 0) (hΔ : Δ = t)
    (v : Majorana N → ℝ) (hvLeft : v (leftEnd N) = 0) (hvRight : v (rightEnd N) = 0) :
    kitaevMatrix N μ t Δ *ᵥ (kitaevMatrix N μ t Δ *ᵥ v) = -(2 * t) ^ 2 • v := by
  sorry

end Coelestis.CondensedMatter
