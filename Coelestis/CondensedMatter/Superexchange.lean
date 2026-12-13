import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CD-08 · Superexchange in the two-site Hubbard model (proof)

Proofs of the statements in `CoelestisStatements/CondensedMatter/Superexchange.lean`, under the same
names; see that file for the theory, the basis, the fermionic sign convention, the assumptions and
what is not covered. Catalogue id CD-08.

**Proof sketch.** Write `c = √(U² + 16t²)`, so `c² = U² + 16t²` and `E₀ = (U − c)/2` satisfies
`E₀² − U E₀ = 4t²`.
* (a) `H (2t, −2t, −E₀, −E₀) = E₀ (2t, −2t, −E₀, −E₀)` entry by entry, using the quadratic for the
  ionic rows. For the ground-energy bound, with `s = a − b`, `p = c + d` the quadratic form is
  `⟨φ, Hφ⟩ = −2t s p + U (c² + d²)`; `E₀ ≤ 0` and `E₀ ≤ U` dispose of the `a + b` and `c − d`
  directions, and on `(s, p)` the identity
  `(U − E₀)(−E₀ s² − 4t s p + (U − E₀) p²) = ((U − E₀) p − 2t s)²` (from the quadratic) with
  `U − E₀ > 0` gives nonnegativity.
* (b) The triplet column sums of the hopping block cancel. `J_exact = (c − U)/2 > 0` since
  `c > |U|` when `t ≠ 0`.
* (c) With `J = J_exact ≥ 0`, `2J (2J + 2U) = 16t²`, i.e. `t² = J (J + U)/4`. Then
  `J ≤ 4t²/U` is `4J U ≤ 4J (J + U)`, and `4t²/U − J ≤ 16t⁴/U³` becomes, after clearing
  denominators, `J² U² ≤ J² (J + U)²`, a polynomial inequality in `J, U ≥ 0`.
* (d) `(0 − U · 1)⁻¹ = −U⁻¹ · 1`, so `H_eff = −B Bᵀ / U` and `B Bᵀ = 2t² [[1, −1], [−1, 1]]`.
  The `S_z = 0` block of `S₁·S₂` is `[[−1/4, 1/2], [1/2, −1/4]]` from the Pauli matrices, and
  `−(2t²/U)(1 − P) = (4t²/U)(S₁·S₂ − 1/4)` entry by entry.
-/

namespace Coelestis.CondensedMatter

open Matrix
open scoped Kronecker

/-- Covalent–ionic hopping block `⟨cov| H |ion⟩`: rows `|↑,↓⟩, |↓,↑⟩`, columns `|D₁⟩, |D₂⟩`. -/
def hopping (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-t, -t; t, t]

/-- The two-site Hubbard Hamiltonian in the `S_z = 0`, two-electron sector, basis
`(|↑,↓⟩, |↓,↑⟩) ⊕ (|D₁⟩, |D₂⟩)`. -/
def hubbard (t U : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 0 (hopping t) (hopping t)ᵀ (U • 1)

/-- Exact singlet ground energy `E₀ = (U − √(U² + 16t²))/2`. -/
noncomputable def singletEnergy (t U : ℝ) : ℝ := (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2

/-- Unnormalized singlet ground state `2t (|↑,↓⟩ − |↓,↑⟩) − E₀ (|D₁⟩ + |D₂⟩)`. -/
noncomputable def singletVec (t U : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 * t, -2 * t] ![-singletEnergy t U, -singletEnergy t U]

/-- The `S_z = 0` triplet `|↑,↓⟩ + |↓,↑⟩`. -/
def tripletVec : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 1] ![0, 0]

/-- Exact singlet–triplet splitting: triplet energy `0` minus singlet energy `E₀`. -/
noncomputable def exactJ (t U : ℝ) : ℝ := 0 - singletEnergy t U

/-- Swap of the two covalent states `|↑,↓⟩ ↔ |↓,↑⟩` (the spin exchange `P` on `S_z = 0`). -/
def covSwap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Second-order effective Hamiltonian on the covalent block: Löwdin's
`H_PP + H_PQ (E − H_QQ)⁻¹ H_QP` with `H_PP = 0`, `H_QQ = U · 1` and `E = 0`. -/
noncomputable def effExchange (t U : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  0 + (hopping t).map (↑) * ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • 1)⁻¹ *
    ((hopping t)ᵀ).map (↑)

/-- Pauli matrix `σˣ` (spin label `0 = ↑`, `1 = ↓`). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σʸ`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σᶻ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `S₁ · S₂ = ¼ Σₐ σᵃ ⊗ σᵃ` on two spins `ℂ² ⊗ ℂ²` (units `ħ = 1`). -/
noncomputable def spinDot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)

/-- Spin labels of the covalent states: `|↑,↓⟩ ↦ (↑, ↓)`, `|↓,↑⟩ ↦ (↓, ↑)`. -/
def covalentSpin : Fin 2 → Fin 2 × Fin 2 := ![(0, 1), (1, 0)]

private theorem sqrt_sq' (t U : ℝ) : Real.sqrt (U ^ 2 + 16 * t ^ 2) ^ 2 = U ^ 2 + 16 * t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem singletEnergy_quadratic (t U : ℝ) :
    singletEnergy t U ^ 2 - U * singletEnergy t U = 4 * t ^ 2 := by
  unfold singletEnergy; linear_combination (1 / 4 : ℝ) * sqrt_sq' t U

private theorem singletEnergy_nonpos (t U : ℝ) : singletEnergy t U ≤ 0 := by
  unfold singletEnergy
  have : U ≤ Real.sqrt (U ^ 2 + 16 * t ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  linarith

/-- **(a) Singlet eigenvector.** `H v = E₀ v` for `v = (2t, −2t, −E₀, −E₀)`. -/
theorem hubbard_mulVec_singlet (t U : ℝ) :
    hubbard t U *ᵥ singletVec t U = singletEnergy t U • singletVec t U := by
  have hq := singletEnergy_quadratic t U
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [hubbard, singletVec, hopping, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      fromBlocks] <;> first | ring1 | linear_combination hq

/-- **(a)** The singlet vector is nonzero when the hopping is. -/
theorem singletVec_ne_zero (t U : ℝ) (ht : t ≠ 0) : singletVec t U ≠ 0 := by
  intro h
  have := congrFun h (Sum.inl 0)
  simp [singletVec] at this
  exact ht this

/-- **(a) Ground energy.** For `U > 0`, `E₀ ‖φ‖² ≤ ⟨φ, H φ⟩` for every `φ`, so `E₀` is the lowest
eigenvalue of the sector. -/
theorem singletEnergy_le_quadForm (t U : ℝ) (hU : 0 < U) (φ : Fin 2 ⊕ Fin 2 → ℝ) :
    singletEnergy t U * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (hubbard t U *ᵥ φ) := by
  have hq := singletEnergy_quadratic t U
  have hE := singletEnergy_nonpos t U
  set E := singletEnergy t U
  simp only [hubbard, hopping, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    fromBlocks, of_apply, Sum.elim_inl, Sum.elim_inr]
  simp
  set a := φ (Sum.inl 0); set b := φ (Sum.inl 1); set c := φ (Sum.inr 0)
  set d := φ (Sum.inr 1)
  -- (U − E) Q = ((U − E) p − 2 t s)², with s = a − b, p = c + d
  have hUE : 0 < U - E := by linarith
  have hkey : 0 ≤ -E * (a - b) ^ 2 - 4 * t * (a - b) * (c + d) + (U - E) * (c + d) ^ 2 := by
    have h : (U - E) * (-E * (a - b) ^ 2 - 4 * t * (a - b) * (c + d) + (U - E) * (c + d) ^ 2)
        = ((U - E) * (c + d) - 2 * t * (a - b)) ^ 2 := by linear_combination (a - b) ^ 2 * hq
    exact nonneg_of_mul_nonneg_right (h ▸ sq_nonneg _) hUE
  nlinarith [sq_nonneg (a + b), sq_nonneg (c - d)]

/-- **(b) Triplet.** The covalent symmetric combination has energy `0`. -/
theorem hubbard_mulVec_triplet (t U : ℝ) : hubbard t U *ᵥ tripletVec = (0 : ℝ) • tripletVec := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [hubbard, tripletVec, hopping, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      fromBlocks]

/-- **(b) Exact splitting.** `J_exact = (√(U² + 16t²) − U)/2`. -/
theorem exactJ_eq (t U : ℝ) : exactJ t U = (Real.sqrt (U ^ 2 + 16 * t ^ 2) - U) / 2 := by
  unfold exactJ singletEnergy; ring

/-- **(b) Singlet–triplet ordering.** The singlet lies strictly below the triplet when `t ≠ 0`.
The effective antiferromagnetic interpretation additionally uses repulsive strong coupling. -/
theorem exactJ_pos (t U : ℝ) (ht : t ≠ 0) : 0 < exactJ t U := by
  rw [exactJ_eq]
  have : U < Real.sqrt (U ^ 2 + 16 * t ^ 2) := by
    rcases le_or_gt U 0 with h | h
    · exact lt_of_le_of_lt h (Real.sqrt_pos.mpr (by positivity))
    · exact Real.lt_sqrt_of_sq_lt (by have := pow_pos (sq_pos_of_ne_zero ht) 1; nlinarith)
  linarith

/-- With `d = √(U² + 16t²) − U ≥ 0`: `d (d + 2U) = 16 t²` and `J_exact = d / 2`. -/
private theorem gap_facts (t U : ℝ) :
    0 ≤ exactJ t U ∧ 2 * exactJ t U * (2 * exactJ t U + 2 * U) = 16 * t ^ 2 := by
  rw [exactJ_eq]
  have hle : U ≤ Real.sqrt (U ^ 2 + 16 * t ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  exact ⟨by linarith, by linear_combination sqrt_sq' t U⟩

/-- **(c) Upper bound.** `J_exact ≤ 4t²/U` for `U > 0`. -/
theorem exactJ_le (t U : ℝ) (hU : 0 < U) : exactJ t U ≤ 4 * t ^ 2 / U := by
  obtain ⟨hJ, hd⟩ := gap_facts t U
  rw [le_div_iff₀ hU]
  nlinarith

/-- **(c) Leading order.** `|J_exact − 4t²/U| ≤ 16t⁴/U³` for `U > 0`. -/
theorem abs_exactJ_sub_le (t U : ℝ) (hU : 0 < U) :
    |exactJ t U - 4 * t ^ 2 / U| ≤ 16 * t ^ 4 / U ^ 3 := by
  obtain ⟨hJ, hd⟩ := gap_facts t U
  have hup := exactJ_le t U hU
  rw [abs_of_nonpos (by linarith), neg_sub]
  set J := exactJ t U
  have ht2 : t ^ 2 = J * (J + U) / 4 := by linarith
  have ht4 : t ^ 4 = (J * (J + U) / 4) ^ 2 := by rw [← ht2]; ring
  rw [ht2, ht4, sub_le_iff_le_add, div_add' _ _ _ (by positivity), div_le_div_iff₀ hU (by positivity)]
  nlinarith [mul_nonneg hJ hU.le, mul_nonneg (mul_nonneg hJ hJ) hU.le,
    mul_nonneg (mul_nonneg hJ hJ) (mul_nonneg hJ hJ), pow_pos hU 3,
    mul_nonneg (mul_nonneg (mul_nonneg hJ hJ) hU.le) hU.le,
    mul_nonneg (mul_nonneg (mul_nonneg hJ hJ) hJ) hU.le]

/-- **(d) Second-order effective Hamiltonian.** `H_eff = −(2t²/U)(1 − P)` on the covalent block. -/
theorem effExchange_eq (t U : ℝ) (hU : 0 < U) :
    effExchange t U = (-(2 * t ^ 2 / U) : ℂ) • (1 - covSwap) := by
  have hU' : (U : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hinv : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • 1)⁻¹ =
      (-(U : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [zero_smul, zero_sub, smul_mul_assoc, Matrix.one_mul, smul_neg, ← neg_smul, smul_smul]
    simp [hU']
  rw [effExchange, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hopping, covSwap, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem spinDot_covalent :
    spinDot.submatrix covalentSpin covalentSpin = !![-1 / 4, 1 / 2; 1 / 2, -1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, covalentSpin, spinDot, pauliX, pauliY, pauliZ,
      kroneckerMap_apply] <;> norm_num

/-- **(d) Heisenberg form.** `H_eff = J (S₁·S₂ − 1/4)` on the `S_z = 0` spin states, with
`J = 4t²/U`. -/
theorem effExchange_eq_heisenberg (t U : ℝ) (hU : 0 < U) :
    effExchange t U = ((4 * t ^ 2 / U : ℝ) : ℂ) •
      (spinDot.submatrix covalentSpin covalentSpin - (1 / 4 : ℂ) • 1) := by
  rw [effExchange_eq t U hU, spinDot_covalent]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covSwap] <;> ring

end Coelestis.CondensedMatter
