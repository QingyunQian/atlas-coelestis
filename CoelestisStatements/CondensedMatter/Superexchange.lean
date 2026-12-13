import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CD-08 · Superexchange in the two-site Hubbard model (statement)

**Theory.** Anderson's superexchange: at half filling and large on-site repulsion `U`, virtual
hopping of an electron onto an occupied neighbour lowers the spin singlet relative to the triplet,
so the low-energy spin physics is a Heisenberg antiferromagnet with `J = 4t²/U`. This file states
the result for the smallest system where it holds: the two-site (dimer) Hubbard model with two
electrons.

**Setting.** Two sites `1, 2`, hopping `t` (real), on-site repulsion `U`,
`H = −t Σ_σ (c†_{1σ} c_{2σ} + c†_{2σ} c_{1σ}) + U Σ_i n_{i↑} n_{i↓}`, two electrons, `S_z = 0`.
The sector is spanned by four states, ordered as `Fin 2 ⊕ Fin 2` (covalent ⊕ ionic):
* `inl 0 = |↑,↓⟩ = c†_{1↑} c†_{2↓} |0⟩`, `inl 1 = |↓,↑⟩ = c†_{1↓} c†_{2↑} |0⟩`
  (covalent: one electron per site, creation operators in **site order**, site 1 first);
* `inr 0 = |D₁⟩ = c†_{1↑} c†_{1↓} |0⟩`, `inr 1 = |D₂⟩ = c†_{2↑} c†_{2↓} |0⟩`
  (ionic: both electrons on one site, up spin created first).

**Fermionic sign convention.** With these kets the anticommutation relations give
`H |↑,↓⟩ = −t (|D₁⟩ + |D₂⟩)` and `H |↓,↑⟩ = +t (|D₁⟩ + |D₂⟩)`, and `H |Dᵢ⟩ = U |Dᵢ⟩ + (hops)`.
So `H` is the real symmetric block matrix `fromBlocks 0 B Bᵀ (U · 1)` with covalent–ionic block
`B = [[−t, −t], [t, t]]` (`hopping`). In this site-ordered convention the spin singlet is
`|↑,↓⟩ − |↓,↑⟩` and the `S_z = 0` triplet is `|↑,↓⟩ + |↓,↑⟩`; a different ordering of creation
operators flips the sign of one covalent ket and exchanges these two descriptions.

**Statements.**
* (a) `hubbard_mulVec_singlet`, `singletVec_ne_zero`, `singletEnergy_le_quadForm`: the vector
  `(2t, −2t, −E₀, −E₀)` is an eigenvector with energy `E₀ = (U − √(U² + 16t²))/2`, nonzero for
  `t ≠ 0`, and `E₀` is the ground energy of the sector (`E₀ ‖φ‖² ≤ ⟨φ, Hφ⟩` for all `φ`, `U > 0`).
* (b) `hubbard_mulVec_triplet`, `exactJ_eq`, `exactJ_pos`: the triplet `|↑,↓⟩ + |↓,↑⟩` has energy
  `0`, so the exact singlet–triplet splitting is `J_exact = (√(U² + 16t²) − U)/2`, positive
  for `t ≠ 0`. Its effective antiferromagnetic superexchange interpretation is restricted
  to the repulsive, strong-coupling regime; positive splitting alone does not establish it for `U < 0`.
* (c) `exactJ_le`, `abs_exactJ_sub_le`: for `U > 0`, `J_exact ≤ 4t²/U` and
  `|J_exact − 4t²/U| ≤ 16t⁴/U³`, so `4t²/U` is the leading order in `t/U`.
* (d) `effExchange_eq`, `effExchange_eq_heisenberg`: the second-order (Löwdin, CR-03) effective
  Hamiltonian on the covalent block at the covalent energy `0`,
  `H_eff = B (0 − U · 1)⁻¹ Bᵀ`, equals `−(2t²/U)(1 − P)` with `P` the spin swap, and equals
  `J (S₁·S₂ − 1/4)` with `J = 4t²/U`, where `S₁·S₂ = ¼ Σₐ σᵃ ⊗ σᵃ` is restricted to the
  `S_z = 0` spin states `|↑↓⟩, |↓↑⟩` (spin label `0 = ↑`, `1 = ↓`).

**Assumptions.** Real `t`; `U > 0` where stated (repulsive); `t ≠ 0` where a nonzero hopping is
needed. Only the `S_z = 0` sector is written out; the `S_z = ±1` triplets `|↑,↑⟩, |↓,↓⟩` are
Pauli-blocked eigenstates of energy `0` and are not part of the matrix.

**Not covered here.** The general lattice (superexchange on many sites and the Heisenberg model on
a lattice), higher orders of the `t/U` expansion (ring exchange, the `t⁴/U³` terms as operators),
doping away from half filling (the `t–J` model), the Schrieffer–Wolff unitary transformation, and
the `S_z = ±1` sectors as matrices.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CondensedMatter/Superexchange.lean` under the same names.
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

/-- **(a) Singlet eigenvector.** `H v = E₀ v` for `v = (2t, −2t, −E₀, −E₀)`. -/
theorem hubbard_mulVec_singlet (t U : ℝ) :
    hubbard t U *ᵥ singletVec t U = singletEnergy t U • singletVec t U := by
  sorry

/-- **(a)** The singlet vector is nonzero when the hopping is. -/
theorem singletVec_ne_zero (t U : ℝ) (ht : t ≠ 0) : singletVec t U ≠ 0 := by
  sorry

/-- **(a) Ground energy.** For `U > 0`, `E₀ ‖φ‖² ≤ ⟨φ, H φ⟩` for every `φ`, so `E₀` is the lowest
eigenvalue of the sector. -/
theorem singletEnergy_le_quadForm (t U : ℝ) (hU : 0 < U) (φ : Fin 2 ⊕ Fin 2 → ℝ) :
    singletEnergy t U * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (hubbard t U *ᵥ φ) := by
  sorry

/-- **(b) Triplet.** The covalent symmetric combination has energy `0`. -/
theorem hubbard_mulVec_triplet (t U : ℝ) : hubbard t U *ᵥ tripletVec = (0 : ℝ) • tripletVec := by
  sorry

/-- **(b) Exact splitting.** `J_exact = (√(U² + 16t²) − U)/2`. -/
theorem exactJ_eq (t U : ℝ) : exactJ t U = (Real.sqrt (U ^ 2 + 16 * t ^ 2) - U) / 2 := by
  sorry

/-- **(b) Singlet–triplet ordering.** The singlet lies strictly below the triplet when `t ≠ 0`.
The effective antiferromagnetic interpretation additionally uses repulsive strong coupling. -/
theorem exactJ_pos (t U : ℝ) (ht : t ≠ 0) : 0 < exactJ t U := by
  sorry

/-- **(c) Upper bound.** `J_exact ≤ 4t²/U` for `U > 0`. -/
theorem exactJ_le (t U : ℝ) (hU : 0 < U) : exactJ t U ≤ 4 * t ^ 2 / U := by
  sorry

/-- **(c) Leading order.** `|J_exact − 4t²/U| ≤ 16t⁴/U³` for `U > 0`. -/
theorem abs_exactJ_sub_le (t U : ℝ) (hU : 0 < U) :
    |exactJ t U - 4 * t ^ 2 / U| ≤ 16 * t ^ 4 / U ^ 3 := by
  sorry

/-- **(d) Second-order effective Hamiltonian.** `H_eff = −(2t²/U)(1 − P)` on the covalent block. -/
theorem effExchange_eq (t U : ℝ) (hU : 0 < U) :
    effExchange t U = (-(2 * t ^ 2 / U) : ℂ) • (1 - covSwap) := by
  sorry

/-- **(d) Heisenberg form.** `H_eff = J (S₁·S₂ − 1/4)` on the `S_z = 0` spin states, with
`J = 4t²/U`. -/
theorem effExchange_eq_heisenberg (t U : ℝ) (hU : 0 < U) :
    effExchange t U = ((4 * t ^ 2 / U : ℝ) : ℂ) •
      (spinDot.submatrix covalentSpin covalentSpin - (1 / 4 : ℂ) • 1) := by
  sorry

end Coelestis.CondensedMatter
