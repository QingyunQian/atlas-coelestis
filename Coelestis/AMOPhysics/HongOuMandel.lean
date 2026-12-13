import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# AM-15 · Hong–Ou–Mandel effect (proofs)

Proofs of the statements in `CoelestisStatements/AMOPhysics/HongOuMandel.lean`, under the same
names; catalogue id AM-15. Definitions are copied verbatim from the statement file.

**Setting.** Two bosonic modes (the two input/output ports), one polarization and one frequency
mode each, so the photons are perfectly indistinguishable. A lossless linear-optical element is
given by its single-photon matrix `U : Matrix (Fin 2) (Fin 2) ℂ`, with convention
`a†ₙ ↦ Σₘ U m n a†ₘ` (input mode `n`, output mode `m`). The two-photon sector of the Fock space is
3-dimensional with basis `0 = |2,0⟩`, `1 = |1,1⟩`, `2 = |0,2⟩`.

**How the two-photon action is obtained (derived, not hand-written).** Two identical bosons live in
the symmetric subspace of `ℂ² ⊗ ℂ²` and evolve by `U ⊗ U` (`Matrix.kronecker`). `twoPhotonBasis`
embeds the number states as `|2,0⟩ ↦ e₀⊗e₀`, `|1,1⟩ ↦ (e₀⊗e₁ + e₁⊗e₀)/√2`, `|0,2⟩ ↦ e₁⊗e₁`, and
`twoPhotonMatrix U` is the 3 × 3 matrix `⟨m| U⊗U |n⟩` between these states. This is the
symmetric-tensor (permanent) rule; the 3 × 3 matrix is never written down by hand. Only the 50:50
splitter `beamSplitter5050 = (1/√2) [[1, 1], [1, −1]]` is an explicit input; other phase
conventions are covered by AM-15.2.

**Assumptions.** Unitarity (`U ∈ Matrix.unitaryGroup`, i.e. no loss) and balance
(`|Uᵢⱼ|² = 1/2` for all entries) are explicit hypotheses of AM-15.2; AM-15.1 holds for any `U`.

**Statements.** AM-15.1: the coincidence amplitude `⟨1,1| U |1,1⟩` is the permanent
`U₀₀U₁₁ + U₀₁U₁₀`. AM-15.2: it vanishes for every balanced unitary `U` (hence the coincidence
probability `|·|²` is zero), and in particular for the 50:50 splitter. AM-15.3: the 50:50 splitter
maps `|1,1⟩` to `(|2,0⟩ − |0,2⟩)/√2` (the sign of `|0,2⟩` depends on the splitter's phase
convention).

**Not covered here.** Distinguishable or partially distinguishable photons (temporal, spectral or
polarization mismatch) and hence the shape and visibility of the HOM dip; multimode wavepackets and
the delay dependence; losses and non-unitary elements; unbalanced splitters beyond the permanent
formula; detector efficiency, dark counts and higher photon numbers.

**Proof sketch.** AM-15.1: expand `⟨1,1| U⊗U |1,1⟩` over the four basis vectors of `ℂ² ⊗ ℂ²`; the
two `1/√2` factors give `1/2`, and the four terms pair up into `2 (U₀₀U₁₁ + U₀₁U₁₀)`.
AM-15.2: the `(0, 1)` entry of `U† U = 1` gives `conj U₀₀ · U₀₁ + conj U₁₀ · U₁₁ = 0`; multiplying by
`U₀₀ U₁₀` and using `U₀₀ conj U₀₀ = U₁₀ conj U₁₀ = 1/2` turns it into `½ (U₀₁U₁₀ + U₀₀U₁₁) = 0`.
The 50:50 case is direct arithmetic. AM-15.3: compute the three entries of column `|1,1⟩`, using
`(1/√2)³ · 2 = 1/√2`.
-/

namespace Coelestis.AMOPhysics

open Matrix Kronecker

/-- The two-photon number states of two modes, embedded in the symmetric part of `ℂ² ⊗ ℂ²`
(first-quantized two-photon space, index `(mode of photon 1, mode of photon 2)`):
`0 = |2,0⟩ ↦ e₀ ⊗ e₀`, `1 = |1,1⟩ ↦ (e₀ ⊗ e₁ + e₁ ⊗ e₀)/√2`, `2 = |0,2⟩ ↦ e₁ ⊗ e₁`. -/
noncomputable def twoPhotonBasis : Fin 3 → (Fin 2 × Fin 2 → ℂ)
  | 0 => Pi.single (0, 0) 1
  | 1 => ((Real.sqrt 2 : ℂ))⁻¹ • (Pi.single (0, 1) 1 + Pi.single (1, 0) 1)
  | 2 => Pi.single (1, 1) 1

/-- Action of a lossless two-mode linear-optical element on the two-photon sector, derived from its
single-photon matrix `U` (convention `a†ₙ ↦ Σₘ U m n a†ₘ`): the matrix elements
`⟨m| U ⊗ U |n⟩` of the two-photon evolution `U ⊗ U` between symmetrized number states. -/
noncomputable def twoPhotonMatrix (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun m n => star (twoPhotonBasis m) ⬝ᵥ ((U ⊗ₖ U) *ᵥ twoPhotonBasis n)

/-- The 50:50 (Hadamard-convention) beam splitter `(1/√2) [[1, 1], [1, −1]]`. -/
noncomputable def beamSplitter5050 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • !![1, 1; 1, -1]

private theorem sqrt2_inv_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← mul_inv, h, one_div]

/-- AM-15.1 · The `|1,1⟩ → |1,1⟩` (coincidence) amplitude is the permanent of `U`,
`U₀₀ U₁₁ + U₀₁ U₁₀`, for every single-photon matrix `U`. -/
theorem twoPhotonMatrix_coincidence (U : Matrix (Fin 2) (Fin 2) ℂ) :
    twoPhotonMatrix U 1 1 = U 0 0 * U 1 1 + U 0 1 * U 1 0 := by
  simp only [twoPhotonMatrix, twoPhotonBasis, dotProduct, mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, kroneckerMap_apply, Pi.star_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  simp [Prod.ext_iff]
  linear_combination (U 0 0 * U 1 1 + U 0 1 * U 1 0) * (2 : ℂ) * sqrt2_inv_mul_self

/-- AM-15.2 · Hong–Ou–Mandel effect for any balanced lossless beam splitter: if `U` is unitary and
every entry has `|Uᵢⱼ|² = 1/2`, the coincidence amplitude vanishes. -/
theorem hongOuMandel_balanced (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hUnitary : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hBalanced : ∀ i j, Complex.normSq (U i j) = 1 / 2) :
    twoPhotonMatrix U 1 1 = 0 := by
  rw [twoPhotonMatrix_coincidence]
  have hOrth : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
    have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hUnitary) 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hSq : ∀ i j, U i j * star (U i j) = 1 / 2 := fun i j => by
    rw [Complex.star_def, Complex.mul_conj, hBalanced]; norm_num
  linear_combination 2 * U 0 0 * U 1 0 * hOrth - 2 * U 0 1 * U 1 0 * hSq 0 0
    - 2 * U 1 1 * U 0 0 * hSq 1 0

/-- AM-15.2 (special case) · Zero coincidence amplitude for the 50:50 splitter
`(1/√2) [[1, 1], [1, −1]]`. -/
theorem hongOuMandel_5050 : twoPhotonMatrix beamSplitter5050 1 1 = 0 := by
  rw [twoPhotonMatrix_coincidence]
  simp [beamSplitter5050]

/-- AM-15.3 · Output state of `|1,1⟩` behind the 50:50 splitter: `(|2,0⟩ − |0,2⟩)/√2`, the two
photons always leave through the same port. -/
theorem hongOuMandel_output_5050 :
    twoPhotonMatrix beamSplitter5050 *ᵥ Pi.single 1 1 =
      ![((Real.sqrt 2 : ℂ))⁻¹, 0, -((Real.sqrt 2 : ℂ))⁻¹] := by
  ext m
  fin_cases m <;>
    simp only [twoPhotonMatrix, twoPhotonBasis, beamSplitter5050, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, kroneckerMap_apply,
      Pi.star_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;>
    simp [Prod.ext_iff]
  · linear_combination (2 : ℂ) * ((Real.sqrt 2 : ℂ))⁻¹ * sqrt2_inv_mul_self
  · linear_combination (-2 : ℂ) * ((Real.sqrt 2 : ℂ))⁻¹ * sqrt2_inv_mul_self

end Coelestis.AMOPhysics
