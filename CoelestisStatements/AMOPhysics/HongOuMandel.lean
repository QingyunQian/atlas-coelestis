import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# AM-15 · Hong–Ou–Mandel effect (statement)

**Theory.** When two identical single photons enter the two input ports of a lossless 50:50 beam
splitter at the same time, they never leave through different output ports: the amplitude for
one photon in each output (a coincidence) cancels, because the two ways to get it (both
transmitted, both reflected) interfere destructively (Hong, Ou and Mandel 1987).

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/HongOuMandel.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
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

/-- AM-15.1 · The `|1,1⟩ → |1,1⟩` (coincidence) amplitude is the permanent of `U`,
`U₀₀ U₁₁ + U₀₁ U₁₀`, for every single-photon matrix `U`. -/
theorem twoPhotonMatrix_coincidence (U : Matrix (Fin 2) (Fin 2) ℂ) :
    twoPhotonMatrix U 1 1 = U 0 0 * U 1 1 + U 0 1 * U 1 0 := by
  sorry

/-- AM-15.2 · Hong–Ou–Mandel effect for any balanced lossless beam splitter: if `U` is unitary and
every entry has `|Uᵢⱼ|² = 1/2`, the coincidence amplitude vanishes. -/
theorem hongOuMandel_balanced (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hUnitary : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hBalanced : ∀ i j, Complex.normSq (U i j) = 1 / 2) :
    twoPhotonMatrix U 1 1 = 0 := by
  sorry

/-- AM-15.2 (special case) · Zero coincidence amplitude for the 50:50 splitter
`(1/√2) [[1, 1], [1, −1]]`. -/
theorem hongOuMandel_5050 : twoPhotonMatrix beamSplitter5050 1 1 = 0 := by
  sorry

/-- AM-15.3 · Output state of `|1,1⟩` behind the 50:50 splitter: `(|2,0⟩ − |0,2⟩)/√2`, the two
photons always leave through the same port. -/
theorem hongOuMandel_output_5050 :
    twoPhotonMatrix beamSplitter5050 *ᵥ Pi.single 1 1 =
      ![((Real.sqrt 2 : ℂ))⁻¹, 0, -((Real.sqrt 2 : ℂ))⁻¹] := by
  sorry

end Coelestis.AMOPhysics
