import CoelestisStatements.Correlation.FullCI
import QM.ManyBody.Wavefunction.Brillouin
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# ES-01 · Configuration interaction singles and Brillouin's theorem (statements)

Work in a finite complex orthonormal spin-orbital basis, with a unitary orbital matrix, an
occupation set for the reference determinant, and a Hermitian one- plus two-body Hamiltonian.
Hartree–Fock stationarity means the energy derivative vanishes along every anti-Hermitian orbital
generator. The CIS matrix is the singles-only principal submatrix of the FCI matrix of CR-01.
A second compression includes the reference and singles together.

The forward Brillouin implication is the existing `QM.ManyBody.brillouin` theorem. For the
converse, expand the first-order determinant variation into the actions of the one-body
creation and annihilation pairs. Each action is zero, diagonal on the reference, or a single
substitution. The single terms vanish by the hypothesis and the diagonal terms cancel because
the generator is anti-Hermitian. With both couplings zero by Hermiticity, the enlarged matrix
is a direct sum. The reference minimizes the enlarged Rayleigh quotient exactly when the CIS
matrix shifted by the reference energy is positive semidefinite.
-/

namespace Coelestis.ExcitedStates

open Matrix QM.ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Single substitutions from the reference, indexed by their resulting occupation sets. -/
abbrev SingleConfiguration {K : ℕ} (R : Finset (Fin K)) :=
  {S : Conf K R.card // ∃ i ∈ R, ∃ a ∉ R, S.1 = insert a (R.erase i)}

/-- The orbital stationarity condition for the Hartree–Fock energy at the reference. -/
def HFStationary {K : ℕ} (h : Matrix (Fin K) (Fin K) ℂ)
    (V : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (u : Matrix (Fin K) (Fin K) ℂ) (R : Finset (Fin K)) : Prop :=
  ∀ A ∈ skewAdjoint (Matrix (Fin K) (Fin K) ℂ),
    deriv (fun t : ℝ => hfEnergy h V
      (rdm1 (slaterState (u * NormedSpace.exp ((t : ℂ) • A)) R))) 0 = 0

/-- The CIS matrix, restricted to the singly substituted determinants. -/
noncomputable def cisMatrix {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (SingleConfiguration R) (SingleConfiguration R) ℂ :=
  (Correlation.fciMatrix R.card u H).submatrix Subtype.val Subtype.val

/-- The reference-plus-singles compression, with the reference first. -/
noncomputable def referenceSinglesMatrix {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (Unit ⊕ SingleConfiguration R) (Unit ⊕ SingleConfiguration R) ℂ :=
  let config : Unit ⊕ SingleConfiguration R → Conf K R.card :=
    Sum.elim (fun _ => ⟨R, rfl⟩) Subtype.val
  (Correlation.fciMatrix R.card u H).submatrix config config

/-- The determinant energy at the reference (real for Hermitian `H`). -/
noncomputable def referenceEnergy {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) : ℂ :=
  Correlation.fciMatrix R.card u H ⟨R, rfl⟩ ⟨R, rfl⟩

/-- Stationarity under all complex orbital rotations is equivalent to zero coupling
from the reference to every singly substituted determinant. -/
theorem hfStationary_iff_singleCouplings_zero {K : ℕ}
    (h : Matrix (Fin K) (Fin K) ℂ) (V : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    {u : Matrix (Fin K) (Fin K) ℂ} (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (R : Finset (Fin K)) (hH : (ham h V).IsHermitian) :
    HFStationary h V u R ↔ ∀ i ∈ R, ∀ a ∉ R,
      inner ℂ (slaterState u (insert a (R.erase i))) (toFockCLM (ham h V) (slaterState u R)) = 0 := by
  sorry

/-- At a stationary reference, including that determinant alongside the singles adds
a one-dimensional reference block to the CIS matrix. -/
theorem referenceSinglesMatrix_blockDiagonal {K : ℕ}
    {h : Matrix (Fin K) (Fin K) ℂ} {V : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    {u : Matrix (Fin K) (Fin K) ℂ} (hu : u ∈ unitaryGroup (Fin K) ℂ)
    {R : Finset (Fin K)} (hH : (ham h V).IsHermitian) (hStat : HFStationary h V u R) :
    referenceSinglesMatrix R u (ham h V) =
      fromBlocks (Matrix.of fun _ _ : Unit => referenceEnergy R u (ham h V))
        0 0 (cisMatrix R u (ham h V)) := by
  sorry

/-- At a stationary reference, its energy is a lower bound to the Rayleigh quotients
of the reference-plus-singles compression exactly when the shifted CIS matrix is positive
semidefinite. Equality may occur for other vectors, including nonzero singles vectors. -/
theorem referenceSinglesMatrix_ground_iff {K : ℕ}
    {h : Matrix (Fin K) (Fin K) ℂ} {V : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    {u : Matrix (Fin K) (Fin K) ℂ} (hu : u ∈ unitaryGroup (Fin K) ℂ)
    {R : Finset (Fin K)} (hH : (ham h V).IsHermitian) (hStat : HFStationary h V u R) :
    (referenceSinglesMatrix R u (ham h V) -
      referenceEnergy R u (ham h V) • 1).PosSemidef ↔
      (cisMatrix R u (ham h V) - referenceEnergy R u (ham h V) • 1).PosSemidef := by
  sorry

end Coelestis.ExcitedStates
