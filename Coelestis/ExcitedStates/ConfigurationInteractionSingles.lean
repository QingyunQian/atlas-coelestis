import Coelestis.Correlation.FullCI
import QM.ManyBody.Wavefunction.Brillouin
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# ES-01 · Configuration interaction singles and Brillouin's theorem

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

private theorem orbitalVariation_zero {K : ℕ} (R : Finset (Fin K))
    {A : Matrix (Fin K) (Fin K) ℂ} (hA : A ∈ skewAdjoint (Matrix (Fin K) (Fin K) ℂ))
    {B : FockOp K} (hB : B.IsHermitian)
    (hZero : ∀ i ∈ R, ∀ a ∉ R, B (insert a (R.erase i)) R = 0) :
    (B *ᵥ (oneBody A *ᵥ Pi.single R 1)) ⬝ᵥ star (Pi.single R 1) +
      (B *ᵥ Pi.single R 1) ⬝ᵥ star (oneBody A *ᵥ Pi.single R 1) = 0 := by
  classical
  simp only [oneBody, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum,
    sum_dotProduct, star_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
  rw [hop_mulVec_single]
  split_ifs with hHop
  · rw [smul_smul, dot_single_left, dot_single_right]
    by_cases hai : a = i
    · subst a
      rw [Finset.insert_erase hHop.1, jwSign_mul_self, mul_one]
      have hStar : star (A i i) = -A i i := by
        simpa [star_eq_conjTranspose] using
          congrArg (fun M : Matrix (Fin K) (Fin K) ℂ => M i i) (skewAdjoint.mem_iff.mp hA)
      rw [hStar, neg_mul, add_neg_cancel]
    · have ha : a ∉ R := fun hm => hHop.2 (Finset.mem_erase.mpr ⟨hai, hm⟩)
      have hz := hZero i hHop.1 a ha
      rw [← hB.apply R (insert a (R.erase i)), hz, star_zero, mul_zero, mul_zero, add_zero]
  · simp

/-- Stationarity under all complex orbital rotations is equivalent to zero coupling
from the reference to every singly substituted determinant. -/
theorem hfStationary_iff_singleCouplings_zero {K : ℕ}
    (h : Matrix (Fin K) (Fin K) ℂ) (V : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    {u : Matrix (Fin K) (Fin K) ℂ} (hu : u ∈ unitaryGroup (Fin K) ℂ)
    (R : Finset (Fin K)) (hH : (ham h V).IsHermitian) :
    HFStationary h V u R ↔ ∀ i ∈ R, ∀ a ∉ R,
      inner ℂ (slaterState u (insert a (R.erase i))) (toFockCLM (ham h V) (slaterState u R)) = 0 := by
  constructor
  · intro hStat i hi a ha
    exact brillouin h V hu hH hStat hi ha
  · intro hZero A hA
    let B := (modeRot u)ᴴ * ham h V * modeRot u
    have hB : B.IsHermitian := by
      simpa [B, Matrix.mul_assoc] using isHermitian_conjTranspose_mul_mul (modeRot u) hH
    have hZero' : ∀ i ∈ R, ∀ a ∉ R, B (insert a (R.erase i)) R = 0 := by
      intro i hi a ha
      have hEntry := hZero i hi a ha
      have hState (S : Finset (Fin K)) :
          slaterState u S = WithLp.toLp 2 (modeRot u *ᵥ Pi.single S 1) := by
        rw [show slaterState u S = WithLp.toLp 2 (slaterState u S).ofLp from rfl,
          slaterState_ofLp']
      rw [hState, hState, inner_toLp_rot, dotProduct_comm, star_single_one,
        single_dotProduct, one_mul, mulVec_single_apply] at hEntry
      exact hEntry
    have hd := hasDerivAt_energy_rot hu (ham h V) A R
    change HasDerivAt _ ((B *ᵥ (oneBody A *ᵥ Pi.single R 1)) ⬝ᵥ star (Pi.single R 1) +
      (B *ᵥ Pi.single R 1) ⬝ᵥ star (oneBody A *ᵥ Pi.single R 1)) 0 at hd
    rw [orbitalVariation_zero R hA hB hZero'] at hd
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hFun : (fun t : ℝ => hfEnergy h V
        (rdm1 (slaterState (u * NormedSpace.exp ((t : ℂ) • A)) R))) =
        Complex.reCLM ∘ fun t : ℝ =>
          inner ℂ (slaterState (u * NormedSpace.exp ((t : ℂ) • A)) R)
            (toFockCLM (ham h V) (slaterState (u * NormedSpace.exp ((t : ℂ) • A)) R)) := by
      funext t
      rw [Function.comp_apply, Complex.reCLM_apply,
        ← energy_slater h V (Submonoid.mul_mem _ hu (exp_mem_unitaryGroup hA t))]
    rw [hFun, hre.deriv]
    simp

/-- At a stationary reference, including that determinant alongside the singles adds
a one-dimensional reference block to the CIS matrix. -/
theorem referenceSinglesMatrix_blockDiagonal {K : ℕ}
    {h : Matrix (Fin K) (Fin K) ℂ} {V : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    {u : Matrix (Fin K) (Fin K) ℂ} (hu : u ∈ unitaryGroup (Fin K) ℂ)
    {R : Finset (Fin K)} (hH : (ham h V).IsHermitian) (hStat : HFStationary h V u R) :
    referenceSinglesMatrix R u (ham h V) =
      fromBlocks (Matrix.of fun _ _ : Unit => referenceEnergy R u (ham h V))
        0 0 (cisMatrix R u (ham h V)) := by
  have hLower (S : SingleConfiguration R) :
      Correlation.fciMatrix R.card u (ham h V) S.1 ⟨R, rfl⟩ = 0 := by
    obtain ⟨i, hi, a, ha, hS⟩ := S.2
    change inner ℂ (slaterState u S.1.1) (toFockCLM (ham h V) (slaterState u R)) = 0
    rw [hS]
    exact (hfStationary_iff_singleCouplings_zero h V hu R hH).mp hStat i hi a ha
  have hUpper (S : SingleConfiguration R) :
      Correlation.fciMatrix R.card u (ham h V) ⟨R, rfl⟩ S.1 = 0 := by
    rw [← (Correlation.fciMatrix_isHermitian (u := u) (N := R.card) hH).apply,
      hLower, star_zero]
  ext (i | i) (j | j)
  · rfl
  · exact hUpper j
  · exact hLower i
  · rfl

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
  classical
  let D := cisMatrix R u (ham h V) - referenceEnergy R u (ham h V) • 1
  have hShift : referenceSinglesMatrix R u (ham h V) - referenceEnergy R u (ham h V) • 1 =
      fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 D := by
    rw [referenceSinglesMatrix_blockDiagonal hu hH hStat]
    ext (i | i) (j | j)
    · cases i
      cases j
      simp
    · simp
    · simp
    · simp [D, Matrix.one_apply]
  rw [hShift]
  constructor
  · intro hPos
    exact hPos.submatrix Sum.inr
  · intro hPos
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_zero.fromBlocks (by simp) hPos.1)
    intro x
    rw [← Sum.elim_comp_inl_inr x]
    simp only [fromBlocks_mulVec, zero_mulVec, zero_add, Function.star_sumElim,
      sumElim_dotProduct_sumElim, dotProduct_zero]
    exact hPos.dotProduct_mulVec_nonneg _

end Coelestis.ExcitedStates
