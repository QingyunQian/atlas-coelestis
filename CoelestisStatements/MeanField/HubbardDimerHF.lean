import DFT.Lattice.TDDFT.Frozen
import QM.Finite.GroundState

/-!
# MF-10 · Coulson–Fischer point of the symmetric Hubbard dimer

The dimer has two equivalent sites, hopping matrix element `−t` with `t > 0`, and on-site
repulsion `U ≥ 0`. At half filling in the collinear `S_z = 0` sector, a real Hartree–Fock
determinant is specified by one normalized spatial orbital for each spin. Restricted
Hartree–Fock (RHF) uses the same orbital for both spins. Unrestricted Hartree–Fock (UHF)
allows separate orbitals. The energy agrees with the expectation of the vendored
`DFT.Lattice.TDDFT.hubD` Hamiltonian in the up-spin-first basis.

Write `x = 2ab` and `z = a² − b²` for an orbital with site coefficients `(a,b)`.
The normalization identities reduce the UHF energy to a quadratic in the two hopping
coherences and the sum of the two site imbalances. Completing squares gives a global
minimum and its equality conditions on each side of `U = 2t`. The difference of the two
site imbalances detects nonzero local spin polarization. This is a variational result
for real collinear determinants on equivalent sites. It does not classify excited
stationary solutions, noncollinear determinants, or the molecular H₂ bond length.

Source: Carrascal, Ferrer, Smith and Burke (2015), §7A and Appendix E.
-/

namespace Coelestis.MeanField

/-- A real, normalized spatial orbital on the two sites of the Hubbard dimer. -/
structure DimerOrbital where
  left : ℝ
  right : ℝ
  norm_sq : left ^ 2 + right ^ 2 = 1

/-- Twice the off-diagonal entry of the orbital's one-particle density matrix. -/
def DimerOrbital.coherence (p : DimerOrbital) : ℝ := 2 * p.left * p.right

/-- Difference of the orbital's occupation probabilities between the two sites. -/
def DimerOrbital.imbalance (p : DimerOrbital) : ℝ := p.left ^ 2 - p.right ^ 2

/-- Coefficients of the determinant in the up-spin-first basis of `hubD`,
ordered by (up site, down site) as `(0,0), (0,1), (1,0), (1,1)`. -/
def dimerDet (p q : DimerOrbital) : Fin 4 → ℝ :=
  ![p.left * q.left, p.left * q.right, p.right * q.left, p.right * q.right]

/-- Hopping plus double-occupation energy for the two occupied spin orbitals. -/
noncomputable def dimerHFEnergy (t U : ℝ) (p q : DimerOrbital) : ℝ :=
  -t * (p.coherence + q.coherence) + (U / 2) * (1 + p.imbalance * q.imbalance)

/-- Global minimization over the real collinear UHF determinants. -/
def IsDimerUHFMin (t U : ℝ) (p q : DimerOrbital) : Prop :=
  ∀ p' q' : DimerOrbital, dimerHFEnergy t U p q ≤ dimerHFEnergy t U p' q'

/-- The closed-form restricted minimum energy. -/
noncomputable def dimerRHFEnergy (t U : ℝ) : ℝ := U / 2 - 2 * t

/-- The unrestricted minimum energy above the Coulson–Fischer point. -/
noncomputable def dimerBrokenEnergy (t U : ℝ) : ℝ := -2 * t ^ 2 / U

/-- MF-10.1. The Hartree–Fock energy is the expectation of the dimer Hamiltonian. -/
theorem dimerHFEnergy_eq_expectation (t U : ℝ) (p q : DimerOrbital) :
    dimerHFEnergy t U p q =
      QM.Finite.qf (DFT.Lattice.TDDFT.hubD t U) (dimerDet p q) := by
  sorry

/-- MF-10.2. The minimum over same-orbital determinants is `U/2 − 2t`. -/
theorem dimerRHF_minimum {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) :
    IsLeast (Set.range fun p : DimerOrbital => dimerHFEnergy t U p p)
      (dimerRHFEnergy t U) := by
  sorry

/-- MF-10.3. At or below the threshold, the UHF minimum equals the RHF minimum.
Every unrestricted minimizer has zero site imbalance in both orbitals. -/
theorem dimerUHF_below_threshold {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) (hWeak : U ≤ 2 * t) :
    IsLeast (Set.range fun pq : DimerOrbital × DimerOrbital => dimerHFEnergy t U pq.1 pq.2)
      (dimerRHFEnergy t U) ∧
    ∀ p q, IsDimerUHFMin t U p q →
      p.coherence = 1 ∧ q.coherence = 1 ∧ p.imbalance = 0 ∧ q.imbalance = 0 := by
  sorry

/-- MF-10.4. Above the threshold, the UHF minimum is `−2t²/U` and the RHF energy penalty
is `(U−2t)²/(2U)`. Every UHF minimizer has opposite, nonzero spin imbalances
of magnitude `√(1 − (2t/U)²)`. -/
theorem dimerUHF_above_threshold {t U : ℝ} (ht : 0 < t) (hStrong : 2 * t < U) :
    IsLeast (Set.range fun pq : DimerOrbital × DimerOrbital => dimerHFEnergy t U pq.1 pq.2)
      (dimerBrokenEnergy t U) ∧
    dimerRHFEnergy t U - dimerBrokenEnergy t U = (U - 2 * t) ^ 2 / (2 * U) ∧
    dimerBrokenEnergy t U < dimerRHFEnergy t U ∧
    ∀ p q, IsDimerUHFMin t U p q ↔
      p.coherence = 2 * t / U ∧ q.coherence = 2 * t / U ∧ p.imbalance + q.imbalance = 0 := by
  sorry

/-- MF-10.5. A globally minimizing UHF determinant with unequal site occupations
for the two spin orbitals exists exactly for `U > 2t`. -/
theorem dimerUHF_spin_breaking_iff {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) :
    (∃ p q, IsDimerUHFMin t U p q ∧ p.imbalance ≠ q.imbalance) ↔ 2 * t < U := by
  sorry

end Coelestis.MeanField
