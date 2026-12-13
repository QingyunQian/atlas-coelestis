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

private theorem orbital_circle (p : DimerOrbital) :
    p.coherence ^ 2 + p.imbalance ^ 2 = 1 := by
  unfold DimerOrbital.coherence DimerOrbital.imbalance
  linear_combination (p.left ^ 2 + p.right ^ 2 + 1) * p.norm_sq

private theorem coherence_le_one (p : DimerOrbital) : p.coherence ≤ 1 := by
  unfold DimerOrbital.coherence
  nlinarith [p.norm_sq, sq_nonneg (p.left - p.right)]

/-- Every point on the orbital circle with nonnegative coherence is attained by
nonnegative site coefficients. -/
private theorem orbital_exists {x z : ℝ} (hx : 0 ≤ x) (hCircle : x ^ 2 + z ^ 2 = 1) :
    ∃ p : DimerOrbital, p.coherence = x ∧ p.imbalance = z := by
  have hzLow : 0 ≤ (1 + z) / 2 := by
    by_contra! h
    nlinarith [sq_nonneg x, mul_pos (show 0 < -1 - z by linarith)
      (show 0 < 1 - z by linarith)]
  have hzHigh : 0 ≤ (1 - z) / 2 := by
    by_contra! h
    nlinarith [sq_nonneg x, mul_pos (show 0 < z - 1 by linarith)
      (show 0 < z + 1 by linarith)]
  let a := Real.sqrt ((1 + z) / 2)
  let b := Real.sqrt ((1 - z) / 2)
  have ha : a ^ 2 = (1 + z) / 2 := Real.sq_sqrt hzLow
  have hb : b ^ 2 = (1 - z) / 2 := Real.sq_sqrt hzHigh
  refine ⟨⟨a, b, by linarith⟩, ?_, ?_⟩
  · change 2 * a * b = x
    have hab : (2 * a * b) ^ 2 = x ^ 2 := by
      rw [show (2 * a * b) ^ 2 = 4 * (a ^ 2) * (b ^ 2) by ring, ha, hb]
      nlinarith
    have hNonneg : 0 ≤ 2 * a * b :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hab).elim id fun h => by linarith
  · change a ^ 2 - b ^ 2 = z
    linarith

private theorem energy_quadratic (t U : ℝ) (p q : DimerOrbital) :
    dimerHFEnergy t U p q =
      U / 4 * (p.coherence ^ 2 + q.coherence ^ 2 + (p.imbalance + q.imbalance) ^ 2)
        - t * (p.coherence + q.coherence) := by
  unfold dimerHFEnergy
  linear_combination -U / 4 * (orbital_circle p + orbital_circle q)

private theorem weak_energy_gap (t U : ℝ) (p q : DimerOrbital) :
    dimerHFEnergy t U p q - dimerRHFEnergy t U =
      U / 4 * ((p.coherence - 1) ^ 2 + (q.coherence - 1) ^ 2 +
        (p.imbalance + q.imbalance) ^ 2) +
        (t - U / 2) * ((1 - p.coherence) + (1 - q.coherence)) := by
  rw [energy_quadratic, dimerRHFEnergy]
  ring

private theorem strong_energy_gap {t U : ℝ} (hU : U ≠ 0) (p q : DimerOrbital) :
    dimerHFEnergy t U p q - dimerBrokenEnergy t U =
      U / 4 * ((p.coherence - 2 * t / U) ^ 2 + (q.coherence - 2 * t / U) ^ 2 +
        (p.imbalance + q.imbalance) ^ 2) := by
  rw [energy_quadratic, dimerBrokenEnergy]
  field_simp
  ; ring

private theorem broken_circle {t U : ℝ} (ht : 0 < t) (hStrong : 2 * t < U) :
    ∃ z : ℝ, 0 < z ∧ (2 * t / U) ^ 2 + z ^ 2 = 1 := by
  have hU : 0 < U := by linarith
  have hxPos : 0 < 2 * t / U := div_pos (by linarith) hU
  have hxLt : 2 * t / U < 1 := (div_lt_one hU).2 hStrong
  have hRad : 0 < 1 - (2 * t / U) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hxLt) (show 0 < 1 + 2 * t / U by linarith)]
  refine ⟨Real.sqrt _, Real.sqrt_pos.mpr hRad, ?_⟩
  rw [Real.sq_sqrt hRad.le]
  ring

/-- MF-10.1. The Hartree–Fock energy is the expectation of the dimer Hamiltonian. -/
theorem dimerHFEnergy_eq_expectation (t U : ℝ) (p q : DimerOrbital) :
    dimerHFEnergy t U p q =
      QM.Finite.qf (DFT.Lattice.TDDFT.hubD t U) (dimerDet p q) := by
  simp [dimerHFEnergy, dimerDet, DimerOrbital.coherence, DimerOrbital.imbalance, QM.Finite.qf,
    DFT.Lattice.TDDFT.hubD, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hNorm : (p.left ^ 2 + p.right ^ 2) * (q.left ^ 2 + q.right ^ 2) = 1 := by
    rw [p.norm_sq, q.norm_sq, one_mul]
  linear_combination -U / 2 * hNorm +
    2 * t * p.left * p.right * q.norm_sq + 2 * t * q.left * q.right * p.norm_sq

/-- MF-10.2. The minimum over same-orbital determinants is `U/2 − 2t`. -/
theorem dimerRHF_minimum {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) :
    IsLeast (Set.range fun p : DimerOrbital => dimerHFEnergy t U p p)
      (dimerRHFEnergy t U) := by
  obtain ⟨p, hx, hz⟩ := orbital_exists (x := 1) (z := 0) (by norm_num) (by norm_num)
  refine ⟨⟨p, ?_⟩, ?_⟩
  · change dimerHFEnergy t U p p = dimerRHFEnergy t U
    rw [dimerHFEnergy, hx, hz, dimerRHFEnergy]
    ring
  rintro _ ⟨q, rfl⟩
  unfold dimerRHFEnergy dimerHFEnergy
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (coherence_le_one q)),
    mul_nonneg hU (sq_nonneg q.imbalance)]

/-- MF-10.3. At or below the threshold, the UHF minimum equals the RHF minimum.
Every unrestricted minimizer has zero site imbalance in both orbitals. -/
theorem dimerUHF_below_threshold {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) (hWeak : U ≤ 2 * t) :
    IsLeast (Set.range fun pq : DimerOrbital × DimerOrbital => dimerHFEnergy t U pq.1 pq.2)
      (dimerRHFEnergy t U) ∧
    ∀ p q, IsDimerUHFMin t U p q →
      p.coherence = 1 ∧ q.coherence = 1 ∧ p.imbalance = 0 ∧ q.imbalance = 0 := by
  obtain ⟨p₀, hx₀, hz₀⟩ := orbital_exists (x := 1) (z := 0) (by norm_num) (by norm_num)
  have hRHF : dimerHFEnergy t U p₀ p₀ = dimerRHFEnergy t U := by
    rw [dimerHFEnergy, hx₀, hz₀, dimerRHFEnergy]
    ring
  have hBound (p q : DimerOrbital) : dimerRHFEnergy t U ≤ dimerHFEnergy t U p q := by
    apply sub_nonneg.mp
    rw [weak_energy_gap]
    exact add_nonneg (mul_nonneg (by positivity) (by positivity))
      (mul_nonneg (by linarith) (add_nonneg (sub_nonneg.mpr (coherence_le_one p))
        (sub_nonneg.mpr (coherence_le_one q))))
  refine ⟨⟨⟨(p₀, p₀), hRHF⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨p, q⟩, rfl⟩
    exact hBound p q
  intro p q hMin
  have hEnergy := le_antisymm (hRHF ▸ hMin p₀ p₀) (hBound p q)
  have hSum : (p.coherence - 1) ^ 2 + (q.coherence - 1) ^ 2 = 0 := by
    have hGap := weak_energy_gap t U p q
    rw [hEnergy, sub_self] at hGap
    have hp := sub_nonneg.mpr (coherence_le_one p)
    have hq := sub_nonneg.mpr (coherence_le_one q)
    have hLinear : 0 ≤ (t - U / 2) * ((1 - p.coherence) + (1 - q.coherence)) :=
      mul_nonneg (by linarith) (add_nonneg hp hq)
    rcases hU.eq_or_lt with hZero | hPos
    · rw [← hZero] at hGap
      have hSumZero : (1 - p.coherence) + (1 - q.coherence) = 0 := by
        apply (mul_eq_zero.mp _).resolve_left ht.ne'
        simpa using hGap.symm
      have hxp : p.coherence = 1 := by linarith
      have hxq : q.coherence = 1 := by linarith
      simp [hxp, hxq]
    · have hSqZero : (p.coherence - 1) ^ 2 + (q.coherence - 1) ^ 2 +
          (p.imbalance + q.imbalance) ^ 2 = 0 := by
        apply (mul_eq_zero.mp _).resolve_left (show U / 4 ≠ 0 by positivity)
        have hProductNonneg : 0 ≤ U / 4 * ((p.coherence - 1) ^ 2 + (q.coherence - 1) ^ 2 +
            (p.imbalance + q.imbalance) ^ 2) :=
          mul_nonneg (by positivity) (by positivity)
        linarith
      nlinarith [sq_nonneg (p.coherence - 1), sq_nonneg (q.coherence - 1),
        sq_nonneg (p.imbalance + q.imbalance)]
  have hxp : p.coherence = 1 := by nlinarith [sq_nonneg (q.coherence - 1)]
  have hxq : q.coherence = 1 := by nlinarith [sq_nonneg (p.coherence - 1)]
  refine ⟨hxp, hxq, ?_, ?_⟩
  · have hp := orbital_circle p
    rw [hxp] at hp
    nlinarith
  · have hq := orbital_circle q
    rw [hxq] at hq
    nlinarith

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
  have hU : 0 < U := by linarith
  have hx : 0 ≤ 2 * t / U := by positivity
  obtain ⟨z, _, hz⟩ := broken_circle ht hStrong
  obtain ⟨p₀, hp₀, hz₀⟩ := orbital_exists hx hz
  obtain ⟨q₀, hq₀, hz₁⟩ := orbital_exists hx (z := -z) (by simpa using hz)
  have hEq (p q : DimerOrbital) : dimerHFEnergy t U p q = dimerBrokenEnergy t U ↔
      p.coherence = 2 * t / U ∧ q.coherence = 2 * t / U ∧ p.imbalance + q.imbalance = 0 := by
    constructor
    · intro hEnergy
      have hGap := strong_energy_gap (t := t) hU.ne' p q
      rw [hEnergy, sub_self] at hGap
      have hSquares := (mul_eq_zero.mp hGap.symm).resolve_left (show U / 4 ≠ 0 by positivity)
      exact ⟨by nlinarith [sq_nonneg (q.coherence - 2 * t / U),
          sq_nonneg (p.imbalance + q.imbalance)],
        by nlinarith [sq_nonneg (p.coherence - 2 * t / U),
          sq_nonneg (p.imbalance + q.imbalance)],
        by nlinarith [sq_nonneg (p.coherence - 2 * t / U),
          sq_nonneg (q.coherence - 2 * t / U)]⟩
    · rintro ⟨hp, hq, hz⟩
      apply sub_eq_zero.mp
      rw [strong_energy_gap hU.ne', hp, hq, hz]
      ring
  have hAttain := (hEq p₀ q₀).2 ⟨hp₀, hq₀, by linarith⟩
  have hBound (p q : DimerOrbital) : dimerBrokenEnergy t U ≤ dimerHFEnergy t U p q := by
    apply sub_nonneg.mp
    rw [strong_energy_gap hU.ne']
    positivity
  have hPenalty : dimerRHFEnergy t U - dimerBrokenEnergy t U = (U - 2 * t) ^ 2 / (2 * U) := by
    unfold dimerRHFEnergy dimerBrokenEnergy
    field_simp
    ; ring
  refine ⟨⟨⟨(p₀, q₀), hAttain⟩, ?_⟩, hPenalty, ?_, ?_⟩
  · rintro _ ⟨⟨p, q⟩, rfl⟩
    exact hBound p q
  · apply sub_pos.mp
    rw [hPenalty]
    exact div_pos (pow_pos (sub_pos.mpr hStrong) _) (by positivity)
  · intro p q
    rw [← hEq]
    exact ⟨fun h => le_antisymm (hAttain ▸ h p₀ q₀) (hBound p q),
      fun h p' q' => h ▸ hBound p' q'⟩

/-- MF-10.5. A globally minimizing UHF determinant with unequal site occupations
for the two spin orbitals exists exactly for `U > 2t`. -/
theorem dimerUHF_spin_breaking_iff {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) :
    (∃ p q, IsDimerUHFMin t U p q ∧ p.imbalance ≠ q.imbalance) ↔ 2 * t < U := by
  constructor
  · rintro ⟨p, q, hMin, hSpin⟩
    by_contra! hWeak
    obtain ⟨_, _, hp, hq⟩ := (dimerUHF_below_threshold ht hU hWeak).2 p q hMin
    exact hSpin (hp.trans hq.symm)
  · intro hStrong
    have hUpos : 0 < U := by linarith
    have hx : 0 ≤ 2 * t / U := by positivity
    obtain ⟨z, hzPos, hz⟩ := broken_circle ht hStrong
    obtain ⟨p, hp, hzp⟩ := orbital_exists hx hz
    obtain ⟨q, hq, hzq⟩ := orbital_exists hx (z := -z) (by simpa using hz)
    refine ⟨p, q, (dimerUHF_above_threshold ht hStrong).2.2.2 p q |>.2 ⟨hp, hq, ?_⟩, ?_⟩
    · linarith
    · intro h
      linarith

end Coelestis.MeanField
