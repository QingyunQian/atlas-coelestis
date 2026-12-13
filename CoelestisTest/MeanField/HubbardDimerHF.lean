import Coelestis.MeanField.HubbardDimerHF

/-!
# Tests for MF-10 · Restricted and unrestricted Hartree–Fock

Check the one-site double occupation energy, a noninteracting dimer, the threshold at
`t = 1, U = 2`, and explicit rational spin-broken minimizers at `t = 1, U = 25/12`.
-/

namespace Coelestis.MeanField.Test

private def onLeft : DimerOrbital := ⟨1, 0, by norm_num⟩

example : QM.Finite.qf (DFT.Lattice.TDDFT.hubD 1 4) (dimerDet onLeft onLeft) = 4 := by
  rw [← dimerHFEnergy_eq_expectation]
  norm_num [dimerHFEnergy, onLeft, DimerOrbital.coherence, DimerOrbital.imbalance]

example : IsLeast (Set.range fun pq : DimerOrbital × DimerOrbital =>
    dimerHFEnergy 1 0 pq.1 pq.2) (-2) := by
  simpa [dimerRHFEnergy] using (dimerUHF_below_threshold
    (t := 1) (U := 0) (by norm_num) (by norm_num) (by norm_num)).1

example : IsLeast (Set.range fun pq : DimerOrbital × DimerOrbital =>
    dimerHFEnergy 1 2 pq.1 pq.2) (-1) := by
  have h := (dimerUHF_below_threshold
    (t := 1) (U := 2) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [dimerRHFEnergy] at h
  exact h

example : ¬ ∃ p q, IsDimerUHFMin 1 2 p q ∧ p.imbalance ≠ q.imbalance := by
  rw [dimerUHF_spin_breaking_iff (by norm_num) (by norm_num)]
  norm_num

private noncomputable def up : DimerOrbital := ⟨4 / 5, 3 / 5, by norm_num⟩
private noncomputable def down : DimerOrbital := ⟨3 / 5, 4 / 5, by norm_num⟩

example : IsDimerUHFMin 1 (25 / 12) up down ∧
    dimerHFEnergy 1 (25 / 12) up down = -24 / 25 ∧
    up.imbalance = 7 / 25 ∧ down.imbalance = -7 / 25 := by
  refine ⟨((dimerUHF_above_threshold
    (t := 1) (U := 25 / 12) (by norm_num) (by norm_num)).2.2.2 up down).2 ?_, ?_⟩ <;>
    norm_num [up, down, DimerOrbital.coherence, DimerOrbital.imbalance, dimerHFEnergy]

end Coelestis.MeanField.Test
