import Coelestis.Plasma.BohmGross

/-!
# PL-09 · Bohm–Gross dispersion checks

With unit plasma constants, thermal speed and wavenumber, the squared frequency is four.
Check the warm-fluid equations at frequency two with explicit amplitudes and rule out the
cold frequency one for the same parameters.
-/

namespace Coelestis.Plasma.Test

/-- A direct warm-fluid witness with nonzero density, independent of the dispersion proof. -/
example : (1 : ℂ) ≠ 0 ∧ WarmElectronMode 1 1 1 1 1 1 2 1 2 Complex.I := by
  norm_num [WarmElectronMode, ← pow_two, Complex.I_sq]

/-- The warm mode is absent at the cold plasma frequency. -/
example : ¬ ∃ N U E : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ E ≠ 0) ∧
    WarmElectronMode 1 1 1 1 1 1 1 N U E := by
  rw [bohm_gross_dispersion _ _ _ _ _ _ _ one_pos one_pos one_pos one_pos zero_le_one one_ne_zero]
  norm_num [plasmaFreqSq]

/-- At zero thermal speed the negative branch of the cold frequency is allowed. -/
example : ∃ N U E : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ E ≠ 0) ∧
    WarmElectronMode 1 1 1 1 0 2 (-1) N U E := by
  apply (bohm_gross_dispersion _ _ _ _ _ _ _ one_pos one_pos one_pos one_pos
    le_rfl (by norm_num)).mpr
  norm_num [plasmaFreqSq]

end Coelestis.Plasma.Test
