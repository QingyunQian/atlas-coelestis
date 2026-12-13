import Coelestis.Inorganic.SpinOnlyMagneticMoment

/-!
# Tests for IC-07 · Spin-only effective moment and Curie coefficient

Evaluate the moment from the finite sum for singlet and doublet ions. The doublet also
gives a non-vacuous Curie-law instance in units where the Bohr magneton, Boltzmann
constant, temperature and number density are one.
-/

namespace Coelestis.Inorganic.Test

open Filter Topology
open Stoodfast.Physics.StatMech.Paramagnet

example : spinEffectiveMoment 0 2 1 = 0 := by
  norm_num [spinEffectiveMoment, mval]

private theorem doublet_moment : spinEffectiveMoment 1 2 1 = Real.sqrt 3 := by
  rw [spinEffectiveMoment, Fin.sum_univ_two]
  norm_num [mval]

example :
    Tendsto (fun B : ℝ => meanMoment 1 2 1 B 1 / B) (𝓝[≠] 0) (𝓝 1) := by
  have h := spin_curie_weak_field 1 1 (g := 2) (μB := 1) (kB := 1) (T := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simpa [doublet_moment] using h

end Coelestis.Inorganic.Test
