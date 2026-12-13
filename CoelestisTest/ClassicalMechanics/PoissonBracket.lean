import Coelestis.ClassicalMechanics.PoissonBracket

/-!
# CM-05 · Canonical-coordinate check

In two degrees of freedom, take the autonomous Hamiltonian to be the momentum
of the first coordinate. The position and momentum of the second coordinate both
commute with it. Their bracket is one, fixing the sign and showing the inner bracket
in Poisson's theorem need not vanish.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open _root_.ClassicalMechanics
open KroneckerDelta

private abbrev PhaseCoordinate := EuclideanSpace ℝ (Fin 2)

private def position (i : Fin 2) (_ q : PhaseCoordinate) : ℝ := q i
private def momentum (i : Fin 2) (p _ : PhaseCoordinate) : ℝ := p i

private lemma position_smooth (i : Fin 2) :
    ContDiff ℝ 2 (Function.uncurry (position i)) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ PhaseCoordinate PhaseCoordinate)).contDiff

private lemma momentum_smooth (i : Fin 2) :
    ContDiff ℝ 2 (Function.uncurry (momentum i)) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ PhaseCoordinate PhaseCoordinate)).contDiff

example (p q : PhaseCoordinate) :
    poissonBracket (position 1) (momentum 1) p q = 1 := by
  change poissonBracket (fun _ q => q (1 : Fin 2)) (fun p _ => p (1 : Fin 2)) p q = 1
  rw [poissonBracket_position_momentum]
  norm_num [kroneckerDelta]

example (p q : PhaseCoordinate) :
    poissonBracket (poissonBracket (position 1) (momentum 1)) (momentum 0) p q = 0 := by
  apply poissonBracket_commutes_of_commutes (position 1) (momentum 1) (momentum 0)
    (position_smooth 1) (momentum_smooth 1) (momentum_smooth 0)
  · intro p q
    change poissonBracket (fun _ q => q (1 : Fin 2)) (fun p _ => p (0 : Fin 2)) p q = 0
    rw [poissonBracket_position_momentum]
    norm_num [kroneckerDelta]
  · intro p q
    exact poissonBracket_momentum_momentum 1 0 p q

end Coelestis.ClassicalMechanics.Test
