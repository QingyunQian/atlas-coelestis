import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket

/-!
# Jacobi identity and Poisson's theorem (CM-05)

For a real Hilbert space of positions and momenta, including Euclidean space in any
finite dimension, use Physlib's canonical Poisson bracket with arguments ordered
as momentum then position. The observables are jointly C² on the entire product
space. The Jacobi identity follows from symmetry of the second Fréchet derivative.
It implies that the bracket of two observables that globally commute with an
autonomous Hamiltonian also commutes with that Hamiltonian. This statement concerns
the linear phase space and time-independent observables.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open _root_.ClassicalMechanics (poissonBracket)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Jacobi identity for the canonical Poisson bracket of jointly C² observables. -/
theorem poissonBracket_jacobi (f g h : X → X → ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (p q : X) :
    poissonBracket (poissonBracket f g) h p q +
      poissonBracket (poissonBracket g h) f p q +
      poissonBracket (poissonBracket h f) g p q = 0 := by
  sorry

/-- Poisson's theorem: the bracket of two observables commuting with an autonomous
Hamiltonian also commutes with that Hamiltonian. -/
theorem poissonBracket_commutes_of_commutes (f g H : X → X → ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hfH : ∀ p q, poissonBracket f H p q = 0)
    (hgH : ∀ p q, poissonBracket g H p q = 0) (p q : X) :
    poissonBracket (poissonBracket f g) H p q = 0 := by
  sorry

end Coelestis.ClassicalMechanics
