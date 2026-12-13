import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# CR-11 · Finite-dimensional MCSCF stationarity

Use a complex CI coefficient space and an isometric embedding `J` into the finite-dimensional
many-electron Hilbert space. The Hamiltonian `H` is self-adjoint. The allowed infinitesimal orbital
rotations are a supplied real subspace of skew-adjoint operators on the many-electron space.
For a CASSCF interpretation, `J` and the generators are those for the chosen active space and
orbital parametrization. Their construction from spin-orbital excitation operators and the
inactive, active and virtual partition is outside the statement.

At a unit coefficient vector `c`, differentiate the normalized energy in simultaneous
orbital and coefficient directions using `exp(t K) J(c + t d)`. Skew-adjointness converts the
orbital contribution into the expectation of `[H,K]`. The coefficient contribution is paired
with the residual of the compressed Hamiltonian `J† H J`. Choosing the residual itself as
a variation proves the CI equation when all these directional derivatives vanish.
The result concerns a single state and first-order stationarity at the reference orbitals.
-/

namespace Coelestis.Correlation

open ContinuousLinearMap NormedSpace

noncomputable section

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance instCompleteSpaceC : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance instCompleteSpaceV : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- The compression of the ambient Hamiltonian to the chosen CI configuration space. -/
def mcscfCI (J : C →ₗᵢ[ℂ] V) (H : V →L[ℂ] V) : C →L[ℂ] C :=
  J.toContinuousLinearMap.adjoint.comp (H.comp J.toContinuousLinearMap)

/-- Normalized energy after rotating the embedded CI vector by the many-electron generator `K`.
For skew-adjoint `K`, the squared norm of the rotated state is exactly `‖c‖²`. -/
def mcscfEnergy (J : C →ₗᵢ[ℂ] V) (H K : V →L[ℂ] V) (t : ℝ) (c : C) : ℝ :=
  let ψ := exp (t • K) (J c)
  (inner ℂ ψ (H ψ)).re / ‖c‖ ^ 2

/-- Real expectation of the commutator `[H,K]` at the reference state. -/
def mcscfOrbitalGradient (J : C →ₗᵢ[ℂ] V) (H K : V →L[ℂ] V) (c : C) : ℝ :=
  (inner ℂ (J c) ((H * K - K * H) (J c))).re

omit [FiniteDimensional ℂ C] in
/-- A skew-adjoint generator preserves normalization along its exponential orbit. -/
theorem mcscf_exp_norm (J : C →ₗᵢ[ℂ] V) {K : V →L[ℂ] V}
    (hK : star K = -K) (t : ℝ) (c : C) :
    ‖exp (t • K) (J c)‖ = ‖c‖ := by
  sorry

/-- Directional derivative of the normalized energy. The coefficient term contains the residual
of the compressed CI eigenproblem and the orbital term is the generalized Brillouin gradient. -/
theorem mcscf_energy_hasDerivAt (J : C →ₗᵢ[ℂ] V) {H K : V →L[ℂ] V}
    (hH : IsSelfAdjoint H) (hK : star K = -K) {c : C} (hc : ‖c‖ = 1) (d : C) :
    HasDerivAt (fun t : ℝ => mcscfEnergy J H K t (c + t • d))
      (mcscfOrbitalGradient J H K c +
        2 * (inner ℂ d (mcscfCI J H c - mcscfEnergy J H 0 0 c • c)).re) 0 := by
  sorry

/-- First-order joint stationarity at unit `c` is equivalent to the CI eigenproblem at its
reference energy and vanishing orbital gradient on every allowed real rotation direction. -/
theorem mcscf_stationary_iff (J : C →ₗᵢ[ℂ] V) {H : V →L[ℂ] V}
    (hH : IsSelfAdjoint H) (rotations : Submodule ℝ (V →L[ℂ] V))
    (hRot : ∀ K ∈ rotations, star K = -K) {c : C} (hc : ‖c‖ = 1) :
    (∀ K ∈ rotations, ∀ d : C,
      HasDerivAt (fun t : ℝ => mcscfEnergy J H K t (c + t • d)) 0 0) ↔
    mcscfCI J H c = mcscfEnergy J H 0 0 c • c ∧
      ∀ K ∈ rotations, mcscfOrbitalGradient J H K c = 0 := by
  sorry


end

end Coelestis.Correlation
