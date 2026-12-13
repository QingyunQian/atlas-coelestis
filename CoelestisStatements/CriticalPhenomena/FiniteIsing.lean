import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
import PhyslibAlpha.CondensedMatter.IsingModel.Basic

/-!
# Finite-graph Lenz–Ising model (CP-02)

For a simple undirected graph on `Fin n`, configurations assign `true` (spin +1) or
`false` (spin −1) to each vertex. Physlib's energy is
`E_h(σ) = -J Σ_{edges {i,j}} σᵢσⱼ - h Σ_i σᵢ`, with each edge counted once,
uniform coupling `J`, and uniform field `h`. No spins are fixed at the boundary.
Positive `J` favors alignment, and positive `h` favors spin +1.
The Boltzmann factor is `exp(-β E_h(σ))`, with `J` and `h` in a common energy
unit and `β` in the reciprocal unit. The identities hold for every real `β`,
including the physical positive inverse temperatures and the uniform case `β = 0`.

Global Boolean complementation is a bijection on configurations. Complementing both
endpoint spins preserves the exchange term, whereas complementing the site spins
changes the sign of the field contribution. Reindexing finite sums proves field
reversal for the partition function and cancellation of the zero-field mean total
spin. This statement concerns finite systems with no symmetry-breaking boundary
condition.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

open CondensedMatter MeasureTheory

variable {n : ℕ} {g : SimpleGraph (Fin n)}

/-- The canonical ensemble of an Ising model on the entire finite vertex set. -/
noncomputable def isingEnsemble (model : IsingModel g) :
    CanonicalEnsemble (Fin n → Bool) where
  energy := model.energy Finset.univ
  dof := 0
  μ := Measure.count
  energy_measurable := Measurable.of_discrete

/-- The sum of the Boltzmann factors over all configurations. -/
noncomputable def isingPartition (model : IsingModel g) (β : ℝ) : ℝ :=
  (isingEnsemble model).mathematicalPartitionFunctionBetaReal β

/-- The Boltzmann factor divided by the partition function. -/
noncomputable def isingGibbs (model : IsingModel g) (β : ℝ) (σ : Fin n → Bool) : ℝ :=
  (isingEnsemble model).probabilityBetaReal β σ

/-- The dimensionless total spin of a configuration. -/
noncomputable def isingTotalSpin (σ : Fin n → Bool) : ℝ :=
  ∑ i, IsingModel.spin (σ i)

/-- The Gibbs expectation of the dimensionless total spin. -/
noncomputable def isingMeanMagnetization (model : IsingModel g) (β : ℝ) : ℝ :=
  ∑ σ, isingGibbs model β σ * isingTotalSpin σ

/-- The finite Ising partition function is positive, even on the empty graph. -/
theorem isingPartition_pos (model : IsingModel g) (β : ℝ) :
    0 < isingPartition model β := by
  sorry

/-- Ising Gibbs weights form a probability distribution on spin configurations. -/
theorem isingGibbs_probability (model : IsingModel g) (β : ℝ) :
    (∀ σ, 0 ≤ isingGibbs model β σ) ∧ (∑ σ, isingGibbs model β σ) = 1 := by
  sorry

/-- Reversing the field at fixed exchange coupling preserves the partition function. -/
theorem isingPartition_field_reversal (model : IsingModel g) (β : ℝ) :
    isingPartition ({model with h := -model.h} : IsingModel g) β = isingPartition model β := by
  sorry

/-- Without a field, the Gibbs expectation of the total spin is zero. -/
theorem isingMeanMagnetization_zero_field (model : IsingModel g) (β : ℝ)
    (hField : model.h = 0) : isingMeanMagnetization model β = 0 := by
  sorry

end Coelestis.CriticalPhenomena
