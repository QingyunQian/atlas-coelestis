import Coelestis.CriticalPhenomena.FiniteIsing

/-!
# Tests for CP-02 · Finite Ising model

An interacting two-site graph at positive inverse temperature witnesses the zero-field
hypotheses. Explicit two-site energies check the bond and field conventions. The zero-coupling
one-site formula and the zero-inverse-temperature limit check the state count and Boltzmann
weights directly.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena.Test

open CondensedMatter

private def twoSites (h : ℝ) : IsingModel (⊤ : SimpleGraph (Fin 2)) := ⟨2, h⟩
private def oneSite (h : ℝ) : IsingModel (⊥ : SimpleGraph (Fin 1)) := ⟨0, h⟩

/-- The zero-field theorem applies to a graph with a nonzero exchange interaction. -/
example : isingMeanMagnetization (twoSites 0) 1 = 0 :=
  isingMeanMagnetization_zero_field (twoSites 0) 1 rfl

/-- Aligned up spins on the single bond have energy `-J - 2h = -8`. -/
example : (twoSites 3).energy Finset.univ (fun _ => true) = -8 := by
  simp [twoSites, IsingModel.energy, IsingModel.pairSpin, IsingModel.spin, Fin.sum_univ_two,
    SimpleGraph.top_adj]
  norm_num

/-- Opposite spins on that bond have energy `+J = 2`, regardless of field. -/
example (h : ℝ) : (twoSites h).energy Finset.univ (fun i => decide (i = 0)) = 2 := by
  simp [twoSites, IsingModel.energy, IsingModel.pairSpin, IsingModel.spin, Fin.sum_univ_two,
    SimpleGraph.top_adj]
  norm_num

/-- A field on a single site gives Boltzmann weights `exp(βh)` and `exp(-βh)`. -/
example (h β : ℝ) :
    isingPartition (oneSite h) β = Real.exp (β * h) + Real.exp (-(β * h)) := by
  unfold isingPartition CanonicalEnsemble.mathematicalPartitionFunctionBetaReal
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  rw [Fintype.univ_bool, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Equiv.funUnique_symm_apply, isingEnsemble, oneSite, IsingModel.energy,
    IsingModel.spin, neg_mul]

/-- At `β = 0`, each of the four spin configurations on two sites has weight `1/4`. -/
example (σ : Fin 2 → Bool) : isingGibbs (twoSites 3) 0 σ = 1 / 4 := by
  simp [isingGibbs, CanonicalEnsemble.probabilityBetaReal,
    CanonicalEnsemble.mathematicalPartitionFunctionBetaReal]

end Coelestis.CriticalPhenomena.Test
