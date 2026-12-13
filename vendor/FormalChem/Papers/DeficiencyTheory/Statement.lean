import Papers.DeficiencyTheory.Defs
import Papers.DeficiencyTheory.DZTNoPosEq
import Papers.DeficiencyTheory.DZTStability
import Papers.DeficiencyTheory.DZTAssembly
import Papers.DeficiencyTheory.D1TAssembly

/-!
# The deficiency zero and deficiency one theorems for mass-action systems

The classical reaction graph has one vertex per distinct complex vector. The theorem
hypotheses express this convention through `N.HasDistinctComplexes`, since Core permits
different vertex labels with the same vector. Both deficiencies use Core's incidence
and complex maps. Parallel reaction channels may have independent positive rates.
-/

namespace Papers.DeficiencyTheory

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics

open scoped BigOperators

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
  (k : Rates R)

/-- For positive rates, a deficiency-zero network that fails weak reversibility
admits no positive mass-action equilibrium. -/
theorem dzt_not_weaklyReversible_no_posEquilibrium
    (hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : ¬ N.IsWeaklyReversible) : ¬ ∃ x, N.IsPosEquilibrium k x :=
  DZTNoPosEq.dzt_not_weaklyReversible_no_posEquilibrium N k hC hδ hk hN

/-- For positive rates, a deficiency-zero network that fails weak reversibility
admits no positive periodic trajectory, even a constant one. -/
theorem dzt_not_weaklyReversible_no_posPeriodic
    (hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : ¬ N.IsWeaklyReversible) : ¬ HasPositivePeriodicSolution N k :=
  DZTNoPosEq.dzt_not_weaklyReversible_no_posPeriodic N k hC hδ hk hN

/-- For positive rates on a weakly reversible deficiency-zero network, each
positive stoichiometric compatibility class has a unique positive equilibrium,
and every positive equilibrium is complex balanced. -/
theorem dzt_weaklyReversible_existsUnique_complexBalanced
    (hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : N.IsWeaklyReversible) :
    (∀ c, IsPos c → ∃! x, N.PosCompatClass c x ∧ N.IsPosEquilibrium k x) ∧
    (∀ x, N.IsPosEquilibrium k x → N.IsComplexBalanced k x) :=
  DZTAssembly.dzt_weaklyReversible_existsUnique_complexBalanced N k hC hδ hk hN

/-- For positive rates on a weakly reversible deficiency-zero network, each
positive equilibrium is locally asymptotically stable within its positive
stoichiometric compatibility class. -/
theorem dzt_weaklyReversible_locallyAsymptoticallyStable
    (hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : N.IsWeaklyReversible) (x : S → ℝ) (hx : N.IsPosEquilibrium k x) :
    LocallyAsymptoticallyStableWithin (Set.ofPred (N.PosCompatClass x)) (N.massActionVF k) x :=
  DZTStability.dzt_weaklyReversible_locallyAsymptoticallyStable N k hC hδ hk hN x hx

/-- For positive rates on a weakly reversible deficiency-zero network, every
positive periodic solution is constant on the forward time interval. -/
theorem dzt_weaklyReversible_no_nonconstant_posPeriodic
    (hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : N.IsWeaklyReversible) : ¬ HasNonconstantPositivePeriodicSolution N k :=
  DZTStability.dzt_weaklyReversible_no_nonconstant_posPeriodic N k hC hδ hk hN

/-- Under the deficiency one hypotheses, one positive equilibrium anywhere in the
network implies a unique positive equilibrium in every positive compatibility class
for the same rates. -/
theorem d1t_existsUnique_of_exists_posEquilibrium
    (hC : N.HasDistinctComplexes) (hN : DeficiencyOneHypotheses N) (hk : PosRates k)
    (hex : ∃ x₀, N.IsPosEquilibrium k x₀) (c : S → ℝ) (hc : IsPos c) :
    ∃! x, N.PosCompatClass c x ∧ N.IsPosEquilibrium k x :=
  D1TAssembly.d1t_existsUnique_of_exists_posEquilibrium N k hC hN hk hex c hc

/-- Under the deficiency one hypotheses, two positive equilibria for the same
positive rates in the same positive compatibility class coincide. -/
theorem d1t_atMostOne_posEquilibrium
    (hC : N.HasDistinctComplexes) (hN : DeficiencyOneHypotheses N) (hk : PosRates k)
    (c : S → ℝ) (hc : IsPos c) (x y : S → ℝ)
    (hcx : N.PosCompatClass c x) (hx : N.IsPosEquilibrium k x)
    (hcy : N.PosCompatClass c y) (hy : N.IsPosEquilibrium k y) : x = y :=
  (d1t_existsUnique_of_exists_posEquilibrium N k hC hN hk ⟨x, hx⟩ c hc).unique
    ⟨hcx, hx⟩ ⟨hcy, hy⟩

/-- Under the deficiency one hypotheses, weak reversibility guarantees a unique
positive equilibrium in every positive compatibility class for all positive rates. -/
theorem d1t_weaklyReversible_existsUnique
    (hC : N.HasDistinctComplexes) (hN : DeficiencyOneHypotheses N)
    (hwr : N.IsWeaklyReversible) (hk : PosRates k) (c : S → ℝ) (hc : IsPos c) :
    ∃! x, N.PosCompatClass c x ∧ N.IsPosEquilibrium k x :=
  D1TAssembly.d1t_weaklyReversible_existsUnique N k hC hN hwr hk c hc

end Papers.DeficiencyTheory
