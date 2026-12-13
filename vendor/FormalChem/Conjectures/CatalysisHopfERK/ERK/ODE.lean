import Conjectures.CatalysisHopfERK.ERK.Defs

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

private theorem monomial_species (x : State) (i : Fin 12) : monomial (species i) x = x i := by
  simp [monomial, species, Pi.single_apply, apply_ite]

private theorem monomial_add (x : State) (a b : Fin 12 → ℕ) :
    monomial (a+b) x = monomial a x * monomial b x := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

private def complexMonomials (x : State) : Fin 14 → ℝ :=
  ![x 0*x 1,x 10,x 6,x 11*x 1,x 8*x 1,x 11*x 2,x 3,x 4,x 0*x 2,x 9*x 2,
    x 7,x 9*x 1,x 5,x 8*x 2]

private theorem complexMonomials_eq (x : State) (c : Fin 14) :
    monomial (complexVec c) x = complexMonomials x c := by
  fin_cases c <;> dsimp [complexVec, complexMonomials] <;> simp only [monomial_add, monomial_species]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem erkFull_massActionVF (k : Rates (Fin 18)) (x : State) :
    erkFullNet.massActionVF k x = paperODE k x := by
  funext i
  rw [ReactionNetwork.massActionVF_apply]
  change (∑ r, k r * monomial (complexVec (erkFullNet.source r)) x * erkFullNet.rxnVec r i) = _
  simp only [complexMonomials_eq, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  fin_cases i <;>
    norm_num [ReactionNetwork.rxnVec, erkFullNet, complexVec, species, Pi.single_apply,
      complexMonomials, paperODE, Nat.reduceAdd] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem erkKonZero_massActionVF (k : Rates (Fin 17)) (x : State) :
    erkKonZeroNet.massActionVF k x = paperODE (extendRates k) x := by
  rw [← erkFull_massActionVF]
  simp only [ReactionNetwork.massActionVF_eq_sum, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  change _ = _ + (_ + (_ + (_ + ((0 * _) • _ + _))))
  simp only [zero_mul, zero_smul, zero_add]
  rfl

end
end CatalysisHopfERK.ERK
