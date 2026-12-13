import Papers.NonIdealCRNT.Defs
import Mathlib

namespace Papers.NonIdealCRNT.Counterexample

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Filter
open scoped Topology

noncomputable section

/-- The two reactions are X → 0 and 2X → 3X. -/
private def network : ReactionNetwork (Fin 1) (Fin 4) (Fin 2) where
  complexVec j _ := j.val
  source := ![1, 2]
  target := ![0, 3]

private theorem vectorField (x : Fin 1 → ℝ) (i : Fin 1) :
    network.massActionVF (fun _ => 1) x i = x i ^ 2 - x i := by
  fin_cases i
  norm_num [ReactionNetwork.massActionVF_apply, network, monomial, ReactionNetwork.rxnVec,
    Fin.sum_univ_two, Fin.prod_univ_one]
  ring

private theorem noReturn : ¬ network.IsWeaklyReversible := by
  intro h
  have path : network.Reaches 0 1 := h 0
  have sink (j : Fin 4) (hj : network.Reaches 0 j) : j = 0 := by
    induction hj with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨r, hs, _⟩ := edge
      rw [ih] at hs
      fin_cases r <;> contradiction
  exact (by decide : (1 : Fin 4) ≠ 0) (sink 1 path)

/-- In this non-weakly-reversible network a positive equilibrium shares its
stoichiometric class with a positive trajectory tending to the boundary. -/
theorem nonWR_posEquilibrium_not_persistent :
    ∃ (N : ReactionNetwork (Fin 1) (Fin 4) (Fin 2)) (k : Rates (Fin 2)) (xstar : Fin 1 → ℝ),
      PosRates k ∧ ¬ N.IsWeaklyReversible ∧ N.IsPosEquilibrium k xstar ∧
      N.PosCompatClass xstar (fun _ => 1 / 2) ∧
      ∃ x : ℝ → Fin 1 → ℝ,
        IsGlobalForwardSolution (N.massActionVF k) (fun _ => 1 / 2) x ∧
        (∀ t ≥ 0, IsPos (x t)) ∧ Tendsto (fun t => x t 0) atTop (𝓝 0) := by
  let x := fun (t : ℝ) (_ : Fin 1) => (1 + Real.exp t)⁻¹
  refine ⟨network, fun _ => 1, fun _ => 1, fun _ => zero_lt_one, noReturn,
    ⟨fun _ => zero_lt_one, funext (fun i => by simp [vectorField])⟩,
    ⟨fun _ => by norm_num, ?_⟩, x, ?_, fun t _ i => inv_pos.mpr (by positivity), ?_⟩
  · have hr : network.rxnVec 0 ∈ network.stoichSubspace := Submodule.subset_span ⟨0, rfl⟩
    convert network.stoichSubspace.smul_mem (1 / 2 : ℝ) hr using 1
    ext i
    norm_num [network, ReactionNetwork.rxnVec]
  · have deriv (t : ℝ) : HasDerivAt x (network.massActionVF (fun _ => 1) (x t)) t := by
      apply hasDerivAt_pi.mpr
      intro i
      rw [vectorField]
      convert ((Real.hasDerivAt_exp t).const_add 1).inv (by positivity) using 1
      dsimp [x]
      field_simp [(by positivity : 1 + Real.exp t ≠ 0)]
      ring
    exact ⟨⟨by norm_num [x], fun t _ => (deriv t).hasDerivWithinAt⟩, fun t _ => deriv t⟩
  · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop)

end
end Papers.NonIdealCRNT.Counterexample
