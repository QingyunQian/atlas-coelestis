import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Spectral

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

def net5 : ReactionNetwork (Fin 3) (Fin 7) (Fin 5) where
  complexVec := ![![0, 2, 0], ![0, 3, 0], ![1, 2, 0], ![2, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 1, 0]]
  source := ![0, 2, 4, 6, 4]
  target := ![1, 3, 5, 4, 6]

abbrev net5' := removeReaction net5 (Fin.last 4)

theorem net5_motif : IsIsolatedIntermediateMotif net5 2 3 4 2 := by
  constructor <;> decide

theorem net5_channels : OnlyIntermediateChannels net5 3 4 2 := by
  unfold OnlyIntermediateChannels
  decide

def net5Rates : Rates (Fin 5) := ![2, 1, 5/3, 3, 10/3]
def net5State : Fin 3 → ℝ := ![1, 1, 3/5]

theorem net5_positive : PosRates net5Rates := by
  intro r
  fin_cases r <;> norm_num [net5Rates]

theorem net5_equilibrium : net5.IsPosEquilibrium net5Rates net5State := by
  constructor
  · intro i
    fin_cases i <;> norm_num [net5State]
  · funext i
    rw [ReactionNetwork.massActionVF_apply]
    fin_cases i <;> norm_num [net5, ReactionNetwork.rxnVec, Fin.sum_univ_succ, Fin.prod_univ_succ, ChemPaperLib.Kinetics.monomial, net5Rates, net5State]

theorem net5_jacobian : massActionJac net5 net5Rates net5State =
    !![-2, -1, 10/3; -5, -3, 5; 3, 3, -5] := by
  ext i j
  rw [jac_flux _ net5_equilibrium.1]
  fin_cases i <;> fin_cases j <;> norm_num [flux, net5, ReactionNetwork.rxnVec, Fin.sum_univ_succ, Fin.prod_univ_succ, ChemPaperLib.Kinetics.monomial, net5Rates, net5State]

theorem net5_charpoly : (massActionJac net5 net5Rates net5State).charpoly =
    (X+10)*(X^2+1) := by
  rw [net5_jacobian, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  ring

private theorem net5_survivor_0 : surviving (0 : Fin 4) = ⟨0, by decide⟩ := by decide
private theorem net5_survivor_1 : surviving (1 : Fin 4) = ⟨1, by decide⟩ := by decide
private theorem net5_survivor_2 : surviving (2 : Fin 4) = ⟨2, by decide⟩ := by decide
private theorem net5_survivor_3 : surviving (3 : Fin 4) = ⟨3, by decide⟩ := by decide

theorem net5Deleted_flux {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (he : net5'.IsPosEquilibrium k x) :
    let v := flux net5' k x (surviving 1)
    ∀ i : Fin 4, flux net5' k x (surviving i) = ![2*v, v, v, v] i := by
  have h₀ := equilibrium_balance net5' he 0
  have h₁ := equilibrium_balance net5' he 1
  have h₂ := equilibrium_balance net5' he 2
  rw [sum_surviving (n := 4)] at h₀ h₁ h₂
  intro v i
  fin_cases i <;> norm_num [removeReaction, net5_survivor_0, net5_survivor_1, net5_survivor_2, net5_survivor_3, net5, ReactionNetwork.rxnVec, Fin.sum_univ_succ, v] at * <;> linarith

theorem net5Deleted_jac {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (he : net5'.IsPosEquilibrium k x) :
    let v := flux net5' k x (surviving 1)
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    massActionJac net5' k x = !![0, B, 0; -3*A, -B, Y; A, B, -Y] := by
  let v := flux net5' k x (surviving 1)
  have hf : ∀ i : Fin 4, flux net5' k x (surviving i) = ![2*v,v,v,v] i := net5Deleted_flux he
  ext i j
  rw [jac_flux _ he.1, sum_surviving (n := 4)]
  conv_lhs => simp only [hf]
  dsimp only [v]
  fin_cases i <;> fin_cases j <;>
    norm_num [removeReaction, net5_survivor_0, net5_survivor_1, net5_survivor_2, net5_survivor_3, net5, ReactionNetwork.rxnVec, Fin.sum_univ_succ] <;>
    ring

theorem net5Deleted_charpoly {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (he : net5'.IsPosEquilibrium k x) :
    let v := flux net5' k x (surviving 1)
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    (massActionJac net5' k x).charpoly = X^3+C (B+Y)*X^2+C (3*A*B)*X+C (2*A*B*Y) := by
  dsimp only
  rw [net5Deleted_jac he, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  simp
  ring

theorem net5Deleted_no_pair {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (hk : PosRates k)
    (he : net5'.IsPosEquilibrium k x) : ¬ HasPurelyImaginaryStoichEigenvalue net5' k x := by
  rintro ⟨w,hw,hs⟩
  have h := eigen_charpoly _ hs
  change (((massActionJac net5' k x).map Complex.ofRealHom).charpoly).IsRoot _ at h
  rw [Matrix.charpoly_map, net5Deleted_charpoly he] at h
  let v := flux net5' k x (surviving 1)
  have hv : 0 < v := flux_pos _ hk he.1 _
  let A := v / x 0
  let B := v / x 1
  let Y := v / x 2
  have ha : 0 < A := div_pos hv (he.1 0)
  have hb : 0 < B := div_pos hv (he.1 1)
  have hy : 0 < Y := div_pos hv (he.1 2)
  apply CatalysisHopfCertificates.rank_three_no_pair A B Y w ha hb hy hw
  simpa [Polynomial.IsRoot, A, B, Y, v] using h

theorem net5Deleted_no_crossing : ¬ HasSimpleHopfCrossing net5' :=
  no_crossing_of_no_pair _ (fun _ _ hk he => net5Deleted_no_pair hk he)

theorem net5_pair : HasPurelyImaginaryStoichEigenvalue net5 net5Rates net5State := by
  refine ⟨1,zero_lt_one,root_isStoich _ net5_equilibrium.1 (by simp) ?_⟩
  change (((massActionJac net5 net5Rates net5State).map Complex.ofRealHom).charpoly).IsRoot _
  rw [Matrix.charpoly_map, net5_charpoly]
  simp [Polynomial.IsRoot, Complex.I_sq]

theorem net5Deleted_distinct {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (hk : PosRates k)
    (he : net5'.IsPosEquilibrium k x) :
    (massActionJac net5' k x).charpoly ≠ (X+10)*(X^2+1) := by
  intro h
  apply net5Deleted_no_pair hk he
  refine ⟨1,zero_lt_one,root_isStoich _ he.1 (by simp) ?_⟩
  change (((massActionJac net5' k x).map Complex.ofRealHom).charpoly).IsRoot _
  rw [Matrix.charpoly_map,h]
  simp [Polynomial.IsRoot, Complex.I_sq]

theorem net5_stoich (v : Fin 3 → ℝ) : v ∈ net5.stoichSubspace := by
  have hr (r : Fin 5) : net5.rxnVec r ∈ net5.stoichSubspace := Submodule.subset_span ⟨r,rfl⟩
  have h := net5.stoichSubspace.sub_mem (net5.stoichSubspace.add_mem
    (net5.stoichSubspace.smul_mem (v 1 + 2*v 0 + v 2) (hr 0))
    (net5.stoichSubspace.smul_mem (v 0) (hr 1))) (net5.stoichSubspace.smul_mem (v 2) (hr 2))
  convert! h using 1
  ext i
  fin_cases i <;> norm_num [net5, ReactionNetwork.rxnVec]; ring

theorem net5_molecularity (c : Fin 7) : ∑ i, net5.complexVec c i ≤ 3 := by
  fin_cases c <;> decide

end
end CatalysisHopfERK.FeliuKaihnsa
