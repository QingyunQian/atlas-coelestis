import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Spectral

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

def netLV : ReactionNetwork (Fin 3) (Fin 7) (Fin 5) where
  complexVec := ![![1, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]]
  source := ![0, 2, 4, 6, 4]
  target := ![1, 3, 5, 4, 6]

abbrev netLV' := removeReaction netLV (Fin.last 4)

theorem netLV_motif : IsIsolatedIntermediateMotif netLV 2 3 4 2 := by
  constructor <;> decide

theorem netLV_channels : OnlyIntermediateChannels netLV 3 4 2 := by
  unfold OnlyIntermediateChannels
  decide

def netLVRates : Rates (Fin 5) := ![1, 1, 1, 2, 1]
def netLVState : Fin 3 → ℝ := ![1, 1, 1]

theorem netLV_positive : PosRates netLVRates := by
  intro r
  fin_cases r <;> norm_num [netLVRates]

theorem netLV_equilibrium : netLV.IsPosEquilibrium netLVRates netLVState := by
  constructor
  · intro i
    fin_cases i <;> norm_num [netLVState]
  · funext i
    rw [ReactionNetwork.massActionVF_apply]
    fin_cases i <;> norm_num [netLV, ReactionNetwork.rxnVec, Fin.sum_univ_succ, Fin.prod_univ_succ, ChemPaperLib.Kinetics.monomial, netLVRates, netLVState]

theorem netLV_jacobian : massActionJac netLV netLVRates netLVState =
    !![0, -1, 0; 1, -1, 1; 0, 2, -2] := by
  ext i j
  rw [jac_flux _ netLV_equilibrium.1]
  fin_cases i <;> fin_cases j <;> norm_num [flux, netLV, ReactionNetwork.rxnVec, Fin.sum_univ_succ, Fin.prod_univ_succ, ChemPaperLib.Kinetics.monomial, netLVRates, netLVState]

theorem netLV_charpoly : (massActionJac netLV netLVRates netLVState).charpoly =
    X^3+3*X^2+X+2 := by
  rw [netLV_jacobian, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  ring

private theorem netLV_survivor_0 : surviving (0 : Fin 4) = ⟨0, by decide⟩ := by decide
private theorem netLV_survivor_1 : surviving (1 : Fin 4) = ⟨1, by decide⟩ := by decide
private theorem netLV_survivor_2 : surviving (2 : Fin 4) = ⟨2, by decide⟩ := by decide
private theorem netLV_survivor_3 : surviving (3 : Fin 4) = ⟨3, by decide⟩ := by decide

theorem netLVDeleted_flux {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (he : netLV'.IsPosEquilibrium k x) :
    let v := flux netLV' k x (surviving 0)
    ∀ i : Fin 4, flux netLV' k x (surviving i) = ![v, v, v, v] i := by
  have h₀ := equilibrium_balance netLV' he 0
  have h₁ := equilibrium_balance netLV' he 1
  have h₂ := equilibrium_balance netLV' he 2
  rw [sum_surviving (n := 4)] at h₀ h₁ h₂
  intro v i
  fin_cases i <;> norm_num [removeReaction, netLV_survivor_0, netLV_survivor_1, netLV_survivor_2, netLV_survivor_3, netLV, ReactionNetwork.rxnVec, Fin.sum_univ_succ, v] at * <;> linarith

theorem netLVDeleted_jac {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (he : netLV'.IsPosEquilibrium k x) :
    let v := flux netLV' k x (surviving 0)
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    massActionJac netLV' k x = !![0,-B,0; A,0,0; 0,B,-Y] := by
  let v := flux netLV' k x (surviving 0)
  have hf : ∀ i : Fin 4, flux netLV' k x (surviving i) = ![v,v,v,v] i := netLVDeleted_flux he
  ext i j
  rw [jac_flux _ he.1, sum_surviving (n := 4)]
  conv_lhs => simp only [hf]
  dsimp only [v]
  fin_cases i <;> fin_cases j <;>
    norm_num [removeReaction, netLV_survivor_0, netLV_survivor_1, netLV_survivor_2, netLV_survivor_3, netLV, ReactionNetwork.rxnVec, Fin.sum_univ_succ] <;>
    ring

theorem netLVDeleted_charpoly {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ} (he : netLV'.IsPosEquilibrium k x) :
    let v := flux netLV' k x (surviving 0)
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    (massActionJac netLV' k x).charpoly = (X+C Y)*(X^2+C (A*B)) := by
  dsimp only
  rw [netLVDeleted_jac he, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  simp
  ring

theorem netLVFull_flux {k : Rates (Fin 5)} {x : Fin 3 → ℝ} (he : netLV.IsPosEquilibrium k x) :
    let v := flux netLV k x 0
    let t := flux netLV k x 4
    ∀ i : Fin 5, flux netLV k x i = ![v, v, v, v+t, t] i := by
  have h₀ := equilibrium_balance netLV he 0
  have h₁ := equilibrium_balance netLV he 1
  have h₂ := equilibrium_balance netLV he 2
  intro v t i
  fin_cases i <;> norm_num [netLV, ReactionNetwork.rxnVec, Fin.sum_univ_succ, v, t] at * <;> linarith

theorem netLVFull_jac {k : Rates (Fin 5)} {x : Fin 3 → ℝ} (hk : PosRates k) (he : netLV.IsPosEquilibrium k x) :
    let v := flux netLV k x 0
    let t := flux netLV k x 4
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    let q := t / v
    massActionJac netLV k x = !![0,-B,0; A,-q*B,q*Y; 0,(1+q)*B,-(1+q)*Y] := by
  let v := flux netLV k x 0
  let t := flux netLV k x 4
  have hf : ∀ i : Fin 5, flux netLV k x i = ![v,v,v,v+t,t] i := netLVFull_flux he
  have hv := (flux_pos netLV hk he.1 0).ne'
  dsimp only [netLV] at hv
  ext i j
  rw [jac_flux _ he.1]
  conv_lhs => simp only [hf]
  dsimp only [v, t]
  fin_cases i <;> fin_cases j <;>
    norm_num [netLV, ReactionNetwork.rxnVec, Fin.sum_univ_succ] <;>
    field_simp [hv, (he.1 0).ne', (he.1 1).ne', (he.1 2).ne'] <;> ring

theorem netLVFull_charpoly {k : Rates (Fin 5)} {x : Fin 3 → ℝ} (hk : PosRates k) (he : netLV.IsPosEquilibrium k x) :
    let v := flux netLV k x 0
    let t := flux netLV k x 4
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    let q := t / v
    (massActionJac netLV k x).charpoly = X^3+C (q*B+(1+q)*Y)*X^2+C (A*B)*X+C ((1+q)*Y*A*B) := by
  dsimp only
  rw [netLVFull_jac hk he, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  simp
  ring

theorem netLVFull_no_pair {k : Rates (Fin 5)} {x : Fin 3 → ℝ} (hk : PosRates k)
    (he : netLV.IsPosEquilibrium k x) : ¬ HasPurelyImaginaryStoichEigenvalue netLV k x := by
  rintro ⟨w,hw,hs⟩
  have h := eigen_charpoly _ hs
  change (((massActionJac netLV k x).map Complex.ofRealHom).charpoly).IsRoot _ at h
  rw [Matrix.charpoly_map, netLVFull_charpoly hk he] at h
  let v := flux netLV k x 0
  have hv : 0 < v := flux_pos _ hk he.1 _
  let A := v / x 0
  let B := v / x 1
  let Y := v / x 2
  have ha : 0 < A := div_pos hv (he.1 0)
  have hb : 0 < B := div_pos hv (he.1 1)
  let q := flux netLV k x 4 / v
  have hq : 0 < q := div_pos (flux_pos _ hk he.1 _) hv
  apply CatalysisHopfCertificates.lv_no_pair A B Y q w ha hb hq hw
  simpa [Polynomial.IsRoot, A, B, Y, v, q] using h

theorem netLVFull_no_crossing : ¬ HasSimpleHopfCrossing netLV :=
  no_crossing_of_no_pair _ (fun _ _ hk he => netLVFull_no_pair hk he)

theorem netLV_bimolecular (c : Fin 7) : ∑ i, netLV.complexVec c i ≤ 2 := by
  fin_cases c <;> decide

def lvUnitRates : Rates {j : Fin 5 // j ≠ Fin.last 4} := fun _ => 1

theorem lvUnit_positive : PosRates lvUnitRates := fun _ => zero_lt_one

theorem lvUnit_equilibrium : netLV'.IsPosEquilibrium lvUnitRates netLVState := by
  constructor
  · exact netLV_equilibrium.1
  · funext i
    rw [ReactionNetwork.massActionVF_apply, sum_surviving (n := 4)]
    fin_cases i <;> norm_num [lvUnitRates, netLVState, removeReaction, Fin.sum_univ_succ,
      netLV_survivor_0, netLV_survivor_1, netLV_survivor_2, netLV_survivor_3, netLV,
      ReactionNetwork.rxnVec, ChemPaperLib.Kinetics.monomial, Fin.prod_univ_succ]

theorem lvUnit_charpoly : (massActionJac netLV' lvUnitRates netLVState).charpoly =
    (X+1)*(X^2+1) := by
  rw [netLVDeleted_charpoly lvUnit_equilibrium]
  norm_num [flux, lvUnitRates, netLVState, removeReaction, netLV_survivor_0, netLV,
    ChemPaperLib.Kinetics.monomial, Fin.prod_univ_succ]

theorem lvUnit_pair : HasPurelyImaginaryStoichEigenvalue netLV' lvUnitRates netLVState := by
  refine ⟨1,zero_lt_one,root_isStoich _ lvUnit_equilibrium.1 (by simp) ?_⟩
  change (((massActionJac netLV' lvUnitRates netLVState).map Complex.ofRealHom).charpoly).IsRoot _
  rw [Matrix.charpoly_map, lvUnit_charpoly]
  simp [Polynomial.IsRoot, Complex.I_sq]

theorem netLVDeleted_distinct {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ}
    (he : netLV'.IsPosEquilibrium k x) :
    (massActionJac netLV' k x).charpoly ≠ X^3+3*X^2+X+2 := by
  rw [netLVDeleted_charpoly he]
  let v := flux netLV' k x (surviving 0)
  let y := v / x 2
  let p := (v / x 0) * (v / x 1)
  change (X+C y)*(X^2+C p) ≠ _
  intro hh
  have h (z : ℝ) := congrArg (Polynomial.eval z) hh
  have h0 := h 0
  have h1 := h 1
  have hn := h (-1)
  norm_num at h0 h1 hn
  have hy : y = 3 := by nlinarith
  have hp : p = 1 := by nlinarith
  norm_num [hy,hp] at h0

theorem netLV_stoich (v : Fin 3 → ℝ) : v ∈ netLV.stoichSubspace := by
  have hr (r : Fin 5) : netLV.rxnVec r ∈ netLV.stoichSubspace := Submodule.subset_span ⟨r,rfl⟩
  have hh := netLV.stoichSubspace.sub_mem (netLV.stoichSubspace.add_mem
    (netLV.stoichSubspace.smul_mem (v 0+v 1) (hr 0)) (netLV.stoichSubspace.smul_mem (v 1) (hr 1)))
    (netLV.stoichSubspace.smul_mem (v 2) (hr 2))
  convert! hh using 1
  ext i
  fin_cases i <;> norm_num [netLV,ReactionNetwork.rxnVec]

end
end CatalysisHopfERK.FeliuKaihnsa
