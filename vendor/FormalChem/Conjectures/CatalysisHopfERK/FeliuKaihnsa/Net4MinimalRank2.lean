import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Spectral

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

def net4 : ReactionNetwork (Fin 3) (Fin 5) (Fin 4) where
  complexVec := ![![2, 5, 0], ![3, 6, 0], ![0, 0, 1], ![0, 1, 0], ![1, 2, 0]]
  source := ![0, 2, 4, 2]
  target := ![1, 3, 2, 4]

abbrev net4' := removeReaction net4 (Fin.last 3)

theorem net4_motif : IsIsolatedIntermediateMotif net4 2 2 3 1 := by
  constructor <;> decide

theorem net4_channels : OnlyIntermediateChannels net4 2 3 1 := by
  unfold OnlyIntermediateChannels
  decide

def net4Rates : Rates (Fin 4) := ![1, 2/29, 29/21, 16/609]
def net4State : Fin 3 → ℝ := ![1, 1, 29/2]

theorem net4_positive : PosRates net4Rates := by
  intro r
  fin_cases r <;> norm_num [net4Rates]

theorem net4_equilibrium : net4.IsPosEquilibrium net4Rates net4State := by
  constructor
  · intro i
    fin_cases i <;> norm_num [net4State]
  · funext i
    rw [ReactionNetwork.massActionVF_apply]
    fin_cases i <;> norm_num [net4, ReactionNetwork.rxnVec, Fin.sum_univ_succ, Fin.prod_univ_succ, ChemPaperLib.Kinetics.monomial, net4Rates, net4State]

theorem net4_jacobian : massActionJac net4 net4Rates net4State =
    !![13/21, 47/21, 16/609; -16/21, -11/21, 74/609; 29/21, 58/21, -2/21] := by
  ext i j
  rw [jac_flux _ net4_equilibrium.1]
  fin_cases i <;> fin_cases j <;> norm_num [flux, net4, ReactionNetwork.rxnVec, Fin.sum_univ_succ, Fin.prod_univ_succ, ChemPaperLib.Kinetics.monomial, net4Rates, net4State]

theorem net4_charpoly : (massActionJac net4 net4Rates net4State).charpoly =
    X*(X^2+1) := by
  rw [net4_jacobian, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  ring

private theorem net4_survivor_0 : surviving (0 : Fin 3) = ⟨0, by decide⟩ := by decide
private theorem net4_survivor_1 : surviving (1 : Fin 3) = ⟨1, by decide⟩ := by decide
private theorem net4_survivor_2 : surviving (2 : Fin 3) = ⟨2, by decide⟩ := by decide

theorem net4Deleted_flux {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ} (he : net4'.IsPosEquilibrium k x) :
    let v := flux net4' k x (surviving 0)
    ∀ i : Fin 3, flux net4' k x (surviving i) = ![v, v, v] i := by
  have h₀ := equilibrium_balance net4' he 0
  have h₁ := equilibrium_balance net4' he 1
  have h₂ := equilibrium_balance net4' he 2
  rw [sum_surviving (n := 3)] at h₀ h₁ h₂
  intro v i
  fin_cases i <;> norm_num [removeReaction, net4_survivor_0, net4_survivor_1, net4_survivor_2, net4, ReactionNetwork.rxnVec, Fin.sum_univ_succ, v] at * <;> linarith

theorem net4Deleted_jac {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ} (he : net4'.IsPosEquilibrium k x) :
    let v := flux net4' k x (surviving 0)
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    massActionJac net4' k x = !![A, 3*B, 0; 0, B, Y; A, 2*B, -Y] := by
  let v := flux net4' k x (surviving 0)
  have hf : ∀ i : Fin 3, flux net4' k x (surviving i) = ![v,v,v] i := net4Deleted_flux he
  ext i j
  rw [jac_flux _ he.1, sum_surviving (n := 3)]
  conv_lhs => simp only [hf]
  dsimp only [v]
  fin_cases i <;> fin_cases j <;>
    norm_num [removeReaction, net4_survivor_0, net4_survivor_1, net4_survivor_2, net4, ReactionNetwork.rxnVec, Fin.sum_univ_succ] <;>
    ring

theorem net4Deleted_charpoly {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ} (he : net4'.IsPosEquilibrium k x) :
    let v := flux net4' k x (surviving 0)
    let A := v / x 0
    let B := v / x 1
    let Y := v / x 2
    (massActionJac net4' k x).charpoly = X*(X^2+C (Y-A-B)*X+C (A*B-A*Y-3*B*Y)) := by
  dsimp only
  rw [net4Deleted_jac he, Matrix.charpoly, Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  simp
  ring

theorem net4Deleted_no_pair {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ} (hk : PosRates k)
    (he : net4'.IsPosEquilibrium k x) : ¬ HasPurelyImaginaryStoichEigenvalue net4' k x := by
  rintro ⟨w,hw,hs⟩
  have h := eigen_charpoly _ hs
  change (((massActionJac net4' k x).map Complex.ofRealHom).charpoly).IsRoot _ at h
  rw [Matrix.charpoly_map, net4Deleted_charpoly he] at h
  let v := flux net4' k x (surviving 0)
  have hv : 0 < v := flux_pos _ hk he.1 _
  let A := v / x 0
  let B := v / x 1
  let Y := v / x 2
  have ha : 0 < A := div_pos hv (he.1 0)
  have hb : 0 < B := div_pos hv (he.1 1)
  have hz : (w : ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne') Complex.I_ne_zero
  apply CatalysisHopfCertificates.rank_two_no_pair A B Y w ha hb hw
  simp only [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
  exact (mul_eq_zero.mp h).resolve_left hz

theorem net4Deleted_no_crossing : ¬ HasSimpleHopfCrossing net4' :=
  no_crossing_of_no_pair _ (fun _ _ hk he => net4Deleted_no_pair hk he)

theorem net4_pair : HasPurelyImaginaryStoichEigenvalue net4 net4Rates net4State := by
  refine ⟨1,zero_lt_one,root_isStoich _ net4_equilibrium.1 (by simp) ?_⟩
  change (((massActionJac net4 net4Rates net4State).map Complex.ofRealHom).charpoly).IsRoot _
  rw [Matrix.charpoly_map, net4_charpoly]
  simp [Polynomial.IsRoot, Complex.I_sq]

theorem net4Deleted_distinct {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ} (hk : PosRates k)
    (he : net4'.IsPosEquilibrium k x) :
    (massActionJac net4' k x).charpoly ≠ X*(X^2+1) := by
  intro h
  apply net4Deleted_no_pair hk he
  refine ⟨1,zero_lt_one,root_isStoich _ he.1 (by simp) ?_⟩
  change (((massActionJac net4' k x).map Complex.ofRealHom).charpoly).IsRoot _
  rw [Matrix.charpoly_map,h]
  simp [Polynomial.IsRoot, Complex.I_sq]

theorem net4_stoich (v : Fin 3 → ℝ) : v ∈ net4.stoichSubspace ↔ v 0 - v 1 - v 2 = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r,rfl⟩ := hu
      fin_cases r <;> norm_num [net4, ReactionNetwork.rxnVec]
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply]; linarith
    | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c*ha
  · intro h
    have hr (r : Fin 4) : net4.rxnVec r ∈ net4.stoichSubspace := Submodule.subset_span ⟨r,rfl⟩
    have hh := net4.stoichSubspace.sub_mem (net4.stoichSubspace.smul_mem (v 0) (hr 0))
      (net4.stoichSubspace.smul_mem (v 2) (hr 1))
    convert! hh using 1
    ext i
    fin_cases i <;> norm_num [net4, ReactionNetwork.rxnVec]; linarith

theorem net4_rank : Module.finrank ℝ net4.stoichSubspace = 2 := by
  let e : net4.stoichSubspace ≃ₗ[ℝ] (Fin 2 → ℝ) := {
    toFun := fun u => ![u.val 0,u.val 1]
    invFun := fun w => ⟨![w 0,w 1,w 0-w 1],(net4_stoich _).mpr (by simp)⟩
    left_inv := by
      intro u
      have h := (net4_stoich u.val).mp u.property
      apply Subtype.ext
      funext i
      fin_cases i <;> simp; linarith
    right_inv := by intro u; funext i; fin_cases i <;> rfl
    map_add' := by intro u v; funext i; fin_cases i <;> rfl
    map_smul' := by intro c v; funext i; fin_cases i <;> rfl }
  simpa using e.finrank_eq

/-- Coordinates (A,B) on a leaf with tangent increment Y = A - B. -/
def onLeaf (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 0 + M 0 2, M 0 1 - M 0 2; M 1 0 + M 1 2, M 1 1 - M 1 2]

theorem onLeaf_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    (onLeaf M *ᵥ u) i = (M *ᵥ ![u 0,u 1,u 0-u 1]) i.castSucc := by
  fin_cases i <;> simp [onLeaf,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem net4_reduced_charpoly :
    (onLeaf (massActionJac net4 net4Rates net4State)).charpoly = X^2+1 := by
  rw [net4_jacobian,Matrix.charpoly_fin_two]
  norm_num [onLeaf,Matrix.trace_fin_two,Matrix.det_fin_two]

theorem net4Deleted_reduced {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ}
    (he : net4'.IsPosEquilibrium k x) :
    let v := flux net4' k x (surviving 0)
    let A := v/x 0
    let B := v/x 1
    let Y := v/x 2
    (onLeaf (massActionJac net4' k x)).charpoly =
      X^2+C (Y-A-B)*X+C (A*B-A*Y-3*B*Y) := by
  dsimp only
  rw [net4Deleted_jac he,Matrix.charpoly_fin_two]
  apply Polynomial.funext
  intro z
  simp [onLeaf,Matrix.trace_fin_two,Matrix.det_fin_two]
  ring

theorem net4Deleted_trace_zero {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ}
    (hk : PosRates k) (he : net4'.IsPosEquilibrium k x) :
    let M := onLeaf (massActionJac net4' k x)
    M.trace = 0 → M.det < 0 := by
  rw [net4Deleted_jac he]
  let v := flux net4' k x (surviving 0)
  have hv : 0 < v := flux_pos _ hk he.1 _
  simp [onLeaf,Matrix.trace_fin_two,Matrix.det_fin_two]
  intro ht
  have h := CatalysisHopfCertificates.rank_two_deleted (v/x 0) (v/x 1) (v/x 2)
    (div_pos hv (he.1 0)) (div_pos hv (he.1 1)) (by dsimp [v]; linarith)
  dsimp [v] at h
  nlinarith only [h]

theorem net4Deleted_reduced_distinct {k : Rates {j : Fin 4 // j ≠ Fin.last 3}} {x : Fin 3 → ℝ}
    (hk : PosRates k) (he : net4'.IsPosEquilibrium k x) :
    (onLeaf (massActionJac net4' k x)).charpoly ≠ X^2+1 := by
  intro h
  apply net4Deleted_distinct hk he
  rw [net4Deleted_reduced he] at h
  rw [net4Deleted_charpoly he,h]

end
end CatalysisHopfERK.FeliuKaihnsa
