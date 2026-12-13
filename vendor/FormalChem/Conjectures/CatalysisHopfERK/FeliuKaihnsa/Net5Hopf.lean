import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net5Simultaneous
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Crossing

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Filter Matrix Polynomial
open scoped Topology
noncomputable section

def rates5 (m : ℝ) : Rates (Fin 5) := ![2,m,5/3,3,10/3]
def state5 (m : ℝ) : Fin 3 → ℝ := ![1/m,1/m,3/(5*m^2)]

theorem net5_branch_eq {m : ℝ} (hm : 0 < m) :
    PosRates (rates5 m) ∧ net5.IsPosEquilibrium (rates5 m) (state5 m) := by
  refine ⟨?_,?_,?_⟩
  · intro r
    fin_cases r <;> norm_num [rates5]; positivity
  · intro i
    fin_cases i <;> norm_num [state5] <;> positivity
  · funext i
    rw [ReactionNetwork.massActionVF_apply]
    fin_cases i <;> norm_num [rates5,state5,net5,ReactionNetwork.rxnVec,
      ChemPaperLib.Kinetics.monomial,Fin.prod_univ_succ,Fin.sum_univ_succ] <;> field_simp <;> ring

theorem net5_branch_charpoly {m : ℝ} (hm : 0 < m) :
    (massActionJac net5 (rates5 m) (state5 m)).charpoly =
      X^3+C (5*(m+1)/m)*X^2+C (1/m^2)*X+C (10/m^2) := by
  have H : massActionJac net5 (rates5 m) (state5 m) =
      !![-2/m,-1/m,10/3; -5/m,-3/m,5; 3/m,3/m,-5] := by
    ext i j
    rw [jac_flux _ (net5_branch_eq hm).2.1]
    fin_cases i <;> fin_cases j <;>
      norm_num [flux,rates5,state5,net5,ReactionNetwork.rxnVec,
        ChemPaperLib.Kinetics.monomial, Fin.prod_univ_succ,Fin.sum_univ_succ] <;>
      field_simp <;> ring
  rw [H,Matrix.charpoly,Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  simp
  field_simp
  ring

/-- With s = μλ for the real root, the cubic becomes linear in μ. -/
def rootParameter (s : ℝ) := -(s^3+5*s^2+s)/(5*s^2+10)

theorem net5_eigenvalue_data :
    ∃ s : ℝ → ℝ, s 1 = -10 ∧ HasDerivAt s (-510/101) 1 ∧
    (∀ᶠ m in 𝓝 (1:ℝ), rootParameter (s m) = m) ∧
    HasDerivAt (fun m => -(5*(m+1)+s m)/(2*m)) (5/202) 1 := by
  have h : HasStrictDerivAt rootParameter (-101/510) (-10) := by
    let i := hasStrictDerivAt_id (𝕜 := ℝ) (-10)
    convert! ((((i.pow 3).add ((i.pow 2).const_mul 5)).add i).neg.div
      (((i.pow 2).const_mul 5).add_const 10) (by norm_num)) using 1; norm_num [rootParameter]
  obtain ⟨s,hs,hd,hr⟩ := localParameter h (by norm_num) (show rootParameter (-10) = 1 by norm_num [rootParameter])
  have hd' : HasDerivAt s (-510/101) 1 := by convert hd using 1; norm_num
  refine ⟨s,hs,hd',hr,?_⟩
  let i := hasDerivAt_id (𝕜 := ℝ) 1
  convert! ((((i.add_const 1).const_mul 5).add hd').neg.div (i.const_mul 2) (by norm_num)) using 1; norm_num [hs]

theorem net5_crossing_family : UnitCrossingInFamily net5 rates5 state5 1 (5/202) := by
  obtain ⟨s,hs,hd,hr,ha⟩ := net5_eigenvalue_data
  let a := fun m : ℝ => -(5*(m+1)+s m)/(2*m)
  let b := fun m : ℝ => -10/(m*s m)
  let d := fun m : ℝ => s m/m
  apply crossing_from_factorization net5 (k := rates5) (x := state5) (a := a) (b := b) (d := d) (u := 1) _ _ ha
  · dsimp [b]
    have hsmooth := hd.differentiableAt
    fun_prop (disch := norm_num [hs])
  · norm_num [a,hs]
  · norm_num [b,hs]
  · norm_num
  · norm_num [d,hs]
  · have hsn : ∀ᶠ m in 𝓝 (1:ℝ), s m ≠ 0 := hd.continuousAt.eventually_ne (by norm_num [hs])
    filter_upwards [hr,hsn, lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with m hr hs' hm
    obtain ⟨hk,he⟩ := net5_branch_eq hm
    refine ⟨hk,he,⟨he.1,net5_stoich _⟩,?_⟩
    rw [net5_branch_charpoly hm]
    have H : s m^3+5*(m+1)*s m^2+s m+10*m=0 := by
      dsimp [rootParameter] at hr
      field_simp [show 5*(s m)^2+10 ≠ 0 by positivity] at hr
      linarith only [hr,show 5*(m+1)*s m^2 = 5*m*s m^2+5*s m^2 by ring]
    apply Polynomial.funext
    intro z
    simp [a,b,d]
    field_simp
    linear_combination z*H
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [rates5]
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [state5] <;> fun_prop (disch := norm_num)

theorem net5_crossing : HasSimpleHopfCrossing net5 := net5_crossing_family.crossing _

end
end CatalysisHopfERK.FeliuKaihnsa
