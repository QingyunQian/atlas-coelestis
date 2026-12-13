import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net4MinimalRank2
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Crossing

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Filter Matrix Polynomial
open scoped Topology
noncomputable section

theorem net4_zero_not_stoich : ¬ IsStoichEigenvalue net4 net4Rates net4State 0 := by
  rintro ⟨w,hw,hn,he⟩
  have hc : w 0-w 1-w 2=0 := by
    clear he hn
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r,rfl⟩ := hu
      fin_cases r <;> norm_num [net4,ReactionNetwork.rxnVec]
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply]; linear_combination ha+hb
    | smul c a _ ha => simp only [Pi.smul_apply,smul_eq_mul]; linear_combination c*ha
  rw [net4_jacobian] at he
  have ha := congrFun he 0
  have hb := congrFun he 1
  norm_num [mulVec,dotProduct,Fin.sum_univ_succ] at ha hb
  apply hn
  funext i
  have h₂ : w 2 = w 0 - w 1 := by linear_combination -hc
  rw [h₂] at ha hb
  have h₀ : w 0 = 0 := by linear_combination (-131/203)*ha - (449/203)*hb
  have h₁ : w 1 = 0 := by linear_combination (130/203)*ha + (131/203)*hb
  fin_cases i <;> simp [h₂,h₀,h₁]

/-- Solving the flux balance and A - B - Y = -29/2 with s = B. -/
def leafA (s : ℝ) := (29-2*s)/(29*s^2-2)
def leafRate (s : ℝ) := (leafA s*s^3)⁻¹
def rates4 (m : ℝ) : Rates (Fin 4) := ![m,2/29,29/21,16/609]
def leafState (s : ℝ) : Fin 3 → ℝ := ![leafA s,s,29/2*leafA s*s^2]
def leafReal (s : ℝ) := (13*s^2-11*leafA s*s-2)/42
def leafProduct (s : ℝ) := (29*leafA s*s^3-2*s^2-6*leafA s*s)/21

private theorem leafA_one : leafA 1 = 1 := by norm_num [leafA]

theorem net4_branch {s : ℝ} (hs : 0 < s) (hA : 0 < leafA s) (hn : 29*s^2-2 ≠ 0) :
    PosRates (rates4 (leafRate s)) ∧ net4.IsPosEquilibrium (rates4 (leafRate s)) (leafState s) ∧
    net4.PosCompatClass net4State (leafState s) ∧
    (massActionJac net4 (rates4 (leafRate s)) (leafState s)).charpoly =
      X*(X^2-C (2*leafReal s)*X+C (leafProduct s)) := by
  have hp : IsPos (leafState s) := by
    intro i
    fin_cases i <;> simp [leafState] <;> positivity
  refine ⟨?_,⟨hp,?_⟩,⟨hp,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [rates4,leafRate]; positivity
  · funext i
    rw [ReactionNetwork.massActionVF_apply]
    fin_cases i <;> norm_num [net4,ReactionNetwork.rxnVec,ChemPaperLib.Kinetics.monomial,
      Fin.sum_univ_succ,Fin.prod_univ_succ,leafState,rates4,leafRate] <;> field_simp <;> ring
  · rw [net4_stoich]
    norm_num [net4State,leafState,leafA]
    field_simp
    ring
  · have H : massActionJac net4 (rates4 (leafRate s)) (leafState s) =
        !![13/21*s^2,47/21*leafA s*s,16/609;
           -16/21*s^2,-11/21*leafA s*s,74/609; 29/21*s^2,58/21*leafA s*s,-2/21] := by
      ext i j
      rw [jac_flux _ hp]
      fin_cases i <;> fin_cases j <;>
        norm_num [net4,ReactionNetwork.rxnVec,flux,ChemPaperLib.Kinetics.monomial,
          Fin.sum_univ_succ,Fin.prod_univ_succ,leafState,rates4,leafRate] <;> field_simp <;> ring
    rw [H,Matrix.charpoly,Matrix.det_fin_three]
    apply Polynomial.funext
    intro z
    simp [leafReal,leafProduct]
    ring

theorem net4_eigenvalue_data :
    ∃ g : ℝ → ℝ, g 1 = 1 ∧ HasDerivAt g (-9/7) 1 ∧
    (∀ᶠ m in 𝓝 (1:ℝ), leafRate (g m) = m) ∧
    HasDerivAt (fun m => leafReal (g m)) (-355/294) 1 := by
  let i := hasStrictDerivAt_id (𝕜 := ℝ) 1
  have hA : HasStrictDerivAt leafA (-20/9) 1 := by
    convert! (((i.const_mul 2).const_sub 29).div (((i.pow 2).const_mul 29).sub_const 2)
      (by norm_num)) using 1; norm_num [leafA]
  have hR : HasStrictDerivAt leafRate (-7/9) 1 := by
    convert! ((hasStrictDerivAt_inv (show leafA 1 * (1:ℝ)^3 ≠ 0 by norm_num [leafA_one])).comp 1 (hA.mul (i.pow 3))) using 1; norm_num [leafRate,leafA_one]
  obtain ⟨g,hg,hd,hr⟩ := localParameter hR (by norm_num) (show leafRate 1=1 by norm_num [leafRate,leafA_one])
  have hd' : HasDerivAt g (-9/7) 1 := by convert hd using 1; norm_num
  have ht : HasDerivAt leafReal (355/378) 1 := by
    convert! (((((i.hasDerivAt.pow 2).const_mul 13).sub ((hA.hasDerivAt.const_mul 11).mul i.hasDerivAt)).sub_const 2).div_const 42)
      using 1; norm_num [leafReal,leafA_one]
  refine ⟨g,hg,hd',hr,?_⟩
  rw [← hg] at ht
  convert! ht.comp 1 hd' using 1; norm_num

theorem net4_crossing_family : ∃ x : ℝ → Fin 3 → ℝ,
    x 1 = net4State ∧ UnitCrossingInFamily net4 rates4 x 1 (-355/294) := by
  obtain ⟨g,hg,hd,hr,ha⟩ := net4_eigenvalue_data
  let x := fun m => leafState (g m)
  have hx : x 1 = net4State := by rw [show x 1 = leafState (g 1) by rfl,hg]; norm_num [leafState,leafA_one,net4State]
  refine ⟨x,hx,?_⟩
  have hg' := hd.differentiableAt
  have hA : DifferentiableAt ℝ (fun m => leafA (g m)) 1 := by unfold leafA; fun_prop (disch := norm_num [hg])
  apply crossing_from_factorization net4 (k := rates4) (x := x) (a := fun m => leafReal (g m))
    (b := fun m => leafProduct (g m)) (d := fun _ => 0) (u := 1) _ _ ha
  · unfold leafProduct
    fun_prop
  · norm_num [hg,leafReal,leafA_one]
  · norm_num [hg,leafProduct,leafA_one]
  · norm_num
  · intro _
    rw [hx]
    exact net4_zero_not_stoich
  · have hp := hd.continuousAt.eventually (lt_mem_nhds (show 0 < g 1 by rw [hg]; norm_num))
    have hp' := hA.continuousAt.eventually (lt_mem_nhds (show 0 < leafA (g 1) by rw [hg,leafA_one]; norm_num))
    have hgcont := hd.continuousAt
    have hcont : ContinuousAt (fun m => 29*(g m)^2-2) 1 := by fun_prop
    have hn := hcont.eventually_ne (show 29*(g 1)^2-2 ≠ 0 by norm_num [hg])
    filter_upwards [hr,hp,hp',hn] with m hr hp hp' hn
    rw [hx]
    simpa only [hr, map_zero, sub_zero] using net4_branch hp hp' hn
  · apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [rates4]
  · apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [x,leafState] <;> fun_prop

theorem net4_crossing : HasSimpleHopfCrossing net4 := by
  obtain ⟨_,_,h⟩ := net4_crossing_family
  exact h.crossing _

end
end CatalysisHopfERK.FeliuKaihnsa
