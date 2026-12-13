import Conjectures.CatalysisHopfERK.ERK.ODE
import Conjectures.CatalysisHopfERK.ERK.Stoichiometry
import Conjectures.CatalysisHopfERK.ERK.RootIntervals

namespace CatalysisHopfERK.ERK.KonZeroWitness
open ChemPaperLib.Kinetics Matrix
noncomputable section

def rates : Rates (Fin 17) := ![510,1,50,1,2,11/10,1,10,5,100,20,1,101/2,100,102,1,50]
def poly (u : ℝ) := 464350*u^5-702105*u^4-1094184*u^3+1060363*u^2-188832*u+4452
def num (u : ℝ) := 4*u+73
def den (u : ℝ) := (2-u)*(37*u+53)
def diff (u : ℝ) := 7-5*u
def state (u : ℝ) : State :=
  let t := diff u / den u
  let w := diff u / num u
  let z := num u / den u
  ![3*(u+2)*w/(40*u), 4*u*z/5, 4*z/5, (5*u+2)*t, 2*(u+2)*t, 2*(u+2)*t/5,
    10*(u+2)*t, 2*u*t/5, (u+2)*w/4, w, 3*(u+2)*t/5, 25*(5*u+2)*w/2]

theorem kinetic {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) :
    erkKonZeroNet.massActionVF rates (state u) = 0 := by
  rw [erkKonZero_massActionVF]
  funext i
  fin_cases i <;> dsimp [paperODE,state,rates,extendRates] <;> field_simp <;> ring

theorem conserved {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0)
    (hp : poly u = 0) : totals (state u) = (5,7/5,1) := by
  have h : totalSubstrate (state u) = 5 + poly u / (40*u*num u*den u) := by
    dsimp [totalSubstrate,state]
    field_simp
    unfold num den diff poly
    ring
  simp only [hp,zero_div,add_zero] at h
  refine Prod.ext h (Prod.ext ?_ ?_) <;>
    dsimp [totals,totalKinase,totalPhosphatase,state] <;> field_simp <;> unfold num den diff <;> ring

theorem physical {u : ℝ} (hu : 0 < u) (hr : u < 7/5) :
    IsPos (state u) ∧ num u ≠ 0 ∧ den u ≠ 0 := by
  have hn : 0 < num u := by unfold num; positivity
  have hd : 0 < den u := mul_pos (by linarith) (by positivity)
  have hp : 0 < diff u := by unfold diff; linarith
  refine ⟨?_,hn.ne',hd.ne'⟩
  intro i
  fin_cases i <;> dsimp [state] <;> positivity

def lo : Fin 3 → ℝ := ![27785215080/1000000000000,20/100,544035028682/1000000000000]
def hi : Fin 3 → ℝ := ![27785215081/1000000000000,21/100,544035028683/1000000000000]

theorem roots : ∃ u : Fin 3 → ℝ, StrictMono u ∧
    ∀ i, u i ∈ Set.Ioo (lo i) (hi i) ∧ poly (u i) = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  exact roots_in_intervals poly hc lo hi
    (by intro i; fin_cases i <;> norm_num [lo,hi])
    (by intro i; fin_cases i <;> norm_num [lo,hi,poly])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [lo,hi] at *)

theorem witness : ∃ x : Fin 3 → State, Function.Injective x ∧
    ∀ i, erkKonZeroNet.IsPosEquilibrium rates (x i) ∧ totals (x i) = (5,7/5,1) := by
  obtain ⟨u,hm,hroot⟩ := roots
  have dom (i) : 0 < u i ∧ u i < 7/5 := by
    obtain ⟨⟨ha,hb⟩,_⟩ := hroot i
    fin_cases i <;> norm_num [lo,hi] at ha hb ⊢ <;> constructor <;> linarith
  have spec (i) := physical (dom i).1 (dom i).2
  refine ⟨fun i => state (u i), ?_, fun i =>
    ⟨⟨(spec i).1,kinetic (dom i).1.ne' (spec i).2.1 (spec i).2.2⟩,
      conserved (dom i).1.ne' (spec i).2.1 (spec i).2.2 (hroot i).2⟩⟩
  have ratio (i) : (state (u i)) 1 / (state (u i)) 2 = u i := by
    have h := (spec i).1 2
    apply (div_eq_iff (ne_of_gt h)).2
    dsimp [state]
    ring
  intro i j h
  apply hm.injective
  change state (u i) = state (u j) at h
  rw [← ratio i, ← ratio j, h]

theorem positive_rates : PosRates rates := by intro i; fin_cases i <;> norm_num [rates]

end
end CatalysisHopfERK.ERK.KonZeroWitness
