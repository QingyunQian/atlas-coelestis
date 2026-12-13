import Conjectures.CatalysisHopfERK.ERK.ODE
import Conjectures.CatalysisHopfERK.ERK.Stoichiometry
import Conjectures.CatalysisHopfERK.ERK.RootIntervals

namespace CatalysisHopfERK.ERK.FullWitness
open ChemPaperLib.Kinetics Matrix
noncomputable section

def rates : Rates (Fin 18) := ![400,1,1,1,100,200,2,1,1,1,27/4,18,1,46,45,201,1,200]
def poly (u : ℝ) := 152000000*u^7-1744768000*u^6+7113505720*u^5-12010303978*u^4+
  7164741031*u^3-753107032*u^2-249929634*u+27040932
def num (u : ℝ) := 7160*u^2-24859*u-5727
def den (u : ℝ) := 200*u^3+399*u^2-4042*u-606
def diff (u : ℝ) := 10*u-37
def state (u : ℝ) : State :=
  let t := diff u / den u
  let w := diff u / num u
  let z := num u / den u
  ![(u+402)*(20*u+3)*w/(400*u), u*z/10, z/10,
    (u+2)*(380*u+3)*t/20, (u+2)*(20*u+3)*t/20, (20*u+3)*t/10,
    (u+2)*(20*u+3)*t/20, 2*u*(u+2)*t/5, (20*u+3)*w, 4*(u+2)*w,
    (u+402)*(20*u+3)*t/20, (u+2)*(380*u+3)*w/2]

theorem kinetic {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) :
    erkFullNet.massActionVF rates (state u) = 0 := by
  rw [erkFull_massActionVF]
  funext i
  fin_cases i <;> dsimp [paperODE,state,rates] <;> field_simp <;> ring

theorem conserved {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0)
    (hp : poly u = 0) : totals (state u) = (107/25,37/10,1) := by
  have h : totalSubstrate (state u) = 107/25 + poly u / (400*u*num u*den u) := by
    dsimp [totalSubstrate,state]
    field_simp
    unfold num den diff poly
    ring
  simp only [hp,zero_div,add_zero] at h
  refine Prod.ext h (Prod.ext ?_ ?_) <;>
    dsimp [totals,totalKinase,totalPhosphatase,state] <;> field_simp <;> unfold num den diff <;> ring

theorem physical {u : ℝ} (hu : 0 < u) (h : u ≤ 27/10 ∨ 4 ≤ u) :
    IsPos (state u) ∧ num u ≠ 0 ∧ den u ≠ 0 := by
  have signs : (diff u < 0 ∧ num u < 0 ∧ den u < 0) ∨
      (0 < diff u ∧ 0 < num u ∧ 0 < den u) := by
    rcases h with hl | hr
    · have h2 := mul_nonneg hu.le (sub_nonneg.mpr hl)
      have h3 := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hl)
      left
      unfold diff num den
      exact ⟨by linarith,by nlinarith,by nlinarith⟩
    · have h1 : 0 ≤ u-4 := by linarith
      have h3 := mul_nonneg (sq_nonneg (u-4)) h1
      right
      unfold diff num den
      exact ⟨by linarith,by nlinarith [sq_nonneg (u-4)],by nlinarith [sq_nonneg (u-4)]⟩
  have hpos (ht : 0 < diff u / den u) (hw : 0 < diff u / num u)
      (hz : 0 < num u / den u) : IsPos (state u) := by
    intro i
    fin_cases i <;> dsimp [state] <;> positivity
  rcases signs with ⟨hp,hn,hd⟩ | ⟨hp,hn,hd⟩
  · exact ⟨hpos (div_pos_of_neg_of_neg hp hd) (div_pos_of_neg_of_neg hp hn)
      (div_pos_of_neg_of_neg hn hd), hn.ne,hd.ne⟩
  · exact ⟨hpos (div_pos hp hd) (div_pos hp hn) (div_pos hn hd),hn.ne',hd.ne'⟩

def lo : Fin 5 → ℝ := ![102408255515/1000000000000,31/100,799413224842/1000000000000,26/10,4090005487610/1000000000000]
def hi : Fin 5 → ℝ := ![102408255516/1000000000000,32/100,799413224843/1000000000000,27/10,4090005487611/1000000000000]

theorem roots : ∃ u : Fin 5 → ℝ, StrictMono u ∧
    ∀ i, u i ∈ Set.Ioo (lo i) (hi i) ∧ poly (u i) = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  exact roots_in_intervals poly hc lo hi
    (by intro i; fin_cases i <;> norm_num [lo,hi])
    (by intro i; fin_cases i <;> norm_num [lo,hi,poly])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [lo,hi] at *)

theorem witness : ∃ x : Fin 5 → State, Function.Injective x ∧
    ∀ i, erkFullNet.IsPosEquilibrium rates (x i) ∧ totals (x i) = (107/25,37/10,1) := by
  obtain ⟨u,hm,hroot⟩ := roots
  have dom (i) : 0 < u i ∧ (u i ≤ 27/10 ∨ 4 ≤ u i) := by
    obtain ⟨⟨ha,hb⟩,_⟩ := hroot i
    fin_cases i <;> norm_num [lo,hi] at ha hb ⊢ <;> constructor <;> first | linarith | left; linarith | right; linarith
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
end CatalysisHopfERK.ERK.FullWitness
