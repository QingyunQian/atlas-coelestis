import Conjectures.ZZUnimodality.ShiftedUnimodality.TiltedMoments
import Mathlib.Tactic.FinCases

namespace ZZUnimodalityProof
open Polynomial
noncomputable section

structure VarianceInterval where
  lo : ℚ
  hi : ℚ
  cap : ℚ
  deriving DecidableEq

private def intervals : Fin 7 → VarianceInterval :=
  ![⟨1,9/5,18/25⟩,⟨9/5,2,3/5⟩,⟨2,43/20,13/25⟩,⟨43/20,23/10,23/50⟩,
    ⟨23/10,49/20,12/25⟩,⟨49/20,13/5,7/16⟩,⟨13/5,10/3,3/7⟩]

private theorem interval_band (i : Fin 7) {t : ℝ} (l : (intervals i).lo ≤ t)
    (r : t ≤ (intervals i).hi) : band t (intervals i).cap := by
  fin_cases i <;> norm_num [intervals,band] at * <;> tauto

structure LVZRow where
  lo : ℚ
  hi : ℚ
  theta : ℚ
  startMean : ℚ
  rates : List (ℚ × ℚ)
  pivot : ℚ
  leftBand : Fin 7
  rightBand : Fin 7
  deriving DecidableEq

/-- Part 1 of the LVZ v1 supplement, with the five tilt/rate pairs and
the variance-band subdivision on the closed activity interval. -/
def lvzRows : List LVZRow := [
  ⟨1/3, 9/25, 1, 136/9, [(0,619/2500), (1/20,2353/10000), (1/10,551/2500), (1/5,489/2500), (3/10,169/1000)], 9/25, 0, 0⟩,
  ⟨9/25, 2/5, 1, 14, [(0,1309/5000), (1/20,613/2500), (1/10,2327/10000), (1/5,509/2500), (3/10,439/2500)], 2/5, 0, 0⟩,
  ⟨2/5, 9/20, 1, 116/9, [(0,2793/10000), (1/20,2617/10000), (1/10,2451/10000), (1/5,271/1250), (3/10,467/2500)], 9/20, 0, 0⟩,
  ⟨9/20, 1/2, 1, 12, [(0,751/2500), (1/20,563/2000), (1/10,1333/5000), (1/5,291/1250), (3/10,1001/5000)], 1/2, 0, 0⟩,
  ⟨1/2, 11/20, 1, 124/11, [(0,643/2000), (1/20,3013/10000), (1/10,2821/10000), (1/5,1231/5000), (3/10,1067/5000)], 11/20, 0, 0⟩,
  ⟨11/20, 3/5, 1, 32/3, [(0,339/1000), (1/20,1589/5000), (1/10,119/400), (1/5,1297/5000), (3/10,139/625)], 3/5, 0, 0⟩,
  ⟨3/5, 13/20, 7/10, 132/13, [(0,3531/10000), (1/20,3343/10000), (1/10,3129/10000), (1/5,1363/5000), (3/10,146/625)], 13/20, 0, 0⟩,
  ⟨13/20, 7/10, 7/10, 68/7, [(0,459/1250), (1/20,139/400), (1/10,3253/10000), (1/5,177/625), (3/10,97/400)], 7/10, 0, 0⟩,
  ⟨7/10, 3/4, 7/10, 28/3, [(0,953/2500), (1/20,1787/5000), (1/10,669/2000), (1/5,182/625), (3/10,623/2500)], 3/4, 0, 0⟩,
  ⟨3/4, 39/50, 7/10, 356/39, [(0,1959/5000), (1/20,3673/10000), (1/10,3437/10000), (1/5,187/625), (3/10,2559/10000)], 39/50, 0, 0⟩,
  ⟨39/50, 4/5, 13/20, 9, [(0,817/2000), (1/20,3673/10000), (1/10,3437/10000), (1/5,187/625), (3/10,2559/10000)], 4/5, 0, 0⟩,
  ⟨4/5, 21/25, 3/5, 184/21, [(0,4059/10000), (1/20,761/2000), (1/10,3561/10000), (1/5,192/625), (3/10,1313/5000)], 21/25, 1, 1⟩,
  ⟨21/25, 43/50, 3/5, 372/43, [(0,4129/10000), (1/20,3871/10000), (1/10,3623/10000), (1/5,5/16), (3/10,267/1000)], 43/50, 1, 1⟩,
  ⟨43/50, 87/100, 3/5, 748/87, [(0,4129/10000), (1/20,3871/10000), (1/10,3623/10000), (1/5,5/16), (3/10,267/1000)], 87/100, 1, 1⟩,
  ⟨87/100, 22/25, 3/5, 94/11, [(0,171/400), (1/20,3871/10000), (1/10,3623/10000), (1/5,5/16), (3/10,267/1000)], 22/25, 1, 1⟩,
  ⟨22/25, 89/100, 3/5, 756/89, [(0,4199/10000), (1/20,3937/10000), (1/10,921/2500), (1/5,1589/5000), (3/10,679/2500)], 89/100, 1, 1⟩,
  ⟨89/100, 91/100, 3/5, 764/91, [(0,851/2000), (1/20,3937/10000), (1/10,921/2500), (1/5,1589/5000), (3/10,679/2500)], 91/100, 1, 1⟩,
  ⟨91/100, 23/25, 3/5, 192/23, [(0,217/500), (1/20,3937/10000), (1/10,921/2500), (1/5,1589/5000), (3/10,679/2500)], 23/25, 1, 1⟩,
  ⟨23/25, 93/100, 3/5, 772/93, [(0,871/2000), (1/20,4003/10000), (1/10,743/2000), (1/5,202/625), (3/10,1369/5000)], 93/100, 1, 1⟩,
  ⟨93/100, 47/50, 3/5, 388/47, [(0,173/400), (1/20,4003/10000), (1/10,743/2000), (1/5,202/625), (3/10,1369/5000)], 47/50, 1, 1⟩,
  ⟨47/50, 24/25, 3/5, 49/6, [(0,871/2000), (1/20,4003/10000), (1/10,743/2000), (1/5,202/625), (3/10,1369/5000)], 24/25, 1, 1⟩,
  ⟨24/25, 97/100, 3/5, 788/97, [(0,441/1000), (1/20,1009/2500), (1/10,236/625), (1/5,1629/5000), (3/10,1391/5000)], 97/100, 1, 1⟩,
  ⟨97/100, 99/100, 3/5, 796/99, [(0,879/2000), (1/20,1009/2500), (1/10,236/625), (1/5,1629/5000), (3/10,1391/5000)], 99/100, 1, 1⟩,
  ⟨99/100, 1, 3/5, 8, [(0,889/2000), (1/20,1009/2500), (1/10,236/625), (1/5,1629/5000), (3/10,1391/5000)], 1, 1, 1⟩,
  ⟨1, 103/100, 3/5, 812/103, [(0,881/2000), (1/20,4069/10000), (1/10,3807/10000), (1/5,657/2000), (3/10,701/2500)], 103/100, 2, 2⟩,
  ⟨103/100, 26/25, 3/5, 102/13, [(0,449/1000), (1/20,4069/10000), (1/10,3807/10000), (1/5,657/2000), (3/10,701/2500)], 26/25, 2, 2⟩,
  ⟨26/25, 21/20, 3/5, 164/21, [(0,901/2000), (1/20,827/2000), (1/10,1919/5000), (1/5,207/625), (3/10,1413/5000)], 21/20, 2, 2⟩,
  ⟨21/20, 107/100, 3/5, 828/107, [(0,449/1000), (1/20,827/2000), (1/10,1919/5000), (1/5,207/625), (3/10,1413/5000)], 107/100, 2, 2⟩,
  ⟨107/100, 27/25, 3/5, 208/27, [(0,907/2000), (1/20,827/2000), (1/10,1919/5000), (1/5,207/625), (3/10,1413/5000)], 27/25, 2, 2⟩,
  ⟨27/25, 11/10, 3/5, 84/11, [(0,113/250), (1/20,521/1250), (1/10,3869/10000), (1/5,1669/5000), (3/10,178/625)], 11/10, 2, 2⟩,
  ⟨11/10, 28/25, 3/5, 53/7, [(0,907/2000), (1/20,521/1250), (1/10,3869/10000), (1/5,1669/5000), (3/10,178/625)], 28/25, 2, 2⟩,
  ⟨28/25, 57/50, 3/5, 428/57, [(0,4481/10000), (1/20,4201/10000), (1/10,39/100), (1/5,841/2500), (3/10,178/625)], 57/50, 2, 2⟩,
  ⟨57/50, 29/25, 3/5, 216/29, [(0,4481/10000), (1/20,4201/10000), (1/10,39/100), (1/5,841/2500), (3/10,178/625)], 23/20, 2, 3⟩,
  ⟨29/25, 59/50, 3/5, 436/59, [(0,1129/2500), (1/20,2117/5000), (1/10,3931/10000), (1/5,3391/10000), (3/10,2871/10000)], 59/50, 3, 3⟩,
  ⟨59/50, 6/5, 3/5, 22/3, [(0,1129/2500), (1/20,2117/5000), (1/10,3931/10000), (1/5,3391/10000), (3/10,2871/10000)], 6/5, 3, 3⟩,
  ⟨6/5, 49/40, 3/5, 356/49, [(0,1129/2500), (1/20,2117/5000), (1/10,3931/10000), (1/5,841/2500), (3/10,2871/10000)], 49/40, 3, 3⟩,
  ⟨49/40, 5/4, 3/5, 36/5, [(0,1129/2500), (1/20,2117/5000), (1/10,3931/10000), (1/5,841/2500), (3/10,2871/10000)], 5/4, 3, 3⟩,
  ⟨5/4, 13/10, 3/5, 92/13, [(0,4551/10000), (1/20,2117/5000), (1/10,1981/5000), (1/5,3391/10000), (3/10,2871/10000)], 13/10, 3, 3⟩,
  ⟨13/10, 27/20, 7/10, 188/27, [(0,23/50), (1/20,827/2000), (1/10,1919/5000), (1/5,207/625), (3/10,701/2500)], 27/20, 4, 4⟩,
  ⟨27/20, 7/5, 7/10, 48/7, [(0,37/80), (1/20,827/2000), (1/10,1919/5000), (1/5,207/625), (3/10,701/2500)], 7/5, 4, 4⟩,
  ⟨7/5, 57/40, 7/10, 388/57, [(0,4481/10000), (1/20,521/1250), (1/10,3869/10000), (1/5,207/625), (3/10,701/2500)], 57/40, 4, 4⟩,
  ⟨57/40, 29/20, 7/10, 196/29, [(0,4481/10000), (1/20,521/1250), (1/10,3869/10000), (1/5,207/625), (3/10,701/2500)], 29/20, 4, 4⟩,
  ⟨29/20, 3/2, 7/10, 20/3, [(0,4481/10000), (1/20,521/1250), (1/10,3869/10000), (1/5,207/625), (3/10,701/2500)], 3/2, 5, 5⟩,
  ⟨3/2, 8/5, 7/10, 13/2, [(0,1129/2500), (1/20,4201/10000), (1/10,39/100), (1/5,1669/5000), (3/10,701/2500)], 8/5, 5, 5⟩,
  ⟨8/5, 33/20, 9/10, 212/33, [(0,939/2000), (1/20,2051/5000), (1/10,3807/10000), (1/5,202/625), (3/10,679/2500)], 33/20, 6, 6⟩,
  ⟨33/20, 17/10, 19/20, 108/17, [(0,47/100), (1/20,2051/5000), (1/10,3807/10000), (1/5,202/625), (3/10,679/2500)], 17/10, 6, 6⟩,
  ⟨17/10, 7/4, 19/20, 44/7, [(0,941/2000), (1/20,2051/5000), (1/10,3807/10000), (1/5,202/625), (3/10,679/2500)], 7/4, 6, 6⟩,
  ⟨7/4, 9/5, 1, 56/9, [(0,941/2000), (1/20,2051/5000), (1/10,3807/10000), (1/5,202/625), (3/10,679/2500)], 9/5, 6, 6⟩,
  ⟨9/5, 37/20, 1, 228/37, [(0,47/100), (1/20,2051/5000), (1/10,3807/10000), (1/5,202/625), (3/10,679/2500)], 37/20, 6, 6⟩,
  ⟨37/20, 19/10, 1, 116/19, [(0,47/100), (1/20,2051/5000), (1/10,3807/10000), (1/5,202/625), (3/10,679/2500)], 19/10, 6, 6⟩,
  ⟨19/10, 39/20, 1, 236/39, [(0,47/100), (1/20,2051/5000), (1/10,3807/10000), (1/5,641/2000), (3/10,2693/10000)], 39/20, 6, 6⟩,
  ⟨39/20, 2, 1, 6, [(0,2223/5000), (1/20,2051/5000), (1/10,3807/10000), (1/5,641/2000), (3/10,2693/10000)], 2, 6, 6⟩,
  ⟨2, 41/20, 1, 244/41, [(0,2223/5000), (1/20,2051/5000), (1/10,3807/10000), (1/5,641/2000), (3/10,2693/10000)], 41/20, 6, 6⟩,
  ⟨41/20, 9/4, 1, 52/9, [(0,269/625), (1/20,397/1000), (1/10,921/2500), (1/5,1549/5000), (3/10,651/2500)], 9/4, 6, 6⟩,
  ⟨9/4, 7/3, 1, 40/7, [(0,1129/2500), (1/20,521/1250), (1/10,3869/10000), (1/5,657/2000), (3/10,1369/5000)], 7/3, 6, 6⟩]

private def pieceOK (i : Fin 7) (l u θ : ℚ) : Prop :=
  (intervals i).lo ≤ 1+l ∧ 1+u ≤ (intervals i).hi ∧
    0 ≤ (intervals i).cap ∧ u*(intervals i).cap ≤ θ

private def rowOK (r : LVZRow) : Prop :=
  0 < r.lo ∧ r.lo ≤ r.pivot ∧ r.pivot ≤ r.hi ∧
  4 ≤ r.startMean ∧ r.startMean*r.hi ≤ 4*(1+r.hi) ∧
  pieceOK r.leftBand r.lo r.pivot r.theta ∧ pieceOK r.rightBand r.pivot r.hi r.theta ∧
  r.rates.map Prod.fst = [0,1/20,1/10,1/5,3/10] ∧
  ∀ v ∈ r.rates, 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2*(1+r.lo) ≤ r.lo*(1-v.1)

private instance (i : Fin 7) (l u θ : ℚ) : Decidable (pieceOK i l u θ) := by unfold pieceOK; infer_instance
private instance (r : LVZRow) : Decidable (rowOK r) := by unfold rowOK; infer_instance

private theorem checked : ∀ r ∈ lvzRows, rowOK r := by decide +kernel

private def coversFrom (start : ℚ) : List LVZRow → Bool
  | [] => decide (start=7/3)
  | r::rs => decide (start=r.lo ∧ r.lo ≤ r.hi) && coversFrom r.hi rs

private theorem cover {start : ℚ} (rs : List LVZRow) (h : coversFrom start rs)
    {s : ℝ} (lo : (start:ℝ) < s) (hi : s ≤ 7/3) :
    ∃ r ∈ rs, (r.lo:ℝ) ≤ s ∧ s ≤ (r.hi:ℝ) := by
  induction rs generalizing start with
  | nil =>
    simp [coversFrom] at h
    rw [h] at lo; norm_num at lo; linarith
  | cons r rs ih =>
    simp only [coversFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases test : s ≤ (r.hi:ℝ)
    · exact ⟨r,List.mem_cons_self,h.1.1 ▸ lo.le,test⟩
    · obtain ⟨u,hu,p⟩ := ih h.2 (lt_of_not_ge test)
      exact ⟨u,List.mem_cons_of_mem _ hu,p⟩

theorem lvz_table_coverage {s : ℝ} (lo : 1/3 ≤ s) (hi : s ≤ 7/3) :
    ∃ r ∈ lvzRows, (r.lo:ℝ) ≤ s ∧ s ≤ (r.hi:ℝ) := by
  rcases lo.eq_or_lt with e|e
  · subst s
    exact ⟨lvzRows.head (by decide), List.head_mem _,by norm_num [lvzRows]⟩
  · exact cover (start := 1/3) lvzRows (by decide +kernel) (by norm_num; exact e) hi

private theorem piece_real {i : Fin 7} {l u θ : ℚ} (piece : pieceOK i l u θ) {s : ℝ}
    (lo : (l:ℝ) ≤ s) (hi : s ≤ (u:ℝ)) : ∃ A, band (1+s) A ∧ s*A ≤ (θ:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := piece
  have el : ((intervals i).lo:ℝ) ≤ 1+(l:ℝ) := by exact_mod_cast h₁
  have eu : 1+(u:ℝ) ≤ ((intervals i).hi:ℝ) := by exact_mod_cast h₂
  have ec : 0 ≤ ((intervals i).cap:ℝ) := by exact_mod_cast h₃
  have cap : (u:ℝ)*((intervals i).cap:ℝ) ≤ (θ:ℝ) := by exact_mod_cast h₄
  exact ⟨_,interval_band i (by linarith) (by linarith),(mul_le_mul_of_nonneg_right hi ec).trans cap⟩

/-- Equation (5) of LVZ v1. -/
def publishedVarianceCap (s : ℝ) : ℝ :=
  if s ≤ 263/200 then 6/5 else if s ≤ 3/2 then 7/5 else
  if s ≤ 7/4 then 8/5 else if s ≤ 2 then 9/5 else 21/10

private theorem cap_ge_one (s : ℝ) : 1 ≤ publishedVarianceCap s := by
  unfold publishedVarianceCap; split_ifs <;> norm_num

/-- The hypotheses of Theorem 5.6 specialized to the size variable of a
tilted generating polynomial. -/
def RowMoments (r : LVZRow) (P : ℕ[X]) (s : ℝ) : Prop :=
  let t := 1+s
  (r.startMean:ℝ) ≤ mean t P ∧
  s*variance t P ≤ (r.theta:ℝ)*mean t P ∧ variance t P ≤ publishedVarianceCap s*mean t P ∧
  ∀ v ∈ r.rates, Z (1+s*v.1) P/Z t P ≤ Real.exp (-(v.2:ℝ)*mean t P)

theorem row_moments (box : BoxCertificateHolds) (F : RForest) {s : ℝ} {k : ℕ}
    (hs : 1/3 ≤ s) (hs' : s ≤ 7/3) (hk : 4 ≤ k) (tuned : markedMean F s = k)
    (r : LVZRow) (row : r ∈ lvzRows) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ (r.hi:ℝ)) :
    RowMoments r (forestPoly F) s := by
  obtain ⟨rpos,_rl,_rr,sm,smul,lb,rb,_tilts,rates⟩ := checked r row
  have sp : 0 < s := by linarith
  have tp : 0 < 1+s := by linarith
  have nn := (forest_moment_bounds tp F).1
  obtain ⟨A,ha,cap⟩ : ∃ A, band (1+s) A ∧ s*A ≤ (r.theta:ℝ) := by
    by_cases test : s ≤ (r.pivot:ℝ)
    · exact piece_real lb lo test
    · exact piece_real rb (le_of_not_ge test) hi
  have bound := centered_reserve_of_box_certificate box ha F
  refine ⟨?_,(mul_le_mul_of_nonneg_left bound sp.le).trans ?_,?_,?_⟩
  · have h₁ : 4 ≤ (r.startMean:ℝ) := by exact_mod_cast sm
    have h₂ : (r.startMean:ℝ)*r.hi ≤ 4*(1+(r.hi:ℝ)) := by exact_mod_cast smul
    have h₃ : (4:ℝ) ≤ k := by exact_mod_cast hk
    have tune : s*mean (1+s) (forestPoly F) = (k:ℝ)*(1+s) := by
      unfold markedMean at tuned; rwa [div_mul_eq_mul_div,div_eq_iff tp.ne'] at tuned
    exact (le_of_mul_le_mul_left (a := s) (by
      nlinarith only [tune,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hi),
        mul_le_mul_of_nonneg_right h₃ tp.le]) sp)
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cap nn
  · obtain ⟨A',hb,b⟩ := band_covers (by linarith : 1 ≤ 1+s) (by linarith)
    exact (centered_reserve_of_box_certificate box hb F).trans
      (mul_le_mul_of_nonneg_right (b.trans (cap_ge_one s)) nn)
  · intro v hv
    obtain ⟨a,b,c⟩ := rates v hv
    have vt : (0:ℝ) ≤ v.1 := by exact_mod_cast a
    have vu : (v.1:ℝ) ≤ 1 := by exact_mod_cast b
    apply (laplace_bound box F sp.le hs' vt vu).trans
    apply Real.exp_le_exp.mpr
    have qmono : (r.lo:ℝ)/(1+r.lo) ≤ s/(1+s) := by
      have rp : 0 < (r.lo:ℝ) := by exact_mod_cast rpos
      rw [div_le_div_iff₀ (by positivity) tp]; linarith
    have rate : (v.2:ℝ)*(1+r.lo) ≤ r.lo*(1-(v.1:ℝ)) := by exact_mod_cast c
    have rp : 0 < (r.lo:ℝ) := by exact_mod_cast rpos
    have left : (v.2:ℝ) ≤ (r.lo:ℝ)/(1+r.lo)*(1-v.1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; exact rate
    have pay := left.trans (mul_le_mul_of_nonneg_right qmono (sub_nonneg.mpr vu))
    linarith only [mul_le_mul_of_nonneg_right pay nn]

end
end ZZUnimodalityProof
