import Conjectures.ZZUnimodality.Catacondensed.Prefix
import Conjectures.ZZUnimodality.ShiftedUnimodality.LVZTable

namespace ZZCatacondensedUnimod
open Polynomial Set ZZUnimodalityProof
noncomputable section

def VarianceBands (P : ℕ[X]) : Prop := ∀ {t A : ℝ}, band t A → variance t P ≤ A*mean t P

private theorem mean_nonneg (P : ℕ[X]) {t : ℝ} (ht : 0 < t) : 0 ≤ mean t P := by
  unfold mean; rw [first_sum,partition_sum]
  have h (i : ℕ) : 0 ≤ mass P t i := mul_nonneg (by positivity) (pow_nonneg ht.le _)
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h i) (by positivity))
    (Finset.sum_nonneg fun i _ => h i)

theorem band_variance_le_mean {P : ℕ[X]} (bands : VarianceBands P) {t : ℝ} (lo : 1 ≤ t)
    (hi : t ≤ 10/3) : variance t P ≤ mean t P := by
  obtain ⟨A, ha, one⟩ := band_covers lo hi
  have h := mul_le_mul_of_nonneg_right one (mean_nonneg P (by linarith : 0 < t))
  exact (bands ha).trans (by simpa using h)

private theorem Z_deriv (P : ℕ[X]) (t : ℝ) :
    HasDerivAt (fun x => Z x P) (Z t P.derivative) t := by
  simpa only [Z,coe_eval₂RingHom,derivative_map,eval_map] using
    (P.map (Nat.castRingHom ℝ)).hasDerivAt t

theorem activity_laplace (P : ℕ[X]) (hp : P ≠ 0) (bands : VarianceBands P) {s τ : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 7/3) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    Z (1+s*τ) P / Z (1+s) P ≤ Real.exp (-(s/(1+s))*(1-τ)*mean (1+s) P) := by
  let t := 1+s
  let y := 1+s*τ
  let grad (x : ℝ) := Z x P.derivative/Z x P
  have ht : 0 < t := by dsimp [t]; linarith
  have hy : 1 ≤ y := by dsimp [y]; linarith [mul_nonneg hs hτ]
  have yt : y ≤ t := by dsimp [y,t]; linarith [mul_le_mul_of_nonneg_left hτ' hs]
  have tu : t ≤ 10/3 := by dsimp [t]; linarith
  have hpos {x : ℝ} (hx : x ∈ Icc y t) : 0 < x := by linarith [hx.1]
  have grd x (hx : x ∈ Icc y t) : HasDerivAt grad ((variance x P - mean x P)/x^2) x := by
    have zp := (partition_pos_of_ne_zero hp (hpos hx)).ne'
    apply ((Z_deriv P.derivative x).div (Z_deriv P x) zp).congr_deriv
    unfold variance mean second first
    have pos := hpos hx
    field_simp; ring
  have anti : AntitoneOn grad (Icc y t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc y t)
    · exact fun x hx => (grd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (grd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hi
      have hx := interior_subset hi
      rw [(grd x hx).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (band_variance_le_mean bands (hy.trans hx.1) (hx.2.trans tu))) (sq_nonneg _)
  have logder x (hx : x ∈ Icc y t) : HasDerivAt (fun u => Real.log (Z u P)) (grad x) x :=
    (Z_deriv P x).log (partition_pos_of_ne_zero hp (hpos hx)).ne'
  have left := left_mem_Icc.mpr yt
  have right := right_mem_Icc.mpr yt
  have tangent := (convex_Icc y t).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (logder x hx).continuousAt.continuousWithinAt)
    (fun x hx => (logder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := grad t) (fun x hx => (logder x (interior_subset hx)).deriv ▸
      anti (interior_subset hx) right (interior_subset hx).2) y left t right yt
  have zt := partition_pos_of_ne_zero hp ht
  have zy := partition_pos_of_ne_zero hp (hpos left)
  change Z y P/Z t P ≤ _
  apply (Real.log_le_iff_le_exp (div_pos zy zt)).1
  rw [Real.log_div zy.ne' zt.ne']
  have mu : mean t P = t*grad t := by unfold mean first grad; ring
  change _ ≤ -(s/t)*(1-τ)*mean t P
  rw [mu]
  have eq : -(s/t)*(1-τ)*(t*grad t) = -grad t*(t-y) := by
    field_simp; dsimp [t,y]; ring
  rw [eq]; linarith only [tangent]

def varianceIntervals : Fin 7 → VarianceInterval :=
  ![⟨1,9/5,18/25⟩,⟨9/5,2,3/5⟩,⟨2,43/20,13/25⟩,⟨43/20,23/10,23/50⟩,
    ⟨23/10,49/20,12/25⟩,⟨49/20,13/5,7/16⟩,⟨13/5,10/3,3/7⟩]

private theorem interval_band (i : Fin 7) {t : ℝ} (l : (varianceIntervals i).lo ≤ t)
    (r : t ≤ (varianceIntervals i).hi) : band t (varianceIntervals i).cap := by
  fin_cases i <;> norm_num [varianceIntervals,band] at * <;> tauto

private def pieceOK (i : Fin 7) (l u θ : ℚ) : Prop :=
  (varianceIntervals i).lo ≤ 1+l ∧ 1+u ≤ (varianceIntervals i).hi ∧
    0 ≤ (varianceIntervals i).cap ∧ u*(varianceIntervals i).cap ≤ θ

private def rowOK (r : LVZRow) : Prop :=
  0 < r.lo ∧ r.lo ≤ r.pivot ∧ r.pivot ≤ r.hi ∧
  4 ≤ r.startMean ∧ r.startMean*r.hi ≤ 4*(1+r.hi) ∧
  pieceOK r.leftBand r.lo r.pivot r.theta ∧ pieceOK r.rightBand r.pivot r.hi r.theta ∧
  r.rates.map Prod.fst = [0,1/20,1/10,1/5,3/10] ∧
  ∀ v ∈ r.rates, 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ v.2*(1+r.lo) ≤ r.lo*(1-v.1)

private instance (i : Fin 7) (l u θ : ℚ) : Decidable (pieceOK i l u θ) := by unfold pieceOK; infer_instance
private instance (r : LVZRow) : Decidable (rowOK r) := by unfold rowOK; infer_instance

private theorem checked : ∀ r ∈ lvzRows, rowOK r := by decide +kernel

/-- Positive-length intersections of published activity rows with variance bands. -/
def overlapBands (r : LVZRow) := (List.finRange 7).filter fun i =>
  max (1+r.lo) (varianceIntervals i).lo < min (1+r.hi) (varianceIntervals i).hi

theorem lvz_table_checks :
    lvzRows.length = 55 ∧ (lvzRows.map (fun r => (overlapBands r).length)).sum = 56 ∧
    (lvzRows.map (fun r => r.rates.length)).sum = 275 ∧
    ∀ r ∈ lvzRows,
      (∀ i ∈ overlapBands r,
        (min (1+r.hi) (varianceIntervals i).hi-1)*(varianceIntervals i).cap ≤ r.theta) ∧
      ∀ v ∈ r.rates, v.2*(1+r.lo) ≤ r.lo*(1-v.1) := by
  decide +kernel

private theorem piece_real {i : Fin 7} {l u θ : ℚ} (piece : pieceOK i l u θ) {s : ℝ}
    (lo : (l:ℝ) ≤ s) (hi : s ≤ (u:ℝ)) : ∃ A, band (1+s) A ∧ s*A ≤ (θ:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := piece
  have el : ((varianceIntervals i).lo:ℝ) ≤ 1+(l:ℝ) := by exact_mod_cast h₁
  have eu : 1+(u:ℝ) ≤ ((varianceIntervals i).hi:ℝ) := by exact_mod_cast h₂
  have ec : 0 ≤ ((varianceIntervals i).cap:ℝ) := by exact_mod_cast h₃
  have cap : (u:ℝ)*((varianceIntervals i).cap:ℝ) ≤ (θ:ℝ) := by exact_mod_cast h₄
  exact ⟨_,interval_band i (by linarith) (by linarith),(mul_le_mul_of_nonneg_right hi ec).trans cap⟩

private theorem cap_ge_one (s : ℝ) : 1 ≤ publishedVarianceCap s := by
  unfold publishedVarianceCap; split_ifs <;> norm_num

theorem activity_row_moments (P : ℕ[X]) (hp : P ≠ 0) (bands : VarianceBands P) {s : ℝ} {k : ℕ}
    (hs : 1/3 ≤ s) (hs' : s ≤ 7/3) (hk : 4 ≤ k) (tuned : s/(1+s)*mean (1+s) P = k)
    (r : LVZRow) (row : r ∈ lvzRows) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ (r.hi:ℝ)) :
    RowMoments r P s := by
  obtain ⟨rpos,_rl,_rr,sm,smul,lb,rb,_tilts,rates⟩ := checked r row
  have sp : 0 < s := by linarith
  have tp : 0 < 1+s := by linarith
  have nn := mean_nonneg P tp
  obtain ⟨A,ha,cap⟩ : ∃ A, band (1+s) A ∧ s*A ≤ (r.theta:ℝ) := by
    by_cases test : s ≤ (r.pivot:ℝ)
    · exact piece_real lb lo test
    · exact piece_real rb (le_of_not_ge test) hi
  have bound := bands ha
  refine ⟨?_,(mul_le_mul_of_nonneg_left bound sp.le).trans ?_,?_,?_⟩
  · have h₁ : 4 ≤ (r.startMean:ℝ) := by exact_mod_cast sm
    have h₂ : (r.startMean:ℝ)*r.hi ≤ 4*(1+(r.hi:ℝ)) := by exact_mod_cast smul
    have h₃ : (4:ℝ) ≤ k := by exact_mod_cast hk
    have tune : s*mean (1+s) P = (k:ℝ)*(1+s) := by
      rwa [div_mul_eq_mul_div,div_eq_iff tp.ne'] at tuned
    exact (le_of_mul_le_mul_left (a := s) (by
      nlinarith only [tune,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hi),
        mul_le_mul_of_nonneg_right h₃ tp.le]) sp)
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cap nn
  · obtain ⟨A',hb,b⟩ := band_covers (by linarith : 1 ≤ 1+s) (by linarith)
    exact (bands hb).trans
      (mul_le_mul_of_nonneg_right (b.trans (cap_ge_one s)) nn)
  · intro v hv
    obtain ⟨a,b,c⟩ := rates v hv
    have vt : (0:ℝ) ≤ v.1 := by exact_mod_cast a
    have vu : (v.1:ℝ) ≤ 1 := by exact_mod_cast b
    apply (activity_laplace P hp bands sp.le hs' vt vu).trans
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
end ZZCatacondensedUnimod
