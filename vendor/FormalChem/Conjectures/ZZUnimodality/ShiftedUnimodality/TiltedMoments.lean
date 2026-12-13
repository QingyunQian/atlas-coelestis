import Conjectures.ZZUnimodality.ShiftedUnimodality.CenteredReserveReduction
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ZZUnimodalityProof
open Polynomial Set
noncomputable section

private theorem Z_deriv (P : ℕ[X]) (t : ℝ) :
    HasDerivAt (fun x => Z x P) (Z t P.derivative) t := by
  simpa only [Z,coe_eval₂RingHom,derivative_map,eval_map] using
    (P.map (Nat.castRingHom ℝ)).hasDerivAt t

theorem mean_deriv (P : ℕ[X]) {t : ℝ} (ht : 0 < t) (hz : Z t P ≠ 0) :
    HasDerivAt (fun x => mean x P) (variance t P/t) t := by
  apply (((hasDerivAt_id t).mul (Z_deriv P.derivative t)).div (Z_deriv P t) hz).congr_deriv
  dsimp; unfold variance second mean first; field_simp

theorem mean_monotone (F : RForest) :
    MonotoneOn (fun t => mean t (forestPoly F)) (Ioi 0) := by
  have der t (ht : t ∈ Ioi (0:ℝ)) := mean_deriv _ ht (forest_partition_pos ht F).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have pos := interior_subset ht
    rw [(der t pos).deriv]
    exact div_nonneg (forest_moment_bounds pos F).2.2 (le_of_lt pos)

theorem band_covers {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 10/3) : ∃ A, band t A ∧ A ≤ 1 := by
  unfold band
  by_cases h₁ : t ≤ 9/5
  · exact ⟨18/25,Or.inl ⟨lo,h₁,rfl⟩,by norm_num⟩
  by_cases h₂ : t ≤ 2
  · exact ⟨3/5,Or.inr (.inl ⟨by linarith,h₂,rfl⟩),by norm_num⟩
  by_cases h₃ : t ≤ 43/20
  · exact ⟨13/25,Or.inr (.inr (.inl ⟨by linarith,h₃,rfl⟩)),by norm_num⟩
  by_cases h₄ : t ≤ 23/10
  · exact ⟨23/50,Or.inr (.inr (.inr (.inl ⟨by linarith,h₄,rfl⟩))),by norm_num⟩
  by_cases h₅ : t ≤ 49/20
  · exact ⟨12/25,Or.inr (.inr (.inr (.inr (.inl ⟨by linarith,h₅,rfl⟩)))),by norm_num⟩
  by_cases h₆ : t ≤ 13/5
  · exact ⟨7/16,Or.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith,h₆,rfl⟩))))),by norm_num⟩
  exact ⟨3/7,Or.inr (.inr (.inr (.inr (.inr (.inr ⟨by linarith,hi,rfl⟩))))),by norm_num⟩

theorem laplace_bound (box : BoxCertificateHolds) (F : RForest) {s τ : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 7/3) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    let P := forestPoly F
    Z (1+s*τ) P / Z (1+s) P ≤ Real.exp (-(s/(1+s))*(1-τ)*mean (1+s) P) := by
  let P := forestPoly F
  let t := 1+s
  let y := 1+s*τ
  let grad (x : ℝ) := Z x P.derivative/Z x P
  have ht : 0 < t := by dsimp [t]; linarith
  have hy : 1 ≤ y := by dsimp [y]; linarith [mul_nonneg hs hτ]
  have yt : y ≤ t := by dsimp [y,t]; linarith [mul_le_mul_of_nonneg_left hτ' hs]
  have tu : t ≤ 10/3 := by dsimp [t]; linarith
  have hpos {x : ℝ} (hx : x ∈ Icc y t) : 0 < x := by linarith [hx.1]
  have grd x (hx : x ∈ Icc y t) : HasDerivAt grad ((variance x P - mean x P)/x^2) x := by
    have zp := (forest_partition_pos (hpos hx) F).ne'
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
      obtain ⟨A,ha,hA⟩ := band_covers (hy.trans hx.1) (hx.2.trans tu)
      have bound := centered_reserve_of_box_certificate box ha F
      have nn := (forest_moment_bounds (hpos hx) F).1
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
      dsimp [P]; nlinarith [mul_le_mul_of_nonneg_right hA nn]
  have logder x (hx : x ∈ Icc y t) : HasDerivAt (fun u => Real.log (Z u P)) (grad x) x :=
    (Z_deriv P x).log (forest_partition_pos (hpos hx) F).ne'
  have left := left_mem_Icc.mpr yt
  have right := right_mem_Icc.mpr yt
  have tangent := (convex_Icc y t).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (logder x hx).continuousAt.continuousWithinAt)
    (fun x hx => (logder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := grad t) (fun x hx => (logder x (interior_subset hx)).deriv ▸
      anti (interior_subset hx) right (interior_subset hx).2) y left t right yt
  have zt := forest_partition_pos ht F
  have zy := forest_partition_pos (hpos left) F
  change Z y P/Z t P ≤ _
  apply (Real.log_le_iff_le_exp (div_pos zy zt)).1
  rw [Real.log_div zy.ne' zt.ne']
  have mu : mean t P = t*grad t := by unfold mean first grad; ring
  change _ ≤ -(s/t)*(1-τ)*mean t P
  rw [mu]
  have eq : -(s/t)*(1-τ)*(t*grad t) = -grad t*(t-y) := by
    field_simp; dsimp [t,y]; ring
  rw [eq]; linarith only [tangent]

def markedMean (F : RForest) (s : ℝ) := s/(1+s)*mean (1+s) (forestPoly F)

theorem tune_mean (F : RForest) {n ν k : ℕ} (ord : forestOrder F=n)
    (lower : (n+3)/7 < k) (upper : (k:ℝ) < (n:ℝ)/3-4*(ν:ℝ)/15)
    (occupation : (n:ℝ)/2-(ν:ℝ)/3 ≤ mean (7/3) (forestPoly F)) :
    ∃ s ∈ Icc (1/3:ℝ) (7/3), markedMean F s = k := by
  have cont : ContinuousOn (markedMean F) (Icc (1/3:ℝ) (7/3)) := by
    intro s hs
    have pos : 0 < 1+s := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    unfold markedMean
    exact (continuousAt_id.div (continuousAt_const.add continuousAt_id) pos.ne').mul
      ((mean_deriv (forestPoly F) pos (forest_partition_pos pos F).ne').continuousAt.comp
        (continuousAt_const.add continuousAt_id))
  apply intermediate_value_Icc (by norm_num) cont
  constructor
  · have lo := (forest_moment_bounds (by norm_num : 0 < (4:ℝ)/3) F).2.1
    have nk : n < 7*k := by omega
    have e : (n:ℝ) < 7*k := by exact_mod_cast nk
    rw [ord] at lo; norm_num at lo
    unfold markedMean; norm_num; linarith
  · have mono := mean_monotone F (a := 7/3) (b := 10/3) (by norm_num) (by norm_num) (by norm_num)
    unfold markedMean; norm_num
    have npos : 0 ≤ (n:ℝ) := by positivity
    have vpos : 0 ≤ (ν:ℝ) := by positivity
    linarith

end
end ZZUnimodalityProof
