import Conjectures.PerdewSunFx.N2Bridge.NewtonShell

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set
open scoped Interval

noncomputable section

private theorem residual_integral (F : ℝ → ℝ) (hi : IntervalIntegrable F volume (-1) 1)
    (hl : ∀ x ∈ Icc (-1:ℝ) (-(1/2)), 0 ≤ F x)
    (hm : ∀ x ∈ Icc (-(1/2):ℝ) (1/2), F x ≤ 0)
    (hr : ∀ x ∈ Icc (1/2:ℝ) 1, 0 ≤ F x) :
    (∫ x in (-1:ℝ)..1, |F x|) = (∫ x in (-1:ℝ)..1, F x) - 2*∫ x in (-(1/2):ℝ)..(1/2), F x := by
  have sub {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable F volume a b :=
    hi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]; exact Icc_subset_Icc ha hb)
  have i₁ := sub (a := -1) (b := -(1/2)) (by norm_num) (by norm_num) (by norm_num)
  have i₂ := sub (a := -(1/2)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have i₃ := sub (a := 1/2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂).abs i₃.abs,
      ← intervalIntegral.integral_add_adjacent_intervals i₁.abs i₂.abs,
      ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
      ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  have pos {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, 0 ≤ F x) :
      (∫ x in a..b, |F x|) = ∫ x in a..b, F x :=
    intervalIntegral.integral_congr fun x hx => abs_of_nonneg (h x (uIcc_of_le hab ▸ hx))
  have mid : (∫ x in (-(1/2):ℝ)..(1/2), |F x|) = ∫ x in (-(1/2):ℝ)..(1/2), -F x :=
    intervalIntegral.integral_congr fun x hx => abs_of_nonpos (hm x (by simpa [uIcc_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)] using hx))
  rw [pos (by norm_num) hl, pos (by norm_num) hr, mid, intervalIntegral.integral_neg]
  ring

/-- An affine correction for the spherical Coulomb kernel. Its absolute
row integral under the uniform cosine law is at most the dipole eigenvalue. -/
theorem shell_affine_residual_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    ∃ a b : ℝ, (1/2) * (∫ z in (-1:ℝ)..1, |(√(1+t^2-2*t*z))⁻¹ - (a+b*z)|) ≤ t/3 := by
  let Q := fun z : ℝ => 1+t^2-2*t*z
  let v := fun z : ℝ => √(Q z)
  let K := fun z : ℝ => (v z)⁻¹
  let A := v (1/2)
  let B := v (-(1/2))
  have qpos {z : ℝ} (hz : z ≤ 1) : 0 < Q z := by
    dsimp [Q]
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht₁), mul_nonneg ht.le (sub_nonneg.mpr hz)]
  have vp {z : ℝ} (hz : z ≤ 1) : 0 < v z := sqrt_pos.2 (qpos hz)
  have vs {z : ℝ} (hz : z ≤ 1) : v z ^ 2 = Q z := sq_sqrt (qpos hz).le
  have mono : Antitone v := fun x y h => sqrt_le_sqrt (by dsimp [Q]; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)])
  have hA : 0 < A := vp (by norm_num)
  have hB : 0 < B := vp (by norm_num)
  let D := A*B*(A+B)
  have hD : 0 < D := by dsimp [D]; positivity
  let a := (A^2+A*B+B^2-(1+t^2))/D
  let b := 2*t/D
  let L := fun z : ℝ => a+b*z
  let F := fun z : ℝ => K z-L z
  refine ⟨a,b,?_⟩
  change (1/2)*(∫ z in (-1:ℝ)..1, |F z|) ≤ t/3
  have factor {z : ℝ} (hz : z ≤ 1) :
      F z = ((v z-A)*(v z-B))*(v z+A+B)/(v z*D) := by
    have h := vs hz
    dsimp [Q] at h
    dsimp [F,K,L,a,b]
    field_simp [hD.ne', (vp hz).ne']
    dsimp [D]
    linear_combination -(v z) * h
  have cK {l u : ℝ} (h : l ≤ u) (hu : u ≤ 1) : ContinuousOn K (uIcc l u) := by
    rw [uIcc_of_le h]
    exact ((show Continuous v by dsimp [v,Q]; fun_prop).continuousOn).inv₀ fun z hz => (vp (hz.2.trans hu)).ne'
  have cL : Continuous L := by dsimp [L]; fun_prop
  have neg {z : ℝ} (hz : z ∈ Icc (-(1/2):ℝ) (1/2)) : F z ≤ 0 := by
    have hz' : z ≤ 1 := by linarith [hz.2]
    rw [factor hz']
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (mono hz.2)) (sub_nonpos.mpr (mono hz.1)))
      (by have := vp hz'; positivity)) (mul_nonneg (vp hz').le hD.le)
  have pos {z : ℝ} (hz : z ≤ 1) (hh : z ≤ -(1/2) ∨ 1/2 ≤ z) : 0 ≤ F z := by
    rw [factor hz]
    apply div_nonneg (mul_nonneg _ (by have := vp hz; positivity)) (mul_nonneg (vp hz).le hD.le)
    rcases hh with h | h
    · exact mul_nonneg (sub_nonneg.mpr (mono (by linarith : z ≤ 1/2))) (sub_nonneg.mpr (mono h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono h)) (sub_nonpos.mpr (mono (by linarith : -(1/2) ≤ z)))
  rw [residual_integral F ((cK (by norm_num) le_rfl).sub cL.continuousOn).intervalIntegrable
    (fun z hz => pos (by linarith [hz.2]) (Or.inl hz.2)) (fun _ h => neg h)
    (fun _ h => pos h.2 (Or.inr h.1))]
  have full : (∫ z in (-1:ℝ)..1, K z) = 2 := by
    have h := (shellAverage_monopole_dipole 1 t ht ht₁).1
    simpa [shellAverage, K, v, Q, one_div] using (show (∫ z in (-1:ℝ)..1, 1 / √(1^2+t^2-2*1*t*z)) = 2 by
      unfold shellAverage at h; linarith)
  have half : (∫ z in (-(1/2):ℝ)..(1/2), K z) = (B-A)/t := by
    let H := fun z => -v z / t
    have der (z : ℝ) (hz : z ∈ uIcc (-(1/2):ℝ) (1/2)) : HasDerivAt H (K z) z := by
      have hz' : z ≤ 1 := by rw [uIcc_of_le (by norm_num)] at hz; linarith [hz.2]
      have dq : HasDerivAt Q (-(2*t)) z := by
        convert (hasDerivAt_const z (1+t^2)).sub ((hasDerivAt_id z).const_mul (2*t)) using 1 <;> first | rfl | ring
      convert ((dq.sqrt (qpos hz').ne').neg.div_const t) using 1
      change (v z)⁻¹ = _
      change (v z)⁻¹ = -(-(2*t)/(2*v z))/t
      field_simp
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt der (cK (by norm_num) (by norm_num)).intervalIntegrable
    dsimp [H] at eq
    rw [eq]; dsimp [A,B]; ring
  have affine (c : ℝ) : (∫ z in -c..c, L z) = 2*c*a := by
    rw [show L = fun z => a+b*z from rfl, intervalIntegral.integral_add (f := fun _ => a) (g := fun z : ℝ => b*z)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; ring
  change (1/2)*((∫ z in (-1:ℝ)..1, K z-L z) - 2*∫ z in (-(1/2):ℝ)..(1/2), K z-L z) ≤ _
  rw [intervalIntegral.integral_sub (cK (by norm_num) le_rfl).intervalIntegrable (cL.intervalIntegrable ..),
    intervalIntegral.integral_sub (cK (by norm_num) (by norm_num)).intervalIntegrable (cL.intervalIntegrable ..),
    full, half, affine 1, affine (1/2)]
  have a2 : A^2 = 1+t^2-t := by dsimp only [A]; rw [vs (by norm_num)]; dsimp [Q]; ring
  have b2 : B^2 = 1+t^2+t := by dsimp only [B]; rw [vs (by norm_num)]; dsimp [Q]; ring
  have prod : (B-A)*(B+A) = 2*t := by nlinarith
  have rat : (B-A)/t = 2/(B+A) := by field_simp; linarith
  rw [rat]
  have sum_le : B+A ≤ 2+t^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg (B-A), sq_nonneg (t^2)]
  have H : (1-t/3)*(B+A) ≤ 2 := calc
    _ ≤ (1-t/3)*(2+t^2) := mul_le_mul_of_nonneg_left sum_le (by linarith)
    _ ≤ 2 := by nlinarith [mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr ht₁.le) (by linarith : 0 ≤ 2-t))]
  have h := (le_div_iff₀ (by positivity : 0 < B+A)).2 H
  linarith

end
end PerdewSunFx.N2
