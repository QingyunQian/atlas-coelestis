import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ChemPaperLib.Kinetics.Network

noncomputable section

open scoped BigOperators
open Set

namespace Papers.DeficiencyTheory.Birch

open ChemPaperLib.Kinetics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The annihilator for the ordinary coordinate pairing. -/
def perp (S : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {u | ∀ s ∈ S, (∑ i, s i * u i) = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    intro s hs
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      hu s hs, hv s hs, add_zero]
  smul_mem' r u hu := by
    intro s hs
    change (∑ i, s i * (r * u i)) = 0
    calc
      _ = ∑ i, r * (s i * u i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = r * (∑ i, s i * u i) := (Finset.mul_sum ..).symm
      _ = 0 := by rw [hu s hs, mul_zero]

/-- Algebraic double-annihilator implication, in the original Pi space. -/
private theorem mem_of_perp
    (S : Submodule ℝ (ι → ℝ)) (x : ι → ℝ)
    (h : ∀ v ∈ perp S, (∑ i, x i * v i) = 0) : x ∈ S := by
  classical
  by_contra hx
  obtain ⟨f, hfx, hS⟩ := Submodule.exists_le_ker_of_notMem hx
  let v : ι → ℝ := fun i => f (fun j => if i = j then 1 else 0)
  have repr (y : ι → ℝ) : f y = ∑ i, y i * v i := by
    simpa only [v, smul_eq_mul] using f.pi_apply_eq_sum_univ y
  have hv : v ∈ perp S := by
    intro s hs
    rw [← repr]
    exact hS hs
  exact hfx ((repr x).trans (h v hv))

private def energy (a c u : ι → ℝ) : ℝ :=
  ∑ i, (a i * Real.exp (u i) - c i * u i)

private def intercept (a p : ℝ) : ℝ :=
  p * (1 - Real.log (p / a))

/-- A global affine minorant with any prescribed positive slope. -/
private theorem tangent {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (t : ℝ) :
    p * t + intercept a p ≤ a * Real.exp t := by
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (t - Real.log (p / a))) hp.le
  have he : p * Real.exp (t - Real.log (p / a)) = a * Real.exp t := by
    rw [Real.exp_sub, Real.exp_log (div_pos hp ha)]
    field_simp [ha.ne', hp.ne']
  rw [he] at h
  dsimp [intercept]
  linarith

omit [DecidableEq ι] in
/-- An explicit coordinate box containing the sublevel through zero. -/
private theorem sublevel_box (a c : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ∃ lo hi : ι → ℝ, ∀ u, energy a c u ≤ energy a c 0 →
      u ∈ Icc lo hi := by
  let b : ι → ℝ := fun i => intercept (a i) (c i)
  let d : ι → ℝ := fun i => intercept (a i) (c i + 1)
  let M : ι → ℝ := fun i => energy a c 0 - (∑ j, b j) + b i
  refine ⟨fun i => -M i / c i, fun i => M i - d i, ?_⟩
  intro u hu
  let f : ι → ℝ := fun i => a i * Real.exp (u i) - c i * u i
  have hb (i : ι) : 0 ≤ f i - b i := by
    have h := tangent (ha i) (hc i) (u i)
    dsimp [f, b]
    linarith
  have hM (i : ι) : f i ≤ M i := by
    have h := Finset.single_le_sum
      (s := Finset.univ) (f := fun j => f j - b j)
      (fun j _ => hb j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at h
    change (∑ j, f j) ≤ energy a c 0 at hu
    dsimp only [M]
    linarith
  constructor
  · intro i
    apply (div_le_iff₀ (hc i)).2
    have h := hM i
    dsimp [f] at h
    nlinarith [mul_nonneg (ha i).le (Real.exp_pos (u i)).le]
  · intro i
    have h := hM i
    have ht := tangent (ha i) (show 0 < c i + 1 by linarith [hc i]) (u i)
    dsimp [f] at h
    change u i ≤ M i - intercept (a i) (c i + 1)
    linarith

omit [DecidableEq ι] in
private theorem minimum (T : Submodule ℝ (ι → ℝ)) (a c : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ∃ u ∈ T, ∀ v ∈ T, energy a c u ≤ energy a c v := by
  obtain ⟨lo, hi, hbox⟩ := sublevel_box a c ha hc
  let K : Set (ι → ℝ) := Icc lo hi ∩ (T : Set (ι → ℝ))
  have hK : IsCompact K :=
    isCompact_Icc.inter_right T.isClosed_of_finiteDimensional
  have h0 : (0 : ι → ℝ) ∈ K := ⟨hbox 0 le_rfl, T.zero_mem⟩
  have hcont : Continuous (energy a c) := by
    unfold energy
    fun_prop
  obtain ⟨u, hu, hm⟩ := hK.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  have hmin := isMinOn_iff.mp hm
  refine ⟨u, hu.2, ?_⟩
  intro v hv
  by_cases h : energy a c v ≤ energy a c 0
  · exact hmin v ⟨hbox v h, hv⟩
  · exact (hmin 0 h0).trans (le_of_not_ge h)

omit [DecidableEq ι] in
/-- First variation along the line `u + t • v`. -/
private theorem variation (a c u v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => energy a c (u + t • v))
      (∑ i, (a i * Real.exp (u i) - c i) * v i) 0 := by
  change HasDerivAt
    (fun t : ℝ => ∑ i, (a i * Real.exp (u i + t * v i) -
      c i * (u i + t * v i))) _ 0
  apply HasDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun t : ℝ => u i + t * v i) (v i) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (u i))
  apply ((h.exp.const_mul (a i)).sub (h.const_mul (c i))).congr_deriv
  simp only [zero_mul, add_zero]
  ring

private theorem exists_solution (S : Submodule ℝ (ι → ℝ)) (a c : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ∃ u ∈ perp S, (fun i => a i * Real.exp (u i) - c i) ∈ S := by
  obtain ⟨u, hu, hm⟩ := minimum (perp S) a c ha hc
  refine ⟨u, hu, mem_of_perp S _ ?_⟩
  intro v hv
  have hloc : IsLocalMin (fun t : ℝ => energy a c (u + t • v)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using hm (u + t • v) ((perp S).add_mem hu ((perp S).smul_mem t hv))
  exact hloc.hasDerivAt_eq_zero (variation a c u v)

private theorem strict_term {a x y : ℝ} (ha : 0 < a) (h : x ≠ y) :
    0 < (a * Real.exp x - a * Real.exp y) * (x - y) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) ha))
      (sub_neg.mpr h)
  · exact mul_pos
      (sub_pos.mpr (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) ha))
      (sub_pos.mpr h)

theorem existsUnique_mu (S : Submodule ℝ (ι → ℝ)) (a c : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ∃! u : ι → ℝ, u ∈ perp S ∧
      (fun i => a i * Real.exp (u i) - c i) ∈ S := by
  obtain ⟨u, hu, hx⟩ := exists_solution S a c ha hc
  refine ⟨u, ⟨hu, hx⟩, ?_⟩
  rintro v ⟨hv, hy⟩
  have hd : v - u ∈ perp S := (perp S).sub_mem hv hu
  let q : ι → ℝ := fun i =>
    (a i * Real.exp (v i) - a i * Real.exp (u i)) * (v i - u i)
  have hs : (∑ i, q i) = 0 := by
    have h := hd _ (S.sub_mem hy hx)
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right, q] using h
  have hq (i : ι) : 0 ≤ q i := by
    by_cases he : v i = u i
    · simp [q, he]
    · exact (strict_term (ha i) he).le
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun i _ => hq i)).mp hs
  funext i
  by_contra he
  exact (strict_term (ha i) he).ne' (hz i (Finset.mem_univ i))

/-- Positive intersection point in the affine class, with logarithmic
displacement orthogonal to `S`. -/
theorem existsUnique_point (S : Submodule ℝ (ι → ℝ)) (a c : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ∃! x : ι → ℝ, IsPos x ∧ (x - c) ∈ S ∧
      (fun i => Real.log (x i / a i)) ∈ perp S := by
  obtain ⟨u, ⟨hu, hm⟩, huniq⟩ := existsUnique_mu S a c ha hc
  let x : ι → ℝ := fun i => a i * Real.exp (u i)
  have hlog : (fun i => Real.log (x i / a i)) = u := by
    funext i
    have hdiv : x i / a i = Real.exp (u i) := by
      dsimp [x]
      field_simp [(ha i).ne']
    rw [hdiv, Real.log_exp]
  refine ⟨x, ⟨fun i => mul_pos (ha i) (Real.exp_pos _), hm, hlog ▸ hu⟩, ?_⟩
  rintro y ⟨hy, hys, hyo⟩
  let v : ι → ℝ := fun i => Real.log (y i / a i)
  have hback (i : ι) : a i * Real.exp (v i) = y i := by
    dsimp [v]
    rw [Real.exp_log (div_pos (hy i) (ha i))]
    field_simp [(ha i).ne']
  have hv : v = u := huniq v ⟨hyo, by
    change (fun i => y i - c i) ∈ S at hys
    simpa only [hback] using hys⟩
  funext i
  calc
    y i = a i * Real.exp (v i) := (hback i).symm
    _ = x i := by rw [hv]

end Papers.DeficiencyTheory.Birch

end
