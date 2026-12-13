import Conjectures.ZZUnimodality.PericondensedPoset.Core

open Polynomial Filter
open scoped Topology
namespace ZZPericondensedPoset
noncomputable section

def pinnedPoly (R : Type*) [CommSemiring R] (n : ℕ) : R[X] := (1+2*X)^2*(1+X)^n
def pinnedZZ (R : Type*) [CommSemiring R] (n : ℕ) : R[X] := (3+2*X)^2*(2+X)^n

theorem pinned_shift (R : Type*) [CommSemiring R] (n : ℕ) :
    (pinnedPoly R n).comp (X+1) = pinnedZZ R n := by
  simp only [pinnedPoly,pinnedZZ,mul_comp,add_comp,one_comp,X_comp,pow_comp,ofNat_comp]
  congr 2 <;> ring

theorem pinned_roots {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ((pinnedPoly ℂ n).IsRoot z ↔ z = -(1/2) ∨ z = -1) ∧
    ((pinnedZZ ℂ n).IsRoot z ↔ z = -(3/2) ∨ z = -2) := by
  simp only [IsRoot,pinnedPoly,pinnedZZ,eval_mul,eval_add,eval_X,eval_pow,eval_one,eval_ofNat,
    mul_eq_zero,pow_eq_zero_iff hn,pow_eq_zero_iff (by decide : 2 ≠ 0)]
  constructor <;> constructor <;> rintro (h|h) <;> first | left; linear_combination h / 2 | right; linear_combination h | left; linear_combination 2*h

def meanAtOne (p : ℝ[X]) : ℝ := p.derivative.eval 1 / p.eval 1
def varianceAtOne (p : ℝ[X]) : ℝ :=
  p.derivative.derivative.eval 1 / p.eval 1 + meanAtOne p - (meanAtOne p)^2

private theorem moments_mul (p q : ℝ[X]) (hp : p.eval 1 ≠ 0) (hq : q.eval 1 ≠ 0) :
    meanAtOne (p*q) = meanAtOne p + meanAtOne q ∧
    varianceAtOne (p*q) = varianceAtOne p + varianceAtOne q := by
  simp only [varianceAtOne,meanAtOne,derivative_mul,derivative_add,eval_add,eval_mul]
  constructor <;> field_simp ; ring

theorem pinned_moments (n : ℕ) :
    meanAtOne (pinnedPoly ℝ n) = 4/3 + n/2 ∧
    varianceAtOne (pinnedPoly ℝ n) = 4/9 + n/4 := by
  induction n with
  | zero =>
    norm_num [pinnedPoly,meanAtOne,varianceAtOne,derivative_pow,derivative_mul,derivative_add]
  | succ n ih =>
    have he : pinnedPoly ℝ (n+1) = pinnedPoly ℝ n * (1+X) := by simp [pinnedPoly,pow_succ,mul_assoc]
    have hp : (pinnedPoly ℝ n).eval 1 ≠ 0 := by simp [pinnedPoly]; positivity
    obtain ⟨hm,hv⟩ := moments_mul (pinnedPoly ℝ n) (1+X) hp (by norm_num)
    rw [he,hm,hv,ih.1,ih.2]
    constructor <;> norm_num [meanAtOne,varianceAtOne] <;> ring

def pinnedRatio (n : ℕ) := varianceAtOne (pinnedPoly ℝ n) / meanAtOne (pinnedPoly ℝ n)

theorem pinned_ratio_eq (n : ℕ) : pinnedRatio n = (9*n+16)/(18*n+48) ∧
    pinnedRatio n = 1/2 - 8/(18*n+48) := by
  have h := pinned_moments n
  rw [pinnedRatio,h.1,h.2]
  constructor <;> field_simp <;> ring

theorem pinned_ratio_strictMono : StrictMono pinnedRatio := by
  intro n m h
  rw [(pinned_ratio_eq _).2,(pinned_ratio_eq _).2]
  have hn : (n : ℝ) < m := by exact_mod_cast h
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)) _

theorem pinned_ratio_tendsto : Tendsto pinnedRatio atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => 18*(n : ℝ)+48) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 18)).atTop_add (tendsto_const_nhds (x := (48 : ℝ)))
  have hz := (tendsto_const_nhds (x := (8 : ℝ))).div_atTop ht
  simpa only [← (pinned_ratio_eq _).2,sub_zero] using
    (tendsto_const_nhds (x := (1/2 : ℝ))).sub hz

theorem pinned_ratio_247 : pinnedRatio 247 = 2239/4494 := by rw [(pinned_ratio_eq _).1]; norm_num

end
end ZZPericondensedPoset
