import Conjectures.ZZUnimodality.Catacondensed.Box

namespace ZZCatacondensedUnimod
namespace RankBox

private theorem quadratic_upper (b : RankBox) {i : ℕ} {μ : ℝ}
    (hm : (b.muLo : ℝ) ≤ μ) (hM : μ ≤ b.muHi) (he : 0 ≤ b.e) (hA : 0 ≤ b.A) :
    (b.d : ℝ)*(i-μ) + b.e*(b.A*μ-(i-μ)^2) ≤ (b.upper i : ℝ) := by
  unfold upper
  push_cast
  have hd : (b.d : ℝ)*(i-μ) ≤ max (b.d*(i-(b.muLo:ℝ))) (b.d*(i-(b.muHi:ℝ))) := by
    rcases le_total (0:ℝ) b.d with h | h
    · exact (mul_le_mul_of_nonneg_left (by linarith) h).trans (le_max_left ..)
    · exact (mul_le_mul_of_nonpos_left (by linarith) h).trans (le_max_right ..)
  have hdist : max 0 (max ((b.muLo:ℝ)-i) (i-(b.muHi:ℝ))) ≤ |(i:ℝ)-μ| := by
    apply max_le (abs_nonneg _)
    exact max_le (by linarith [neg_le_abs ((i:ℝ)-μ)]) (by linarith [le_abs_self ((i:ℝ)-μ)])
  have sq := pow_le_pow_left₀ (le_max_left 0 _) hdist 2
  rw [sq_abs] at sq
  apply add_le_add hd
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast he)
  exact sub_le_sub (mul_le_mul_of_nonneg_left hM (by exact_mod_cast hA)) sq

private theorem normalized_choose_step {l : ℚ} {i r : ℕ} (hl : 0 < l) (hr : r ≤ i)
    (ratio : (i+1 : ℚ) ≤ l*(i+1-r)) :
    ((i+1).choose r : ℚ) / l^(i+1) ≤ (i.choose r : ℚ) / l^i := by
  have eq := Nat.choose_mul_succ_eq i r
  have castEq : (i.choose r : ℚ)*(i+1) = ((i+1).choose r : ℚ)*(i+1-r) := by
    have eq' := congrArg (fun n : ℕ => (n : ℚ)) eq
    push_cast [Nat.cast_sub (by omega : r ≤ i+1)] at eq'
    exact eq'
  have pos : (0:ℚ) < i+1-r := by
    apply sub_pos.mpr
    exact_mod_cast (show r < i+1 by omega)
  rw [pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hl _) hl) (pow_pos hl _)]
  have step : ((i+1).choose r : ℚ) ≤ i.choose r * l := by
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [← castEq]
    nlinarith only [mul_le_mul_of_nonneg_left ratio (by positivity : (0:ℚ) ≤ i.choose r)]
  convert mul_le_mul_of_nonneg_right step (pow_nonneg hl.le i) using 1; ring

theorem pointwise (b : RankBox) (hv : b.Valid) {t : ℝ} (lo : (b.lo : ℝ) ≤ t)
    (hi : t ≤ b.hi) (i : ℕ) :
    let μ := b.k*t/(t-1)
    (b.numerator i : ℝ)/t^i >
      (b.d : ℝ)*(i-μ) + b.e*(b.A*μ-(i-μ)^2) := by
  rcases hv with ⟨hl,_,hA,he,hw,hw',hk,hcut,hd,hr,htail,hfinite⟩
  let μ := b.k*t/(t-1)
  change _ > b.d*(i-μ) + b.e*(b.A*μ-(i-μ)^2)
  have hl' : (1:ℝ) < b.lo := by exact_mod_cast hl
  have tp : 0 < t-1 := by linarith
  have lp : 0 < (b.lo:ℝ)-1 := by linarith
  have hp : 0 < (b.hi:ℝ)-1 := by linarith
  have hm : (b.muLo : ℝ) ≤ μ := by
    unfold muLo μ
    push_cast
    rw [div_le_div_iff₀ hp tp]
    nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ b.k)]
  have hM : μ ≤ b.muHi := by
    unfold muHi μ
    push_cast
    rw [div_le_div_iff₀ tp lp]
    nlinarith only [mul_le_mul_of_nonneg_left lo (by positivity : (0:ℝ) ≤ b.k)]
  have tl : 0 < t := by linarith
  have lpos : (0:ℝ) < b.lo := by linarith
  by_cases hc : i < b.cut
  · apply (quadratic_upper b hm hM he hA).trans_lt
    apply lt_of_lt_of_le (by exact_mod_cast hfinite ⟨i,hc⟩ : (b.upper i : ℝ) < b.lower i)
    unfold lower
    split
    next hn =>
      push_cast
      exact div_le_div_of_nonneg_left (by exact_mod_cast hn) (pow_pos tl _) (pow_le_pow_left₀ tl.le hi _)
    next hn =>
      push_cast
      rw [div_le_div_iff₀ (pow_pos lpos _) (pow_pos tl _)]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ lpos.le lo _) (by exact_mod_cast (le_of_not_ge hn))
  · have ci : b.cut ≤ i := by omega
    have cR : (b.cut:ℝ) ≤ i := by exact_mod_cast ci
    have cb : (b.muHi:ℝ) ≤ b.cut := by exact_mod_cast hcut
    have db : (b.d:ℝ) ≤ 2*b.e*(b.cut-(b.muHi:ℝ)) := by exact_mod_cast hd
    have eR : (0:ℝ) ≤ b.e := by exact_mod_cast he
    have dμ : (b.d:ℝ) ≤ b.e*((i:ℝ)+b.cut-2*μ) := by
      nlinarith only [db, mul_nonneg eR (sub_nonneg.mpr hM),mul_nonneg eR (sub_nonneg.mpr cR)]
    have qu := quadratic_upper (i := b.cut) b hm hM he hA
    have qi : (b.d:ℝ)*(i-μ)+b.e*(b.A*μ-(i-μ)^2) ≤ (b.upper b.cut : ℝ) := by
      nlinarith only [qu, mul_nonneg (sub_nonneg.mpr dμ) (sub_nonneg.mpr cR)]
    apply qi.trans_lt
    apply lt_of_lt_of_le (by exact_mod_cast htail : (b.upper b.cut : ℝ) < b.tailLower b.cut)
    have norm (r : ℕ) (hkr : r ≤ b.k+1) :
        (i.choose r : ℚ)/b.lo^i ≤ (b.cut.choose r : ℚ)/b.lo^b.cut := by
      clear hc cR dμ qi
      induction i, ci using Nat.le_induction with
      | base => rfl
      | succ j cj ih =>
        apply le_trans (normalized_choose_step (by linarith) (by omega) ?_) ih
        have jr : (b.cut:ℚ) ≤ j := by exact_mod_cast cj
        have kr : (r:ℚ) ≤ b.k+1 := by exact_mod_cast hkr
        nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr jr),
          mul_nonneg (by linarith : 0 ≤ b.lo) (sub_nonneg.mpr kr)]
    have tail : b.tailLower b.cut ≤ b.tailLower i := by
      unfold tailLower
      simp only [neg_div, add_div]
      linarith only [norm (b.k-1) (by omega),norm (b.k+1) le_rfl]
    apply (by exact_mod_cast tail : (b.tailLower b.cut : ℝ) ≤ b.tailLower i).trans
    unfold tailLower numerator
    push_cast
    have w0 : (0:ℝ) ≤ b.w := by exact_mod_cast hw
    have w1 : (b.w:ℝ) ≤ 1 := by exact_mod_cast hw'
    apply le_trans _ (div_le_div_of_nonneg_right (b := (i.choose b.k:ℝ) - b.w*i.choose (b.k-1) -
        (1-(b.w:ℝ))*i.choose (b.k+1)) (a := -((i.choose (b.k-1):ℝ)+i.choose (b.k+1))) ?_ (pow_nonneg tl.le i))
    · rw [div_le_div_iff₀ (pow_pos lpos _) (pow_pos tl _)]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ lpos.le lo _) (neg_nonpos.mpr (by positivity))
    · nlinarith only [show (0:ℝ) ≤ i.choose b.k by positivity,
        mul_nonneg (sub_nonneg.mpr w1) (by positivity : (0:ℝ) ≤ i.choose (b.k-1)),
        mul_nonneg w0 (by positivity : (0:ℝ) ≤ i.choose (b.k+1))]

end RankBox
end ZZCatacondensedUnimod
