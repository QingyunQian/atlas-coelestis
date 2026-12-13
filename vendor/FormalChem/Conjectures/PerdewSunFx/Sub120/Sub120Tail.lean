import Conjectures.PerdewSunFx.Sub120.Sub120Profiles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
namespace PerdewSunFx.Sub120
open Set
noncomputable section

def tailNum (ps : Pairs) : Nat :=
  (ps.map fun z => 2*z.2.2.2.2.natAbs*(635040/z.1)).sum

def tailOK (ps : Pairs) : Bool := ps.all fun z => 635040/z.1*z.1 == 635040

theorem tail_sound {ps : Pairs} (ok : tailOK ps = true) {a b : ℝ} (ha : 0 < a) :
    a * correction ps a b ≤ (tailNum ps : ℝ)/(635040*8589934592) := by
  unfold correction
  suffices h : a*(List.map (fun (l,h,m,n,w) => (w:ℝ)*overlap l h m n a b) ps).sum ≤ (tailNum ps : ℝ)/635040 by
    linarith only [h]
  induction ps with
  | nil => simp [tailNum]
  | cons z ps ih =>
    rcases z with ⟨l,h,m,n,w⟩
    simp only [tailOK,List.all_cons,Bool.and_eq_true,beq_iff_eq] at ok
    have e : ((635040/l:Nat):ℝ)*l = 635040 := by exact_mod_cast ok.1
    have lp : 0 < (l:ℝ) := by
      by_contra! bad
      have : (l:ℝ)=0 := le_antisymm bad (Nat.cast_nonneg l)
      simp [this] at e
    have ab : a*|overlap l h m n a b| ≤ 2/(l:ℝ) := by
      unfold overlap bandOverlap
      split_ifs with lt
      · have A : 0 < max ((l:ℝ)*a) (m*b) := (mul_pos lp ha).trans_le (le_max_left _ _)
        have H := sincPrim_tail_bound (k := 1) zero_lt_one A lt.le
        simp only [one_pow,one_mul] at H
        have H' := H.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos lp ha) (le_max_left _ _))
        apply (le_div_iff₀ lp).2
        have H'' := (le_div_iff₀ (mul_pos lp ha)).1 H'
        simpa only [sinc,one_mul,mul_one,mul_assoc,mul_comm,mul_left_comm] using H''
      · simp only [abs_zero,mul_zero]; positivity
    have wt := (mul_le_mul_of_nonneg_left (le_abs_self ((w:ℝ)*overlap l h m n a b)) ha.le)
    rw [abs_mul] at wt
    have bound := mul_le_mul_of_nonneg_left ab (abs_nonneg (w:ℝ))
    have inv : 2/(l:ℝ) = 2*(↑(635040/l:Nat):ℝ)/635040 := by
      apply (div_eq_iff lp.ne').2
      linarith only [e]
    rw [inv] at bound
    have I := ih ok.2
    simp only [tailNum,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_natAbs,Int.cast_abs] at I ⊢
    linarith only [wt,bound,I]

def tail : ℝ := 112970458669771/56822417326080

def tailCell (i j : Nat) : Bool :=
  0 < i && (131072-(i+j:ℤ))*i*56822417326080 + 112970458669771*131072^2 ≤ 0

theorem tail_cell {i j : Nat} {a b C : ℝ} (ok : tailCell i j = true)
    (ha : (i:ℝ)/131072 ≤ a) (hb : (j:ℝ)/131072 ≤ b) (ht : a*C ≤ tail) :
    1-a-b+C ≤ 0 := by
  simp only [tailCell,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ip : (0:ℝ) < i := by exact_mod_cast ok.1
  have ap : 0 < a := lt_of_lt_of_le (div_pos ip (by norm_num)) ha
  have H := (Int.cast_le (R := ℝ)).2 ok.2
  push_cast at H
  have ratio : tail/((i:ℝ)/131072) ≤ i/131072+(j:ℝ)/131072-1 := by
    apply (div_le_iff₀ (div_pos ip (by norm_num))).2
    dsimp only [tail]
    linarith only [H]
  have d := div_le_div_of_nonneg_left (by norm_num [tail] : 0 ≤ tail) (div_pos ip (by norm_num)) ha
  have c : C ≤ tail/a := (le_div_iff₀ ap).2 (by linarith only [ht])
  linarith only [c,ratio,d,ha,hb]

end
end PerdewSunFx.Sub120
