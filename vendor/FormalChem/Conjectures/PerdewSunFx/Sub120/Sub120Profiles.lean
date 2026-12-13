import Conjectures.PerdewSunFx.Core.BoxWindows

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open MeasureTheory Set
open scoped Interval
noncomputable section

abbrev Bands := List (Nat × Nat × Int)
structure Channel where
  amp : Nat
  bs : Bands
deriving Inhabited
abbrev Pairs := List (Nat × Nat × Nat × Nat × Int)

def pairs (cs : List Channel) : Pairs := cs.flatMap fun c =>
  c.bs.flatMap fun z => c.bs.map fun w =>
    (z.1,z.2.1,w.1,w.2.1,(c.amp : ℤ)*z.2.2*w.2.2)

def channelsOK (cs : List Channel) : Bool :=
  cs.all fun c => c.bs.all fun (l,h,_) => 3 ≤ l && l ≤ h && h ≤ 100

def win (c : Channel) : ℝ → ℝ := stepProfile (Finset.univ : Finset (Fin c.bs.length))
  (fun i => 1/(c.bs[i].2.1:ℝ)) (fun i => 1/(c.bs[i].1:ℝ)) (fun i => c.bs[i].2.2)

def winB (c : Channel) : ℝ := ∑ i : Fin c.bs.length, |(c.bs[i].2.2:ℝ)|

theorem win_meas (c : Channel) : Measurable (win c) := by
  unfold win stepProfile
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.mul (measurable_const.indicator measurableSet_Icc)

theorem win_bdd (c : Channel) (u : ℝ) : |win c u| ≤ winB c := by
  unfold win stepProfile winB
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases ht : u ∈ Icc (1/(c.bs[i].2.1:ℝ)) (1/(c.bs[i].1:ℝ))
  · rw [band,indicator_of_mem ht,mul_one]
  · rw [band,indicator_of_notMem ht,mul_zero,abs_zero]; exact abs_nonneg _

theorem band_props {cs : List Channel} (ok : channelsOK cs = true) {c : Channel} (hc : c ∈ cs)
    {z : Nat × Nat × Int} (hz : z ∈ c.bs) : 3 ≤ z.1 ∧ z.1 ≤ z.2.1 ∧ z.2.1 ≤ 100 := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp ok c hc) z hz
  simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using H

theorem win_supp {cs : List Channel} (ok : channelsOK cs = true) {c : Channel} (hc : c ∈ cs)
    (u : ℝ) (hn : u ∉ Icc (1/100) 1) : win c u = 0 := by
  unfold win stepProfile
  apply Finset.sum_eq_zero
  intro i _
  have H := band_props ok hc (List.getElem_mem (l := c.bs) (n := i.val) i.isLt)
  have h1 : (3:ℝ) ≤ c.bs[i].1 := by exact_mod_cast H.1
  have h2 : (c.bs[i].1:ℝ) ≤ c.bs[i].2.1 := by exact_mod_cast H.2.1
  have h3 : (c.bs[i].2.1:ℝ) ≤ 100 := by exact_mod_cast H.2.2
  have h : u ∉ Icc (1/(c.bs[i].2.1:ℝ)) (1/(c.bs[i].1:ℝ)) := fun hu =>
    hn ⟨(div_le_div_of_nonneg_left (by norm_num) (by linarith) h3).trans hu.1,
      hu.2.trans ((div_le_one (by linarith)).2 (by linarith))⟩
  rw [band,indicator_of_notMem h,mul_zero]

abbrev si := Certificate.si
def overlap (l h m n : Nat) (a b : ℝ) : ℝ :=
  bandOverlap 1 (max (l*a) (m*b)) (min (h*a) (n*b))

def correction (ps : Pairs) (a b : ℝ) : ℝ :=
  (ps.map fun (l,h,m,n,w) => (w:ℝ)*overlap l h m n a b).sum / 8589934592

private theorem sum_indices {α : Type} (xs : List α) (f : α → ℝ) :
    (∑ i : Fin xs.length, f xs[i]) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

private theorem sum_flat {α : Type} (xs : List α) (f : α → List ℝ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs <;> simp [*]

theorem profile_sum {cs : List Channel} (ok : channelsOK cs = true) {a b : ℝ} (ha : 0 ≤ a) :
    (∑ i : Fin cs.length, ((cs[i].amp:ℝ) * profileDelta (win cs[i]) 1 a b / 8589934592)) =
      correction (pairs cs) a b := by
  have one (c : Channel) (hc : c ∈ cs) :
      profileDelta (win c) 1 a b =
        (c.bs.map fun z => (c.bs.map fun t =>
          ((z.2.2:ℝ)*t.2.2)*overlap z.1 z.2.1 t.1 t.2.1 a b).sum).sum := by
    have pos (i : Fin c.bs.length) : 0 < (c.bs[i].1:ℝ) ∧ 0 < (c.bs[i].2.1:ℝ) := by
      have H := band_props ok hc (List.getElem_mem (l := c.bs) (n := i.val) i.isLt)
      exact ⟨by exact_mod_cast (lt_of_lt_of_le (by decide : 0<3) H.1),by exact_mod_cast (lt_of_lt_of_le (by decide : 0<3) (H.1.trans H.2.1))⟩
    rw [profileDelta,win,stepProfile_integral _ _ _ _ (fun i _ => div_pos (by norm_num) (pos i).2)
      (fun i _ => div_pos (by norm_num) (pos i).1) ha]
    simp only [one_div,div_inv_eq_mul]
    rw [← sum_indices]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sum_indices]
    apply Finset.sum_congr rfl
    intro j _
    simp only [overlap,mul_comm a,mul_comm b]
  unfold correction pairs
  rw [← Finset.sum_div]
  congr 1
  simp only [List.map_flatMap,sum_flat,List.map_map, Function.comp_def,Int.cast_mul,Int.cast_natCast]
  rw [← sum_indices]
  apply Finset.sum_congr rfl
  intro i _
  rw [one cs[i] (List.getElem_mem i.isLt)]
  simp only [mul_assoc,List.sum_map_mul_left]

end
end PerdewSunFx.Sub120
