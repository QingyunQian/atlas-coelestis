import Conjectures.PerdewSunFx.Core.ScaleLocalizedBochner

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open MeasureTheory Set
noncomputable section

abbrev G : Nat := 131072
abbrev U : Nat := 1000000000
abbrev D : Nat := 8589934592
def coord (i : ℕ) : ℝ := i / G
def mix (t x y : ℝ) := (1-t)*x+t*y
def frac (i h : ℕ) (x : ℝ) := (G*x-i)/h

theorem frac_mem {i h : ℕ} {x : ℝ} (hx : x ∈ Ico (coord i) (coord (i+h))) :
    frac i h x ∈ Icc 0 1 := by
  have hp : 0 < h := by by_contra! hc; have := Nat.eq_zero_of_le_zero hc; simp_all
  have hh : (0:ℝ) < h := by exact_mod_cast hp
  simp only [mem_Ico,coord,Nat.cast_add,Nat.cast_ofNat] at hx
  unfold frac
  norm_num only [Nat.cast_ofNat]
  exact ⟨div_nonneg (by linarith only [hx.1]) hh.le,(div_le_one hh).2 (by linarith only [hx.2])⟩

theorem mix_coord {i h : ℕ} {x : ℝ} (hx : x ∈ Ico (coord i) (coord (i+h))) :
    mix (frac i h x) (coord i) (coord (i+h)) = x := by
  have hp : 0 < h := by by_contra! hc; have := Nat.eq_zero_of_le_zero hc; simp_all
  simp only [mix,frac,coord,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

inductive Knots where
  | tip
  | cut (k v : Nat) (l r : Knots)
deriving Inhabited

def Knots.valid (i j : Nat) : Knots → Bool
  | .tip => i < j
  | .cut k _ l r => l.valid i k && r.valid k j

def Knots.moment (i p j q : Nat) : Knots → Nat
  | .tip => (j-i)*((2*i+j)*p+(i+2*j)*q)
  | .cut k v l r => l.moment i p k v + r.moment k v j q

def Knots.rad (i p j q : Nat) : Knots → ℝ → ℝ
  | .tip, x => x^6*(Ico (coord i) (coord j)).indicator
      (binAffine (coord i) (coord j) (p/1000000) (q/1000000)) x
  | .cut k v l r, x => l.rad i p k v x + r.rad k v j q x

theorem Knots.rad_meas (i p j q : Nat) (ks : Knots) : Measurable (ks.rad i p j q) := by
  induction ks generalizing i p j q with
  | tip =>
    have hm : Measurable (binAffine (coord i) (coord j) (p/1000000) (q/1000000)) := by
      unfold binAffine
      fun_prop
    exact (measurable_id.pow_const (6 : ℕ)).mul
      (hm.indicator (measurableSet_Ico (a := coord i) (b := coord j)))
  | cut k v l r il ir => exact (il ..).add (ir ..)

theorem Knots.rad_nonneg (i p j q : Nat) (ks : Knots) (x : ℝ) : 0 ≤ ks.rad i p j q x := by
  induction ks generalizing i p j q with
  | tip =>
    apply mul_nonneg (by positivity) (indicator_nonneg _ _)
    intro y hy
    unfold binAffine
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2.le) (by positivity))
      (mul_nonneg (sub_nonneg.mpr hy.1) (by positivity))) (sub_nonneg.mpr (hy.1.trans hy.2.le))
  | cut k v l r il ir => exact add_nonneg (il ..) (ir ..)

theorem Knots.rad_moment (i p j q : Nat) (ks : Knots) (ok : ks.valid i j = true) :
    Integrable (fun z : Point3 => ks.rad i p j q ‖z‖ / ‖z‖^7) ∧
    (∫ z : Point3, ks.rad i p j q ‖z‖ / ‖z‖^7) =
      4 * Real.pi * ((ks.moment i p j q : ℝ)/(6*G^2*1000000)) := by
  induction ks generalizing i p j q with
  | tip =>
    have hij : i < j := of_decide_eq_true ok
    have hl : coord i < coord j := by unfold coord; gcongr
    have H := radial_integral_piecewise_affine ({()} : Finset Unit)
      (fun _ => coord i) (fun _ => coord j) (fun _ => (p:ℝ)/1000000) (fun _ => (q:ℝ)/1000000)
      (fun _ _ => by unfold coord; positivity) (fun _ _ => hl)
    simp only [Finset.sum_singleton] at H
    refine ⟨H.1,H.2.trans ?_⟩
    simp only [Knots.moment,coord,Nat.cast_mul,Nat.cast_sub hij.le,Nat.cast_add,Nat.cast_ofNat]
    ring
  | cut k v l r il ir =>
    simp only [Knots.valid,Bool.and_eq_true] at ok
    obtain ⟨a,b⟩ := ok
    obtain ⟨al,bl⟩ := il i p k v a
    obtain ⟨ar,br⟩ := ir k v j q b
    simp only [Knots.rad, add_div, Knots.moment,Nat.cast_add]
    exact ⟨al.add ar,by rw [integral_add al ar,bl,br]; ring⟩

def endOK (a p b q i h u v z : Nat) : Bool :=
  (((i:ℤ)+h-z)*u+((z:ℤ)-i)*v)*((b:ℤ)-a) ≤
    (1000:ℤ)*h*(((b:ℤ)-z)*p+((z:ℤ)-a)*q)

def Knots.minor (a p b q i h u v : Nat) : Knots → Bool
  | .tip => endOK a p b q i h u v (max i a) && endOK a p b q i h u v (min (i+h) b)
  | .cut k w l r => (k ≤ i || l.minor a p k w i h u v) &&
                       (i+h ≤ k || r.minor k w b q i h u v)

theorem Knots.minor_sound (ks : Knots) {a p b q i h u v : Nat} {x : ℝ}
    (hx : x ∈ Ico (coord i) (coord (i+h))) (hz : x ∈ Ico (coord a) (coord b))
    (ok : ks.minor a p b q i h u v = true) :
    x^6 * (mix (frac i h x) u v / U) ≤ ks.rad a p b q x := by
  induction ks generalizing a p b q with
  | tip =>
    rw [Knots.rad,indicator_of_mem hz]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ij : (0:ℝ) < h := by
      have hh := hx.1.trans_lt hx.2
      simp only [coord,Nat.cast_add,Nat.cast_ofNat] at hh
      linarith
    have ab : (a:ℝ) < b := by have hh := hz.1.trans_lt hz.2; unfold coord at hh; norm_num at hh; linarith
    let lo := max i a
    let hi := min (i+h) b
    have L : (lo:ℝ) ≤ G*x := by
      simp only [lo,Nat.cast_max,max_le_iff]
      simp only [coord,Nat.cast_ofNat] at hx hz
      constructor <;> norm_num <;> linarith only [hx.1,hz.1]
    have H : G*x < (hi:ℝ) := by
      simp only [hi,Nat.cast_min,Nat.cast_add,lt_min_iff]
      simp only [coord,Nat.cast_add,Nat.cast_ofNat] at hx hz
      constructor <;> norm_num <;> linarith only [hx.2,hz.2]
    let E (z : ℝ) := 1000*h*((b-z)*p+(z-a)*q) -
      ((i+h-z)*u+(z-i)*v)*(b-a:ℝ)
    have End (z : Nat) (hz' : endOK a p b q i h u v z = true) : 0 ≤ E z := by
      dsimp only [E]
      apply sub_nonneg.mpr
      exact_mod_cast (of_decide_eq_true hz' : _ ≤ (_:ℤ))
    simp only [Knots.minor,Bool.and_eq_true] at ok
    obtain ⟨ha,hb⟩ := ok
    have a0 := End lo ha
    have b0 := End hi hb
    have Hm : 0 ≤ E (G*x) := by
      have hpos := L.trans_lt H
      apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hpos)
      have := add_nonneg (mul_nonneg a0 (sub_nonneg.mpr H.le)) (mul_nonneg b0 (sub_nonneg.mpr L))
      dsimp only [E] at *
      linarith only [this]
    dsimp only [E] at Hm
    simp only [mix,frac,binAffine,coord,Nat.cast_ofNat]
    have hd : (0:ℝ) < b/131072-a/131072 := by linarith
    apply (le_div_iff₀ hd).2
    field_simp
    norm_num at Hm
    linarith only [Hm]
  | cut k w l r il ir =>
    simp only [Knots.minor,Bool.and_eq_true] at ok
    obtain ⟨hl,hr⟩ := ok
    by_cases cut : x < coord k
    · have kn : ¬ k ≤ i := fun e => (hx.1.trans_lt cut).not_ge (by unfold coord; gcongr)
      exact (il ⟨hz.1,cut⟩ (by simpa [kn] using hl)).trans
        (le_add_of_nonneg_right (Knots.rad_nonneg ..))
    · have kn : ¬ i+h ≤ k := fun e => cut (hx.2.trans_le (by unfold coord; gcongr))
      exact (ir ⟨le_of_not_gt cut,hz.2⟩ (by simpa [kn] using hr)).trans
        (le_add_of_nonneg_left (Knots.rad_nonneg ..))

end
end PerdewSunFx.Sub120
