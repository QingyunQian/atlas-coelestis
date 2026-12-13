import Conjectures.PerdewSunFx.Core.CoverRadial

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Certificate
open Set
noncomputable section

private theorem am_bound {p q T r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r)
    (h : T*T ≤ 4*p*q) : T ≤ p/r^3+q*r^3 := by
  have hr3 : 0 < r^3 := by positivity
  set A := p/r^3
  set B := q*r^3
  have hab : A*B = p*q := by dsimp [A,B]; field_simp
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by dsimp [A,B]; positivity)
  nlinarith only [h, hab, sq_nonneg (A-B)]

private theorem upper_bound {T : ℤ} {p q u v : ℕ} (h : upperRay T p q u v = true)
    {r : ℝ} (hr : 0 < r) (hu : r*v ≤ u) : (T : ℝ) ≤ p/r^3+q*r^3 := by
  simp only [upperRay, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hu0,hv0⟩,hcomp⟩,he⟩
  have u0 : (0:ℝ)<u := by exact_mod_cast hu0
  have v0 : (0:ℝ)<v := by exact_mod_cast hv0
  have h1 : (q:ℝ)*u^6 ≤ p*v^6 := by exact_mod_cast hcomp
  have h2 : (T:ℝ)*u^3*v^3 ≤ p*v^6+q*u^6 := by exact_mod_cast he
  let s : ℝ := u / v
  have sp : 0 < s := div_pos u0 v0
  have hrs : r ≤ s := (le_div_iff₀ v0).2 hu
  have h3 : r^3 ≤ s^3 := by gcongr
  have hps : q*s^6 ≤ (p:ℝ) := by dsimp [s]; rw [div_pow, ← mul_div_assoc]; exact (div_le_iff₀ (by positivity)).2 h1
  have hs : (T:ℝ) ≤ p/s^3 + q*s^3 := by
    dsimp [s]; rw [div_pow]
    field_simp
    nlinarith only [h2]
  apply hs.trans
  have hpos : (0:ℝ) ≤ p-q*s^3*r^3 := by
    calc
      0 ≤ (p:ℝ)-q*s^6 := sub_nonneg.mpr hps
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (q:ℝ)*s^3 by positivity)]
  have hh := mul_nonneg (sub_nonneg.mpr h3) hpos
  field_simp
  nlinarith only [hh]

private theorem lower_bound {T : ℤ} {p q u v : ℕ} (h : lowerRay T p q u v = true)
    {r : ℝ} (hr : 0 < r) (hu : (u:ℝ) ≤ r*v) : (T : ℝ) ≤ p/r^3+q*r^3 := by
  simp only [lowerRay, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hu0,hv0⟩,hcomp⟩,he⟩
  have u0 : (0:ℝ)<u := by exact_mod_cast hu0
  have v0 : (0:ℝ)<v := by exact_mod_cast hv0
  have h1 : (p:ℝ)*v^6 ≤ q*u^6 := by exact_mod_cast hcomp
  have h2 : (T:ℝ)*u^3*v^3 ≤ p*v^6+q*u^6 := by exact_mod_cast he
  let s : ℝ := u / v
  have sp : 0 < s := div_pos u0 v0
  have hrs : s ≤ r := (div_le_iff₀ v0).2 hu
  have h3 : s^3 ≤ r^3 := by gcongr
  have hps : (p:ℝ) ≤ q*s^6 := by dsimp [s]; rw [div_pow, ← mul_div_assoc]; exact (le_div_iff₀ (by positivity)).2 h1
  have hs : (T:ℝ) ≤ p/s^3 + q*s^3 := by
    dsimp [s]; rw [div_pow]; field_simp; nlinarith only [h2]
  apply hs.trans
  have hpos : (0:ℝ) ≤ q*s^3*r^3-p := by
    calc
      0 ≤ (q:ℝ)*s^6-p := sub_nonneg.mpr hps
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (q:ℝ)*s^3 by positivity)]
  have hh := mul_nonneg (sub_nonneg.mpr h3) hpos
  field_simp
  nlinarith only [hh]

theorem ray_bound {T : ℤ} {p q i j h l m u v : ℕ}
    (ok : rayOK T p q i j h l m u v = true) {r : ℝ} (hr : 0 < r)
    (lo : j ≤ r*(i+h)) (hi : r*i ≤ j+h) (sl : l ≤ r*m) (su : r*v ≤ u) :
    (T:ℝ) ≤ p/r^3+q*r^3 := by
  simp only [rayOK,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (((((((h₁|h₂)|h₃)|h₄)|h₅)|h₆)|h₇)|h₈)
  · have h' : ((i:ℝ)+h)*u < j*v := by exact_mod_cast h₁
    nlinarith only [h',mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg v),
      mul_le_mul_of_nonneg_right su (add_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg h))]
  · have h' : ((j:ℝ)+h)*m < i*l := by exact_mod_cast h₂
    nlinarith only [h',mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right sl (Nat.cast_nonneg i)]
  · exact (show (T:ℝ) ≤ 0 by exact_mod_cast h₃).trans (by positivity)
  · apply am_bound (by positivity) (by positivity) hr
    exact_mod_cast h₄
  · exact upper_bound h₅ hr su
  · exact upper_bound h₆ hr (by simpa using hi)
  · exact lower_bound h₇ hr sl
  · exact lower_bound h₈ hr (by simpa using lo)

end
end PerdewSunFx.Certificate
