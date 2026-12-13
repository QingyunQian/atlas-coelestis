import Conjectures.PerdewSunFx.Core.SineSoundness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open PerdewSunReflect Certificate
noncomputable section

structure Taylor where
  n : Nat
  den : Nat
  cs : List Int
  last : Int

def Taylor.coeff (t : Taylor) (j : Nat) (c : Int) : Prop :=
  c * ((2*j).factorial : ℤ) * ((2*j+1 : ℕ) : ℤ)^2 * (131072 : ℤ)^(2*j+1) = (-1 : ℤ)^j * t.den

instance (t : Taylor) (j : Nat) (c : Int) : Decidable (t.coeff j c) :=
  inferInstanceAs (Decidable (_ = (_ : ℤ)))

structure Taylor.Valid (t : Taylor) : Prop where
  pos : 0 < t.den
  len : t.cs.length = 2*t.n+1
  terms : ∀ j : Fin t.cs.length, t.coeff j (t.cs[j.val]?.getD 0)
  endTerm : t.coeff (2*t.n+1) t.last

def Taylor.ok (t : Taylor) (k : Nat) (v : IV) : Bool :=
  let top := (k:ℤ)*horner ((k:ℤ)*k) t.cs
  let bot := top+t.last*(k:ℤ)^(2*(2*t.n+1)+1)
  v.1*(t.den:ℤ) ≤ bot*1000000000 && top*1000000000 ≤ v.2*(t.den:ℤ)

private theorem horner_expand (u : ℤ) (cs : List ℤ) :
    horner u cs = ∑ j ∈ Finset.range cs.length, (cs[j]?.getD 0) * u^j := by
  induction cs with
  | nil => simp [horner]
  | cons a cs ih =>
    rw [horner, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      List.getElem?_cons_succ, pow_succ]
    ring_nf

private theorem coeff_term {t : Taylor} (valid : t.Valid) {c : ℤ} {j : ℕ} (h : t.coeff j c) (k : ℝ) :
    c * k^(2*j+1) / t.den =
      ((-1 : ℝ)^j / (2*j).factorial * (1:ℝ)^(2*j) / ((2*j : ℕ)+1) / ((2*j : ℕ)+1)) *
        (k / 131072)^(2*j+1) := by
  unfold Taylor.coeff at h
  have hr := congrArg (Int.cast (R := ℝ)) h
  push_cast at hr
  rw [div_pow, one_pow, mul_one]
  have hden : (t.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr valid.pos.ne'
  have hfac : ((2*j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hj : (0:ℝ) < 2*j+1 := by positivity
  push_cast
  field_simp
  linear_combination (norm := ring_nf) k^(2*j+1) * hr

theorem Taylor.sound {t : Taylor} (valid : t.Valid) {k : ℕ} {v : IV} (ok : t.ok k v = true) :
    (v.1 : ℝ) / 1000000000 ≤ sincPrim 1 ((k : ℝ) / 131072) ∧
    sincPrim 1 ((k : ℝ) / 131072) ≤ (v.2 : ℝ) / 1000000000 := by
  have upper : (((k : ℤ) * horner ((k:ℤ)*k) t.cs : ℤ) : ℝ) / t.den =
      sincPrimTaylor (2*t.n) 1 (k / 131072) := by
    rw [horner_expand, Finset.mul_sum]
    push_cast
    rw [Finset.sum_div]
    unfold sincPrimTaylor
    apply Finset.sum_congr (congrArg Finset.range valid.len)
    intro j hj
    convert coeff_term valid (valid.terms ⟨j,by rw [valid.len]; exact Finset.mem_range.mp hj⟩) (k:ℝ) using 1
    push_cast
    ring
  have lower : (((k : ℤ)*horner ((k:ℤ)*k) t.cs+t.last*(k:ℤ)^(2*(2*t.n+1)+1) : ℤ) : ℝ)/t.den =
      sincPrimTaylor (2*t.n+1) 1 (k/131072) := by
    rw [Int.cast_add,add_div,upper]
    conv_rhs => unfold sincPrimTaylor; rw [Finset.sum_range_succ]
    apply congrArg₂ (· + ·) rfl
    push_cast
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using coeff_term valid valid.endTerm (k:ℝ)
  simp only [Taylor.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hd : (0:ℝ)<t.den := Nat.cast_pos.mpr valid.pos
  obtain ⟨l,h⟩ := sincPrim_taylor_bounds t.n (k := 1) (x := (k:ℝ)/131072) zero_le_one (by positivity)
  constructor
  · apply le_trans _ l
    rw [← lower]
    apply (div_le_div_iff₀ (by norm_num) hd).2
    exact_mod_cast ok.1
  · apply le_trans h
    rw [← upper]
    apply (div_le_div_iff₀ hd (by norm_num)).2
    exact_mod_cast ok.2

end
end PerdewSunFx.Sub120
