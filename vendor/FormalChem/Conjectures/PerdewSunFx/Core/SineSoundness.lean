import Conjectures.PerdewSunFx.Core.SinePolynomial
import Conjectures.PerdewSunFx.Core.ScaleLocalizedBochner
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.Certificate
open PerdewSunReflect
noncomputable section

private theorem horner_expand (u : ℤ) (cs : List ℤ) :
    horner u cs = ∑ j ∈ Finset.range cs.length, (cs[j]?.getD 0) * u^j := by
  induction cs with
  | nil => simp [horner]
  | cons a cs ih =>
    rw [horner, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      List.getElem?_cons_succ, pow_succ]
    ring_nf

private def coefficientOK (c : ℤ) (j : ℕ) : Prop :=
  c * ((2*j).factorial : ℤ) * ((2*j+1 : ℕ) : ℤ)^2 * (131072 : ℤ)^(2*j+1) =
    (-1 : ℤ)^j * taylorDen

private instance (c : ℤ) (j : ℕ) : Decidable (coefficientOK c j) :=
  inferInstanceAs (Decidable (_ = (_ : ℤ)))

private theorem coeffs_valid : ∀ j : Fin 45, coefficientOK (taylorCoeffs[j.val]?.getD 0) j := by
  set_option maxRecDepth 10000 in decide +kernel

private theorem last_valid : coefficientOK remainderCoeff 45 := by decide +kernel

private theorem coeff_term {c : ℤ} {j : ℕ} (h : coefficientOK c j) (k : ℝ) :
    c * k^(2*j+1) / taylorDen =
      ((-1 : ℝ)^j / (2*j).factorial * (1:ℝ)^(2*j) / ((2*j : ℕ)+1) / ((2*j : ℕ)+1)) *
        (k / 131072)^(2*j+1) := by
  unfold coefficientOK at h
  have hr := congrArg (Int.cast (R := ℝ)) h
  push_cast at hr
  rw [div_pow, one_pow, mul_one]
  have hden : (taylorDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have hfac : ((2*j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hj : (2*(j:ℝ)+1) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (norm := ring_nf) k^(2*j+1) * hr

private theorem eval_upper (k : ℕ) :
    (((k : ℤ) * horner ((k:ℤ)*k) taylorCoeffs : ℤ) : ℝ) / taylorDen =
      sincPrimTaylor 44 1 (k / 131072) := by
  rw [horner_expand, Finset.mul_sum]
  push_cast
  rw [Finset.sum_div]
  unfold sincPrimTaylor
  apply Finset.sum_congr (by decide +kernel)
  intro j hj
  have h : j < 45 := Finset.mem_range.mp hj
  convert coeff_term (coeffs_valid ⟨j,h⟩) (k:ℝ) using 1
  push_cast
  ring

private theorem eval_lower (k : ℕ) :
    (((k : ℤ) * horner ((k:ℤ)*k) taylorCoeffs + remainderCoeff * (k:ℤ)^91 : ℤ) : ℝ) / taylorDen =
      sincPrimTaylor 45 1 (k / 131072) := by
  rw [Int.cast_add, add_div, eval_upper]
  conv_rhs => unfold sincPrimTaylor; rw [Finset.sum_range_succ]
  apply congrArg₂ (· + ·) rfl
  push_cast
  exact coeff_term last_valid (k:ℝ)

theorem endpoint_sound {k : ℕ} {v : IV} (h : endpointOK k v = true) :
    (v.1 : ℝ) / 1000000000 ≤ sincPrim 1 ((k : ℝ) / 131072) ∧
    sincPrim 1 ((k : ℝ) / 131072) ≤ (v.2 : ℝ) / 1000000000 := by
  simp only [endpointOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : (0 : ℝ) < taylorDen := Nat.cast_pos.mpr (by decide +kernel)
  obtain ⟨hl,hu⟩ := sincPrim_taylor_bounds 22 (k := 1) (x := (k : ℝ)/131072)
    zero_le_one (by positivity)
  constructor
  · apply le_trans _ hl
    rw [← eval_lower]
    apply (div_le_div_iff₀ (by norm_num) hd).2
    exact_mod_cast h.1
  · apply le_trans hu
    rw [← eval_upper]
    apply (div_le_div_iff₀ hd (by norm_num)).2
    exact_mod_cast h.2

private def alternating : List ℤ → Bool
  | [] => true
  | [a] => 0 ≤ a
  | a :: b :: xs => 0 ≤ a && b ≤ 0 && alternating xs

private theorem even_cons (a : ℤ) (cs : List ℤ) :
    evenCoeffs (a::cs) = a.natAbs :: evenCoeffs cs.tail := by cases cs <;> rfl

private theorem split_horner (s : ℕ) (cs : List ℤ) (h : alternating cs = true) :
    horner s cs = (natHorner (s*s) (evenCoeffs cs) : ℤ) -
      (s : ℤ) * natHorner (s*s) (evenCoeffs cs.tail) := by
  induction cs using alternating.induct with
  | case1 => simp [horner, evenCoeffs, natHorner]
  | case2 a =>
    have ha : 0 ≤ a := by simpa [alternating] using h
    simp [horner,evenCoeffs,natHorner,abs_of_nonneg ha]
  | case3 a b cs ih =>
    simp only [alternating, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [horner,horner,ih h.2]
    simp only [List.tail_cons,even_cons,natHorner,Nat.cast_add,Nat.cast_mul,
      Int.natCast_natAbs,abs_of_nonneg h.1.1,abs_of_nonpos h.1.2]
    ring

private theorem horner_mono (cs : List ℕ) {x y : ℕ} (h : x ≤ y) :
    natHorner x cs ≤ natHorner y cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact Nat.add_le_add_left (Nat.mul_le_mul h ih) a

private theorem horner_mod (cs : List ℕ) {x b z : ℕ} (hx : x ≤ z)
    (hz : natHorner z cs < b-z) :
    natHorner b cs % (b-x) = natHorner x cs := by
  have xb : x ≤ b := by omega
  have he : Nat.ModEq (b-x) b x := by
    change b % (b-x) = x % (b-x)
    calc
      _ = ((b-x)+x) % (b-x) := by rw [Nat.sub_add_cancel xb]
      _ = _ := by simp
  have congruent (ds : List ℕ) : Nat.ModEq (b-x) (natHorner b ds) (natHorner x ds) := by
    induction ds with
    | nil => rfl
    | cons a ds ih => exact (he.mul ih).add_left a
  calc
    natHorner b cs % (b-x) = natHorner x cs % (b-x) := congruent cs
    _ = natHorner x cs := Nat.mod_eq_of_lt ((horner_mono cs hx).trans_lt
      (hz.trans_le (Nat.sub_le_sub_left hx b)))

private theorem packed_upper_eq {k : ℕ} (hk : k ≤ maxKey) : packedUpper k = fastUpper k := by
  have z : k*k*(k*k) ≤ maxKey^4 := by
    rw [show k*k*(k*k) = k^4 by ring]
    gcongr
  have he : packedEven = natHorner packingBase (evenCoeffs taylorCoeffs) := by decide +kernel
  have ho : packedOdd = natHorner packingBase (evenCoeffs taylorCoeffs.tail) := by decide +kernel
  have e : natHorner (maxKey^4) (evenCoeffs taylorCoeffs) < packingBase - maxKey^4 := by decide +kernel
  have o : natHorner (maxKey^4) (evenCoeffs taylorCoeffs.tail) < packingBase - maxKey^4 := by decide +kernel
  simp only [packedUpper, fastUpper, he, ho, horner_mod _ z e, horner_mod _ z o]

theorem fast_sound {k : ℕ} {v : IV} (h : fastOK k v = true) :
    (v.1 : ℝ) / 1000000000 ≤ sincPrim 1 ((k : ℝ) / 131072) ∧
    sincPrim 1 ((k : ℝ) / 131072) ≤ (v.2 : ℝ) / 1000000000 := by
  apply endpoint_sound
  have eh : fastUpper k = (k : ℤ) * horner ((k:ℤ)*k) taylorCoeffs := by
    rw [← Nat.cast_mul (α := ℤ),split_horner _ _ (by decide +kernel)]
    unfold fastUpper
    push_cast
    ring
  have er : -((remainderCoeff.natAbs : ℕ) : ℤ) = remainderCoeff := by decide +kernel
  simp only [fastOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [packed_upper_eq h.1.1,eh] at h
  simpa only [endpointOK,Bool.and_eq_true,decide_eq_true_eq,Nat.cast_mul,Nat.cast_pow,
    sub_eq_add_neg,← neg_mul,er] using And.intro h.1.2 h.2

theorem lookup_enclosure {m : Map IV} (h : allFast m = true) {k : ℕ} {v : IV}
    (hv : m.findPair k = some v) :
    (v.1 : ℝ) / 1000000000 ≤ sincPrim 1 ((k : ℝ) / 131072) ∧
    sincPrim 1 ((k : ℝ) / 131072) ≤ (v.2 : ℝ) / 1000000000 := by
  apply fast_sound
  induction m with
  | nil => simp [Map.findPair] at hv
  | node i w l r il ir =>
    simp only [allFast, Bool.and_eq_true] at h
    rw [Map.findPair] at hv
    split at hv
    · exact il h.1.2 hv
    · split at hv
      · exact ir h.2 hv
      · have eq : k = i := by omega
        subst k
        cases hv
        exact h.1.1

end
end PerdewSunFx.Certificate
