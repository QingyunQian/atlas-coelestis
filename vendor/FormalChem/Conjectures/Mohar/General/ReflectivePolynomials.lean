import Conjectures.Mohar.General.ReflectiveArithmetic
import Mathlib.Topology.Algebra.Polynomial

open Polynomial
open scoped BigOperators
open Classical

namespace MoharGeneral.Reflective

/-- The coefficients, in increasing degree, below the leading coefficient one. -/
noncomputable def monicPoly {R : Type*} [CommRing R] : List R → R[X]
  | [] => 1
  | a :: as => C a + X * monicPoly as

theorem monic_monicPoly {R : Type*} [CommRing R] [Nontrivial R] (cs : List R) :
    (monicPoly cs).Monic := by
  induction cs with
  | nil => exact monic_one
  | cons a as ih =>
    apply (monic_X.mul ih).add_of_right
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by
      rw [mul_comm, natDegree_mul_X ih.ne_zero]; omega))

theorem natDegree_monicPoly {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    (cs : List R) : (monicPoly cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [monicPoly]
  | cons a as ih =>
    simp [monicPoly, natDegree_X_mul (monic_monicPoly as).ne_zero, ih]

theorem monicPoly_injective : Function.Injective (monicPoly (R := ℤ)) := by
  intro cs
  induction cs with
  | nil =>
    intro ds h
    have hs := congrArg natDegree h
    simpa [natDegree_monicPoly] using hs.symm
  | cons a as ih =>
    intro ds h
    cases ds with
    | nil =>
      have hs := congrArg natDegree h
      simp [natDegree_monicPoly] at hs
    | cons b bs =>
      have hab := congrArg (fun p : ℤ[X] => p.coeff 0) h
      simp only [monicPoly, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at hab
      subst b
      have hs : (X : ℤ[X]) * monicPoly as = X * monicPoly bs := add_left_cancel h
      rw [ih (mul_left_cancel₀ X_ne_zero hs)]

theorem map_monicPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (cs : List R) :
    (monicPoly cs).map f = monicPoly (cs.map f) := by
  induction cs with
  | nil => simp [monicPoly]
  | cons a as ih => simp [monicPoly, Polynomial.map_add, ih]

theorem eval_monicPoly {R : Type*} [CommRing R] (cs : List R) (x : R) :
    (monicPoly cs).eval x = eval x (cs ++ [1]) := by
  induction cs with
  | nil => simp [monicPoly, eval]
  | cons a as ih => simp [monicPoly, eval, ih]

structure Box where
  left : ℚ
  right : ℚ

def Box.mid (b : Box) : ℚ := (b.left + b.right) / 2
def Box.radius (b : Box) : ℚ := (b.right - b.left) / 2

theorem Box.abs_sub_mid_le (b : Box) {x : ℝ} (hx : x ∈ Set.Icc (b.left : ℝ) (b.right : ℝ)) :
    |x - (b.mid : ℝ)| ≤ (b.radius : ℝ) := by
  have h1 := hx.1
  have h2 := hx.2
  simp only [Box.mid, Box.radius, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, abs_le]
  constructor <;> linarith

def ratCoeffs (cs : List ℤ) : List ℚ := cs.map (Int.castRingHom ℚ) ++ [1]

noncomputable abbrev realPoly (cs : List ℤ) : ℝ[X] := (monicPoly cs).map (Int.castRingHom ℝ)

theorem eval_cast_ratCoeffs (cs : List ℤ) (x : ℚ) :
    ((eval x (ratCoeffs cs) : ℚ) : ℝ) = (realPoly cs).eval (x : ℝ) := by
  rw [realPoly, map_monicPoly, eval_monicPoly]
  have h := eval_map (Rat.castHom ℝ) x (ratCoeffs cs)
  simpa [ratCoeffs, List.map_map, Function.comp_def] using h.symm

theorem realCoeffs_eval (cs : List ℤ) (x : ℝ) :
    eval x ((ratCoeffs cs).map (Rat.castHom ℝ)) = (realPoly cs).eval x := by
  rw [realPoly, map_monicPoly, eval_monicPoly]
  simp [ratCoeffs, List.map_map, Function.comp_def]

def checkIsolation (d : ℕ) (cs : List ℤ) (roots : List Box) : Bool :=
  decide (roots.length = cs.length) &&
    allFin roots.length (fun i =>
      let b := roots[i]
      decide (-(d : ℚ) ≤ b.left) && decide (b.left ≤ b.right) && decide (b.right ≤ d) &&
      decide (eval b.left (ratCoeffs cs) * eval b.right (ratCoeffs cs) ≤ 0)) &&
    allFin roots.length (fun i =>
      allFin roots.length (fun j => decide (i < j → roots[i].right < roots[j].left)))

theorem isolation_sound {d : ℕ} {cs : List ℤ} {roots : List Box}
    (h : checkIsolation d cs roots = true) :
    ∃ xs : Fin roots.length → ℝ, (∀ i, xs i ∈ Set.Icc (roots[i].left : ℝ) (roots[i].right : ℝ)) ∧
      (realPoly cs).roots = Finset.univ.val.map xs ∧ (realPoly cs).Splits ∧
      ∀ x ∈ (realPoly cs).roots, |x| ≤ (d : ℝ) := by
  simp only [checkIsolation, Bool.and_eq_true, decide_eq_true_eq, allFin_true] at h
  obtain ⟨⟨hlen, hbox⟩, hdisjoint⟩ := h
  have he (i : Fin roots.length) : ∃ x, x ∈ Set.Icc (roots[i].left : ℝ) (roots[i].right : ℝ) ∧
      (realPoly cs).eval x = 0 := by
    obtain ⟨⟨⟨_, hl⟩, _⟩, hz⟩ := hbox i
    have hl' : (roots[i].left : ℝ) ≤ (roots[i].right : ℝ) := by exact_mod_cast hl
    have hz' : (realPoly cs).eval (roots[i].left : ℝ) * (realPoly cs).eval (roots[i].right : ℝ) ≤ 0 := by
      rw [← eval_cast_ratCoeffs, ← eval_cast_ratCoeffs, ← Rat.cast_mul]
      exact_mod_cast hz
    rcases mul_nonpos_iff.mp hz' with hle | hge
    · exact intermediate_value_Icc' hl' (realPoly cs).continuous.continuousOn ⟨hle.2, hle.1⟩
    · exact intermediate_value_Icc hl' (realPoly cs).continuous.continuousOn hge
  choose xs hxs hzero using he
  have hlt {i j : Fin roots.length} (hij : i < j) : xs i < xs j := by
    have hb : (roots[i].right : ℝ) < (roots[j].left : ℝ) := by exact_mod_cast hdisjoint i j hij
    exact (hxs i).2.trans_lt (hb.trans_le (hxs j).1)
  have hinj : Function.Injective xs := (show StrictMono xs from fun _ _ => hlt).injective
  have hm := (monic_monicPoly cs).map (Int.castRingHom ℝ)
  have hdegree : (realPoly cs).natDegree = roots.length := by
    rw [(monic_monicPoly cs).natDegree_map, natDegree_monicPoly, hlen]
  have hroots : (realPoly cs).roots = Finset.univ.val.map xs := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset ((Multiset.nodup_map_iff_of_injective hinj).mpr Finset.univ.nodup)).mpr
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_roots hm.ne_zero).mpr (hzero i)
    · rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hdegree]
      exact card_roots' _
  refine ⟨xs, hxs, hroots, splits_iff_card_roots.mpr ?_, ?_⟩
  · rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hdegree]
  · intro x hx
    rw [hroots] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    rw [abs_le]
    exact ⟨(show -(d : ℝ) ≤ (roots[i].left : ℝ) by exact_mod_cast (hbox i).1.1.1).trans (hxs i).1,
      (hxs i).2.trans (show (roots[i].right : ℝ) ≤ d by exact_mod_cast (hbox i).1.2)⟩

private def inIntRange (d : ℕ) (f : ℤ → Bool) : Bool :=
  (List.range (2 * d + 1)).all fun n => f ((n : ℤ) - d)

private theorem inIntRange_sound {d : ℕ} {f : ℤ → Bool} (h : inIntRange d f = true)
    {x : ℤ} (hx : |x| ≤ (d : ℤ)) : f x = true := by
  have hx' := abs_le.mp hx
  let n : ℕ := (x + d).toNat
  have hn : (n : ℤ) = x + d := Int.toNat_of_nonneg (by omega)
  have hn' : n < 2 * d + 1 := by omega
  have h := List.all_eq_true.mp h n (List.mem_range.mpr hn')
  simpa only [hn, add_sub_cancel_right] using h

/-- The constant and linear coefficients of the remainder modulo `X²+aX+b`. -/
private def remainder2 (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | c :: cs =>
    let (u, v) := remainder2 a b cs
    (c - b * v, u - a * v)

private noncomputable def linear (u v : ℤ) : ℤ[X] := C u + X * C v

private theorem remainder2_sound (a b : ℤ) (cs : List ℤ) :
    monicPoly [b, a] ∣ monicPoly cs - linear (remainder2 a b cs).1 (remainder2 a b cs).2 := by
  induction cs with
  | nil => simp [monicPoly, linear, remainder2]
  | cons c cs ih =>
    rcases hr : remainder2 a b cs with ⟨u, v⟩
    simp only [hr] at ih
    obtain ⟨g, hg⟩ := ih
    refine ⟨X * g + C v, ?_⟩
    have hc : monicPoly cs = monicPoly [b, a] * g + linear u v := by
      exact sub_eq_iff_eq_add.mp hg
    simp only [remainder2, hr, monicPoly, linear, map_sub, map_mul] at hc ⊢
    rw [hc]
    ring

private theorem remainder2_zero_of_dvd {a b : ℤ} {cs : List ℤ}
    (h : monicPoly [b, a] ∣ monicPoly cs) : remainder2 a b cs = (0, 0) := by
  rcases he : remainder2 a b cs with ⟨u, v⟩
  have hr := remainder2_sound a b cs
  rw [he] at hr
  have hd : monicPoly [b, a] ∣ linear u v := (dvd_sub_left h).mp (dvd_sub_comm.mp hr)
  have hz : linear u v = 0 := by
    by_contra hn
    have hdeg := (monic_monicPoly [b, a]).natDegree_le_of_dvd hn hd
    rw [natDegree_monicPoly] at hdeg
    have hlin : (linear u v).natDegree ≤ 1 := by
      rw [linear, natDegree_C_add]
      exact (natDegree_mul_le ..).trans (by simp)
    simp only [List.length_cons, List.length_nil] at hdeg
    omega
  have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hz
  have h1 := congrArg (fun p : ℤ[X] => p.coeff 1) hz
  simp [linear, coeff_X_mul (n := 0)] at h0 h1
  simp [h0] at h1
  simp [h0, h1]

def checkIrreducible (cs : List ℤ) (d : ℕ) : Bool :=
  decide (0 < cs.length) && decide (cs.length ≤ 5) &&
    (if cs.length ≤ 1 then true else inIntRange d fun x => decide (eval x (cs ++ [1]) ≠ 0)) &&
    (if cs.length ≤ 3 then true else inIntRange (d ^ 2) fun b =>
      if b = 0 ∨ cs.headD 0 % b ≠ 0 then true else
        inIntRange (2 * d) fun a => decide (remainder2 a b cs ≠ (0, 0)))

private theorem quadratic_form {q : ℤ[X]} (hq : q.Monic) (hdeg : q.natDegree = 2) :
    q = monicPoly [q.coeff 0, q.coeff 1] := by
  ext i
  rcases i with _ | _ | _ | i
  · simp [monicPoly]
  · simp only [monicPoly, coeff_add, coeff_C_succ, coeff_X_mul, coeff_C_zero, coeff_X_mul_zero, zero_add, add_zero]
  · rw [show q.coeff 2 = 1 by simpa only [hdeg] using hq.coeff_natDegree]
    simp only [monicPoly, mul_one, coeff_add, coeff_C_succ, coeff_X_mul, coeff_X_one, zero_add]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by simp [natDegree_monicPoly])]

theorem checkIrreducible_sound {cs : List ℤ} {d : ℕ}
    (h : checkIrreducible cs d = true) (hs : (realPoly cs).Splits)
    (hb : ∀ x ∈ (realPoly cs).roots, |x| ≤ (d : ℝ)) :
    Irreducible ((monicPoly cs).map (Int.castRingHom ℚ)) := by
  have hm := monic_monicPoly cs
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  simp only [checkIrreducible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpos, hmax⟩, hlinear⟩, hquad⟩ := h
  have hp1 : monicPoly cs ≠ 1 := hm.natDegree_pos.mp (natDegree_monicPoly cs ▸ hpos)
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨hp1, fun f g hf hg hfg => ?_⟩
  have hdegrees : f.natDegree + g.natDegree = cs.length := by
    rw [← hf.natDegree_mul hg, hfg, natDegree_monicPoly]
  by_contra! h0
  have hroot {q : ℤ[X]} (hdvd : q ∣ monicPoly cs) {x : ℝ}
      (hx : (q.map (Int.castRingHom ℝ)).eval x = 0) : x ∈ (realPoly cs).roots := by
    obtain ⟨r, hr⟩ := hdvd
    apply (mem_roots (hm.map _).ne_zero).mpr
    change (realPoly cs).eval x = 0
    rw [realPoly, hr, Polynomial.map_mul, eval_mul, hx, zero_mul]
  have hdegree1 (q : ℤ[X]) (hq : q.Monic) (hqdvd : q ∣ monicPoly cs) :
      q.natDegree ≠ 1 := by
    intro hd
    let x : ℤ := -q.coeff 0
    have hx : (q.map (Int.castRingHom ℝ)).eval (x : ℝ) = 0 := by
      rw [hq.eq_X_add_C hd]
      simp [x]
    have hbound : |x| ≤ (d : ℤ) := by exact_mod_cast hb _ (hroot hqdvd hx)
    rw [ite_eq_right (by omega : ¬cs.length ≤ 1)] at hlinear
    have hcheck := of_decide_eq_true (inIntRange_sound hlinear hbound)
    have hr := (mem_roots (hm.map _).ne_zero).mp (hroot hqdvd hx)
    have hz : (((monicPoly cs).eval x : ℤ) : ℝ) = 0 := by simpa [IsRoot, eval_map] using hr
    exact hcheck ((eval_monicPoly cs x).symm.trans (by exact_mod_cast hz))
  have hfdvd : f ∣ monicPoly cs := ⟨g, hfg.symm⟩
  have hgdvd : g ∣ monicPoly cs := ⟨f, by rw [mul_comm, hfg]⟩
  have hf1 := hdegree1 f hf hfdvd
  have hg1 := hdegree1 g hg hgdvd
  have hdegree2 (q : ℤ[X]) (hq : q.Monic) (hqdvd : q ∣ monicPoly cs)
      (hd : q.natDegree = 2) : False := by
    have hqS := hs.of_dvd (hm.map _).ne_zero (Polynomial.map_dvd (Int.castRingHom ℝ) hqdvd)
    let qR := q.map (Int.castRingHom ℝ)
    have hmR : qR.Monic := hq.map _
    have hc : qR.roots.card = 2 := by rw [← hqS.natDegree_eq_card_roots, hq.natDegree_map, hd]
    obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hc
    have hxb := hb x (hroot hqdvd ((mem_roots hmR.ne_zero).mp (by rw [hxy]; simp)))
    have hyb := hb y (hroot hqdvd ((mem_roots hmR.ne_zero).mp (by rw [hxy]; simp)))
    let a := q.coeff 1
    let b := q.coeff 0
    have ha : (a : ℝ) = -(x + y) := by
      have h := hqS.nextCoeff_eq_neg_sum_roots_of_monic hmR
      rw [hxy] at h
      have hdR : qR.natDegree = 2 := (hq.natDegree_map _).trans hd
      simpa [Polynomial.nextCoeff, hdR, qR, a] using h
    have hb' : (b : ℝ) = x * y := by
      have h := hqS.eval_eq_prod_roots_of_monic hmR 0
      rw [hxy] at h
      simpa [qR, b, ← coeff_zero_eq_eval_zero] using h
    have habound : |a| ≤ ((2 * d : ℕ) : ℤ) := by
      have h : |(a : ℝ)| ≤ (2 * d : ℕ) := by
        rw [ha, abs_neg]
        push_cast
        linarith [abs_add_le x y]
      exact_mod_cast h
    have hbbound : |b| ≤ ((d ^ 2 : ℕ) : ℤ) := by
      have h : |(b : ℝ)| ≤ (d ^ 2 : ℕ) := by
        rw [hb', abs_mul]
        push_cast
        simpa [pow_two] using mul_le_mul hxb hyb (abs_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast h
    have hform : q = monicPoly [b, a] := quadratic_form hq hd
    have hr := remainder2_zero_of_dvd (hform ▸ hqdvd)
    have hz : b ≠ 0 := by
      intro he
      rw [ite_eq_right (by omega : ¬cs.length ≤ 1)] at hlinear
      have hcheck := of_decide_eq_true (inIntRange_sound hlinear (x := 0) (by simp))
      have hx : qR.eval 0 = 0 := by simpa [qR, ← coeff_zero_eq_eval_zero, b] using congrArg (Int.castRingHom ℝ) he
      have hroot0 := (mem_roots (hm.map _).ne_zero).mp (hroot hqdvd hx)
      have hc0 : ((((monicPoly cs).eval (0 : ℤ)) : ℤ) : ℝ) = 0 := by simpa [IsRoot, ← coeff_zero_eq_eval_zero] using hroot0
      exact hcheck ((eval_monicPoly cs 0).symm.trans (by exact_mod_cast hc0))
    have hdiv : b ∣ cs.headD 0 := by
      obtain ⟨t, ht⟩ := hqdvd
      refine ⟨t.coeff 0, ?_⟩
      have hh := congrArg (fun p : ℤ[X] => p.coeff 0) ht
      change (monicPoly cs).coeff 0 = (q * t).coeff 0 at hh
      rw [mul_coeff_zero] at hh
      cases cs with
      | nil => simp at hpos
      | cons c cs => simpa [monicPoly, b] using hh
    rw [ite_eq_right (by omega : ¬cs.length ≤ 3)] at hquad
    have hcheck := inIntRange_sound hquad hbbound
    rw [ite_eq_right (not_or.mpr ⟨hz, by simpa using Int.emod_eq_zero_of_dvd hdiv⟩)] at hcheck
    exact (of_decide_eq_true (inIntRange_sound hcheck habound)) hr
  rcases (show f.natDegree = 2 ∨ g.natDegree = 2 by omega) with h | h
  · exact hdegree2 f hf hfdvd h
  · exact hdegree2 g hg hgdvd h

end MoharGeneral.Reflective
