import Conjectures.Mohar.D4.Polynomials

open Polynomial
open scoped BigOperators

namespace MoharD4

private theorem mod_two_ne (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4)
    (x : ZMod 2) : ¬ (auxPoly i).IsRoot x := by
  change (auxPoly i).eval x ≠ 0
  have hx : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;>
    dsimp [auxPoly] <;>
    simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C] <;> decide

private theorem mod_five_irred : Irreducible (auxPoly (R := ZMod 5) 0) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [auxPoly_degree]
    decide
  · intro x
    change (auxPoly 0).eval x ≠ 0
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp [auxPoly] <;>
      simp only [eval_add, eval_pow, eval_X, eval_C] <;> decide

private theorem mod_two_quartic_irred : Irreducible (auxPoly (R := ZMod 2) 4) := by
  let f := auxPoly (R := ZMod 2) 4
  have hf : f.Monic := auxPoly_monic 4
  have hdeg : f.natDegree = 4 := auxPoly_degree 4
  apply hf.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by simp [h] at hdeg, ?_⟩
  intro a b ha hb hab
  have hadd : a.natDegree + b.natDegree = 4 := by rw [← ha.natDegree_mul hb, hab, hdeg]
  have no_linear (g : (ZMod 2)[X]) (hg : g.Monic) (hd : g ∣ f) : g.natDegree ≠ 1 := by
    intro h
    obtain ⟨t, ht⟩ := hd
    apply mod_two_ne 4 (by simp) (-g.coeff 0)
    rw [show auxPoly (R := ZMod 2) 4 = g * t from ht, IsRoot.def, eval_mul]
    apply mul_eq_zero.mpr
    left
    have he : ∀ (c : ZMod 2), (X + C c).eval (-c) = 0 := by
      intro c
      simp only [eval_add, eval_X, eval_C, neg_add_cancel]
    conv_lhs => rw [hg.eq_X_add_C h]
    simpa only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] using he (g.coeff 0)
  have hna := no_linear a ha ⟨b, hab.symm⟩
  have hnb := no_linear b hb ⟨a, by rw [mul_comm, hab]⟩
  by_contra! hn
  have hda : a.natDegree = 2 := by omega
  have hdb : b.natDegree = 2 := by omega
  have ca2 : a.coeff 2 = 1 := by simpa only [hda] using ha.coeff_natDegree
  have cb2 : b.coeff 2 = 1 := by simpa only [hdb] using hb.coeff_natDegree
  have ca3 : a.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have cb3 : b.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have cf0 : f.coeff 0 = 1 := by
    dsimp [f, auxPoly]
    simp only [neg_mul, coeff_neg, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
    decide
  have cf1 : f.coeff 1 = 1 := by
    dsimp [f, auxPoly]
    simp only [neg_mul, coeff_neg, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
    decide
  have cf3 : f.coeff 3 = 0 := by
    dsimp [f, auxPoly]
    simp only [neg_mul, coeff_neg, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
    decide
  have h0 := congrArg (fun q : (ZMod 2)[X] => q.coeff 0) hab
  have h1 := congrArg (fun q : (ZMod 2)[X] => q.coeff 1) hab
  have h3 := congrArg (fun q : (ZMod 2)[X] => q.coeff 3) hab
  change (a * b).coeff 0 = f.coeff 0 at h0
  change (a * b).coeff 1 = f.coeff 1 at h1
  change (a * b).coeff 3 = f.coeff 3 at h3
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cf0] at h0
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cf1] at h1
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cf3] at h3
  simp [Finset.sum_range_succ, ca2, cb2, ca3, cb3] at h0 h1 h3
  generalize a.coeff 0 = a0 at h0 h1
  generalize b.coeff 0 = b0 at h0 h1
  generalize a.coeff 1 = a1 at h1 h3
  generalize b.coeff 1 = b1 at h1 h3
  have impossible (a0 b0 a1 b1 : ZMod 2) : ¬ (a0 * b0 = 1 ∧ a0 * b1 + a1 * b0 = 1 ∧
      a1 + b1 = 0) := by
    fin_cases a0 <;> fin_cases b0 <;> fin_cases a1 <;> fin_cases b1 <;> decide
  exact impossible a0 b0 a1 b1 ⟨by simp [h0.1, h0.2], h1, h3⟩

theorem p_irreducible (i : Fin 5) : Irreducible (p i) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  fin_cases i
  · apply (auxPoly_monic 0).irreducible_of_irreducible_map (Int.castRingHom (ZMod 5))
    rw [auxPoly_map]
    exact mod_five_irred
  · apply (auxPoly_monic 1).irreducible_of_degree_eq_one
    change (X + C 2 : ℤ[X]).degree = 1
    compute_degree!
  · apply (auxPoly_monic 2).irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [auxPoly_map]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [auxPoly_degree]
      decide
    · exact mod_two_ne 2 (by simp)
  · apply (auxPoly_monic 3).irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [auxPoly_map]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [auxPoly_degree]
      decide
    · exact mod_two_ne 3 (by simp)
  · apply (auxPoly_monic 4).irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [auxPoly_map]
    exact mod_two_quartic_irred

local notation "realMap" => Polynomial.map (Int.castRingHom ℝ)

private theorem rational_irreducible (i : Fin 5) :
    Irreducible ((p i).map (Int.castRingHom ℚ)) :=
  (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) (auxPoly_monic i)).mp
    (p_irreducible i)

theorem dvd_of_shared_root (i : Fin 5) (f : ℤ[X]) {x : ℝ}
    (hp : (pR i).eval x = 0) (hf : (realMap f).eval x = 0) : p i ∣ f := by
  let c := Int.castRingHom ℚ
  have eval_eq (g : ℤ[X]) : Polynomial.aeval x (g.map c) = (realMap g).eval x := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_map]
    congr 2
  have hmin : (p i).map c = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic (rational_irreducible i) (by rw [eval_eq, ← pR_eq_map]; exact hp)
      ((auxPoly_monic i).map c)
  apply (Polynomial.map_dvd_map c Int.cast_injective (auxPoly_monic i)).mp
  rw [hmin]
  exact minpoly.dvd ℚ x ((eval_eq f).trans hf)

private theorem p_injective : Function.Injective p := by
  have hcoeff (i : Fin 5) : (p i).coeff 0 = (![-3, 2, -1, -5, 7] : Fin 5 → ℤ) i := by
    fin_cases i <;> norm_num [auxPoly, coeff_X_pow, coeff_X, coeff_mul_X_pow']
  intro i j h
  have hc := congrArg (fun f : ℤ[X] => f.coeff 0) h
  rw [hcoeff, hcoeff] at hc
  fin_cases i <;> fin_cases j <;> norm_num at hc <;> rfl

private theorem p_not_dvd {i j : Fin 5} (hij : i ≠ j) : ¬ p i ∣ p j := by
  intro hd
  exact hij (p_injective (eq_of_monic_of_associated (auxPoly_monic i) (auxPoly_monic j)
    ((p_irreducible i).associated_of_dvd (p_irreducible j) hd)))

theorem pR_no_common_root {i j : Fin 5} (hij : i ≠ j) {x : ℝ}
    (hi : (pR i).eval x = 0) : (pR j).eval x ≠ 0 :=
  fun hj => p_not_dvd hij (dvd_of_shared_root i (p j) hi ((pR_eq_map j) ▸ hj))

theorem p_resultant_ne_zero {i j : Fin 5} (hij : i ≠ j) : (p i).resultant (p j) ≠ 0 := by
  let c := Int.castRingHom ℚ
  have hc : IsCoprime ((p i).map c) ((p j).map c) := by
    by_contra hn
    have hd := (rational_irreducible i).dvd_iff_not_isCoprime.mpr hn
    exact p_not_dvd hij ((Polynomial.map_dvd_map c Int.cast_injective (auxPoly_monic i)).mp hd)
  have hres := Polynomial.resultant_ne_zero _ _ hc
  rw [(auxPoly_monic (R := ℤ) i).natDegree_map c, (auxPoly_monic (R := ℤ) j).natDegree_map c,
    Polynomial.resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

private theorem roots_filter_ne_zero (i : Fin 5) (f : ℤ[X]) (hf : f.Monic)
    (hn : ¬ p i ∣ f) (x : ℝ) (hx : x ∈ (realMap f).roots) : (pR i).eval x ≠ 0 :=
  fun hp => hn (dvd_of_shared_root i f hp ((mem_roots (hf.map _).ne_zero).mp hx))

theorem sum_logs_nonneg (i : Fin 5) (f : ℤ[X]) (hf : f.Monic)
    (hs : (realMap f).Splits) : 0 ≤ ((realMap f).roots.map fun x => Real.log ((pR i).eval x)).sum := by
  classical
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hd : p i ∣ f
    · obtain ⟨g, rfl⟩ := hd
      have hp : (p i).Monic := auxPoly_monic i
      have hg := hp.of_mul_monic_left hf
      have hdeg : g.natDegree < n := by
        rw [← hn, hp.natDegree_mul hg, auxPoly_degree]
        have : 0 < pDegree i := by fin_cases i <;> decide
        omega
      rw [Polynomial.map_mul] at hs ⊢
      rw [roots_mul (mul_ne_zero (hp.map _).ne_zero (hg.map _).ne_zero), Multiset.map_add,
        Multiset.sum_add, ← pR_eq_map]
      have hz : (((pR i).roots).map fun x => Real.log ((pR i).eval x)).sum = 0 := by
        apply Multiset.sum_eq_zero
        simp only [Multiset.mem_map, forall_exists_index, and_imp]
        rintro y x hx rfl
        rw [(mem_roots (auxPoly_monic (R := ℝ) i).ne_zero).mp hx, Real.log_zero]
      rw [hz, zero_add]
      exact ih _ hdeg g hg (hs.of_dvd (mul_ne_zero (hp.map _).ne_zero (hg.map _).ne_zero)
        (dvd_mul_left _ _)) rfl
    · let z : ℤ := f.resultant (p i)
      have hcast : (z : ℝ) = ((realMap f).roots.map (pR i).eval).prod := by
        have h := Polynomial.resultant_map_map f (p i) f.natDegree (p i).natDegree
          (Int.castRingHom ℝ)
        calc
          (z : ℝ) = (realMap f).resultant (realMap (p i)) f.natDegree (p i).natDegree := h.symm
          _ = ((realMap f).roots.map (pR i).eval).prod := by
            rw [← (hf.natDegree_map (Int.castRingHom ℝ)),
              ← ((auxPoly_monic (R := ℤ) i).natDegree_map (Int.castRingHom ℝ)), ← pR_eq_map,
              Polynomial.resultant_eq_prod_eval _ _ _ le_rfl hs, (hf.map _).leadingCoeff,
              one_pow, one_mul]
      have hne (y : ℝ) (hy : y ∈ ((realMap f).roots.map (pR i).eval)) : y ≠ 0 := by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact roots_filter_ne_zero i f hf hd x hx
      have hz : z ≠ 0 := by
        intro h
        have hprod : (((realMap f).roots.map (pR i).eval).prod) ≠ 0 :=
          Multiset.prod_ne_zero (fun hzero => hne 0 hzero rfl)
        exact hprod (by rw [← hcast, h, Int.cast_zero])
      have hpos : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have hlog := Real.log_nonneg hpos
      rw [Real.log_abs, hcast, Real.log_multiset_prod hne, Multiset.map_map] at hlog
      exact hlog

theorem sum_net_nonneg (f : ℤ[X]) (hf : f.Monic) (hs : (realMap f).Splits)
    (hb : ∀ x ∈ (realMap f).roots, |x| ≤ 4)
    (hcontinuous : ∀ x : ℝ, |x| ≤ 4 → (∀ i, (pR i).eval x ≠ 0) → 0 ≤ net x)
    (hpacket : ∀ i, 0 ≤ ((pR i).roots.map net).sum) :
    0 ≤ ((realMap f).roots.map net).sum := by
  classical
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hd : ∃ i, p i ∣ f
    · obtain ⟨i, g, rfl⟩ := hd
      have hp : (p i).Monic := auxPoly_monic i
      have hg := hp.of_mul_monic_left hf
      have hdeg : g.natDegree < n := by
        rw [← hn, hp.natDegree_mul hg, auxPoly_degree]
        have : 0 < pDegree i := by fin_cases i <;> decide
        omega
      have hne := mul_ne_zero (hp.map (Int.castRingHom ℝ)).ne_zero (hg.map (Int.castRingHom ℝ)).ne_zero
      rw [Polynomial.map_mul] at hs hb ⊢
      rw [roots_mul hne] at hb ⊢
      rw [Multiset.map_add, Multiset.sum_add, ← pR_eq_map]
      exact add_nonneg (hpacket i) (ih _ hdeg g hg (hs.of_dvd hne (dvd_mul_left _ _))
        (fun x hx => hb x (Multiset.mem_add.mpr (Or.inr hx))) rfl)
    · push Not at hd
      apply Multiset.sum_nonneg
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hcontinuous x (hb x hx) fun i => roots_filter_ne_zero i f hf (hd i) x hx

end MoharD4
