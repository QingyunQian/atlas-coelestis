import Conjectures.Mohar.General.GraphMoments
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Push

open Polynomial
open scoped BigOperators
open Classical

namespace MoharGeneral

variable {K : ℕ} (p : Fin K → ℤ[X])

local notation "realMap" => Polynomial.map (Int.castRingHom ℝ)

variable (hp : ∀ i, (p i).Monic)
variable (hi : ∀ i, Irreducible ((p i).map (Int.castRingHom ℚ)))

include hp hi in
theorem dvd_of_shared_root (i : Fin K) (f : ℤ[X]) {x : ℝ}
    (hr : (realMap (p i)).eval x = 0) (hf : (realMap f).eval x = 0) : p i ∣ f := by
  let c := Int.castRingHom ℚ
  have eval_eq (g : ℤ[X]) : Polynomial.aeval x (g.map c) = (realMap g).eval x := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_map]
    congr 2
  have hmin : (p i).map c = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic (hi i) (by rw [eval_eq]; exact hr)
      ((hp i).map c)
  apply (Polynomial.map_dvd_map c Int.cast_injective (hp i)).mp
  rw [hmin]
  exact minpoly.dvd ℚ x ((eval_eq f).trans hf)

include hp hi in
theorem pR_no_common_root (hinj : Function.Injective p) {i j : Fin K} (hij : i ≠ j) {x : ℝ}
    (hr : (realMap (p i)).eval x = 0) : (realMap (p j)).eval x ≠ 0 := by
  intro hj
  have hc (i : Fin K) : Irreducible (p i) :=
    (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) (hp i)).mpr (hi i)
  exact hij (hinj (eq_of_monic_of_associated (hp i) (hp j)
    ((hc i).associated_of_dvd (hc j) (dvd_of_shared_root p hp hi i (p j) hr hj))))

include hp hi in
private theorem roots_filter_ne_zero (i : Fin K) (f : ℤ[X]) (hf : f.Monic)
    (hn : ¬ p i ∣ f) (x : ℝ) (hx : x ∈ (realMap f).roots) : (realMap (p i)).eval x ≠ 0 :=
  fun hr => hn (dvd_of_shared_root p hp hi i f hr ((mem_roots (hf.map _).ne_zero).mp hx))

include hp hi in
theorem sum_logs_nonneg (hdegPos : ∀ i, 0 < (p i).natDegree) (i : Fin K) (f : ℤ[X]) (hf : f.Monic)
    (hs : (realMap f).Splits) : 0 ≤ ((realMap f).roots.map fun x => Real.log ((realMap (p i)).eval x)).sum := by
  classical
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hd : p i ∣ f
    · obtain ⟨g, rfl⟩ := hd
      have hm : (p i).Monic := hp i
      have hg := hm.of_mul_monic_left hf
      have hdeg : g.natDegree < n := by
        rw [← hn, hm.natDegree_mul hg]
        have := hdegPos i
        omega
      rw [Polynomial.map_mul] at hs ⊢
      rw [roots_mul (mul_ne_zero (hm.map _).ne_zero (hg.map _).ne_zero), Multiset.map_add,
        Multiset.sum_add]
      have hz : (((realMap (p i)).roots).map fun x => Real.log ((realMap (p i)).eval x)).sum = 0 := by
        apply Multiset.sum_eq_zero
        simp only [Multiset.mem_map, forall_exists_index, and_imp]
        rintro y x hx rfl
        rw [(mem_roots ((hp i).map (Int.castRingHom ℝ)).ne_zero).mp hx, Real.log_zero]
      rw [hz, zero_add]
      exact ih _ hdeg g hg (hs.of_dvd (mul_ne_zero (hm.map _).ne_zero (hg.map _).ne_zero)
        (dvd_mul_left _ _)) rfl
    · let z : ℤ := f.resultant (p i)
      have hcast : (z : ℝ) = ((realMap f).roots.map (realMap (p i)).eval).prod := by
        have h := Polynomial.resultant_map_map f (p i) f.natDegree (p i).natDegree
          (Int.castRingHom ℝ)
        calc
          (z : ℝ) = (realMap f).resultant (realMap (p i)) f.natDegree (p i).natDegree := h.symm
          _ = ((realMap f).roots.map (realMap (p i)).eval).prod := by
            rw [← (hf.natDegree_map (Int.castRingHom ℝ)),
              ← ((hp i).natDegree_map (Int.castRingHom ℝ)),
              Polynomial.resultant_eq_prod_eval _ _ _ le_rfl hs, (hf.map _).leadingCoeff,
              one_pow, one_mul]
      have hne (y : ℝ) (hy : y ∈ ((realMap f).roots.map (realMap (p i)).eval)) : y ≠ 0 := by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact roots_filter_ne_zero p hp hi i f hf hd x hx
      have hz : z ≠ 0 := by
        intro h
        have hprod : (((realMap f).roots.map (realMap (p i)).eval).prod) ≠ 0 :=
          Multiset.prod_ne_zero (fun hzero => hne 0 hzero rfl)
        exact hprod (by rw [← hcast, h, Int.cast_zero])
      have hpos : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have hlog := Real.log_nonneg hpos
      rw [Real.log_abs, hcast, Real.log_multiset_prod hne, Multiset.map_map] at hlog
      exact hlog

include hp hi in
theorem sum_net_nonneg (d : ℕ) (net : ℝ → ℝ) (hdegPos : ∀ i, 0 < (p i).natDegree) (f : ℤ[X]) (hf : f.Monic) (hs : (realMap f).Splits)
    (hb : ∀ x ∈ (realMap f).roots, |x| ≤ (d : ℝ))
    (hcontinuous : ∀ x : ℝ, |x| ≤ (d : ℝ) → (∀ i, (realMap (p i)).eval x ≠ 0) → 0 ≤ net x)
    (hpacket : ∀ i, 0 ≤ ((realMap (p i)).roots.map net).sum) :
    0 ≤ ((realMap f).roots.map net).sum := by
  classical
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hd : ∃ i, p i ∣ f
    · obtain ⟨i, g, rfl⟩ := hd
      have hm : (p i).Monic := hp i
      have hg := hm.of_mul_monic_left hf
      have hdeg : g.natDegree < n := by
        rw [← hn, hm.natDegree_mul hg]
        have := hdegPos i
        omega
      have hne := mul_ne_zero (hm.map (Int.castRingHom ℝ)).ne_zero (hg.map (Int.castRingHom ℝ)).ne_zero
      rw [Polynomial.map_mul] at hs hb ⊢
      rw [roots_mul hne] at hb ⊢
      rw [Multiset.map_add, Multiset.sum_add]
      exact add_nonneg (hpacket i) (ih _ hdeg g hg (hs.of_dvd hne (dvd_mul_left _ _))
        (fun x hx => hb x (Multiset.mem_add.mpr (Or.inr hx))) rfl)
    · push Not at hd
      apply Multiset.sum_nonneg
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hcontinuous x (hb x hx) fun i => roots_filter_ne_zero p hp hi i f hf (hd i) x hx

/-- Multipliers for the spectral moment inequalities and the strict negative tail. -/
structure Dual (R : Type*) where
  a : R
  b : R
  c : R
  e : R
  g : R
  j : R
  h : R

namespace Dual

def q {R : Type*} [Ring R] (u : Dual R) (d x : R) : R :=
  u.a + u.b * x + u.c * x ^ 2 + u.e * ((4 * d - 1) * x ^ 2 - x ^ 4) -
    u.g * x ^ 3 + u.j * ((4 * d - 1) * x ^ 2 - x ^ 4 + x ^ 3)

def objective {R : Type*} [Field R] (u : Dual R) (d : R) : R :=
  u.a + d * u.c + 2 * d ^ 2 * u.e + (2 * d ^ 2 + d - 1) * u.j - u.h / 2

noncomputable def phi (u : Dual ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  u.q d x - if x < -Real.sqrt ((d : ℝ) - 1) then u.h else 0

end Dual

noncomputable def net (p : Fin K → ℤ[X]) (w : Fin K → ℝ) (u : Dual ℝ) (d : ℕ) (x : ℝ) :
    ℝ :=
  u.phi d x - ∑ i, w i * Real.log ((realMap (p i)).eval x)

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem charpoly_roots_eq_eigenvalues :
    (realMap ((G.adjMatrix ℤ).charpoly)).roots = Finset.univ.val.map (eigenvalue G) := by
  rw [int_charpoly_map, (adjHermitian G).roots_charpoly_eq_eigenvalues,
    RCLike.ofReal_real_eq_id, Function.id_comp]
  rfl

include hp hi in
theorem sum_eigenvalue_logs_nonneg (hpos : ∀ i, 0 < (p i).natDegree) (i : Fin K) :
    0 ≤ ∑ v, Real.log ((realMap (p i)).eval (eigenvalue G v)) := by
  have h := sum_logs_nonneg p hp hi hpos i (G.adjMatrix ℤ).charpoly (Matrix.charpoly_monic _)
    (int_charpoly_map G |>.symm ▸ (adjHermitian G).splits_charpoly)
  rwa [charpoly_roots_eq_eigenvalues, Multiset.map_map] at h

include hp hi in
private theorem sum_phi_nonneg {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (hpos : ∀ i, 0 < (p i).natDegree) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (u : Dual ℝ)
    (hcontinuous : ∀ x : ℝ, |x| ≤ (d : ℝ) →
      (∀ i, (realMap (p i)).eval x ≠ 0) → 0 ≤ net p w u d x)
    (hpacket : ∀ i, 0 ≤ ((realMap (p i)).roots.map (net p w u d)).sum) :
    0 ≤ ∑ v, u.phi d (eigenvalue G v) := by
  let f := (G.adjMatrix ℤ).charpoly
  have hmon : f.Monic := Matrix.charpoly_monic _
  have hs : (realMap f).Splits := int_charpoly_map G |>.symm ▸ (adjHermitian G).splits_charpoly
  have hr : (realMap f).roots = Finset.univ.val.map (eigenvalue G) := charpoly_roots_eq_eigenvalues G
  have hb : ∀ x ∈ (realMap f).roots, |x| ≤ (d : ℝ) := by
    intro x hx
    rw [hr] at hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_eigenvalue_le G hdeg v
  have hnet := sum_net_nonneg p hp hi d (net p w u d) hpos f hmon hs hb hcontinuous hpacket
  rw [hr, Multiset.map_map] at hnet
  have hsum : 0 ≤ ∑ v, net p w u d (eigenvalue G v) := hnet
  have hlogs : 0 ≤ ∑ i, w i * (∑ v, Real.log ((realMap (p i)).eval (eigenvalue G v))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sum_eigenvalue_logs_nonneg p hp hi G hpos i)
  simp only [net, Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum] at hsum
  linarith

/-- A strict bound on the size of the negative tail gives the lower median bound. -/
theorem lower_median_of_neg_tail_lt [Nonempty V]
    (t : ℝ) (hcard : 2 * Fintype.card {v : V // eigenvalue G v < t} < Fintype.card V) :
    t ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  let n := Fintype.card V
  let hA := adjHermitian G
  let ℓ : Fin n := ⟨n / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
  change t ≤ hA.eigenvalues₀ ℓ
  by_contra! hbad
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let pen := fun i : Fin n => hA.eigenvalues₀ i < t
  have he : Fintype.card {i // pen i} =
      Fintype.card {v : V // hA.eigenvalues v < t} := by
    apply Fintype.card_congr (reorder.subtypeEquiv _)
    intro i
    change hA.eigenvalues₀ i < t ↔
      hA.eigenvalues₀ (reorder.symm (reorder i)) < t
    rw [Equiv.symm_apply_apply]
  change 2 * Fintype.card {v : V // hA.eigenvalues v < t} < n at hcard
  rw [← he] at hcard
  let shift (j : Fin (n - n / 2)) : Fin n := ⟨n / 2 + j.val, by omega⟩
  let f (j : Fin (n - n / 2)) : {i // pen i} :=
    ⟨shift j, (hA.eigenvalues₀_antitone (show ℓ ≤ shift j from by
      change n / 2 ≤ n / 2 + j.val
      omega)).trans_lt hbad⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hh := congrArg (fun i : {i // pen i} => i.val.val) hab
    change n / 2 + a.val = n / 2 + b.val at hh
    omega
  have hcount := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcount
  omega

include hp hi in
theorem neg_tail_lt_of_cert [Nonempty V] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (hpos : ∀ i, 0 < (p i).natDegree) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (u : Dual ℝ)
    (hc : 0 ≤ u.c) (he : 0 ≤ u.e) (hg : 0 ≤ u.g) (hj : 0 ≤ u.j) (hh : 0 ≤ u.h)
    (hodd : u.j = 0 ∨ Odd d) (hobj : u.objective d < 0)
    (hcontinuous : ∀ x : ℝ, |x| ≤ (d : ℝ) →
      (∀ i, (realMap (p i)).eval x ≠ 0) → 0 ≤ net p w u d x)
    (hpacket : ∀ i, 0 ≤ ((realMap (p i)).roots.map (net p w u d)).sum) :
    2 * Fintype.card {v : V // eigenvalue G v < -Real.sqrt ((d : ℝ) - 1)} < Fintype.card V := by
  by_contra! h
  have hcard : (Fintype.card V : ℝ) ≤
      2 * (Fintype.card {v : V // eigenvalue G v < -Real.sqrt ((d : ℝ) - 1)} : ℝ) := by
    exact_mod_cast h
  have hpenalty :
      (∑ v : V, if eigenvalue G v < -Real.sqrt ((d : ℝ) - 1) then u.h else 0) =
        u.h * (Fintype.card {v : V // eigenvalue G v < -Real.sqrt ((d : ℝ) - 1)} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  have hsum := sum_phi_nonneg p hp hi G hdeg hpos w hw u hcontinuous hpacket
  simp only [Dual.phi, Dual.q, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_eigenvalue, mul_zero, add_zero] at hsum
  rw [hpenalty] at hsum
  have htwo := mul_le_mul_of_nonneg_left (sum_eigenvalue_sq_le G hdeg) hc
  have hfour := mul_le_mul_of_nonneg_left (sum_eigenvalue_moment_bound G d) he
  have hthree := mul_nonneg hg (sum_eigenvalue_cube_nonneg G)
  have hodd' :
      u.j * (∑ v, ((4 * (d : ℝ) - 1) * eigenvalue G v ^ 2 - eigenvalue G v ^ 4 +
          eigenvalue G v ^ 3)) ≤ u.j * ((2 * (d : ℝ) ^ 2 + d - 1) * Fintype.card V) := by
    rcases hodd with hz | ho
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (sum_eigenvalue_odd_moment_bound G ho hdeg) hj
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hfour hodd'
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmul := mul_neg_of_neg_of_pos hobj hn
  have htail := mul_le_mul_of_nonneg_left hcard hh
  simp only [Dual.objective] at hmul
  linarith

include hp hi in
theorem mohar_lower_bound_of_cert [Nonempty V] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (hpos : ∀ i, 0 < (p i).natDegree) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (u : Dual ℝ)
    (hc : 0 ≤ u.c) (he : 0 ≤ u.e) (hg : 0 ≤ u.g) (hj : 0 ≤ u.j) (hh : 0 ≤ u.h)
    (hodd : u.j = 0 ∨ Odd d) (hobj : u.objective d < 0)
    (hcontinuous : ∀ x : ℝ, |x| ≤ (d : ℝ) →
      (∀ i, (realMap (p i)).eval x ≠ 0) → 0 ≤ net p w u d x)
    (hpacket : ∀ i, 0 ≤ ((realMap (p i)).roots.map (net p w u d)).sum) :
    -Real.sqrt ((d : ℝ) - 1) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
  lower_median_of_neg_tail_lt G _
    (neg_tail_lt_of_cert p hp hi G hdeg hpos w hw u hc he hg hj hh hodd hobj hcontinuous hpacket)

end Graph
end MoharGeneral
