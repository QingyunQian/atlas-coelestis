import Mathlib

open Finset Set
open scoped BigOperators

noncomputable section

namespace Papers.DeficiencyTheory.D1T

variable {V : Type*} [Fintype V]

abbrev Vec (V : Type*) := V → ℝ

def lap (w : V → V → ℝ) : Vec V →ₗ[ℝ] Vec V where
  toFun z j := ∑ i, (w i j * z i - w j i * z j)
  map_add' x y := by
    ext j
    change (∑ i, (w i j * (x i + y i) - w j i * (x j + y j))) =
      (∑ i, (w i j * x i - w j i * x j)) +
      ∑ i, (w i j * y i - w j i * y j)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  map_smul' c x := by
    ext j
    change (∑ i, (w i j * (c * x i) - w j i * (c * x j))) =
      c * ∑ i, (w i j * x i - w j i * x j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

def pair (a z : Vec V) : ℝ := ∑ i, a i * z i

def flag (S : Set V) (i : V) : ℝ := by
  classical
  exact if i ∈ S then 1 else 0

def upper (a : Vec V) (t : ℝ) : Set V := {i | t ≤ a i}

/-- Cut characterization of connectedness of the undirected positive support. -/
def CutConnected (w : V → V → ℝ) : Prop :=
  ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
    ∃ i j, 0 < w i j ∧
      ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S))

theorem pair_lap (w : V → V → ℝ) (a z : Vec V) :
    pair a (lap w z) =
      ∑ i, ∑ j, w i j * z i * (a j - a i) := by
  classical
  calc
    _ = (∑ j, ∑ i, a j * (w i j * z i)) -
        ∑ j, ∑ i, a j * (w j i * z j) := by
          simp [pair, lap, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    _ = (∑ i, ∑ j, a j * (w i j * z i)) -
        ∑ i, ∑ j, a i * (w i j * z i) := by
          exact congrArg₂ (fun x y : ℝ => x - y) Finset.sum_comm rfl
    _ = _ := by
          simp only [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring

theorem sum_lap (w : V → V → ℝ) (z : Vec V) :
    ∑ i, lap w z i = 0 := by
  simpa [pair] using pair_lap w (fun _ => 1) z

theorem signed_cut (w : V → V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hc : CutConnected w)
    (S : Set V) (hi : S.Nonempty) (ho : Sᶜ.Nonempty)
    (z : Vec V) (hin : ∀ i ∈ S, 0 < z i)
    (hout : ∀ i ∉ S, z i < 0) :
    pair (flag S) (lap w z) < 0 := by
  classical
  rw [pair_lap]
  let e (i j : V) := w i j * z i * (flag S j - flag S i)
  change (∑ i, ∑ j, e i j) < 0
  have hn (i j : V) : e i j ≤ 0 := by
    by_cases h₁ : i ∈ S <;> by_cases h₂ : j ∈ S
    · simp [e, flag, h₁, h₂]
    · simp [e, flag, h₁, h₂]
      exact mul_nonneg (hw i j) (hin i h₁).le
    · simpa [e, flag, h₁, h₂] using
        mul_nonpos_of_nonneg_of_nonpos (hw i j) (hout i h₁).le
    · simp [e, flag, h₁, h₂]
  obtain ⟨i, j, wij, hij⟩ := hc S hi ho
  have hs : e i j < 0 := by
    rcases hij with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa [e, flag, h₁, h₂] using mul_pos wij (hin i h₁)
    · simpa [e, flag, h₁, h₂] using mul_neg_of_pos_of_neg wij (hout i h₁)
  exact Finset.sum_neg'
    (fun x _ => Finset.sum_nonpos fun y _ => hn x y)
    ⟨i, mem_univ _, Finset.sum_neg' (fun y _ => hn i y)
      ⟨j, mem_univ _, hs⟩⟩

theorem upper_slope (w : V → V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hc : CutConnected w)
    (p h g : Vec V) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hk : ∀ i, 0 ≤ p i - s * h i)
    (Hh : lap w h = g) (Hp : lap w p = s • g)
    (t : ℝ) (lo : ∃ i, h i / p i < t) (hi : ∃ i, t ≤ h i / p i) :
    pair (flag (upper (fun i => h i / p i) t)) g < 0 := by
  classical
  let r : Vec V := fun i => h i / p i
  let S := upper r t
  let B := Finset.univ.filter (fun i => r i < t)
  obtain ⟨i₀, hi₀⟩ := lo
  obtain ⟨j₀, hj₀⟩ := hi
  have hB : B.Nonempty := ⟨i₀, by simpa [B, r] using hi₀⟩
  obtain ⟨b, hb, hmax⟩ := B.exists_max_image r hB
  have hbt : r b < t := (Finset.mem_filter.mp hb).2
  let c := (r b + t) / 2
  have hbc : r b < c := by dsimp [c]; linarith
  have hct : c < t := by dsimp [c]; linarith
  have rcancel (i : V) : r i * p i = h i := by
    exact div_mul_cancel₀ _ (hp i).ne'
  have K (i : V) : s * r i ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right (hp i)).mp
    rw [mul_assoc, rcancel, one_mul]
    linarith [hk i]
  have hcoef : 0 < 1 - c * s := by
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have H := mul_lt_mul_of_neg_left hbc hs
      nlinarith [K b]
    · simp [hs]
    · have H := mul_lt_mul_of_pos_left
          (lt_of_lt_of_le hct (show t ≤ r j₀ from hj₀)) hs
      nlinarith [K j₀]
  let z := h - c • p
  have hz (i : V) : z i = (r i - c) * p i := by
    change h i - c * p i = _
    rw [sub_mul, rcancel]
  have H := signed_cut w hw hc S
    ⟨j₀, hj₀⟩ ⟨i₀, not_le.mpr hi₀⟩ z
    (fun i hi => by
      rw [hz]
      exact mul_pos (sub_pos.mpr (hct.trans_le hi)) (hp i))
    (fun i hi => by
      have hh : r i < t := lt_of_not_ge hi
      have hb' : i ∈ B := Finset.mem_filter.mpr ⟨mem_univ _, hh⟩
      rw [hz]
      exact mul_neg_of_neg_of_pos
        (sub_neg.mpr ((hmax i hb').trans_lt hbc)) (hp i))
  have Az : lap w z = (1 - c * s) • g := by
    dsimp [z]
    rw [map_sub, map_smul, Hh, Hp]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Az] at H
  have fac : pair (flag S) ((1 - c * s) • g) =
      (1 - c * s) * pair (flag S) g := by
    unfold pair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ * ((1 - c * s) * g i) = _
    ring
  rw [fac] at H
  exact lt_of_not_ge (fun hh => (not_lt_of_ge (mul_nonneg hcoef.le hh)) H)

/-- Finite summation by levels. Equal values are clipped together. -/
theorem pairing_of_upper_cuts [Nonempty V] (a g : Vec V)
    (mass : ∑ i, g i = 0)
    (cuts : ∀ t, (∃ i, a i < t) → (∃ i, t ≤ a i) →
      pair (flag (upper a t)) g < 0) :
    pair a g ≤ 0 ∧ ((∃ i j, a i < a j) → pair a g < 0) := by
  classical
  suffices aux : ∀ (T : Finset ℝ) (f : Vec V),
      (∀ i, f i ∈ T) →
      (∀ t, (∃ i, f i < t) → (∃ i, t ≤ f i) →
        pair (flag (upper f t)) g < 0) →
      pair f g ≤ 0 ∧ ((∃ i j, f i < f j) → pair f g < 0) by
    exact aux (univ.image a) a (fun i => mem_image_of_mem _ (mem_univ i)) cuts
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro f hf _
    exact False.elim (Finset.notMem_empty _ (hf (Classical.arbitrary V)))
  | insert b T hb ih =>
    intro f hf H
    by_cases hit : ∃ i, f i = b
    · by_cases other : ∃ i, f i ≠ b
      · obtain ⟨i, hi⟩ := other
        obtain ⟨j, hj⟩ := hit
        have old (v : V) (hv : f v ≠ b) : f v ∈ T :=
          (Finset.mem_insert.mp (hf v)).resolve_left hv
        have hT : T.Nonempty := ⟨f i, old i hi⟩
        let m := T.max' hT
        have hm : m ∈ T := T.max'_mem hT
        have hmb : m < b := hb _ hm
        let q : Vec V := fun v => min (f v) m
        have hq (v : V) : q v ∈ T := by
          by_cases hv : f v = b
          · simpa [q, hv, min_eq_right hmb.le] using hm
          · have hv_le : f v ≤ m := T.le_max' _ (old v hv)
            simpa only [q, min_eq_left hv_le] using old v hv
        have Hq : ∀ t, (∃ v, q v < t) → (∃ v, t ≤ q v) →
            pair (flag (upper q t)) g < 0 := by
          rintro t ⟨v, hv⟩ ⟨u, hu⟩
          have htm : t ≤ m := hu.trans (min_le_right _ _)
          have eqS : upper q t = upper f t := by
            ext x
            simp [upper, q, htm]
          rw [eqS]
          apply H t _ ⟨u, hu.trans (min_le_left _ _)⟩
          exact ⟨v, lt_of_not_ge (fun hh => hv.not_ge (le_min hh htm))⟩
        have hcut := H b ⟨i, hb _ (old i hi)⟩ ⟨j, hj.ge⟩
        have decomp : pair f g =
            pair q g + (b - m) * pair (flag (upper f b)) g := by
          unfold pair
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : f v = b
          · simp [q, flag, upper, hv, min_eq_right hmb.le]
            ring
          · have hvm : f v ≤ m := T.le_max' _ (old v hv)
            have hvb := hb _ (old v hv)
            simp [q, flag, upper, min_eq_left hvm, not_le.mpr hvb]
        have neg : pair f g < 0 := by
          rw [decomp]
          exact add_neg_of_nonpos_of_neg (ih q hq Hq).1
            (mul_neg_of_pos_of_neg (sub_pos.mpr hmb) hcut)
        exact ⟨neg.le, fun _ => neg⟩
      · push Not at other
        have zero : pair f g = 0 := by
          simp only [pair, other, ← Finset.mul_sum, mass, mul_zero]
        refine ⟨zero.le, ?_⟩
        rintro ⟨i, j, hij⟩
        simp [other] at hij
    · push Not at hit
      exact ih f (fun i => (Finset.mem_insert.mp (hf i)).resolve_left (hit i)) H

theorem balanced_pairing_strictAnti [Nonempty V]
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hc : CutConnected w)
    (p h : Vec V) (s : ℝ) (hp : ∀ i, 0 < p i)
    (hk : ∀ i, 0 ≤ p i - s * h i)
    (Hp : lap w p = s • lap w h)
    (hn : ∃ i j, h i / p i < h j / p j) :
    pair (fun i => h i / p i) (lap w h) < 0 :=
  (pairing_of_upper_cuts _ _ (sum_lap w h)
    (upper_slope w hw hc p h _ s hp hk rfl Hp)).2 hn

end Papers.DeficiencyTheory.D1T
