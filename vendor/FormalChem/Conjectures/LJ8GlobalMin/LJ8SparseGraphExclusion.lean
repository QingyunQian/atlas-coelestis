import Conjectures.LJ8GlobalMin.LJ8SoundnessKernel
import Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation

open scoped BigOperators
open LJ8SoundnessKernel

namespace LJ8SparseGraphExclusion

/-- Rational endpoints of the strong and weak squared-distance boxes. -/
def strongLo : ℚ := (9013 / 10000) ^ 2
def strongHi : ℚ := 4400705370155879 / 2251799813685248
def weakLo : ℚ := 2200352685077939 / 1125899906842624
def diameterSq : ℚ := (24827 / 10000) ^ 2
def witnessUpper : ℚ := -1982148919215 / 100000000000

/-- A traceless tensor PSD direction. -/
structure TracelessCut (n : ℕ) where
  direction : Edge n → ℚ

/-- A centered Gram PSD direction. -/
structure GramCut (n : ℕ) where
  direction : Fin n → ℚ

/-- The product of two signed slacks at the endpoints of distance intervals. -/
structure RLTCut (ι : Type*) where
  left : ι
  right : ι
  leftUpper : Bool
  rightUpper : Bool

theorem TracelessCut.sound {n : ℕ} (cut : TracelessCut n) (X : Config n) :
    0 ≤ ∑ e, ∑ f, (cut.direction e : ℝ) * (cut.direction f : ℝ) *
      liftedTensorEntry (fun g h => edgeSqDist X g * edgeSqDist X h) e f :=
  traceless_tensor_lifted_cut_nonneg X _

theorem GramCut.sound {n : ℕ} (cut : GramCut n) (X : Config n) :
    0 ≤ ∑ i, ∑ j, (cut.direction i : ℝ) * (cut.direction j : ℝ) * centeredGram X i j :=
  centered_gram_psd X _

def RLTCut.slack (upper : Bool) (lo hi x : ℝ) : ℝ :=
  if upper then hi - x else x - lo

theorem RLTCut.sound {ι : Type*} (cut : RLTCut ι) (lo hi z : ι → ℝ)
    (hbox : ∀ i, lo i ≤ z i ∧ z i ≤ hi i) :
    0 ≤ RLTCut.slack cut.leftUpper (lo cut.left) (hi cut.left) (z cut.left) *
      RLTCut.slack cut.rightUpper (lo cut.right) (hi cut.right) (z cut.right) := by
  have hslack (i : ι) (upper : Bool) : 0 ≤ RLTCut.slack upper (lo i) (hi i) (z i) := by
    cases upper
    · exact sub_nonneg.mpr (hbox i).1
    · exact sub_nonneg.mpr (hbox i).2
  exact mul_nonneg (hslack _ _) (hslack _ _)

/-- Only rows with supplied multipliers need appear in a rational dual certificate. -/
structure DualLowerCertificate (ι κ : Type*) where
  rows : κ → ι → ℚ
  rhs : κ → ℚ
  weights : κ → ℚ
  lower : ι → ℚ
  upper : ι → ℚ
  cost : ι → ℚ

def DualLowerCertificate.bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cert : DualLowerCertificate ι κ) : ℚ :=
  -(∑ k, cert.weights k * cert.rhs k) +
    ∑ i, let c := cert.cost i + ∑ k, cert.weights k * cert.rows k i
         min (c * cert.lower i) (c * cert.upper i)

theorem DualLowerCertificate.sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cert : DualLowerCertificate ι κ) (z : ι → ℝ)
    (hweights : ∀ k, 0 ≤ cert.weights k)
    (hrows : ∀ k, (∑ i, (cert.rows k i : ℝ) * z i) ≤ (cert.rhs k : ℝ))
    (hbox : ∀ i, (cert.lower i : ℝ) ≤ z i ∧ z i ≤ (cert.upper i : ℝ)) :
    (cert.bound : ℝ) ≤ ∑ i, (cert.cost i : ℝ) * z i := by
  have h := lp_dual_certificate_sound
    (fun k i => (cert.rows k i : ℝ)) (fun k => (cert.rhs k : ℝ))
    (fun i => (cert.lower i : ℝ)) (fun i => (cert.upper i : ℝ))
    (fun i => (cert.cost i : ℝ)) (fun k => (cert.weights k : ℝ)) z
    (fun k => by exact_mod_cast hweights k) hrows hbox
  simpa only [DualLowerCertificate.bound, Rat.cast_add, Rat.cast_neg, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_min] using h

/-- A Farkas certificate is a box-constrained dual certificate of a positive lower
bound for the zero objective. -/
structure FarkasCertificate (ι κ : Type*) where
  dual : DualLowerCertificate ι κ
  zeroCost : ∀ i, dual.cost i = 0

theorem FarkasCertificate.sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cert : FarkasCertificate ι κ) (z : ι → ℝ) (hpositive : 0 < cert.dual.bound)
    (hweights : ∀ k, 0 ≤ cert.dual.weights k)
    (hrows : ∀ k, (∑ i, (cert.dual.rows k i : ℝ) * z i) ≤ (cert.dual.rhs k : ℝ))
    (hbox : ∀ i, (cert.dual.lower i : ℝ) ≤ z i ∧ z i ≤ (cert.dual.upper i : ℝ)) : False := by
  have h := cert.dual.sound z hweights hrows hbox
  have hp : (0 : ℝ) < (cert.dual.bound : ℝ) := by exact_mod_cast hpositive
  simp only [cert.zeroCost, Rat.cast_zero, zero_mul, Finset.sum_const_zero] at h
  exact (not_lt_of_ge h) hp

noncomputable section

private theorem sqDist_swap {n : ℕ} (X : Config n) (i j : Fin n) :
    sqDist X i j = sqDist X j i := by
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem support_of_mul {q a b c : ℝ} (hq : 0 < q)
    (h : 0 ≤ 1 - 2 * q ^ 3 - (a * q ^ 2 + b * q + c) * q ^ 6) :
    a * q ^ 2 + b * q + c ≤ ljPair q := by
  apply le_of_mul_le_mul_of_pos_right _ (pow_pos hq 6)
  unfold ljPair
  convert sub_nonneg.mp h using 1
  field_simp


private def zeroA : ℝ := (10452152526564125498211929898170166015625 / 2171398419571597831272129253590362233702)
private def zeroB : ℝ := (-913610078413086449982569560897453676171875 / 69484749426291130600708136114891591478464)
private def zeroC : ℝ := (44605455426559953322615391571899866734375 / 6316795402390102781882557828626508316224)

private def zeroFactor (q : ℝ) : ℝ :=
  (15625000 / 23647151) * q ^ 0 + (93527734375000 / 50835250037891) * q ^ 1 + (382616414265136718750 / 109282621251705836231) * q ^ 2 + (1021567195731725041335937500 / 234929331492263356085066171) * q ^ 3 + (4778352229656244830101977197265625 / 1010074432023019438747332471023422) * q ^ 4 + (10452152526564125498211929898170166015625 / 2171398419571597831272129253590362233702) * q ^ 5

private theorem zeroSupport (q : ℝ) (hq : 0 < q) (hh : q ≤ 195431 / 100000) :
    zeroA * q ^ 2 + zeroB * q + zeroC ≤ ljPair q := by
  apply support_of_mul hq
  have hf : 1 - 2 * q ^ 3 - (zeroA * q ^ 2 + zeroB * q + zeroC) * q ^ 6 =
      (q - 22 / 25) ^ 2 * (195431 / 100000 - q) * zeroFactor q := by
    unfold zeroA zeroB zeroC zeroFactor
    ring
  rw [hf]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)) (by unfold zeroFactor; positivity)

theorem lj8_zero_weak_a_minus_energy_gt (X : Config 8)
    (box : ∀ p ∈ unorderedPairs 8,
      (strongLo : ℝ) ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (strongHi : ℝ)) :
    -(89 / 5 : ℝ) < ljEnergy X := by
  let S := ∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2
  let T := ∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2 ^ 2
  have hmoment : S ^ 2 ≤ 24 * T := rank3_distance_moment_ineq_eight X
  have hcard : (unorderedPairs 8).card = 28 := by decide
  have hcoeff : 0 < zeroA := by norm_num [zeroA]
  have hsum : zeroA * T + zeroB * S + 28 * zeroC ≤ ljEnergy X := by
    have h := Finset.sum_le_sum (s := unorderedPairs 8) fun p hp =>
      zeroSupport (sqDist X p.1 p.2)
        (lt_of_lt_of_le (by norm_num [strongLo]) (box p hp).1)
        ((box p hp).2.trans (by norm_num [strongHi]))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      hcard, nsmul_eq_mul, Nat.cast_ofNat, S, T, ljEnergy] using h
  have hnonneg : 0 ≤ zeroA / 24 * (S + 12 * zeroB / zeroA) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hcomplete : zeroA * (S ^ 2 / 24) + zeroB * S + 28 * zeroC =
      zeroA / 24 * (S + 12 * zeroB / zeroA) ^ 2 +
        (28 * zeroC - 6 * zeroB ^ 2 / zeroA) := by
    field_simp [hcoeff.ne']
    ring
  have hmul : zeroA * (S ^ 2 / 24) ≤ zeroA * T :=
    mul_le_mul_of_nonneg_left (by linarith) hcoeff.le
  have hbound : -(89 / 5 : ℝ) < 28 * zeroC - 6 * zeroB ^ 2 / zeroA := by
    norm_num [zeroA, zeroB, zeroC]
  linarith

theorem lj8_zero_weak_a_minus_excluded (X : Config 8)
    (box : ∀ p ∈ unorderedPairs 8,
      (strongLo : ℝ) ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (strongHi : ℝ)) :
    (witnessUpper : ℝ) < ljEnergy X :=
  (by norm_num [witnessUpper] : (witnessUpper : ℝ) < -(89 / 5 : ℝ)).trans
    (lj8_zero_weak_a_minus_energy_gt X box)

private abbrev Pair := Fin 8 × Fin 8

private def color (i : Fin 8) : Bool := decide (i < 2)

private def relabelings : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := {σ | ∀ i, color (σ i) = color i}
  one_mem' := fun _ => rfl
  mul_mem' {a b} ha hb := fun i => (ha (b i)).trans (hb i)
  inv_mem' {a} ha := by
    intro i
    simpa using (ha (a.symm i)).symm

private def relabel (σ : Equiv.Perm (Fin 8)) (X : Config 8) : Config 8 :=
  fun i => X (σ i)

private theorem relabel_extend (pairs : List Pair)
    (hc : ∀ p ∈ pairs, color p.1 = color p.2)
    (he : ∀ p ∈ pairs, ∀ r ∈ pairs, p.1 = r.1 ↔ p.2 = r.2) :
    ∃ σ : relabelings, ∀ p ∈ pairs, σ.val p.1 = p.2 := by
  induction pairs with
  | nil => exact ⟨1, by simp⟩
  | cons p ps ih =>
    obtain ⟨σ, hs⟩ := ih (fun r hr => hc r (List.mem_cons_of_mem _ hr))
      (fun r hr t ht => he r (List.mem_cons_of_mem _ hr) t (List.mem_cons_of_mem _ ht))
    let a := σ.val p.1
    let b := p.2
    have hab : color a = color b := (σ.property p.1).trans (hc p (by simp))
    have hswap : Equiv.swap a b ∈ relabelings := by
      intro i
      by_cases hia : i = a
      · subst i
        simpa using hab.symm
      by_cases hib : i = b
      · subst i
        simpa using hab
      rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    refine ⟨⟨Equiv.swap a b * σ.val, relabelings.mul_mem hswap σ.property⟩, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Equiv.swap_apply_left _ _
    change Equiv.swap a b (σ.val r.1) = r.2
    rw [hs r hr]
    by_cases h : p.1 = r.1
    · have h₂ := (he p (by simp) r (List.mem_cons_of_mem _ hr)).mp h
      have h₁ : a = r.2 := (congrArg σ.val h).trans (hs r hr)
      rw [h₁, show b = r.2 from h₂, Equiv.swap_self]
      rfl
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h₁
        exact h (σ.val.injective (h₁.symm.trans (hs r hr).symm))
      · intro h₂
        exact h ((he p (by simp) r (List.mem_cons_of_mem _ hr)).mpr h₂.symm)

private inductive Variable
  | distance (p : Pair)
  | product (p r : Pair)
  | energy (p : Pair)
  | one
  deriving DecidableEq

private def value (X : Config 8) : Variable → ℝ
  | .distance p => sqDist X p.1 p.2
  | .product p r => sqDist X p.1 p.2 * sqDist X r.1 r.2
  | .energy p => ljPair (sqDist X p.1 p.2)
  | .one => 1

private def pairType (p : Pair) : Nat :=
  if color p.1 then (if color p.2 then 0 else 1) else if color p.2 then 1 else 2

private def shares (p r : Pair) : Bool :=
  decide (p.1 = r.1 ∨ p.1 = r.2 ∨ p.2 = r.1 ∨ p.2 = r.2)

private def flipPair (p : Pair) : Pair := (p.2, p.1)

private def pairIndex (p r : Pair) : Nat :=
  match pairType p, pairType r with
  | 0, n => 3 + n
  | n, 0 => 3 + n
  | 1, 1 =>
    let p := if color p.1 then p else flipPair p
    let r := if color r.1 then r else flipPair r
    if p = r then 6 else if p.1 = r.1 then 7 else if p.2 = r.2 then 8 else 9
  | 1, 2 | 2, 1 => if shares p r then 10 else 11
  | _, _ => if p = r ∨ p = flipPair r then 12 else if shares p r then 13 else 14

private def orbit (v : Variable) : Fin 20 :=
  match v with
  | .distance p => if p.1 = p.2 then 19 else Fin.ofNat _ (pairType p)
  | .product p r => if p.1 = p.2 ∨ r.1 = r.2 then 19 else Fin.ofNat _ (pairIndex p r)
  | .energy p => if p.1 = p.2 then 19 else Fin.ofNat _ (15 + pairType p)
  | .one => 18

private def representative : Fin 20 → Variable := ![
  .distance (0,1), .distance (0,2), .distance (2,3),
  .product (0,1) (0,1), .product (0,1) (0,2), .product (0,1) (2,3),
  .product (0,2) (0,2), .product (0,2) (0,3), .product (0,2) (1,2),
  .product (0,2) (1,3), .product (0,2) (2,3), .product (0,2) (3,4),
  .product (2,3) (2,3), .product (2,3) (2,4), .product (2,3) (4,5),
  .energy (0,1), .energy (0,2), .energy (2,3), .one, .distance (0,0)]

private def matching (ps : List Pair) : Bool :=
  ps.all fun p => color p.1 == color p.2 &&
    ps.all fun r => (p.1 == r.1) == (p.2 == r.2)

private theorem matching_sound (ps : List Pair) (h : matching ps = true) :
    ∃ σ : relabelings, ∀ p ∈ ps, σ.val p.1 = p.2 := by
  apply relabel_extend
  · intro p hp
    have ha := (List.all_eq_true.mp h) p hp
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ha).1
  · intro p hp r hr
    have ha := (List.all_eq_true.mp h) p hp
    have hb := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2) r hr
    exact ⟨fun h => by simpa [h] using hb.symm, fun h => by simpa [h] using hb⟩

private def oriented (p : Pair) : List Pair := [p, flipPair p]

private def zipped (p r p' r' : Pair) : List Pair :=
  [(p.1,p'.1),(p.2,p'.2),(r.1,r'.1),(r.2,r'.2)]

private def pairWitness (p r p' r' : Pair) : Bool :=
  (oriented p').any (fun u => (oriented r').any (fun v => matching (zipped p r u v))) ||
  (oriented r').any (fun u => (oriented p').any (fun v => matching (zipped p r u v)))

private theorem pairWitness_sound (p r p' r' : Pair) (h : pairWitness p r p' r' = true) :
    ∃ σ : relabelings, ∀ X, value (relabel σ.val X) (.product p r) = value X (.product p' r') := by
  have haux (a b : Pair)
      (hh : (oriented a).any (fun u => (oriented b).any
        (fun v => matching (zipped p r u v))) = true) :
      ∃ σ : relabelings, ∀ X, value (relabel σ.val X) (.product p r) = value X (.product a b) := by
    obtain ⟨u, hu, hh⟩ := List.any_eq_true.mp hh
    obtain ⟨v, hv, hh⟩ := List.any_eq_true.mp hh
    obtain ⟨σ, hs⟩ := matching_sound _ hh
    refine ⟨σ, fun X => ?_⟩
    have h₁ := hs (p.1,u.1) (by simp [zipped])
    have h₂ := hs (p.2,u.2) (by simp [zipped])
    have h₃ := hs (r.1,v.1) (by simp [zipped])
    have h₄ := hs (r.2,v.2) (by simp [zipped])
    change sqDist X (σ.val p.1) (σ.val p.2) * sqDist X (σ.val r.1) (σ.val r.2) = _
    rw [h₁, h₂, h₃, h₄]
    simp only [oriented, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    have hu' : sqDist X u.1 u.2 = sqDist X a.1 a.2 := by
      rcases hu with h | h
      · rw [h]
      · rw [h]
        exact sqDist_swap X _ _
    have hv' : sqDist X v.1 v.2 = sqDist X b.1 b.2 := by
      rcases hv with h | h
      · rw [h]
      · rw [h]
        exact sqDist_swap X _ _
    exact congrArg₂ (· * ·) hu' hv' 
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact haux _ _ h
  · obtain ⟨σ, hs⟩ := haux _ _ h
    exact ⟨σ, fun X => (hs X).trans (mul_comm _ _)⟩

private def pairTest (p r : Pair) : Bool :=
  match representative (orbit (.product p r)) with
  | .product u v => pairWitness p r u v
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairTest_all : ∀ p r : Pair, p.1 ≠ p.2 → r.1 ≠ r.2 → pairTest p r = true := by
  decide +kernel

private noncomputable instance : Fintype relabelings := Fintype.ofFinite _

private noncomputable def avg (X : Config 8) (f : Config 8 → ℝ) : ℝ :=
  (∑ σ : relabelings, f (relabel σ.val X)) / Fintype.card relabelings

private theorem avg_congr_relabel (X : Config 8) (σ : relabelings)
    (f g : Config 8 → ℝ) (h : ∀ Y, f (relabel σ.val Y) = g Y) :
    avg X f = avg X g := by
  unfold avg
  congr 1
  calc
    _ = ∑ τ : relabelings, f (relabel (τ * σ).val X) :=
      (Equiv.sum_comp (Equiv.mulRight σ) (fun τ : relabelings => f (relabel τ.val X))).symm
    _ = _ := Finset.sum_congr rfl fun τ _ => h (relabel τ.val X)

private theorem dist_zero (X : Config 8) (i : Fin 8) : sqDist X i i = 0 := by
  simp [sqDist]

private theorem average_variable (X : Config 8) (v : Variable) :
    avg X (fun Y => value Y v) = avg X (fun Y => value Y (representative (orbit v))) := by
  cases v with
  | product p r =>
    by_cases h : p.1 = p.2 ∨ r.1 = r.2
    · apply avg_congr_relabel X 1
      intro Y
      have he : orbit (.product p r) = 19 := by simp [orbit, h]
      rw [he]
      rcases h with hp | hr
      · simp [representative, hp, value, dist_zero]
      · simp [representative, hr, value, dist_zero]
    · have ht := pairTest_all p r (fun hp => h (Or.inl hp)) (fun hr => h (Or.inr hr))
      generalize he : representative (orbit (.product p r)) = v at ht ⊢
      cases v <;> simp only [pairTest, he, Bool.false_eq_true] at ht
      rename_i u v
      obtain ⟨σ, hσ⟩ := pairWitness_sound p r u v ht
      exact avg_congr_relabel X σ _ _ hσ
  | one => rfl
  | distance p =>
    by_cases h : p.1 = p.2
    · apply avg_congr_relabel X 1
      intro Y
      simp [orbit, representative, h, value, dist_zero]
    · have hmatch (p : Pair) (h : p.1 ≠ p.2) : ∃ u : Pair, representative (orbit (.distance p)) = .distance u ∧
          ((oriented u).any fun t => matching [(p.1,t.1),(p.2,t.2)]) = true := by decide +revert
      obtain ⟨u, hu, hm⟩ := hmatch p h
      obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hm
      obtain ⟨σ, hs⟩ := matching_sound _ hm
      rw [hu]
      apply avg_congr_relabel X σ
      intro Y
      change sqDist Y (σ.val p.1) (σ.val p.2) = sqDist Y u.1 u.2
      rw [hs (p.1,t.1) (by simp), hs (p.2,t.2) (by simp)]
      simp only [oriented, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rfl
      · exact sqDist_swap Y _ _
  | energy p =>
    by_cases h : p.1 = p.2
    · apply avg_congr_relabel X 1
      intro Y
      simp [orbit, representative, h, value, dist_zero, ljPair]
    · have hmatch (p : Pair) (h : p.1 ≠ p.2) :
          ∃ u : Pair, representative (orbit (.energy p)) = .energy u ∧
            ((oriented u).any fun t => matching [(p.1,t.1),(p.2,t.2)]) = true := by decide +revert
      obtain ⟨u, hu, hm⟩ := hmatch p h
      obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hm
      obtain ⟨σ, hs⟩ := matching_sound _ hm
      rw [hu]
      apply avg_congr_relabel X σ
      intro Y
      change ljPair (sqDist Y (σ.val p.1) (σ.val p.2)) = ljPair (sqDist Y u.1 u.2)
      rw [hs (p.1,t.1) (by simp), hs (p.2,t.2) (by simp)]
      simp only [oriented, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rfl
      · exact congrArg ljPair (sqDist_swap Y _ _)

private abbrev Form := List (ℚ × Variable)

private def eval (z : Variable → ℝ) (f : Form) : ℝ :=
  (f.map fun (c, v) => (c : ℝ) * z v).sum

private def atom (c : ℚ) (v : Variable) : Form := [(c,v)]

private def scale (c : ℚ) (f : Form) : Form :=
  f.map fun (d,v) => (c*d,v)

private theorem eval_append (z : Variable → ℝ) (f g : Form) :
    eval z (f ++ g) = eval z f + eval z g := by simp [eval]

private theorem eval_atom (z : Variable → ℝ) (c : ℚ) (v : Variable) :
    eval z (atom c v) = (c : ℝ) * z v := by simp [eval, atom]

private theorem eval_scale (z : Variable → ℝ) (c : ℚ) (f : Form) :
    eval z (scale c f) = (c : ℝ) * eval z f := by
  induction f with
  | nil => simp [eval, scale]
  | cons dv f ih =>
    rcases dv with ⟨d,v⟩
    simpa [scale, eval, Rat.cast_mul, mul_add, mul_assoc] using
      congrArg (fun t : ℝ => (c : ℝ) * ((d : ℝ) * z v) + t) ih

private theorem eval_flatMap {α : Type*} (z : Variable → ℝ) (l : List α) (f : α → Form) :
    eval z (l.flatMap f) = (l.map fun x => eval z (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, eval_append, ih]

private def orbitValue (X : Config 8) (i : Fin 20) : ℝ :=
  avg X fun Y => value Y (representative i)

private theorem avg_eval (X : Config 8) (f : Form) :
    avg X (fun Y => eval (value Y) f) = eval (fun v => orbitValue X (orbit v)) f := by
  induction f with
  | nil => simp [avg, eval]
  | cons cv f ih =>
    rcases cv with ⟨c,v⟩
    change avg X (fun Y => (c : ℝ) * value Y v + eval (value Y) f) =
      (c : ℝ) * orbitValue X (orbit v) + eval (fun x => orbitValue X (orbit x)) f
    rw [← ih, orbitValue, ← average_variable X v]
    simp only [avg, Finset.sum_add_distrib, ← Finset.mul_sum,
      add_div, mul_div_assoc]

private def put (a : Vector ℚ 20) (t : ℚ × Variable) : Vector ℚ 20 :=
  let i := orbit t.2
  a.set i.val (a[i.val] + t.1)

private def coefficients (f : Form) : Vector ℚ 20 :=
  f.foldl put (Vector.replicate 20 0)

private def dot (a : Vector ℚ 20) (z : Fin 20 → ℝ) : ℝ :=
  ∑ i : Fin 20, (a[i.val] : ℝ) * z i

private theorem dot_put (a : Vector ℚ 20) (t : ℚ × Variable) (z : Fin 20 → ℝ) :
    dot (put a t) z = dot a z + (t.1 : ℝ) * z (orbit t.2) := by
  let j := orbit t.2
  unfold dot
  calc
    _ = ∑ i : Fin 20, ((a[i.val] : ℝ) * z i +
        if i = j then (t.1 : ℝ) * z j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp [put, j, add_mul]
      · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
        simp [put, j, h, Ne.symm hn]
    _ = _ := by simp [Finset.sum_add_distrib, j]

private theorem dot_fold (f : Form) (a : Vector ℚ 20) (z : Fin 20 → ℝ) :
    dot (f.foldl put a) z = dot a z + eval (fun v => z (orbit v)) f := by
  induction f generalizing a with
  | nil => simp [eval]
  | cons cv f ih =>
    rw [List.foldl_cons, ih, dot_put]
    rcases cv with ⟨c,v⟩
    simp [eval, add_assoc]

private theorem dot_coefficients (f : Form) (z : Fin 20 → ℝ) :
    dot (coefficients f) z = eval (fun v => z (orbit v)) f := by
  rw [coefficients, dot_fold]
  simp [dot]

private def edgeList : List Pair :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter (i < ·)).map fun j => (i,j)

private theorem edgeList_eq : edgeList.toFinset = unorderedPairs 8 := by decide
private theorem edgeList_nodup : edgeList.Nodup := by decide

private theorem sum_edges (f : Pair → ℝ) :
    (edgeList.map f).sum = ∑ p ∈ unorderedPairs 8, f p := by
  rw [← edgeList_eq, List.sum_toFinset _ edgeList_nodup]

private theorem sum_edge_subtype (f : Pair → ℝ) :
    (∑ e : Edge 8, f e.val) = ∑ p ∈ unorderedPairs 8, f p := by
  symm
  apply Finset.sum_subtype
  simp [unorderedPairs]

private def dir (a : Array ℚ) (p : Pair) : ℚ :=
  a[edgeList.idxOf p]!

private def distContrast (p r : Pair) : List (ℚ × Pair) :=
  [(1,(p.1,r.2)),(1,(p.2,r.1)),(-1,(p.1,r.1)),(-1,(p.2,r.2))]

private def tensorPart (a : Array ℚ) (es : List Pair) : Form :=
  es.flatMap fun p => edgeList.flatMap fun r =>
    scale (dir a p * dir a r)
      ((distContrast p r).flatMap (fun (c,u) =>
        (distContrast p r).map (fun (d,v) => (3*c*d, .product u v))) ++
          atom (-4) (.product p r))

private def tensor (a : Array ℚ) : Form := tensorPart a edgeList

private def addCoefficients (a b : Vector ℚ 20) : Vector ℚ 20 :=
  Vector.ofFn fun i => a[i.val] + b[i.val]

private theorem coefficients_append (f g : Form) :
    coefficients (f ++ g) = addCoefficients (coefficients f) (coefficients g) := by
  apply Vector.ext
  intro i hi
  let j : Fin 20 := ⟨i, hi⟩
  let z : Fin 20 → ℝ := fun k => if k = j then 1 else 0
  have he : dot (coefficients (f ++ g)) z =
      dot (coefficients f) z + dot (coefficients g) z := by
    simp only [dot_coefficients, eval_append]
  have hd (a : Vector ℚ 20) : dot a z = (a[i] : ℝ) := by
    simp [dot, z, j, mul_ite]
  rw [hd, hd, hd] at he
  simpa [addCoefficients] using (Rat.cast_injective (α := ℝ) (by simpa using he) :
    (coefficients (f ++ g))[i] = (coefficients f)[i] + (coefficients g)[i])

private def tensorBlock (a : Array ℚ) (k : Nat) : Form :=
  tensorPart a ((edgeList.drop (4*k)).take 4)

private theorem tensor_split (a : Array ℚ) :
    coefficients (tensor a) =
      addCoefficients (coefficients (tensorBlock a 0))
        (addCoefficients (coefficients (tensorBlock a 1))
          (addCoefficients (coefficients (tensorBlock a 2))
            (addCoefficients (coefficients (tensorBlock a 3))
              (addCoefficients (coefficients (tensorBlock a 4))
                (addCoefficients (coefficients (tensorBlock a 5))
                  (coefficients (tensorBlock a 6))))))) := by
  have he : edgeList = (edgeList.drop (4*0)).take 4 ++ (edgeList.drop (4*1)).take 4 ++
      (edgeList.drop (4*2)).take 4 ++ (edgeList.drop (4*3)).take 4 ++
      (edgeList.drop (4*4)).take 4 ++ (edgeList.drop (4*5)).take 4 ++
      (edgeList.drop (4*6)).take 4 := by decide
  unfold tensor
  refine (congrArg (fun es => coefficients (tensorPart a es)) he).trans ?_
  simp only [tensorBlock, tensorPart, List.flatMap_append, List.append_assoc, coefficients_append]

private theorem tensorEntry (X : Config 8) (p r : Pair) :
    eval (value X) ((distContrast p r).flatMap (fun (c,u) =>
      (distContrast p r).map (fun (d,v) => (3*c*d, .product u v))) ++
          atom (-4) (.product p r)) =
    3 * (sqDist X p.1 r.2 + sqDist X p.2 r.1 -
      sqDist X p.1 r.1 - sqDist X p.2 r.2) ^ 2 -
        4 * sqDist X p.1 p.2 * sqDist X r.1 r.2 := by
  simp [distContrast, eval, atom, value]
  ring

private theorem tensor_sound (a : Array ℚ) (X : Config 8) : 0 ≤ eval (value X) (tensor a) := by
  simp only [tensor, tensorPart, eval_flatMap, eval_scale, tensorEntry, Rat.cast_mul]
  simp only [sum_edges]
  have h := traceless_tensor_gram_psd X (fun e => (dir a e.val : ℝ))
  have he (e f : Edge 8) :
      12 * (coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / 3) =
      3 * (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
        sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) ^ 2 -
        4 * sqDist X e.val.1 e.val.2 * sqDist X f.val.1 f.val.2 := by
    rw [edge_inner_eq_sqDist]
    unfold edgeSqDist
    ring
  have hh := mul_nonneg (show (0 : ℝ) ≤ 12 by norm_num) h
  simp only [Finset.mul_sum] at hh
  convert hh using 1
  symm
  calc
    _ = ∑ e : Edge 8, ∑ f : Edge 8, (dir a e.val : ℝ) * (dir a f.val : ℝ) *
        (3 * (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
          sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) ^ 2 -
            4 * sqDist X e.val.1 e.val.2 * sqDist X f.val.1 f.val.2) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      rw [← he]
      ring
    _ = _ := by
      rw [← sum_edge_subtype]
      apply Finset.sum_congr rfl
      intro e _
      exact sum_edge_subtype (fun p =>
        (dir a e.val : ℝ) * (dir a p : ℝ) *
          (3 * (sqDist X e.val.1 p.2 + sqDist X e.val.2 p.1 -
            sqDist X e.val.1 p.1 - sqDist X e.val.2 p.2) ^ 2 -
              4 * sqDist X e.val.1 e.val.2 * sqDist X p.1 p.2))

private def square (c : ℚ) (a : Array ℚ) : Form :=
  atom (c*c) .one ++
    (edgeList.flatMap fun p => atom (2*c*dir a p) (.distance p)) ++
    (edgeList.flatMap fun p => edgeList.map fun r => (dir a p * dir a r, .product p r))

private theorem square_sound (c : ℚ) (a : Array ℚ) (X : Config 8) :
    0 ≤ eval (value X) (square c a) := by
  let s := ∑ p ∈ unorderedPairs 8, (dir a p : ℝ) * sqDist X p.1 p.2
  have h : eval (value X) (square c a) = ((c : ℝ) + s) ^ 2 := by
    simp only [square, eval_append, eval_atom, eval_flatMap]
    simp only [eval, List.map_map, Function.comp_def, value, Rat.cast_mul, Rat.cast_ofNat,
      mul_one, sum_edges]
    have hh (p : Pair) :
        (∑ r ∈ unorderedPairs 8, (dir a p : ℝ) * (dir a r : ℝ) *
          (sqDist X p.1 p.2 * sqDist X r.1 r.2)) = (dir a p : ℝ) * sqDist X p.1 p.2 * s := by
      dsimp [s]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    simp_rw [hh, ← Finset.sum_mul]
    have hl : (∑ p ∈ unorderedPairs 8, 2 * (c : ℝ) * (dir a p : ℝ) *
        sqDist X p.1 p.2) = 2 * (c : ℝ) * s := by
      dsimp [s]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hl]
    change (c : ℝ) * c + 2 * (c : ℝ) * s + s * s = _
    ring
  rw [h]
  exact sq_nonneg _

private def envelope (p : Pair) (a b c : ℚ) : Form :=
  atom 1 (.energy p) ++ atom (-a) (.product p p) ++ atom (-b) (.distance p) ++ atom (-c) .one

private theorem envelope_sound (X : Config 8) (p : Pair) (a b c : ℚ)
    (h : (a : ℝ) * sqDist X p.1 p.2 ^ 2 + (b : ℝ) * sqDist X p.1 p.2 + (c : ℝ)
      ≤ ljPair (sqDist X p.1 p.2)) :
    0 ≤ eval (value X) (envelope p a b c) := by
  simp [envelope, eval_append, eval_atom, value]
  linarith only [h, show sqDist X p.1 p.2 * sqDist X p.1 p.2 =
    sqDist X p.1 p.2 ^ 2 from (pow_two _).symm]

private def rlt (p r : Pair) (a b sign : ℚ) : Form :=
  scale sign (atom 1 (.product p r) ++ atom (-b) (.distance p) ++
    atom (-a) (.distance r) ++ atom (a*b) .one)

private theorem rlt_sound (X : Config 8) (p r : Pair) (a b sign : ℚ)
    (h : 0 ≤ (sign : ℝ) * ((sqDist X p.1 p.2 - (a : ℝ)) * (sqDist X r.1 r.2 - (b : ℝ)))) :
    0 ≤ eval (value X) (rlt p r a b sign) := by
  simp only [rlt, eval_scale, eval_append, eval_atom, value, Rat.cast_one, Rat.cast_neg,
    Rat.cast_mul, one_mul, mul_one]
  convert h using 1; ring

private def lo (a : ℚ) (p : Pair) : ℚ := if pairType p = 0 then a else 8123 / 10000
private def hi (b : ℚ) (p : Pair) : ℚ := if pairType p = 0 then b else 195431 / 100000

private def InBox (a b : ℚ) (X : Config 8) : Prop :=
  ∀ p : Pair, p.1 ≠ p.2 →
    (lo a p : ℝ) ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (hi b p : ℝ)

private theorem box_relabel {a b : ℚ} {X : Config 8} (h : InBox a b X) (σ : relabelings) :
    InBox a b (relabel σ.val X) := by
  intro p hp
  let r : Pair := (σ.val p.1, σ.val p.2)
  have hc : pairType r = pairType p := by
    have hσ : ∀ i, color (σ.val i) = color i := σ.property
    simp only [r, pairType, hσ]
  have hh := h r (fun hr => hp (σ.val.injective hr))
  change (lo a p : ℝ) ≤ sqDist X r.1 r.2 ∧ sqDist X r.1 r.2 ≤ (hi b p : ℝ)
  simpa only [lo, hi, hc] using hh

private def low (a : ℚ) : Variable → ℚ
  | .distance p => if p.1 = p.2 then 0 else lo a p
  | .product p r => lo a p * lo a r
  | .energy _ => -1
  | .one => 1

private def high (b : ℚ) : Variable → ℚ
  | .distance p => if p.1 = p.2 then 0 else hi b p
  | .product p r => hi b p * hi b r
  | .energy _ => 64
  | .one => 1

private theorem energy_upper_box (q : ℝ) (h : (1 / 2 : ℝ) ≤ q) : ljPair q ≤ 64 := by
  have hp : 0 < q := by linarith
  have hi : q⁻¹ ≤ 2 := by
    apply le_of_mul_le_mul_of_pos_right _ hp
    rw [inv_mul_cancel₀ hp.ne']
    linarith
  have hz := inv_nonneg.mpr hp.le
  have hp₆ := pow_le_pow_left₀ hz hi 6
  have hp₃ := pow_nonneg hz 3
  unfold ljPair
  norm_num only [show (2 : ℝ) ^ 6 = 64 by norm_num] at hp₆
  linarith

private theorem average_bounds (X : Config 8) (f : Config 8 → ℝ) (l u : ℝ)
    (h : ∀ σ : relabelings, l ≤ f (relabel σ.val X) ∧ f (relabel σ.val X) ≤ u) :
    l ≤ avg X f ∧ avg X f ≤ u := by
  have hc : (0 : ℝ) < Fintype.card relabelings := by
    exact_mod_cast Fintype.card_pos (α := ↥relabelings)
  unfold avg
  constructor
  · apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (h σ).1)
  · apply (div_le_iff₀ hc).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (h σ).2)

private theorem orbit_bounds {a b : ℚ} (ha : 1 / 2 ≤ a) {X : Config 8}
    (box : InBox a b X) (i : Fin 20) :
    (low a (representative i) : ℝ) ≤ orbitValue X i ∧
      orbitValue X i ≤ (high b (representative i) : ℝ) := by
  have hq (p : Pair) : (1 / 2 : ℝ) ≤ (lo a p : ℝ) := by
    unfold lo
    split
    · have hh : ((1 / 2 : ℚ) : ℝ) ≤ (a : ℝ) := Rat.cast_le.mpr ha
      simpa using hh
    · norm_num
  have hp (p : Pair) (hn : p.1 ≠ p.2) (σ : relabelings) :=
    box_relabel box σ p hn
  have hdist (p : Pair) (hn : p.1 ≠ p.2) (σ : relabelings) :
      (low a (.distance p) : ℝ) ≤ value (relabel σ.val X) (.distance p) ∧
      value (relabel σ.val X) (.distance p) ≤ (high b (.distance p) : ℝ) := by
    simpa [low, high, value, hn] using hp p hn σ
  have hprod (p r : Pair) (hn : p.1 ≠ p.2) (hr : r.1 ≠ r.2) (σ : relabelings) :
      (low a (.product p r) : ℝ) ≤ value (relabel σ.val X) (.product p r) ∧
      value (relabel σ.val X) (.product p r) ≤ (high b (.product p r) : ℝ) := by
    have h1 := hp p hn σ
    have h2 := hp r hr σ
    have h0 : (0 : ℝ) ≤ (lo a p : ℝ) := by linarith [hq p]
    have h00 : (0 : ℝ) ≤ (lo a r : ℝ) := by linarith [hq r]
    exact ⟨by simpa [low, value] using mul_le_mul h1.1 h2.1 h00 (h0.trans h1.1),
      by simpa [high, value] using (mul_le_mul h1.2 h2.2 (h00.trans h2.1)
        (h0.trans (h1.1.trans h1.2)))⟩
  have henergy (p : Pair) (hn : p.1 ≠ p.2) (σ : relabelings) :
      (low a (.energy p) : ℝ) ≤ value (relabel σ.val X) (.energy p) ∧
      value (relabel σ.val X) (.energy p) ≤ (high b (.energy p) : ℝ) := by
    exact ⟨by simpa [low, value] using ljPair_ge_neg_one (sqDist (relabel σ.val X) p.1 p.2),
      by simpa [high, value] using energy_upper_box _ ((hq p).trans (hp p hn σ).1)⟩
  apply average_bounds
  intro σ
  have valid : ∀ j : Fin 20, (match representative j with
      | .product p r => decide (p.1 ≠ p.2 ∧ r.1 ≠ r.2)
      | .energy p => decide (p.1 ≠ p.2)
      | _ => true) = true := by decide
  have hi := valid i
  cases h : representative i with
  | distance p =>
    by_cases hn : p.1 = p.2
    · simp [low, high, value, hn, dist_zero]
    · exact hdist p hn σ
  | product p r =>
    rw [h] at hi
    have hn : p.1 ≠ p.2 ∧ r.1 ≠ r.2 := of_decide_eq_true hi
    exact hprod p r hn.1 hn.2 σ
  | energy p =>
    rw [h] at hi
    exact henergy p (of_decide_eq_true hi) σ
  | one => simp [low, high, value]

private theorem energy_twice (X : Config 8) :
    2 * ljEnergy X = ∑ p : Pair, value X (.energy p) := by
  rw [ljEnergy, unorderedPairs, Finset.sum_filter]
  let s (p : Pair) := if p.1 < p.2 then value X (.energy p) else 0
  have h (p : Pair) : value X (.energy p) = s p + s p.swap := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [s, h, not_lt_of_gt h]
    · simp [s, value, dist_zero, ljPair]
    · simp [s, h, not_lt_of_gt h, value, sqDist_swap X i j]
  change 2 * (∑ p, s p) = _
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  change _ = _ + ∑ p, s ((Equiv.prodComm (Fin 8) (Fin 8)) p)
  rw [Equiv.sum_comp]
  ring

private theorem energy_relabel (X : Config 8) (σ : Equiv.Perm (Fin 8)) :
    ljEnergy (relabel σ X) = ljEnergy X := by
  have h := energy_twice (relabel σ X)
  change 2 * ljEnergy (relabel σ X) =
    ∑ p, value X (.energy ((Equiv.prodCongr σ σ) p)) at h
  have hs := Equiv.sum_comp (Equiv.prodCongr σ σ) (fun p => value X (.energy p))
  rw [hs] at h
  linarith only [h, energy_twice X]

private def objective : Form := edgeList.map fun p => (1, .energy p)

private theorem avg_objective (X : Config 8) :
    dot (coefficients objective) (orbitValue X) = ljEnergy X := by
  rw [dot_coefficients, ← avg_eval]
  unfold avg
  have h (Y : Config 8) : eval (value Y) objective = ljEnergy Y := by
    simpa [eval, objective, value, List.map_map, Function.comp_def, ljEnergy] using
      (sum_edges (fun p => ljPair (sqDist Y p.1 p.2)))
  simp only [h, energy_relabel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card relabelings : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ↥relabelings)
  field_simp

private def replay {k : ℕ} (a b : ℚ) (rows : Fin k → Vector ℚ 20) (weights : Fin k → ℚ) :
    DualLowerCertificate (Fin 20) (Fin k) where
  rows j i := -(rows j)[i.val]
  rhs _ := 0
  weights := weights
  cost i := (coefficients objective)[i.val]
  lower i := low a (representative i)
  upper i := high b (representative i)

private theorem replay_sound {k : ℕ} (a b : ℚ) (forms : Fin k → Form) (weights : Fin k → ℚ)
    {rows : Fin k → Vector ℚ 20}
    (ha : 1 / 2 ≤ a) (hw : ∀ j, 0 ≤ weights j)
    (hr : ∀ j, coefficients (forms j) = rows j)
    (hf : ∀ j Y, InBox a b Y → 0 ≤ eval (value Y) (forms j))
    (X : Config 8) (box : InBox a b X) :
    ((replay a b rows weights).bound : ℝ) ≤ ljEnergy X := by
  have hrows (j : Fin k) : (∑ i, ((replay a b rows weights).rows j i : ℝ) *
      orbitValue X i) ≤ ((replay a b rows weights).rhs j : ℝ) := by
    have hs : 0 ≤ avg X (fun Y => eval (value Y) (forms j)) := by
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun σ _ => hf j _ (box_relabel box σ)
    rw [avg_eval, ← dot_coefficients, hr] at hs
    simpa only [replay, Rat.cast_neg, Rat.cast_zero, neg_mul, Finset.sum_neg_distrib,
      neg_nonpos, dot] using hs
  exact ((replay a b rows weights).sound (orbitValue X) hw hrows (orbit_bounds ha box)).trans_eq
    (avg_objective X)


private theorem support0_2 (q : ℝ) (hp : 0 < q) (hl : ((19543 / 10000) : ℝ) ≤ q) (hu : q ≤ (3 : ℝ)) :
    ((0 : ℚ) : ℝ) * q ^ 2 + ((211939 / 1250000 : ℚ) : ℝ) * q + ((-5813561 / 10000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : (0 : ℝ) * q ^ 2 + ((6886140366490031067049790000 / 40613921070640645171936211721) : ℝ) * q + ((-23611147871409673714335404597 / 40613921070640645171936211721) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (1416860202859629940294979 / 142468470000000000000000) * (q - (19543 / 10000)) ^ 0 + (1273787114339397793576979 / 55685226184200000000000) * (q - (19543 / 10000)) ^ 1 + (1097762813565919036858979 / 54412818765891030000000) * (q - (19543 / 10000)) ^ 2 + (934183423431493670140979 / 106338971714180839929000) * (q - (19543 / 10000)) ^ 3 + (3980595504142108467114895 / 2078182524210236154732447) * (q - (19543 / 10000)) ^ 4 + (6886140366490031067049790000 / 40613921070640645171936211721) * (q - (19543 / 10000)) ^ 5
    have hf : 1 - 2 * q ^ 3 - ((0 : ℝ) * q ^ 2 + ((6886140366490031067049790000 / 40613921070640645171936211721) : ℝ) * q + ((-23611147871409673714335404597 / 40613921070640645171936211721) : ℝ)) * q ^ 6 =
        (q - (19543 / 10000)) * (3 - q) * f := by dsimp [f]; ring
    rw [hf]
    have hx : 0 ≤ q - (19543 / 10000) := sub_nonneg.mpr hl
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private theorem support0_3 (q : ℝ) (hp : 0 < q) (hu : q ≤ ((195431 / 100000) : ℝ)) :
    ((22339463 / 10000000 : ℚ) : ℝ) * q ^ 2 + ((-11534661 / 2000000 : ℚ) : ℝ) * q + ((12444901 / 5000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : ((63054845342447342441500684518976250000000000 / 28225765635550419938480795580236258027925503) : ℝ) * q ^ 2 + ((-162787317713633278898908835147884875137500000 / 28225765635550419938480795580236258027925503) : ℝ) * q + ((1494752646230028159956586819181075212000000 / 600548205011711062520867991068856553785649) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (250000000 / 431707079) * q ^ 0 + (6060775000000000 / 3965340469334303) * q ^ 1 + (100098034551875000000000 / 36422671303336191970871) * q ^ 2 + (1016004295168575290203500000000 / 334551596547667880653786648847) * q ^ 3 + (8599052408807504318927783350000000000 / 3072942394050642234450358392828448679) * q ^ 4 + (63054845342447342441500684518976250000000000 / 28225765635550419938480795580236258027925503) * q ^ 5
    have hf : 1 - 2 * q ^ 3 - (((63054845342447342441500684518976250000000000 / 28225765635550419938480795580236258027925503) : ℝ) * q ^ 2 + ((-162787317713633278898908835147884875137500000 / 28225765635550419938480795580236258027925503) : ℝ) * q + ((1494752646230028159956586819181075212000000 / 600548205011711062520867991068856553785649) : ℝ)) * q ^ 6 =
        (q - (47 / 50)) ^ 2 * ((195431 / 100000) - q) * f := by dsimp [f]; ring
    rw [hf]
    
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private theorem support0_4 (q : ℝ) (hp : 0 < q) (hu : q ≤ ((195431 / 100000) : ℝ)) :
    ((16584069 / 10000000 : ℚ) : ℝ) * q ^ 2 + ((-20479437 / 5000000 : ℚ) : ℝ) * q + ((2841271 / 2000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : ((543764274842165695749202036821644401117875153000000000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q ^ 2 + ((-1342973849538947397083677578303604006084289739040053000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q + ((970081272789098111627855586850930588288979341834428000000000000000 / 682850191437381481904938068621898363019887733869516179559068456961) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (25000000000000000 / 45059014707144791) * q ^ 0 + (6086197500000000000000000000 / 4228333787434612762268916649) * q ^ 1 + (1008364257256500000000000000000000000000 / 396786452925393877849968354876532711511) * q ^ 2 + (100403026624252832012851167518464050000000000000000 / 37234404174282673440215853890680275872061014434729) * q ^ 3 + (8142645494554010093956352244918284197995000000000000000000000 / 3494073056154762969564388805368126668849300949539818040940631) * q ^ 4 + (543764274842165695749202036821644401117875153000000000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) * q ^ 5
    have hf : 1 - 2 * q ^ 3 - (((543764274842165695749202036821644401117875153000000000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q ^ 2 + ((-1342973849538947397083677578303604006084289739040053000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q + ((970081272789098111627855586850930588288979341834428000000000000000 / 682850191437381481904938068621898363019887733869516179559068456961) : ℝ)) * q ^ 6 =
        (q - (480169 / 500000)) ^ 2 * ((195431 / 100000) - q) * f := by dsimp [f]; ring
    rw [hf]
    
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private theorem support0_5 (q : ℝ) (hp : 0 < q) (hu : q ≤ ((195431 / 100000) : ℝ)) :
    ((50632539 / 10000000 : ℚ) : ℝ) * q ^ 2 + ((-69277671 / 5000000 : ℚ) : ℝ) * q + ((1497957 / 200000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : ((475469663900722929445244628511713579578321840000000000000000000000000 / 93905948906350182049585510805349709422230957154584031292094062058823) : ℝ) * q ^ 2 + ((-1301117077999127381918093215953941509199308094360800000000000000000000 / 93905948906350182049585510805349709422230957154584031292094062058823) : ℝ) * q + ((12046920713531308850902370818869880965290725392946000000000000000 / 1608446789413873594189841405980331764764245707733142032648100681) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (4000000000000000 / 5995270440413631) * q ^ 0 + (382749200000000000000000000 / 205215374645001986964849189) * q ^ 1 + (8345528776120000000000000000000000000 / 2341476246943248980052055637847262797) * q ^ 2 + (1073080948456356345483780465156328000000000000000 / 240442994197446313638655462132623395634075361629) * q ^ 3 + (40393035870020357108053346503553104234400000000000000000000 / 8230254102030249009572899928774512563330514134058271372751) * q ^ 4 + (475469663900722929445244628511713579578321840000000000000000000000000 / 93905948906350182049585510805349709422230957154584031292094062058823) * q ^ 5
    have hf : 1 - 2 * q ^ 3 - (((475469663900722929445244628511713579578321840000000000000000000000000 / 93905948906350182049585510805349709422230957154584031292094062058823) : ℝ) * q ^ 2 + ((-1301117077999127381918093215953941509199308094360800000000000000000000 / 93905948906350182049585510805349709422230957154584031292094062058823) : ℝ) * q + ((12046920713531308850902370818869880965290725392946000000000000000 / 1608446789413873594189841405980331764764245707733142032648100681) : ℝ)) * q ^ 6 =
        (q - (175149 / 200000)) ^ 2 * ((195431 / 100000) - q) * f := by dsimp [f]; ring
    rw [hf]
    
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private theorem support0_6 (q : ℝ) (hp : 0 < q) (hu : q ≤ ((195431 / 100000) : ℝ)) :
    ((9806667 / 2500000 : ℚ) : ℝ) * q ^ 2 + ((-106159829 / 10000000 : ℚ) : ℝ) * q + ((55149731 / 10000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : ((102029695972922099956703184518173119755582117434000000000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q ^ 2 + ((-276124774074194436583214323497952377330176809888363124000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q + ((159936628902697957409279966341092429945330226431596562000000000000000 / 29000436351594301240243345133776279198160477645041553107204473369769) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (100000000000000000 / 157208029172591519) * q ^ 0 + (48055130000000000000000000000 / 27555532751766806160824016277) * q ^ 1 + (15768013699409000000000000000000000000000 / 4829952956156483681609605185731478887591) * q ^ 2 + (3322841076947492284736800334993922600000000000000000 / 846597515237261448754865406491899081795673213487853) * q ^ 3 + (606412022428763069267310158821764997529380000000000000000000000 / 148392201603605882588961552331903736859354338078613695407609199) * q ^ 4 + (102029695972922099956703184518173119755582117434000000000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) * q ^ 5
    have hf : 1 - 2 * q ^ 3 - (((102029695972922099956703184518173119755582117434000000000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q ^ 2 + ((-276124774074194436583214323497952377330176809888363124000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q + ((159936628902697957409279966341092429945330226431596562000000000000000 / 29000436351594301240243345133776279198160477645041553107204473369769) : ℝ)) * q ^ 6 =
        (q - (896893 / 1000000)) ^ 2 * ((195431 / 100000) - q) * f := by dsimp [f]; ring
    rw [hf]
    
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private def forms0 : Fin 18 → Form := ![
  rlt (0, 1) (0, 1) (19543 / 10000) 3 (-1),
  rlt (0, 2) (1, 2) (8123 / 10000) (8123 / 10000) (1),
  envelope (0, 1) 0 (211939 / 1250000) (-5813561 / 10000000),
  envelope (0, 2) (22339463 / 10000000) (-11534661 / 2000000) (12444901 / 5000000),
  envelope (0, 2) (16584069 / 10000000) (-20479437 / 5000000) (2841271 / 2000000),
  envelope (2, 3) (50632539 / 10000000) (-69277671 / 5000000) (1497957 / 200000),
  envelope (2, 3) (9806667 / 2500000) (-106159829 / 10000000) (55149731 / 10000000),
  square (0) #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  square (0) #[0, 3894, -6865, -6261, -1973, 1595, 9610, 3894, -6865, -6261, -1973, 1595, 9610, -10286, -8193, 6648, 19001, 46744, -45436, -30595, -18242, 9502, -28502, -16149, 11594, -1308, 26435, 38788],
  square (0) #[0, -505, -6560, -6586, -480, 4800, 9330, -505, -6560, -6586, -480, 4800, 9330, -24668, -24758, -3439, 14996, 30815, -45899, -24580, -6145, 9674, -24670, -6235, 9584, 15084, 30903, 49338],
  square (-98294) #[1410, 877, 877, 877, 877, 877, 877, 877, 877, 877, 877, 877, 877, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669, 4669],
  square (-98443) #[1620, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392, 4392],
  square (-79818) #[9322, 14264, 14264, 14264, 14264, 14264, 14264, 14264, 14264, 14264, 14264, 14264, 14264, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566, -8566],
  square (98817) #[-2465, -2515, -2515, -2515, -2515, -2515, -2515, -2515, -2515, -2515, -2515, -2515, -2515, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196, -3196],
  tensor #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827],
  tensor #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828],
  square (-26054) #[-10982, -18559, -18559, -18559, -18559, -18559, -18559, -18559, -18559, -18559, -18559, -18559, -18559, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380, 18380],
  square (44450) #[9555, 16573, 16573, 16573, 16573, 16573, 16573, 16573, 16573, 16573, 16573, 16573, 16573, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582, -17582]]

private def weights0 : Fin 18 → ℚ := ![
  (10623 / 10000), (98179 / 10000), 1, (471 / 50), (129 / 50), (15367 / 2000), (14633 / 2000), (26729 / 100000000000000), (8087 / 50000000000000), (31647 / 25000000000000), (43131 / 6250000000000), (477081 / 100000000000000), (8959 / 50000000000000), (60527 / 20000000000000), (14759 / 1200000000000000), (21983 / 1200000000000000), (1373 / 100000000000000), (8681 / 100000000000000)]

private def reduced0 : Fin 18 → Vector ℚ 20 := ![
  #v[(49543 / 10000), 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-58629 / 10000), 0],
  #v[0, (-8123 / 5000), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (65983129 / 100000000), 0],
  #v[(-211939 / 1250000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (5813561 / 10000000), 0],
  #v[0, (11534661 / 2000000), 0, 0, 0, 0, (-22339463 / 10000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-12444901 / 5000000), 0],
  #v[0, (20479437 / 5000000), 0, 0, 0, 0, (-16584069 / 10000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-2841271 / 2000000), 0],
  #v[0, 0, (69277671 / 5000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-50632539 / 10000000), 0, 0, 0, 0, 1, (-1497957 / 200000), 0],
  #v[0, 0, (106159829 / 10000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-9806667 / 2500000), 0, 0, 0, 0, 1, (-55149731 / 10000000), 0],
  #v[0, 0, 0, 0, 0, 0, 10000337088, 50001685440, -10000337088, -50001685440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #v[0, 0, 0, 0, 0, 0, 400560872, -400560872, 400560872, -400560872, 11092495012, -11092495012, 9599309249, 19198618496, -28797927744, 0, 0, 0, 0, 0],
  #v[0, 0, 0, 0, 0, 0, 393966642, -393966640, 393966642, -393966640, 11004689752, -11004689752, 9606079542, 19212159084, -28818238626, 0, 0, 0, 0, 0],
  #v[-277189080, -2068892112, -13768040580, 1988100, 29677680, 197498700, 9229548, 46147740, 9229548, 46147740, 491365560, 982731120, 326993415, 2615947320, 1961960490, 0, 0, 0, 9661710436, 0],
  #v[-318955320, -2811532080, -12970849680, 2624400, 46267200, 213451200, 16993200, 84966000, 16993200, 84966000, 627177600, 1254355200, 289344960, 2314759680, 1736069760, 0, 0, 0, 9691024249, 0],
  #v[-1488126792, -27324574848, 20511629640, 86899684, 3191256192, -2395567560, 2441540352, 12207701760, 2441540352, 12207701760, -14662250880, -29324501760, 1100645340, 8805162720, 6603872040, 0, 0, 0, 6370913124, 0],
  #v[-487167810, -5964594120, -9474573960, 6076225, 148787400, 236344200, 75902700, 379513500, 75902700, 379513500, 964552800, 1929105600, 153216240, 1225729920, 919297440, 0, 0, 0, 9764799489, 0],
  #v[0, 0, 0, 32457178616, -60443498304, -69919852440, 684258336648, -607090991400, -289176552936, 266000816520, -615571508160, 313189712640, 1604902851480, -2142451405920, 408762668880, 0, 0, 0, 0, -408186906600],
  #v[0, 0, 0, 32389329672, -60116037696, -70223778360, 683177393256, -606402836520, -289679141784, 266502584280, -613100946720, 312059112960, 1603828564680, -2141763576960, 408796980480, 0, 0, 0, 0, -407898674172],
  #v[572250056, 11604868464, -14366175600, 120604324, 4891558512, -6055474800, 4133237772, 20666188860, 4133237772, 20666188860, -40933730400, -81867460800, 5067366000, 40538928000, 30404196000, 0, 0, 0, 678810916, 0],
  #v[849439500, 17680076400, -23445597000, 91298025, 3800520360, -5039880300, 3295971948, 16479859740, 3295971948, 16479859740, -34966378320, -69932756640, 4636900860, 37095206880, 27821405160, 0, 0, 0, 1975802500, 0]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part0 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 0) =
      #v[0, 0, 0, 19253729714, -22592046456, -39178020660, 203338211292, -172824617160, -148610068704, 131594376780, -85382627400, 39148714080, 40920013890, -29361535560, 0, 0, 0, 0, 0, -31967055480] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part1 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 1) =
      #v[0, 0, 0, 5868199512, -16822867488, 5624125920, 77583362976, -56848362480, -4612506192, 1874708640, -113843503200, 52198285440, 54560018520, -39148714080, 0, 0, 0, 0, 0, -17905028400] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part2 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 2) =
      #v[0, 0, 0, 5868199512, -16822867488, 5624125920, 77583362976, -56848362480, -4612506192, 1874708640, -113843503200, 52198285440, 54560018520, -39148714080, 0, 0, 0, 0, 0, -17905028400] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part3 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 3) =
      #v[0, 0, 0, 1467049878, -4205716872, -7273191540, 80667352476, -75483602352, -27190795608, 26506346220, -83269075512, 44368542624, 301884563814, -414788231256, 81752533776, 0, 0, 0, 0, -71662964544] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part4 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 4) =
      #v[0, 0, 0, 0, 0, -11572297360, 81695348976, -81695348976, -34716892080, 34716892080, -73077599616, 41758628352, 384326078912, -540001403648, 109003378368, 0, 0, 0, 0, -89582276592] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part5 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 5) =
      #v[0, 0, 0, 0, 0, -11572297360, 81695348976, -81695348976, -34716892080, 34716892080, -73077599616, 41758628352, 384326078912, -540001403648, 109003378368, 0, 0, 0, 0, -89582276592] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_14_part6 :
    coefficients (tensorBlock #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827] 6) =
      #v[0, 0, 0, 0, 0, -11572297360, 81695348976, -81695348976, -34716892080, 34716892080, -73077599616, 41758628352, 384326078912, -540001403648, 109003378368, 0, 0, 0, 0, -89582276592] := by
  decide +kernel

private theorem tensor0_14_reduced :
    coefficients (forms0 14) = reduced0 14 := by
  change coefficients (tensor #[-30355, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -6846, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827, -23827]) = _
  rw [tensor_split, tensor0_14_part0, tensor0_14_part1, tensor0_14_part2, tensor0_14_part3, tensor0_14_part4, tensor0_14_part5, tensor0_14_part6]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part0 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 0) =
      #v[0, 0, 0, 19250303391, -22498086276, -39299232870, 203344515672, -172947261210, -148853265564, 131855510910, -85012305720, 39007389120, 40756770990, -29255541840, 0, 0, 0, 0, 0, -31939901883] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part1 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 1) =
      #v[0, 0, 0, 5839567236, -16719089520, 5583124920, 77262176384, -56650042040, -4607176240, 1861041640, -113349740960, 52009852160, 54342361320, -39007389120, 0, 0, 0, 0, 0, -17824664484] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part2 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 2) =
      #v[0, 0, 0, 5839567236, -16719089520, 5583124920, 77262176384, -56650042040, -4607176240, 1861041640, -113349740960, 52009852160, 54342361320, -39007389120, 0, 0, 0, 0, 0, -17824664484] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part3 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 3) =
      #v[0, 0, 0, 1459891809, -4179772380, -7301534082, 80514140240, -75361106654, -27243739996, 26557206346, -82947780008, 44208374336, 301745886474, -414700129200, 81759396096, 0, 0, 0, 0, -71626821561] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part4 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 4) =
      #v[0, 0, 0, 0, 0, -11596420416, 81598128192, -81598128192, -34789261248, 34789261248, -72813793024, 41607881728, 384213728192, -539931042560, 109012528128, 0, 0, 0, 0, -89560873920] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part5 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 5) =
      #v[0, 0, 0, 0, 0, -11596420416, 81598128192, -81598128192, -34789261248, 34789261248, -72813793024, 41607881728, 384213728192, -539931042560, 109012528128, 0, 0, 0, 0, -89560873920] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor0_15_part6 :
    coefficients (tensorBlock #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828] 6) =
      #v[0, 0, 0, 0, 0, -11596420416, 81598128192, -81598128192, -34789261248, 34789261248, -72813793024, 41607881728, 384213728192, -539931042560, 109012528128, 0, 0, 0, 0, -89560873920] := by
  decide +kernel

private theorem tensor0_15_reduced :
    coefficients (forms0 15) = reduced0 15 := by
  change coefficients (tensor #[-30417, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -6821, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828, -23828]) = _
  rw [tensor_split, tensor0_15_part0, tensor0_15_part1, tensor0_15_part2, tensor0_15_part3, tensor0_15_part4, tensor0_15_part5, tensor0_15_part6]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem reduced0_eq (j : Fin 18) : coefficients (forms0 j) = reduced0 j := by
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact tensor0_14_reduced
  · exact tensor0_15_reduced
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBound0 :
    witnessUpper < (replay (19543 / 10000) 3 reduced0 weights0).bound := by
  decide +kernel

private theorem checkedRows0 (j : Fin 18) (Y : Config 8)
    (hbox : InBox (19543 / 10000) 3 Y) : 0 ≤ eval (value Y) (forms0 j) := by
  fin_cases j
  · apply rlt_sound
    have hp := hbox (0, 1) (by decide)
    have hq := hbox (0, 1) (by decide)
    change (((19543 / 10000 : ℚ) : ℝ) ≤ sqDist Y 0 1 ∧ sqDist Y 0 1 ≤ ((3 : ℚ) : ℝ)) at hp
    change (((19543 / 10000 : ℚ) : ℝ) ≤ sqDist Y 0 1 ∧ sqDist Y 0 1 ≤ ((3 : ℚ) : ℝ)) at hq
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1) (sub_nonpos.mpr hq.2)
    simpa using neg_nonneg.mpr h
  · apply rlt_sound
    have hp := hbox (0, 2) (by decide)
    have hq := hbox (1, 2) (by decide)
    change (((8123 / 10000 : ℚ) : ℝ) ≤ sqDist Y 0 2 ∧ sqDist Y 0 2 ≤ ((195431 / 100000 : ℚ) : ℝ)) at hp
    change (((8123 / 10000 : ℚ) : ℝ) ≤ sqDist Y 1 2 ∧ sqDist Y 1 2 ≤ ((195431 / 100000 : ℚ) : ℝ)) at hq
    have h := mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hq.1)
    simpa using h
  · apply envelope_sound
    have h := hbox (0, 1) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support0_2 _ (lt_of_lt_of_le (by norm_num) h.1) h.1 h.2
  · apply envelope_sound
    have h := hbox (0, 2) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support0_3 _ (lt_of_lt_of_le (by norm_num) h.1) h.2
  · apply envelope_sound
    have h := hbox (0, 2) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support0_4 _ (lt_of_lt_of_le (by norm_num) h.1) h.2
  · apply envelope_sound
    have h := hbox (2, 3) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support0_5 _ (lt_of_lt_of_le (by norm_num) h.1) h.2
  · apply envelope_sound
    have h := hbox (2, 3) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support0_6 _ (lt_of_lt_of_le (by norm_num) h.1) h.2
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact tensor_sound _ Y
  · exact tensor_sound _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y

private theorem slab0 (X : Config 8) (box : InBox (19543 / 10000) 3 X) :
    (witnessUpper : ℝ) < ljEnergy X := by
  have hc : (witnessUpper : ℝ) < ((replay (19543 / 10000) 3 reduced0 weights0).bound : ℝ) := by
    exact_mod_cast checkedBound0
  exact hc.trans_le (replay_sound _ _ _ _ (by decide +kernel) (by decide +kernel) (reduced0_eq) checkedRows0 X box)


private theorem support1_2 (q : ℝ) (hp : 0 < q) (hl : (3 : ℝ) ≤ q) (hu : q ≤ ((1541 / 250) : ℝ)) :
    ((0 : ℚ) : ℝ) * q ^ 2 + ((202847 / 10000000 : ℚ) : ℝ) * q + ((-667783 / 5000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : (0 : ℝ) * q ^ 2 + ((198021574625828350750 / 9762102438957564502689) : ℝ) * q + ((-1303792336037637204023 / 9762102438957564502689) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (157495243524789550500 / 13391087021889663241) * (q - 3) ^ 0 + (666838067142262165250 / 40173261065668989723) * (q - 3) ^ 1 + (3338181191573667801500 / 361559349591020907507) * (q - 3) ^ 2 + (924901314746479628750 / 361559349591020907507) * (q - 3) ^ 3 + (386800110357875451500 / 1084678048773062722521) * (q - 3) ^ 4 + (198021574625828350750 / 9762102438957564502689) * (q - 3) ^ 5
    have hf : 1 - 2 * q ^ 3 - ((0 : ℝ) * q ^ 2 + ((198021574625828350750 / 9762102438957564502689) : ℝ) * q + ((-1303792336037637204023 / 9762102438957564502689) : ℝ)) * q ^ 6 =
        (q - 3) * ((1541 / 250) - q) * f := by dsimp [f]; ring
    rw [hf]
    have hx : 0 ≤ q - 3 := sub_nonneg.mpr hl
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private theorem support1_3 (q : ℝ) (hp : 0 < q) (hu : q ≤ ((195431 / 100000) : ℝ)) :
    ((16584069 / 10000000 : ℚ) : ℝ) * q ^ 2 + ((-20479437 / 5000000 : ℚ) : ℝ) * q + ((2841271 / 2000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : ((543764274842165695749202036821644401117875153000000000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q ^ 2 + ((-1342973849538947397083677578303604006084289739040053000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q + ((970081272789098111627855586850930588288979341834428000000000000000 / 682850191437381481904938068621898363019887733869516179559068456961) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (25000000000000000 / 45059014707144791) * q ^ 0 + (6086197500000000000000000000 / 4228333787434612762268916649) * q ^ 1 + (1008364257256500000000000000000000000000 / 396786452925393877849968354876532711511) * q ^ 2 + (100403026624252832012851167518464050000000000000000 / 37234404174282673440215853890680275872061014434729) * q ^ 3 + (8142645494554010093956352244918284197995000000000000000000000 / 3494073056154762969564388805368126668849300949539818040940631) * q ^ 4 + (543764274842165695749202036821644401117875153000000000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) * q ^ 5
    have hf : 1 - 2 * q ^ 3 - (((543764274842165695749202036821644401117875153000000000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q ^ 2 + ((-1342973849538947397083677578303604006084289739040053000000000000000000000 / 327883493572296028784812207472108315072896473284391714422698341910506409) : ℝ) * q + ((970081272789098111627855586850930588288979341834428000000000000000 / 682850191437381481904938068621898363019887733869516179559068456961) : ℝ)) * q ^ 6 =
        (q - (480169 / 500000)) ^ 2 * ((195431 / 100000) - q) * f := by dsimp [f]; ring
    rw [hf]
    
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private theorem support1_4 (q : ℝ) (hp : 0 < q) (hu : q ≤ ((195431 / 100000) : ℝ)) :
    ((9806667 / 2500000 : ℚ) : ℝ) * q ^ 2 + ((-106159829 / 10000000 : ℚ) : ℝ) * q + ((55149731 / 10000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : ((102029695972922099956703184518173119755582117434000000000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q ^ 2 + ((-276124774074194436583214323497952377330176809888363124000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q + ((159936628902697957409279966341092429945330226431596562000000000000000 / 29000436351594301240243345133776279198160477645041553107204473369769) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (100000000000000000 / 157208029172591519) * q ^ 0 + (48055130000000000000000000000 / 27555532751766806160824016277) * q ^ 1 + (15768013699409000000000000000000000000000 / 4829952956156483681609605185731478887591) * q ^ 2 + (3322841076947492284736800334993922600000000000000000 / 846597515237261448754865406491899081795673213487853) * q ^ 3 + (606412022428763069267310158821764997529380000000000000000000000 / 148392201603605882588961552331903736859354338078613695407609199) * q ^ 4 + (102029695972922099956703184518173119755582117434000000000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) * q ^ 5
    have hf : 1 - 2 * q ^ 3 - (((102029695972922099956703184518173119755582117434000000000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q ^ 2 + ((-276124774074194436583214323497952377330176809888363124000000000000000000000 / 26010288360690467622265574547068008378875745276494253690979941734032227717) : ℝ) * q + ((159936628902697957409279966341092429945330226431596562000000000000000 / 29000436351594301240243345133776279198160477645041553107204473369769) : ℝ)) * q ^ 6 =
        (q - (896893 / 1000000)) ^ 2 * ((195431 / 100000) - q) * f := by dsimp [f]; ring
    rw [hf]
    
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num


private def forms1 : Fin 18 → Form := ![
  rlt (0, 1) (0, 1) 3 (1541 / 250) (-1),
  rlt (0, 2) (1, 2) (8123 / 10000) (8123 / 10000) (1),
  envelope (0, 1) 0 (202847 / 10000000) (-667783 / 5000000),
  envelope (0, 2) (16584069 / 10000000) (-20479437 / 5000000) (2841271 / 2000000),
  envelope (2, 3) (9806667 / 2500000) (-106159829 / 10000000) (55149731 / 10000000),
  tensor #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  square (0) #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  square (0) #[0, -6324, 5310, 5795, -9827, 1851, 3194, -6324, 5310, 5795, -9827, 1851, 3194, -3406, -1777, -54277, -15031, -10517, 37321, -15179, 24068, 28581, -13551, 25696, 30210, -26804, -22290, 16956],
  square (0) #[0, -6962, 6991, -2680, -133, -6072, 8857, -6962, 6991, -2680, -133, -6072, 8857, 95, -31792, -23392, -42975, 6248, 14211, 22612, 3028, 52251, -9276, -28859, 20364, -20459, 28764, 9181],
  tensor #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332],
  square (98450) #[802, -4632, -4632, -4632, -4632, -4632, -4632, -4632, -4632, -4632, -4632, -4632, -4632, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817, -1817],
  tensor #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332],
  tensor #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329],
  square (-98326) #[879, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595, 4595],
  square (-98716) #[-125, 3049, 3049, 3049, 3049, 3049, 3049, 3049, 3049, 3049, 3049, 3049, 3049, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094, 3094],
  square (96047) #[-2419, 2034, 2034, 2034, 2034, 2034, 2034, 2034, 2034, 2034, 2034, 2034, 2034, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925, -6925],
  square (98050) #[-1159, -510, -510, -510, -510, -510, -510, -510, -510, -510, -510, -510, -510, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044, -5044],
  square (96668) #[-2199, 1418, 1418, 1418, 1418, 1418, 1418, 1418, 1418, 1418, 1418, 1418, 1418, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462, -6462]]

private def weights1 : Fin 18 → ℚ := ![
  (2037 / 10000), (14507 / 2500), 1, 12, 15, (667 / 240000000000000), (473 / 2500000000000), (657 / 800000000000), (21047 / 50000000000000), (511 / 30000000000000), (284647 / 100000000000000), (197 / 1200000000000000), (2449 / 300000000000000), (73843 / 25000000000000), (127713 / 100000000000000), (44289 / 20000000000000), (69089 / 25000000000000), (9377 / 25000000000000)]

private def reduced1 : Fin 18 → Vector ℚ 20 := ![
  #v[(2291 / 250), 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-4623 / 250), 0],
  #v[0, (-8123 / 5000), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (65983129 / 100000000), 0],
  #v[(-202847 / 10000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (667783 / 5000000), 0],
  #v[0, (20479437 / 5000000), 0, 0, 0, 0, (-16584069 / 10000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-2841271 / 2000000), 0],
  #v[0, 0, (106159829 / 10000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-9806667 / 2500000), 0, 0, 0, 0, 1, (-55149731 / 10000000), 0],
  #v[0, 0, 0, -180006067584, 720024270336, -300010112640, 20000674176, 100003370880, -20000674176, -100003370880, 0, 0, 0, 0, 0, 0, 0, 0, 0, -240008090112],
  #v[0, 0, 0, 0, 0, 0, 10000337088, 50001685440, -10000337088, -50001685440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #v[0, 0, 0, 0, 0, 0, 423937734, -423937732, 423937734, -423937732, 11397754676, -11397754676, 9576053380, 19152106756, -28728160136, 0, 0, 0, 0, 0],
  #v[0, 0, 0, 0, 0, 0, 439718494, -439718492, 439718494, -439718492, 11598347864, -11598347860, 9560212623, 19120425244, -28680637866, 0, 0, 0, 0, 0],
  #v[0, 0, 0, 26838561512, -61144997568, -45136018680, 645293970024, -568835819880, -214409430552, 198988665240, -671395161120, 340056245760, 1687742303880, -2244317496960, 426273281280, 0, 0, 0, 0, -419868157980],
  #v[157913800, -10944489600, -5366509500, 643204, -89156736, -43717020, 257465088, 1287325440, 257465088, 1287325440, 1009961280, 2019922560, 49522335, 396178680, 297134010, 0, 0, 0, 9692402500, 0],
  #v[0, 0, 0, 26807971736, -60902429280, -45453840600, 644637050232, -568459013640, -215068826280, 199593219000, -669341356320, 339121896960, 1686761678280, -2243616735360, 426273281280, 0, 0, 0, 0, -419633372424],
  #v[0, 0, 0, 26913903264, -61478410752, -44853800400, 646459027440, -569605755120, -213975397488, 198579500400, -673890412800, 341182110720, 1688596208040, -2244671392800, 426168173520, 0, 0, 0, 0, -420119656524],
  #v[-172857108, -2588726928, -13554239100, 772641, 23142312, 121170150, 14440908, 72204540, 14440908, 72204540, 604885800, 1209771600, 316710375, 2533683000, 1900262250, 0, 0, 0, 9668002276, 0],
  #v[24679000, -7223642016, -9162819120, 15625, -9147000, -11602500, 111556812, 557784060, 111556812, 557784060, 1132032720, 2264065440, 143592540, 1148740320, 861555240, 0, 0, 0, 9744848656, 0],
  #v[-464675386, 4688630352, -19953764250, 5851561, -118085904, 502547250, 49645872, 248229360, 49645872, 248229360, -1690254000, -3380508000, 719334375, 5754675000, 4316006250, 0, 0, 0, 9225026209, 0],
  #v[-227279900, -1200132000, -14836926000, 1343281, 14186160, 175379880, 3121200, 15606000, 3121200, 15606000, 308692800, 617385600, 381629040, 3053032320, 2289774240, 0, 0, 0, 9613802500, 0],
  #v[-425145864, 3289805376, -18740058480, 4835601, -74836368, 426298140, 24128688, 120643440, 24128688, 120643440, -1099573920, -2199147840, 626361660, 5010893280, 3758169960, 0, 0, 0, 9344702224, 0]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part0 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0) =
      #v[0, 0, 0, -45001516896, 180006067584, -75002528160, 5000168544, 25000842720, -5000168544, -25000842720, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60002022528] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part1 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1) =
      #v[0, 0, 0, -60002022528, 240008090112, -100003370880, 6666891392, 33334456960, -6666891392, -33334456960, 0, 0, 0, 0, 0, 0, 0, 0, 0, -80002696704] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part2 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2) =
      #v[0, 0, 0, -60002022528, 240008090112, -100003370880, 6666891392, 33334456960, -6666891392, -33334456960, 0, 0, 0, 0, 0, 0, 0, 0, 0, -80002696704] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part3 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3) =
      #v[0, 0, 0, -15000505632, 60002022528, -25000842720, 1666722848, 8333614240, -1666722848, -8333614240, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20000674176] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part4 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4) =
      #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part5 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5) =
      #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_5_part6 :
    coefficients (tensorBlock #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6) =
      #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem tensor1_5_reduced :
    coefficients (forms1 5) = reduced1 5 := by
  change coefficients (tensor #[0, -28868, -28868, -28868, -28868, -28868, -28868, 28868, 28868, 28868, 28868, 28868, 28868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) = _
  rw [tensor_split, tensor1_5_part0, tensor1_5_part1, tensor1_5_part2, tensor1_5_part3, tensor1_5_part4, tensor1_5_part5, tensor1_5_part6]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part0 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 0) =
      #v[0, 0, 0, 13933222067, -21048858996, -27336555030, 170304648432, -142546196490, -110403923124, 97904817390, -93461486520, 42507030720, 44618886990, -31880273040, 0, 0, 0, 0, 0, -25745124927] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part1 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 1) =
      #v[0, 0, 0, 5735706420, -17820506032, 6358060920, 83285502752, -61641192440, -3417869008, 2119353640, -124615315360, 56676040960, 59491849320, -42507030720, 0, 0, 0, 0, 0, -18905688468] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part2 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 2) =
      #v[0, 0, 0, 5735706420, -17820506032, 6358060920, 83285502752, -61641192440, -3417869008, 2119353640, -124615315360, 56676040960, 59491849320, -42507030720, 0, 0, 0, 0, 0, -18905688468] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part3 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 3) =
      #v[0, 0, 0, 1433926605, -4455126508, -4831504914, 78340763768, -72929686190, -20117527684, 19792898842, -90663671848, 48174634816, 316726313514, -433986038640, 85254656256, 0, 0, 0, 0, -75043468917] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part4 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 4) =
      #v[0, 0, 0, 0, 0, -8561360192, 76692517440, -76692517440, -25684080576, 25684080576, -79346457344, 45340832768, 402471134912, -564479041280, 113672875008, 0, 0, 0, 0, -93756062400] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part5 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 5) =
      #v[0, 0, 0, 0, 0, -8561360192, 76692517440, -76692517440, -25684080576, 25684080576, -79346457344, 45340832768, 402471134912, -564479041280, 113672875008, 0, 0, 0, 0, -93756062400] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_9_part6 :
    coefficients (tensorBlock #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332] 6) =
      #v[0, 0, 0, 0, 0, -8561360192, 76692517440, -76692517440, -25684080576, 25684080576, -79346457344, 45340832768, 402471134912, -564479041280, 113672875008, 0, 0, 0, 0, -93756062400] := by
  decide +kernel

private theorem tensor1_9_reduced :
    coefficients (forms1 9) = reduced1 9 := by
  change coefficients (tensor #[-21991, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -7279, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332, -24332]) = _
  rw [tensor_split, tensor1_9_part0, tensor1_9_part1, tensor1_9_part2, tensor1_9_part3, tensor1_9_part4, tensor1_9_part5, tensor1_9_part6]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part0 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 0) =
      #v[0, 0, 0, 13947303062, -20991460056, -27469297590, 170436537222, -142743248970, -110733497994, 98215817070, -93152424120, 42390237120, 44483224590, -31792677840, 0, 0, 0, 0, 0, -25739703822] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part1 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 1) =
      #v[0, 0, 0, 5715852744, -17738208544, 6323169720, 83026409480, -61477632440, -3422357176, 2107723240, -124203232160, 56520316160, 59310966120, -42390237120, 0, 0, 0, 0, 0, -18842679912] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part2 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 2) =
      #v[0, 0, 0, 5715852744, -17738208544, 6323169720, 83026409480, -61477632440, -3422357176, 2107723240, -124203232160, 56520316160, 59310966120, -42390237120, 0, 0, 0, 0, 0, -18842679912] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part3 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 3) =
      #v[0, 0, 0, 1428963186, -4434552136, -4861542546, 78234820706, -72847626446, -20182594222, 19853935738, -90397140008, 48042268736, 316593497514, -433886764080, 85254656256, 0, 0, 0, 0, -75010197738] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part4 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 4) =
      #v[0, 0, 0, 0, 0, -8589779968, 76637624448, -76637624448, -25769339904, 25769339904, -79128442624, 45216252928, 402354341312, -564385606400, 113672875008, 0, 0, 0, 0, -93732703680] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part5 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 5) =
      #v[0, 0, 0, 0, 0, -8589779968, 76637624448, -76637624448, -25769339904, 25769339904, -79128442624, 45216252928, 402354341312, -564385606400, 113672875008, 0, 0, 0, 0, -93732703680] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_11_part6 :
    coefficients (tensorBlock #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332] 6) =
      #v[0, 0, 0, 0, 0, -8589779968, 76637624448, -76637624448, -25769339904, 25769339904, -79128442624, 45216252928, 402354341312, -564385606400, 113672875008, 0, 0, 0, 0, -93732703680] := by
  decide +kernel

private theorem tensor1_11_reduced :
    coefficients (forms1 11) = reduced1 11 := by
  change coefficients (tensor #[22064, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 7259, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332, 24332]) = _
  rw [tensor_split, tensor1_11_part0, tensor1_11_part1, tensor1_11_part2, tensor1_11_part3, tensor1_11_part4, tensor1_11_part5, tensor1_11_part6]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part0 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 0) =
      #v[0, 0, 0, 13944321936, -21139119936, -27228257640, 170334721032, -142467127080, -110192547864, 97689297720, -93839016480, 42647763840, 44783636040, -31985822880, 0, 0, 0, 0, 0, -25787126088] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part1 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 1) =
      #v[0, 0, 0, 5764258368, -17928573696, 6401809920, 83609121728, -61837709120, -3419557504, 2133936640, -125118688640, 56863685120, 59711514720, -42647763840, 0, 0, 0, 0, 0, -18986923296] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part2 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 2) =
      #v[0, 0, 0, 5764258368, -17928573696, 6401809920, 83609121728, -61837709120, -3419557504, 2133936640, -125118688640, 56863685120, 59711514720, -42647763840, 0, 0, 0, 0, 0, -18986923296] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part3 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 3) =
      #v[0, 0, 0, 1441064592, -4482143424, -4805470536, 78503036936, -73060183784, -20072658424, 19751253208, -90986541536, 48334132352, 316820211456, -434007561216, 85233634704, 0, 0, 0, 0, -75069121428] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part4 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 4) =
      #v[0, 0, 0, 0, 0, -8541230688, 76801008672, -76801008672, -25623692064, 25623692064, -79609159168, 45490948096, 402523110368, -564460827008, 113644846272, 0, 0, 0, 0, -93763187472] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part5 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 5) =
      #v[0, 0, 0, 0, 0, -8541230688, 76801008672, -76801008672, -25623692064, 25623692064, -79609159168, 45490948096, 402523110368, -564460827008, 113644846272, 0, 0, 0, 0, -93763187472] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tensor1_12_part6 :
    coefficients (tensorBlock #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329] 6) =
      #v[0, 0, 0, 0, 0, -8541230688, 76801008672, -76801008672, -25623692064, 25623692064, -79609159168, 45490948096, 402523110368, -564460827008, 113644846272, 0, 0, 0, 0, -93763187472] := by
  decide +kernel

private theorem tensor1_12_reduced :
    coefficients (forms1 12) = reduced1 12 := by
  change coefficients (tensor #[-21942, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -7304, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329, -24329]) = _
  rw [tensor_split, tensor1_12_part0, tensor1_12_part1, tensor1_12_part2, tensor1_12_part3, tensor1_12_part4, tensor1_12_part5, tensor1_12_part6]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem reduced1_eq (j : Fin 18) : coefficients (forms1 j) = reduced1 j := by
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact tensor1_5_reduced
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact tensor1_9_reduced
  · decide +kernel
  · exact tensor1_11_reduced
  · exact tensor1_12_reduced
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBound1 :
    witnessUpper < (replay 3 (1541 / 250) reduced1 weights1).bound := by
  decide +kernel

private theorem checkedRows1 (j : Fin 18) (Y : Config 8)
    (hbox : InBox 3 (1541 / 250) Y) : 0 ≤ eval (value Y) (forms1 j) := by
  fin_cases j
  · apply rlt_sound
    have hp := hbox (0, 1) (by decide)
    have hq := hbox (0, 1) (by decide)
    change (((3 : ℚ) : ℝ) ≤ sqDist Y 0 1 ∧ sqDist Y 0 1 ≤ ((1541 / 250 : ℚ) : ℝ)) at hp
    change (((3 : ℚ) : ℝ) ≤ sqDist Y 0 1 ∧ sqDist Y 0 1 ≤ ((1541 / 250 : ℚ) : ℝ)) at hq
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1) (sub_nonpos.mpr hq.2)
    simpa using neg_nonneg.mpr h
  · apply rlt_sound
    have hp := hbox (0, 2) (by decide)
    have hq := hbox (1, 2) (by decide)
    change (((8123 / 10000 : ℚ) : ℝ) ≤ sqDist Y 0 2 ∧ sqDist Y 0 2 ≤ ((195431 / 100000 : ℚ) : ℝ)) at hp
    change (((8123 / 10000 : ℚ) : ℝ) ≤ sqDist Y 1 2 ∧ sqDist Y 1 2 ≤ ((195431 / 100000 : ℚ) : ℝ)) at hq
    have h := mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hq.1)
    simpa using h
  · apply envelope_sound
    have h := hbox (0, 1) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support1_2 _ (lt_of_lt_of_le (by norm_num) h.1) h.1 h.2
  · apply envelope_sound
    have h := hbox (0, 2) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support1_3 _ (lt_of_lt_of_le (by norm_num) h.1) h.2
  · apply envelope_sound
    have h := hbox (2, 3) (by decide)
    norm_num [lo, hi, pairType, color] at h
    exact support1_4 _ (lt_of_lt_of_le (by norm_num) h.1) h.2
  · exact tensor_sound _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact tensor_sound _ Y
  · exact square_sound _ _ Y
  · exact tensor_sound _ Y
  · exact tensor_sound _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y
  · exact square_sound _ _ Y

private theorem slab1 (X : Config 8) (box : InBox 3 (1541 / 250) X) :
    (witnessUpper : ℝ) < ljEnergy X := by
  have hc : (witnessUpper : ℝ) < ((replay 3 (1541 / 250) reduced1 weights1).bound : ℝ) := by
    exact_mod_cast checkedBound1
  exact hc.trans_le (replay_sound _ _ _ _ (by decide +kernel) (by decide +kernel) (reduced1_eq) checkedRows1 X box)

/-- With one exceptional weak edge, every configuration in the specified box
has energy strictly above the certified Cs upper bound. -/
theorem lj8_one_weak_a_minus_excluded (X : Config 8) (i₀ j₀ : Fin 8) (hij : i₀ ≠ j₀)
    (weak : (weakLo : ℝ) ≤ sqDist X i₀ j₀ ∧ sqDist X i₀ j₀ ≤ (diameterSq : ℝ))
    (strong : ∀ i j : Fin 8, i ≠ j → (i,j) ≠ (i₀,j₀) → (i,j) ≠ (j₀,i₀) →
      (strongLo : ℝ) ≤ sqDist X i j ∧ sqDist X i j ≤ (strongHi : ℝ)) :
    (witnessUpper : ℝ) < ljEnergy X := by
  let τ : Equiv.Perm (Fin 8) := Equiv.swap 0 i₀
  have hτ : τ 0 = i₀ := Equiv.swap_apply_left _ _
  have hne : i₀ ≠ τ 1 := by
    rw [← hτ]
    exact fun h => (by decide : (0 : Fin 8) ≠ 1) (τ.injective h)
  let σ : Equiv.Perm (Fin 8) := τ.trans (Equiv.swap (τ 1) j₀)
  have h0 : σ 0 = i₀ := by
    change Equiv.swap (τ 1) j₀ (τ 0) = _
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hne hij]
  have h1 : σ 1 = j₀ := Equiv.swap_apply_left _ _
  let Y := relabel σ X
  have hw : (weakLo : ℝ) ≤ sqDist Y 0 1 ∧ sqDist Y 0 1 ≤ (diameterSq : ℝ) := by
    change (weakLo : ℝ) ≤ sqDist X (σ 0) (σ 1) ∧ sqDist X (σ 0) (σ 1) ≤ (diameterSq : ℝ)
    simpa only [h0, h1] using weak
  have classify (p : Pair) (hp : p.1 ≠ p.2) :
      pairType p = 0 ↔ p = (0,1) ∨ p = (1,0) := by decide +revert
  have transfer (a b : ℚ) (hl : (a : ℝ) ≤ sqDist Y 0 1)
      (hu : sqDist Y 0 1 ≤ (b : ℝ)) : InBox a b Y := by
    intro p hp
    by_cases ht : pairType p = 0
    · have hr := (classify p hp).mp ht
      rcases hr with rfl | rfl
      · exact ⟨hl, hu⟩
      · rw [sqDist_swap Y]
        exact ⟨hl, hu⟩
    · have hleft : (σ p.1, σ p.2) ≠ (i₀,j₀) := by
        intro h
        apply ht
        apply (classify p hp).mpr
        left
        exact Prod.ext (σ.injective ((congrArg Prod.fst h).trans h0.symm))
          (σ.injective ((congrArg Prod.snd h).trans h1.symm))
      have hright : (σ p.1, σ p.2) ≠ (j₀,i₀) := by
        intro h
        apply ht
        apply (classify p hp).mpr
        right
        exact Prod.ext (σ.injective ((congrArg Prod.fst h).trans h1.symm))
          (σ.injective ((congrArg Prod.snd h).trans h0.symm))
      have hs := strong (σ p.1) (σ p.2) (fun h => hp (σ.injective h)) hleft hright
      simp only [lo, hi, ite_eq_right ht]
      exact ⟨(by norm_num [strongLo] : ((8123 / 10000 : ℚ) : ℝ) ≤ (strongLo : ℝ)).trans hs.1,
        hs.2.trans (by norm_num [strongHi])⟩
  rw [← energy_relabel X σ]
  by_cases h : sqDist Y 0 1 ≤ 3
  · exact slab0 Y (transfer _ _ ((show ((19543 / 10000 : ℚ) : ℝ) ≤ (weakLo : ℝ) by norm_num [weakLo]).trans hw.1) (by simpa using h))
  · exact slab1 Y (transfer _ _ (by simpa using (le_of_not_ge h))
      (hw.2.trans (by norm_num [diameterSq])))

end
end LJ8SparseGraphExclusion
