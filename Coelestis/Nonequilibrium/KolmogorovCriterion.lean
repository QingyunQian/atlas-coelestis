import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card

/-!
# NE-10 · Kolmogorov criterion for finite Markov jump processes (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/KolmogorovCriterion.lean`, under
the same names. Catalogue id NE-10.

**Proof sketch.**
* Detailed balance ⇒ cycle condition: along any path, detailed balance gives the telescoping
  identity `π(c₀) · ∏ forward = π(c_m) · ∏ backward`; on a cycle `c_m = c₀` and `π > 0` cancels.
* Well-definedness: two paths `c₁`, `c₂` from the same start to the same end glue into the cycle
  "`c₁` forward, then `c₂` backward"; its forward product is `F₁ B₂`, its backward product
  `B₁ F₂`, and the cycle condition says these agree.
* Cycle condition ⇒ detailed balance: fix a base state `r`, set `π(i) = F/B` along any path of
  allowed transitions from `r` to `i` (well defined by the previous point), and check detailed
  balance by extending the path to `i` by one step to `j`. Without irreducibility, take as base
  the smallest state of each connected component (the allowed-transition graph is symmetric by
  microscopic reversibility).
-/

namespace Coelestis.Nonequilibrium

open Finset

/-- Product of the forward rates along the path `c 0 → c 1 → ⋯ → c m`. -/
noncomputable def pathForward {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) : ℝ :=
  ∏ t ∈ range m, k (c t) (c (t + 1))

/-- Product of the rates of the reversed steps along the path `c 0 → c 1 → ⋯ → c m`, that is the
forward product of the reversed path `c m → ⋯ → c 1 → c 0`. -/
noncomputable def pathBackward {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) : ℝ :=
  ∏ t ∈ range m, k (c (t + 1)) (c t)

/-- **Kolmogorov cycle condition.** For every closed path `c 0 → c 1 → ⋯ → c m = c 0`, the product
of the rates around the cycle equals the product of the rates around the reversed cycle. -/
def KolmogorovCycleCondition {n : ℕ} (k : Fin n → Fin n → ℝ) : Prop :=
  ∀ (m : ℕ) (c : ℕ → Fin n), c m = c 0 → pathForward k c m = pathBackward k c m

/-- The path `c 0 → ⋯ → c m` uses only allowed transitions (every step has positive rate). -/
def IsPositivePath {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) : Prop :=
  ∀ t < m, 0 < k (c t) (c (t + 1))

/-! ### Elementary path lemmas -/

private theorem pathForward_succ {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) :
    pathForward k c (m + 1) = pathForward k c m * k (c m) (c (m + 1)) :=
  prod_range_succ _ _

private theorem pathBackward_succ {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) :
    pathBackward k c (m + 1) = pathBackward k c m * k (c (m + 1)) (c m) :=
  prod_range_succ _ _

private theorem pathForward_congr {n : ℕ} (k : Fin n → Fin n → ℝ) {c c' : ℕ → Fin n} {m : ℕ}
    (h : ∀ t ≤ m, c t = c' t) : pathForward k c m = pathForward k c' m :=
  prod_congr rfl fun t ht => by
    have := mem_range.mp ht
    rw [h t (by omega), h (t + 1) (by omega)]

private theorem pathBackward_congr {n : ℕ} (k : Fin n → Fin n → ℝ) {c c' : ℕ → Fin n} {m : ℕ}
    (h : ∀ t ≤ m, c t = c' t) : pathBackward k c m = pathBackward k c' m :=
  prod_congr rfl fun t ht => by
    have := mem_range.mp ht
    rw [h t (by omega), h (t + 1) (by omega)]

private theorem path_pos {n : ℕ} {k : Fin n → Fin n → ℝ} (hrev : ∀ i j, k i j = 0 ↔ k j i = 0)
    (hk : ∀ i j, 0 ≤ k i j) {c : ℕ → Fin n} {m : ℕ} (hc : IsPositivePath k c m) :
    0 < pathForward k c m ∧ 0 < pathBackward k c m := by
  refine ⟨prod_pos fun t ht => hc t (mem_range.mp ht), prod_pos fun t ht => ?_⟩
  have h := hc t (mem_range.mp ht)
  exact (hk _ _).lt_of_ne fun h0 => h.ne' ((hrev _ _).mpr h0.symm)

/-- Telescoping identity along a path under detailed balance. -/
private theorem telescope {n : ℕ} (k : Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (hdb : ∀ i j, π i * k i j = π j * k j i) (c : ℕ → Fin n) (m : ℕ) :
    π (c 0) * pathForward k c m = π (c m) * pathBackward k c m := by
  induction m with
  | zero => simp [pathForward, pathBackward]
  | succ m ih =>
    rw [pathForward_succ, pathBackward_succ, ← mul_assoc, ih, mul_assoc, mul_left_comm, hdb]
    ring

/-! ### Main results -/

theorem cycleCondition_of_detailedBalance {n : ℕ} (k : Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (hπ : ∀ i, 0 < π i) (hdb : ∀ i j, π i * k i j = π j * k j i) :
    KolmogorovCycleCondition k := by
  intro m c hcyc
  have h := telescope k π hdb c m
  rw [hcyc] at h
  exact mul_left_cancel₀ (hπ _).ne' h

theorem pathForward_mul_pathBackward_eq_of_cycleCondition {n : ℕ} (k : Fin n → Fin n → ℝ)
    (hcyc : KolmogorovCycleCondition k) (c₁ c₂ : ℕ → Fin n) (m₁ m₂ : ℕ)
    (hstart : c₁ 0 = c₂ 0) (hend : c₁ m₁ = c₂ m₂) :
    pathForward k c₁ m₁ * pathBackward k c₂ m₂ = pathBackward k c₁ m₁ * pathForward k c₂ m₂ := by
  -- the glued cycle: `c₁` forward, then `c₂` backward
  set d : ℕ → Fin n := fun t => if t ≤ m₁ then c₁ t else c₂ (m₁ + m₂ - t) with hd_def
  have hd₁ : ∀ t ≤ m₁, d t = c₁ t := fun t ht => by simp [hd_def, ht]
  have hd₂ : ∀ s ≤ m₂, d (m₁ + s) = c₂ (m₂ - s) := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simpa [hd_def] using hend
    · simp only [hd_def, show ¬ m₁ + s ≤ m₁ by omega, ite_false]
      congr 1; omega
  have hclosed : d (m₁ + m₂) = d 0 := by
    rw [hd₂ m₂ le_rfl, hd₁ 0 (Nat.zero_le _), Nat.sub_self, hstart]
  have hF : pathForward k d (m₁ + m₂) = pathForward k c₁ m₁ * pathBackward k c₂ m₂ := by
    rw [pathForward, prod_range_add, ← pathForward, pathForward_congr k hd₁, pathBackward,
      ← prod_range_reflect]
    congr 1
    refine prod_congr rfl fun x hx => ?_
    have := mem_range.mp hx
    rw [hd₂ (m₂ - 1 - x) (by omega), show m₁ + (m₂ - 1 - x) + 1 = m₁ + (m₂ - 1 - x + 1) by omega,
      hd₂ _ (by omega), show m₂ - (m₂ - 1 - x) = x + 1 by omega,
      show m₂ - (m₂ - 1 - x + 1) = x by omega]
  have hB : pathBackward k d (m₁ + m₂) = pathBackward k c₁ m₁ * pathForward k c₂ m₂ := by
    rw [pathBackward, prod_range_add, ← pathBackward, pathBackward_congr k hd₁, pathForward,
      ← prod_range_reflect]
    congr 1
    refine prod_congr rfl fun x hx => ?_
    have := mem_range.mp hx
    rw [hd₂ (m₂ - 1 - x) (by omega), show m₁ + (m₂ - 1 - x) + 1 = m₁ + (m₂ - 1 - x + 1) by omega,
      hd₂ _ (by omega), show m₂ - (m₂ - 1 - x) = x + 1 by omega,
      show m₂ - (m₂ - 1 - x + 1) = x by omega]
  rw [← hF, ← hB]
  exact hcyc _ d hclosed

/-! ### Construction of `π` from a base state -/

/-- Allowed-transition reachability gives a positive path. -/
private theorem exists_positivePath {n : ℕ} {k : Fin n → Fin n → ℝ} {r i : Fin n}
    (h : Relation.ReflTransGen (fun a b => 0 < k a b) r i) :
    ∃ (c : ℕ → Fin n) (m : ℕ), c 0 = r ∧ c m = i ∧ IsPositivePath k c m := by
  induction h with
  | refl => exact ⟨fun _ => r, 0, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | @tail a b _ hab ih =>
    obtain ⟨c, m, h0, hm, hc⟩ := ih
    refine ⟨fun t => if t ≤ m then c t else b, m + 1, by simpa using h0, by simp, ?_⟩
    intro t ht
    rcases Nat.lt_or_ge t m with htm | htm
    · simpa [htm.le, Nat.succ_le_of_lt htm] using hc t htm
    · have : t = m := by omega
      subst this
      simpa [hm] using hab

open Classical in
/-- Path-product weight relative to the base state `r`: `F/B` along a chosen allowed path from
`r` to `i`, and `1` when `i` is not reachable from `r`. -/
private noncomputable def baseWeight {n : ℕ} (k : Fin n → Fin n → ℝ) (r i : Fin n) : ℝ :=
  if h : Relation.ReflTransGen (fun a b => 0 < k a b) r i then
    pathForward k (exists_positivePath h).choose (exists_positivePath h).choose_spec.choose /
      pathBackward k (exists_positivePath h).choose (exists_positivePath h).choose_spec.choose
  else 1

private theorem baseWeight_spec {n : ℕ} {k : Fin n → Fin n → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0)
    (hcyc : KolmogorovCycleCondition k) {r : Fin n} (c : ℕ → Fin n) (m : ℕ) (h0 : c 0 = r)
    (hc : IsPositivePath k c m) :
    baseWeight k r (c m) * pathBackward k c m = pathForward k c m := by
  have hreach : Relation.ReflTransGen (fun a b => 0 < k a b) r (c m) := by
    obtain ⟨c', m', h0', hm', hc'⟩ :
        ∃ (c' : ℕ → Fin n) (m' : ℕ), c' 0 = r ∧ c' m' = c m ∧ IsPositivePath k c' m' :=
      ⟨c, m, h0, rfl, hc⟩
    clear h0' hm' hc'
    -- reachability of every point of a positive path
    have key : ∀ t ≤ m, Relation.ReflTransGen (fun a b => 0 < k a b) r (c t) := by
      intro t
      induction t with
      | zero => intro _; rw [h0]
      | succ t ih => intro ht; exact (ih (by omega)).tail (hc t (by omega))
    exact key m le_rfl
  simp only [baseWeight, hreach, ↓reduceDIte]
  obtain ⟨h0', hm', hc'⟩ := (exists_positivePath hreach).choose_spec.choose_spec
  generalize (exists_positivePath hreach).choose_spec.choose = m' at h0' hm' hc' ⊢
  generalize (exists_positivePath hreach).choose = c' at h0' hm' hc' ⊢
  have hwd := pathForward_mul_pathBackward_eq_of_cycleCondition k hcyc c' c m' m
    (h0'.trans h0.symm) hm'
  have hB' := (path_pos hrev hk hc').2
  rw [div_mul_eq_mul_div, div_eq_iff hB'.ne', hwd, mul_comm]

private theorem baseWeight_pos {n : ℕ} {k : Fin n → Fin n → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) (r i : Fin n) :
    0 < baseWeight k r i := by
  unfold baseWeight
  split_ifs with h
  · obtain ⟨-, -, hc⟩ := (exists_positivePath h).choose_spec.choose_spec
    exact div_pos (path_pos hrev hk hc).1 (path_pos hrev hk hc).2
  · exact one_pos

private theorem baseWeight_detailedBalance {n : ℕ} {k : Fin n → Fin n → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0)
    (hcyc : KolmogorovCycleCondition k) {r i j : Fin n}
    (hreach : Relation.ReflTransGen (fun a b => 0 < k a b) r i) (hij : 0 < k i j) :
    baseWeight k r i * k i j = baseWeight k r j * k j i := by
  obtain ⟨c, m, h0, hm, hc⟩ := exists_positivePath hreach
  set c' : ℕ → Fin n := fun t => if t ≤ m then c t else j with hc'_def
  have hagree : ∀ t ≤ m, c' t = c t := fun t ht => by simp [hc'_def, ht]
  have hc'm : c' m = i := by rw [hagree m le_rfl, hm]
  have hc'm1 : c' (m + 1) = j := by simp [hc'_def]
  have hpos' : IsPositivePath k c' (m + 1) := by
    intro t ht
    rcases Nat.lt_or_ge t m with htm | htm
    · rw [hagree t htm.le, hagree (t + 1) htm]; exact hc t htm
    · have : t = m := by omega
      subst this
      rw [hc'm, hc'm1]; exact hij
  have hspec_i := baseWeight_spec hk hrev hcyc c m h0 hc
  have hspec_j := baseWeight_spec hk hrev hcyc c' (m + 1)
    (by rw [hagree 0 (Nat.zero_le _), h0]) hpos'
  rw [hc'm1, pathForward_succ, pathBackward_succ, hc'm, hc'm1,
    pathForward_congr k hagree, pathBackward_congr k hagree] at hspec_j
  rw [hm] at hspec_i
  have hB := (path_pos hrev hk hc).2
  have hji : 0 < k j i := (hk j i).lt_of_ne fun h0 => hij.ne' ((hrev i j).mpr h0.symm)
  -- `πᵢ B = F` and `πⱼ B kⱼᵢ = F kᵢⱼ`
  have : baseWeight k r i * k i j * pathBackward k c m =
      baseWeight k r j * k j i * pathBackward k c m := by
    calc baseWeight k r i * k i j * pathBackward k c m
        = (baseWeight k r i * pathBackward k c m) * k i j := by ring
      _ = pathForward k c m * k i j := by rw [hspec_i]
      _ = baseWeight k r j * (pathBackward k c m * k j i) := hspec_j.symm
      _ = baseWeight k r j * k j i * pathBackward k c m := by ring
  exact mul_right_cancel₀ hB.ne' this

private theorem baseWeight_detailedBalance_all {n : ℕ} {k : Fin n → Fin n → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0)
    (hcyc : KolmogorovCycleCondition k) {r i j : Fin n}
    (hreach : Relation.ReflTransGen (fun a b => 0 < k a b) r i) :
    baseWeight k r i * k i j = baseWeight k r j * k j i := by
  rcases (hk i j).eq_or_lt with h | h
  · rw [← h, ((hrev i j).mp h.symm)]; ring
  · exact baseWeight_detailedBalance hk hrev hcyc hreach h

theorem exists_detailedBalance_of_cycleCondition {n : ℕ} (k : Fin n → Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0)
    (hcyc : KolmogorovCycleCondition k) (r : Fin n)
    (hirr : ∀ i, Relation.ReflTransGen (fun a b => 0 < k a b) r i) :
    ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ π r = 1 ∧ (∀ i j, π i * k i j = π j * k j i) ∧
      ∀ (c : ℕ → Fin n) (m : ℕ), c 0 = r → IsPositivePath k c m →
        π (c m) * pathBackward k c m = pathForward k c m := by
  refine ⟨baseWeight k r, baseWeight_pos hk hrev r, ?_,
    fun i j => baseWeight_detailedBalance_all hk hrev hcyc (hirr i),
    fun c m h0 hc => baseWeight_spec hk hrev hcyc c m h0 hc⟩
  have h := baseWeight_spec hk hrev hcyc (fun _ => r) 0 rfl
    (fun t ht => absurd ht (Nat.not_lt_zero t))
  simpa [pathForward, pathBackward] using h

theorem kolmogorov_criterion {n : ℕ} (k : Fin n → Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) :
    (∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, π i * k i j = π j * k j i) ↔
      KolmogorovCycleCondition k := by
  classical
  refine ⟨fun ⟨π, hπ, hdb⟩ => cycleCondition_of_detailedBalance k π hπ hdb, fun hcyc => ?_⟩
  let R : Fin n → Fin n → Prop := Relation.ReflTransGen (fun a b => 0 < k a b)
  have hS : ∀ i, (univ.filter fun l => R l i).Nonempty := fun i =>
    ⟨i, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩
  let root : Fin n → Fin n := fun i => (univ.filter fun l => R l i).min' (hS i)
  have hroot : ∀ i, R (root i) i := fun i =>
    (mem_filter.mp ((univ.filter fun l => R l i).min'_mem (hS i))).2
  have hsame : ∀ i j, 0 < k i j → root i = root j := by
    intro i j hij
    have hji : 0 < k j i := (hk j i).lt_of_ne fun h0 => hij.ne' ((hrev i j).mpr h0.symm)
    have : (univ.filter fun l => R l i) = (univ.filter fun l => R l j) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.tail hij, fun h => h.tail hji⟩
    simp only [root, this]
  refine ⟨fun i => baseWeight k (root i) i, fun i => baseWeight_pos hk hrev _ _, fun i j => ?_⟩
  rcases (hk i j).eq_or_lt with h | h
  · simp only [← h, ((hrev i j).mp h.symm), mul_zero]
  · simp only [← hsame i j h]
    exact baseWeight_detailedBalance hk hrev hcyc (hroot i) h

end Coelestis.Nonequilibrium
