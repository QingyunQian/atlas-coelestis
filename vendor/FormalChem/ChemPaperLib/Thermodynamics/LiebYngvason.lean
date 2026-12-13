import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Entropy for scaled products of one thermodynamic system

Lieb and Yngvason, *The physics and mathematics of the second law of thermodynamics*,
§II, Theorem 2.2. A product records the total amount of each state in its finite
support. Thus permutations and splitting a factor into copies of the same state
(A5) already give equal representatives. A signed difference is used only in the
proof and in the generalized reference cut (equations 2.11 and 2.14).
-/

namespace ChemPaperLib.Thermodynamics.LiebYngvason

noncomputable section

open Filter Set
open scoped Topology NNReal

variable {Γ : Type*}

/-- Normal form of a finite product. Every coefficient on the support is positive. -/
def productCone (Γ : Type*) : Submodule ℝ≥0 (Γ →₀ ℝ) where
  carrier := {v : Γ →₀ ℝ | 0 ≤ v}
  zero_mem' := le_refl (0 : Γ →₀ ℝ)
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  smul_mem' r _ hv i := mul_nonneg r.property (hv i)

abbrev ScaledProduct (Γ : Type*) := ↥(productCone Γ)

namespace ScaledProduct

def state (x : Γ) : ScaledProduct Γ :=
  ⟨Finsupp.single x 1, by change 0 ≤ Finsupp.single x (1 : ℝ); simp⟩

/-- Weighted sum over the support, with repeated occurrences combined. -/
def weightedSum (f : Γ → ℝ) (p : ScaledProduct Γ) : ℝ :=
  Finsupp.linearCombination ℝ f p.val

def totalScale (p : ScaledProduct Γ) : ℝ := weightedSum (fun _ => 1) p

@[simp] theorem weightedSum_state (f : Γ → ℝ) (x : Γ) :
    weightedSum f (state x) = f x := by simp [weightedSum, state]

@[simp] theorem totalScale_state (x : Γ) : totalScale (state x) = 1 :=
  weightedSum_state _ _

@[simp] theorem weightedSum_add (f : Γ → ℝ) (p q : ScaledProduct Γ) :
    weightedSum f (p + q) = weightedSum f p + weightedSum f q :=
  map_add _ _ _

@[simp] theorem weightedSum_smul (f : Γ → ℝ) (r : ℝ≥0) (p : ScaledProduct Γ) :
    weightedSum f (r • p) = r * weightedSum f p :=
  (Finsupp.linearCombination ℝ f).map_smul (r : ℝ) p.val

/-- A product indexed by any finite type, including repeated states. -/
def ofFamily {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i) (x : ι → Γ) :
    ScaledProduct Γ :=
  ∑ i, NNReal.mk (t i) (ht i).le • state (x i)

@[simp] theorem weightedSum_ofFamily {ι : Type*} [Fintype ι]
    (f : Γ → ℝ) (t : ι → ℝ) (ht : ∀ i, 0 < t i) (x : ι → Γ) :
    weightedSum f (ofFamily t ht x) = ∑ i, t i * f (x i) := by
  unfold ofFamily weightedSum
  rw [Submodule.coe_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (weightedSum_smul f _ (state (x i))).trans
    (by rw [weightedSum_state]; rfl)

@[simp] theorem totalScale_ofFamily {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (x : ι → Γ) :
    totalScale (ofFamily t ht x) = ∑ i, t i := by simp [totalScale]

end ScaledProduct

open ScaledProduct

/-- A1–A6 and comparison for equal amounts of the same substance. A5 is
witnessed by equality in the normal form. A6 uses arbitrary fixed auxiliary products. -/
structure AdiabaticSystem (Γ : Type*) where
  prec : ScaledProduct Γ → ScaledProduct Γ → Prop
  /-- A1. Reflexivity. -/
  refl (p) : prec p p
  /-- A2. Transitivity. -/
  trans {p q r} : prec p q → prec q r → prec p r
  /-- A3. Consistency under composition. -/
  consistent {p q u v} : prec p q → prec u v → prec (p + u) (q + v)
  /-- A4. Invariance under positive scaling. -/
  scale {p q} (t : ℝ≥0) : 0 < t → prec p q → prec (t • p) (t • q)
  /-- A5. Splitting and recombination. -/
  split (x : Γ) (s t : ℝ≥0) (_ : 0 < s) (_ : 0 < t) :
    prec ((s + t) • state x) (s • state x + t • state x) ∧
    prec (s • state x + t • state x) ((s + t) • state x) := by
      intros; rw [add_smul]; exact ⟨refl _, refl _⟩
  /-- A6. Stability under vanishing auxiliary systems. -/
  stable {p q} (u v : ScaledProduct Γ) (ε : ℕ → ℝ≥0) :
    (∀ n, 0 < ε n) → Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) →
    (∀ n, prec (p + ε n • u) (q + ε n • v)) → prec p q
  /-- CH. Comparability on each fixed total scale. -/
  compare {p q} : totalScale p = totalScale q → prec p q ∨ prec q p

variable (A : AdiabaticSystem Γ)

/-- A strictly ordered pair fixes the origin and unit of entropy. -/
structure References (A : AdiabaticSystem Γ) where
  low : Γ
  high : Γ
  forward : A.prec (state low) (state high)
  strict : ¬ A.prec (state high) (state low)

private def eps (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

private theorem eps_lim : Tendsto (fun n => (eps n : ℝ)) atTop (𝓝 0) := by
  simpa [eps, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Cancellation of a spectator, derived by using it successively on n copies
and then scaling the entire process down before applying stability. -/
theorem cancel {p q z : ScaledProduct Γ} (h : A.prec (p + z) (q + z)) : A.prec p q := by
  have iter (n : ℕ) : A.prec (n • p + z) (n • q + z) := by
    induction n with
    | zero => simpa using A.refl z
    | succ n ih =>
      have h₁ := A.consistent (A.refl (n • p)) h
      have h₂ := A.consistent ih (A.refl q)
      rw [succ_nsmul, succ_nsmul]
      apply A.trans (by simpa only [add_assoc] using h₁)
      convert h₂ using 1 <;> abel
  apply A.stable z z eps eps_pos eps_lim
  intro n
  have shrink (v : ScaledProduct Γ) : eps n • ((n + 1) • v + z) = v + eps n • z := by
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]
    simp [eps]
  simpa only [shrink] using A.scale (eps n) (eps_pos n) (iter (n + 1))

private abbrev V (Γ : Type*) := Γ →₀ ℝ

private def mass : V Γ →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)

/-- The cone of accessible changes in the signed space. -/
private def Possible (v : V Γ) : Prop :=
  ∃ p q : ScaledProduct Γ, A.prec p q ∧ v = q.val - p.val

private theorem possible_diff (p q : ScaledProduct Γ) :
    Possible A (q.val - p.val) ↔ A.prec p q := by
  refine ⟨?_, fun h => ⟨p, q, h, rfl⟩⟩
  rintro ⟨a, b, h, he⟩
  have eq : a + q = b + p := Subtype.ext (by
    change a.val + q.val = b.val + p.val
    rw [sub_eq_sub_iff_add_eq_add] at he
    simpa only [add_comm] using he)
  apply cancel A (z := a)
  simpa only [add_comm p a, add_comm q a, eq] using A.consistent h (A.refl p)

private theorem possible_zero : Possible A (0 : V Γ) :=
  ⟨0, 0, A.refl _, by simp⟩

private theorem possible_add {v w : V Γ} (h : Possible A v) (k : Possible A w) :
    Possible A (v + w) := by
  obtain ⟨p, q, hp, rfl⟩ := h
  obtain ⟨u, z, hu, rfl⟩ := k
  exact ⟨p + u, q + z, A.consistent hp hu, by simp only [Submodule.coe_add]; abel⟩

private theorem possible_smul {v : V Γ} {t : ℝ} (ht : 0 ≤ t) (h : Possible A v) :
    Possible A (t • v) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using possible_zero A
  obtain ⟨p, q, hp, rfl⟩ := h
  let r : ℝ≥0 := ⟨t, ht.le⟩
  exact ⟨r • p, r • q, A.scale r ht hp, smul_sub t _ _⟩

private theorem decompose (v : V Γ) : ∃ p q : ScaledProduct Γ, v = q.val - p.val :=
  ⟨⟨v⁻, by exact negPart_nonneg v⟩, ⟨v⁺, by exact posPart_nonneg v⟩, (posPart_sub_negPart v).symm⟩

private theorem possible_total {v : V Γ} (h : mass v = 0) :
    Possible A v ∨ Possible A (-v) := by
  obtain ⟨p, q, rfl⟩ := decompose v
  rw [map_sub, sub_eq_zero] at h
  rcases A.compare (p := q) (q := p) h with k | k
  · exact Or.inr ⟨q, p, k, neg_sub _ _⟩
  · exact Or.inl ⟨p, q, k, rfl⟩

/-- A6 on differences, including signed perturbation directions. -/
private theorem possible_limit {v w : V Γ}
    (h : ∀ n, Possible A (v + (eps n : ℝ) • w)) : Possible A v := by
  obtain ⟨p, q, rfl⟩ := decompose v
  obtain ⟨a, b, rfl⟩ := decompose w
  apply (possible_diff A p q).2
  apply A.stable a b eps eps_pos eps_lim
  intro n
  apply (possible_diff A _ _).1
  change Possible A ((q.val + (eps n : ℝ) • b.val) - (p.val + (eps n : ℝ) • a.val))
  convert h n using 1
  module


variable {A} (R : References A)

private def direction : V Γ := (state R.high).val - (state R.low).val

private theorem mass_state (x : Γ) : mass (state x).val = 1 := totalScale_state x

private theorem mass_direction : mass (direction R) = 0 := by
  simp [direction, mass_state]

private theorem possible_ray (t : ℝ) : Possible A (t • direction R) ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra! ht
    have k := possible_smul A (inv_nonneg.mpr (neg_nonneg.mpr ht.le)) h
    rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ ht.ne, neg_one_smul, direction, neg_sub] at k
    exact R.strict ((possible_diff A _ _).1 k)
  · intro ht
    exact possible_smul A ht ((possible_diff A _ _).2 R.forward)

/-- Generalized comparison with a reference mixture. For a single state one
takes v = X − X₀, so its accessible changes are X − ((1−t)X₀ + tX₁).
The definition via differences moves negative amounts to the opposite side. -/
private def cut (v : V Γ) : Set ℝ := {t | Possible A (v - t • direction R)}

private theorem cut_lower {v : V Γ} {s t : ℝ} (hs : s ≤ t) (ht : t ∈ cut R v) :
    s ∈ cut R v := by
  have k := possible_add A ht ((possible_ray R (t - s)).2 (sub_nonneg.mpr hs))
  change Possible A (v - s • direction R)
  convert k using 1
  module

/-- An empty lower cut would, by CH, allow every comparison in reverse.
Scaling these comparisons down and applying A6 would reverse the strict references. -/
private theorem cut_nonempty {v : V Γ} (hv : mass v = 0) : (cut R v).Nonempty := by
  by_contra h
  have rev (t : ℝ) : Possible A (-(v - t • direction R)) := by
    apply (possible_total A (v := v - t • direction R) (by simp [hv, mass_direction])).resolve_left
    exact fun k => h ⟨t, k⟩
  have reverseDirection : Possible A (-(direction R)) := by
    apply possible_limit A (w := -v)
    intro n
    let e : ℝ := eps n
    have he : 0 < e := (eps_pos n)
    have k := possible_smul A he.le (rev (-e⁻¹))
    change Possible A (-direction R + e • -v)
    rw [smul_neg, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ he.ne'] at k
    convert k using 1
    module
  exact R.strict ((possible_diff A _ _).1 (by simpa [direction] using reverseDirection))

private theorem cut_bddAbove {v : V Γ} (hv : mass v = 0) : BddAbove (cut R v) := by
  obtain ⟨s, hs⟩ := cut_nonempty R (v := -v) (by simp [hv])
  refine ⟨-s, fun t ht => ?_⟩
  have k := possible_add A ht hs
  have h : Possible A ((-s - t) • direction R) := by
    convert k using 1
    module
  linarith [(possible_ray R _).1 h]

/-- Values on both sides of the supremum converge to equivalent changes.
Stability supplies the two endpoint comparisons even when the state is outside the strip. -/
private theorem cut_sup_equiv {v : V Γ} (hv : mass v = 0) :
    Possible A (v - sSup (cut R v) • direction R) ∧
    Possible A (-(v - sSup (cut R v) • direction R)) := by
  let s := sSup (cut R v)
  have hn := cut_nonempty R hv
  have hb := cut_bddAbove R hv
  constructor
  · apply possible_limit A (w := direction R)
    intro n
    have he : 0 < (eps n : ℝ) := eps_pos n
    obtain ⟨t, ht, hr⟩ := exists_lt_of_lt_csSup hn (show s - (eps n : ℝ) < s by linarith)
    have k := cut_lower R hr.le ht
    change Possible A (v - (s - (eps n : ℝ)) • direction R) at k
    change Possible A (v - s • direction R + (eps n : ℝ) • direction R)
    convert k using 1
    module
  · apply possible_limit A (w := direction R)
    intro n
    let r : ℝ := s + (eps n : ℝ)
    have hr : s < r := lt_add_of_pos_right _ (eps_pos n)
    have k := (possible_total A (v := v - r • direction R)
      (by simp [hv, mass_direction])).resolve_left
      (fun h => hr.not_ge (le_csSup hb (show r ∈ cut R v from h)))
    change Possible A (-(v - s • direction R) + (eps n : ℝ) • direction R)
    dsimp [r] at k
    convert k using 1
    module

/-- Parameters of all generalized reference mixtures accessible to x from below. -/
def referenceCut (x : Γ) : Set ℝ := cut R ((state x).val - (state R.low).val)

/-- Positive-product version of the generalized reference comparison, valid for
all real parameters. A negative reference coefficient moves to the right. -/
theorem mem_referenceCut_iff (x : Γ) (t : ℝ) :
    t ∈ referenceCut R x ↔ A.prec
      ((1 - t).toNNReal • state R.low + t.toNNReal • state R.high)
      (state x + (t - 1).toNNReal • state R.low + (-t).toNNReal • state R.high) := by
  rw [← possible_diff]
  change Possible A ((state x).val - (state R.low).val -
    t • ((state R.high).val - (state R.low).val)) ↔ Possible A
    ((state x).val + ((t - 1).toNNReal : ℝ) • (state R.low).val +
      ((-t).toNNReal : ℝ) • (state R.high).val -
      (((1 - t).toNNReal : ℝ) • (state R.low).val + (t.toNNReal : ℝ) • (state R.high).val))
  apply Iff.of_eq
  congr 1
  match_scalars <;> simp only [Real.coe_toNNReal'] <;> grind

theorem referenceCut_nonempty (x : Γ) : (referenceCut R x).Nonempty :=
  cut_nonempty R (by simp [mass_state])

theorem referenceCut_bddAbove (x : Γ) : BddAbove (referenceCut R x) :=
  cut_bddAbove R (by simp [mass_state])

def canonicalEntropy (x : Γ) : ℝ := sSup (referenceCut R x)


/-- Within the reference strip the lower endpoint is admissible and the
upper endpoint bounds the cut. The global bounds above also cover both exterior regions. -/
theorem referenceCut_band {x : Γ} (hl : A.prec (state R.low) (state x))
    (hh : A.prec (state x) (state R.high)) :
    0 ∈ referenceCut R x ∧ 1 ∈ upperBounds (referenceCut R x) := by
  constructor
  · change Possible A (_ - (0 : ℝ) • _)
    simpa using (possible_diff A _ _).2 hl
  · intro t ht
    have k := possible_add A ht ((possible_diff A _ _).2 hh)
    have h : Possible A ((1 - t) • direction R) := by
      convert k using 1
      unfold direction
      module
    linarith [(possible_ray R _).1 h]

theorem canonicalEntropy_ref_zero : canonicalEntropy R R.low = 0 := by
  have h : referenceCut R R.low = Iic 0 := by
    ext t
    change Possible A ((state R.low).val - (state R.low).val - t • direction R) ↔ t ≤ 0
    rw [sub_self, zero_sub, ← neg_smul, possible_ray, neg_nonneg]
  simp [canonicalEntropy, h]

theorem canonicalEntropy_ref_one : canonicalEntropy R R.high = 1 := by
  have h : referenceCut R R.high = Iic 1 := by
    ext t
    change Possible A (direction R - t • direction R) ↔ t ≤ 1
    rw [show direction R - t • direction R = (1 - t) • direction R by module,
      possible_ray, sub_nonneg]
  simp [canonicalEntropy, h]

/-- Reversible differences form a real subspace: multiplying by a negative
scalar interchanges the forward and reverse comparisons. -/
private def reversible (A : AdiabaticSystem Γ) : Submodule ℝ (V Γ) where
  carrier := {v | Possible A v ∧ Possible A (-v)}
  zero_mem' := ⟨possible_zero A, by simpa using possible_zero A⟩
  add_mem' hv hw := ⟨possible_add A hv.1 hw.1, by
    simpa only [neg_add] using possible_add A hv.2 hw.2⟩
  smul_mem' t v hv := by
    rcases le_or_gt 0 t with ht | ht
    · exact ⟨possible_smul A ht hv.1, by simpa only [smul_neg] using possible_smul A ht hv.2⟩
    · have ht' := neg_nonneg.mpr ht.le
      exact ⟨by simpa using possible_smul A ht' hv.2, by simpa using possible_smul A ht' hv.1⟩

/-- Subtract the reference mixture having the same mass and entropy. -/
private def residual : V Γ →ₗ[ℝ] V Γ :=
  LinearMap.id - mass.smulRight (state R.low).val -
    (Finsupp.linearCombination ℝ (canonicalEntropy R)).smulRight (direction R)

private theorem residual_mem (v : V Γ) : residual R v ∈ reversible A := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | single x t =>
    have h : residual R (state x).val ∈ reversible A := by
      change (state x).val - mass (state x).val • (state R.low).val -
        weightedSum (canonicalEntropy R) (state x) • direction R ∈ reversible A
      rw [mass_state, one_smul, weightedSum_state]
      exact cut_sup_equiv R (by simp [mass_state])
    have he : Finsupp.single x t = t • (state x).val := by simp [state, Finsupp.smul_single]
    rw [he, map_smul]
    exact Submodule.smul_mem _ _ h

private theorem possible_iff_weight {v : V Γ} (hv : mass v = 0) :
    Possible A v ↔ 0 ≤ Finsupp.linearCombination ℝ (canonicalEntropy R) v := by
  let t := Finsupp.linearCombination ℝ (canonicalEntropy R) v
  have h := residual_mem R v
  change Possible A (v - mass v • (state R.low).val - t • direction R) ∧
    Possible A (-(v - mass v • (state R.low).val - t • direction R)) at h
  rw [hv, zero_smul, sub_zero] at h
  constructor
  · intro k
    apply (possible_ray R t).1
    convert possible_add A k h.2 using 1
    abel
  · intro k
    convert possible_add A h.1 ((possible_ray R t).2 k) using 1
    abel

/-- Equation 2.10, including arbitrary numbers of factors on the two sides. -/
theorem canonicalEntropy_scaledProduct_iff_prec {p q : ScaledProduct Γ}
    (h : totalScale p = totalScale q) :
    A.prec p q ↔ weightedSum (canonicalEntropy R) p ≤ weightedSum (canonicalEntropy R) q := by
  rw [← possible_diff A, possible_iff_weight R (by rw [map_sub]; exact sub_eq_zero.mpr h.symm),
    map_sub, sub_nonneg]
  rfl

/-- The indexed form of equation 2.10; each side has its own index type and scales. -/
theorem canonicalEntropy_ofFamily_iff_prec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (x : ι → Γ)
    (s : κ → ℝ) (hs : ∀ j, 0 < s j) (y : κ → Γ) (h : ∑ i, t i = ∑ j, s j) :
    A.prec (ofFamily t ht x) (ofFamily s hs y) ↔
      ∑ i, t i * canonicalEntropy R (x i) ≤ ∑ j, s j * canonicalEntropy R (y j) := by
  simpa using canonicalEntropy_scaledProduct_iff_prec R (p := ofFamily t ht x)
    (q := ofFamily s hs y) (by simpa using h)

theorem canonicalEntropy_iff_prec (x y : Γ) :
    A.prec (state x) (state y) ↔ canonicalEntropy R x ≤ canonicalEntropy R y := by
  simpa using canonicalEntropy_scaledProduct_iff_prec R (p := state x) (q := state y) (by simp)

/-- If f represents the equal-mass comparisons, it is nondecreasing on every
accessible signed difference of mass zero. -/
private theorem weight_nonneg_of_possible (f : Γ → ℝ)
    (hf : ∀ p q, totalScale p = totalScale q →
      (A.prec p q ↔ weightedSum f p ≤ weightedSum f q))
    {v : V Γ} (hv : mass v = 0) (k : Possible A v) :
    0 ≤ Finsupp.linearCombination ℝ f v := by
  obtain ⟨p, q, hp, rfl⟩ := k
  rw [map_sub, sub_eq_zero] at hv
  rw [map_sub, sub_nonneg]
  exact (hf _ _ hv.symm).1 hp

private theorem affine_formula (f : Γ → ℝ)
    (hf : ∀ p q, totalScale p = totalScale q →
      (A.prec p q ↔ weightedSum f p ≤ weightedSum f q)) (x : Γ) :
    f x = (f R.high - f R.low) * canonicalEntropy R x + f R.low := by
  let v := (state x).val - (state R.low).val - canonicalEntropy R x • direction R
  have h : Possible A v ∧ Possible A (-v) := cut_sup_equiv R (by simp [mass_state])
  have hv : mass v = 0 := by simp [v, mass_state, mass_direction]
  have h₁ := weight_nonneg_of_possible f hf hv h.1
  have h₂ := weight_nonneg_of_possible f hf (v := -v) (by simp [hv]) h.2
  have eq := le_antisymm (neg_nonneg.mp (by simpa only [map_neg] using h₂)) h₁
  simp [v, direction, state] at eq
  linarith

theorem canonicalEntropy_affine_unique (f : Γ → ℝ)
    (hf : ∀ p q, totalScale p = totalScale q →
      (A.prec p q ↔ weightedSum f p ≤ weightedSum f q)) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ x, f x = a * canonicalEntropy R x + b := by
  have h := (hf (state R.high) (state R.low) (by simp)).not.mp R.strict
  simp only [weightedSum_state, not_le] at h
  exact ⟨_, sub_pos.mpr h, _, affine_formula R f hf⟩

theorem canonicalEntropy_affine_unique_scaled (f : Γ → ℝ)
    (hf : ∀ p q, totalScale p = totalScale q →
      (A.prec p q ↔ weightedSum f p ≤ weightedSum f q)) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ (t : ℝ), 0 < t → ∀ x,
      t * f x = a * (t * canonicalEntropy R x) + t * b := by
  obtain ⟨a, ha, b, hb⟩ := canonicalEntropy_affine_unique R f hf
  refine ⟨a, ha, b, fun t _ x => ?_⟩
  rw [hb]
  ring

end
end ChemPaperLib.Thermodynamics.LiebYngvason
