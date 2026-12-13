import Papers.ComplexBalancedGAC.WiufChetaevInequalities

/-!
Wiuf's class coercivity argument, using normalization by the sum of activities.
Vanishing normalized dissipation forces all activities in a connected class
to have the same positive limit. Pairing logarithmic coordinates with the
nonnegative direction in the class stoichiometric span then gives a contradiction.
The final two results pass from minimal classes to all active monomials and
control the surviving-coordinate perturbation with a non-sharp finite constant.
-/

namespace Papers.ComplexBalancedGAC.WiufClassCoercivity

open ChemPaperLib.Kinetics
open Papers.ComplexBalancedGAC.WiufChetaevInequalities
open Filter
open scoped BigOperators Topology
noncomputable section

theorem finite_positive_lower_bound {I : Type*} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ r > (0 : ℝ), ∀ i, r ≤ f i := by
  classical
  have h (s : Finset I) : ∃ r > (0 : ℝ), ∀ i ∈ s, r ≤ f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r, hr, hle⟩ := ih
      refine ⟨min r (f i), lt_min hr (hf i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j hj)
  simpa using h Finset.univ

/-- Vanishing relative entropy forces the square roots of the two activities together. -/
theorem tendsto_sqrt_sub_of_phi {x y : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hphi : Tendsto (fun n => phi (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (x n) - Real.sqrt (y n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => (Real.sqrt (x n) - Real.sqrt (y n)) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => sqrt_sub_sq_le_phi (hx n) (hy n)) hphi
  have habs := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

theorem tendsto_sub_of_phi {x y : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hx1 : ∀ n, x n ≤ 1) (hy1 : ∀ n, y n ≤ 1)
    (hphi : Tendsto (fun n => phi (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => (x n - y n)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => 4 * phi (x n) (y n)) atTop (𝓝 0) by
        simpa using hphi.const_mul 4)
    have hp := phi_nonneg (hx n) (hy n)
    have hh := sub_sq_le_two_phi_mul_add (hx n) (hy n)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hx1 n) (hy1 n)) hp]
  have habs := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

section Graph
variable {C R : Type*} [Fintype C]
  (src dst : R → C)

def Edge (a b : C) : Prop := ∃ r, src r = a ∧ dst r = b

omit [Fintype C] in
/-- This uses undirected connectivity; weak reversibility is not needed at this step. -/
theorem tendsto_sub_of_connected {B : ℕ → C → ℝ}
    (hB : ∀ n a, 0 < B n a) (hB1 : ∀ n a, B n a ≤ 1)
    (hphi : ∀ r, Tendsto (fun n => phi (B n (src r)) (B n (dst r))) atTop (𝓝 0))
    {a b : C} (hab : Relation.EqvGen (Edge src dst) a b) :
    Tendsto (fun n => B n a - B n b) atTop (𝓝 0) := by
  induction hab with
  | rel a b h =>
    obtain ⟨r, rfl, rfl⟩ := h
    exact tendsto_sub_of_phi (fun n => hB n _) (fun n => hB n _)
      (fun n => hB1 n _) (fun n => hB1 n _) (hphi r)
  | refl a => simp
  | symm a b _ ih =>
    simpa only [neg_sub, neg_zero] using ih.neg
  | trans a b c _ _ ih1 ih2 =>
    simpa only [sub_add_sub_cancel, add_zero] using ih1.add ih2

/-- With sum normalization the common limiting activity is the reciprocal class size. -/
theorem normalized_activity_tendsto [Nonempty C] {B : ℕ → C → ℝ}
    (hconn : ∀ a b, Relation.EqvGen (Edge src dst) a b)
    (hB : ∀ n a, 0 < B n a) (hsum : ∀ n, ∑ a, B n a = 1)
    (hphi : ∀ r, Tendsto (fun n => phi (B n (src r)) (B n (dst r))) atTop (𝓝 0))
    (a : C) : Tendsto (fun n => B n a) atTop (𝓝 ((Fintype.card C : ℝ)⁻¹)) := by
  have hcard : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB1 (n : ℕ) (b : C) : B n b ≤ 1 := by
    rw [← hsum n]
    exact Finset.single_le_sum (fun c _ => (hB n c).le) (Finset.mem_univ b)
  have hall (b : C) := tendsto_sub_of_connected src dst hB hB1 hphi (hconn b a)
  have htotal := tendsto_finsetSum Finset.univ (fun b _ => hall b)
  have hsum0 : Tendsto (fun n => 1 - (Fintype.card C : ℝ) * B n a) atTop (𝓝 0) := by
    simpa only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_const_zero, mul_zero] using htotal
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum0
  have hh := h.div_const (Fintype.card C : ℝ)
  simpa only [sub_sub_cancel, sub_zero, mul_div_cancel_left₀ _ hcard, one_div] using hh

theorem normalized_log_ratio_tendsto [Nonempty C] {B : ℕ → C → ℝ}
    (hconn : ∀ a b, Relation.EqvGen (Edge src dst) a b)
    (hB : ∀ n a, 0 < B n a) (hsum : ∀ n, ∑ a, B n a = 1)
    (hphi : ∀ r, Tendsto (fun n => phi (B n (src r)) (B n (dst r))) atTop (𝓝 0))
    (a b : C) : Tendsto (fun n => Real.log (B n a / B n b)) atTop (𝓝 0) := by
  have hcard : (Fintype.card C : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  have hratio := (normalized_activity_tendsto src dst hconn hB hsum hphi a).div
    (normalized_activity_tendsto src dst hconn hB hsum hphi b) hcard
  have hr : Tendsto (fun n => B n a / B n b) atTop (𝓝 1) := by
    convert hratio using 1
    simp only [div_self hcard]
  simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hr
end Graph

section Geometry
variable {S R : Type*} [Fintype S]

/-- Limits of reaction pairings extend to their real linear span. -/
theorem tendsto_pairing_span (reaction : R → S → ℝ) (xi : ℕ → S → ℝ)
    (hgen : ∀ r, Tendsto (fun n => ∑ i, reaction r i * xi n i) atTop (𝓝 0))
    {v : S → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range reaction)) :
    Tendsto (fun n => ∑ i, v i * xi n i) atTop (𝓝 0) := by
  induction hv using Submodule.span_induction with
  | mem u hu => obtain ⟨r, rfl⟩ := hu; exact hgen r
  | zero => simp
  | add u v hu hv ihu ihv =>
    simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using ihu.add ihv
  | smul a u hu ihu =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_zero] using ihu.const_mul a

/-- The contradiction used in Wiuf's class coercivity argument. -/
theorem pairing_not_tendsto_zero (xi : ℕ → S → ℝ)
    (hxi : ∀ i, Tendsto (fun n => xi n i) atTop atBot)
    {v : S → ℝ} (hv : v ≠ 0) (hv0 : ∀ i, 0 ≤ v i) :
    ¬ Tendsto (fun n => ∑ i, v i * xi n i) atTop (𝓝 0) := by
  classical
  have hcoord : ∃ i, 0 < v i := by
    by_contra h
    push Not at h
    exact hv (funext (fun i => le_antisymm (h i) (hv0 i)))
  have hsum : 0 < ∑ i, v i := by
    obtain ⟨i, hi⟩ := hcoord
    exact Finset.sum_pos' (fun j _ => hv0 j) ⟨i, Finset.mem_univ _, hi⟩
  intro hzero
  have hupper : ∀ᶠ n in atTop, ∀ i, xi n i ≤ -1 := by
    rw [eventually_all]
    intro i
    exact (hxi i).eventually (eventually_le_atBot (-1))
  have hlower : ∀ᶠ n in atTop, -(∑ i, v i) < ∑ i, v i * xi n i :=
    hzero.eventually (lt_mem_nhds (show -(∑ i, v i) < (0 : ℝ) by linarith))
  obtain ⟨n, hn, hlow⟩ := (hupper.and hlower).exists
  have hle : (∑ i, v i * xi n i) ≤ -(∑ i, v i) := by
    calc
      _ ≤ ∑ i, v i * (-1) := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hn i) (hv0 i))
      _ = _ := by simp
  exact (not_lt_of_ge hle) hlow

theorem no_vanishing_reaction_pairings (reaction : R → S → ℝ) (xi : ℕ → S → ℝ)
    (hxi : ∀ i, Tendsto (fun n => xi n i) atTop atBot)
    (hdir : ∃ v ∈ Submodule.span ℝ (Set.range reaction), v ≠ 0 ∧ ∀ i, 0 ≤ v i) :
    ¬ (∀ r, Tendsto (fun n => ∑ i, reaction r i * xi n i) atTop (𝓝 0)) := by
  obtain ⟨v, hvmem, hv, hv0⟩ := hdir
  intro hgen
  exact pairing_not_tendsto_zero xi hxi hv hv0
    (tendsto_pairing_span reaction xi hgen hvmem)
end Geometry

section Network
variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R)

def totalActivity (c z : S → ℝ) : ℝ := ∑ a, activity N c z a

theorem totalActivity_pos [Nonempty C] {c z : S → ℝ} (hc : IsPos c) (hz : IsPos z) :
    0 < totalActivity N c z :=
  Finset.sum_pos (fun a _ => activity_pos N hc hz a) Finset.univ_nonempty

theorem normalized_dissipation (q : R → ℝ) {c z : S → ℝ} [Nonempty C]
    (hc : IsPos c) (hz : IsPos z) :
    dissipation N.source N.target q (fun a => activity N c z a / totalActivity N c z) =
      dissipation N.source N.target q (activity N c z) / totalActivity N c z := by
  unfold dissipation
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  have hp := phi_scale (activity_pos N hc hz (N.source r))
    (activity_pos N hc hz (N.target r)) (inv_pos.2 (totalActivity_pos N hc hz))
  simp only [div_eq_mul_inv, mul_comm _ (totalActivity N c z)⁻¹] at hp ⊢
  rw [hp]
  ring

theorem vanishing_relative_dissipation_log_ratios [Nonempty C]
    (q : R → ℝ) (hq : ∀ r, 0 < q r) {c : S → ℝ} (hc : IsPos c)
    (hconn : ∀ a b, Relation.EqvGen (Edge N.source N.target) a b)
    (z : ℕ → S → ℝ) (hz : ∀ n, IsPos (z n))
    (hsmall : Tendsto (fun n => dissipation N.source N.target q (activity N c (z n)) /
      totalActivity N c (z n)) atTop (𝓝 0)) (a b : C) :
    Tendsto (fun n => Real.log (activity N c (z n) a / activity N c (z n) b)) atTop (𝓝 0) := by
  let B (n : ℕ) (a : C) := activity N c (z n) a / totalActivity N c (z n)
  have hB (n : ℕ) (a : C) : 0 < B n a :=
    div_pos (activity_pos N hc (hz n) _) (totalActivity_pos N hc (hz n))
  have hsum (n : ℕ) : ∑ a, B n a = 1 := by
    simp only [B, ← Finset.sum_div]
    change totalActivity N c (z n) / totalActivity N c (z n) = 1
    exact div_self (totalActivity_pos N hc (hz n)).ne'
  have hDB : Tendsto (fun n => dissipation N.source N.target q (B n)) atTop (𝓝 0) := by
    simpa only [B, normalized_dissipation N q hc (hz _)] using hsmall
  have hphi (r : R) : Tendsto (fun n => phi (B n (N.source r)) (B n (N.target r)))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => phi_nonneg (hB n _) (hB n _)) (fun n => ?_)
      (show Tendsto (fun n => dissipation N.source N.target q (B n) / q r) atTop (𝓝 0) by
        simpa using hDB.div_const (q r))
    rw [le_div_iff₀ (hq r)]
    have hle := Finset.single_le_sum
      (s := Finset.univ) (f := fun r => q r * phi (B n (N.source r)) (B n (N.target r)))
      (fun r _ => mul_nonneg (hq r).le (phi_nonneg (hB n _) (hB n _))) (Finset.mem_univ r)
    simpa only [mul_comm, dissipation] using hle
  have ht := normalized_log_ratio_tendsto N.source N.target hconn hB hsum hphi a b
  convert ht using 1
  funext n
  congr 1
  dsimp [B]
  field_simp [(totalActivity_pos N hc (hz n)).ne']

/-- A sequence approaching zero cannot have vanishing relative dissipation in a connected
class whose stoichiometric space contains a nonzero nonnegative direction. -/
theorem no_vanishing_relative_dissipation [Nonempty C]
    (q : R → ℝ) (hq : ∀ r, 0 < q r) {c : S → ℝ} (hc : IsPos c)
    (hconn : ∀ a b, Relation.EqvGen (Edge N.source N.target) a b)
    (hdir : ∃ v ∈ N.stoichSubspace, v ≠ 0 ∧ ∀ i, 0 ≤ v i)
    (z : ℕ → S → ℝ) (hz : ∀ n, IsPos (z n)) (hz0 : Tendsto z atTop (𝓝 0)) :
    ¬ Tendsto (fun n => dissipation N.source N.target q (activity N c (z n)) /
      totalActivity N c (z n)) atTop (𝓝 0) := by
  intro hsmall
  let xi (n : ℕ) (i : S) := Real.log (z n i / c i)
  have hxi (i : S) : Tendsto (fun n => xi n i) atTop atBot := by
    have hzi : Tendsto (fun n => z n i / c i) atTop (𝓝 0) := by
      simpa using ((continuous_apply i).tendsto 0 |>.comp hz0).div_const (c i)
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.2 ⟨hzi, Filter.Eventually.of_forall (fun n => div_pos (hz n i) (hc i))⟩
  apply no_vanishing_reaction_pairings N.rxnVec xi hxi hdir
  intro r
  simpa only [log_activity_ratio N hc (hz _), xi] using
    vanishing_relative_dissipation_log_ratios N q hq hc hconn z hz hsmall (N.target r) (N.source r)

theorem connected_class_coercivity [Nonempty C]
    (q : R → ℝ) (hq : ∀ r, 0 < q r) {c : S → ℝ} (hc : IsPos c)
    (hconn : ∀ a b, Relation.EqvGen (Edge N.source N.target) a b)
    (hdir : ∃ v ∈ N.stoichSubspace, v ≠ 0 ∧ ∀ i, 0 ≤ v i) :
    ∃ rho > (0 : ℝ), ∃ delta > (0 : ℝ), ∀ z : S → ℝ,
      IsPos z → ‖z‖ < rho → delta * totalActivity N c z ≤
        dissipation N.source N.target q (activity N c z) := by
  by_contra h
  push Not at h
  have hbad (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
    (1 / ((n : ℝ) + 1)) (by positivity)
  choose z hz hnorm hsmall using hbad
  have hz0 : Tendsto z atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hnorm n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  apply no_vanishing_relative_dissipation N q hq hc hconn hdir z hz hz0
  apply squeeze_zero (fun n => div_nonneg
    (dissipation_nonneg _ _ _ (fun r => (hq r).le) (activity_pos N hc (hz n)))
    (totalActivity_pos N hc (hz n)).le) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ((div_lt_iff₀ (totalActivity_pos N hc (hz n))).2 (hsmall n)).le
end Network

section Restriction
variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R)

abbrev ClassComplex (L : N.LinkageClass) := {a : C // N.linkageClassOf a = L}

noncomputable instance classComplexFintype (L : N.LinkageClass) : Fintype (ClassComplex N L) :=
  Fintype.ofFinite _

noncomputable instance classReactionFintype (L : N.LinkageClass) : Fintype (N.ClassReaction L) :=
  Fintype.ofFinite _

theorem source_target_class (r : R) : N.linkageClassOf (N.source r) = N.linkageClassOf (N.target r) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨r, rfl, rfl⟩)

def classNetwork (L : N.LinkageClass) : ReactionNetwork S (ClassComplex N L) (N.ClassReaction L) := by
  classical
  exact {
    complexVec := fun a => N.complexVec a.val
    source := fun r => ⟨N.source r.val, r.property⟩
    target := fun r => ⟨N.target r.val, (source_target_class N r.val).symm.trans r.property⟩ }

theorem classComplex_nonempty (L : N.LinkageClass) : Nonempty (ClassComplex N L) := by
  induction L using Quotient.inductionOn with
  | h a => exact ⟨⟨a, rfl⟩⟩

theorem classNetwork_stoich (L : N.LinkageClass) :
    (classNetwork N L).stoichSubspace = N.linkageStoichSubspace L := rfl

theorem classNetwork_connected (L : N.LinkageClass) :
    ∀ a b, Relation.EqvGen (Edge (classNetwork N L).source (classNetwork N L).target) a b := by
  have lift {a b : C} (h : Relation.EqvGen N.HasEdge a b) :
      ∀ (ha : N.linkageClassOf a = L) (hb : N.linkageClassOf b = L),
        Relation.EqvGen (Edge (classNetwork N L).source (classNetwork N L).target)
          ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction h with
    | rel a b h =>
      obtain ⟨r, rfl, rfl⟩ := h
      intro ha hb
      exact Relation.EqvGen.rel _ _ ⟨⟨r, ha⟩, rfl, rfl⟩
    | refl a => intro ha hb; exact Relation.EqvGen.refl _
    | symm a b h ih => intro ha hb; exact (ih hb ha).symm
    | trans a b c hab hbc ihab ihbc =>
      intro ha hc
      have hb : N.linkageClassOf b = L := (Quotient.sound hab).symm.trans ha
      exact Relation.EqvGen.trans _ _ _ (ihab ha hb) (ihbc hb hc)
  intro a b
  exact lift (Quotient.exact (a.property.trans b.property.symm)) a.property b.property

theorem linkage_class_coercivity (L : N.LinkageClass)
    (q : N.ClassReaction L → ℝ) (hq : ∀ r, 0 < q r) {c : S → ℝ} (hc : IsPos c)
    (hdir : ∃ v ∈ N.linkageStoichSubspace L, v ≠ 0 ∧ ∀ i, 0 ≤ v i) :
    ∃ rho > (0 : ℝ), ∃ delta > (0 : ℝ), ∀ z : S → ℝ,
      IsPos z → ‖z‖ < rho → delta * totalActivity (classNetwork N L) c z ≤
        dissipation (classNetwork N L).source (classNetwork N L).target q
          (activity (classNetwork N L) c z) := by
  classical
  have := classComplex_nonempty N L
  exact connected_class_coercivity (classNetwork N L) q hq hc (classNetwork_connected N L) hdir

theorem class_dissipation_le (L : N.LinkageClass) (q : R → ℝ) (hq : ∀ r, 0 ≤ q r)
    {c z : S → ℝ} (hc : IsPos c) (hz : IsPos z) :
    dissipation (classNetwork N L).source (classNetwork N L).target (fun r => q r.val)
        (activity (classNetwork N L) c z) ≤
      dissipation N.source N.target q (activity N c z) := by
  classical
  let f (r : R) := q r * phi (activity N c z (N.source r)) (activity N c z (N.target r))
  have hf (r : R) : 0 ≤ f r := mul_nonneg (hq r) (phi_nonneg (activity_pos N hc hz _) (activity_pos N hc hz _))
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun r => N.linkageClassOf (N.source r) = L) f
  have hnonneg : 0 ≤ ∑ r : {r // ¬ N.linkageClassOf (N.source r) = L}, f r.val :=
    Finset.sum_nonneg (fun r _ => hf r.val)
  have hsum' : (∑ r : N.ClassReaction L, f r.val) +
      (∑ r : {r // ¬ N.linkageClassOf (N.source r) = L}, f r.val) = ∑ r, f r := by
    convert! hsum
  change (∑ r : N.ClassReaction L, f r.val) ≤ ∑ r, f r
  rw [← hsum']
  exact le_add_of_nonneg_right hnonneg
end Restriction

section Embedded
variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R) (sigma : Finset S)

theorem exists_minimal_active_le (a : N.EmbeddedComplex sigma)
    (ha : N.IsActiveEmbeddedVertex sigma a) :
    ∃ b : N.EmbeddedComplex sigma, b.val ≤ a.val ∧
      N.IsMinimalActiveEmbeddedClass sigma ((N.embeddedNetwork sigma).linkageClassOf b) := by
  obtain ⟨b, hba, hb, hmin⟩ :=
    (Set.toFinite {b : N.EmbeddedComplex sigma | N.IsActiveEmbeddedVertex sigma b}).isPWO.exists_le_minimal ha
  refine ⟨b, hba, hb, b, rfl, fun d hd hdb => ?_⟩
  exact le_antisymm hdb (hmin hd hdb)

theorem activity_antitone_exponents {c z : sigma → ℝ} (hc : IsPos c)
    (hz : IsPos z) (hzc : ∀ i, z i ≤ c i)
    {a b : N.EmbeddedComplex sigma} (hab : a.val ≤ b.val) :
    activity (N.embeddedNetwork sigma) c z b ≤ activity (N.embeddedNetwork sigma) c z a := by
  unfold activity monomial
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  simp only [← div_pow]
  apply Finset.prod_le_prod₀ (fun i _ => (pow_pos (div_pos (hz i) (hc i)) _).le)
  intro i _
  exact pow_le_pow_of_le_one (div_pos (hz i) (hc i)).le ((div_le_one (hc i)).2 (hzc i)) (hab i)

theorem projected_zero_of_reaches (hsiphon : N.IsSiphon sigma) {a b : C}
    (hab : N.Reaches a b) (ha : N.projectedComplex sigma a = 0) :
    N.projectedComplex sigma b = 0 := by
  induction hab with
  | refl => exact ha
  | tail hpath hedge ih =>
    obtain ⟨r, rfl, rfl⟩ := hedge
    funext i
    exact (N.isSiphon_iff sigma).1 hsiphon r
      (fun j hj => congrFun ih ⟨j, hj⟩) i.val i.property

theorem embedded_edge_zero_iff (hsiphon : N.IsSiphon sigma) (hwr : N.IsWeaklyReversible)
    (r : R) : ((N.embeddedNetwork sigma).source r).val = 0 ↔
      ((N.embeddedNetwork sigma).target r).val = 0 := by
  constructor
  · exact projected_zero_of_reaches N sigma hsiphon
      (Relation.ReflTransGen.single ⟨r, rfl, rfl⟩)
  · exact projected_zero_of_reaches N sigma hsiphon (hwr r)

theorem embedded_class_zero_iff (hsiphon : N.IsSiphon sigma) (hwr : N.IsWeaklyReversible)
    {a b : N.EmbeddedComplex sigma}
    (hab : (N.embeddedNetwork sigma).linkageClassOf a =
      (N.embeddedNetwork sigma).linkageClassOf b) : a.val = 0 ↔ b.val = 0 := by
  have hh := Quotient.exact hab
  clear hab
  induction hh with
  | rel a b h =>
    obtain ⟨r, rfl, rfl⟩ := h
    exact embedded_edge_zero_iff N sigma hsiphon hwr r
  | refl => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem inactive_embedded_zero (hsiphon : N.IsSiphon sigma) (hwr : N.IsWeaklyReversible)
    {a : N.EmbeddedComplex sigma} (ha : ¬N.IsActiveEmbeddedVertex sigma a) : a.val = 0 := by
  by_contra hne
  apply ha
  intro b hb
  exact ((embedded_class_zero_iff N sigma hsiphon hwr hb).not).2 hne

/-- Uniform control of every active monomial from the estimates on minimal classes. -/
theorem active_activity_bound (q : R → ℝ) (hq : ∀ r, 0 < q r)
    {c : sigma → ℝ} (hc : IsPos c) (hdiamond : WiufDiamondCondition N sigma) :
    ∃ rho > (0 : ℝ), ∃ delta > (0 : ℝ), ∀ z : sigma → ℝ,
      IsPos z → (∀ i, z i ≤ c i) → ‖z‖ < rho →
      ∀ a : N.EmbeddedComplex sigma, N.IsActiveEmbeddedVertex sigma a →
        delta * activity (N.embeddedNetwork sigma) c z a ≤
          dissipation (N.embeddedNetwork sigma).source (N.embeddedNetwork sigma).target q
            (activity (N.embeddedNetwork sigma) c z) := by
  classical
  let M := N.embeddedNetwork sigma
  have hlocal (a : N.EmbeddedComplex sigma) : ∃ rho > (0 : ℝ), ∃ delta > (0 : ℝ),
      N.IsMinimalActiveEmbeddedClass sigma (M.linkageClassOf a) →
      ∀ z : sigma → ℝ, IsPos z → ‖z‖ < rho →
        delta * activity M c z a ≤ dissipation M.source M.target q (activity M c z) := by
    by_cases ha : N.IsMinimalActiveEmbeddedClass sigma (M.linkageClassOf a)
    · obtain ⟨v, hv, hv0, hvmem⟩ := hdiamond (M.linkageClassOf a) ha
      obtain ⟨rho, hrho, delta, hdelta, hbound⟩ := linkage_class_coercivity M (M.linkageClassOf a)
        (fun r => q r.val) (fun r => hq r.val) hc ⟨v, hvmem, hv, hv0⟩
      refine ⟨rho, hrho, delta, hdelta, fun _ z hz hn => ?_⟩
      have hle : activity M c z a ≤ totalActivity (classNetwork M (M.linkageClassOf a)) c z := by
        exact Finset.single_le_sum
          (fun b _ => (activity_pos (classNetwork M (M.linkageClassOf a)) hc hz b).le)
          (Finset.mem_univ (⟨a, rfl⟩ : ClassComplex M (M.linkageClassOf a)))
      exact (mul_le_mul_of_nonneg_left hle hdelta.le).trans
        ((hbound z hz hn).trans (class_dissipation_le M _ q (fun r => (hq r).le) hc hz))
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => (ha h).elim⟩
  choose radius hradius coeff hcoeff hlocal using hlocal
  obtain ⟨rho, hrho, hr⟩ := finite_positive_lower_bound radius hradius
  obtain ⟨delta, hdelta, hd⟩ := finite_positive_lower_bound coeff hcoeff
  refine ⟨rho, hrho, delta, hdelta, fun z hz hzc hn a ha => ?_⟩
  obtain ⟨b, hba, hb⟩ := exists_minimal_active_le N sigma a ha
  calc
    delta * activity M c z a ≤ delta * activity M c z b :=
      mul_le_mul_of_nonneg_left (activity_antitone_exponents N sigma hc hz hzc hba) hdelta.le
    _ ≤ coeff b * activity M c z b := mul_le_mul_of_nonneg_right (hd b) (activity_pos M hc hz b).le
    _ ≤ _ := hlocal b hb z hz (hn.trans_le (hr b))

theorem local_perturbation_control (q : R → ℝ) (hq : ∀ r, 0 < q r)
    {c : sigma → ℝ} (hc : IsPos c) (hdiamond : WiufDiamondCondition N sigma)
    (hsiphon : N.IsSiphon sigma) (hwr : N.IsWeaklyReversible) :
    ∃ radius > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ z : sigma → ℝ,
      IsPos z → (∀ i, z i ≤ c i) → ‖z‖ < radius →
      ∀ (rho : R → ℝ) (eta : ℝ), 0 ≤ eta → (∀ r, |rho r - 1| ≤ eta) →
        |perturbation (N.embeddedNetwork sigma).source (N.embeddedNetwork sigma).target q
          (activity (N.embeddedNetwork sigma) c z) rho| ≤
        eta * (1 + K) * dissipation (N.embeddedNetwork sigma).source
          (N.embeddedNetwork sigma).target q (activity (N.embeddedNetwork sigma) c z) := by
  classical
  let M := N.embeddedNetwork sigma
  obtain ⟨radius, hradius, delta, hdelta, hact⟩ := active_activity_bound N sigma q hq hc hdiamond
  let K := 2 * (∑ r, q r) / delta
  refine ⟨radius, hradius, K, div_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun r _ => (hq r).le))) hdelta.le, fun z hz hzc hn rho eta heta hrho => ?_⟩
  let A := activity M c z
  let D := dissipation M.source M.target q A
  have hD : 0 ≤ D := dissipation_nonneg _ _ _ (fun r => (hq r).le) (activity_pos M hc hz)
  have hedge (r : R) : delta * |A (M.source r) - A (M.target r)| ≤ 2 * D := by
    by_cases has : N.IsActiveEmbeddedVertex sigma (M.source r)
    · have hat : N.IsActiveEmbeddedVertex sigma (M.target r) := by
        change N.IsActiveEmbeddedClass sigma (M.linkageClassOf (M.target r))
        rw [← source_target_class M r]
        exact has
      have hs := hact z hz hzc hn (M.source r) has
      have ht := hact z hz hzc hn (M.target r) hat
      have habs : |A (M.source r) - A (M.target r)| ≤ A (M.source r) + A (M.target r) := by
        apply abs_le.2
        have hs0 := (activity_pos M hc hz (M.source r)).le
        have ht0 := (activity_pos M hc hz (M.target r)).le
        constructor <;> dsimp [A] at * <;> linarith
      have hm := mul_le_mul_of_nonneg_left habs hdelta.le
      dsimp [A, D] at *
      linarith
    · have hs := inactive_embedded_zero N sigma hsiphon hwr has
      have ht := (embedded_edge_zero_iff N sigma hsiphon hwr r).1 hs
      change (M.target r).val = 0 at ht
      have hAs : A (M.source r) = 1 := by
        change monomial (M.source r).val z / monomial (M.source r).val c = 1
        simp [hs, monomial]
      have hAt : A (M.target r) = 1 := by
        change monomial (M.target r).val z / monomial (M.target r).val c = 1
        simp [ht, monomial]
      rw [hAs, hAt, sub_self, abs_zero, mul_zero]
      positivity
  have htheta : (∑ r, q r * |A (M.source r) - A (M.target r)|) ≤ K * D := by
    suffices h : delta * (∑ r, q r * |A (M.source r) - A (M.target r)|) ≤ delta * (K * D) by
      nlinarith
    calc
      _ = ∑ r, q r * (delta * |A (M.source r) - A (M.target r)|) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ ∑ r, q r * (2 * D) := Finset.sum_le_sum (fun r _ =>
        mul_le_mul_of_nonneg_left (hedge r) (hq r).le)
      _ = delta * (K * D) := by rw [← Finset.sum_mul]; dsimp [K]; field_simp
  calc
    _ ≤ eta * (D + ∑ r, q r * |A (M.source r) - A (M.target r)|) :=
      perturbation_bound _ _ _ rho (fun r => (hq r).le) (activity_pos M hc hz) hrho
    _ ≤ eta * (D + K * D) := mul_le_mul_of_nonneg_left (add_le_add le_rfl htheta) heta
    _ = _ := by ring
end Embedded

end
end Papers.ComplexBalancedGAC.WiufClassCoercivity
