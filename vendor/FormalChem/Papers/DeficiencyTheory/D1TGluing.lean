import Papers.DeficiencyTheory.Defs
import Papers.DeficiencyTheory.D1TSignCompatibility

open ChemPaperLib.Kinetics
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Papers.DeficiencyTheory.D1T

section LinearAlgebra

variable {L E F : Type*} [Fintype L] [DecidableEq L]
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- The finite sum of vectors in a family of subspaces. -/
def subspaceSumMap (U : L → Submodule ℝ E) : (∀ l, U l) →ₗ[ℝ] E :=
  LinearMap.lsum ℝ (fun l => U l) ℝ (fun l => (U l).subtype)

@[simp] theorem subspaceSumMap_apply (U : L → Submodule ℝ E) (v : ∀ l, U l) :
    subspaceSumMap U v = ∑ l, (v l : E) := by
  simp [subspaceSumMap, LinearMap.lsum_apply]

@[simp] theorem subspaceSumMap_single (U : L → Submodule ℝ E) (l : L) (v : U l) :
    subspaceSumMap U (Pi.single l v) = v :=
  LinearMap.lsum_piSingle ℝ (fun l => U l) ℝ (fun l => (U l).subtype) l v

theorem range_subspaceSumMap (U : L → Submodule ℝ E) :
    LinearMap.range (subspaceSumMap U) = ⨆ l, U l := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [subspaceSumMap_apply]
    exact Submodule.sum_mem _ (fun l _ => (le_iSup U l) (v l).property)
  · refine iSup_le fun l v hv => ?_
    exact ⟨Pi.single l ⟨v, hv⟩, subspaceSumMap_single U l ⟨v, hv⟩⟩

def subspaceSumEquiv (U : L → Submodule ℝ E)
    (hi : Function.Injective (subspaceSumMap U)) : (∀ l, U l) ≃ₗ[ℝ] ↥(⨆ l, U l) :=
  (LinearEquiv.ofInjective (subspaceSumMap U) hi).trans
    (LinearEquiv.ofEq _ _ (range_subspaceSumMap U))

variable [FiniteDimensional ℝ E]

theorem finrank_iSup_of_injective (U : L → Submodule ℝ E)
    (hi : Function.Injective (subspaceSumMap U)) :
    Module.finrank ℝ ↥(⨆ l, U l) = ∑ l, Module.finrank ℝ (U l) := by
  rw [← (subspaceSumEquiv U hi).finrank_eq, Module.finrank_pi_fintype]

private def restrictedKerEquiv (Y : E →ₗ[ℝ] F) (U : Submodule ℝ E) :
    LinearMap.ker (Y.domRestrict U) ≃ₗ[ℝ] ↥(LinearMap.ker Y ⊓ U) where
  toFun v := ⟨v.val.val, v.property, v.val.property⟩
  invFun v := ⟨⟨v.val, v.property.2⟩, v.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_map_add_kernel (Y : E →ₗ[ℝ] F) (U : Submodule ℝ E) :
    Module.finrank ℝ (U.map Y) + Module.finrank ℝ ↥(LinearMap.ker Y ⊓ U) =
      Module.finrank ℝ U := by
  have h := (Y.domRestrict U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, (restrictedKerEquiv Y U).finrank_eq] at h

/-- Additivity of the kernel dimensions preserves the direct decomposition under a map. -/
theorem subspaceSumMap_injective_of_kernel_additive
    (Y : E →ₗ[ℝ] F) (U : L → Submodule ℝ E)
    (hi : Function.Injective (subspaceSumMap U))
    (hd : (∑ l, Module.finrank ℝ ↥(LinearMap.ker Y ⊓ U l)) =
      Module.finrank ℝ ↥(LinearMap.ker Y ⊓ ⨆ l, U l)) :
    Function.Injective (subspaceSumMap (fun l => (U l).map Y)) := by
  let W := fun l => (U l).map Y
  have hsum : (∑ l, Module.finrank ℝ (W l)) +
      (∑ l, Module.finrank ℝ ↥(LinearMap.ker Y ⊓ U l)) =
      ∑ l, Module.finrank ℝ (U l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => finrank_map_add_kernel Y (U l)
  have hglobal := finrank_map_add_kernel Y (⨆ l, U l)
  rw [Submodule.map_iSup, finrank_iSup_of_injective U hi] at hglobal
  have hdim : Module.finrank ℝ ↥(⨆ l, W l) = Module.finrank ℝ (∀ l, W l) := by
    rw [Module.finrank_pi_fintype]
    dsimp [W] at hsum ⊢
    omega
  have hnull := (subspaceSumMap W).finrank_range_add_finrank_ker
  rw [range_subspaceSumMap, hdim] at hnull
  have hz : Module.finrank ℝ ↥(LinearMap.ker (subspaceSumMap W)) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp ((Submodule.finrank_eq_zero).mp hz)

omit [FiniteDimensional ℝ E] in
/-- Extend arbitrary class functionals across an independent sum. -/
theorem exists_glued_functional (U : L → Submodule ℝ E)
    (hi : Function.Injective (subspaceSumMap U)) (f : ∀ l, U l →ₗ[ℝ] ℝ) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ l (v : U l), g v = f l v := by
  let e := subspaceSumEquiv U hi
  let q : (⨆ l, U l : Submodule ℝ E) →ₗ[ℝ] ℝ :=
    (LinearMap.lsum ℝ (fun l => U l) ℝ f).comp e.symm.toLinearMap
  obtain ⟨g, hg⟩ := q.exists_extend
  refine ⟨g, fun l v => ?_⟩
  have h := LinearMap.congr_fun hg (e (Pi.single l v))
  change g (subspaceSumMap U (Pi.single l v)) =
    (LinearMap.lsum ℝ (fun l => U l) ℝ f) (e.symm (e (Pi.single l v))) at h
  simpa only [subspaceSumMap_single, e.symm_apply_apply,
    LinearMap.lsum_piSingle] using h

omit [FiniteDimensional ℝ E] in
/-- A functional vanishing on a kernel factors through the image and extends to the codomain. -/
theorem exists_factor_functional (Y : E →ₗ[ℝ] F) (f : E →ₗ[ℝ] ℝ)
    (hf : LinearMap.ker Y ≤ LinearMap.ker f) :
    ∃ g : F →ₗ[ℝ] ℝ, ∀ v, g (Y v) = f v := by
  let q : LinearMap.range Y →ₗ[ℝ] ℝ :=
    ((LinearMap.ker Y).liftQ f hf).comp Y.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := q.exists_extend
  refine ⟨g, fun v => ?_⟩
  have hi : Y v ∈ LinearMap.range Y := ⟨v, rfl⟩
  have h := LinearMap.congr_fun hg ⟨Y v, hi⟩
  exact h.trans (congrArg ((LinearMap.ker Y).liftQ f hf)
    (Y.quotKerEquivRange_symm_apply_image v hi))

end LinearAlgebra

/-- A coordinate pairing as a linear functional in its second argument. -/
def pairLinear {ι : Type*} [Fintype ι] (u : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := pair u
  map_add' x y := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [pair, Finset.mul_sum, mul_left_comm]

@[simp] theorem pairLinear_apply {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    pairLinear u v = pair u v := rfl

theorem exists_pair_representative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) : ∃ u : ι → ℝ, ∀ v, pair u v = f v := by
  refine ⟨fun i => f (Pi.single i 1), fun v => ?_⟩
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i <;> simp [hji]
  rw [h, map_smul, smul_eq_mul, mul_comm]



section Network

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

private theorem range_columnMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    LinearMap.range (ReactionNetwork.columnMap v) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, ReactionNetwork.columnMap_single _ _⟩

/-- The incidence subspace carried by a linkage class, in full complex coordinates. -/
def linkageIncidence (l : N.LinkageClass) : Submodule ℝ (C → ℝ) :=
  Submodule.span ℝ (Set.range (fun r : N.ClassReaction l => N.incidenceColumn r.val))

theorem linkageDeficiency_eq (l : N.LinkageClass) :
    N.linkageDeficiency l =
      Module.finrank ℝ ↥(LinearMap.ker N.complexMap ⊓ linkageIncidence N l) := by
  classical
  unfold ReactionNetwork.linkageDeficiency linkageIncidence
  dsimp only
  rw [range_columnMap]

theorem linkageIncidence_map (l : N.LinkageClass) :
    (linkageIncidence N l).map N.complexMap = N.linkageStoichSubspace l := by
  rw [linkageIncidence, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, ReactionNetwork.complexMap_incidenceColumn]
  rfl

theorem iSup_linkageIncidence :
    (⨆ l, linkageIncidence N l) = LinearMap.range N.incidenceMap := by
  classical
  change _ = LinearMap.range (ReactionNetwork.columnMap N.incidenceColumn)
  rw [range_columnMap]
  apply le_antisymm
  · refine iSup_le fun l => Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨r.val, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact (le_iSup (linkageIncidence N) (N.linkageClassOf (N.source r)))
      (Submodule.subset_span ⟨⟨r, rfl⟩, rfl⟩)

theorem iSup_linkageStoichSubspace :
    (⨆ l, N.linkageStoichSubspace l) = N.stoichSubspace := by
  apply le_antisymm
  · refine iSup_le fun l => Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨r.val, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact (le_iSup N.linkageStoichSubspace (N.linkageClassOf (N.source r)))
      (Submodule.subset_span ⟨⟨r, rfl⟩, rfl⟩)

theorem linkageClassOf_target (r : R) :
    N.linkageClassOf (N.target r) = N.linkageClassOf (N.source r) := by
  apply Quotient.sound
  exact Relation.EqvGen.symm _ _ (.rel _ _ ⟨r, rfl, rfl⟩)

theorem linkageIncidence_support (l : N.LinkageClass) (v : linkageIncidence N l)
    (c : C) (hc : N.linkageClassOf c ≠ l) : v.val c = 0 := by
  rcases v with ⟨v, hv⟩
  change v c = 0
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, rfl⟩ := hz
    have hs : c ≠ N.source r.val := fun h => hc (h ▸ r.property)
    have ht : c ≠ N.target r.val := fun h =>
      hc (h ▸ (linkageClassOf_target N r.val).trans r.property)
    simp [ReactionNetwork.incidenceColumn, Ne.symm hs, Ne.symm ht]
  | zero => rfl
  | add x y hx hy ex ey => change x c + y c = 0; rw [ex, ey, add_zero]
  | smul a x hx ex => change a * x c = 0; rw [ex, mul_zero]

theorem incidenceSumMap_injective : Function.Injective (subspaceSumMap (linkageIncidence N)) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext l
  apply Subtype.ext
  funext c
  by_cases hc : N.linkageClassOf c = l
  · have h := congrFun hv c
    simp only [subspaceSumMap_apply, Finset.sum_apply, Pi.zero_apply] at h
    rw [Finset.sum_eq_single l] at h
    · exact h
    · intro j _ hj
      exact linkageIncidence_support N j (v j) c (hc ▸ Ne.symm hj)
    · simp
  · exact linkageIncidence_support N l (v l) c hc

/-- The actual network stoichiometric sum map. -/
def stoichSumMap : (∀ l, N.linkageStoichSubspace l) →ₗ[ℝ] (S → ℝ) := by
  classical
  exact subspaceSumMap N.linkageStoichSubspace

theorem stoichSumMap_injective
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency) :
    Function.Injective (stoichSumMap N) := by
  classical
  have h := subspaceSumMap_injective_of_kernel_additive N.complexMap
    (linkageIncidence N) (incidenceSumMap_injective N)
  have hd' : (∑ l, Module.finrank ℝ ↥(LinearMap.ker N.complexMap ⊓ linkageIncidence N l)) =
      Module.finrank ℝ ↥(LinearMap.ker N.complexMap ⊓ ⨆ l, linkageIncidence N l) := by
    rw [iSup_linkageIncidence N]
    simpa only [← linkageDeficiency_eq, ReactionNetwork.deficiency] using hd
  have heq : (fun l => (linkageIncidence N l).map N.complexMap) = N.linkageStoichSubspace :=
    funext (linkageIncidence_map N)
  exact (congrArg (fun W : N.LinkageClass → Submodule ℝ (S → ℝ) =>
    Function.Injective (subspaceSumMap W)) heq).mp (h hd')

/-- Deficiency additivity identifies the global subspace with the finite direct product. -/
def stoichDirectSumEquiv
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency) :
    (∀ l, N.linkageStoichSubspace l) ≃ₗ[ℝ] N.stoichSubspace := by
  classical
  exact (subspaceSumEquiv N.linkageStoichSubspace (stoichSumMap_injective N hd)).trans
    (LinearEquiv.ofEq _ _ (iSup_linkageStoichSubspace N))

/-- Every global stoichiometric vector has a unique sum of linkage-class vectors. -/
theorem stoich_directSum_decomposition
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency)
    (v : N.stoichSubspace) : ∃! w : ∀ l, N.linkageStoichSubspace l,
      stoichSumMap N w = (v : S → ℝ) := by
  let e := stoichDirectSumEquiv N hd
  have he : stoichSumMap N (e.symm v) = (v : S → ℝ) :=
    congrArg Subtype.val (e.apply_symm_apply v)
  exact ⟨e.symm v, he, fun w hw => stoichSumMap_injective N hd (hw.trans he.symm)⟩

/-- A single species potential agreeing with each class on its stoichiometric subspace. -/
theorem exists_glued_species_vector
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency)
    (uL : N.LinkageClass → S → ℝ) :
    ∃ u : S → ℝ, ∀ l (v : N.linkageStoichSubspace l), pair u v = pair (uL l) v := by
  obtain ⟨f, hf⟩ := exists_glued_functional N.linkageStoichSubspace
    (stoichSumMap_injective N hd) (fun l => (pairLinear (uL l)).domRestrict _)
  obtain ⟨u, hu⟩ := exists_pair_representative f
  exact ⟨u, fun l v => (hu v).trans (hf l v)⟩

/-- Logarithm of the complex monomial at an exponential species vector. -/
def complexPotential (u : S → ℝ) (c : C) : ℝ :=
  ∑ i, u i * (N.complexVec c i : ℝ)

theorem complexPotential_reaction (u : S → ℝ) (r : R) :
    complexPotential N u (N.target r) - complexPotential N u (N.source r) =
      pair u (N.rxnVec r) := by
  simp [complexPotential, pair, ReactionNetwork.rxnVec, mul_sub, Finset.sum_sub_distrib]

theorem monomial_exp (u : S → ℝ) (c : C) :
    monomial (N.complexVec c) (fun i => Real.exp (u i)) =
      Real.exp (complexPotential N u c) := by
  simp only [monomial, complexPotential, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, Real.exp_nat_mul]

/-- Agreement on reaction directions makes the complex potentials differ by class constants. -/
theorem exists_class_offsets (u : S → ℝ) (uL : N.LinkageClass → S → ℝ)
    (hu : ∀ l (v : N.linkageStoichSubspace l), pair u v = pair (uL l) v) :
    ∃ a : N.LinkageClass → ℝ, ∀ c,
      complexPotential N u c =
        a (N.linkageClassOf c) + complexPotential N (uL (N.linkageClassOf c)) c := by
  let d := fun c => complexPotential N u c -
    complexPotential N (uL (N.linkageClassOf c)) c
  have hedge : ∀ a b, N.HasEdge a b → d a = d b := by
    rintro a b ⟨r, rfl, rfl⟩
    have h := hu (N.linkageClassOf (N.source r))
      ⟨N.rxnVec r, Submodule.subset_span ⟨⟨r, rfl⟩, rfl⟩⟩
    change pair u (N.rxnVec r) = pair (uL (N.linkageClassOf (N.source r))) (N.rxnVec r) at h
    rw [← complexPotential_reaction, ← complexPotential_reaction] at h
    dsimp [d]
    rw [linkageClassOf_target]
    linarith
  have heq : ∀ a b, Relation.EqvGen N.HasEdge a b → d a = d b := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hedge a b hab
    | refl => rfl
    | symm a b _ h => exact h.symm
    | trans a b c _ _ h₁ h₂ => exact h₁.trans h₂
  refine ⟨Quotient.lift d heq, fun c => ?_⟩
  change complexPotential N u c = d c + _
  dsimp [d]
  ring

/-- The annihilator criterion is a genuine monomial realization criterion,
with one positive scalar per linkage class. -/
theorem exists_species_realization (z : C → ℝ) (hz : IsPos z)
    (hann : ∀ v ∈ (LinearMap.ker N.complexMap ⊓ LinearMap.range N.incidenceMap :
      Submodule ℝ (C → ℝ)), pair (fun c => Real.log (z c)) v = 0) :
    ∃ (u : S → ℝ) (a : N.LinkageClass → ℝ),
      (∀ l, 0 < a l) ∧ ∀ c,
        monomial (N.complexVec c) (fun i => Real.exp (u i)) = a (N.linkageClassOf c) * z c := by
  let I := LinearMap.range N.incidenceMap
  let Y := N.complexMap.domRestrict I
  let f := (pairLinear (fun c => Real.log (z c))).domRestrict I
  have hf : LinearMap.ker Y ≤ LinearMap.ker f := by
    intro v hv
    exact hann v ⟨hv, v.property⟩
  obtain ⟨g, hg⟩ := exists_factor_functional Y f hf
  obtain ⟨u, hu⟩ := exists_pair_representative g
  have hpair (v : I) : pair u (N.complexMap v) = pair (fun c => Real.log (z c)) v :=
    (hu _).trans (hg v)
  let d := fun c => Real.log (z c) - complexPotential N u c
  have hedge : ∀ a b, N.HasEdge a b → d a = d b := by
    rintro a b ⟨r, rfl, rfl⟩
    have h := hpair ⟨N.incidenceColumn r, ⟨Pi.single r 1, N.incidenceMap_single r⟩⟩
    change pair u (N.complexMap (N.incidenceColumn r)) =
      pair (fun c => Real.log (z c)) (N.incidenceColumn r) at h
    rw [N.complexMap_incidenceColumn, ← complexPotential_reaction] at h
    have hr : pair (fun c => Real.log (z c)) (N.incidenceColumn r) =
        Real.log (z (N.target r)) - Real.log (z (N.source r)) := by
      simp [pair, ReactionNetwork.incidenceColumn, Pi.single_apply, mul_ite,
        mul_sub, Finset.sum_sub_distrib]
    rw [hr] at h
    dsimp [d]
    linarith
  have heq : ∀ a b, Relation.EqvGen N.HasEdge a b → d a = d b := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hedge a b hab
    | refl => rfl
    | symm a b _ h => exact h.symm
    | trans a b c _ _ h₁ h₂ => exact h₁.trans h₂
  let b : N.LinkageClass → ℝ := Quotient.lift d heq
  refine ⟨u, fun l => Real.exp (-b l), fun l => Real.exp_pos _, fun c => ?_⟩
  have hc : complexPotential N u c = -b (N.linkageClassOf c) + Real.log (z c) := by
    change complexPotential N u c = -d c + Real.log (z c)
    dsimp [d]
    ring
  rw [monomial_exp, hc, Real.exp_add, Real.exp_log (hz c)]

/-- The contribution of a linkage class to the species vector field. -/
def linkageMassAction (k : Rates R) (l : N.LinkageClass) (x : S → ℝ) : S → ℝ :=
  ∑ r : N.ClassReaction l,
    (k r.val * monomial (N.complexVec (N.source r.val)) x) • N.rxnVec r.val

theorem linkageMassAction_mem (k : Rates R) (l : N.LinkageClass) (x : S → ℝ) :
    linkageMassAction N k l x ∈ N.linkageStoichSubspace l := by
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

theorem sum_linkageMassAction (k : Rates R) (x : S → ℝ) :
    (∑ l : N.LinkageClass, linkageMassAction N k l x) = N.massActionVF k x := by
  rw [ReactionNetwork.massActionVF_eq_sum]
  exact Fintype.sum_fiberwise (fun r => N.linkageClassOf (N.source r))
    (fun r => (k r * monomial (N.complexVec (N.source r)) x) • N.rxnVec r)

theorem equilibrium_iff_linkage_equilibria
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency)
    (k : Rates R) (x : S → ℝ) :
    N.massActionVF k x = 0 ↔ ∀ l, linkageMassAction N k l x = 0 := by
  constructor
  · intro hx
    let v : ∀ l, N.linkageStoichSubspace l :=
      fun l => ⟨linkageMassAction N k l x, linkageMassAction_mem N k l x⟩
    have hsum : stoichSumMap N v = stoichSumMap N 0 := by
      rw [map_zero]
      unfold stoichSumMap
      rw [subspaceSumMap_apply]
      change (∑ l, linkageMassAction N k l x) = 0
      rwa [sum_linkageMassAction]
    have hv := stoichSumMap_injective N hd hsum
    intro l
    exact congrArg Subtype.val (congrFun hv l)
  · intro hx
    rw [← sum_linkageMassAction N k x]
    simp [hx]

/-- Local realizable equilibrium rays glue to a single positive equilibrium. -/
theorem exists_posEquilibrium_of_linkageEquilibria
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency)
    (k : Rates R)
    (hlocal : ∀ l, ∃ u : S → ℝ,
      linkageMassAction N k l (fun i => Real.exp (u i)) = 0) :
    ∃ u : S → ℝ, N.IsPosEquilibrium k (fun i => Real.exp (u i)) ∧
      ∀ l, linkageMassAction N k l (fun i => Real.exp (u i)) = 0 := by
  choose uL hL using hlocal
  obtain ⟨u, hu⟩ := exists_glued_species_vector N hd uL
  obtain ⟨a, ha⟩ := exists_class_offsets N u uL hu
  have hmono (c : C) : monomial (N.complexVec c) (fun i => Real.exp (u i)) =
      Real.exp (a (N.linkageClassOf c)) *
        monomial (N.complexVec c) (fun i => Real.exp (uL (N.linkageClassOf c) i)) := by
    rw [monomial_exp, ha, Real.exp_add, monomial_exp]
  have hclass (l : N.LinkageClass) :
      linkageMassAction N k l (fun i => Real.exp (u i)) = 0 := by
    calc
      _ = Real.exp (a l) • linkageMassAction N k l (fun i => Real.exp (uL l i)) := by
        unfold linkageMassAction
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [hmono, r.property, smul_smul]
        congr 1
        ring
      _ = 0 := by rw [hL, smul_zero]
  exact ⟨u, ⟨fun i => Real.exp_pos _,
    (equilibrium_iff_linkage_equilibria N hd k _).mpr hclass⟩, hclass⟩

/-- The annihilator of the stoichiometric subspace, in the standard coordinate pairing. -/
def stoichOrthogonal : Submodule ℝ (S → ℝ) :=
  ⨅ v : N.stoichSubspace, LinearMap.ker (pairLinear (v : S → ℝ))

theorem mem_stoichOrthogonal_iff (u : S → ℝ) :
    u ∈ stoichOrthogonal N ↔ ∀ v ∈ N.stoichSubspace, pair u v = 0 := by
  simp only [stoichOrthogonal, Submodule.mem_iInf, LinearMap.mem_ker, pairLinear_apply]
  constructor
  · intro h v hv
    simpa only [pair, mul_comm] using h ⟨v, hv⟩
  · intro h v
    simpa only [pair, mul_comm] using h v v.property

theorem log_monomial (x : S → ℝ) (hx : IsPos x) (c : C) :
    Real.log (monomial (N.complexVec c) x) = complexPotential N (fun i => Real.log (x i)) c := by
  rw [monomial, Real.log_prod (fun i _ => pow_ne_zero _ (hx i).ne')]
  simp [complexPotential, Real.log_pow, mul_comm]

/-- Classwise proportional monomials force the logarithmic difference into S-perp. -/
theorem log_sub_mem_stoichOrthogonal_of_rays (x y : S → ℝ)
    (hx : IsPos x) (hy : IsPos y)
    (hray : ∀ l : N.LinkageClass, ∃ a : ℝ, 0 < a ∧ ∀ c,
      N.linkageClassOf c = l →
        monomial (N.complexVec c) x = a * monomial (N.complexVec c) y) :
    (fun i => Real.log (x i) - Real.log (y i)) ∈ stoichOrthogonal N := by
  rw [mem_stoichOrthogonal_iff]
  suffices h : N.stoichSubspace ≤ LinearMap.ker
      (pairLinear (fun i => Real.log (x i) - Real.log (y i))) by
    exact fun v hv => h hv
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  obtain ⟨a, ha, hm⟩ := hray (N.linkageClassOf (N.source r))
  have hs := congrArg Real.log (hm (N.source r) rfl)
  have ht := congrArg Real.log (hm (N.target r) (linkageClassOf_target N r))
  have hypos (c : C) : 0 < monomial (N.complexVec c) y :=
    Finset.prod_pos fun i _ => pow_pos (hy i) _
  rw [Real.log_mul ha.ne' (hypos _).ne', log_monomial N x hx, log_monomial N y hy] at hs ht
  change pair (fun i => Real.log (x i) - Real.log (y i)) (N.rxnVec r) = 0
  have hp : pair (fun i => Real.log (x i) - Real.log (y i)) (N.rxnVec r) =
      pair (fun i => Real.log (x i)) (N.rxnVec r) -
        pair (fun i => Real.log (y i)) (N.rxnVec r) := by
    simp [pair, sub_mul, Finset.sum_sub_distrib]
  rw [hp, ← complexPotential_reaction, ← complexPotential_reaction]
  linarith

/-- The uniqueness conclusion is transported from the local ray problems. -/
theorem log_sub_mem_stoichOrthogonal_of_local_uniqueness
    (hd : (∑ l : N.LinkageClass, N.linkageDeficiency l) = N.deficiency)
    (k : Rates R)
    (hunique : ∀ l (x y : S → ℝ), IsPos x → IsPos y →
      linkageMassAction N k l x = 0 → linkageMassAction N k l y = 0 →
      ∃ a : ℝ, 0 < a ∧ ∀ c, N.linkageClassOf c = l →
        monomial (N.complexVec c) x = a * monomial (N.complexVec c) y)
    {x y : S → ℝ} (hx : N.IsPosEquilibrium k x) (hy : N.IsPosEquilibrium k y) :
    (fun i => Real.log (x i) - Real.log (y i)) ∈ stoichOrthogonal N := by
  exact log_sub_mem_stoichOrthogonal_of_rays N x y hx.1 hy.1 fun l =>
    hunique l x y hx.1 hy.1
      ((equilibrium_iff_linkage_equilibria N hd k x).mp hx.2 l)
      ((equilibrium_iff_linkage_equilibria N hd k y).mp hy.2 l)

end Network
end Papers.DeficiencyTheory.D1T
