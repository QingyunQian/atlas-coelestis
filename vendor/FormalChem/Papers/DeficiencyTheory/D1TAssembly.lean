import Papers.DeficiencyTheory.D1TSingleLinkage
import Papers.DeficiencyTheory.DZTAssembly

namespace Papers.DeficiencyTheory.D1TAssembly

open ChemPaperLib.Kinetics
open DZTAssembly
open scoped BigOperators Classical

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
  (k : Rates R)

private abbrev ClassVertex (l : N.LinkageClass) := {i : C // N.linkageClassOf i = l}

private def classWeight (l : N.LinkageClass) (i j : ClassVertex N l) : ℝ :=
  DirectedLaplacian.networkWeight N k i.val j.val

private def extendClass (l : N.LinkageClass) : (ClassVertex N l → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun z i := if hi : N.linkageClassOf i = l then z ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : N.linkageClassOf i = l <;> simp [hi]
  map_smul' r x := by
    funext i
    by_cases hi : N.linkageClassOf i = l <;> simp [hi]

@[simp] private theorem extendClass_apply (l : N.LinkageClass) (z : ClassVertex N l → ℝ)
    (i : ClassVertex N l) : extendClass N l z i.val = z i := by
  simp [extendClass, i.property]

private theorem extendClass_zero (l : N.LinkageClass) (z : ClassVertex N l → ℝ)
    {i : C} (hi : N.linkageClassOf i ≠ l) : extendClass N l z i = 0 := by
  simp [extendClass, hi]

private theorem extendClass_injective (l : N.LinkageClass) :
    Function.Injective (extendClass N l) := by
  intro x y h
  funext i
  simpa only [extendClass_apply] using congrFun h i.val

private theorem restrict_laplacian (l : N.LinkageClass) (z : C → ℝ) :
    (fun j : ClassVertex N l => N.laplacian k z j.val) =
      D1T.lap (classWeight N k l) (fun i => z i.val) := by
  funext j
  rw [DirectedLaplacian.network_laplacian_eq, DirectedLaplacian.L_apply]
  let f : C → ℝ := fun i =>
    DirectedLaplacian.networkWeight N k i j.val * z i -
      DirectedLaplacian.networkWeight N k j.val i * z j.val
  change (∑ i, f i) = ∑ i : ClassVertex N l, f i.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => N.linkageClassOf i = l) f]
  have hz : (∑ i : {i : C // N.linkageClassOf i ≠ l}, f i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : N.linkageClassOf i.val ≠ N.linkageClassOf j.val :=
      fun h => i.property (h.trans j.property)
    simp [f, networkWeight_eq_zero_of_class_ne N k hi,
      networkWeight_eq_zero_of_class_ne N k (Ne.symm hi)]
  rw [hz, add_zero]

private theorem laplacian_extend_sum (l : N.LinkageClass) (z : ClassVertex N l → ℝ) :
    N.laplacian k (extendClass N l z) = ∑ r : N.ClassReaction l,
      (k r.val * z ⟨N.source r.val, r.property⟩) • N.incidenceColumn r.val := by
  let f : R → C → ℝ := fun r =>
    (k r * extendClass N l z (N.source r)) • N.incidenceColumn r
  change (∑ r, f r) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => N.linkageClassOf (N.source r) = l) f]
  have hzero : (∑ r : {r : R // N.linkageClassOf (N.source r) ≠ l}, f r.val) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    simp [f, extendClass_zero N l z r.property]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun r _ => by
    dsimp only [f]
    rw [extendClass_apply N l z ⟨N.source r.val, r.property⟩]

private theorem laplacian_extend_mem (l : N.LinkageClass) (z : ClassVertex N l → ℝ) :
    N.laplacian k (extendClass N l z) ∈ D1T.linkageIncidence N l := by
  rw [laplacian_extend_sum]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

private theorem laplacian_extend (l : N.LinkageClass) (z : ClassVertex N l → ℝ) :
    N.laplacian k (extendClass N l z) =
      extendClass N l (D1T.lap (classWeight N k l) z) := by
  funext i
  by_cases hi : N.linkageClassOf i = l
  · have h := congrFun (restrict_laplacian N k l (extendClass N l z)) ⟨i, hi⟩
    change N.laplacian k (extendClass N l z) i =
      D1T.lap (classWeight N k l) (fun j => extendClass N l z j.val) ⟨i, hi⟩ at h
    simp only [extendClass_apply] at h
    rw [h, extendClass_apply N l _ ⟨i, hi⟩]
  · rw [extendClass_zero N l _ hi]
    exact D1T.linkageIncidence_support N l ⟨_, laplacian_extend_mem N k l z⟩ i hi

private def classDefect (l : N.LinkageClass) : Submodule ℝ (ClassVertex N l → ℝ) :=
  (LinearMap.ker N.complexMap ⊓ D1T.linkageIncidence N l).comap (extendClass N l)

private theorem classDefect_le_range (hk : PosRates k) (hN : DeficiencyOneHypotheses N)
    (l : N.LinkageClass) :
    classDefect N l ≤ LinearMap.range (D1T.lap (classWeight N k l)) := by
  intro z hz
  have hinc : D1T.linkageIncidence N l ≤ LinearMap.range N.incidenceMap := by
    rw [← D1T.iSup_linkageIncidence]
    exact le_iSup (D1T.linkageIncidence N) l
  have h : extendClass N l z ∈ LinearMap.range (N.laplacian k) := by
    rw [DirectedLaplacian.range_eq_of_one_terminal_per_linkage N hk hN.2.2]
    exact hinc ((Submodule.mem_comap.mp hz).2)
  obtain ⟨v, hv⟩ := h
  refine ⟨fun i => v i.val, ?_⟩
  rw [← restrict_laplacian, hv]
  funext i
  exact extendClass_apply N l z i

private theorem classDefect_finrank_le_one (hN : DeficiencyOneHypotheses N)
    (l : N.LinkageClass) : Module.finrank ℝ (classDefect N l) ≤ 1 := by
  let f := (extendClass N l).restrict
    (p := classDefect N l) (q := LinearMap.ker N.complexMap ⊓ D1T.linkageIncidence N l)
    (fun _ hz => hz)
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (extendClass_injective N l (congrArg Subtype.val he))
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans
    (D1T.linkageDeficiency_eq N l ▸ hN.1 l)

private theorem class_connected (hk : PosRates k) (l : N.LinkageClass) :
    D1T.CutConnected (classWeight N k l) := by
  intro U hU hUc
  obtain ⟨i, hi⟩ := hU
  obtain ⟨j, hj⟩ := hUc
  by_contra hcross
  let p (a : C) : Prop := ∃ ha : N.linkageClassOf a = l, (⟨a, ha⟩ : ClassVertex N l) ∈ U
  have hp (r : R) : p (N.source r) = p (N.target r) := by
    have he := D1T.linkageClassOf_target N r
    apply propext
    by_cases hs : N.linkageClassOf (N.source r) = l
    · have ht := he.trans hs
      let a : ClassVertex N l := ⟨N.source r, hs⟩
      let b : ClassVertex N l := ⟨N.target r, ht⟩
      have hw : 0 < classWeight N k l a b :=
        (DirectedLaplacian.networkWeight_pos_iff N hk _ _).mpr ⟨r, rfl, rfl⟩
      constructor
      · rintro ⟨_, ha⟩
        exact ⟨ht, by
          by_contra hb
          exact hcross ⟨a, b, hw, Or.inl ⟨ha, hb⟩⟩⟩
      · rintro ⟨_, hb⟩
        exact ⟨hs, by
          by_contra ha
          exact hcross ⟨a, b, hw, Or.inr ⟨ha, hb⟩⟩⟩
    · constructor
      · rintro ⟨ha, _⟩
        exact (hs ha).elim
      · rintro ⟨hb, _⟩
        exact (hs (he.symm.trans hb)).elim
  have he := eq_of_linkageClassOf_eq N p hp (i.property.trans j.property.symm)
  obtain ⟨_, hj'⟩ := he ▸ (show p i.val from ⟨i.property, hi⟩)
  exact hj hj'

private theorem class_rayProblem (hk : PosRates k) (hN : DeficiencyOneHypotheses N)
    (l : N.LinkageClass) :
    ∃ Q : D1T.RayProblem (ClassVertex N l),
      Q.w = classWeight N k l ∧ Q.defect = classDefect N l ∧
        (N.IsWeaklyReversible → ∀ i, 0 < Q.k i) := by
  obtain ⟨K, ⟨hK, a, ha, hKa⟩, huniq⟩ := hN.2.2 l
  obtain ⟨b, hb⟩ := DirectedLaplacian.network_terminal_basis N hk
  let T : DirectedLaplacian.TerminalSCC N := ⟨K, hK⟩
  let q : ClassVertex N l → ℝ := fun i => (b T : C → ℝ) i.val
  have hq (i : ClassVertex N l) : 0 ≤ q i := by
    by_cases hi : N.strongClassOf i.val = K
    · exact ((hb T).1 i.val hi).le
    · exact ((hb T).2 i.val hi).symm.le
  have hm : 0 < ∑ i, q i := by
    rw [Finset.sum_pos_iff_of_nonneg (fun i _ => hq i)]
    exact ⟨⟨a, ha⟩, Finset.mem_univ _, (hb T).1 a hKa⟩
  let m : ℝ := ∑ i, q i
  have hqker : D1T.lap (classWeight N k l) q = 0 := by
    rw [← restrict_laplacian, LinearMap.mem_ker.mp (b T).property]
    rfl
  let Q : D1T.RayProblem (ClassVertex N l) :=
    { w := classWeight N k l
      weights := fun i j => DirectedLaplacian.networkWeight_nonneg N hk i.val j.val
      connected := class_connected N k hk l
      k := m⁻¹ • q
      k_nonneg := fun i => mul_nonneg (inv_nonneg.mpr hm.le) (hq i)
      sum_k := by
        change (∑ i, m⁻¹ * q i) = 1
        rw [← Finset.mul_sum, inv_mul_cancel₀ hm.ne']
      Ak := by rw [map_smul, hqker, smul_zero]
      kernelLine := by
        intro z hz
        let v : LinearMap.ker (N.laplacian k) :=
          ⟨extendClass N l z, by rw [LinearMap.mem_ker, laplacian_extend, hz, map_zero]⟩
        refine ⟨b.repr v T * m, ?_⟩
        have hsum (i : ClassVertex N l) :
            (∑ J, b.repr v J * (b J : C → ℝ) i.val) = z i := by
          have h := congrArg (fun u : LinearMap.ker (N.laplacian k) => (u : C → ℝ) i.val)
            (b.sum_repr v)
          simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul, v, extendClass_apply] using h
        have hcoord (i : ClassVertex N l) : z i = b.repr v T * q i := by
          rw [← hsum i]
          apply Finset.sum_eq_single_of_mem T (Finset.mem_univ T)
          intro J _ hJ
          have hclass : N.strongClassOf i.val ≠ J.val := by
            intro h
            exact hJ (Subtype.ext (huniq J.val ⟨J.property, i.val, i.property, h⟩))
          rw [(hb J).2 i.val hclass, mul_zero]
        funext i
        change z i = (b.repr v T * m) * (m⁻¹ * q i)
        rw [hcoord, mul_assoc, ← mul_assoc m, mul_inv_cancel₀ hm.ne', one_mul]
      defect := classDefect N l
      defect_le_range := classDefect_le_range N k hk hN l
      deficiency_le_one := classDefect_finrank_le_one N hN l }
  refine ⟨Q, rfl, rfl, fun hw i => ?_⟩
  have he (r : R) : N.strongClassOf (N.source r) = N.strongClassOf (N.target r) :=
    Quotient.sound (show N.Reaches _ _ ∧ N.Reaches _ _ from
      ⟨.single ⟨r, rfl, rfl⟩, hw r⟩)
  have hi := eq_of_linkageClassOf_eq N N.strongClassOf he (i.property.trans ha.symm)
  exact mul_pos (inv_pos.mpr hm) ((hb T).1 i.val (hi.trans hKa))

private def classMonomials (l : N.LinkageClass) (x : S → ℝ) : ClassVertex N l → ℝ :=
  fun i => monomial (N.complexVec i.val) x

private theorem linkageMassAction_eq (l : N.LinkageClass) (x : S → ℝ) :
    D1T.linkageMassAction N k l x =
      N.complexMap (extendClass N l (D1T.lap (classWeight N k l) (classMonomials N l x))) := by
  rw [← laplacian_extend, laplacian_extend_sum]
  simp [D1T.linkageMassAction, classMonomials]

private theorem pair_extendClass (l : N.LinkageClass) (u : C → ℝ) (z : ClassVertex N l → ℝ) :
    D1T.pair u (extendClass N l z) = D1T.pair (fun i => u i.val) z := by
  let f (i : C) := u i * extendClass N l z i
  change (∑ i, f i) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => N.linkageClassOf i = l) f]
  have hz : (∑ i : {i : C // N.linkageClassOf i ≠ l}, f i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [f, extendClass_zero N l z i.property]
  simp [hz, f, D1T.pair]

private theorem pair_complexPotential (u : S → ℝ) (z : C → ℝ) :
    D1T.pair (D1T.complexPotential N u) z = D1T.pair u (N.complexMap z) := by
  change (∑ j, (∑ i, u i * (N.complexVec j i : ℝ)) * z j) =
    ∑ i, u i * (∑ j, z j • (fun s => (N.complexVec j s : ℝ))) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem classMonomials_mass_pos (l : N.LinkageClass) (x : S → ℝ) (hx : IsPos x) :
    0 < ∑ i, classMonomials N l x i := by
  have hpos (i : ClassVertex N l) : 0 < classMonomials N l x i :=
    DZTNoPosEq.monomial_pos hx _
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => (hpos i).le)]
  exact ⟨⟨l.out, Quotient.out_eq l⟩, Finset.mem_univ _, hpos _⟩

private theorem normalized_monomials_realizable (l : N.LinkageClass)
    (Q : D1T.RayProblem (ClassVertex N l))
    (hw : Q.w = classWeight N k l) (hd : Q.defect = classDefect N l)
    (x : S → ℝ) (hx : IsPos x) (he : D1T.linkageMassAction N k l x = 0) :
    Q.Realizable ((∑ i, classMonomials N l x i)⁻¹ • classMonomials N l x) := by
  let z := classMonomials N l x
  let m := ∑ i, z i
  have hm : 0 < m := classMonomials_mass_pos N l x hx
  have hz (i : ClassVertex N l) : 0 < z i := DZTNoPosEq.monomial_pos hx _
  refine ⟨fun i => mul_pos (inv_pos.mpr hm) (hz i), ?_, ?_, ?_⟩
  · change (∑ i, m⁻¹ * z i) = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ hm.ne']
  · change D1T.lap Q.w (m⁻¹ • z) ∈ Q.defect
    have hl : D1T.lap Q.w z ∈ Q.defect := by
      rw [hw, hd, classDefect, Submodule.mem_comap]
      refine ⟨?_, ?_⟩
      · change N.complexMap (extendClass N l
          (D1T.lap (classWeight N k l) (classMonomials N l x))) = 0
        rw [← linkageMassAction_eq]
        exact he
      · rw [← laplacian_extend]
        exact laplacian_extend_mem N k l z
    rw [map_smul]
    exact Q.defect.smul_mem _ hl
  · intro v hv
    obtain ⟨p, hp⟩ := Q.defect_le_range hv
    have hsum : ∑ i, v i = 0 := hp ▸ D1T.sum_lap Q.w p
    have hvker : N.complexMap (extendClass N l v) = 0 := by
      rw [hd] at hv
      exact (Submodule.mem_comap.mp hv).1
    change D1T.pair (fun i => Real.log (m⁻¹ * z i)) v = 0
    have hshift :
        D1T.pair (fun i => Real.log (m⁻¹ * z i)) v =
          D1T.pair (fun i => Real.log (z i)) v := by
      simp only [D1T.pair, Real.log_mul (inv_pos.mpr hm).ne' (hz _).ne', add_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_add]
    rw [hshift]
    simp only [z, classMonomials, D1T.log_monomial N x hx]
    rw [← pair_extendClass, pair_complexPotential, hvker]
    simp [D1T.pair]

private theorem local_equilibria_same_ray (hk : PosRates k) (hN : DeficiencyOneHypotheses N)
    (l : N.LinkageClass) (x y : S → ℝ) (hx : IsPos x) (hy : IsPos y)
    (hex : D1T.linkageMassAction N k l x = 0) (hey : D1T.linkageMassAction N k l y = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, N.linkageClassOf i = l →
      monomial (N.complexVec i) x = a * monomial (N.complexVec i) y := by
  let : Nonempty (ClassVertex N l) := ⟨⟨l.out, Quotient.out_eq l⟩⟩
  obtain ⟨Q, hw, hd, _⟩ := class_rayProblem N k hk hN l
  have h := Q.atMostOne_realizable_ray
    (normalized_monomials_realizable N k l Q hw hd x hx hex)
    (normalized_monomials_realizable N k l Q hw hd y hy hey)
  let mx := ∑ i, classMonomials N l x i
  let my := ∑ i, classMonomials N l y i
  have hmx : 0 < mx := classMonomials_mass_pos N l x hx
  have hmy : 0 < my := classMonomials_mass_pos N l y hy
  refine ⟨mx / my, div_pos hmx hmy, fun i hi => ?_⟩
  have he := congrFun h (⟨i, hi⟩ : ClassVertex N l)
  change mx⁻¹ * monomial (N.complexVec i) x = my⁻¹ * monomial (N.complexVec i) y at he
  calc
    _ = mx * (mx⁻¹ * monomial (N.complexVec i) x) := by
      rw [← mul_assoc, mul_inv_cancel₀ hmx.ne', one_mul]
    _ = _ := by rw [he, ← mul_assoc, div_eq_mul_inv]

private theorem realize_class_ray (l : N.LinkageClass)
    (z : ClassVertex N l → ℝ) (hz : ∀ i, 0 < z i)
    (hann : ∀ v ∈ classDefect N l, D1T.pair (fun i => Real.log (z i)) v = 0) :
    ∃ (u : S → ℝ) (a : ℝ), 0 < a ∧ ∀ i : ClassVertex N l,
      monomial (N.complexVec i.val) (fun s => Real.exp (u s)) = a * z i := by
  let logZ (i : C) := Real.log (extendClass N l z i)
  have hlogZ (i : ClassVertex N l) : logZ i.val = Real.log (z i) := by
    simp [logZ]
  let I := D1T.linkageIncidence N l
  let Y := N.complexMap.domRestrict I
  let f := (D1T.pairLinear logZ).domRestrict I
  have hf : LinearMap.ker Y ≤ LinearMap.ker f := by
    intro v hv
    let vL (i : ClassVertex N l) := v.val i.val
    have he : extendClass N l vL = v.val := by
      funext i
      by_cases hi : N.linkageClassOf i = l
      · exact extendClass_apply N l vL ⟨i, hi⟩
      · rw [extendClass_zero N l vL hi, D1T.linkageIncidence_support N l v i hi]
    have hd : vL ∈ classDefect N l := by
      rw [classDefect, Submodule.mem_comap, he]
      exact ⟨hv, v.property⟩
    change D1T.pair logZ v.val = 0
    rw [← he, pair_extendClass]
    simpa only [hlogZ] using hann vL hd
  obtain ⟨g, hg⟩ := D1T.exists_factor_functional Y f hf
  obtain ⟨u, hu⟩ := D1T.exists_pair_representative g
  let d (i : C) := if N.linkageClassOf i = l then D1T.complexPotential N u i - logZ i else 0
  have hedge (r : R) : d (N.source r) = d (N.target r) := by
    rw [show d (N.target r) =
      if N.linkageClassOf (N.source r) = l then
        D1T.complexPotential N u (N.target r) - logZ (N.target r) else 0 by
      dsimp only [d]
      rw [D1T.linkageClassOf_target]]
    by_cases hr : N.linkageClassOf (N.source r) = l
    · have hv : N.incidenceColumn r ∈ I := Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
      have hp := (hu (N.complexMap (N.incidenceColumn r))).trans (hg ⟨_, hv⟩)
      change D1T.pair u (N.complexMap (N.incidenceColumn r)) =
        D1T.pair logZ (N.incidenceColumn r) at hp
      have hcol : D1T.pair logZ (N.incidenceColumn r) =
          logZ (N.target r) - logZ (N.source r) := by
        simp [D1T.pair, ReactionNetwork.incidenceColumn, Pi.single_apply, mul_ite,
          mul_sub, Finset.sum_sub_distrib]
      rw [N.complexMap_incidenceColumn, ← D1T.complexPotential_reaction, hcol] at hp
      simp only [d, hr, ite_true]
      linarith
    · simp [d, hr]
  refine ⟨u, Real.exp (d l.out), Real.exp_pos _, fun i => ?_⟩
  have hi : N.linkageClassOf l.out = l := Quotient.out_eq l
  have he := eq_of_linkageClassOf_eq N d hedge (hi.trans i.property.symm)
  have hp : D1T.complexPotential N u i.val = d l.out + Real.log (z i) := by
    rw [he]
    simp [d, i.property, hlogZ i]
  rw [D1T.monomial_exp, hp, Real.exp_add, Real.exp_log (hz i)]

/-- A positive equilibrium yields exactly one in every positive compatibility class. -/
theorem d1t_existsUnique_of_exists_posEquilibrium
    (_hC : N.HasDistinctComplexes) (hN : DeficiencyOneHypotheses N) (hk : PosRates k)
    (hex : ∃ x₀, N.IsPosEquilibrium k x₀) (c : S → ℝ) (hc : IsPos c) :
    ∃! x, N.PosCompatClass c x ∧ N.IsPosEquilibrium k x := by
  obtain ⟨y, hy⟩ := hex
  obtain ⟨x, ⟨hx, hxc, hxo⟩, huniq⟩ := Birch.existsUnique_point N.stoichSubspace y c hy.1 hc
  refine ⟨x, ⟨⟨hx, hxc⟩, hx, ?_⟩, ?_⟩
  · apply (D1T.equilibrium_iff_linkage_equilibria N hN.2.1 k x).mpr
    intro l
    obtain ⟨a, _, ha⟩ := (logRatio_mem_perp_iff N x y hx hy.1).mp hxo l
    have he : classMonomials N l x = a • classMonomials N l y :=
      funext fun i => ha i.val i.property
    calc
      D1T.linkageMassAction N k l x = a • D1T.linkageMassAction N k l y := by
        rw [linkageMassAction_eq, linkageMassAction_eq, he, map_smul, map_smul, map_smul]
      _ = 0 := by
        rw [(D1T.equilibrium_iff_linkage_equilibria N hN.2.1 k y).mp hy.2 l, smul_zero]
  · rintro z ⟨hzc, hz⟩
    apply huniq z ⟨hzc.1, hzc.2, (logRatio_mem_perp_iff N z y hz.1 hy.1).mpr ?_⟩
    intro l
    exact local_equilibria_same_ray N k hk hN l z y hz.1 hy.1
      ((D1T.equilibrium_iff_linkage_equilibria N hN.2.1 k z).mp hz.2 l)
      ((D1T.equilibrium_iff_linkage_equilibria N hN.2.1 k y).mp hy.2 l)

/-- Weak reversibility supplies a positive equilibrium under the deficiency one hypotheses. -/
theorem d1t_weaklyReversible_existsUnique
    (hC : N.HasDistinctComplexes) (hN : DeficiencyOneHypotheses N)
    (hwr : N.IsWeaklyReversible) (hk : PosRates k) (c : S → ℝ) (hc : IsPos c) :
    ∃! x, N.PosCompatClass c x ∧ N.IsPosEquilibrium k x := by
  apply d1t_existsUnique_of_exists_posEquilibrium N k hC hN hk _ c hc
  have hlocal (l : N.LinkageClass) : ∃ u : S → ℝ,
      D1T.linkageMassAction N k l (fun i => Real.exp (u i)) = 0 := by
    let : Nonempty (ClassVertex N l) := ⟨⟨l.out, Quotient.out_eq l⟩⟩
    obtain ⟨Q, hw, hd, hpos⟩ := class_rayProblem N k hk hN l
    obtain ⟨z, hz, _⟩ := Q.existsUnique_realizable_ray_of_stronglyConnected (hpos hwr)
    obtain ⟨u, a, _, ha⟩ := realize_class_ray N l z hz.1 (hd ▸ hz.2.2.2)
    refine ⟨u, ?_⟩
    have hker : N.complexMap (extendClass N l (D1T.lap (classWeight N k l) z)) = 0 := by
      have h := hz.2.2.1
      rw [hw, hd] at h
      exact (Submodule.mem_comap.mp h).1
    rw [linkageMassAction_eq, show classMonomials N l (fun i => Real.exp (u i)) = a • z from
      funext ha, map_smul, map_smul, map_smul, hker, smul_zero]
  obtain ⟨u, hu, _⟩ := D1T.exists_posEquilibrium_of_linkageEquilibria N hN.2.1 k hlocal
  exact ⟨fun i => Real.exp (u i), hu⟩

end

end Papers.DeficiencyTheory.D1TAssembly
