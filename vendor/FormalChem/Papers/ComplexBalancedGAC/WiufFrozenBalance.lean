import Papers.ComplexBalancedGAC.PositiveEquilibria
import Papers.ComplexBalancedGAC.StoichiometricClass
import Papers.ComplexBalancedGAC.WiufClassCoercivity

namespace Papers.ComplexBalancedGAC.WiufFrozenBalance

open ChemPaperLib.Kinetics Set
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

variable {N} in
theorem closedClass_of_mem_closure {x₀ z : S → ℝ}
    (hz : z ∈ closure {u | N.PosCompatClass x₀ u}) : N.ClosedCompatClass x₀ z := by
  have hn : IsClosed {x : S → ℝ | ∀ i, 0 ≤ x i} := isClosed_Ici (a := 0)
  refine ⟨closure_minimal ?_ hn hz, closure_minimal ?_ (Core.affineClass_closed N x₀) hz⟩
  · exact fun _ hx i => (hx.1 i).le
  · exact fun _ hx => hx.2

private theorem monomial_zero_of_active {σ : Finset S} {z : S → ℝ}
    (hz : ∀ i, z i = 0 ↔ i ∈ σ) {a : C} (ha : N.projectedComplex σ a ≠ 0) :
    monomial (N.complexVec a) z = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  unfold monomial
  exact Finset.prod_eq_zero (Finset.mem_univ i.val) (by
    change N.complexVec a i.val ≠ 0 at hi
    rw [(hz _).2 i.property, zero_pow hi])

/-- Each reaction contributes a nonnegative velocity at a zero coordinate. -/
theorem reaction_term_nonneg_at_zero {k : Rates R} {z : S → ℝ}
    (hk : PosRates k) (hz : ∀ j, 0 ≤ z j) (r : R) (i : S) (hi : z i = 0) :
    0 ≤ k r * monomial (N.complexVec (N.source r)) z * N.rxnVec r i := by
  by_cases h : N.complexVec (N.source r) i = 0
  · exact mul_nonneg (mul_nonneg (hk r).le (Finset.prod_nonneg fun j _ => pow_nonneg (hz j) _))
      (by simp [ReactionNetwork.rxnVec, h])
  · have hm : monomial (N.complexVec (N.source r)) z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_pow h])
    simp [hm]

theorem siphon_of_stationary {k : Rates R} {σ : Finset S} {z : S → ℝ}
    (hk : PosRates k) (hz : ∀ i, 0 ≤ z i) (hzero : ∀ i, z i = 0 ↔ i ∈ σ)
    (he : N.massActionVF k z = 0) : N.IsSiphon σ := by
  rw [N.isSiphon_iff]
  intro r hs i hi
  let term (s : R) := k s * monomial (N.complexVec (N.source s)) z * N.rxnVec s i
  have hn (s : R) : 0 ≤ term s := reaction_term_nonneg_at_zero N hk hz s i ((hzero i).2 hi)
  have hsum : ∑ s, term s = 0 := by
    simpa only [term, N.massActionVF_apply, Pi.zero_apply] using congrFun he i
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hn s)).mp hsum r (Finset.mem_univ r)
  have hm : 0 < monomial (N.complexVec (N.source r)) z := by
    apply Finset.prod_pos
    intro j _
    by_cases hj : j ∈ σ
    · simp [hs j hj]
    · exact pow_pos (lt_of_le_of_ne (hz j) (fun h => hj ((hzero j).1 h.symm))) _
  have hv := (mul_eq_zero.mp ht).resolve_left (mul_pos (hk r) hm).ne'
  simpa [ReactionNetwork.rxnVec, hs i hi] using hv

local instance blindDecidable (σ : Finset S) : DecidablePred (N.IsSigmaBlind σ) :=
  Classical.decPred _

/-- Keep the blind reactions and their original stoichiometric vectors. -/
private def blindNetwork (σ : Finset S) : ReactionNetwork S C {r // N.IsSigmaBlind σ r} where
  complexVec := N.complexVec
  source r := N.source r.val
  target r := N.target r.val

private theorem blind_stoich (σ : Finset S) :
    (blindNetwork N σ).stoichSubspace = N.SblindSubspace σ := rfl

/-- Fill the missing coordinates by positive reference values. -/
private def fill (σ : Finset S) (c z : S → ℝ) : S → ℝ := fun i => if i ∈ σ then c i else z i

omit [Fintype S] in
private theorem fill_pos {σ : Finset S} {c z : S → ℝ} (hc : IsPos c)
    (hz : ∀ i, 0 ≤ z i) (hzero : ∀ i, z i = 0 ↔ i ∈ σ) : IsPos (fill σ c z) := by
  intro i
  by_cases hi : i ∈ σ
  · simpa [fill, hi] using hc i
  · simpa [fill, hi] using lt_of_le_of_ne (hz i) (fun h => hi ((hzero i).1 h.symm))

private theorem blind_of_source_zero {σ : Finset S} (hs : N.IsSiphon σ)
    (r : R) (hr : N.projectedComplex σ (N.source r) = 0) : N.IsSigmaBlind σ r :=
  ⟨hr, WiufClassCoercivity.projected_zero_of_reaches N σ hs
    (Relation.ReflTransGen.single ⟨r, rfl, rfl⟩) hr⟩

private theorem blind_of_target_zero {σ : Finset S} (hs : N.IsSiphon σ)
    (hw : N.IsWeaklyReversible) (r : R) (hr : N.projectedComplex σ (N.target r) = 0) :
    N.IsSigmaBlind σ r :=
  ⟨WiufClassCoercivity.projected_zero_of_reaches N σ hs (hw r) hr, hr⟩

private theorem blind_balance {k : Rates R} {c : S → ℝ} {σ : Finset S}
    (hs : N.IsSiphon σ) (hw : N.IsWeaklyReversible) (hc : N.IsComplexBalanced k c) :
    (blindNetwork N σ).IsComplexBalanced (fun r => k r.val) c := by
  classical
  let M := blindNetwork N σ
  refine ⟨hc.1, funext fun a => ?_⟩
  rw [Core.laplacian_apply]
  by_cases ha : N.projectedComplex σ a = 0
  · have hsum (f : R → C) (hf : ∀ r, f r = a → N.IsSigmaBlind σ r) :
        (∑ r : {r // N.IsSigmaBlind σ r} with f r.val = a, Core.flux N k c r.val) =
          ∑ r with f r = a, Core.flux N k c r := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_subtype (Finset.univ.filter (N.IsSigmaBlind σ)) (by simp)
          (fun r => if f r = a then Core.flux N k c r else 0)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases he : f r = a
      · simp [he, hf r he]
      · simp [he]
    change (∑ r : {r // N.IsSigmaBlind σ r} with N.target r.val = a, Core.flux N k c r.val) -
      (∑ r : {r // N.IsSigmaBlind σ r} with N.source r.val = a, Core.flux N k c r.val) = 0
    rw [hsum N.target (fun r h => blind_of_target_zero N hs hw r (h ▸ ha)),
      hsum N.source (fun r h => blind_of_source_zero N hs r (h ▸ ha))]
    exact Core.balance_div N hc a
  · have hsrc (r : {r // N.IsSigmaBlind σ r}) : M.source r ≠ a :=
      fun h => ha (h ▸ r.property.1)
    have htgt (r : {r // N.IsSigmaBlind σ r}) : M.target r ≠ a :=
      fun h => ha (h ▸ r.property.2)
    simp [Core.BalancedFlux.div, hsrc, htgt, M]

private theorem blind_equilibrium {k : Rates R} {c z : S → ℝ} {σ : Finset S}
    (hk : PosRates k) (hw : N.IsWeaklyReversible) (hc : N.IsComplexBalanced k c)
    (hz : ∀ i, 0 ≤ z i) (hzero : ∀ i, z i = 0 ↔ i ∈ σ)
    (he : N.massActionVF k z = 0) :
    (blindNetwork N σ).IsComplexBalanced (fun r => k r.val) (fill σ c z) := by
  classical
  let M := blindNetwork N σ
  have hs := siphon_of_stationary N hk hz hzero he
  apply (Core.balanced_iff_stationary M (fun r => hk r.val) (blind_balance N hs hw hc)
    (fill_pos hc.1 hz hzero)).2
  have hm (r : {r // N.IsSigmaBlind σ r}) :
      monomial (N.complexVec (N.source r.val)) (fill σ c z) =
      monomial (N.complexVec (N.source r.val)) z := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ σ
    · simp [show N.complexVec (N.source r.val) i = 0 from congrFun r.property.1 ⟨i, hi⟩]
    · simp [fill, hi]
  rw [← he]
  funext i
  simp only [ReactionNetwork.massActionVF_apply]
  change (∑ r : {r // N.IsSigmaBlind σ r}, k r.val *
    monomial (N.complexVec (N.source r.val)) (fill σ c z) * N.rxnVec r.val i) = _
  simp_rw [hm]
  rw [← Finset.sum_subtype (Finset.univ.filter (N.IsSigmaBlind σ)) (by simp)
    (fun r => k r * monomial (N.complexVec (N.source r)) z * N.rxnVec r i), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : N.IsSigmaBlind σ r
  · simp [hr]
  · have ha : N.projectedComplex σ (N.source r) ≠ 0 :=
      fun h => hr (blind_of_source_zero N hs r h)
    simp [hr, monomial_zero_of_active N hzero ha]

/-- Two stationary points in the same affine class and on the same face agree
when the blind reaction vectors span its stoichiometric directions. -/
theorem stationary_eq_of_same_face {k : Rates R} {c x₀ y z : S → ℝ} {σ : Finset S}
    (hk : PosRates k) (hw : N.IsWeaklyReversible) (hc : N.IsComplexBalanced k c)
    (hy : N.ClosedCompatClass x₀ y) (hz : N.ClosedCompatClass x₀ z)
    (hyσ : ∀ i, y i = 0 ↔ i ∈ σ) (hzσ : ∀ i, z i = 0 ↔ i ∈ σ)
    (hye : N.massActionVF k y = 0) (hze : N.massActionVF k z = 0)
    (hspan : N.S0Subspace σ = N.SblindSubspace σ) : y = z := by
  classical
  let M := blindNetwork N σ
  have hyb := blind_equilibrium N hk hw hc hy.1 hyσ hye
  have hzb := blind_equilibrium N hk hw hc hz.1 hzσ hze
  have hd : fill σ c y - fill σ c z = y - z := by
    funext i
    by_cases hi : i ∈ σ <;> simp [fill, hi, (hyσ i).2, (hzσ i).2]
  have hmem : fill σ c y - fill σ c z ∈ M.stoichSubspace := by
    rw [show M.stoichSubspace = N.SblindSubspace σ from blind_stoich N σ, ← hspan, hd]
    refine ⟨?_, LinearMap.mem_ker.mpr ?_⟩
    · change y - z ∈ N.stoichSubspace
      simpa only [sub_sub_sub_cancel_right] using N.stoichSubspace.sub_mem hy.2 hz.2
    · funext i
      change y i.val - z i.val = 0
      rw [(hyσ _).2 i.property, (hzσ _).2 i.property, sub_self]
  have he := Core.unique_in_class M (fun r => hk r.val) hyb hzb ⟨hyb.1, hmem⟩
    ⟨hzb.1, by rw [sub_self]; exact M.stoichSubspace.zero_mem⟩
  rw [he, sub_self] at hd
  exact sub_eq_zero.mp hd.symm

/-- Complex balance pushes forward when only the siphon coordinates are kept. -/
private theorem embedded_balance {k : Rates R} {x : S → ℝ} (σ : Finset S)
    (hx : N.IsComplexBalanced k x) :
    (N.embeddedNetwork σ).IsComplexBalanced
      (N.embeddedRates σ k (fun i => x i.val)) (fun i => x i.val) := by
  classical
  let M := N.embeddedNetwork σ
  let q := Core.flux N k x
  have hflux (r : R) : Core.flux M (N.embeddedRates σ k (fun i => x i.val))
      (fun i => x i.val) r = q r := by
    simp only [Core.flux, q]
    rw [WiufChetaevInequalities.monomial_split σ]
    change (k r * _) * _ = k r * (_ * _)
    change (k r * _) * monomial (fun i : σ => N.complexVec (N.source r) i.val) _ = _
    ring
  refine ⟨fun i => hx.1 i.val, funext fun a => ?_⟩
  rw [Core.laplacian_apply]
  change Core.BalancedFlux.div M.source M.target
    (Core.flux M (N.embeddedRates σ k (fun i => x i.val)) (fun i => x i.val)) a = 0
  let d (u : C) : ℝ := if N.projectedComplex σ u = a.val then 1 else 0
  have h := Core.BalancedFlux.weighted N.source N.target q d
  have hbal (u : C) : Core.BalancedFlux.div N.source N.target q u = 0 :=
    Core.balance_div N hx u
  have hsum : (∑ u, d u * Core.BalancedFlux.div N.source N.target q u) = 0 := by
    simp [hbal]
  rw [hsum] at h
  rw [Core.BalancedFlux.div]
  simp_rw [hflux]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro r _
  have hs : M.source r = a ↔ N.projectedComplex σ (N.source r) = a.val := Subtype.ext_iff
  have ht : M.target r = a ↔ N.projectedComplex σ (N.target r) = a.val := Subtype.ext_iff
  simp only [d, hs, ht]
  split_ifs <;> ring

/-- Wiuf's Corollary 6.3, giving frozen complex balance at a stationary point of the face. -/
theorem exists_frozen_balance {k : Rates R} {c z : S → ℝ} {σ : Finset S}
    (hk : PosRates k) (hw : N.IsWeaklyReversible) (hc : N.IsComplexBalanced k c)
    (hz : ∀ i, 0 ≤ z i) (hzero : ∀ i, z i = 0 ↔ i ∈ σ)
    (he : N.massActionVF k z = 0) (hspan : N.S0Subspace σ = N.SblindSubspace σ) :
    ∃ a : σ → ℝ, IsPos a ∧ (N.embeddedNetwork σ).IsComplexBalanced
      (N.embeddedRates σ k (fun i => z i.val)) a := by
  classical
  let P : (S → ℝ) →ₗ[ℝ] (σ → ℝ) :=
    LinearMap.pi (fun i : σ => LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i.val)
  let y := fill σ c z
  let L : Module.Dual ℝ (S → ℝ) := ReactionNetwork.columnMap (fun i => Real.log (y i / c i))
  have hL (v : S → ℝ) : L v = ∑ i, Real.log (y i / c i) * v i := by
    simp [L, ReactionNetwork.columnMap, mul_comm]
  have hs := siphon_of_stationary N hk hz hzero he
  let M := blindNetwork N σ
  have hcb := blind_balance N hs hw hc
  have hy := blind_equilibrium N hk hw hc hz hzero he
  have hzeroD := (Core.zero_iff_balanced M (fun r => hk r.val) hcb hy.1).2 hy
  have hedges := (Core.zero_iff_edges M (fun r => hk r.val) hcb.1 hy.1).1 hzeroD
  have hLmem : L ∈ (N.stoichSubspace.dualAnnihilator ⊔ (LinearMap.ker P).dualAnnihilator) := by
    rw [← Subspace.dualAnnihilator_inf_eq]
    change L ∈ (N.S0Subspace σ).dualAnnihilator
    rw [hspan]
    apply (Submodule.mem_dualAnnihilator L).2
    intro v hv
    rw [hL]
    exact (Core.edges_iff_annihilates M hcb.1 hy.1).1 hedges v
      (show v ∈ M.stoichSubspace from hv)
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hLmem
  let x (i : S) := c i * Real.exp (A (Pi.single i 1))
  have hx : IsPos x := fun i => mul_pos (hc.1 i) (Real.exp_pos _)
  have hlog (i : S) : Real.log (x i / c i) = A (Pi.single i 1) := by
    dsimp [x]
    rw [mul_div_cancel_left₀ _ (hc.1 i).ne', Real.log_exp]
  have hsurvive (i : S) (hi : i ∉ σ) : x i = z i := by
    have hp : Pi.single i (1 : ℝ) ∈ LinearMap.ker P := by
      apply LinearMap.mem_ker.mpr
      funext j
      change Pi.single i 1 j.val = 0
      exact Pi.single_eq_of_ne (show j.val ≠ i from fun h => hi (h ▸ j.property)) 1
    have hb := (Submodule.mem_dualAnnihilator B).1 hB _ hp
    have h := congrArg (fun f : Module.Dual ℝ (S → ℝ) => f (Pi.single i 1)) hAB
    change A (Pi.single i 1) + B (Pi.single i 1) = L (Pi.single i 1) at h
    rw [hb, add_zero, hL, Finset.sum_eq_single i] at h
    · have hzi := hy.1 i
      rw [Pi.single_eq_same, mul_one, show y i = z i by simp [y, fill, hi]] at h
      have hzpos : 0 < z i := by simpa [y, fill, hi] using hzi
      dsimp [x]
      rw [h, Real.exp_log (div_pos hzpos (hc.1 i))]
      rw [mul_comm (c i), div_mul_cancel₀ _ (hc.1 i).ne']
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · simp
  have hxbal : N.IsComplexBalanced k x := by
    apply Core.balanced_of_edges N hc hx
    apply (Core.edges_iff_annihilates N hc.1 hx).2
    intro v hv
    simp_rw [hlog]
    have hsum : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have haz := (Submodule.mem_dualAnnihilator A).1 hA v hv
    rw [← hsum, map_sum] at haz
    simpa only [map_smul, smul_eq_mul, mul_comm (v _)] using haz
  have h := embedded_balance N σ hxbal
  have hb : (fun i : {i : S // i ∉ σ} => x i.val) = fun i => z i.val :=
    funext fun i => hsurvive i.val i.property
  rw [hb] at h
  exact ⟨fun i => x i.val, h.1, h⟩

end
end Papers.ComplexBalancedGAC.WiufFrozenBalance
