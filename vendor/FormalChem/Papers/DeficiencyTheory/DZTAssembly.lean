import Papers.DeficiencyTheory.Birch
import Papers.DeficiencyTheory.D1TGluing
import Papers.DeficiencyTheory.DirectedLaplacian
import Papers.DeficiencyTheory.DZTNoPosEq

namespace Papers.DeficiencyTheory.DZTAssembly

open ChemPaperLib.Kinetics
open scoped BigOperators Classical

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

theorem eq_of_linkageClassOf_eq {A : Type*} (f : C → A)
    (hf : ∀ r, f (N.source r) = f (N.target r))
    {i j : C} (hij : N.linkageClassOf i = N.linkageClassOf j) : f i = f j := by
  have h : Relation.EqvGen N.HasEdge i j := Quotient.exact hij
  clear hij
  induction h with
  | rel i j h =>
    obtain ⟨r, rfl, rfl⟩ := h
    exact hf r
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem networkWeight_eq_zero_of_class_ne (k : Rates R) {i j : C}
    (hij : N.linkageClassOf i ≠ N.linkageClassOf j) :
    DirectedLaplacian.networkWeight N k i j = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  have h : ¬ (N.source r = i ∧ N.target r = j) := by
    rintro ⟨rfl, rfl⟩
    exact hij (D1T.linkageClassOf_target N r).symm
  simp [h]

private theorem laplacian_scale_classes (k : Rates R) (a : N.LinkageClass → ℝ) (z : C → ℝ) :
    N.laplacian k (fun i => a (N.linkageClassOf i) * z i) =
      fun j => a (N.linkageClassOf j) * N.laplacian k z j := by
  funext j
  rw [DirectedLaplacian.network_laplacian_eq, DirectedLaplacian.L_apply,
    DirectedLaplacian.L_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : N.linkageClassOf i = N.linkageClassOf j
  · rw [h]
    ring
  · simp [networkWeight_eq_zero_of_class_ne N k h,
      networkWeight_eq_zero_of_class_ne N k (Ne.symm h)]

/-- Birch's logarithmic condition is equivalent to a positive monomial scaling
on each linkage class. -/
theorem logRatio_mem_perp_iff (x y : S → ℝ) (hx : IsPos x) (hy : IsPos y) :
    (fun i => Real.log (x i / y i)) ∈ Birch.perp N.stoichSubspace ↔
    ∀ l : N.LinkageClass, ∃ a : ℝ, 0 < a ∧ ∀ i, N.linkageClassOf i = l →
      monomial (N.complexVec i) x = a * monomial (N.complexVec i) y := by
  have hlog : (fun i => Real.log (x i / y i)) =
      fun i => Real.log (x i) - Real.log (y i) := by
    funext i
    exact Real.log_div (hx i).ne' (hy i).ne'
  constructor
  · intro h
    let d := fun i => Real.log (monomial (N.complexVec i) x) -
      Real.log (monomial (N.complexVec i) y)
    have hedge (r : R) : d (N.source r) = d (N.target r) := by
      have hr : N.rxnVec r ∈ N.stoichSubspace := Submodule.subset_span ⟨r, rfl⟩
      have hp : D1T.pair (fun i => Real.log (x i / y i)) (N.rxnVec r) = 0 := by
        simpa only [D1T.pair, mul_comm] using h (N.rxnVec r) hr
      rw [hlog] at hp
      have hd : d (N.target r) - d (N.source r) =
          D1T.pair (fun i => Real.log (x i) - Real.log (y i)) (N.rxnVec r) := by
        simp only [d, D1T.log_monomial N x hx, D1T.log_monomial N y hy]
        rw [sub_sub_sub_comm, D1T.complexPotential_reaction, D1T.complexPotential_reaction]
        simp [D1T.pair, sub_mul, Finset.sum_sub_distrib]
      exact (sub_eq_zero.mp (hd.trans hp)).symm
    intro l
    refine ⟨Real.exp (d l.out), Real.exp_pos _, fun i hi => ?_⟩
    rw [← eq_of_linkageClassOf_eq N d hedge (hi.trans (Quotient.out_eq l).symm)]
    dsimp only [d]
    rw [Real.exp_sub, Real.exp_log (DZTNoPosEq.monomial_pos hx _),
      Real.exp_log (DZTNoPosEq.monomial_pos hy _),
      div_mul_cancel₀ _ (DZTNoPosEq.monomial_pos hy _).ne']
  · intro h
    rw [hlog]
    intro v hv
    have hp := (D1T.mem_stoichOrthogonal_iff N _).mp
      (D1T.log_sub_mem_stoichOrthogonal_of_rays N x y hx hy h) v hv
    simpa only [D1T.pair, mul_comm] using hp

private theorem weakly_reversible_kernel_coordinates (k : Rates R)
    (hk : PosRates k) (hN : N.IsWeaklyReversible) :
    ∃ b : Module.Basis N.LinkageClass ℝ (LinearMap.ker (N.laplacian k)),
      (∀ i, 0 < (b (N.linkageClassOf i) : C → ℝ) i) ∧
      ∀ (z : LinearMap.ker (N.laplacian k)) i,
        (z : C → ℝ) i = b.repr z (N.linkageClassOf i) * (b (N.linkageClassOf i) : C → ℝ) i := by
  obtain ⟨b, hb⟩ := DirectedLaplacian.weakly_reversible_basis N hk hN
  refine ⟨b, fun i => (hb _).1 i rfl, fun z i => ?_⟩
  have hz : (∑ l, b.repr z l * (b l : C → ℝ) i) = (z : C → ℝ) i := by
    have h := congrArg (fun v : LinearMap.ker (N.laplacian k) => (v : C → ℝ) i) (b.sum_repr z)
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] using h
  rw [← hz]
  exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun l _ hl => by
    rw [(hb l).2 i (Ne.symm hl), mul_zero]

variable (k : Rates R)

/-- Each positive compatibility class has one positive equilibrium, and all
positive equilibria are complex balanced. -/
theorem dzt_weaklyReversible_existsUnique_complexBalanced
    (_hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (hN : N.IsWeaklyReversible) :
    (∀ c, IsPos c → ∃! x, N.PosCompatClass c x ∧ N.IsPosEquilibrium k x) ∧
    (∀ x, N.IsPosEquilibrium k x → N.IsComplexBalanced k x) := by
  have hcb (x : S → ℝ) : N.IsPosEquilibrium k x → N.IsComplexBalanced k x :=
    DZTNoPosEq.dzt_posEquilibrium_isComplexBalanced N k hδ
  refine ⟨?_, hcb⟩
  obtain ⟨b, hb, hcoord⟩ := weakly_reversible_kernel_coordinates N k hk hN
  let q : LinearMap.ker (N.laplacian k) := ∑ l, b l
  have hq (l : N.LinkageClass) : b.repr q l = 1 := by
    simp [q, Finsupp.single_apply, eq_comm]
  have hqp : IsPos (q : C → ℝ) := fun i => by
    rw [hcoord q i, hq, one_mul]
    exact hb i
  obtain ⟨u, a, _, ha⟩ := D1T.exists_species_realization N (q : C → ℝ) hqp (by
    intro v hv
    rw [DZTNoPosEq.eq_zero_of_deficiency_zero N hδ hv.2 hv.1]
    simp [D1T.pair])
  let y : S → ℝ := fun i => Real.exp (u i)
  have hy : N.IsComplexBalanced k y := by
    refine ⟨fun i => Real.exp_pos _, ?_⟩
    rw [show (fun i => monomial (N.complexVec i) y) = _ from funext ha,
      laplacian_scale_classes]
    simp [LinearMap.mem_ker.mp q.property, Pi.zero_def]
  intro c hc
  obtain ⟨x, ⟨hx, hxc, hxo⟩, huniq⟩ := Birch.existsUnique_point N.stoichSubspace y c hy.1 hc
  have hxbal : N.IsComplexBalanced k x := by
    choose scale hscale using (logRatio_mem_perp_iff N x y hx hy.1).mp hxo
    refine ⟨hx, ?_⟩
    rw [show (fun i => monomial (N.complexVec i) x) = _ from
      funext fun i => (hscale (N.linkageClassOf i)).2 i rfl, laplacian_scale_classes]
    simp [hy.2, Pi.zero_def]
  refine ⟨x, ⟨⟨hx, hxc⟩, hxbal.isPosEquilibrium⟩, ?_⟩
  rintro z ⟨hzc, hze⟩
  let mz : LinearMap.ker (N.laplacian k) := ⟨_, (hcb z hze).2⟩
  let my : LinearMap.ker (N.laplacian k) := ⟨_, hy.2⟩
  have hrepr (v : S → ℝ) (hv : N.IsComplexBalanced k v) (l : N.LinkageClass) :
      0 < b.repr (⟨_, hv.2⟩ : LinearMap.ker (N.laplacian k)) l := by
    have hp := DZTNoPosEq.monomial_pos hv.1 (N.complexVec l.out)
    change 0 < (⟨_, hv.2⟩ : LinearMap.ker (N.laplacian k)).val l.out at hp
    rw [hcoord] at hp
    have h : N.linkageClassOf l.out = l := Quotient.out_eq l
    simpa only [h] using pos_of_mul_pos_left hp (hb l.out).le
  have hmz (l : N.LinkageClass) : 0 < b.repr mz l := hrepr z (hcb z hze) l
  have hmy (l : N.LinkageClass) : 0 < b.repr my l := hrepr y hy l
  apply huniq z ⟨hzc.1, hzc.2, (logRatio_mem_perp_iff N z y hze.1 hy.1).mpr ?_⟩
  intro l
  refine ⟨b.repr mz l / b.repr my l, div_pos (hmz l) (hmy l), fun i hi => ?_⟩
  change (mz : C → ℝ) i = _ * (my : C → ℝ) i
  rw [hcoord mz i, hcoord my i, hi, ← mul_assoc, div_mul_cancel₀ _ (hmy l).ne']

end

end Papers.DeficiencyTheory.DZTAssembly
