import Conjectures.CatalysisHopfERK.ERK.Jacobian
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace CatalysisHopfERK.ERK
open Matrix Polynomial Filter Set
noncomputable section

theorem det_neg_of_hurwitz {A : Matrix (Fin 9) (Fin 9) ℝ}
    (h : ∀ ev : ℂ, ∀ v : Fin 9 → ℂ, v ≠ 0 → (A.map Complex.ofReal).mulVec v = ev • v → ev.re < 0) :
    A.det < 0 := by
  have roots (y : ℝ) (hy : A.charpoly.IsRoot y) : y < 0 := by
    let M := A.map Complex.ofRealHom
    have hr : M.toLin'.charpoly.IsRoot (y:ℂ) := by
      rw [charpoly_toLin']
      simp only [M,charpoly_map,Polynomial.IsRoot]
      exact (Polynomial.eval_map_apply Complex.ofRealHom y).trans (by rw [show A.charpoly.eval y=0 from hy]; rfl)
    obtain ⟨v,hv,hn⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hr).exists_hasEigenvector
    exact h y v hn (Module.End.mem_eigenspace_iff.mp hv)
  have hd := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg roots
    (show 0 ≤ A.charpoly.leadingCoeff from A.charpoly_monic.leadingCoeff ▸ zero_le_one)
  rw [A.det_eq_sign_charpoly_coeff, Fintype.card_fin, show (-1 : ℝ)^9 = -1 by norm_num,
    neg_one_mul, neg_lt_zero, coeff_zero_eq_eval_zero]
  exact hd

private theorem between_increasing_roots {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a = c) (hb : f b = c)
    (hda : 0 < deriv f a) (hdb : 0 < deriv f b) : ∃ t ∈ Ioo a b, f t = c := by
  have dfa : DifferentiableAt ℝ f a := differentiableAt_of_deriv_ne_zero hda.ne'
  have dfb : DifferentiableAt ℝ f b := differentiableAt_of_deriv_ne_zero hdb.ne'
  obtain ⟨m,ham,hmb⟩ := exists_between hab
  obtain ⟨p,⟨hap,hpm⟩,hp⟩ := (Filter.Eventually.and (p:=fun t => t ∈ Ioo a m) (Ioo_mem_nhdsGT ham)
    ((hasDerivAt_iff_tendsto_slope_left_right.mp dfa.hasDerivAt).2 (lt_mem_nhds hda))).exists
  obtain ⟨q,⟨hmq,hqb⟩,hq⟩ := (Filter.Eventually.and (p:=fun t => t ∈ Ioo m b) (Ioo_mem_nhdsLT hmb)
    ((hasDerivAt_iff_tendsto_slope_left_right.mp dfb.hasDerivAt).1 (lt_mem_nhds hdb))).exists
  change 0 < slope f a p at hp
  change 0 < slope f b q at hq
  rw [slope_def_field,ha] at hp
  rw [slope_def_field,hb] at hq
  have hp' := (div_pos_iff.mp hp).resolve_right (by intro h; linarith [h.2])
  have hq' := (div_pos_iff.mp hq).resolve_left (by intro h; linarith [h.2])
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (hpm.trans hmq).le
    (hc.mono (Icc_subset_Icc hap.le hqb.le)) (show c ∈ Ioo (f q) (f p) by
      exact ⟨by linarith [hq'.1],by linarith [hp'.1]⟩)
  exact ⟨t,⟨hap.trans ht.1,ht.2.trans hqb⟩,he⟩

theorem increasing_roots_count {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Ioi 0))
    (S : Finset ℝ) (hS : ∀ u ∈ S, 0 < u ∧ f u=c ∧ 0 < deriv f u) :
    ∃ T : Finset ℝ, 2*S.card ≤ T.card+1 ∧ ∀ u ∈ T, 0 < u ∧ f u=c := by
  classical
  suffices ∃ T : Finset ℝ, 2*S.card ≤ T.card+1 ∧
      ∀ u ∈ T, (0 < u ∧ f u=c) ∧ ∃ v ∈ S, u ≤ v by
    obtain ⟨T,h,hT⟩ := this
    exact ⟨T,h,fun u hu => (hT u hu).1⟩
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert a S hmax ih =>
    have ha := hS a (Finset.mem_insert_self ..)
    have hmem : a ∉ S := fun h => lt_irrefl a (hmax a h)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨{a},by simp,by simpa using ⟨ha.1,ha.2.1⟩⟩
    have hold (v) (h : v ∈ S) := hS v (Finset.mem_insert_of_mem h)
    obtain ⟨T,hcard,hT⟩ := ih hold
    let b := S.max' hne
    have hb : b ∈ S := S.max'_mem hne
    have hbelow (u) (hu : u ∈ T) : u ≤ b := by
      obtain ⟨v,hv,huv⟩ := (hT u hu).2
      exact huv.trans (S.le_max' v hv)
    obtain ⟨t,ht,he⟩ := between_increasing_roots (hmax b hb)
      (hf.mono fun _ hu => (hold b hb).1.trans_le hu.1) (hold b hb).2.1 ha.2.1 (hold b hb).2.2 ha.2.2
    have htT : t ∉ T := fun h => ht.1.not_ge (hbelow _ h)
    have haT : a ∉ insert t T := by
      simp only [Finset.mem_insert]
      exact fun h => h.elim ht.2.ne' (fun h => (hmax b hb).not_ge (hbelow _ h))
    refine ⟨insert a (insert t T),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hmem,Finset.card_insert_of_notMem haT,Finset.card_insert_of_notMem htT]
      omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨⟨ha.1,ha.2.1⟩,u,Finset.mem_insert_self ..,le_rfl⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨⟨(hold b hb).1.trans ht.1,he⟩,a,Finset.mem_insert_self ..,ht.2.le⟩
      exact ⟨(hT _ hu).1,a,Finset.mem_insert_self ..,(hbelow _ hu).trans (hmax b hb).le⟩

end
end CatalysisHopfERK.ERK
