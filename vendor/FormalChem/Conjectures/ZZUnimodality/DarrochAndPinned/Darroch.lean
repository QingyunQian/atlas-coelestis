import Conjectures.ZZUnimodality.Catacondensed.Main

namespace ZZDarrochAndPinned
open Polynomial Finset ZZCatacondensedUnimod ZZUnimodality
noncomputable section
variable {ι : Type*} [DecidableEq ι]

private def product (s : Finset ι) (m : ι → ℕ) : ℕ[X] :=
  ∏ i ∈ s, linearFactor (m i)

private theorem product_lc (s : Finset ι) (m : ι → ℕ) : StrongLogConcave (product s m) := by
  induction s using Finset.induction_on with
  | empty => simpa [product] using product_logConcave []
  | insert i s h ih => simpa [product,h] using linearFactor_logConcave ih (m i)

/-- Counting a marked factor contributing an X amounts to multiplying the rank-k
coefficient by k. The identity also holds at k = 0 by the negative-rank convention. -/
private theorem marked (s : Finset ι) (m : ι → ℕ) (k : ℕ) :
    (k:ℝ) * rankCoeff (product s m) k =
      ∑ i ∈ s, (m i : ℝ) * rankCoeff (product (s.erase i) m) ((k:ℤ)-1) := by
  cases k with
  | zero => simp [rankCoeff]
  | succ k =>
    have d (i : ι) : (linearFactor (m i)).derivative = C (m i) := by
      simp [linearFactor,derivative_mul]
    have e := congrArg (fun p : ℕ[X] => p.coeff k)
      (derivative_prod_finset (s := s) (f := fun i => linearFactor (m i)))
    simp only [coeff_derivative,finsetSum_coeff,d,coeff_mul_C] at e
    rw [rankCoeff_nat]
    simp only [Nat.cast_succ,add_sub_cancel_right,rankCoeff_nat]
    unfold product
    exact_mod_cast (by simpa only [Nat.cast_id,mul_comm] using e :
      (k+1) * (∏ i ∈ s, linearFactor (m i)).coeff (k+1) =
        ∑ i ∈ s, m i * (∏ j ∈ s.erase i, linearFactor (m j)).coeff k)

private theorem ascent (s : Finset ι) (m : ι → ℕ) (k : ℕ)
    (up : rankCoeff (product s m) k < rankCoeff (product s m) (k+1 : ℤ)) :
    (k : ℝ) < ∑ i ∈ s, weight (m i) := by
  let P := product s m
  let B (i : ι) := product (s.erase i) m
  have split (i : ι) (hi : i ∈ s) (j : ℤ) :
      rankCoeff P j = (1+(m i:ℝ))*rankCoeff (B i) j + m i*rankCoeff (B i) (j-1) := by
    have e : P = linearFactor (m i)*B i := (mul_prod_erase s _ hi).symm
    rw [e,factor_update]
  -- Log-concavity of the deleted product bounds its adjacent ratio by the full one.
  have cross (i : ι) (hi : i ∈ s) :
      rankCoeff P ((k:ℤ)+1) * rankCoeff (B i) ((k:ℤ)-1) ≤
        rankCoeff P k * rankCoeff (B i) k := by
    have lc := product_lc (s.erase i) m k k le_rfl
    rw [split i hi,split i hi,add_sub_cancel_right]
    change rankCoeff (B i) _ * rankCoeff (B i) _ ≤ _ at lc
    nlinarith only [mul_le_mul_of_nonneg_left lc (by positivity : (0:ℝ) ≤ 1 + m i)]
  change rankCoeff P k < rankCoeff P ((k:ℤ)+1) at up
  have step (i : ι) (hi : i ∈ s) (hp : 0 < rankCoeff (B i) ((k:ℤ)-1)) :
      rankCoeff (B i) ((k:ℤ)-1) < rankCoeff (B i) k := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right up hp).not_ge
      ((cross i hi).trans (mul_le_mul_of_nonneg_left h (rank_nonneg ..)))
  -- The difference between the mean-weighted and marked counts is a nonnegative
  -- multiple of the adjacent difference in each deleted product.
  have delta (i : ι) (hi : i ∈ s) :
      weight (m i) * rankCoeff P k - m i * rankCoeff (B i) ((k:ℤ)-1) =
        weight (m i) * (1+m i) * (rankCoeff (B i) k-rankCoeff (B i) ((k:ℤ)-1)) := by
    rw [split i hi,weight]; field_simp; ring
  have markedNext := marked s m (k+1)
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at markedNext
  have posSum : 0 < ∑ i ∈ s, (m i:ℝ)*rankCoeff (B i) k := by
    rw [← markedNext]; exact mul_pos (by positivity) ((rank_nonneg ..).trans_lt up)
  obtain ⟨i,hi,hh⟩ := (Finset.sum_pos_iff_of_nonneg (fun (i : ι) (_ : i ∈ s) =>
    mul_nonneg (Nat.cast_nonneg (m i)) (rank_nonneg (B i) k))).mp posSum
  have hm : 0 < (m i:ℝ) := pos_of_mul_pos_left hh (rank_nonneg ..)
  have hb : 0 < rankCoeff (B i) k := pos_of_mul_pos_right hh (by positivity)
  have strict : (k:ℝ) * rankCoeff P k < (∑ j ∈ s, weight (m j)) * rankCoeff P k := by
    rw [show (k:ℝ)*rankCoeff P k = _ from marked s m k,Finset.sum_mul]
    apply Finset.sum_lt_sum
    · intro j hj
      apply sub_nonneg.mp
      rw [delta j hj]
      apply mul_nonneg (by unfold weight; positivity)
      rcases (rank_nonneg (B j) ((k:ℤ)-1)).eq_or_lt with e|h
      · rw [← e,sub_zero]; exact rank_nonneg ..
      · exact sub_nonneg.mpr (step j hj h).le
    · refine ⟨i,hi,sub_pos.mp ?_⟩
      rw [delta i hi]
      apply mul_pos (by unfold weight; positivity)
      rcases (rank_nonneg (B i) ((k:ℤ)-1)).eq_or_lt with e|h
      · rw [← e,sub_zero]; exact hb
      · exact sub_pos.mpr (step i hi h)
  exact lt_of_mul_lt_mul_right strict (rank_nonneg ..)

private theorem firstMode (P : ℕ[X]) : ∃ h, (∀ j, P.coeff j ≤ P.coeff h) ∧
    ∀ j < h, P.coeff j < P.coeff h := by
  classical
  obtain ⟨a,_,hm⟩ := (range (P.natDegree+1)).exists_max_image P.coeff (by simp)
  have ex : ∃ a, ∀ j, P.coeff j ≤ P.coeff a := by
    refine ⟨a,fun j => ?_⟩
    by_cases h : j ≤ P.natDegree
    · exact hm _ (mem_range.mpr (by omega))
    · simp [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
  refine ⟨Nat.find ex,Nat.find_spec ex,fun j hj => ?_⟩
  apply lt_of_not_ge
  exact fun le => Nat.find_min ex hj (fun k => (Nat.find_spec ex k).trans le)

theorem darrochModeBound_holds : ZZCatacondensedUnimod.DarrochModeBound := by
  intro ns
  let m (i : Fin ns.length) := ns[i.val]
  have pe : product univ m = (ns.map linearFactor).prod := by
    simp [product,← Fin.prod_ofFn,m]
  have me : (∑ i, weight (m i)) = (ns.map weight).sum := by simp [← Fin.sum_ofFn,m]
  obtain ⟨h,hm,first⟩ := firstMode (product univ m)
  refine ⟨h,pe ▸ hm,pe ▸ first,?_⟩
  rw [← me]
  cases h with
  | zero =>
    have hn : 0 ≤ ∑ i, weight (m i) := sum_nonneg fun _ _ => by unfold weight; positivity
    norm_num; linarith
  | succ k =>
    have hu := first k (Nat.lt_succ_self k)
    have up := ascent univ m k (by
      rw [rankCoeff_nat,← Nat.cast_succ,rankCoeff_nat]; exact_mod_cast hu)
    simpa using up

theorem general_catacondensed_zzPoly_unimodal_two_hypotheses
    (certificate : BlockEnclosureCertificateHolds) (lvz : LVZGeneralTheorem56)
    {H : Finset Cell} (tree : IsCatacondensedTree H) : IsWeaklyUnimodal (zzPoly H) :=
  general_catacondensed_zzPoly_unimodal certificate darrochModeBound_holds lvz tree

end
end ZZDarrochAndPinned
