import Conjectures.ZZUnimodality.Catacondensed.Activity
import Conjectures.ZZUnimodality.Catacondensed.BoxBands
import Conjectures.ZZUnimodality.Catacondensed.Price
import Conjectures.ZZUnimodality.ShiftedUnimodality.CatacondensedUnimodality

namespace ZZCatacondensedUnimod
open Polynomial Set ZZUnimodalityProof
noncomputable section

/-- The Poisson-binomial mode bound for the product of clique factors. -/
def DarrochModeBound : Prop := ∀ ns : List ℕ,
  let v := (ns.map linearFactor).prod.coeff
  ∃ h : ℕ, (∀ j, v j ≤ v h) ∧ (∀ j < h, v j < v h) ∧ (h:ℝ)-1 < (ns.map weight).sum

/-- The zero-offset specialization of Theorem 5.6 at integer marked mean. -/
def LVZGeneralTheorem56 : Prop := ∀ (P : ℕ[X]) (s : ℝ) (i : ℕ),
  1/3 ≤ s → s ≤ 7/3 → 4 ≤ i+1 → 0 < Z (1+s) P → s/(1+s)*mean (1+s) P = (i+1 : ℕ) →
  ∀ r ∈ lvzRows, (r.lo:ℝ) ≤ s → s ≤ r.hi → RowMoments r P s →
  let q := s/(1+s)
  ¬ ((1-q)*binomialMixture P s (i+1) ≤ q*binomialMixture P s i ∧
      q*binomialMixture P s (i+1) ≤ (1-q)*binomialMixture P s (i+2))

private theorem high_rank_step (lvz : LVZGeneralTheorem56) (P : ℕ[X]) (hp : P ≠ 0)
    (bands : VarianceBands P) {s : ℝ} {i : ℕ} (hs : 1/3 ≤ s) (hs' : s ≤ 7/3)
    (hi : 4 ≤ i+1) (tune : s/(1+s)*mean (1+s) P = (i+1 : ℕ)) :
    let b := (P.comp (X+1)).coeff
    b (i+1) ≤ b i → b (i+2) ≤ b (i+1) := by
  let b := (P.comp (X+1)).coeff
  let t := 1+s
  have sp : 0 < s := by linarith
  have tp : 0 < t := by dsimp [t]; linarith
  have zp : 0 < Z t P := partition_pos_of_ne_zero hp tp
  obtain ⟨r,hr,lo,up⟩ := lvz_table_coverage hs hs'
  have exclude := lvz P s i hs hs' hi zp tune r hr lo up
    (activity_row_moments P hp bands hs hs' hi tune r hr lo up)
  change b (i+1) ≤ b i → b (i+2) ≤ b (i+1)
  intro left
  by_contra! right
  apply exclude
  simp only [thinning_identity _ sp]
  have eq : 1-s/t=1/t := by field_simp; dsimp [t]; ring
  change (1-s/t)*(b (i+1)*s^(i+1)/Z t P) ≤ s/t*(b i*s^i/Z t P) ∧
    s/t*(b (i+1)*s^(i+1)/Z t P) ≤ (1-s/t)*(b (i+2)*s^(i+2)/Z t P)
  rw [eq, pow_succ s i, pow_succ s (i+1),pow_succ s i]
  have l : (b (i+1):ℝ) ≤ (b i:ℝ) := by exact_mod_cast left
  have r : (b (i+1):ℝ) ≤ (b (i+2):ℝ) := by exact_mod_cast right.le
  constructor
  · field_simp; linarith only [l]
  · field_simp; linarith only [r]


theorem shift_unimodal_of_variance_and_price {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (darroch : DarrochModeBound) (lvz : LVZGeneralTheorem56)
    (bands : VarianceBands (ZZUnimodality.indepPoly G))
    (cost : minCost G Finset.univ < (7/10)*mean (10/3) (ZZUnimodality.indepPoly G)) :
    WeaklyUnimodal ((ZZUnimodality.indepPoly G).comp (X+1)) := by
  let P := ZZUnimodality.indepPoly G
  have hp : P ≠ 0 := by
    rintro zero
    have degree0 : P.coeff 0 ≠ 0 := by
      unfold P ZZUnimodality.indepPoly
      rw [finsetSum_coeff]
      apply Nat.ne_of_gt
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨∅,by simp [ZZUnimodality.independentSets],by simp⟩
    simp [zero] at degree0
  obtain ⟨ds,part,pr⟩ := minCost_attained G Finset.univ
  obtain ⟨h,mode,_,dh⟩ := darroch (ds.map Finset.card)
  change (h:ℝ)-1 < ((ds.map Finset.card).map weight).sum at dh
  have hd : (h:ℝ)-1 < price ds := by simpa [price,List.map_map,Function.comp_def] using dh
  let m (s : ℝ) := s/(1+s)*mean (1+s) P
  have cont : ContinuousOn m (Icc (1/3:ℝ) (7/3)) := by
    intro s hs
    have pos : 0 < 1+s := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_id.div (continuousAt_const.add continuousAt_id) pos.ne').mul
      ((mean_deriv P pos (partition_pos_of_ne_zero hp pos).ne').continuousAt.comp
        (continuousAt_const.add continuousAt_id))
  apply unimodal_of_no_reascent
  intro i left
  by_cases tail : h ≤ i+1
  · exact clique_partition_mode_tail G part h mode (i+1) tail
  by_cases pre : (i+1 : ℝ) ≤ m (1/3)
  · have early := marked_prefix_strict P hp (fun t ht => band_variance_le_mean bands ht.1
        (by linarith [ht.2] : t ≤ 10/3)) i (by unfold m at pre; norm_num at pre; linarith)
    exact (early.not_ge left).elim
  have lower : m (1/3) ≤ ((i+1:ℕ):ℝ) := by push_cast; exact le_of_not_ge pre
  have upper : ((i+1:ℕ):ℝ) ≤ m (7/3) := by
    have hh : ((i+2:ℕ):ℝ) ≤ h := by exact_mod_cast (show i+2 ≤ h by omega)
    unfold m; norm_num; change minCost G _ < 7/10 * mean (10/3) P at cost
    rw [pr] at hd
    push_cast at hh
    linarith
  obtain ⟨s,hs,tune⟩ := intermediate_value_Icc (by norm_num : (1/3:ℝ) ≤ 7/3) cont ⟨lower,upper⟩
  by_cases large : 4 ≤ i+1
  · exact high_rank_step lvz P hp bands hs.1 hs.2 large tune left
  have hk : i+1 ∈ [1,2,3] := by simp; omega
  obtain ⟨w,hw,strict⟩ := low_rank_shift_gap P hk (t := 1+s)
    (by linarith [hs.1]) (by linarith [hs.2]) (by simpa [m] using tune)
    (fun b hb bl bh => bands (box_band hk hb bl bh))
  let b := (P.comp (X+1)).coeff
  change w*(b ((i+1)-1):ℝ)+(1-w)*(b (i+2):ℝ) < b (i+1) at strict
  simp only [Nat.add_sub_cancel] at strict
  by_contra! asc
  have l : (b (i+1):ℝ) ≤ b i := by exact_mod_cast left
  have r : (b (i+1):ℝ) ≤ b (i+2) := by exact_mod_cast asc.le
  linarith only [strict,mul_le_mul_of_nonneg_left l hw.1,
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hw.2)]

end
end ZZCatacondensedUnimod
