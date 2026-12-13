import Conjectures.ZZUnimodality.Catacondensed.Coverage
import Conjectures.ZZUnimodality.Catacondensed.Pointwise
import Conjectures.ZZUnimodality.Catacondensed.Moments

namespace ZZCatacondensedUnimod
open Polynomial ZZUnimodalityProof

/-- Unnormalized first and centered second moments permit arbitrary real coefficients. -/
theorem box_shift_gap (b : RankBox) (hv : b.Valid) (s : Finset ℕ) (a : ℕ → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ a i) (hnz : ∃ i ∈ s, 0 < a i) {t : ℝ}
    (lo : (b.lo:ℝ) ≤ t) (hi : t ≤ b.hi) :
    let μ := b.k*t/(t-1)
    let m := fun i : ℕ => a i*t^i
    let coeff := fun k : ℕ => ∑ i ∈ s, a i*i.choose k
    (∑ i ∈ s, m i * i) = (∑ i ∈ s, m i)*μ →
    (∑ i ∈ s, m i*((i:ℝ)-μ)^2) ≤ (∑ i ∈ s, m i)*(b.A*μ) →
    coeff b.k > b.w*coeff (b.k-1)+(1-(b.w:ℝ))*coeff (b.k+1) := by
  dsimp only
  let μ := (b.k:ℝ)*t/(t-1)
  let m i := a i*t^i
  intro hmean hvar
  change (∑ i ∈ s, m i*i) = (∑ i ∈ s, m i)*μ at hmean
  change (∑ i ∈ s, m i*((i:ℝ)-μ)^2) ≤ (∑ i ∈ s, m i)*(b.A*μ) at hvar
  have epos : (0:ℝ) ≤ b.e := by exact_mod_cast hv.2.2.2.1
  have tp : 0 < t := by
    have hl : (1:ℝ) < b.lo := by exact_mod_cast hv.1
    linarith
  let rhs (i : ℕ) := (b.d:ℝ)*(i-μ)+b.e*(b.A*μ-((i:ℝ)-μ)^2)
  have point (i : ℕ) : rhs i < (b.numerator i:ℝ)/t^i := b.pointwise hv lo hi i
  have pos : ∑ i ∈ s, m i * rhs i < ∑ i ∈ s, a i*(b.numerator i:ℝ) := by
    have iden i : m i*((b.numerator i:ℝ)/t^i) = a i*b.numerator i := by
      dsimp [m]; field_simp
    apply Finset.sum_lt_sum
    · intro i hi
      rw [← iden]; exact mul_le_mul_of_nonneg_left (point i).le (mul_nonneg (hn i hi) (pow_nonneg tp.le _))
    · obtain ⟨i,hi,ha⟩ := hnz
      exact ⟨i,hi,iden i ▸ mul_lt_mul_of_pos_left (point i) (mul_pos ha (pow_pos tp _))⟩
  have rhsSum : ∑ i ∈ s, m i*rhs i = (b.d:ℝ)*((∑ i ∈ s, m i*i) - (∑ i ∈ s, m i)*μ) +
      b.e*((∑ i ∈ s, m i)*(b.A*μ)-(∑ i ∈ s, m i*((i:ℝ)-μ)^2)) := by
    simp only [Finset.sum_mul, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; dsimp [rhs]; ring
  rw [rhsSum,hmean,sub_self,mul_zero,zero_add] at pos
  have strict := lt_of_le_of_lt (mul_nonneg epos (sub_nonneg.mpr hvar)) pos
  have expand : ∑ i ∈ s, a i*(b.numerator i:ℝ) =
      (∑ i ∈ s, a i*i.choose b.k) - (b.w:ℝ)*(∑ i ∈ s, a i*i.choose (b.k-1)) -
        (1-(b.w:ℝ))*(∑ i ∈ s, a i*i.choose (b.k+1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    unfold RankBox.numerator; push_cast; ring
  rw [expand] at strict
  linarith

theorem low_rank_shift_gap (P : ℕ[X]) {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ}
    (lo : 4/3 ≤ t) (hi : t ≤ 10/3) (tune : (t-1)/t*mean t P = k)
    (bound : ∀ b ∈ rankBoxes k, (b.lo:ℝ) ≤ t → t ≤ b.hi → variance t P ≤ b.A*mean t P) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, let c := (P.comp (X+1)).coeff
      w*c (k-1)+(1-w)*c (k+1) < c k := by
  obtain ⟨b,mem,valid,rfl,bl,bh⟩ := rank_boxes_cover hk lo hi
  have tp : 0 < t := by linarith
  have ne : P ≠ 0 := by
    rintro rfl
    simp [mean,first] at tune
    have hz : b.k = 0 := by exact_mod_cast tune.symm
    simp [hz] at hk
  have zp := partition_pos_of_ne_zero ne tp
  have mu : (b.k:ℝ)*t/(t-1) = mean t P := by
    apply (div_eq_iff (by linarith : t-1 ≠ 0)).mpr
    field_simp at tune; linarith only [tune]
  have st := box_shift_gap b valid P.support (fun i => (P.coeff i:ℝ)) (fun _ _ => by positivity)
    (by obtain ⟨i,hi⟩ := support_nonempty.mpr ne
        exact ⟨i,hi,by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hi)⟩) bl bh
  dsimp only at st
  rw [mu] at st
  have firstEq : first t P = Z t P*mean t P := by unfold mean; field_simp
  have secEq := centered_sum P t zp.ne'
  specialize st (by simpa only [first_sum, partition_sum, mass] using firstEq)
    (by have h := secEq.trans_le (mul_le_mul_of_nonneg_left (bound b mem bl bh) zp.le)
        simpa only [partition_sum, mass] using h)
  refine ⟨b.w,⟨by exact_mod_cast valid.2.2.2.2.1, by exact_mod_cast valid.2.2.2.2.2.1⟩,?_⟩
  simp only [ZZUnimodality.coeff_shift, Nat.cast_sum, Nat.cast_mul]
  exact st

end ZZCatacondensedUnimod
