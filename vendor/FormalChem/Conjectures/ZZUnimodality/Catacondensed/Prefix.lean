import Conjectures.ZZUnimodality.Catacondensed.Moments

namespace ZZCatacondensedUnimod
open Polynomial ZZUnimodalityProof Set

private theorem covariance (s : Finset ℕ) (a f : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : Monotone f) :
    (∑ i ∈ s, a i*i) * (∑ j ∈ s, a j*f j) ≤
      (∑ i ∈ s, a i) * ∑ j ∈ s, a j*j*f j := by
  let g (i j : ℕ) := a i*a j*((i:ℝ)-j)*(f i-f j)
  have nonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, g i j := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    unfold g; rw [mul_assoc]
    apply mul_nonneg (mul_nonneg (ha _) (ha _))
    rcases le_total i j with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)) (sub_nonpos.mpr (hf h))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (sub_nonneg.mpr (hf h))
  have eq : ∑ i ∈ s, ∑ j ∈ s, g i j =
      2*((∑ i ∈ s, a i)*(∑ j ∈ s, a j*j*f j) -
        (∑ i ∈ s, a i*i)*(∑ j ∈ s, a j*f j)) := by
    have symm : (∑ i ∈ s, a i*i*f i)*(∑ j ∈ s, a j) = (∑ i ∈ s, a i)*(∑ j ∈ s, a j*j*f j) := mul_comm ..
    have symm' : (∑ i ∈ s, a i*f i)*(∑ j ∈ s, a j*j) = (∑ i ∈ s, a i*i)*(∑ j ∈ s, a j*f j) := mul_comm ..
    calc
      _ = (∑ i ∈ s, a i*i*f i)*(∑ j ∈ s, a j) - (∑ i ∈ s, a i*i)*(∑ j ∈ s, a j*f j) -
          (∑ i ∈ s, a i*f i)*(∑ j ∈ s, a j*j) + (∑ i ∈ s, a i)*(∑ j ∈ s, a j*j*f j) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        unfold g; ring
      _ = _ := by rw [symm,symm']; ring
  linarith

theorem shifted_mean_prefix_bound (P : ℕ[X]) (k : ℕ) :
    let b := (P.comp (X+1)).coeff
    (mean 1 P-k)*(b k : ℝ) ≤ (k+1 : ℝ)*b (k+1) := by
  dsimp only
  by_cases hP : P = 0
  · simp [hP]
  let a (i : ℕ) : ℝ := P.coeff i
  let f (i : ℕ) : ℝ := i.choose k
  have cov := covariance P.support a f (fun _ => by dsimp [a]; positivity)
    (fun _ _ h => by dsimp [f]; exact_mod_cast Nat.choose_le_choose k h)
  have zpos := partition_pos_of_ne_zero hP (by norm_num : 0 < (1:ℝ))
  have z : Z 1 P = ∑ i ∈ P.support, a i := by simp [partition_sum,mass,a]
  have num : first 1 P = ∑ i ∈ P.support, a i*i := by simp [first_sum,mass,a]
  have ch (r : ℕ) : (((P.comp (X+1)).coeff r):ℝ) = ∑ i ∈ P.support, a i*i.choose r := by
    rw [ZZUnimodality.coeff_shift]; push_cast; rfl
  have bin (i : ℕ) : (i:ℝ)*f i = (k+1 : ℝ)*i.choose (k+1)+k*f i := by
    by_cases h : k ≤ i
    · have eq := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq i k)
      push_cast [Nat.cast_sub h] at eq
      dsimp [f]; linarith only [eq]
    · have z₁ := Nat.choose_eq_zero_of_lt (by omega : i < k)
      have z₂ := Nat.choose_eq_zero_of_lt (by omega : i < k+1)
      simp [f,z₁,z₂]
  have total : ∑ i ∈ P.support, a i*i*f i =
      (k+1 : ℝ)*((P.comp (X+1)).coeff (k+1)) + k*((P.comp (X+1)).coeff k : ℝ) := by
    simp only [ch, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    linear_combination a i * bin i
  rw [← z, ← num, total] at cov
  change first 1 P * (∑ i ∈ P.support, a i*(i.choose k : ℝ)) ≤ _ at cov
  rw [← ch] at cov
  unfold mean
  field_simp [zpos.ne']
  nlinarith only [cov]

theorem mean_div_antitone (P : ℕ[X]) (hp : P ≠ 0) {l h : ℝ} (hl : 0 < l)
    (bound : ∀ t ∈ Icc l h, variance t P ≤ mean t P) :
    AntitoneOn (fun t => mean t P/t) (Icc l h) := by
  have der t (ht : t ∈ Icc l h) :
      HasDerivAt (fun x => mean x P/x) ((variance t P-mean t P)/t^2) t := by
    have pos := hl.trans_le ht.1
    apply ((mean_deriv P pos (partition_pos_of_ne_zero hp pos).ne').div (hasDerivAt_id t) pos.ne').congr_deriv
    dsimp; field_simp
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(der t (interior_subset ht)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound _ (interior_subset ht))) (sq_nonneg _)

theorem shifted_mean_ratio (P : ℕ[X]) (k : ℕ)
    (den : 0 < (P.comp (X+1)).coeff k) :
    let b := (P.comp (X+1)).coeff
    mean 1 P-k ≤ (k+1 : ℝ)*b (k+1)/b k :=
  (le_div_iff₀ (by exact_mod_cast den)).mpr (shifted_mean_prefix_bound P k)

theorem marked_prefix_upper (P : ℕ[X]) (hp : P ≠ 0)
    (bound : ∀ t ∈ Icc (1:ℝ) (4/3), variance t P ≤ mean t P) :
    mean (4/3) P/4 ≤ mean 1 P/3 := by
  have anti := mean_div_antitone P hp (by norm_num : 0 < (1:ℝ)) bound
    (a := 1) (b := 4/3) (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  norm_num at anti
  linarith

theorem marked_prefix_strict (P : ℕ[X]) (hp : P ≠ 0)
    (bound : ∀ t ∈ Icc (1:ℝ) (4/3), variance t P ≤ mean t P) (k : ℕ)
    (hk : (k+1 : ℝ) ≤ mean (4/3) P/4) :
    (P.comp (X+1)).coeff k < (P.comp (X+1)).coeff (k+1) := by
  have mu : 3*(k+1 : ℝ) ≤ mean 1 P := by linarith only [hk, marked_prefix_upper P hp bound]
  have zp := partition_pos_of_ne_zero hp (by norm_num : 0 < (1:ℝ))
  have deg : mean 1 P ≤ P.natDegree := by
    rw [mean, div_le_iff₀ zp, first_sum, partition_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    rw [mul_comm (P.natDegree : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_natDegree_of_mem_supp i hi)
      (by simp [mass])
  have kdeg : k ≤ P.natDegree := by exact_mod_cast (show (k:ℝ) ≤ P.natDegree by linarith)
  have bp : 0 < (P.comp (X+1)).coeff k := by
    rw [ZZUnimodality.coeff_shift]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨P.natDegree, natDegree_mem_support_of_ne_zero hp,
      Nat.mul_pos (Nat.pos_of_ne_zero (by simpa using hp)) (Nat.choose_pos kdeg)⟩
  have mul := mul_le_mul_of_nonneg_right mu (by positivity : (0:ℝ) ≤ (P.comp (X+1)).coeff k)
  have step := shifted_mean_prefix_bound P k
  have pos : (0:ℝ) < (P.comp (X+1)).coeff k := by exact_mod_cast bp
  by_contra! bad
  have rev := mul_le_mul_of_nonneg_left (by exact_mod_cast bad :
      ((P.comp (X+1)).coeff (k+1) : ℝ) ≤ (P.comp (X+1)).coeff k) (by positivity : (0:ℝ) ≤ k+1)
  dsimp only at step
  nlinarith only [mul,step,pos,rev,mul_nonneg (by positivity : (0:ℝ) ≤ k) pos.le]

end ZZCatacondensedUnimod
