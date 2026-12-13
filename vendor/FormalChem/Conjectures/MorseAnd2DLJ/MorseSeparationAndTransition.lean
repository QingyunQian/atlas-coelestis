import Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel
import Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Three-dimensional Morse witnesses and general Morse energy identities. -/

open scoped BigOperators Topology
open Set

namespace MorseSeparationAndTransition

open GeneralSoundnessKernel
open GeneralRigidityUniqueness (Stationary GlobalMinimizer)

noncomputable section

variable {d N : ℕ}

def morseU (rho r : ℝ) : ℝ := Real.exp (rho * (1 - r))

def morsePair (rho r : ℝ) : ℝ := (morseU rho r - 1) ^ 2 - 1

def morseEnergy (rho : ℝ) (d N : ℕ) (X : Config d N) : ℝ :=
  energy (morsePair rho) X

abbrev RigidPermEquiv (X Y : Config d N) : Prop :=
  GeneralRigidityUniqueness.congruent X Y

theorem morsePair_ge_neg_one (rho r : ℝ) : -1 ≤ morsePair rho r := by
  unfold morsePair
  linarith only [sq_nonneg (morseU rho r - 1)]

theorem morsePair_eq_neg_one_iff {rho r : ℝ} (hρ : 0 < rho) :
    morsePair rho r = -1 ↔ r = 1 := by
  unfold morsePair
  constructor
  · intro h
    have hsq : (morseU rho r - 1) ^ 2 = 0 := by linarith only [h]
    have hu : morseU rho r = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hz : rho * (1 - r) = 0 := Real.exp_injective (by simpa only [Real.exp_zero] using (show Real.exp (rho * (1 - r)) = 1 from hu))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hρ.ne')).symm
  · rintro rfl
    simp [morseU]

private theorem morseU_strictAnti {rho : ℝ} (hρ : 0 < rho) : StrictAnti (morseU rho) :=
  fun _ _ hab => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) hρ)

theorem morsePair_strictAntiOn {rho : ℝ} (hρ : 0 < rho) :
    StrictAntiOn (morsePair rho) (Ioc 0 1) := by
  intro a _ b hb hab
  have hu := morseU_strictAnti hρ hab
  have hb' : 1 ≤ morseU rho b := by
    simpa [morseU] using (Real.one_le_exp (mul_nonneg hρ.le (sub_nonneg.mpr hb.2)))
  exact sub_lt_sub_right
    (pow_lt_pow_left₀ (sub_lt_sub_right hu 1) (sub_nonneg.mpr hb') (by decide : 2 ≠ 0)) 1

theorem morsePair_strictMonoOn {rho : ℝ} (hρ : 0 < rho) :
    StrictMonoOn (morsePair rho) (Ici 1) := by
  intro a ha b _ hab
  have hu := morseU_strictAnti hρ hab
  have ha' : morseU rho a ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.le (sub_nonpos.mpr ha))
  have hs := pow_lt_pow_left₀ (sub_lt_sub_left hu 1) (sub_nonneg.mpr ha') (by decide : 2 ≠ 0)
  unfold morsePair
  nlinarith only [hs]

private theorem morseU_hasDerivAt (rho r : ℝ) :
    HasDerivAt (morseU rho) (-rho * morseU rho r) r := by
  have h := (((hasDerivAt_id r).const_sub 1).const_mul rho).exp
  change HasDerivAt (fun x => Real.exp (rho * (1 - x))) _ r
  simpa [morseU, mul_comm] using h

theorem morseU_sq_hasDerivAt (rho q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t => morseU rho (Real.sqrt t))
      (-(rho / (2 * Real.sqrt q)) * morseU rho (Real.sqrt q)) q := by
  convert (morseU_hasDerivAt rho (Real.sqrt q)).comp q (Real.hasDerivAt_sqrt hq.ne') using 1 <;> first | rfl | ring

private theorem morseU_sq_deriv_hasDerivAt (rho q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t => -(rho / (2 * Real.sqrt t)) * morseU rho (Real.sqrt t))
      (rho * (rho * Real.sqrt q + 1) / (4 * Real.sqrt q ^ 3) * morseU rho (Real.sqrt q)) q := by
  have hs := Real.hasDerivAt_sqrt hq.ne'
  have hden : 2 * Real.sqrt q ≠ 0 := by positivity
  have h := (((hasDerivAt_const q rho).div (hs.const_mul 2) hden).neg).mul
    (morseU_sq_hasDerivAt rho q hq)
  convert h using 1
  change _ = -((0 * (2 * Real.sqrt q) - rho * (2 * (1 / (2 * Real.sqrt q)))) /
    (2 * Real.sqrt q) ^ 2) * morseU rho (Real.sqrt q) +
      (-(rho / (2 * Real.sqrt q))) * (-(rho / (2 * Real.sqrt q)) * morseU rho (Real.sqrt q))
  field_simp
  ring

theorem morseU_sq_second_deriv (rho q : ℝ) (hq : 0 < q) :
    deriv (deriv (fun t => morseU rho (Real.sqrt t))) q =
      rho * (rho * Real.sqrt q + 1) / (4 * Real.sqrt q ^ 3) * morseU rho (Real.sqrt q) := by
  have hEq : (fun t => -(rho / (2 * Real.sqrt t)) * morseU rho (Real.sqrt t)) =ᶠ[𝓝 q]
      deriv (fun t => morseU rho (Real.sqrt t)) :=
    (lt_mem_nhds hq).mono fun t ht => (morseU_sq_hasDerivAt rho t ht).deriv.symm
  exact ((morseU_sq_deriv_hasDerivAt rho q hq).congr_of_eventuallyEq hEq.symm).deriv

theorem morseU_sq_second_deriv_pos {rho q : ℝ} (hρ : 0 < rho) (hq : 0 < q) :
    0 < deriv (deriv (fun t => morseU rho (Real.sqrt t))) q := by
  rw [morseU_sq_second_deriv rho q hq]
  unfold morseU
  positivity

theorem morseU_sq_strictConvexOn {rho : ℝ} (hρ : 0 < rho) :
    StrictConvexOn ℝ (Ioi 0) (fun t => morseU rho (Real.sqrt t)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ (fun _ hq => ?_)
  · unfold morseU
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (rho * (1 - Real.sqrt t))).continuousOn
  · exact morseU_sq_second_deriv_pos hρ hq

private theorem exp_taylor_abs_bound {y : ℝ} {n : ℕ} (hy : |y| ≤ 1) (hn : 0 < n) :
    |Real.exp y - ∑ j ∈ Finset.range n, y ^ j / (j.factorial : ℝ)| ≤
      2 * |y| ^ n / (n.factorial : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by positivity
  refine (Real.exp_bound hy hn).trans ?_
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) ≤ 2 / n.factorial := by
    apply (div_le_div_iff₀ (mul_pos hf hn') hf).2
    have hm := mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ 2 * n by linarith) hf.le
    nlinarith only [hm]
  simpa only [Nat.cast_succ, ← mul_div_assoc, mul_comm (2 : ℝ)] using
    mul_le_mul_of_nonneg_left hratio (show 0 ≤ |y| ^ n by positivity)

theorem exp_taylor_lower_bound {y : ℝ} (hy : 0 ≤ y) (M : ℕ) :
    0 ≤ Real.exp y - ∑ j ∈ Finset.range (M + 1), y ^ j / (j.factorial : ℝ) :=
  sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hy _)

theorem exp_taylor_upper_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) (M : ℕ) :
    Real.exp y - (∑ j ∈ Finset.range (M + 1), y ^ j / (j.factorial : ℝ)) ≤
      2 * y ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have habs : |y| ≤ 1 := by rw [abs_of_nonneg hy]; linarith only [hy']
  have h := exp_taylor_abs_bound (n := M + 1) habs (Nat.succ_pos M)
  rw [abs_of_nonneg hy] at h
  exact (le_abs_self _).trans h

def morseDistance (X : Config d N) (i j : Fin N) : ℝ := Real.sqrt (sqDist X i j)

private theorem sqDist_symm (X : Config d N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  unfold sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem distance_symm (X : Config d N) (i j : Fin N) :
    morseDistance X i j = morseDistance X j i := congrArg Real.sqrt (sqDist_symm X i j)

private theorem distance_sq (X : Config d N) (i j : Fin N) :
    morseDistance X i j ^ 2 = sqDist X i j :=
  Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg (X i a - X j a))

private theorem distance_pos {X : Config d N} (hX : CollisionFree X)
    {i j : Fin N} (hij : i ≠ j) : 0 < morseDistance X i j :=
  Real.sqrt_pos_of_pos (hX i j hij)

theorem morse4_global_min_and_unique {rho : ℝ} (hρ : 0 < rho) (X : Config 3 4) :
    -6 ≤ morseEnergy rho 3 4 X ∧
      (morseEnergy rho 3 4 X = -6 ↔ ∀ i j, i ≠ j → Real.sqrt (sqDist X i j) = 1) := by
  let s := unorderedPairs 4
  let f (p : Fin 4 × Fin 4) := morsePair rho (morseDistance X p.1 p.2) + 1
  have hsum : ∑ p ∈ s, f p = morseEnergy rho 3 4 X + 6 := by
    have hcard : (unorderedPairs 4).card = 6 := (unordered_pairs_card 4).trans (by decide)
    norm_num [s, f, morseDistance, morseEnergy, energy, pairEnergy, Finset.sum_add_distrib, hcard]
  have hnonneg : ∀ p ∈ s, 0 ≤ f p := fun p _ => by
    dsimp [f]
    linarith only [morsePair_ge_neg_one rho (morseDistance X p.1 p.2)]
  have hzero (p : Fin 4 × Fin 4) : f p = 0 ↔ morseDistance X p.1 p.2 = 1 := by
    rw [← morsePair_eq_neg_one_iff hρ]
    dsimp [f]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · have := Finset.sum_nonneg hnonneg
    rw [hsum] at this
    linarith only [this]
  · have hE : morseEnergy rho 3 4 X = -6 ↔ ∑ p ∈ s, f p = 0 := by
      rw [hsum]
      constructor <;> intro h <;> linarith only [h]
    rw [hE, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    constructor
    · intro h i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hzero (i, j)).mp (h (i, j) (by simp [s, unorderedPairs, hlt]))
      · rw [show Real.sqrt (sqDist X i j) = morseDistance X i j from rfl, distance_symm X i j]
        exact (hzero (j, i)).mp (h (j, i) (by simp [s, unorderedPairs, hgt]))
    · intro h p hp
      exact (hzero p).mpr (h p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))

/-- Four alternating vertices of a cube with edge length one over the square root of two. -/
def morse4Tetrahedron : Config 3 4 :=
  let vertices : Config 3 4 := ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
  fun i a => vertices i a / Real.sqrt 2

private theorem morse4Tetrahedron_distance (i j : Fin 4) (hij : i ≠ j) :
    sqDist morse4Tetrahedron i j = 1 := by
  fin_cases i <;> fin_cases j <;> first
  | exact (hij rfl).elim
  | norm_num [sqDist, morse4Tetrahedron, Fin.sum_univ_three]

theorem morse4_tetrahedron_attains {rho : ℝ} (hρ : 0 < rho) :
    CollisionFree morse4Tetrahedron ∧ morseEnergy rho 3 4 morse4Tetrahedron = -6 := by
  refine ⟨fun i j hij => ?_, (morse4_global_min_and_unique hρ _).2.mpr (fun i j hij => ?_)⟩
  · rw [morse4Tetrahedron_distance i j hij]
    norm_num
  · rw [morse4Tetrahedron_distance i j hij, Real.sqrt_one]

private theorem split_pair_sum (F : Fin N → Fin N → ℝ)
    (hF : ∀ a b, F a b = F b a) (i : Fin N) :
    (∑ p ∈ unorderedPairs N, F p.1 p.2) =
      (∑ p ∈ retainedPairs {i}, F p.1 p.2) + ∑ j ∈ Finset.univ.erase i, F i j := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
    (fun p => p.1 ∉ ({i} : Finset (Fin N)) ∧ p.2 ∉ ({i} : Finset (Fin N)))
    (fun p => F p.1 p.2)
  rw [← hsplit]
  congr 1
  change (∑ p ∈ incidentPairs {i}, F p.1 p.2) = ∑ j ∈ Finset.univ.erase i, F i j
  symm
  let edge (j : Fin N) := if i < j then (i, j) else (j, i)
  let other (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) :
      p ∈ incidentPairs {i} ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    simp only [incidentPairs, unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_and_or, not_not]
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [edge, not_lt_of_gt h, hmem, h]
    · simp [edge, hmem, h]
  · intro p hp
    rcases (hmem p).1 hp with ⟨hlt, h | h⟩
    · simpa [other, h] using (ne_of_gt (h ▸ hlt))
    · have hne := ne_of_lt (h ▸ hlt)
      simp [other, hne]
  · intro j hj
    have hne := Finset.ne_of_mem_erase hj
    by_cases h : i < j <;> simp [edge, other, h, hne]
  · rintro ⟨a, b⟩ hp
    rcases (hmem (a, b)).1 hp with ⟨hlt, h | h⟩
    · change a = i at h
      subst a
      simp [edge, other, hlt]
    · change b = i at h
      subst b
      change a < i at hlt
      simp [edge, other, not_lt_of_gt hlt, ne_of_lt hlt]
  · intro j _
    by_cases h : i < j <;> simp [edge, h, hF i j]

theorem morse_sublevel_star_budget_rmin (rho : ℝ) (X : Config d N) (U Lprev : ℝ)
    (hU : morseEnergy rho d N X ≤ U) (i j : Fin N) (hij : i ≠ j)
    (hL : Lprev ≤ retainedEnergy (morsePair rho) X {i}) :
    morsePair rho (morseDistance X i j) ≤ (N : ℝ) - 1 + U - Lprev - 1 := by
  let f (a b : Fin N) := morsePair rho (morseDistance X a b)
  have hsymm (a b : Fin N) : f a b = f b a := congrArg (morsePair rho) (distance_symm X a b)
  have hsplit : morseEnergy rho d N X = retainedEnergy (morsePair rho) X {i} +
      ∑ k ∈ Finset.univ.erase i, f i k := split_pair_sum f hsymm i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  let rest := (Finset.univ.erase i).erase j
  have hcard : rest.card + 2 = N := by
    have hi' := Finset.card_erase_add_one (Finset.mem_univ i)
    have hj' := Finset.card_erase_add_one hj
    rw [Finset.card_univ, Fintype.card_fin] at hi'
    dsimp [rest]
    omega
  have hcast : (rest.card : ℝ) + 2 = N := by exact_mod_cast hcard
  have hrest : -(rest.card : ℝ) ≤ ∑ k ∈ rest, f i k := by
    simpa using Finset.sum_le_sum (s := rest) (f := fun _ => (-1 : ℝ))
      (fun k _ => morsePair_ge_neg_one rho (morseDistance X i k))
  rw [hsplit, ← Finset.sum_erase_add _ (f i) hj] at hU
  change f i j ≤ _
  linarith only [hU, hL, hrest, hcast]

def morseGamma (rho r : ℝ) : ℝ := (morseU rho r ^ 2 - morseU rho r) / r

private def displacement (X : Config d N) (i j : Fin N) : Fin d → ℝ :=
  fun a => X j a - X i a

private theorem morsePair_hasDerivAt (rho r : ℝ) :
    HasDerivAt (morsePair rho) (-2 * rho * (morseU rho r ^ 2 - morseU rho r)) r := by
  have h := (((morseU_hasDerivAt rho r).sub_const 1).pow 2).sub_const 1
  change HasDerivAt (fun t => (morseU rho t - 1) ^ 2 - 1) _ r
  convert h using 1
  ring

private theorem sqDist_line_hasDerivAt (X D : Config d N) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => sqDist (X + t • D) i j)
      (2 * coordDot (displacement X i j) (displacement D i j)) 0 := by
  unfold sqDist coordDot displacement
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro a _
  have h (k : Fin N) := (((hasDerivAt_id (0 : ℝ)).mul_const (D k a)).const_add (X k a))
  have hs := ((h i).sub (h j)).pow 2
  change HasDerivAt (fun t : ℝ => ((X i a + t * D i a) - (X j a + t * D j a)) ^ 2) _ 0
  convert hs using 1 <;> first | rfl | (simp; ring)

set_option maxHeartbeats 800000 in
private theorem morseEnergy_line_hasDerivAt (rho : ℝ) (X D : Config d N)
    (hX : CollisionFree X) :
    HasDerivAt (fun t : ℝ => morseEnergy rho d N (X + t • D))
      (-2 * rho * ∑ p ∈ unorderedPairs N,
        morseGamma rho (morseDistance X p.1 p.2) *
          coordDot (displacement X p.1 p.2) (displacement D p.1 p.2)) 0 := by
  unfold morseEnergy energy pairEnergy
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro p hp
  have hpos := hX p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  have hq := sqDist_line_hasDerivAt X D p.1 p.2
  have hq0 : sqDist (X + (0 : ℝ) • D) p.1 p.2 = sqDist X p.1 p.2 := by simp
  have hr := hq.sqrt (by rw [hq0]; exact hpos.ne')
  have h := (morsePair_hasDerivAt rho (Real.sqrt (sqDist (X + (0 : ℝ) • D) p.1 p.2))).comp 0 hr
  rw [hq0] at h
  convert h using 1 <;> first | rfl | (unfold morseGamma morseDistance; ring)

private theorem morse_stationary_direction_zero {rho : ℝ} (hρ : 0 < rho) (X D : Config d N)
    (hX : CollisionFree X) (hstat : Stationary (morseEnergy rho d N) X) :
    (∑ p ∈ unorderedPairs N, morseGamma rho (morseDistance X p.1 p.2) *
      coordDot (displacement X p.1 p.2) (displacement D p.1 p.2)) = 0 := by
  have hline : HasDerivAt (fun t : ℝ => X + t • D) D 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add X)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hstat.1.hasFDerivAt hline
    (show X = X + (0 : ℝ) • D by simp)
  rw [hstat.2] at hcomp
  have hv := (morseEnergy_line_hasDerivAt rho X D hX).unique hcomp
  have hz : (-2 * rho) * _ = (0 : ℝ) := hv.trans rfl
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

private theorem dot_displacement_self (X : Config d N) (i j : Fin N) :
    coordDot (displacement X i j) (displacement X i j) = sqDist X i j := by
  unfold coordDot displacement sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem morse_stationary_virial_zero {rho : ℝ} (hρ : 0 < rho) (X : Config d N)
    (hX : CollisionFree X) (hstat : Stationary (morseEnergy rho d N) X) :
    (∑ p ∈ unorderedPairs N, morseDistance X p.1 p.2 *
      (morseU rho (morseDistance X p.1 p.2) ^ 2 - morseU rho (morseDistance X p.1 p.2))) = 0 := by
  rw [← morse_stationary_direction_zero hρ X X hX hstat]
  apply Finset.sum_congr rfl
  intro p hp
  rw [dot_displacement_self, ← distance_sq, morseGamma]
  have hr := distance_pos hX (ne_of_lt (Finset.mem_filter.mp hp).2)
  field_simp [hr.ne']

theorem morse_stationary_axial_force_balance {rho : ℝ} (hρ : 0 < rho) (X : Config d N)
    (hX : CollisionFree X) (hstat : Stationary (morseEnergy rho d N) X)
    (i j : Fin N) (hij : i ≠ j) :
    morseGamma rho (morseDistance X i j) * morseDistance X i j ^ 2 +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        morseGamma rho (morseDistance X i k) *
          coordDot (fun a => X j a - X i a) (fun a => X k a - X i a) = 0 := by
  classical
  let D : Config d N := fun k a => if k = i then displacement X i j a else 0
  let F (a b : Fin N) := morseGamma rho (morseDistance X a b) *
    coordDot (displacement X a b) (displacement D a b)
  have hsym (a b : Fin N) : F a b = F b a := by
    dsimp [F]
    rw [distance_symm X a b]
    congr 1
    unfold coordDot displacement
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hsum : (∑ p ∈ unorderedPairs N, F p.1 p.2) = 0 :=
    morse_stationary_direction_zero hρ X D hX hstat
  have hretained : (∑ p ∈ retainedPairs {i}, F p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    have h1 : p.1 ≠ i := by simpa using hn.1
    have h2 : p.2 ≠ i := by simpa using hn.2
    simp [F, coordDot, displacement, D, h1, h2]
  let A (k : Fin N) := morseGamma rho (morseDistance X i k) *
    coordDot (displacement X i j) (displacement X i k)
  have hterm (k : Fin N) (hk : k ∈ Finset.univ.erase i) : F i k = -A k := by
    have hne := Finset.ne_of_mem_erase hk
    simp only [F, A, coordDot, displacement, D, hne, ite_false, ite_true]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [split_pair_sum F hsym i, hretained, zero_add,
    Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_eq_zero] at hsum
  rw [← Finset.sum_erase_add _ A (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)] at hsum
  have hself : A j = morseGamma rho (morseDistance X i j) * morseDistance X i j ^ 2 := by
    simp only [A, dot_displacement_self, distance_sq]
  rw [hself, add_comm] at hsum
  exact hsum

private abbrev IntegerPoints := Fin 8 → Fin 3 → ℤ

private def d2dPoints : IntegerPoints :=
  ![![-41899260, 39574807, -30188054], ![-31857831, -322776, 56727474],
    ![50933057, 52830512, -50132895], ![14618670, 79988052, 35871334],
    ![-72461123, -49205469, -15058350], ![6909396, -83613094, 29319911],
    ![14448011, -34952378, -52939760], ![59309080, -4299653, 26400339]]

private def csPoints : IntegerPoints :=
  ![![-33850075, 15704187, -49832908], ![-34208558, -80120588, -23323997],
    ![41650230, -42671288, -77403444], ![-64163527, -9578104, 41217085],
    ![32351670, -19861488, 18797096], ![-6496202, 71447333, 27579418],
    ![59033591, 50889233, -45374706], ![5682870, 14190714, 108341456]]

private def rationalConfig (P : IntegerPoints) : Config 3 8 :=
  fun i a => (P i a : ℝ) / 100000000

/-- Coordinates of the D₂d entry at rho = 3 in the landscape survey, rounded to eight decimals. -/
def Y_D2d_3 : Config 3 8 := rationalConfig d2dPoints

/-- Coordinates of the Cₛ entry at rho = 6 in the landscape survey, rounded to eight decimals. -/
def Y_Cs_6 : Config 3 8 := rationalConfig csPoints

private def sqNumerator (P : IntegerPoints) (i j : Fin 8) : ℕ :=
  (∑ a : Fin 3, (P i a - P j a) ^ 2).toNat

private theorem sqDist_rationalConfig (P : IntegerPoints) (i j : Fin 8) :
    sqDist (rationalConfig P) i j = (sqNumerator P i j : ℝ) / 100000000 ^ 2 := by
  have hn : 0 ≤ ∑ a : Fin 3, (P i a - P j a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Int.cast_natCast, sqNumerator, Int.toNat_of_nonneg hn]
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_sub, sqDist, rationalConfig, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [← sub_div, div_pow]

private theorem rationalConfig_collisionFree (P : IntegerPoints)
    (hP : ∀ i j, i ≠ j → 0 < sqNumerator P i j) : CollisionFree (rationalConfig P) := by
  intro i j hij
  rw [sqDist_rationalConfig]
  have h : 0 < (sqNumerator P i j : ℝ) := by exact_mod_cast hP i j hij
  positivity

theorem morse8_witnesses_collisionFree : CollisionFree Y_D2d_3 ∧ CollisionFree Y_Cs_6 :=
  ⟨rationalConfig_collisionFree d2dPoints (by decide +kernel),
    rationalConfig_collisionFree csPoints (by decide +kernel)⟩

private def radiusEndpoints (q : ℕ) : ℚ × ℚ :=
  (q.sqrt / (100000000 : ℚ), (q.sqrt + 1 : ℕ) / (100000000 : ℚ))

private theorem radiusEndpoints_sound (q : ℕ) :
    ((radiusEndpoints q).1 : ℝ) ≤ Real.sqrt ((q : ℝ) / 100000000 ^ 2) ∧
      Real.sqrt ((q : ℝ) / 100000000 ^ 2) ≤ ((radiusEndpoints q).2 : ℝ) := by
  have hLo : (q.sqrt : ℝ) ^ 2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  have hHi : (q : ℝ) ≤ (q.sqrt + 1 : ℕ) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' q).le
  constructor
  · apply Real.le_sqrt_of_sq_le
    push_cast [radiusEndpoints, div_pow]
    exact div_le_div_of_nonneg_right hLo (by positivity)
  · apply Real.sqrt_le_iff.mpr
    push_cast [radiusEndpoints, div_pow] at hHi ⊢
    exact ⟨by positivity, div_le_div_of_nonneg_right hHi (by positivity)⟩

private def expSeries6 (y : ℚ) : ℚ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720

private theorem expSeries6_cast (y : ℚ) :
    (expSeries6 y : ℝ) = ∑ j ∈ Finset.range 7, (y : ℝ) ^ j / (j.factorial : ℝ) := by
  push_cast [expSeries6]
  norm_num [Finset.sum_range_succ, Nat.factorial]

private def expEndpoints (y : ℚ) : ℚ × ℚ :=
  let error := 2 * |y| ^ 7 / 5040
  ((max 0 (expSeries6 y - error)) ^ 8, (expSeries6 y + error) ^ 8)

/-- The input is the exponent divided by eight. The final power undoes this reduction. -/
private theorem expEndpoints_sound (y : ℚ) (hy : |y| ≤ 1) :
    ((expEndpoints y).1 : ℝ) ≤ Real.exp (8 * (y : ℝ)) ∧
      Real.exp (8 * (y : ℝ)) ≤ ((expEndpoints y).2 : ℝ) := by
  have h := exp_taylor_abs_bound (n := 7) (y := y) (by exact_mod_cast hy) (by decide)
  norm_num [Nat.factorial, ← expSeries6_cast] at h
  rw [abs_le] at h
  have hlo : max 0 ((expSeries6 y : ℝ) - 2 * |(y : ℝ)| ^ 7 / 5040) ≤ Real.exp y :=
    max_le (Real.exp_pos _).le (by linarith only [h.1])
  have hhi : Real.exp y ≤ (expSeries6 y : ℝ) + 2 * |(y : ℝ)| ^ 7 / 5040 := by
    linarith only [h.2]
  rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.exp_nat_mul]
  push_cast [expEndpoints]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) hlo 8,
    pow_le_pow_left₀ (Real.exp_nonneg _) hhi 8⟩

private def exponentEndpoints (rho : ℚ) (q : ℕ) : ℚ × ℚ :=
  (rho * (1 - (radiusEndpoints q).2) / 8, rho * (1 - (radiusEndpoints q).1) / 8)

private def rationalPairBounds (rho : ℚ) (q : ℕ) : ℚ × ℚ :=
  let e := exponentEndpoints rho q
  let lo := (expEndpoints e.1).1
  let hi := (expEndpoints e.2).2
  ((max 0 (max (lo - 1) (1 - hi))) ^ 2 - 1, (max (hi - 1) (1 - lo)) ^ 2 - 1)

private theorem rationalPairBounds_sound (rho : ℚ) (q : ℕ) (hρ : 0 ≤ rho)
    (hlo : |(exponentEndpoints rho q).1| ≤ 1) (hhi : |(exponentEndpoints rho q).2| ≤ 1) :
    ((rationalPairBounds rho q).1 : ℝ) ≤ morsePair rho (Real.sqrt ((q : ℝ) / 100000000 ^ 2)) ∧
      morsePair rho (Real.sqrt ((q : ℝ) / 100000000 ^ 2)) ≤ ((rationalPairBounds rho q).2 : ℝ) := by
  let r := Real.sqrt ((q : ℝ) / 100000000 ^ 2)
  let u := morseU rho r
  let lo : ℝ := ((expEndpoints (exponentEndpoints rho q).1).1 : ℚ)
  let hi : ℝ := ((expEndpoints (exponentEndpoints rho q).2).2 : ℚ)
  have hρ' : (0 : ℝ) ≤ rho := by exact_mod_cast hρ
  have hr := radiusEndpoints_sound q
  have hlu : lo ≤ u := by
    refine (expEndpoints_sound _ hlo).1.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [r]
    push_cast [exponentEndpoints]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hr.2 1) hρ'
    linarith only [h]
  have huh : u ≤ hi := by
    refine (Real.exp_le_exp.mpr ?_).trans (expEndpoints_sound _ hhi).2
    dsimp only [r]
    push_cast [exponentEndpoints]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 1) hρ'
    linarith only [h]
  have hl : max 0 (max (lo - 1) (1 - hi)) ≤ |u - 1| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · exact (sub_le_sub_right hlu 1).trans (le_abs_self _)
    · exact (by linarith only [huh, neg_le_abs (u - 1)] : 1 - hi ≤ |u - 1|)
  have hh : |u - 1| ≤ max (hi - 1) (1 - lo) := by
    rw [abs_le]
    constructor
    · linarith only [hlu, le_max_right (hi - 1) (1 - lo)]
    · exact (sub_le_sub_right huh 1).trans (le_max_left _ _)
  have hls := pow_le_pow_left₀ (le_max_left _ _) hl 2
  have hhs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hls hhs
  unfold rationalPairBounds
  push_cast
  exact ⟨sub_le_sub_right hls 1, sub_le_sub_right hhs 1⟩

private def roundedPairBounds (rho : ℚ) (q : ℕ) : ℤ × ℤ :=
  let bounds := rationalPairBounds rho q
  (⌊bounds.1 * 1000000⌋, ⌈bounds.2 * 1000000⌉)

private theorem roundedPairBounds_sound (rho : ℚ) (q : ℕ) (hρ : 0 ≤ rho)
    (hlo : |(exponentEndpoints rho q).1| ≤ 1) (hhi : |(exponentEndpoints rho q).2| ≤ 1) :
    ((roundedPairBounds rho q).1 : ℝ) / 1000000 ≤
      morsePair rho (Real.sqrt ((q : ℝ) / 100000000 ^ 2)) ∧
    morsePair rho (Real.sqrt ((q : ℝ) / 100000000 ^ 2)) ≤
      ((roundedPairBounds rho q).2 : ℝ) / 1000000 := by
  have h := rationalPairBounds_sound rho q hρ hlo hhi
  have hl := Int.floor_le ((rationalPairBounds rho q).1 * 1000000)
  have hh := Int.le_ceil ((rationalPairBounds rho q).2 * 1000000)
  refine ⟨(div_le_iff₀ (by norm_num)).2 ?_, (le_div_iff₀ (by norm_num)).2 ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h.1 (by norm_num))
    exact_mod_cast hl
  · refine (mul_le_mul_of_nonneg_right h.2 (by norm_num)).trans ?_
    exact_mod_cast hh

private def energyBounds (rho : ℚ) (P : IntegerPoints) : ℤ × ℤ :=
  (∑ p ∈ unorderedPairs 8, (roundedPairBounds rho (sqNumerator P p.1 p.2)).1,
   ∑ p ∈ unorderedPairs 8, (roundedPairBounds rho (sqNumerator P p.1 p.2)).2)

private theorem energyBounds_sound (rho : ℚ) (P : IntegerPoints) (hρ : 0 ≤ rho)
    (hRange : ∀ p ∈ unorderedPairs 8,
      |(exponentEndpoints rho (sqNumerator P p.1 p.2)).1| ≤ 1 ∧
      |(exponentEndpoints rho (sqNumerator P p.1 p.2)).2| ≤ 1) :
    ((energyBounds rho P).1 : ℝ) / 1000000 ≤ morseEnergy rho 3 8 (rationalConfig P) ∧
      morseEnergy rho 3 8 (rationalConfig P) ≤ ((energyBounds rho P).2 : ℝ) / 1000000 := by
  unfold energyBounds morseEnergy energy pairEnergy
  push_cast
  simp only [Finset.sum_div, sqDist_rationalConfig]
  constructor
  · exact Finset.sum_le_sum fun p hp =>
      (roundedPairBounds_sound rho _ hρ (hRange p hp).1 (hRange p hp).2).1
  · exact Finset.sum_le_sum fun p hp =>
      (roundedPairBounds_sound rho _ hρ (hRange p hp).1 (hRange p hp).2).2

private def exponentRange (rho : ℚ) (P : IntegerPoints) : Prop :=
  ∀ p ∈ unorderedPairs 8,
    |(exponentEndpoints rho (sqNumerator P p.1 p.2)).1| ≤ 1 ∧
    |(exponentEndpoints rho (sqNumerator P p.1 p.2)).2| ≤ 1

private instance (rho : ℚ) (P : IntegerPoints) : Decidable (exponentRange rho P) :=
  inferInstanceAs (Decidable (∀ p ∈ unorderedPairs 8,
    |(exponentEndpoints rho (sqNumerator P p.1 p.2)).1| ≤ 1 ∧
    |(exponentEndpoints rho (sqNumerator P p.1 p.2)).2| ≤ 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem d2d_at_three_bounds :
    (-22042914 : ℝ) / 1000000 ≤ morseEnergy 3 3 8 Y_D2d_3 ∧
      morseEnergy 3 3 8 Y_D2d_3 ≤ (-22042886 : ℝ) / 1000000 := by
  have h := energyBounds_sound 3 d2dPoints (by decide)
    (show exponentRange 3 d2dPoints by decide +kernel)
  have hb : energyBounds 3 d2dPoints = (-22042914, -22042886) := by decide +kernel
  rw [hb] at h
  exact_mod_cast h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem d2d_at_six_bounds :
    (-18087146 : ℝ) / 1000000 ≤ morseEnergy 6 3 8 Y_D2d_3 ∧
      morseEnergy 6 3 8 Y_D2d_3 ≤ (-18087106 : ℝ) / 1000000 := by
  have h := energyBounds_sound 6 d2dPoints (by decide)
    (show exponentRange 6 d2dPoints by decide +kernel)
  have hb : energyBounds 6 d2dPoints = (-18087146, -18087106) := by decide +kernel
  rw [hb] at h
  exact_mod_cast h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cs_at_three_bounds :
    (-21301628 : ℝ) / 1000000 ≤ morseEnergy 3 3 8 Y_Cs_6 ∧
      morseEnergy 3 3 8 Y_Cs_6 ≤ (-21301596 : ℝ) / 1000000 := by
  have h := energyBounds_sound 3 csPoints (by decide)
    (show exponentRange 3 csPoints by decide +kernel)
  have hb : energyBounds 3 csPoints = (-21301628, -21301596) := by decide +kernel
  rw [hb] at h
  exact_mod_cast h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cs_at_six_bounds :
    (-19327456 : ℝ) / 1000000 ≤ morseEnergy 6 3 8 Y_Cs_6 ∧
      morseEnergy 6 3 8 Y_Cs_6 ≤ (-19327400 : ℝ) / 1000000 := by
  have h := energyBounds_sound 6 csPoints (by decide)
    (show exponentRange 6 csPoints by decide +kernel)
  have hb : energyBounds 6 csPoints = (-19327456, -19327400) := by decide +kernel
  rw [hb] at h
  exact_mod_cast h

theorem morse8_rho3_D2d_upper_bound : morseEnergy 3 3 8 Y_D2d_3 < -22.0428 :=
  d2d_at_three_bounds.2.trans_lt (by norm_num)

theorem morse8_rho6_Cs_upper_bound : morseEnergy 6 3 8 Y_Cs_6 < -19.3273 :=
  cs_at_six_bounds.2.trans_lt (by norm_num)

theorem morse8_rho3_D2d_lt_Cs : morseEnergy 3 3 8 Y_D2d_3 < morseEnergy 3 3 8 Y_Cs_6 :=
  d2d_at_three_bounds.2.trans_lt ((by norm_num :
    (-22042886 : ℝ) / 1000000 < (-21301628 : ℝ) / 1000000).trans_le cs_at_three_bounds.1)

theorem morse8_rho6_Cs_lt_D2d : morseEnergy 6 3 8 Y_Cs_6 < morseEnergy 6 3 8 Y_D2d_3 :=
  cs_at_six_bounds.2.trans_lt ((by norm_num :
    (-19327400 : ℝ) / 1000000 < (-18087146 : ℝ) / 1000000).trans_le d2d_at_six_bounds.1)

private theorem morseEnergy_continuous_rho (X : Config d N) :
    Continuous (fun rho => morseEnergy rho d N X) := by
  unfold morseEnergy energy pairEnergy morsePair morseU
  fun_prop

theorem exists_morse8_energy_crossover :
    ∃ rho ∈ Ioo (3 : ℝ) 6, morseEnergy rho 3 8 Y_D2d_3 = morseEnergy rho 3 8 Y_Cs_6 := by
  let f (rho : ℝ) := morseEnergy rho 3 8 Y_D2d_3 - morseEnergy rho 3 8 Y_Cs_6
  have hf : Continuous f :=
    (morseEnergy_continuous_rho Y_D2d_3).sub (morseEnergy_continuous_rho Y_Cs_6)
  have hz : (0 : ℝ) ∈ Ioo (f 3) (f 6) :=
    ⟨sub_neg.mpr morse8_rho3_D2d_lt_Cs, sub_pos.mpr morse8_rho6_Cs_lt_D2d⟩
  obtain ⟨rho, hρ, heq⟩ := intermediate_value_Ioo (by norm_num) hf.continuousOn hz
  exact ⟨rho, hρ, sub_eq_zero.mp heq⟩

private theorem congruent_preserves_sqDist {X Y : Config d N} (h : RigidPermEquiv X Y) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j, sqDist Y i j = sqDist X (σ i) (σ j) := by
  open Matrix GeneralRigidityUniqueness in
  obtain ⟨σ, g, rfl⟩ := h
  refine ⟨σ, fun i j => ?_⟩
  let Q := (g.orthogonal : Matrix (Fin d) (Fin d) ℝ)
  let v : Matrix (Fin 1) (Fin d) ℝ := fun _ a => X (σ i) a - X (σ j) a
  have hQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp g.orthogonal.property
  have hnorm : (v * Q) * (v * Q)ᵀ = v * vᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]
  have hdiff (a : Fin d) :
      (g.act (relabel σ X)) i a - (g.act (relabel σ X)) j a = (v * Q) 0 a := by
    change ((relabel σ X) * Q) i a + g.translation a -
      (((relabel σ X) * Q) j a + g.translation a) = (v * Q) 0 a
    rw [add_sub_add_right_eq_sub]
    simp only [Matrix.mul_apply]
    change (∑ b, X (σ i) b * Q b a) - (∑ b, X (σ j) b * Q b a) =
      ∑ b, (X (σ i) b - X (σ j) b) * Q b a
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hv := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0) hnorm
  simp only [sqDist, hdiff, pow_two]
  change (∑ a, (v * Q) 0 a * (v * Q) 0 a) = ∑ a, v 0 a * v 0 a
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hv

private theorem d2d_diameter_bound (i j : Fin 8) :
    sqDist Y_D2d_3 i j < 2.8 := by
  rw [Y_D2d_3, sqDist_rationalConfig, div_lt_iff₀ (by positivity)]
  have h : ∀ a b : Fin 8, sqNumerator d2dPoints a b < 28000000000000000 := by decide
  norm_num
  exact_mod_cast (h i j)

private theorem cs_diameter_bound : (3.8 : ℝ) < sqDist Y_Cs_6 2 7 := by
  rw [Y_Cs_6, sqDist_rationalConfig, lt_div_iff₀ (by positivity)]
  have h : 38000000000000000 < sqNumerator csPoints 2 7 := by decide
  norm_num
  exact_mod_cast h

private theorem sqDist_bound_of_congruent {X Y : Config d N} (h : RigidPermEquiv X Y)
    (b : ℝ) : (∀ i j, sqDist X i j < b) ↔ (∀ i j, sqDist Y i j < b) := by
  obtain ⟨σ, hσ⟩ := congruent_preserves_sqDist h
  constructor
  · intro hX i j
    rw [hσ]
    exact hX _ _
  · intro hY i j
    simpa only [hσ, Equiv.apply_symm_apply] using hY (σ.symm i) (σ.symm j)

theorem morse8_D2d_not_equiv_Cs : ¬ RigidPermEquiv Y_D2d_3 Y_Cs_6 := by
  intro h
  have hlt := (sqDist_bound_of_congruent h 2.8).mp d2d_diameter_bound 2 7
  linarith only [hlt, cs_diameter_bound]

/-- The endpoints carry a squared-distance neighbourhood hypothesis rather than an exact
uniqueness statement. If every global minimizer at `ρ = 3` matches `Y_D2d_3` up to particle
relabeling in all squared distances within tolerance `ε`, and every global minimizer at `ρ = 6`
matches `Y_Cs_6` the same way, then no global minimizer at `ρ = 3` is rigidly
permutation-equivalent to a global minimizer at `ρ = 6`, provided `ε < 1/2`.

The tolerance is essential: `Y_D2d_3` and `Y_Cs_6` are high-precision rational approximations,
not exact critical configurations, and small rescalings of them are both collision-free and
strictly better. The statement below is therefore about the exact global minimizers lying in an
`ε`-neighbourhood of those approximations, for any `ε < 1/2`. -/
theorem morse8_structural_phase_transition
    {ε : ℝ} (hε : ε < (1 / 2 : ℝ))
    (h3 : ∀ X, GlobalMinimizer (morseEnergy 3 3 8) X →
      ∃ σ : Equiv.Perm (Fin 8), ∀ i j, |sqDist X (σ i) (σ j) - sqDist Y_D2d_3 i j| ≤ ε)
    (h6 : ∀ Y, GlobalMinimizer (morseEnergy 6 3 8) Y →
      ∃ τ : Equiv.Perm (Fin 8), ∀ i j, |sqDist Y (τ i) (τ j) - sqDist Y_Cs_6 i j| ≤ ε)
    (X Y : Config 3 8)
    (hX : GlobalMinimizer (morseEnergy 3 3 8) X)
    (hY : GlobalMinimizer (morseEnergy 6 3 8) Y) :
    ¬ RigidPermEquiv X Y := by
  intro hXY
  obtain ⟨σ, hσ⟩ := h3 X hX
  have hdX : ∀ i j, sqDist X i j < 2.8 + ε := by
    intro i j
    have h := (abs_sub_le_iff.mp (hσ (σ.symm i) (σ.symm j))).1
    simp only [Equiv.apply_symm_apply] at h
    linarith only [h, d2d_diameter_bound (σ.symm i) (σ.symm j)]
  have hdY : ∀ i j, sqDist Y i j < 2.8 + ε :=
    (sqDist_bound_of_congruent hXY (2.8 + ε)).mp hdX
  obtain ⟨τ, hτ⟩ := h6 Y hY
  have hCs := (abs_sub_le_iff.mp (hτ 2 7)).2
  have h27 := hdY (τ 2) (τ 7)
  linarith only [hCs, h27, hε, cs_diameter_bound]

end

end MorseSeparationAndTransition
