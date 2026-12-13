import Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel
import Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Planar Lennard–Jones separation, rational trial configurations, and stationarity. -/

open scoped BigOperators Matrix.Norms.Frobenius
open GeneralSoundnessKernel

namespace LJ2DSeparationAndWitness

noncomputable section

variable {d N : ℕ}

/-- The Lennard–Jones potential as a function of squared distance. -/
def ljPair (q : ℝ) : ℝ := q⁻¹ ^ 6 - 2 * q⁻¹ ^ 3

def ljEnergy (d N : ℕ) (X : Config d N) : ℝ :=
  ∑ p ∈ unorderedPairs N, ljPair (sqDist X p.1 p.2)

private theorem ljPair_add_one (q : ℝ) : ljPair q + 1 = (q⁻¹ ^ 3 - 1) ^ 2 := by
  unfold ljPair
  ring

theorem ljPair_ge_neg_one (q : ℝ) : -1 ≤ ljPair q := by
  linarith only [ljPair_add_one q, sq_nonneg (q⁻¹ ^ 3 - 1)]

theorem ljPair_strictAntiOn : StrictAntiOn ljPair (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have hcube : b⁻¹ ^ 3 < a⁻¹ ^ 3 :=
    pow_lt_pow_left₀ ((inv_lt_inv₀ hb.1 ha.1).2 hab) (inv_nonneg.mpr hb.1.le) (by decide)
  have hone : 1 ≤ b⁻¹ ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ((one_le_inv₀ hb.1).2 hb.2) 3
  have hprod : 0 < (a⁻¹ ^ 3 - b⁻¹ ^ 3) * (a⁻¹ ^ 3 + b⁻¹ ^ 3 - 2) :=
    mul_pos (sub_pos.mpr hcube) (by linarith only [hcube, hone])
  unfold ljPair
  nlinarith only [hprod]

theorem ljPair_strictMonoOn : StrictMonoOn ljPair (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hcube : b⁻¹ ^ 3 < a⁻¹ ^ 3 :=
    pow_lt_pow_left₀ ((inv_lt_inv₀ hb0 ha0).2 hab) (by positivity) (by decide)
  have hone : a⁻¹ ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ a⁻¹) (inv_le_one_of_one_le₀ ha1) 3
  have hprod : 0 < (a⁻¹ ^ 3 - b⁻¹ ^ 3) * (2 - a⁻¹ ^ 3 - b⁻¹ ^ 3) :=
    mul_pos (sub_pos.mpr hcube) (by linarith only [hcube, hone])
  unfold ljPair
  nlinarith only [hprod]

theorem ljPair_eq_neg_one_iff {q : ℝ} (hq : 0 < q) : ljPair q = -1 ↔ q = 1 := by
  have h1 : ljPair 1 = -1 := by norm_num [ljPair]
  rw [← h1]
  constructor
  · intro h
    rcases lt_trichotomy q 1 with hlt | heq | hgt
    · exact ((ljPair_strictAntiOn ⟨hq, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt).ne h.symm).elim
    · exact heq
    · exact ((ljPair_strictMonoOn (show (1 : ℝ) ≤ 1 from le_rfl) hgt.le hgt).ne h.symm).elim
  · rintro rfl
    rfl

/-- A weak pair lies on one of the two sides of the interval about the potential minimum. -/
theorem ljPair_ge_neg_tau_iff_branches (q τ : ℝ) (hτ : τ ≤ 1) :
    -τ ≤ ljPair q ↔
      1 + Real.sqrt (1 - τ) ≤ q⁻¹ ^ 3 ∨ q⁻¹ ^ 3 ≤ 1 - Real.sqrt (1 - τ) := by
  have hs : Real.sqrt (1 - τ) ^ 2 = 1 - τ := Real.sq_sqrt (sub_nonneg.mpr hτ)
  have hs0 := Real.sqrt_nonneg (1 - τ)
  have h := ljPair_add_one q
  constructor
  · intro hweak
    have hsq : Real.sqrt (1 - τ) ^ 2 ≤ (q⁻¹ ^ 3 - 1) ^ 2 := by
      linarith only [hs, h, hweak]
    have habs : Real.sqrt (1 - τ) ≤ |q⁻¹ ^ 3 - 1| := by
      simpa [abs_of_nonneg hs0] using (sq_le_sq.mp hsq)
    rcases le_total 0 (q⁻¹ ^ 3 - 1) with hp | hn
    · rw [abs_of_nonneg hp] at habs
      left
      linarith only [habs]
    · rw [abs_of_nonpos hn] at habs
      right
      linarith only [habs]
  · rintro (hshort | hlong)
    · have hsq := pow_le_pow_left₀ hs0
        (show Real.sqrt (1 - τ) ≤ q⁻¹ ^ 3 - 1 by linarith only [hshort]) 2
      linarith only [hs, h, hsq]
    · have hsq := pow_le_pow_left₀ hs0
        (show Real.sqrt (1 - τ) ≤ -(q⁻¹ ^ 3 - 1) by linarith only [hlong]) 2
      rw [neg_sq] at hsq
      linarith only [hs, h, hsq]

/-- Squared short-branch endpoint at potential value `-τ`. -/
def ljShortSq (τ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - τ)) ^ (-(1 / 3 : ℝ))

theorem ljPair_eliminates_short_weak {q τ : ℝ} (hτ : τ ≤ 1) (hq : ljShortSq τ < q)
    (hweak : -τ ≤ ljPair q) : q⁻¹ ^ 3 ≤ 1 - Real.sqrt (1 - τ) := by
  have hb : 0 < 1 + Real.sqrt (1 - τ) := by positivity
  have hs : 0 < ljShortSq τ := Real.rpow_pos_of_pos hb _
  have hend : (ljShortSq τ)⁻¹ ^ 3 = 1 + Real.sqrt (1 - τ) := by
    rw [ljShortSq, ← Real.rpow_neg hb.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hb.le]
    norm_num
  have hcube : q⁻¹ ^ 3 < (ljShortSq τ)⁻¹ ^ 3 :=
    pow_lt_pow_left₀ ((inv_lt_inv₀ (hs.trans hq) hs).2 hq)
      (inv_nonneg.mpr (hs.trans hq).le) (by decide)
  rw [hend] at hcube
  exact ((ljPair_ge_neg_tau_iff_branches q τ hτ).1 hweak).resolve_left hcube.not_ge

private theorem sqDist_comm (X : Config d N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  unfold sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem collisionFree_of_lt {X : Config d N} (h : ∀ i j, i < j → 0 < sqDist X i j) :
    CollisionFree X := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · rw [sqDist_comm X i j]
    exact h j i hgt

private theorem ljEnergy_three (X : Config 2 3) :
    ljEnergy 2 3 X =
      ljPair (sqDist X 0 1) + ljPair (sqDist X 0 2) + ljPair (sqDist X 1 2) := by
  simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  norm_num [Fin.lt_def]

/-- Equality in the global lower bound characterizes the unit equilateral triangle. -/
theorem lj2d_3_global_min_and_unique (X : Config 2 3) (hfree : CollisionFree X) :
    -3 ≤ ljEnergy 2 3 X ∧
      (ljEnergy 2 3 X = -3 ↔ ∀ i j, i ≠ j → sqDist X i j = 1) := by
  rw [ljEnergy_three]
  have h01 := ljPair_ge_neg_one (sqDist X 0 1)
  have h02 := ljPair_ge_neg_one (sqDist X 0 2)
  have h12 := ljPair_ge_neg_one (sqDist X 1 2)
  refine ⟨by linarith only [h01, h02, h12], ?_⟩
  constructor
  · intro h
    have eq01 := (ljPair_eq_neg_one_iff (hfree 0 1 (by decide))).1
      (by linarith only [h, h01, h02, h12])
    have eq02 := (ljPair_eq_neg_one_iff (hfree 0 2 (by decide))).1
      (by linarith only [h, h01, h02, h12])
    have eq12 := (ljPair_eq_neg_one_iff (hfree 1 2 (by decide))).1
      (by linarith only [h, h01, h02, h12])
    have hord (i j : Fin 3) (hij : i < j) : sqDist X i j = 1 := by
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
        first | exact eq01 | exact eq02 | exact eq12
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hord i j hlt
    · rw [sqDist_comm X i j]
      exact hord j i hgt
  · intro h
    rw [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]
    norm_num [ljPair]

def equilateralConfig : Config 2 3 :=
  ![![0, 0], ![1, 0], ![1 / 2, Real.sqrt 3 / 2]]

theorem lj2d_3_equilateral_witness :
    CollisionFree equilateralConfig ∧ ljEnergy 2 3 equilateralConfig = -3 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hall (i j : Fin 3) (hij : i < j) : sqDist equilateralConfig i j = 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, equilateralConfig, Fin.sum_univ_two] <;> nlinarith only [hs]
  refine ⟨collisionFree_of_lt (fun i j hij => ?_), ?_⟩
  · rw [hall i j hij]
    exact zero_lt_one
  · rw [ljEnergy_three, hall 0 1 (by decide), hall 0 2 (by decide), hall 1 2 (by decide)]
    norm_num [ljPair]

-- The integer coordinates are the survey coordinates rounded on the grid 1 / 100000.
private def surveyConfig (points : Fin N → Fin 2 → ℝ) : Config 2 N :=
  fun i a => points i a / 100000

def lj4Config : Config 2 4 :=
  surveyConfig ![![-34415, -36415], ![-62730, 59286], ![62730, -59286], ![34415, 36415]]

def lj5Config : Config 2 5 :=
  surveyConfig ![![32564, -12256], ![67423, 81129], ![-66137, -28324],
    ![-2799, -105451], ![-31050, 64902]]

def lj6Config : Config 2 6 :=
  surveyConfig ![![-5766, 15299], ![56527, 92615], ![-69131, -61622],
    ![29355, -77894], ![-103593, 32271], ![92607, -669]]

def lj7Config : Config 2 7 :=
  surveyConfig ![![0, 0], ![82691, 55597], ![-82691, -55597], ![89494, -43814],
    ![-6803, 99411], ![6803, -99411], ![-89494, 43814]]

def lj8Config : Config 2 8 :=
  surveyConfig ![![-10278, 18818], ![74769, -32768], ![-12838, -80618],
    ![77157, 66689], ![72311, -132392], ![-7944, 118449], ![-95367, 70699], ![-97810, -28876]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj2d_4_witness_upper_bound :
    CollisionFree lj4Config ∧ ljEnergy 2 4 lj4Config < -5.0734208 := by
  constructor
  · apply collisionFree_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, lj4Config, surveyConfig, Fin.sum_univ_two]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, lj4Config, surveyConfig, Fin.sum_univ_two, Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj2d_5_witness_upper_bound :
    CollisionFree lj5Config ∧ ljEnergy 2 5 lj5Config < -7.1780237 := by
  constructor
  · apply collisionFree_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, lj5Config, surveyConfig, Fin.sum_univ_two]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, lj5Config, surveyConfig, Fin.sum_univ_two, Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj2d_6_witness_upper_bound :
    CollisionFree lj6Config ∧ ljEnergy 2 6 lj6Config < -9.3582743 := by
  constructor
  · apply collisionFree_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, lj6Config, surveyConfig, Fin.sum_univ_two]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, lj6Config, surveyConfig, Fin.sum_univ_two, Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj2d_7_witness_upper_bound :
    CollisionFree lj7Config ∧ ljEnergy 2 7 lj7Config < -12.5348665 := by
  constructor
  · apply collisionFree_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, lj7Config, surveyConfig, Fin.sum_univ_two]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, lj7Config, surveyConfig, Fin.sum_univ_two, Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj2d_8_witness_upper_bound :
    CollisionFree lj8Config ∧ ljEnergy 2 8 lj8Config < -14.6839901 := by
  constructor
  · apply collisionFree_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, lj8Config, surveyConfig, Fin.sum_univ_two]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, lj8Config, surveyConfig, Fin.sum_univ_two, Fin.lt_def]

private def hexagonAbscissae : Fin 7 → ℝ := ![0, 2, 1, -1, -2, -1, 1]
private def hexagonOrdinates : Fin 7 → ℝ := ![0, 0, 1, 1, 0, -1, -1]

/-- A regular hexagon of radius 0.996435 together with its center. -/
def centeredHexagonConfig : Config 2 7 :=
  fun i => ![(0.996435 / 2) * hexagonAbscissae i,
    (0.996435 / 2) * Real.sqrt 3 * hexagonOrdinates i]

private theorem centeredHexagon_sqDist (i j : Fin 7) :
    sqDist centeredHexagonConfig i j = (0.996435 / 2) ^ 2 *
      ((hexagonAbscissae i - hexagonAbscissae j) ^ 2 +
        3 * (hexagonOrdinates i - hexagonOrdinates j) ^ 2) := by
  simp only [sqDist, Fin.sum_univ_two, centeredHexagonConfig, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    _ = (0.996435 / 2) ^ 2 * ((hexagonAbscissae i - hexagonAbscissae j) ^ 2 +
        (Real.sqrt 3) ^ 2 * (hexagonOrdinates i - hexagonOrdinates j) ^ 2) := by ring
    _ = _ := by rw [hs]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj2d_7_centered_hexagon_upper_bound :
    CollisionFree centeredHexagonConfig ∧ ljEnergy 2 7 centeredHexagonConfig < -12.5348665 := by
  constructor
  · apply collisionFree_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [centeredHexagon_sqDist, hexagonAbscissae, hexagonOrdinates]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, centeredHexagon_sqDist, hexagonAbscissae, hexagonOrdinates, Fin.lt_def]

private def retainedLJEnergy (X : Config 2 N) (i : Fin N) : ℝ :=
  ∑ p ∈ retainedPairs {i}, ljPair (sqDist X p.1 p.2)

private theorem ljEnergy_eq_retained_add_star (X : Config 2 N) (i : Fin N) :
    ljEnergy 2 N X = retainedLJEnergy X i +
      ∑ j ∈ Finset.univ.erase i, ljPair (sqDist X i j) := by
  have hsplit : retainedLJEnergy X i + (∑ p ∈ incidentPairs {i}, ljPair (sqDist X p.1 p.2)) =
      ljEnergy 2 N X :=
    Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
      (fun p => p.1 ∉ ({i} : Finset (Fin N)) ∧ p.2 ∉ ({i} : Finset (Fin N)))
      (fun p => ljPair (sqDist X p.1 p.2))
  rw [← hsplit]
  congr 1
  symm
  let edge (j : Fin N) := if i < j then (i, j) else (j, i)
  let other (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) :
      p ∈ incidentPairs {i} ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    simp only [incidentPairs, unorderedPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, not_and_or, not_not]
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
    by_cases h : i < j
    · simp [edge, h]
    · simp [edge, h, sqDist_comm X i j]

private theorem retainedLJEnergy_eq (X : Config 2 (N + 1)) (i : Fin (N + 1)) :
    retainedLJEnergy X i = ljEnergy 2 N (fun j => X (i.succAbove j)) := by
  unfold retainedLJEnergy ljEnergy
  symm
  let embed (p : Fin N × Fin N) := (i.succAbove p.1, i.succAbove p.2)
  have hlt (a b : Fin N) : i.succAbove a < i.succAbove b ↔ a < b :=
    (Fin.strictMono_succAbove i).lt_iff_lt
  have hmem (p : Fin (N + 1) × Fin (N + 1)) :
      p ∈ retainedPairs {i} ↔ p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i := by
    simp [retainedPairs, unorderedPairs]
  refine Finset.sum_nbij embed ?_ ?_ ?_ ?_
  · intro p hp
    exact (hmem _).2 ⟨(hlt _ _).2 (Finset.mem_filter.mp hp).2,
      Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩
  · intro a _ b _ hab
    exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst hab))
      (Fin.succAbove_right_injective (congrArg Prod.snd hab))
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, ha, hb⟩ := (hmem (a, b)).1 hp
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hb
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt _ _).1 hab⟩, rfl⟩
  · intro p _
    rfl

theorem lj2d_sublevel_star_budget_rmin (hN : 2 ≤ N)
    (X : Config 2 N) (U L_prev : ℝ) (hE : ljEnergy 2 N X ≤ U)
    (hprev : ∀ f : Fin (N - 1) ↪ Fin N, L_prev ≤ ljEnergy 2 (N - 1) (fun k => X (f k)))
    (i j : Fin N) (hij : i ≠ j) :
    ljPair (sqDist X i j) ≤ ((N : ℝ) - 1) + U - L_prev - 1 := by
  cases N with
  | zero => omega
  | succ n =>
    have hn : 1 ≤ n := by omega
    have hcluster : L_prev ≤ retainedLJEnergy X i := by
      rw [retainedLJEnergy_eq]
      exact hprev i.succAboveEmb
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [ljEnergy_eq_retained_add_star X i, ← Finset.sum_erase_add _ _ hj] at hE
    have hcard : ((Finset.univ.erase i).erase j).card = n - 1 := by
      simp [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hrest : -((n : ℝ) - 1) ≤
        ∑ k ∈ (Finset.univ.erase i).erase j, ljPair (sqDist X i k) := by
      simpa [hcard, Nat.cast_sub hn] using
        Finset.sum_le_sum (s := (Finset.univ.erase i).erase j)
          (fun k _ => ljPair_ge_neg_one (sqDist X i k))
    rw [Nat.cast_succ]
    linarith only [hE, hcluster, hrest]

/-- Translate particle `i` by `t` times the direction `u`. -/
def translateParticle (X : Config 2 N) (i : Fin N) (u : Fin 2 → ℝ) (t : ℝ) : Config 2 N :=
  fun j a => if j = i then X j a + t * u a else X j a

private theorem retainedLJEnergy_translateParticle (X : Config 2 N) (i : Fin N)
    (u : Fin 2 → ℝ) (t : ℝ) :
    retainedLJEnergy (translateParticle X i u t) i = retainedLJEnergy X i := by
  unfold retainedLJEnergy
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hp).2
  simp [sqDist, translateParticle, Finset.notMem_singleton.mp ha, Finset.notMem_singleton.mp hb]

private theorem hasDerivAt_ljPair {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt ljPair (6 * q⁻¹ ^ 4 - 6 * q⁻¹ ^ 7) q := by
  have hinv := (hasDerivAt_id q).inv hq
  convert (hinv.pow 6).sub ((hinv.pow 3).const_mul 2) using 1
  · rfl
  · dsimp
    field_simp [hq]
    ring

private theorem ljPair_translateParticle_hasDerivAt (X : Config 2 N) (hfree : CollisionFree X)
    (i j : Fin N) (hij : i ≠ j) (u : Fin 2 → ℝ) :
    HasDerivAt (fun t => ljPair (sqDist (translateParticle X i u t) i j))
      ((12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
        coordDot (fun a => X i a - X j a) u) 0 := by
  let q := sqDist X i j
  let D := coordDot (fun a => X i a - X j a) u
  let v := coordDot u u
  have hdist (t : ℝ) : sqDist (translateParticle X i u t) i j =
      q + (2 * D) * t + v * t ^ 2 := by
    simp only [q, D, v, sqDist, coordDot, Fin.sum_univ_two, translateParticle,
      eq_self, ite_true, ite_eq_right hij.symm]
    ring
  have hpoly : HasDerivAt (fun t => q + (2 * D) * t + v * t ^ 2) (2 * D) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * D)).const_add q).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul v) using 1 <;> first | rfl | simp
  have hbase : q + (2 * D) * 0 + v * (0 : ℝ) ^ 2 = q := by simp
  have hcoeff : (6 * q⁻¹ ^ 4 - 6 * q⁻¹ ^ 7) * (2 * D) =
      (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * D := by ring
  have hcomp := (hasDerivAt_ljPair (hfree i j hij).ne').comp_of_eq 0 hpoly hbase.symm
  rw [hcoeff] at hcomp
  simp_rw [hdist]
  exact hcomp

theorem ljEnergy_hasDerivAt_translateParticle_zero (X : Config 2 N) (hfree : CollisionFree X)
    (i : Fin N) (u : Fin 2 → ℝ) :
    HasDerivAt (fun t => ljEnergy 2 N (translateParticle X i u t))
      (∑ j ∈ Finset.univ.erase i,
        (12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X j a) u) 0 := by
  simp_rw [ljEnergy_eq_retained_add_star _ i, retainedLJEnergy_translateParticle]
  exact (HasDerivAt.fun_sum (u := Finset.univ.erase i)
    (fun j hj => ljPair_translateParticle_hasDerivAt X hfree i j
      (Finset.ne_of_mem_erase hj).symm u)).const_add _

private theorem stationary_line_hasDerivAt (X D : Config 2 N)
    (hstat : GeneralRigidityUniqueness.Stationary (ljEnergy 2 N) X) :
    HasDerivAt (fun t : ℝ => ljEnergy 2 N (X + t • D)) 0 0 := by
  let Y : GeneralRigidityUniqueness.Points 2 N := X
  let V : GeneralRigidityUniqueness.Points 2 N := D
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add Y
  simp only [id_eq, one_smul] at hline
  have hderiv := hstat.1.hasFDerivAt
  rw [hstat.2] at hderiv
  have hbase : Y = Y + (0 : ℝ) • V := by simp
  exact hderiv.comp_hasDerivAt_of_eq 0 hline hbase

theorem lj2d_stationary_axial_force_balance (X : Config 2 N) (hfree : CollisionFree X)
    (hstat : GeneralRigidityUniqueness.Stationary (ljEnergy 2 N) X)
    (i j : Fin N) (hij : i ≠ j) :
    12 * ((sqDist X i j)⁻¹ ^ 7 - (sqDist X i j)⁻¹ ^ 4) * sqDist X i j =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) := by
  let u : Fin 2 → ℝ := fun a => X i a - X j a
  let D : Config 2 N := fun k a => if k = i then u a else 0
  have hline (t : ℝ) : X + t • D = translateParticle X i u t := by
    funext k a
    by_cases hk : k = i <;> simp [D, translateParticle, hk, Pi.add_apply, Pi.smul_apply]
  have hzero := stationary_line_hasDerivAt X D hstat
  simp_rw [hline] at hzero
  have h := (ljEnergy_hasDerivAt_translateParticle_zero X hfree i u).unique hzero
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at h
  have hdot : coordDot (fun a => X i a - X j a) u = sqDist X i j := by
    simp only [u, coordDot, sqDist, pow_two]
  rw [hdot] at h
  linear_combination -h

theorem lj2d_stationary_virial_zero (X : Config 2 N) (hfree : CollisionFree X)
    (hstat : GeneralRigidityUniqueness.Stationary (ljEnergy 2 N) X) :
    (∑ p ∈ unorderedPairs N, ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) = 0 := by
  let virial (p : Fin N × Fin N) : ℝ := (sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3
  have hterm (p : Fin N × Fin N) (hp : p ∈ unorderedPairs N) :
      HasDerivAt (fun t : ℝ => ljPair (sqDist (X + t • X) p.1 p.2)) (-12 * virial p) 0 := by
    let q := sqDist X p.1 p.2
    have hq : q ≠ 0 := (hfree _ _ (Finset.mem_filter.mp hp).2.ne).ne'
    have hdist (t : ℝ) : sqDist (X + t • X) p.1 p.2 = (1 + t) ^ 2 * q := by
      unfold q sqDist
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hpoly : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * q) (2 * q) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const q)
    have hbase : (1 + (0 : ℝ)) ^ 2 * q = q := by simp
    have hcoeff : (6 * q⁻¹ ^ 4 - 6 * q⁻¹ ^ 7) * (2 * q) = -12 * virial p := by
      change _ = -12 * (q⁻¹ ^ 6 - q⁻¹ ^ 3)
      field_simp [hq]
      ring
    have hcomp := (hasDerivAt_ljPair hq).comp_of_eq 0 hpoly hbase.symm
    rw [hcoeff] at hcomp
    simp_rw [hdist]
    exact hcomp
  have hsum := HasDerivAt.fun_sum (u := unorderedPairs N) hterm
  have hzero := stationary_line_hasDerivAt X X hstat
  have h := hsum.unique (show HasDerivAt _ 0 0 from hzero)
  rw [← Finset.mul_sum] at h
  change _ * (∑ p ∈ unorderedPairs N, virial p) = 0 at h
  change (∑ p ∈ unorderedPairs N, virial p) = 0
  linarith only [h]

/-- Among four planar points separated by squared distance `a`, some pair has
squared distance at least `2 * a`. -/
theorem plane_four_points_max_sqDist_ge_two_rmin_sq (X : Config 2 4) {a : ℝ} (ha : 0 < a)
    (hmin : ∀ i j, i ≠ j → a ≤ sqDist X i j) :
    ∃ i j, i < j ∧ 2 * a ≤ sqDist X i j := by
  classical
  by_contra! h
  let T := unorderedPairs 4
  let q (p : Fin 4 × Fin 4) := sqDist X p.1 p.2
  have hT : T.Nonempty := ⟨(0, 1), by decide⟩
  obtain ⟨b, hbmem, hbmax⟩ := (T.image q).exists_max_image id (hT.image q)
  obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hbmem
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hab : a ≤ b := hpq ▸ hmin p.1 p.2 hp'.ne
  have hb : b < 2 * a := hpq ▸ h p.1 p.2 hp'
  let S := ∑ e ∈ T, q e
  have hmoment : (3 / 16 : ℝ) * S ^ 2 ≤ ∑ e ∈ T, q e ^ 2 := by
    simpa only [S, T, q, Nat.cast_ofNat, show (4 : ℝ) ^ 2 = 16 by norm_num] using
      rank_d_distance_moment_ineq_dim2 X (by decide)
  have hcard : T.card = 6 := unordered_pairs_card 4
  have hsecant : (∑ e ∈ T, q e ^ 2) ≤ (a + b) * S - 6 * a * b := by
    have hsum := Finset.sum_le_sum (s := T) (fun e he => show
        q e ^ 2 ≤ (a + b) * q e - a * b from by
      have hlo := hmin e.1 e.2 (Finset.mem_filter.mp he).2.ne
      have hhi : q e ≤ b := hbmax _ (Finset.mem_image_of_mem q he)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)])
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hcard, Nat.cast_ofNat] at hsum
    linarith only [hsum]
  have hgap : 0 < (2 * a - b) * (b - a / 2) :=
    mul_pos (sub_pos.mpr hb) (by linarith only [ha, hab])
  nlinarith only [hmoment.trans hsecant, sq_nonneg (3 * S - 8 * (a + b)), hgap]

end

end LJ2DSeparationAndWitness
