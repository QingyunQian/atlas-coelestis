import Conjectures.LJ8GlobalMin.LJ8SoundnessKernel

/-! Rational LJ8 witnesses, pair-potential bounds, and single-particle stationarity. -/

open scoped BigOperators

namespace LJ8UpperAndSeparation

open LJ8SoundnessKernel

noncomputable section

variable {N : ℕ}

/-- Coordinates rounded from the rational center in `lj8_proto/benchmarks.json`. -/
def csConfig : Config 8 :=
  let points : Config 8 :=
    ![![0, 0, 0],
      ![2607230, 0, 0],
      ![1863017, 1081881, 0],
      ![1303500, -146012, 0],
      ![754864, 853150, -663039],
      ![754864, 853150, 663039],
      ![1894460, 320940, -1071958],
      ![1894460, 320940, 1071958]]
  fun i a => points i a / 1322949

/-- Coordinates rounded from the rational center in `lj8_proto/benchmarks.json`. -/
def d2dConfig : Config 8 :=
  let points : Config 8 :=
    ![![0, 0, 0],
      ![243728, 0, 0],
      ![41267, 135694, 0],
      ![69069, 53117, 110657],
      ![121453, 37186, -60854],
      ![122275, -57154, 42655],
      ![174659, 115095, 42655],
      ![202461, 12550, 135113]]
  fun i a => points i a / 141931

private theorem witness_pairs_positive (X : Config 8)
    (h : ∀ i j, i < j → 0 < sqDist X i j) : CollisionFree X :=
  (collisionFree_iff_pair_positive X).2 fun p hp => h p.1 p.2 (Finset.mem_filter.mp hp).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj8_Cs_witness_upper_bound :
    CollisionFree csConfig ∧ ljEnergy csConfig < -(1982148919215 : ℝ) / 100000000000 := by
  constructor
  · apply witness_pairs_positive
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, csConfig, Fin.sum_univ_three]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, csConfig, Fin.sum_univ_three, Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj8_D2d_witness_upper_bound :
    CollisionFree d2dConfig ∧ ljEnergy d2dConfig < -(1976529785 : ℝ) / 100000000 := by
  constructor
  · apply witness_pairs_positive
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, d2dConfig, Fin.sum_univ_three]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair, sqDist, d2dConfig, Fin.sum_univ_three, Fin.lt_def]

theorem ljPair_ge_neg_quarter_iff (q : ℝ) (hq : 0 < q) :
    ljPair q ≥ -(1 / 4 : ℝ) ↔ (q ^ 3 - 4) ^ 2 ≥ 12 := by
  have hpoly : (ljPair q + 1 / 4) * (4 * q ^ 6) = (q ^ 3 - 4) ^ 2 - 12 := by
    unfold ljPair
    field_simp [hq.ne']
    ring
  calc
    ljPair q ≥ -(1 / 4 : ℝ) ↔ 0 ≤ ljPair q + 1 / 4 := by
      constructor <;> intro h <;> linarith only [h]
    _ ↔ 0 ≤ (ljPair q + 1 / 4) * (4 * q ^ 6) :=
      (mul_nonneg_iff_of_pos_right (by positivity)).symm
    _ ↔ _ := by rw [hpoly, sub_nonneg]

theorem ljPair_ge_neg_quarter_iff_branches (q : ℝ) (hq : 0 < q) :
    ljPair q ≥ -(1 / 4 : ℝ) ↔ q ^ 3 ≤ 4 - 2 * Real.sqrt 3 ∨ 4 + 2 * Real.sqrt 3 ≤ q ^ 3 := by
  have hroot : (2 * Real.sqrt 3) ^ 2 = 12 := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  rw [ljPair_ge_neg_quarter_iff q hq, ← hroot, ge_iff_le, sq_le_sq,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 3)]
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith only [h'.1], by linarith only [h'.2]⟩)
  · rintro (h | h)
    · exact (show 2 * Real.sqrt 3 ≤ -(q ^ 3 - 4) by linarith only [h]).trans (neg_le_abs _)
    · exact (show 2 * Real.sqrt 3 ≤ q ^ 3 - 4 by linarith only [h]).trans (le_abs_self _)

private theorem shortRoot_lt_rmin_cube :
    4 - 2 * Real.sqrt 3 < ((9013 / 10000 : ℝ) ^ 2) ^ 3 := by
  by_contra! h
  have hdiff : 2 * Real.sqrt 3 ≤ 4 - ((9013 / 10000 : ℝ) ^ 2) ^ 3 := by
    linarith only [h]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt 3) hdiff 2
  have hroot := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith only [hsq, hroot]

theorem rmin_9013_eliminates_short_weak (q : ℝ) (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q)
    (hweak : ljPair q ≥ -(1 / 4 : ℝ)) : 4 + 2 * Real.sqrt 3 ≤ q ^ 3 := by
  have hpos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hcube := pow_le_pow_left₀ (by positivity) hq 3
  have hlo : 4 - 2 * Real.sqrt 3 < q ^ 3 := shortRoot_lt_rmin_cube.trans_le hcube
  exact ((ljPair_ge_neg_quarter_iff_branches q hpos).mp hweak).resolve_left (not_le_of_gt hlo)

private theorem cube_lt_weakRoot {q : ℝ} (hsq : (q ^ 3 - 4) ^ 2 < 12) :
    q ^ 3 < 4 + 2 * Real.sqrt 3 := by
  by_contra! h
  have hdiff : 2 * Real.sqrt 3 ≤ q ^ 3 - 4 := by linarith only [h]
  have hge := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt 3) hdiff 2
  have hroot := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith only [hsq, hge, hroot]

theorem rmin_9013_weak_sqDist_gt (q : ℝ) (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q)
    (hweak : ljPair q ≥ -(1 / 4 : ℝ)) : (1954305 / 1000000 : ℝ) < q := by
  have hlo := cube_lt_weakRoot (q := 1954305 / 1000000) (by norm_num)
  have hroot := rmin_9013_eliminates_short_weak q hq hweak
  by_contra! h
  exact (not_lt_of_ge (hroot.trans (pow_le_pow_left₀ (by positivity) h 3))) hlo

theorem ljPair_lt_neg_quarter_of_lt_weak_root (q : ℝ)
    (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q) (hupper : q ^ 3 < 4 + 2 * Real.sqrt 3) :
    ljPair q < -(1 / 4 : ℝ) :=
  lt_of_not_ge fun h => (not_le_of_gt hupper) (rmin_9013_eliminates_short_weak q hq h)

/-- The upper endpoint is the exact dyadic value of the stage 2 `QLOW`. -/
theorem ljPair_lt_neg_quarter_of_le_qlow (q : ℝ) (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q)
    (hupper : q ≤ 2200352685077939 / 1125899906842624) : ljPair q < -(1 / 4 : ℝ) :=
  ljPair_lt_neg_quarter_of_lt_weak_root q hq
    ((pow_le_pow_left₀ (by positivity : 0 ≤ q) hupper 3).trans_lt
      (cube_lt_weakRoot (by norm_num)))

theorem ljPair_strictMonoOn : StrictMonoOn ljPair (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hinv := (inv_lt_inv₀ hb0 ha0).2 hab
  have hcube : b⁻¹ ^ 3 < a⁻¹ ^ 3 :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr hb0.le) (by decide : 3 ≠ 0)
  have hone : a⁻¹ ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ a⁻¹) (inv_le_one_of_one_le₀ ha1) 3
  have hprod : 0 < (a⁻¹ ^ 3 - b⁻¹ ^ 3) * (2 - a⁻¹ ^ 3 - b⁻¹ ^ 3) :=
    mul_pos (sub_pos.mpr hcube) (by linarith only [hcube, hone])
  unfold ljPair
  nlinarith only [hprod]

private theorem ljPair_strictAntiOn : StrictAntiOn ljPair (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have hinv := (inv_lt_inv₀ hb.1 ha.1).2 hab
  have hcube : b⁻¹ ^ 3 < a⁻¹ ^ 3 :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr hb.1.le) (by decide : 3 ≠ 0)
  have hone : 1 ≤ b⁻¹ ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (one_le_inv₀ hb.1 |>.2 hb.2) 3
  have hprod : 0 < (a⁻¹ ^ 3 - b⁻¹ ^ 3) * (a⁻¹ ^ 3 + b⁻¹ ^ 3 - 2) :=
    mul_pos (sub_pos.mpr hcube) (by linarith only [hcube, hone])
  unfold ljPair
  nlinarith only [hprod]

private theorem sqDist_comm (X : Config N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  simp only [sqDist, Fin.sum_univ_three]
  ring

private theorem ljEnergy_eq_induced_add_star (X : Config N) (i : Fin N) :
    ljEnergy X = inducedEnergy X (Finset.univ.erase i) +
      ∑ j ∈ Finset.univ.erase i, ljPair (sqDist X i j) := by
  rw [vertex_deletion_sound X (Finset.univ.erase i)]
  congr 1
  symm
  let edge (j : Fin N) := if i < j then (i, j) else (j, i)
  let other (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) :
      p ∈ incidentPairs (Finset.univ.erase i) ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    classical
    simp only [incidentPairs, unorderedPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true, not_and_or, not_not]
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hne with h | h
    · simp [edge, not_lt_of_gt h, hmem, h]
    · simp [edge, hmem, h]
  · intro p hp
    rcases (hmem p).1 hp with ⟨hlt, h | h⟩
    · simpa [other, h] using (ne_of_gt (h ▸ hlt))
    · have hne := ne_of_lt (h ▸ hlt)
      simp [other, hne]
  · intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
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

private theorem inducedEnergy_erase (X : Config (N + 1)) (i : Fin (N + 1)) :
    inducedEnergy X (Finset.univ.erase i) = ljEnergy (fun j => X (i.succAbove j)) := by
  classical
  unfold inducedEnergy ljEnergy
  symm
  let embed (p : Fin N × Fin N) := (i.succAbove p.1, i.succAbove p.2)
  have hlt (a b : Fin N) : i.succAbove a < i.succAbove b ↔ a < b :=
    (Fin.strictMono_succAbove i).lt_iff_lt
  have hmem (p : Fin (N + 1) × Fin (N + 1)) :
      p ∈ inducedPairs (Finset.univ.erase i) ↔ p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i := by
    simp [inducedPairs, unorderedPairs]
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

theorem lj8_sublevel_rmin_83647
    (hL7 : ∀ Y : Config 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y)
    (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ -(1982148919215 : ℝ) / 100000000000)
    (i j : Fin 8) (hij : i ≠ j) : (83647 / 100000 : ℝ) ^ 2 < sqDist X i j := by
  let Y : Config 7 := fun k => X (i.succAbove k)
  have hY : CollisionFree Y := fun a b hab =>
    hfree _ _ (Fin.succAbove_right_injective.ne hab)
  have hcluster : -(165053841681 : ℝ) / 10000000000 ≤ inducedEnergy X (Finset.univ.erase i) := by
    rw [inducedEnergy_erase]
    exact hL7 Y hY
  rw [ljEnergy_eq_induced_add_star X i, ← Finset.sum_erase_add _
    (fun k => ljPair (sqDist X i k)) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at hE
  have hcard : ((Finset.univ.erase i).erase j).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  have hrest : -(6 : ℝ) ≤
      ∑ k ∈ (Finset.univ.erase i).erase j, ljPair (sqDist X i k) := by
    simpa [hcard] using Finset.sum_le_sum (s := (Finset.univ.erase i).erase j)
      (fun k _ => ljPair_ge_neg_one (sqDist X i k))
  have hpair : ljPair (sqDist X i j) < (26839 : ℝ) / 10000 := by
    linarith only [hE, hcluster, hrest]
  have hcut : (2684 : ℝ) / 1000 < ljPair ((83647 / 100000 : ℝ) ^ 2) := by
    norm_num [ljPair]
  by_contra! h
  have hmono := ljPair_strictAntiOn.antitoneOn
    (show sqDist X i j ∈ Set.Ioc (0 : ℝ) 1 from ⟨hfree i j hij, h.trans (by norm_num)⟩)
    (show ((83647 / 100000 : ℝ) ^ 2) ∈ Set.Ioc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) h
  linarith only [hpair, hcut, hmono]

theorem lj8_sublevel_rmin_8364
    (hL7 : ∀ Y : Config 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y)
    (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ -(1982148919215 : ℝ) / 100000000000)
    (i j : Fin 8) (hij : i ≠ j) : (8364 / 10000 : ℝ) ^ 2 < sqDist X i j :=
  (show (8364 / 10000 : ℝ) ^ 2 < (83647 / 100000 : ℝ) ^ 2 by norm_num).trans
    (lj8_sublevel_rmin_83647 hL7 X hfree hE i j hij)

theorem lj8_sublevel_rmin_5_6
    (hL7 : ∀ Y : Config 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y)
    (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ -(1982148919215 : ℝ) / 100000000000)
    (i j : Fin 8) (hij : i ≠ j) : (5 / 6 : ℝ) ^ 2 < sqDist X i j :=
  (show (5 / 6 : ℝ) ^ 2 < (8364 / 10000 : ℝ) ^ 2 by norm_num).trans
    (lj8_sublevel_rmin_8364 hL7 X hfree hE i j hij)

/-- Translate particle `i` by `t` times the direction `u`. -/
def translateParticle (X : Config N) (i : Fin N) (u : Fin 3 → ℝ) (t : ℝ) : Config N :=
  fun j a => if j = i then X j a + t * u a else X j a

private theorem inducedEnergy_translateParticle (X : Config N) (i : Fin N)
    (u : Fin 3 → ℝ) (t : ℝ) :
    inducedEnergy (translateParticle X i u t) (Finset.univ.erase i) =
      inducedEnergy X (Finset.univ.erase i) := by
  unfold inducedEnergy
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hp).2
  simp [sqDist, translateParticle, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb]

private theorem ljPair_translateParticle_hasDerivAt (X : Config N) (hfree : CollisionFree X)
    (i j : Fin N) (hij : i ≠ j) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => ljPair (sqDist (translateParticle X i u t) i j))
      ((12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
        coordDot (fun a => X i a - X j a) u) 0 := by
  let q := sqDist X i j
  let d := coordDot (fun a => X i a - X j a) u
  let v := coordDot u u
  have hdist (t : ℝ) : sqDist (translateParticle X i u t) i j =
      q + (2 * d) * t + v * t ^ 2 := by
    simp only [q, d, v, sqDist, coordDot, Fin.sum_univ_three, translateParticle,
      eq_self, ite_true, ite_eq_right hij.symm]
    ring
  have hpoly : HasDerivAt (fun t => q + (2 * d) * t + v * t ^ 2) (2 * d) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * d)).const_add q).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul v) using 1 <;> first | rfl | simp
  have hq : q ≠ 0 := (hfree i j hij).ne'
  simp_rw [hdist]
  have hinv := hpoly.inv (show q + (2 * d) * 0 + v * (0 : ℝ) ^ 2 ≠ 0 by simpa using hq)
  convert (hinv.pow 6).sub ((hinv.pow 3).const_mul 2) using 1
  · rfl
  · change (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * d = _
    norm_num
    field_simp [hq]
    ring

theorem ljEnergy_hasDerivAt_translateParticle_zero (X : Config N) (hfree : CollisionFree X)
    (i : Fin N) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => ljEnergy (translateParticle X i u t))
      (∑ j ∈ Finset.univ.erase i,
        (12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X j a) u) 0 := by
  simp_rw [ljEnergy_eq_induced_add_star (translateParticle X i u _) i,
    inducedEnergy_translateParticle]
  exact (HasDerivAt.fun_sum (u := Finset.univ.erase i)
    (fun j hj => ljPair_translateParticle_hasDerivAt X hfree i j
      (Finset.ne_of_mem_erase hj).symm u)).const_add _

theorem stationary_axial_force_balance (X : Config N) (hfree : CollisionFree X)
    (i j : Fin N) (hij : i ≠ j)
    (hstat : HasDerivAt
      (fun t => ljEnergy (translateParticle X i (fun a => X i a - X j a) t)) 0 0) :
    12 * ((sqDist X i j)⁻¹ ^ 7 - (sqDist X i j)⁻¹ ^ 4) * sqDist X i j =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) := by
  have h := (ljEnergy_hasDerivAt_translateParticle_zero X hfree i
    (fun a => X i a - X j a)).unique hstat
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at h
  have hdot : coordDot (fun a => X i a - X j a) (fun a => X i a - X j a) = sqDist X i j := by
    simp only [coordDot, sqDist, pow_two]
  rw [hdot] at h
  linear_combination -h

end

end LJ8UpperAndSeparation
