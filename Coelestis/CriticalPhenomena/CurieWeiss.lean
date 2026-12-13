import Coelestis.PhaseTransformations.BraggWilliams

/-!
# CP-01 · Curie–Weiss mean-field model (proof)

Proofs of the statements in `CoelestisStatements/CriticalPhenomena/CurieWeiss.lean`, under the
same names. Catalogue id CP-01.

**Proof sketch.** The free energy is the Bragg–Williams free energy of PT-05 with `k = 1`,
`T_c = J`, `T = β⁻¹`, minus the Zeeman term `h m`; PT-05's derivative gives
`f'(m) = −J m − h + β⁻¹ artanh m`, and since `artanh` inverts `tanh`, `f'(m) = 0` iff
`m = tanh(β(J m + h))`. In zero field `T_c m / T = β J m`, and `T_c ≤ T` iff `β J ≤ 1`, so PT-05's
`braggWilliams_selfConsistent_eq_zero` and `braggWilliams_exists_pos_selfConsistent_iff` give the
critical point `β_c J = 1`; a negative solution is turned into a positive one by `m ↦ −m`. In a
field `h > 0`, `g(m) = tanh(β(J m + h)) − m` has `g(0) = tanh(β h) > 0` and `g(1) < 0`, so the
intermediate value theorem gives a root in `(0, 1)`. For uniqueness, `φ(x) = artanh x − x` has
derivative `x²/(1 − x²)`, positive on `(−1, 0)` and `(0, 1)`, so `φ` is strictly increasing on
`(−1, 1)`; two solutions `m₁ < m₂` would give
`artanh m₂ − artanh m₁ = β J (m₂ − m₁) ≤ m₂ − m₁ < artanh m₂ − artanh m₁`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Real Set Coelestis.PhaseTransformations

/-- Curie–Weiss (Weiss molecular-field) free energy per spin, as a function of the magnetization
per spin `m ∈ (−1, 1)`, with exchange `J`, external field `h` and inverse temperature `β`:
`f(m) = −(J/2) m² − h m + β⁻¹ [((1 + m)/2) ln((1 + m)/2) + ((1 − m)/2) ln((1 − m)/2)]`.
It is written as PT-05's Bragg–Williams free energy with `k = 1`, `T_c = J`, `T = β⁻¹`, minus
`h m`; `curieWeissFreeEnergy_eq` gives the explicit formula. -/
noncomputable def curieWeissFreeEnergy (J h β m : ℝ) : ℝ :=
  braggWilliamsFreeEnergy 1 J β⁻¹ m - h * m

/-- The Curie–Weiss critical inverse temperature `β_c = 1/J`. -/
noncomputable def curieWeissCriticalBeta (J : ℝ) : ℝ := J⁻¹

/-- The explicit form of the Curie–Weiss free energy per spin. -/
theorem curieWeissFreeEnergy_eq (J h β m : ℝ) :
    curieWeissFreeEnergy J h β m =
      -(J / 2) * m ^ 2 - h * m +
        β⁻¹ * ((1 + m) / 2 * log ((1 + m) / 2) + (1 - m) / 2 * log ((1 - m) / 2)) := by
  simp only [curieWeissFreeEnergy, braggWilliamsFreeEnergy]
  ring

/-- First derivative: `f'(m) = −J m − h + β⁻¹ artanh m` on `(−1, 1)`. -/
theorem hasDerivAt_curieWeissFreeEnergy (J h β : ℝ) {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (curieWeissFreeEnergy J h β) (-J * m - h + β⁻¹ * artanh m) m := by
  have hBW := hasDerivAt_braggWilliamsFreeEnergy 1 J β⁻¹ hm
  have hZ : HasDerivAt (fun x : ℝ => h * x) h m := by
    simpa using (hasDerivAt_id m).const_mul h
  have := hBW.sub hZ
  convert this using 1
  · funext x; simp [curieWeissFreeEnergy]
  · ring

/-- Stationarity is the self-consistency equation: for `β > 0` and `m ∈ (−1, 1)`,
`f'(m) = 0` iff `m = tanh(β(J m + h))`. -/
theorem curieWeiss_stationary_iff {J h β m : ℝ} (hβ : 0 < β) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    deriv (curieWeissFreeEnergy J h β) m = 0 ↔ m = tanh (β * (J * m + h)) := by
  rw [(hasDerivAt_curieWeissFreeEnergy J h β hm).deriv]
  have hβ' : β ≠ 0 := hβ.ne'
  constructor
  · intro hd
    have hA : artanh m = β * (J * m + h) := by
      field_simp at hd
      linarith
    rw [← hA, tanh_artanh hm]
  · intro hs
    have hA : artanh m = β * (J * m + h) := by rw [hs, artanh_tanh, ← hs]
    rw [hA]
    field_simp
    ring

private theorem zeroField_arg {J β m : ℝ} (hβ : 0 < β) : J * m / β⁻¹ = β * (J * m) := by
  field_simp

private theorem le_inv_of_mul_le_one {J β : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1) : J ≤ β⁻¹ := by
  calc J = β⁻¹ * (β * J) := by field_simp
    _ ≤ β⁻¹ * 1 := mul_le_mul_of_nonneg_left hβJ (inv_pos.mpr hβ).le
    _ = β⁻¹ := mul_one _

/-- Above (or at) the critical temperature, zero field: for `β > 0` and `β J ≤ 1`, the only
solution of `m = tanh(β J m)` is `m = 0`. -/
theorem curieWeiss_zeroField_eq_zero {J β m : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1)
    (hm : m = tanh (β * (J * m))) : m = 0 :=
  braggWilliams_selfConsistent_eq_zero (inv_pos.mpr hβ) (le_inv_of_mul_le_one hβ hβJ)
    (by rw [zeroField_arg hβ]; exact hm)

/-- The self-consistency equation is odd under reversing magnetization and field together:
`m = tanh(β(J m + h))` iff `−m = tanh(β(J(−m) + (−h)))`. -/
theorem curieWeiss_selfConsistent_neg_iff {J h β m : ℝ} :
    m = tanh (β * (J * m + h)) ↔ -m = tanh (β * (J * -m + -h)) := by
  have : β * (J * -m + -h) = -(β * (J * m + h)) := by ring
  rw [this, tanh_neg, neg_inj]

/-- Zero-field ordered solution: for `β > 0`, a solution `m > 0` of `m = tanh(β J m)` exists iff
`β J > 1`. -/
theorem curieWeiss_exists_pos_zeroField_iff {J β : ℝ} (hβ : 0 < β) :
    (∃ m, 0 < m ∧ m = tanh (β * (J * m))) ↔ 1 < β * J := by
  have hT : 0 < β⁻¹ := inv_pos.mpr hβ
  have hiff := braggWilliams_exists_pos_selfConsistent_iff (Tc := J) hT
  simp only [zeroField_arg hβ] at hiff
  rw [hiff]
  constructor
  · intro hlt
    by_contra hge
    exact absurd (le_inv_of_mul_le_one hβ (not_lt.mp hge)) (not_le.mpr hlt)
  · intro hlt
    by_contra hge
    have hJ : J ≤ β⁻¹ := not_lt.mp hge
    have : β * J ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left hJ hβ.le
    rw [mul_inv_cancel₀ hβ.ne'] at this
    linarith

/-- Critical point `β_c J = 1`: for `β > 0`, a nonzero (spontaneously magnetized) solution of
`m = tanh(β J m)` exists iff `β J > 1`. -/
theorem curieWeiss_exists_ne_zero_zeroField_iff {J β : ℝ} (hβ : 0 < β) :
    (∃ m, m ≠ 0 ∧ m = tanh (β * (J * m))) ↔ 1 < β * J := by
  rw [← curieWeiss_exists_pos_zeroField_iff hβ]
  constructor
  · rintro ⟨m, hne, hm⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨-m, by linarith, ?_⟩
      have := (curieWeiss_selfConsistent_neg_iff (h := 0)).mp (by simpa using hm)
      simpa using this
    · exact ⟨m, hpos, hm⟩
  · rintro ⟨m, hpos, hm⟩
    exact ⟨m, hpos.ne', hm⟩

/-- The critical inverse temperature: for `J > 0` and `β > 0`, a nonzero solution of
`m = tanh(β J m)` exists iff `β > β_c = 1/J`. -/
theorem curieWeiss_exists_ne_zero_iff_criticalBeta_lt {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) :
    (∃ m, m ≠ 0 ∧ m = tanh (β * (J * m))) ↔ curieWeissCriticalBeta J < β := by
  rw [curieWeiss_exists_ne_zero_zeroField_iff hβ, curieWeissCriticalBeta, inv_lt_iff_one_lt_mul₀ hJ,
    mul_comm]

private theorem continuous_tanh' : Continuous tanh := by
  have : tanh = fun x => sinh x / cosh x := funext fun x => tanh_eq_sinh_div_cosh x
  rw [this]
  exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'

private theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  have hmem : tanh x ∈ Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_tanh x, tanh_lt_one x⟩
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← artanh_lt_artanh_iff h0 hmem, artanh_zero, artanh_tanh]
  exact hx

/-- Magnetization in a field: for `β > 0` and `h > 0` (any exchange `J`), the self-consistency
equation `m = tanh(β(J m + h))` has a solution `m ∈ (0, 1)`. -/
theorem curieWeiss_exists_pos_of_field {J h β : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    ∃ m ∈ Ioo (0 : ℝ) 1, m = tanh (β * (J * m + h)) := by
  set g : ℝ → ℝ := fun x => tanh (β * (J * x + h)) - x with hg
  have hcont : ContinuousOn g (Icc 0 1) :=
    ((continuous_tanh'.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).add continuous_const))).sub continuous_id).continuousOn
  have hg0 : 0 < g 0 := by
    simp only [hg, mul_zero, zero_add, sub_zero]
    exact tanh_pos_of_pos (mul_pos hβ hh)
  have hg1 : g 1 < 0 := by
    simp only [hg, mul_one]
    linarith [tanh_lt_one (β * (J + h))]
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont ⟨hg1.le, hg0.le⟩
  have hx0 : x ≠ 0 := by rintro rfl; linarith
  have hx1 : x ≠ 1 := by rintro rfl; linarith
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩, ?_⟩
  simp only [hg] at hgx
  linarith

private theorem hasDerivAt_artanh_sub {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => (log (1 + y) - log (1 - y)) / 2 - y)
      (x ^ 2 / (1 - x ^ 2)) x := by
  have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
  have h2 : (1 - x) ≠ 0 := by linarith [hx.2]
  have hL1 := ((hasDerivAt_id x).const_add 1).log h1
  have hL2 := ((hasDerivAt_id x).const_sub 1).log h2
  have := ((hL1.sub hL2).div_const 2).sub (hasDerivAt_id x)
  convert this using 1
  · funext y; simp only [Pi.sub_apply, id]
  simp only [id]
  have h3 : (1 - x ^ 2) ≠ 0 := by
    have : (1 - x ^ 2) = (1 + x) * (1 - x) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp
  ring

private theorem artanh_eq_half_log_sub {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    artanh x = (log (1 + x) - log (1 - x)) / 2 := by
  have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
  have h2 : (1 - x) ≠ 0 := by linarith [hx.2]
  rw [artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩, log_div h1 h2]; ring

private theorem strictMonoOn_aux {D : Set ℝ} (hD : Convex ℝ D) (hsub : D ⊆ Ioo (-1 : ℝ) 1)
    (hpos : ∀ x ∈ interior D, x ≠ 0) :
    StrictMonoOn (fun y => (log (1 + y) - log (1 - y)) / 2 - y) D := by
  refine strictMonoOn_of_deriv_pos hD ?_ ?_
  · intro x hx
    exact (hasDerivAt_artanh_sub (hsub hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hxI := hsub (interior_subset hx)
    rw [(hasDerivAt_artanh_sub hxI).deriv]
    have hx2 : 0 < x ^ 2 := by positivity [hpos x hx]
    have : 0 < 1 - x ^ 2 := by nlinarith [hxI.1, hxI.2]
    positivity

/-- `artanh y − artanh x > y − x` for `−1 < x < y < 1`. -/
private theorem sub_lt_artanh_sub {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hxy : x < y) : y - x < artanh y - artanh x := by
  set φ : ℝ → ℝ := fun y => (log (1 + y) - log (1 - y)) / 2 - y with hφ
  have hR : StrictMonoOn φ (Ico 0 1) :=
    strictMonoOn_aux (convex_Ico 0 1) (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
      (by rw [interior_Ico]; exact fun z hz => hz.1.ne')
  have hL : StrictMonoOn φ (Ioc (-1) 0) :=
    strictMonoOn_aux (convex_Ioc (-1) 0) (fun z hz => ⟨hz.1, by linarith [hz.2]⟩)
      (by rw [interior_Ioc]; exact fun z hz => hz.2.ne)
  have key : φ x < φ y := by
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hR ⟨hx0, hx.2⟩ ⟨by linarith, hy.2⟩ hxy
    · rcases le_or_gt y 0 with hy0 | hy0
      · exact hL ⟨hx.1, hx0.le⟩ ⟨hy.1, hy0⟩ hxy
      · calc φ x < φ 0 := hL ⟨hx.1, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0
          _ < φ y := hR ⟨le_rfl, by norm_num⟩ ⟨hy0.le, hy.2⟩ hy0
  rw [artanh_eq_half_log_sub hx, artanh_eq_half_log_sub hy]
  simp only [hφ] at key
  linarith

/-- Uniqueness for `β J ≤ 1`: if `β J ≤ 1`, the self-consistency equation `m = tanh(β(J m + h))`
has at most one solution, for every field `h`. -/
theorem curieWeiss_selfConsistent_unique {J h β m₁ m₂ : ℝ} (hβJ : β * J ≤ 1)
    (hm₁ : m₁ = tanh (β * (J * m₁ + h))) (hm₂ : m₂ = tanh (β * (J * m₂ + h))) : m₁ = m₂ := by
  have hA : ∀ m, m = tanh (β * (J * m + h)) → artanh m = β * (J * m + h) := by
    intro m hm; rw [hm, artanh_tanh, ← hm]
  have hI : ∀ m, m = tanh (β * (J * m + h)) → m ∈ Ioo (-1 : ℝ) 1 := by
    intro m hm; rw [hm]; exact ⟨neg_one_lt_tanh _, tanh_lt_one _⟩
  have hlt : ∀ a b, a = tanh (β * (J * a + h)) → b = tanh (β * (J * b + h)) → ¬ a < b := by
    intro a b ha hb hab
    have hs := sub_lt_artanh_sub (hI a ha) (hI b hb) hab
    rw [hA a ha, hA b hb] at hs
    have : β * J * (b - a) ≤ b - a := by nlinarith
    nlinarith
  rcases lt_trichotomy m₁ m₂ with h | h | h
  · exact absurd h (hlt _ _ hm₁ hm₂)
  · exact h
  · exact absurd h (hlt _ _ hm₂ hm₁)

/-- Existence and uniqueness for `β J ≤ 1`: for `β > 0` and `β J ≤ 1`, the self-consistency
equation `m = tanh(β(J m + h))` has exactly one solution, for every field `h`. -/
theorem curieWeiss_existsUnique {J h β : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1) :
    ∃! m, m = tanh (β * (J * m + h)) := by
  have hex : ∃ m, m = tanh (β * (J * m + h)) := by
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · obtain ⟨m, -, hm⟩ := curieWeiss_exists_pos_of_field (J := J) hβ (neg_pos.mpr hneg)
      refine ⟨-m, ?_⟩
      have := (curieWeiss_selfConsistent_neg_iff).mp hm
      simpa using this
    · exact ⟨0, by simp⟩
    · obtain ⟨m, -, hm⟩ := curieWeiss_exists_pos_of_field (J := J) hβ hpos
      exact ⟨m, hm⟩
  obtain ⟨m, hm⟩ := hex
  exact ⟨m, hm, fun m' hm' => curieWeiss_selfConsistent_unique hβJ hm' hm⟩

/-- The magnetization has the sign of the field when `β J ≤ 1`: for `β > 0`, `β J ≤ 1` and
`h ≠ 0`, every solution of `m = tanh(β(J m + h))` satisfies `h m > 0`. -/
theorem curieWeiss_field_mul_pos {J h β m : ℝ} (hβ : 0 < β) (hβJ : β * J ≤ 1) (hh : h ≠ 0)
    (hm : m = tanh (β * (J * m + h))) : 0 < h * m := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · obtain ⟨m', hm'I, hm'⟩ := curieWeiss_exists_pos_of_field (J := J) hβ (neg_pos.mpr hneg)
    have hmn := (curieWeiss_selfConsistent_neg_iff).mp hm
    have : -m = m' := curieWeiss_selfConsistent_unique hβJ (by simpa using hmn) hm'
    nlinarith [hm'I.1]
  · obtain ⟨m', hm'I, hm'⟩ := curieWeiss_exists_pos_of_field (J := J) hβ hpos
    have : m = m' := curieWeiss_selfConsistent_unique hβJ hm hm'
    rw [this]; exact mul_pos hpos hm'I.1

end Coelestis.CriticalPhenomena
