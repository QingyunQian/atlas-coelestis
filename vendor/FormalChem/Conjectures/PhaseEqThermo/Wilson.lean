import Conjectures.PhaseEqThermo.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PhaseEqThermo
open scoped BigOperators
noncomputable section

variable {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ} {x y z : Fin n → ℝ}

def wilsonDenom (Λ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  ∑ j, Λ i j * x j

def wilsonGmix (Λ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :=
  ∑ i, x i * Real.log (x i / wilsonDenom Λ x i)

def wilsonChemPot (Λ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  Real.log (x i / wilsonDenom Λ x i) + 1 - ∑ k, x k * Λ k i / wilsonDenom Λ x k

theorem wilsonDenom_pos (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (i : Fin n) : 0 < wilsonDenom Λ x i := by
  obtain ⟨j, hj⟩ := hr i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hΛ i k) (hx k).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩

theorem wilsonGmix_eq_ideal_add_excess (hx : x ∈ PosOrthant n)
    (hd : ∀ i, 0 < wilsonDenom Λ x i) :
    wilsonGmix Λ x = (∑ i, x i * Real.log (x i)) + (- ∑ i, x i * Real.log (wilsonDenom Λ x i)) := by
  rw [← sub_eq_add_neg]
  simp only [wilsonGmix, Real.log_div (hx _).ne' (hd _).ne', mul_sub, Finset.sum_sub_distrib]

private theorem perspective {p q u v a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    let L := (p*u+q*v) * Real.log ((p*u+q*v)/(p*a+q*b))
    let R := p*(u*Real.log (u/a)) + q*(v*Real.log (v/b))
    L ≤ R ∧ (L = R ↔ u/a = v/b) := by
  dsimp only
  let D := p*a + q*b
  have hD : 0 < D := by dsimp [D]; positivity
  let A := p*a/D
  let B := q*b/D
  have hA : 0 < A := div_pos (mul_pos hp ha) hD
  have hB : 0 < B := div_pos (mul_pos hq hb) hD
  have hAB : A+B=1 := by dsimp [A,B,D]; field_simp
  have hm : A*(u/a)+B*(v/b)=(p*u+q*v)/D := by dsimp [A,B]; field_simp
  have hw : D*((p*u+q*v)/D) = p*u+q*v := by field_simp
  have hR : D*(A*(u/a * Real.log (u/a))+B*(v/b * Real.log (v/b))) =
      p*(u*Real.log (u/a))+q*(v*Real.log (v/b)) := by dsimp [A,B]; field_simp
  let f := fun r : ℝ => r * Real.log r
  have hJ := Real.strictConvexOn_mul_log
  have h1 : u/a ∈ Set.Ici (0:ℝ) := (div_pos hu ha).le
  have h2 : v/b ∈ Set.Ici (0:ℝ) := (div_pos hv hb).le
  have hL : D * f (A*(u/a)+B*(v/b)) = (p*u+q*v)*Real.log ((p*u+q*v)/D) := by
    rw [hm]; dsimp [f]; rw [← mul_assoc, hw]
  change _ ≤ _ ∧ (_ = _ ↔ _)
  rw [← hL, ← hR]
  refine ⟨mul_le_mul_of_nonneg_left (hJ.convexOn.2 h1 h2 hA.le hB.le hAB) hD.le, ?_⟩
  constructor
  · intro he
    by_contra hne
    exact (mul_lt_mul_of_pos_left (hJ.2 h1 h2 hne hA hB hAB) hD).ne he
  · intro he
    change D * f (A*(u/a)+B*(v/b)) = D*(A*f (u/a)+B*f (v/b))
    rw [he, ← add_mul, ← add_mul, hAB, one_mul, one_mul]

theorem perspective_log_convex {u v a b t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Ioo 0 1) :
    ((1-t)*u+t*v)*Real.log (((1-t)*u+t*v)/((1-t)*a+t*b)) ≤
    (1-t)*(u*Real.log (u/a))+t*(v*Real.log (v/b)) :=
  (perspective (sub_pos.mpr ht.2) ht.1 hu hv ha hb).1

theorem perspective_log_eq_iff {u v a b t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Ioo 0 1) :
    ((1-t)*u+t*v)*Real.log (((1-t)*u+t*v)/((1-t)*a+t*b)) =
    (1-t)*(u*Real.log (u/a))+t*(v*Real.log (v/b)) ↔ u/a = v/b :=
  (perspective (sub_pos.mpr ht.2) ht.1 hu hv ha hb).2

/-- The continuous linear functional with the given coordinate coefficients. -/
def coordFunctional (w : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, w i • ContinuousLinearMap.proj i

@[simp] theorem coordFunctional_apply (w h : Fin n → ℝ) :
    coordFunctional w h = ∑ i, w i * h i := by
  simp [coordFunctional]

private theorem denom_mix (p q : ℝ) (i : Fin n) :
    wilsonDenom Λ (p • x + q • y) i = p * wilsonDenom Λ x i + q * wilsonDenom Λ y i := by
  simp only [wilsonDenom, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm]

private theorem wilson_jensen (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hy : y ∈ PosOrthant n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    wilsonGmix Λ (p • x + q • y) ≤ p * wilsonGmix Λ x + q * wilsonGmix Λ y ∧
    (wilsonGmix Λ (p • x + q • y) = p * wilsonGmix Λ x + q * wilsonGmix Λ y ↔
    ∀ i, x i / wilsonDenom Λ x i = y i / wilsonDenom Λ y i) := by
  have h i := perspective hp hq (hx i) (hy i)
    (wilsonDenom_pos hΛ hr hx i) (wilsonDenom_pos hΛ hr hy i)
  simp only [wilsonGmix, denom_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum (fun i _ => (h i).1), ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => (h i).1)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i => (h i).2

theorem wilsonGmix_convexOn_posOrthant_of_nonneg (hΛ : ∀ i j, 0 ≤ Λ i j)
    (hr : ∀ i, ∃ j, 0 < Λ i j) : ConvexOn ℝ (PosOrthant n) (wilsonGmix Λ) := by
  refine ⟨convex_posOrthant n, ?_⟩
  intro x hx y hy p q hp hq hpq
  rcases eq_or_lt_of_le hp with e|hp
  · subst p; simp_all
  rcases eq_or_lt_of_le hq with e|hq
  · subst q; simp_all
  exact (wilson_jensen hΛ hr hx hy hp hq).1

theorem wilsonGmix_convexOn_openSimplex_of_nonneg (hΛ : ∀ i j, 0 ≤ Λ i j)
    (hr : ∀ i, ∃ j, 0 < Λ i j) : ConvexOn ℝ (OpenSimplex n) (wilsonGmix Λ) :=
  (wilsonGmix_convexOn_posOrthant_of_nonneg hΛ hr).subset (fun _ h => h.1) (convex_openSimplex n)

theorem wilsonGmix_convexOn_posOrthant (hΛ : ∀ i j, 0 < Λ i j) :
    ConvexOn ℝ (PosOrthant n) (wilsonGmix Λ) :=
  wilsonGmix_convexOn_posOrthant_of_nonneg (fun i j => (hΛ i j).le) (fun i => ⟨i, hΛ i i⟩)

theorem wilsonGmix_convexOn_openSimplex (hΛ : ∀ i j, 0 < Λ i j) :
    ConvexOn ℝ (OpenSimplex n) (wilsonGmix Λ) :=
  wilsonGmix_convexOn_openSimplex_of_nonneg (fun i j => (hΛ i j).le) (fun i => ⟨i, hΛ i i⟩)

theorem wilsonGmix_eq_iff_ratios (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hy : y ∈ PosOrthant n) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    wilsonGmix Λ ((1-t) • x + t • y) = (1-t) * wilsonGmix Λ x + t * wilsonGmix Λ y ↔
    ∀ i, x i / wilsonDenom Λ x i = y i / wilsonDenom Λ y i :=
  (wilson_jensen hΛ hr hx hy (sub_pos.mpr ht.2) ht.1).2

private theorem ratios_iff_ray (hΛ : ∀ i j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hy : y ∈ PosOrthant n) :
    (∀ i, x i / wilsonDenom Λ x i = y i / wilsonDenom Λ y i) ↔
    ∃ c : ℝ, 0 < c ∧ y = c • x := by
  have hd {w : Fin n → ℝ} (hw : w ∈ PosOrthant n) (i : Fin n) := wilsonDenom_pos (fun i j => (hΛ i j).le) (fun i => ⟨i, hΛ i i⟩) hw i
  constructor
  · intro h
    cases isEmpty_or_nonempty (Fin n) with
    | inl he => exact ⟨1, one_pos, funext fun i => isEmptyElim i⟩
    | inr hn =>
      obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => y i / x i)
        Finset.univ_nonempty
      let c := y k / x k
      have hc : 0 < c := div_pos (hy k) (hx k)
      have hle i : y i ≤ c * x i := (div_le_iff₀ (hx i)).mp (hmax i (Finset.mem_univ _))
      have hk := (div_eq_div_iff (hd hx k).ne' (hd hy k).ne').mp (h k)
      have he : wilsonDenom Λ y k = c * wilsonDenom Λ x k := by
        dsimp [c]; field_simp [(hx k).ne']; linarith
      unfold wilsonDenom at he
      rw [Finset.mul_sum] at he
      have hs i (_ : i ∈ Finset.univ) : Λ k i * y i ≤ c * (Λ k i * x i) := by
        simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hle i) (hΛ k i).le
      have hall := (Finset.sum_eq_sum_iff_of_le hs).mp he
      refine ⟨c, hc, funext fun i => ?_⟩
      have hi := hall i (Finset.mem_univ _)
      change y i = c * x i
      exact mul_left_cancel₀ (hΛ k i).ne' (hi.trans (by ring))
  · rintro ⟨c, hc, rfl⟩ i
    have hs : wilsonDenom Λ (c • x) i = c * wilsonDenom Λ x i := by
      simp only [wilsonDenom, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    simp only [hs, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem wilsonGmix_eq_iff_ray (hΛ : ∀ i j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hy : y ∈ PosOrthant n) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    wilsonGmix Λ ((1-t) • x + t • y) = (1-t) * wilsonGmix Λ x + t * wilsonGmix Λ y ↔
    ∃ c : ℝ, 0 < c ∧ y = c • x :=
  (wilsonGmix_eq_iff_ratios (fun i j => (hΛ i j).le) (fun i => ⟨i,hΛ i i⟩) hx hy ht).trans
    (ratios_iff_ray hΛ hx hy)

private theorem simplex_ray {c : ℝ} (hx : x ∈ OpenSimplex n) (hy : y ∈ OpenSimplex n)
    (he : y = c • x) : x = y := by
  have hs := hy.2
  rw [he] at hs
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2, mul_one] at hs
  simpa [hs] using he.symm

theorem wilsonGmix_strictConvexOn_openSimplex (hΛ : ∀ i j, 0 < Λ i j) :
    StrictConvexOn ℝ (OpenSimplex n) (wilsonGmix Λ) := by
  refine ⟨convex_openSimplex n, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  have H := wilson_jensen (fun i j => (hΛ i j).le) (fun i => ⟨i,hΛ i i⟩) hx.1 hy.1 hp hq
  apply lt_of_le_of_ne H.1
  intro he
  obtain ⟨_, _, hc⟩ := (ratios_iff_ray hΛ hx.1 hy.1).mp (H.2.mp he)
  exact hxy (simplex_ray hx hy hc)

theorem wilsonGmix_strictConvexOn_standard (hdiag : ∀ i, Λ i i = 1)
    (hpos : ∀ i j, i ≠ j → 0 < Λ i j) : StrictConvexOn ℝ (OpenSimplex n) (wilsonGmix Λ) := by
  apply wilsonGmix_strictConvexOn_openSimplex
  intro i j
  by_cases he : i = j
  · subst j; rw [hdiag]; exact one_pos
  · exact hpos i j he

theorem wilsonGmix_identity (x : Fin n → ℝ) : wilsonGmix (1 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  classical
  have hd i : wilsonDenom (1 : Matrix (Fin n) (Fin n) ℝ) x i = x i := by
    simp [wilsonDenom, Matrix.one_apply, ite_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x i = 0 <;> simp [hd, hi]

theorem wilson_no_phase_split (hΛ : ∀ i j, 0 < Λ i j) {k : ℕ} {α : Fin k → ℝ}
    {phases : Fin k → Fin n → ℝ} {z : Fin n → ℝ} :
    ¬ IsPhaseSplit (wilsonGmix Λ) k α phases z :=
  StrictConvexOn_no_phase_split (wilsonGmix_strictConvexOn_openSimplex hΛ)

private theorem chemPot_pair (w z : Fin n → ℝ) :
    ∑ i, w i * wilsonChemPot Λ z i =
    ∑ i, (w i * (Real.log (z i / wilsonDenom Λ z i) + 1) -
      z i / wilsonDenom Λ z i * wilsonDenom Λ w i) := by
  simp only [wilsonChemPot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, wilsonDenom]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem wilson_euler (hd : ∀ i, 0 < wilsonDenom Λ x i) :
    ∑ i, x i * wilsonChemPot Λ x i = wilsonGmix Λ x := by
  rw [chemPot_pair, wilsonGmix]
  exact Finset.sum_congr rfl fun i _ => by field_simp [(hd i).ne']; ring

theorem wilson_hasFDerivAt (hx : x ∈ PosOrthant n) (hd : ∀ i, 0 < wilsonDenom Λ x i) :
    HasFDerivAt (wilsonGmix Λ) (coordFunctional (wilsonChemPot Λ x)) x := by
  let P (i : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let D (i : Fin n) := coordFunctional (Λ i)
  have hD i : HasFDerivAt (fun w => wilsonDenom Λ w i) (D i) x := by
    have he : (fun w => wilsonDenom Λ w i) = (D i : (Fin n → ℝ) → ℝ) :=
      funext fun w => (coordFunctional_apply (Λ i) w).symm
    rw [he]; exact (D i).hasFDerivAt
  have hP i : HasFDerivAt (fun w : Fin n → ℝ => w i) (P i) x := hasFDerivAt_apply i x
  let T (i : Fin n) := x i • ((x i)⁻¹ • P i - (wilsonDenom Λ x i)⁻¹ • D i) +
    (Real.log (x i) - Real.log (wilsonDenom Λ x i)) • P i
  have hT i : HasFDerivAt (fun w => w i * Real.log (w i / wilsonDenom Λ w i)) (T i) x := by
    apply ((hP i).mul (((hP i).log (hx i).ne').sub ((hD i).log (hd i).ne'))).congr_of_eventuallyEq
    filter_upwards [(hP i).continuousAt.eventually_ne (hx i).ne',
      (hD i).continuousAt.eventually_ne (hd i).ne'] with w hw hw'
    simp only [Pi.mul_apply, Pi.sub_apply, Real.log_div hw hw']
  have H := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hT i)
  suffices he : ∑ i, T i = coordFunctional (wilsonChemPot Λ x) by rwa [he] at H
  ext w
  rw [coordFunctional_apply]
  simp_rw [mul_comm (wilsonChemPot Λ x _) _]
  rw [chemPot_pair]
  simp only [sum_apply, T, add_apply, sub_apply,
    smul_apply, smul_eq_mul, P, D, ContinuousLinearMap.proj_apply,
    coordFunctional_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hx i).ne' (hd i).ne']
  change _ * (_ * _ - _ * wilsonDenom Λ w i) + _ = _
  field_simp [(hx i).ne', (hd i).ne']; ring

theorem wilson_tpd_closed (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hz : z ∈ PosOrthant n) :
    tpdFromChemPot (wilsonChemPot Λ) x z = ∑ i, x i *
      (Real.log (x i * wilsonDenom Λ z i / (z i * wilsonDenom Λ x i)) +
      (z i * wilsonDenom Λ x i) / (x i * wilsonDenom Λ z i) - 1) := by
  have hdx := wilsonDenom_pos hΛ hr hx
  have hdz := wilsonDenom_pos hΛ hr hz
  unfold tpdFromChemPot
  simp_rw [mul_sub (x _) (wilsonChemPot Λ x _) (wilsonChemPot Λ z _)]
  rw [Finset.sum_sub_distrib, wilson_euler hdx, chemPot_pair, wilsonGmix, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have A := hx i
  have B := hz i
  have C := hdx i
  have D := hdz i
  rw [Real.log_div (mul_pos A D).ne' (mul_pos B C).ne', Real.log_mul A.ne' D.ne',
    Real.log_mul B.ne' C.ne', Real.log_div A.ne' C.ne', Real.log_div B.ne' D.ne']
  field_simp; ring

private def logGap (s : ℝ) := s - 1 - Real.log s

private theorem gap_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ logGap s :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hs)

private theorem gap_zero {s : ℝ} (hs : 0 < s) (he : logGap s = 0) : s = 1 := by
  by_contra h
  exact (Real.log_lt_sub_one_of_pos hs h).ne (by linarith [show s - 1 - Real.log s = 0 from he])

private theorem tpd_gap (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hz : z ∈ PosOrthant n) :
    tpdFromChemPot (wilsonChemPot Λ) x z = ∑ i, x i * logGap
      (z i * wilsonDenom Λ x i / (x i * wilsonDenom Λ z i)) := by
  rw [wilson_tpd_closed hΛ hr hx hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inv_div, Real.log_inv]
  unfold logGap
  ring

theorem wilson_tpd_nonneg (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ PosOrthant n) (hz : z ∈ PosOrthant n) : 0 ≤ tpdFromChemPot (wilsonChemPot Λ) x z := by
  rw [tpd_gap hΛ hr hx hz]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (gap_nonneg (div_pos
    (mul_pos (hz i) (wilsonDenom_pos hΛ hr hx i)) (mul_pos (hx i) (wilsonDenom_pos hΛ hr hz i))))

theorem wilson_tpd_zero_iff (hΛ : ∀ i j, 0 < Λ i j) (hx : x ∈ OpenSimplex n)
    (hz : z ∈ OpenSimplex n) : tpdFromChemPot (wilsonChemPot Λ) x z = 0 ↔ x = z := by
  have hN i j := (hΛ i j).le
  have hr i : ∃ j, 0 < Λ i j := ⟨i, hΛ i i⟩
  have A := wilsonDenom_pos hN hr hx.1
  have B := wilsonDenom_pos hN hr hz.1
  have hp i := div_pos (mul_pos (hz.1 i) (A i)) (mul_pos (hx.1 i) (B i))
  constructor
  · rw [tpd_gap hN hr hx.1 hz.1, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hx.1 i).le (gap_nonneg (hp i)))]
    intro h
    have H i := gap_zero (hp i) ((mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left (hx.1 i).ne')
    obtain ⟨_, _, he⟩ := (ratios_iff_ray hΛ hx.1 hz.1).mp (fun i => by
      apply (div_eq_div_iff (A i).ne' (B i).ne').mpr
      simpa using ((div_eq_iff (mul_pos (hx.1 i) (B i)).ne').mp (H i)).symm)
    exact simplex_ray hx hz he
  · rintro rfl; simp [tpdFromChemPot]

theorem wilson_no_negative_tpd (hΛ : ∀ i j, 0 ≤ Λ i j) (hr : ∀ i, ∃ j, 0 < Λ i j)
    (hx : x ∈ OpenSimplex n) (hz : z ∈ OpenSimplex n) : ¬ tpdFromChemPot (wilsonChemPot Λ) x z < 0 :=
  (wilson_tpd_nonneg hΛ hr hx.1 hz.1).not_gt

theorem wilson_chemPot_injective (hΛ : ∀ i j, 0 < Λ i j) (hx : x ∈ OpenSimplex n)
    (hy : y ∈ OpenSimplex n) (he : ∀ i, wilsonChemPot Λ x i = wilsonChemPot Λ y i) : x = y :=
  (wilson_tpd_zero_iff hΛ hx hy).mp (by simp [tpdFromChemPot, he])

theorem wilson_no_common_tangent (hΛ : ∀ i j, 0 < Λ i j) :
    ¬ IsCommonTangentEquilibrium (wilsonChemPot Λ) x y := by
  rintro ⟨hx, hy, hne, he, _⟩
  exact hne (wilson_chemPot_injective hΛ hx hy he)

end
end PhaseEqThermo
