import Papers.ElectrocatalysisHER_OER.Defs

namespace Papers.ElectrocatalysisHER_OER.HER

open ChemPaperLib.Dynamics ChemPaperLib.SurfaceAndCatalysis ChemPaperLib.Electrochemistry
  ChemPaperLib.Thermodynamics Set

open scoped Topology
open Filter

noncomputable section

private theorem lift_field (r : VHTRates) (h : ℝ) :
    vhtVF2D r (vhtLift h) = ![-vhtRHS1D r h, vhtRHS1D r h] := by
  funext i
  fin_cases i <;> simp [vhtVF2D, vhtFlux, vhtForward, vhtReverse, vhtLift, vhtRHS1D] <;> ring

private theorem simplex_lift {x : Fin 2 → ℝ} (hx : ClosedSimplex _ x) :
    x 1 ∈ Icc (0 : ℝ) 1 ∧ x = vhtLift (x 1) := by
  have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  refine ⟨⟨hx.1 1, by linarith [hx.1 0]⟩, ?_⟩
  funext i
  fin_cases i
  · change x 0 = 1 - x 1
    linarith
  · rfl

theorem vht_2d_equiv_1d (r : VHTRates) (θ₀ : Fin 2 → ℝ) (θ : ℝ → Fin 2 → ℝ) :
    (IsGlobalForwardSolution (vhtVF2D r) θ₀ θ ∧
      ∀ t ≥ 0, ClosedSimplex (Fin 2) (θ t)) ↔
    (vhtForwardSolution r (θ₀ 1) (fun t => θ t 1) ∧
      (∀ t ≥ 0, θ t 1 ∈ Icc (0 : ℝ) 1) ∧ θ₀ = vhtLift (θ₀ 1) ∧
      EqOn θ (fun t => vhtLift (θ t 1)) (Ici 0)) := by
  rw [isGlobalForwardSolution_iff_ici]
  constructor
  · rintro ⟨⟨hi, hd⟩, hs⟩
    have he t ht := (simplex_lift (hs t ht)).2
    refine ⟨⟨congrFun hi 1, ?_⟩, fun t ht => (simplex_lift (hs t ht)).1,
      hi ▸ he 0 le_rfl, fun _ ht => he _ ht⟩
    intro t ht
    have d := hd t ht
    rw [he t ht, lift_field] at d
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
      |>.comp_hasDerivWithinAt t d
  · rintro ⟨⟨hi, hd⟩, hm, hi₀, he⟩
    have lift₀ := he (mem_Ici.mpr (le_refl (0 : ℝ)))
    refine ⟨⟨lift₀.trans ((congrArg vhtLift hi).trans hi₀.symm), ?_⟩, ?_⟩
    · intro t ht
      have dl : HasDerivWithinAt (fun s => vhtLift (θ s 1))
          (vhtVF2D r (θ t)) (Ici 0) t := by
        rw [he ht, lift_field]
        apply hasFDerivAtFilter_pi'.mpr
        intro i
        fin_cases i
        · exact (hd t ht).const_sub 1
        · exact hd t ht
      exact dl.congr (fun _ h => he h) (he ht)
    · intro t ht
      rw [he ht]
      constructor
      · intro i
        fin_cases i
        · exact sub_nonneg.mpr (hm t ht).2
        · exact (hm t ht).1
      · simp [vhtLift, Fin.sum_univ_two]

/-- Coefficients of the quadratic coverage equation. -/
private def source (r : VHTRates) := (r.kV + r.kmH) + 2 * r.kmT
private def loss (r : VHTRates) := (r.kV + r.kmH) + (r.kmV + r.kH) + 4 * r.kmT
private def quad (r : VHTRates) := 2 * (r.kmT - r.kT)
private def secant (r : VHTRates) (x y : ℝ) := loss r - quad r * (x + y)

private theorem rhs_poly (r : VHTRates) (x : ℝ) :
    vhtRHS1D r x = source r - loss r * x + quad r * x ^ 2 := by
  unfold vhtRHS1D source loss quad
  ring

private theorem rhs_diff (r : VHTRates) (x y : ℝ) :
    vhtRHS1D r x - vhtRHS1D r y = -(x - y) * secant r x y := by
  rw [rhs_poly, rhs_poly]
  unfold secant
  ring

private theorem secant_bound {r : VHTRates} (hr : r.Inward) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    vhtDecayRate r ≤ secant r x y ∧ 0 < vhtDecayRate r := by
  obtain ⟨hA, hB, hp, hq, hl, hh⟩ := hr
  have hxy : 0 ≤ x + y := add_nonneg hx.1 hy.1
  have hxy' : 0 ≤ 2 - (x + y) := by linarith only [hx.2, hy.2]
  unfold vhtDecayRate secant loss quad
  rcases le_total r.kT r.kmT with h | h
  · rw [min_eq_left h]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hxy'], by linarith⟩
  · rw [min_eq_right h]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hxy], by linarith⟩

private theorem steady_spec {r : VHTRates} (hr : r.Inward) :
    vhtSteady r ∈ Ioo (0 : ℝ) 1 ∧ vhtRHS1D r (vhtSteady r) = 0 := by
  have h0 : 0 < vhtRHS1D r 0 := by simpa [vhtRHS1D] using hr.2.2.2.2.1
  have h1 : vhtRHS1D r 1 < 0 := by
    simp [vhtRHS1D]
    linarith [hr.2.2.2.2.2]
  have hc : ContinuousOn (vhtRHS1D r) (Icc 0 1) := by unfold vhtRHS1D; fun_prop
  obtain ⟨z, hz, hf⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc
    (show (0 : ℝ) ∈ Icc (vhtRHS1D r 1) (vhtRHS1D r 0) from ⟨h1.le, h0.le⟩)
  have hi : z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hz.1.lt_of_ne (fun h => ?_), hz.2.lt_of_ne (fun h => ?_)⟩
    · exact h0.ne' (h ▸ hf)
    · exact h1.ne (h ▸ hf)
  have hp := (rhs_poly r z).symm.trans hf
  obtain ⟨hb, hd⟩ := secant_bound hr hz hz
  have hm := hd.trans_le hb
  let Δ := ((r.kmV + r.kH) - (r.kV + r.kmH))^2 +
    4 * source r * ((r.kmV + r.kH) + 2 * r.kT)
  have hsq : secant r z z ^ 2 = Δ := by
    unfold secant quad loss source at *
    dsimp [Δ, source]
    linear_combination 4 * (2 * (r.kmT - r.kT)) * hp
  have hs : Real.sqrt Δ = secant r z z := by rw [← hsq, Real.sqrt_sq hm.le]
  have hL : 0 ≤ loss r := by unfold loss; linarith [hr.1, hr.2.1, hr.2.2.2.1]
  have den : 2 * source r + ((r.kmV + r.kH) - (r.kV + r.kmH)) = loss r := by
    unfold source loss
    ring
  have he : z = vhtSteady r := by
    change z = 2 * source r / ((2 * source r + ((r.kmV + r.kH) - (r.kV + r.kmH))) + Real.sqrt Δ)
    rw [den, hs]
    apply (eq_div_iff (add_pos_of_nonneg_of_pos hL hm).ne').2
    unfold secant
    linear_combination -2 * hp
  simpa only [← he] using And.intro hi hf

private def decay (r : VHTRates) : ℝ := secant r (vhtSteady r) (vhtSteady r)

/-- Explicit solution of the Riccati equation shifted by the steady coverage. -/
private def flow (r : VHTRates) (h₀ t : ℝ) : ℝ :=
  let z := vhtSteady r
  let d := decay r
  let e := h₀ - z
  let Q := quad r * e / d
  let E := Real.exp (-d * t)
  z + e * E / (1 - Q * (1 - E))

private theorem quotient_deriv {f g : ℝ → ℝ} {a b x : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (hx : g x ≠ 0) :
    HasDerivAt (fun y => f y / g y) ((a * g x - f x * b) / (g x)^2) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hden := (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))).mul_const (g x)
  have hd := ((hf.tendsto_slope.mul_const (g x)).sub (hg.tendsto_slope.const_mul (f x))).div
    hden (mul_ne_zero hx hx)
  rw [pow_two]
  apply hd.congr'
  have hn := (hg.continuousAt.eventually_ne hx).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))
  filter_upwards [hn, self_mem_nhdsWithin] with y hy hyx
  change y ≠ x at hyx
  simp only [Pi.div_apply, slope_def_field]
  field_simp [hx, hy, sub_ne_zero.mpr hyx]
  ring

private theorem quotient_algebra (e v D d Q k : ℝ) (hn : D ≠ 0)
    (hk : k * e = d * Q) :
    ((e * (v * (-d))) * D - e * v * (Q * (v * (-d)))) / D ^ 2 =
      (e * v / D) * (k * (e * v / D) - d) := by
  have h : k * (e * v / D) = d * Q * v / D := by
    rw [← hk]
    ring
  rw [h]
  field_simp [hn]
  ring

private theorem explicit_solution {r : VHTRates} (H : r.Inward)
    {h₀ : ℝ} (hinit : h₀ ∈ Icc 0 1) :
    flow r h₀ 0 = h₀ ∧
    (∀ t, 0 ≤ t → HasDerivAt (flow r h₀) (vhtRHS1D r (flow r h₀ t)) t) ∧
    (∀ t, 0 ≤ t → flow r h₀ t ∈ Icc 0 1) ∧
    (∀ t, 0 < t → flow r h₀ t ∈ Ioo 0 1) := by
  let z := vhtSteady r
  let d := decay r
  let e := h₀ - z
  let Q := quad r * e / d
  let E : ℝ → ℝ := fun t => Real.exp (-d * t)
  let D : ℝ → ℝ := fun t => 1 - Q * (1 - E t)
  have hz : z ∈ Ioo 0 1 := (steady_spec H).1
  have hfz : vhtRHS1D r z = 0 := (steady_spec H).2
  have hz' := (show z ∈ Icc 0 1 from ⟨hz.1.le, hz.2.le⟩)
  have hd : 0 < d := by
    obtain ⟨hb, hl⟩ := secant_bound H hz' hz'
    exact hl.trans_le hb
  have hQ : Q < 1 := by
    apply (div_lt_iff₀ hd).2
    obtain ⟨hb, hl⟩ := secant_bound H hinit hz'
    have hm := hl.trans_le hb
    change quad r * (h₀ - z) < 1 * secant r z z
    dsimp [secant] at hm ⊢
    linarith only [hm]
  have hk : quad r * e = d * Q := by
    dsimp [Q]
    field_simp [hd.ne']
  have epos (t : ℝ) : 0 < E t := Real.exp_pos _
  have ele (t : ℝ) (ht : 0 ≤ t) : E t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) ht)
  have elt (t : ℝ) (ht : 0 < t) : E t < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) ht)
  have gap (t : ℝ) : D t - E t = (1 - Q) * (1 - E t) := by
    dsimp [D]
    ring
  have ed (t : ℝ) (ht : 0 ≤ t) : E t ≤ D t := by
    have hn := mul_nonneg (sub_nonneg.mpr hQ.le) (sub_nonneg.mpr (ele t ht))
    linarith only [gap t, hn]
  have dpos (t : ℝ) (ht : 0 ≤ t) : 0 < D t := (epos t).trans_le (ed t ht)
  have shift (y : ℝ) : vhtRHS1D r (z + y) = y * (quad r * y - d) := by
    have hp := (rhs_poly r z).symm.trans hfz
    rw [rhs_poly]
    change source r - loss r * (z + y) + quad r * (z + y) ^ 2 =
      y * (quad r * y - secant r z z)
    unfold secant
    linear_combination hp
  have value (t : ℝ) : flow r h₀ t = z + e * E t / D t := rfl
  have derivation (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (flow r h₀) (vhtRHS1D r (flow r h₀ t)) t := by
    have de : HasDerivAt E (E t * (-d)) t := by
      simpa [E] using (((hasDerivAt_id t).const_mul (-d)).exp)
    have dd : HasDerivAt D (Q * (E t * (-d))) t := by
      convert! (((de.const_sub 1).const_mul Q).const_sub 1) using 1
      ring
    have hh := ((quotient_deriv (de.const_mul e) dd (dpos t ht).ne').const_add z)
    rw [quotient_algebra e (E t) (D t) d Q (quad r) (dpos t ht).ne' hk] at hh
    rw [value t, shift]
    exact hh
  have convex_form (t : ℝ) :
      flow r h₀ t = (1 - E t / D t) * z + (E t / D t) * h₀ := by
    rw [value]
    dsimp [e]
    ring
  refine ⟨?_, derivation, ?_, ?_⟩
  · simp [flow]
  · intro t ht
    let w := E t / D t
    have hw : 0 ≤ w := (div_pos (epos t) (dpos t ht)).le
    have hw' : w ≤ 1 := (div_le_iff₀ (dpos t ht)).2 (by simpa using ed t ht)
    rw [convex_form]
    change (1 - w) * z + w * h₀ ∈ Icc 0 1
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw') hz.1.le)
        (mul_nonneg hw hinit.1)
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hz.2.le),
        mul_nonneg hw (sub_nonneg.mpr hinit.2)]
  · intro t ht
    let w := E t / D t
    have hw : 0 ≤ w := (div_pos (epos t) (dpos t ht.le)).le
    have hw' : w < 1 := by
      apply (div_lt_iff₀ (dpos t ht.le)).2
      have hp := mul_pos (sub_pos.mpr hQ) (sub_pos.mpr (elt t ht))
      linarith only [gap t, hp]
    rw [convex_form]
    change (1 - w) * z + w * h₀ ∈ Ioo 0 1
    constructor
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hw') hz.1)
        (mul_nonneg hw hinit.1)
    · nlinarith only [mul_pos (sub_pos.mpr hw') (sub_pos.mpr hz.2),
        mul_nonneg hw (sub_nonneg.mpr hinit.2)]

/-- A lower bound for the secant loss on a finite interval controls the distance
between two solutions, even when one has no prescribed coverage bounds. -/
private theorem distance_estimate {r : VHTRates} {g h : ℝ → ℝ} {a b T l : ℝ}
    (hg : vhtForwardSolution r a g) (hh : vhtForwardSolution r b h) (hT : 0 ≤ T)
    (hl : ∀ t ∈ Icc 0 T, l ≤ secant r (g t) (h t)) :
    |g T - h T| ≤ |a - b| * Real.exp (-l * T) := by
  let W := fun t => Real.exp (2 * l * t) * (g t - h t)^2
  let D := fun t => W t * (2 * (l - secant r (g t) (h t)))
  have hd t (ht : 0 ≤ t) : HasDerivWithinAt W (D t) (Ici 0) t := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (2 * l * x))
        (Real.exp (2 * l * t) * (2 * l)) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * l)).exp)
    have de := (hg.2 t ht).sub (hh.2 t ht)
    have dw := he.hasDerivWithinAt.mul (de.mul de)
    simp only [W, pow_two]
    convert dw using 1
    dsimp [D, W]
    rw [rhs_diff]
    ring
  have hw : W T ≤ W 0 := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht.1).continuousWithinAt.mono (fun _ hx => hx.1))
    (fun t ht => (hd t ht.1).mono (fun _ hx => le_trans ht.1 hx))
    (B := fun _ => W 0) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hl t ⟨ht.1, ht.2.le⟩))))
    ⟨hT, le_rfl⟩
  have dbl : Real.exp (2 * l * T) = Real.exp (l * T)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : (Real.exp (l * T) * |g T - h T|)^2 ≤ |a - b|^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    simpa [W, hg.1, hh.1, dbl] using hw
  have hab := le_of_sq_le_sq hs (abs_nonneg (a - b))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa only [mul_comm] using hab

theorem vht_existsUnique_ness_and_exp_convergence (r : VHTRates) (hr : r.Inward) :
    let s := vhtSteady r
    0 < vhtDecayRate r ∧ s ∈ Ioo (0 : ℝ) 1 ∧ vhtRHS1D r s = 0 ∧
    (∀ z ∈ Icc (0 : ℝ) 1, vhtRHS1D r z = 0 → z = s) ∧
    ∀ h₀ ∈ Icc (0 : ℝ) 1, ∃ h, vhtForwardSolution r h₀ h ∧
      (∀ g, vhtForwardSolution r h₀ g → EqOn g h (Ici 0)) ∧
      (∀ t ≥ 0, h t ∈ Icc (0 : ℝ) 1) ∧ (∀ t > 0, h t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ≥ 0, |h t - s| ≤ |h₀ - s| * Real.exp (-vhtDecayRate r * t) := by
  let s := vhtSteady r
  obtain ⟨hs, hz⟩ := steady_spec hr
  have hm : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.le⟩
  have hrate := (secant_bound hr hm hm).2
  refine ⟨hrate, hs, hz, ?_, ?_⟩
  · intro z hzm hzz
    have hd := rhs_diff r z s
    rw [hzz, show vhtRHS1D r s = 0 from hz, sub_self] at hd
    have hp := hrate.trans_le (secant_bound hr hzm hm).1
    exact sub_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hp.ne'))
  · intro a ha
    obtain ⟨h0, hd, hc, ho⟩ := explicit_solution hr ha
    have hh : vhtForwardSolution r a (flow r a) :=
      ⟨h0, fun t ht => (hd t ht).hasDerivWithinAt⟩
    refine ⟨_, hh, ?_, hc, ho, ?_⟩
    · intro g hg T hT
      have cg : ContinuousOn g (Icc 0 T) :=
        fun t ht => (hg.2 t ht.1).continuousWithinAt.mono (fun _ hx => hx.1)
      have ch : ContinuousOn (flow r a) (Icc 0 T) :=
        fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
      have cm : ContinuousOn (fun t => secant r (g t) (flow r a t)) (Icc 0 T) := by
        unfold secant
        fun_prop
      obtain ⟨l, hl⟩ := isCompact_Icc.bddBelow_image cm
      have hle := distance_estimate hg hh hT (l := l) (fun _ ht => hl (mem_image_of_mem _ ht))
      exact sub_eq_zero.mp (by simpa using hle)
    · intro t ht
      have he : vhtForwardSolution r s (fun _ => s) := by
        refine ⟨rfl, fun x _ => ?_⟩
        rw [show vhtRHS1D r s = 0 from hz]
        exact (hasDerivAt_const x s).hasDerivWithinAt
      exact distance_estimate hh he ht (fun x hx => (secant_bound hr (hc x hx.1) hm).1)

theorem vht_no_wegscheider_zero_current_counterexample :
    let r : VHTRates := ⟨3, 1, 1, 3, 5, 1⟩
    let h : ℝ := 1 / 2
    r.Pos ∧ (r.kV / r.kmV) * (r.kT / r.kmT) ≠ r.kH / r.kmH ∧
    vhtRHS1D r h = 0 ∧ vhtFlux r (vhtLift h) = ![1, -1, 1] ∧
    ¬ vhtDetailedBalance r h ∧ vhtCurrent r h = 0 := by
  dsimp only
  refine ⟨by norm_num [VHTRates.Pos], by norm_num, by norm_num [vhtRHS1D], ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [vhtFlux, vhtLift, vhtForward, vhtReverse]
  · intro h
    have hV := h 0
    norm_num [vhtFlux, vhtLift, vhtForward, vhtReverse] at hV
  · norm_num [vhtCurrent, vhtFlux, vhtLift, vhtForward, vhtReverse]

private theorem forward_deriv (k α u : ℝ) :
    HasDerivAt (bvForward k α 1) (α * bvForward k α 1 u) u := by
  unfold bvForward
  apply ((((hasDerivAt_id u).const_mul (α * 1)).exp).const_mul k).congr_deriv
  dsimp
  ring

private theorem reverse_deriv (k α u : ℝ) :
    HasDerivAt (bvReverse k α 1) (-(1 - α) * bvReverse k α 1 u) u := by
  unfold bvReverse
  apply ((((hasDerivAt_id u).const_mul (-(1 - α) * 1)).exp).const_mul k).congr_deriv
  dsimp
  ring

private theorem sqrt_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.sqrt x := by
  have d := (hasDerivAt_id (Real.sqrt x)).fun_mul (hasDerivAt_id (Real.sqrt x))
  have hp := Real.sqrt_pos.2 hx
  apply (HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt d
    (by dsimp; linarith) ?_).differentiableAt
  filter_upwards [lt_mem_nhds hx] with y hy
  exact Real.mul_self_sqrt hy.le

private theorem steady_diff (p : VHTBVParams) (u : ℝ) :
    DifferentiableAt ℝ (fun x => vhtSteady (p.ratesAtDrive x)) u := by
  let A := fun x => (p.ratesAtDrive x).kV + (p.ratesAtDrive x).kmH
  let B := fun x => (p.ratesAtDrive x).kmV + (p.ratesAtDrive x).kH
  let C := fun x => A x + 2 * p.kmT
  let L := fun x => 2 * C x + (B x - A x)
  let Δ := fun x => (B x - A x)^2 + 4 * C x * (B x + 2 * p.kT)
  obtain ⟨hv, hmv, hh, hmh, _, _⟩ := p.ratesAtDrive_pos u
  have dA : DifferentiableAt ℝ A u := ((forward_deriv p.kV0 p.αV u).add
    (reverse_deriv p.kmH0 p.αH u)).differentiableAt
  have dB : DifferentiableAt ℝ B u := ((reverse_deriv p.kmV0 p.αV u).add
    (forward_deriv p.kH0 p.αH u)).differentiableAt
  have dC : DifferentiableAt ℝ C u := dA.add_const _
  have dL : DifferentiableAt ℝ L u := (dC.const_mul 2).add (dB.sub dA)
  have dΔ : DifferentiableAt ℝ Δ u := by
    simp only [Δ, pow_two]
    exact ((dB.sub dA).mul (dB.sub dA)).add ((dC.const_mul 4).mul (dB.add_const (2 * p.kT)))
  have hA : 0 < A u := add_pos hv hmh
  have hB : 0 < B u := add_pos hmv hh
  have hC : 0 < C u := by dsimp only [C]; linarith [p.kmT_pos]
  have hΔ : 0 < Δ u := by dsimp only [Δ]; have := p.kT_pos; positivity
  have hL : 0 < L u := by dsimp only [L, C]; linarith [p.kmT_pos]
  have dD := dL.add ((sqrt_diff hΔ).comp u dΔ)
  exact (quotient_deriv (dC.const_mul 2).hasDerivAt dD.hasDerivAt
    (add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)).ne').differentiableAt

private def volmer (r : VHTRates) (s : ℝ) := r.kV * (1 - s) - r.kmV * s
private def heyrovsky (r : VHTRates) (s : ℝ) := r.kH * s - r.kmH * (1 - s)
private def tafel (r : VHTRates) (s : ℝ) := r.kT * (s*s) - r.kmT * ((1-s)*(1-s))

private theorem flux_balance (r : VHTRates) (s : ℝ) :
    volmer r s - heyrovsky r s - 2 * tafel r s = vhtRHS1D r s := by
  unfold volmer heyrovsky tafel vhtRHS1D
  ring

private theorem arm_pos {α x y : ℝ} (hα : α ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < α * x + (1-α) * y := by
  obtain ha | ha := hα.1.eq_or_lt
  · simp [← ha, hy]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg (sub_nonneg.mpr hα.2) hy.le)

private theorem current_deriv_pos (p : VHTBVParams) (u : ℝ) :
    ∃ d > 0, HasDerivAt (vhtSteadyCurrent p) d u := by
  let R := p.ratesAtDrive
  let s := fun x => vhtSteady (R x)
  let q := deriv s u
  have ds : HasDerivAt s q u := (steady_diff p u).hasDerivAt
  let v := (R u).kV + (R u).kmV
  let h := (R u).kH + (R u).kmH
  let k := 2 * ((R u).kT * s u + (R u).kmT * (1 - s u))
  let a := p.αV * ((R u).kV * (1-s u)) + (1-p.αV) * ((R u).kmV * s u)
  let b := p.αH * ((R u).kH * s u) + (1-p.αH) * ((R u).kmH * (1-s u))
  have dV : HasDerivAt (fun x => volmer (R x) (s x)) (a - v*q) u := by
    have d := ((forward_deriv p.kV0 p.αV u).fun_mul (ds.const_sub 1)).sub
      ((reverse_deriv p.kmV0 p.αV u).fun_mul ds)
    apply d.congr_deriv
    dsimp [a, v, R, VHTBVParams.ratesAtDrive]
    ring
  have dH : HasDerivAt (fun x => heyrovsky (R x) (s x)) (b + h*q) u := by
    have d := ((forward_deriv p.kH0 p.αH u).fun_mul ds).sub
      ((reverse_deriv p.kmH0 p.αH u).fun_mul (ds.const_sub 1))
    apply d.congr_deriv
    dsimp [b, h, R, VHTBVParams.ratesAtDrive]
    ring
  have dT : HasDerivAt (fun x => tafel (R x) (s x)) (k*q) u := by
    have d := ((ds.fun_mul ds).const_mul p.kT).sub
      (((ds.const_sub 1).fun_mul (ds.const_sub 1)).const_mul p.kmT)
    apply d.congr_deriv
    dsimp [k, R, VHTBVParams.ratesAtDrive]
    ring
  -- Differentiate the steady flux balance to relate all three current derivatives.
  have bal x : volmer (R x) (s x) - heyrovsky (R x) (s x) - 2 * tafel (R x) (s x) = 0 :=
    (flux_balance _ _).trans (steady_spec (p.ratesAtDrive_pos x).inward).2
  have dz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((a - v*q) - (b + h*q) - 2*(k*q)) u :=
    ((dV.sub dH).sub (dT.const_mul 2)).congr_of_eventuallyEq (Eventually.of_forall fun x => (bal x).symm)
  have zero := dz.unique (hasDerivAt_const u 0)
  obtain ⟨hV, hmV, hH, hmH, hT, hmT⟩ := p.ratesAtDrive_pos u
  have hs : s u ∈ Ioo 0 1 := (steady_spec (p.ratesAtDrive_pos u).inward).1
  have hs' := sub_pos.mpr hs.2
  have ha : 0 < a := arm_pos p.αV_mem (mul_pos hV hs') (mul_pos hmV hs.1)
  have hb : 0 < b := arm_pos p.αH_mem (mul_pos hH hs.1) (mul_pos hmH hs')
  have hk : 0 < k := mul_pos (by norm_num) (add_pos (mul_pos hT hs.1) (mul_pos hmT hs'))
  refine ⟨_, ?_, dV.add dH⟩
  rcases le_total 0 q with hq | hq
  · have hh : 0 < h := add_pos hH hmH
    linarith only [zero, hb, mul_nonneg hh.le hq, mul_nonneg hk.le hq]
  · have hv : 0 < v := add_pos hV hmV
    linarith only [zero, ha, mul_nonpos_of_nonneg_of_nonpos hv.le hq,
      mul_nonpos_of_nonneg_of_nonpos hk.le hq]

theorem vht_polarization_strictMono (p : VHTBVParams) :
    (∀ u, ∃ d > 0, HasDerivAt (vhtSteadyCurrent p) d u) ∧ StrictMono (vhtSteadyCurrent p) := by
  let J := vhtSteadyCurrent p
  have hd (x : ℝ) : HasDerivAt J (deriv J x) x ∧ 0 < deriv J x := by
    obtain ⟨d, hp, h⟩ := current_deriv_pos p x
    exact ⟨h.deriv ▸ h, h.deriv.symm ▸ hp⟩
  have hm : Monotone J := by
    intro a b hab
    exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ => J a) continuousOn_const
      (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) le_rfl
      (fun x _ => (hd x).1.continuousAt.continuousWithinAt)
      (fun x _ => (hd x).1.hasDerivWithinAt) (fun x _ => (hd x).2.le) ⟨hab, le_rfl⟩
  refine ⟨current_deriv_pos p, fun a b hab => (hm hab.le).lt_of_ne ?_⟩
  intro he
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  have hc : HasDerivAt J 0 x := (hasDerivAt_const x (J a)).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hax hxb] with y hy
    exact le_antisymm ((hm hy.2.le).trans_eq he.symm) (hm hy.1.le))
  exact (hd x).2.ne' hc.deriv

private theorem zero_drive (p : VHTBVParams) (hc : p.ThermodynamicallyConsistent) :
    vhtSteadyCurrent p 0 = 0 := by
  let r := p.ratesAtDrive 0
  let s := p.kV0 / (p.kV0 + p.kmV0)
  have hden := add_pos p.kV0_pos p.kmV0_pos
  have hs : s ∈ Icc 0 1 := ⟨(div_pos p.kV0_pos hden).le,
    (div_le_one hden).2 (by linarith [p.kmV0_pos])⟩
  have hvac : 1 - s = p.kmV0 / (p.kV0 + p.kmV0) := by
    dsimp [s]
    field_simp [hden.ne']
    ring
  obtain ⟨hW, hE⟩ := hc
  field_simp [p.kmV0_pos.ne', p.kmT_pos.ne', p.kmH0_pos.ne'] at hW hE
  have hv : volmer r s = 0 := by
    simp [volmer, r, VHTBVParams.ratesAtDrive, bvForward, bvReverse, hvac, s]
    ring
  have hh : heyrovsky r s = 0 := by
    simp [heyrovsky, r, VHTBVParams.ratesAtDrive, bvForward, bvReverse, hvac, s]
    field_simp [hden.ne']
    linarith only [hE]
  have ht : tafel r s = 0 := by
    simp only [tafel, hvac]
    dsimp [r, VHTBVParams.ratesAtDrive, s]
    field_simp [hden.ne']
    apply mul_right_cancel₀ p.kmH0_pos.ne'
    linear_combination p.kV0 * hW + p.kmV0 * p.kmT * hE
  have hz := (vht_existsUnique_ness_and_exp_convergence r (p.ratesAtDrive_pos 0).inward).2.2.2.1
    s hs (by rw [← flux_balance, hv, hh, ht]; ring)
  change volmer r (vhtSteady r) + heyrovsky r (vhtSteady r) = 0
  rw [← hz, hv, hh, add_zero]

theorem vht_ness_nonzero_current_of_overpotential (p : VHTBVParams)
    (hc : p.ThermodynamicallyConsistent) (η : ℝ) (hη : η ≠ 0) :
    let u := -p.f * η
    let r := p.ratesAtDrive u
    let s := vhtSteady r
    ¬ vhtDetailedBalance r s ∧
    0 < (vhtKinetics r (p.ratesAtDrive_pos u)).entropyProduction (vhtLift s) ∧
    vhtSteadyCurrent p u ≠ 0 ∧ η * vhtSteadyCurrent p u < 0 := by
  let u := -p.f * η
  let r := p.ratesAtDrive u
  let s := vhtSteady r
  have hmono := (vht_polarization_strictMono p).2
  have hzero := zero_drive p hc
  have hsign : η * vhtSteadyCurrent p u < 0 := by
    rcases lt_or_gt_of_ne hη with hn | hp
    · have hu : 0 < u := mul_pos_of_neg_of_neg (neg_lt_zero.mpr p.f_pos) hn
      exact mul_neg_of_neg_of_pos hn (hzero ▸ hmono hu)
    · have hu : u < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr p.f_pos) hp
      exact mul_neg_of_pos_of_neg hp (hzero ▸ hmono hu)
  have hj : vhtSteadyCurrent p u ≠ 0 := fun h => by simp [h] at hsign
  have hn : ¬ vhtDetailedBalance r s := by
    intro h
    apply hj
    change vhtFlux r (vhtLift s) 0 + vhtFlux r (vhtLift s) 1 = 0
    rw [h 0, h 1, add_zero]
  let K := vhtKinetics r (p.ratesAtDrive_pos u)
  have hs : s ∈ Ioo 0 1 := (steady_spec (p.ratesAtDrive_pos u).inward).1
  have hm : vhtLift s ∈ K.domain := by
    constructor
    · intro i
      fin_cases i
      · exact sub_pos.mpr hs.2
      · exact hs.1
    · simp [vhtLift, Fin.sum_univ_two]
  refine ⟨hn, (entropyProduction_nonneg K hm).lt_of_ne ?_, hj, hsign⟩
  intro he
  have hf := (entropyProduction_eq_zero_iff K hm).1 he.symm
  exact hn (fun j => sub_eq_zero.mpr (hf j))

end
end Papers.ElectrocatalysisHER_OER.HER
