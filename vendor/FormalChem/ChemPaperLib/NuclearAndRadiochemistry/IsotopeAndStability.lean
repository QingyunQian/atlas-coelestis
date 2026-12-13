import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isotopes, stability, and fractionation

## ModelAssumptions

* Bethe–Weizsäcker. At fixed positive mass number `A`, the spherical liquid-drop
  approximation retains the atomic hydrogen and neutron mass contributions and the
  smooth Coulomb and asymmetry terms with positive coefficients. Terms constant along
  the isobaric chain may be dropped. The continuous model deliberately omits pairing,
  which alternates with the parity of charge at even mass number. Integer charges
  range from zero to `⌊A⌋₊`; adjacent charges can tie in this smooth model.
* Rayleigh fractionation. Material is progressively removed from an initially closed
  reservoir in instantaneous equilibrium, with constant positive fractionation factor
  `α`, initial isotope ratio `R0 > 0`, and remaining fraction `0 < f ≤ 1`.
* Kinetic isotope effect (KIE). The full single-mode harmonic partition function
  `q_vib(ω) = 1 / (2 sinh(c ω / T))` includes zero-point energy and thermal
  excitations, with `c = ħ / (2 k_B) > 0` and absolute temperature `T > 0`. The
  transition state loses this reaction-coordinate mode. Its contribution to the
  rate ratio is therefore `k_H / k_D = q_vib(ω_D) / q_vib(ω_H)`. Isotope substitution
  preserves the positive force constant. Frequencies use the positive square root,
  and a larger reduced mass gives a lower frequency.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

noncomputable section

open Set Filter
open scoped Topology

/-- Smooth charge-dependent mass along an isobaric chain. -/
def bwMass (A aC aA mH mn Z : ℝ) : ℝ :=
  mH * Z + mn * (A - Z) + aC * Z ^ 2 * A ^ (-(1 / 3 : ℝ)) + aA * (A - 2 * Z) ^ 2 / A

/-- Stationary charge, using the neutron minus atomic hydrogen mass difference. -/
def betaStableZ (A aC aA mH mn : ℝ) : ℝ :=
  (4 * aA + (mn - mH)) / (2 * (aC * A ^ (-(1 / 3 : ℝ)) + 4 * aA / A))

section Mass
variable {A aC aA mH mn : ℝ}

private theorem curvature_pos (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) :
    0 < 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ)) :=
  add_pos (div_pos (mul_pos (by norm_num) ha) hA) (mul_pos hC (Real.rpow_pos_of_pos hA _))

theorem bwMass_eq_quadratic (hA : 0 < A) (Z : ℝ) :
    bwMass A aC aA mH mn Z =
      (4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))) * Z ^ 2 +
      (mH - mn - 4 * aA) * Z + (aA + mn) * A := by
  unfold bwMass
  field_simp [hA.ne']
  ring

theorem bwMass_strictConvex (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) :
    StrictConvexOn ℝ univ (bwMass A aC aA mH mn) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy s t hs ht hst
  simp only [smul_eq_mul, bwMass_eq_quadratic hA]
  generalize hq : 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ)) = q
  have hpos := hq ▸ curvature_pos hA hC ha
  have hgap := mul_pos (mul_pos (mul_pos hpos hs) ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  rw [show t = 1 - s by linarith] at hgap ⊢
  linarith only [hgap]

theorem bwMass_sub_betaStableZ (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) (Z : ℝ) :
    bwMass A aC aA mH mn Z - bwMass A aC aA mH mn (betaStableZ A aC aA mH mn) =
      (4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))) * (Z - betaStableZ A aC aA mH mn) ^ 2 := by
  simp only [bwMass_eq_quadratic hA, betaStableZ, add_comm (aC * _)]
  generalize hq : 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ)) = q
  have hpos := hq ▸ curvature_pos hA hC ha
  field_simp [hpos.ne']
  ring

theorem bwMass_ge (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) (Z : ℝ) :
    bwMass A aC aA mH mn (betaStableZ A aC aA mH mn) ≤ bwMass A aC aA mH mn Z := by
  rw [← sub_nonneg, bwMass_sub_betaStableZ hA hC ha]
  exact mul_nonneg (curvature_pos hA hC ha).le (sq_nonneg _)

theorem bwMass_eq_iff (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) (Z : ℝ) :
    bwMass A aC aA mH mn Z = bwMass A aC aA mH mn (betaStableZ A aC aA mH mn) ↔
      Z = betaStableZ A aC aA mH mn := by
  rw [← sub_eq_zero, bwMass_sub_betaStableZ hA hC ha]
  rw [mul_eq_zero, or_iff_right (curvature_pos hA hC ha).ne', pow_eq_zero_iff (by decide : 2 ≠ 0),
    sub_eq_zero]

/-- Both bounding charges are feasible, and their smaller mass attains the integer minimum. -/
theorem bwMass_int_min_le_floor_ceil (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA)
    (h0 : 0 ≤ betaStableZ A aC aA mH mn) (hmax : betaStableZ A aC aA mH mn ≤ ⌊A⌋₊) :
    let z := betaStableZ A aC aA mH mn
    let M := bwMass A aC aA mH mn
    ⌊z⌋₊ ≤ ⌊A⌋₊ ∧ ⌈z⌉₊ ≤ ⌊A⌋₊ ∧ ∀ n : ℕ, n ≤ ⌊A⌋₊ → min (M ⌊z⌋₊) (M ⌈z⌉₊) ≤ M n := by
  intro z M
  refine ⟨Nat.floor_le_of_le hmax, Nat.ceil_le.mpr hmax, ?_⟩
  intro n _
  have compare {x y : ℝ} (h : (x - z) ^ 2 ≤ (y - z) ^ 2) : M x ≤ M y := by
    have hg := mul_le_mul_of_nonneg_left h (curvature_pos hA hC ha).le
    simpa only [← bwMass_sub_betaStableZ hA hC ha, sub_le_sub_iff_right, z] using hg
  rcases le_total (n : ℝ) z with hn | hn
  · apply (min_le_left _ _).trans
    apply compare
    have hfloor : (n : ℝ) ≤ ⌊z⌋₊ := Nat.cast_le.mpr ((Nat.le_floor_iff h0).mpr hn)
    have hbelow := Nat.floor_le h0
    nlinarith [mul_nonneg (sub_nonneg.mpr hfloor)
      (show 0 ≤ (z - n) + (z - ⌊z⌋₊) by linarith)]
  · apply (min_le_right _ _).trans
    apply compare
    have hceil : (⌈z⌉₊ : ℝ) ≤ n := Nat.cast_le.mpr (Nat.ceil_le.mpr hn)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Nat.le_ceil z)) (sub_le_sub_right hceil z) 2

/-- If the continuous optimum is beyond the last feasible integer, that endpoint
has strictly smaller mass than every other feasible charge. -/
theorem bwMass_int_min_at_floor (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA)
    (hz : (⌊A⌋₊ : ℝ) < betaStableZ A aC aA mH mn) {n : ℕ} (hn : n < ⌊A⌋₊) :
    bwMass A aC aA mH mn ⌊A⌋₊ < bwMass A aC aA mH mn n := by
  let z := betaStableZ A aC aA mH mn
  have hn' : (n : ℝ) < ⌊A⌋₊ := Nat.cast_lt.mpr hn
  have hs : ((⌊A⌋₊ : ℝ) - z) ^ 2 < ((n : ℝ) - z) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hn') (show 0 < (z - n) + (z - ⌊A⌋₊) by dsimp [z]; linarith)]
  have hg := mul_lt_mul_of_pos_left hs (curvature_pos hA hC ha)
  simpa only [z, ← bwMass_sub_betaStableZ hA hC ha, sub_lt_sub_iff_right] using hg

end Mass

/-- Isotope ratio in the remaining reservoir at fraction `f`. -/
def rayleighR (R0 α f : ℝ) : ℝ := R0 * f ^ (α - 1)

section Rayleigh
variable {R0 α f : ℝ}

private theorem power_deriv {p : ℝ} (hf : 0 < f) :
    HasDerivAt (fun x : ℝ => x ^ p) (p * f ^ p / f) f := by
  simpa only [Real.rpow_sub hf, Real.rpow_one, mul_div_assoc] using
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hf.ne'))

theorem rayleighR_hasDerivAt (_hR : 0 < R0) (_hα : 0 < α) (hf : 0 < f) :
    HasDerivAt (rayleighR R0 α) ((α - 1) * rayleighR R0 α f / f) f := by
  unfold rayleighR
  convert (power_deriv (p := α - 1) hf).const_mul R0 using 1
  ring

theorem rayleighR_unique (_hR : 0 < R0) (_hα : 0 < α) {R : ℝ → ℝ}
    (hODE : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivAt R ((α - 1) * R x / x) x)
    (h1 : R 1 = R0) : ∀ f ∈ Ioc (0 : ℝ) 1, R f = rayleighR R0 α f := by
  let g (x : ℝ) := R x / x ^ (α - 1)
  have hd (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : HasDerivAt g 0 x := by
    have hp := Real.rpow_pos_of_pos hx.1 (α - 1)
    convert (hODE x hx).div (power_deriv (p := α - 1) hx.1) hp.ne' using 1
    ring
  intro f hf
  have he := (convex_Ioc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      apply ContinuousLinearMap.ext_ring
      rw [fderivWithin_derivWithin, (hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 x hx)]
      rfl) hf (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)
  have he' : R f / f ^ (α - 1) = R0 := by simpa [g, h1] using he
  exact (div_eq_iff (Real.rpow_pos_of_pos hf.1 _).ne').mp he'

theorem rayleighR_strictMono (hR : 0 < R0) (hα : 1 < α) :
    StrictMonoOn (rayleighR R0 α) (Ioc 0 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hα) hx.1.le hy.1.le hxy) hR

theorem rayleighR_strictAnti (hR : 0 < R0) (_hα : 0 < α) (hlt : α < 1) :
    StrictAntiOn (rayleighR R0 α) (Ioc 0 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt) hx.1 hy.1 hxy) hR

theorem rayleighR_const (R0 f : ℝ) : rayleighR R0 1 f = R0 := by simp [rayleighR]

end Rayleigh

/-- Rate ratio from the reaction-coordinate partition functions in the two reactants. -/
def kieRatio (c ωH ωD T : ℝ) : ℝ :=
  Real.sinh (c * ωH / T) / Real.sinh (c * ωD / T)

section Vibration
variable {c ωH ωD T : ℝ}

theorem kieRatio_gt_one (hc : 0 < c) (hD : 0 < ωD) (hDH : ωD < ωH) (hT : 0 < T) :
    1 < kieRatio c ωH ωD T := by
  apply (one_lt_div (Real.sinh_pos_iff.mpr (div_pos (mul_pos hc hD) hT))).mpr
  exact Real.sinh_lt_sinh.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hDH hc) hT)

/-- Logarithmic response of a mode to inverse temperature, `u coth u`. -/
private def response (u : ℝ) : ℝ := u * Real.cosh u / Real.sinh u

private theorem response_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt response ((Real.sinh u * Real.cosh u - u) / Real.sinh u ^ 2) u := by
  have hs := (Real.sinh_pos_iff.mpr hu).ne'
  convert ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).div (Real.hasDerivAt_sinh u) hs using 1
  · rfl
  · simp only [Pi.mul_apply, id_eq, one_mul]
    congr 1
    linarith only [congrArg (u * ·) (Real.cosh_sq u)]

private theorem response_strictMono : StrictMonoOn response (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx => (response_deriv hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(response_deriv hx').deriv]
  have h := Real.self_lt_sinh_iff.mpr (show 0 < 2 * x by linarith)
  rw [Real.sinh_two_mul] at h
  exact div_pos (by linarith) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hx'))

private theorem log_mode_deriv {a : ℝ} (ha : 0 < a) (hT : 0 < T) :
    HasDerivAt (fun t : ℝ => Real.log (Real.sinh (a / t))) (-response (a / T) / T) T := by
  have hs := (Real.sinh_pos_iff.mpr (div_pos ha hT)).ne'
  have hd := (hasDerivAt_const T a).div (hasDerivAt_id T) hT.ne'
  convert hd.sinh.log hs using 1
  · rfl
  · simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one, response]
    ring

theorem kieRatio_strictAnti_T (hc : 0 < c) (hD : 0 < ωD) (hDH : ωD < ωH) :
    StrictAntiOn (kieRatio c ωH ωD) (Ioi 0) := by
  let L (t : ℝ) := Real.log (Real.sinh (c * ωH / t)) - Real.log (Real.sinh (c * ωD / t))
  have hH := hD.trans hDH
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt L ((response (c * ωD / t) - response (c * ωH / t)) / t) t := by
    convert (log_mode_deriv (mul_pos hc hH) ht).sub (log_mode_deriv (mul_pos hc hD) ht) using 1
    ring
  have hL : StrictAntiOn L (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (f := L) (convex_Ioi (0 : ℝ))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    apply div_neg_of_neg_of_pos (sub_neg.mpr ?_) ht'
    exact response_strictMono (div_pos (mul_pos hc hD) ht') (div_pos (mul_pos hc hH) ht')
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hDH hc) ht')
  have hlog (t : ℝ) (ht : 0 < t) : Real.log (kieRatio c ωH ωD t) = L t :=
    Real.log_div (Real.sinh_pos_iff.mpr (div_pos (mul_pos hc hH) ht)).ne'
      (Real.sinh_pos_iff.mpr (div_pos (mul_pos hc hD) ht)).ne'
  intro x hx y hy hxy
  apply (Real.log_lt_log_iff (zero_lt_one.trans (kieRatio_gt_one hc hD hDH hy))
    (zero_lt_one.trans (kieRatio_gt_one hc hD hDH hx))).mp
  rw [hlog x hx, hlog y hy]
  exact hL hx hy hxy

/-- The hyperbolic addition formula bounds the ratio below by the difference
of its two arguments, which diverges as the temperature tends to zero from above. -/
theorem tendsto_kieRatio_atZero (hc : 0 < c) (hD : 0 < ωD) (hDH : ωD < ωH) :
    Tendsto (kieRatio c ωH ωD) (𝓝[>] 0) atTop := by
  have hgap : Tendsto (fun t : ℝ => c * (ωH - ωD) / t) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hc (sub_pos.mpr hDH))
  refine tendsto_atTop_mono' _ ?_ hgap
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let d := c * (ωH - ωD) / t
  let u := c * ωD / t
  have hd : 0 < d := div_pos (mul_pos hc (sub_pos.mpr hDH)) ht'
  have hu : 0 < u := div_pos (mul_pos hc hD) ht'
  change d ≤ Real.sinh (c * ωH / t) / Real.sinh u
  apply (le_div_iff₀ (Real.sinh_pos_iff.mpr hu)).mpr
  rw [show c * ωH / t = u + d by dsimp [u, d]; ring, Real.sinh_add]
  have hdc := (Real.self_lt_sinh_iff.mpr hd).trans (Real.sinh_lt_cosh d)
  nlinarith [mul_lt_mul_of_pos_right hdc (Real.sinh_pos_iff.mpr hu),
    mul_pos (Real.cosh_pos u) (Real.sinh_pos_iff.mpr hd)]

theorem tendsto_kieRatio_atTop (hc : 0 < c) (hD : 0 < ωD) (_hDH : ωD < ωH) :
    Tendsto (kieRatio c ωH ωD) atTop (𝓝 (ωH / ωD)) := by
  have small (ω : ℝ) : Tendsto (fun t : ℝ => c * ω / t) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have he := (Real.isEquivalent_sinh.comp_tendsto (small ωH)).div
    (Real.isEquivalent_sinh.comp_tendsto (small ωD))
  apply he.symm.tendsto_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change ωH / ωD = (c * ωH / t) / (c * ωD / t)
  field_simp

variable {μH μD k : ℝ}

theorem kieRatio_forceConstant (hmH : 0 < μH) (hmD : 0 < μD) (_hk : 0 < k)
    (hH : 0 < ωH) (hD : 0 < ωD) (hkH : k = μH * ωH ^ 2) (hkD : k = μD * ωD ^ 2) :
    ωH / ωD = Real.sqrt (μD / μH) := by
  apply Eq.symm
  apply (Real.sqrt_eq_iff_eq_sq (div_pos hmD hmH).le (div_pos hH hD).le).mpr
  field_simp
  linarith only [hkH, hkD]

theorem freq_order_of_mass_order (hmH : 0 < μH) (hm : μH < μD) (hk : 0 < k)
    (hH : 0 < ωH) (hD : 0 < ωD) (hkH : k = μH * ωH ^ 2) (hkD : k = μD * ωD ^ 2) :
    ωD < ωH := by
  have hr := kieRatio_forceConstant hmH (hmH.trans hm) hk hH hD hkH hkD
  have hs : 1 < Real.sqrt (μD / μH) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hmH).mpr hm)
  exact (one_lt_div hD).mp (hr.symm ▸ hs)

end Vibration

end

end ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability
