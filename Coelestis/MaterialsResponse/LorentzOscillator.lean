import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# MR-06 · Lorentz oscillator dielectric function and optical f-sum

A scalar bound oscillator with natural angular frequency `ω₀ > 0`, constant damping `γ > 0`,
oscillator strength `S = ω_p² ≥ 0`, and unit background relative permittivity. In units where
`D = E + P`, the linear equation is `P'' + γP' + ω₀² P = S E`. We take the harmonic ansatz
with `exp(-iωt)` and a nonzero complex drive amplitude. Loss means `Im ε(ω)`. The optical f-sum
asserts integrability and gives the first frequency moment of this loss on `(0, ∞)`.
This version covers a single positively damped resonance and its harmonic response.

**Proof sketch.** Harmonic differentiation multiplies an amplitude by `−iω`. The resulting
complex coefficient cannot vanish for real `ω` when `ω₀, γ > 0`. Taking the imaginary part
of its reciprocal gives the loss. In the f-sum, `ω ↦ ω₀²/ω` identifies the two parts of the
Jacobian-weighted Cauchy kernel obtained by substituting `(ω − ω₀²/ω)/γ`.
-/

namespace Coelestis.MaterialsResponse

open Complex MeasureTheory Set

/-- Relative permittivity for one Lorentz resonance with unit background. -/
noncomputable def lorentzEps (ω₀ γ S ω : ℝ) : ℂ :=
  1 + (S : ℂ) / ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 - I * γ * ω)

/-- Complex drive or polarization with harmonic time dependence. -/
noncomputable def lorentzHarmonic (ω : ℝ) (A : ℂ) (t : ℝ) : ℂ :=
  A * cexp (-(I * ω * (t : ℂ)))

private theorem lorentz_den_ne_zero {ω₀ γ : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) (ω : ℝ) :
    (ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 - I * γ * ω ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [pow_two, Complex.mul_im, Complex.sub_im] at him
  have hω : ω = 0 := him.resolve_left hγ.ne'
  subst ω
  have hre := congrArg Complex.re h
  simp [pow_two, Complex.mul_re] at hre
  exact hω₀.ne' hre

private theorem lorentzHarmonic_hasDerivAt (ω : ℝ) (A : ℂ) (t : ℝ) :
    HasDerivAt (lorentzHarmonic ω A) (-(I * ω) * lorentzHarmonic ω A t) t := by
  have hphase : HasDerivAt (fun s : ℝ => -(I * ω * (s : ℂ))) (-(I * ω)) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (I * ω)).neg.comp_ofReal
  have h := hphase.cexp.const_mul A
  have heq : -(I * ω) * lorentzHarmonic ω A t =
      A * (cexp (-(I * ω * (t : ℂ))) * -(I * ω)) := by
    unfold lorentzHarmonic
    ring
  rw [heq]
  exact h

/-- The harmonic polarization with amplitude `(ε − 1) E₀` solves the driven oscillator
exactly when `ε` is the Lorentz relative permittivity. -/
theorem lorentz_ode_iff {ω₀ γ : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) (S ω : ℝ)
    {E₀ : ℂ} (hE : E₀ ≠ 0) (ε : ℂ) :
    (∀ t : ℝ, HasDerivAt (deriv (lorentzHarmonic ω ((ε - 1) * E₀)))
      ((S : ℂ) * lorentzHarmonic ω E₀ t -
        (γ : ℂ) * deriv (lorentzHarmonic ω ((ε - 1) * E₀)) t -
        (ω₀ : ℂ) ^ 2 * lorentzHarmonic ω ((ε - 1) * E₀) t) t) ↔
      ε = lorentzEps ω₀ γ S ω := by
  let k : ℂ := -(I * ω)
  let D : ℂ := (ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 - I * γ * ω
  let P := lorentzHarmonic ω ((ε - 1) * E₀)
  let E := lorentzHarmonic ω E₀
  have hk : k ^ 2 = -(ω : ℂ) ^ 2 := by
    simp [k, mul_pow, I_sq]
  have hD : D = k ^ 2 + (γ : ℂ) * k + (ω₀ : ℂ) ^ 2 := by
    rw [hk]
    dsimp [D, k]
    ring
  have hD₀ : D ≠ 0 := lorentz_den_ne_zero hω₀ hγ ω
  have h₁ : deriv P = fun t => k * P t :=
    funext fun t => (lorentzHarmonic_hasDerivAt ω ((ε - 1) * E₀) t).deriv
  have h₂ (t : ℝ) : HasDerivAt (deriv P) (k ^ 2 * P t) t := by
    rw [h₁, pow_two, mul_assoc]
    exact (lorentzHarmonic_hasDerivAt ω ((ε - 1) * E₀) t).const_mul k
  have hP (t : ℝ) : P t = (ε - 1) * E t := by
    simp only [P, E, lorentzHarmonic, mul_assoc]
  change (∀ t : ℝ, HasDerivAt (deriv P)
    ((S : ℂ) * E t - (γ : ℂ) * deriv P t - (ω₀ : ℂ) ^ 2 * P t) t) ↔
    ε = 1 + (S : ℂ) / D
  rw [← sub_eq_iff_eq_add', eq_div_iff hD₀]
  constructor
  · intro h
    have hbalance := (h₂ 0).unique (h 0)
    simp only [h₁, hP] at hbalance
    have hE₀ : E 0 = E₀ := by simp [E, lorentzHarmonic]
    apply mul_right_cancel₀ hE
    rw [hD, ← hE₀]
    linear_combination hbalance
  · intro h t
    have hbalance := congrArg (fun z : ℂ => z * E t) h
    rw [hD] at hbalance
    convert h₂ t using 1
    simp only [h₁, hP]
    linear_combination -hbalance

/-- Loss of a single Lorentz resonance with positive damping and nonnegative strength. -/
theorem lorentz_loss {ω₀ γ S ω : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hS : 0 ≤ S) (hω : 0 ≤ ω) :
    (lorentzEps ω₀ γ S ω).im = S * γ * ω / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) ∧
    0 ≤ (lorentzEps ω₀ γ S ω).im := by
  have hD : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2 := by
    by_cases hz : ω = 0
    · subst ω
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, add_zero]
      positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hγ (lt_of_le_of_ne hω (Ne.symm hz))))
  have him : (lorentzEps ω₀ γ S ω).im =
      S * γ * ω / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) := by
    simp [lorentzEps, Complex.div_im, Complex.normSq_apply, pow_two, Complex.mul_im,
      Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  exact ⟨him, by rw [him]; exact div_nonneg (by positivity) hD.le⟩

private theorem lorentz_den_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (x : ℝ) :
    0 < (a - x ^ 2) ^ 2 + (γ * x) ^ 2 := by
  by_cases hx : x = 0
  · simpa [hx] using sq_pos_of_pos ha
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity :
      0 < (γ * x) ^ 2)

private theorem lorentz_kernel_integral {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    IntegrableOn (fun x : ℝ => γ * x ^ 2 / ((a - x ^ 2) ^ 2 + (γ * x) ^ 2)) (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, γ * x ^ 2 / ((a - x ^ 2) ^ 2 + (γ * x) ^ 2)) = Real.pi / 2 := by
  let D (x : ℝ) := (a - x ^ 2) ^ 2 + (γ * x) ^ 2
  let f (x : ℝ) := γ * x ^ 2 / D x
  let g (x : ℝ) := γ * a / D x
  let cauchy (y : ℝ) := (1 + y ^ 2)⁻¹
  let u (x : ℝ) := (x - a / x) / γ
  let du (x : ℝ) := (1 + a / x ^ 2) / γ
  have hD (x : ℝ) : 0 < D x := lorentz_den_pos ha hγ x
  have hγ₀ := hγ.ne'
  have hdu : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt u (du x) (Ioi 0) x := by
    intro x hx
    have hx₀ := (mem_Ioi.mp hx).ne'
    have hv := (hasDerivAt_inv hx₀).const_mul a
    have hu := ((hasDerivAt_id x).sub hv).div_const γ
    simpa [u, du, div_eq_mul_inv] using hu.hasDerivWithinAt
  have huInj : InjOn u (Ioi 0) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    have hinv : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
    apply (div_lt_div_iff_of_pos_right hγ).2
    have hrecip : a / y < a / x := by simpa [div_eq_mul_inv] using
      (mul_lt_mul_of_pos_left hinv ha)
    linarith
  have huImage : u '' Ioi (0 : ℝ) = univ := by
    apply eq_univ_of_forall
    intro y
    let b := γ * y
    let r := Real.sqrt (b ^ 2 + 4 * a)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = b ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
    have hr : -b < r := by
      by_contra! h
      have hsq := pow_le_pow_left₀ hr0 h 2
      nlinarith
    let x := (b + r) / 2
    have hx : 0 < x := by dsimp [x]; linarith
    have hquad : x ^ 2 - b * x - a = 0 := by
      dsimp [x]
      linear_combination hr2 / 4
    refine ⟨x, hx, ?_⟩
    dsimp [u]
    rw [div_eq_iff hγ₀, sub_eq_iff_eq_add]
    have hx₀ := hx.ne'
    field_simp
    dsimp [b] at hquad
    linear_combination hquad
  have hkernel : EqOn (fun x => |du x| • cauchy (u x)) (fun x => f x + g x) (Ioi 0) := by
    intro x hx
    have hx₀ := (mem_Ioi.mp hx).ne'
    have hdupos : 0 ≤ du x := by dsimp [du]; positivity
    change |du x| • cauchy (u x) = f x + g x
    rw [abs_of_nonneg hdupos, smul_eq_mul]
    dsimp [cauchy, u, du, f, g, D]
    field_simp [(hD x).ne']
    ring
  have hsumInt : IntegrableOn (fun x => f x + g x) (Ioi 0) := by
    have hc : IntegrableOn cauchy (u '' Ioi (0 : ℝ)) := by
      rw [huImage]
      exact integrable_inv_one_add_sq.integrableOn
    exact IntegrableOn.congr_fun
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hdu huInj _).mp hc)
      hkernel measurableSet_Ioi
  have hsum : (∫ x in Ioi (0 : ℝ), f x + g x) = Real.pi := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hkernel,
      ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hdu huInj cauchy,
      huImage, setIntegral_univ]
    exact integral_univ_inv_one_add_sq
  have hf : IntegrableOn f (Ioi 0) := by
    apply hsumInt.mono'
    · apply Continuous.aestronglyMeasurable
      exact (by fun_prop : Continuous (fun x : ℝ => γ * x ^ 2)).div
        (by unfold D; fun_prop) (fun x => (hD x).ne')
    · filter_upwards with x
      have hf0 : 0 ≤ f x := by dsimp [f]; exact div_nonneg (by positivity) (hD x).le
      have hg0 : 0 ≤ g x := by dsimp [g]; exact div_nonneg (by positivity) (hD x).le
      rw [Real.norm_eq_abs, abs_of_nonneg hf0]
      linarith
  have hg : IntegrableOn g (Ioi 0) := by
    refine IntegrableOn.congr_fun (hsumInt.sub hf) ?_ measurableSet_Ioi
    intro x _
    change f x + g x - f x = g x
    exact add_sub_cancel_left (f x) (g x)
  have heq : (∫ x in Ioi (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), g x := by
    let v (x : ℝ) := a / x
    have hvImage : v '' Ioi (0 : ℝ) = Ioi 0 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact div_pos ha hy
      · intro hx
        refine ⟨a / x, div_pos ha hx, ?_⟩
        have hx₀ := (mem_Ioi.mp hx).ne'
        dsimp [v]
        field_simp [ha.ne']
    have hvInj : InjOn v (Ioi 0) := by
      intro x hx y hy h
      have hx₀ := (mem_Ioi.mp hx).ne'
      have hy₀ := (mem_Ioi.mp hy).ne'
      dsimp [v] at h
      rw [div_eq_div_iff hx₀ hy₀] at h
      exact (mul_left_cancel₀ ha.ne' h).symm
    have hdv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivWithinAt v (-(a / x ^ 2)) (Ioi 0) x := by
      intro x hx
      have hv := (hasDerivAt_inv (mem_Ioi.mp hx).ne').const_mul a
      simpa [v, div_eq_mul_inv] using (hv.hasDerivWithinAt : HasDerivWithinAt _ _ (Ioi 0) x)
    nth_rw 1 [← hvImage]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hdv hvInj f]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx₀ := (mem_Ioi.mp hx).ne'
    change |-(a / x ^ 2)| • f (v x) = g x
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ a / x ^ 2), smul_eq_mul]
    dsimp [v, f, g, D]
    field_simp [(hD x).ne', (hD (a / x)).ne']
    ring
  rw [integral_add hf hg, ← heq] at hsum
  exact ⟨hf, by linarith⟩

/-- Optical f-sum of one Lorentz oscillator: the integrated weighted loss is `π S / 2`. -/
theorem lorentz_f_sum {ω₀ γ S : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) (hS : 0 ≤ S) :
    IntegrableOn (fun ω : ℝ => ω * (lorentzEps ω₀ γ S ω).im) (Ioi 0) ∧
      (∫ ω : ℝ in Ioi 0, ω * (lorentzEps ω₀ γ S ω).im) = Real.pi * S / 2 := by
  have hkernel := lorentz_kernel_integral (sq_pos_of_pos hω₀) hγ
  let f (ω : ℝ) := S * (γ * ω ^ 2 / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2))
  have hf : EqOn f (fun ω => ω * (lorentzEps ω₀ γ S ω).im) (Ioi 0) := by
    intro ω hω
    change f ω = ω * (lorentzEps ω₀ γ S ω).im
    rw [(lorentz_loss hω₀ hγ hS (mem_Ioi.mp hω).le).1]
    dsimp [f]
    ring
  refine ⟨IntegrableOn.congr_fun (hkernel.1.const_mul S) hf measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hf]
  dsimp [f]
  rw [integral_const_mul, hkernel.2]
  ring

end Coelestis.MaterialsResponse
