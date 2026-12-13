import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# AM-10 · Bloch equations: precession and relaxation of the Bloch vector (proof)

Proofs of the statements in `CoelestisStatements/AMOPhysics/BlochEquations.lean`, under the same
names. Catalogue id AM-10.

**Proof sketch.**
* *Free precession.* The derivative of `M ⬝ M` is `2γ M ⬝ (M × B)` and that of `M ⬝ B` (constant
  `B`) is `γ (M × B) ⬝ B`; both vanish identically in the components (`cross_apply`), so the
  functions are constant (`is_const_of_deriv_eq_zero`).
* *Constant field.* The explicit `blochSolution` solves the equations, checked componentwise with
  the product and chain rules for `exp`, `cos` and `sin`. In the field `B₀ ẑ` the right-hand side is
  affine, `f x − f y = A (x − y)` for a fixed 3×3 matrix `A`, hence globally Lipschitz, so
  `ODE_solution_unique_univ` makes every solution with the same initial value equal to it.
* *Complex form.* Real and imaginary parts of `e^{(−iω₀ − 1/T₂)t}` are `e^{−t/T₂} cos ω₀t` and
  `−e^{−t/T₂} sin ω₀t`.
* *Limit.* `e^{−t/T} → 0` for `T > 0`; the transverse components are bounded by
  `(|a| + |b|) e^{−t/T₂}` and go to `0` by squeezing.
-/

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

/-- Right-hand side of the Bloch equations for gyromagnetic ratio `γ`, relaxation times `T₁`
(longitudinal) and `T₂` (transverse), equilibrium magnetization `M₀ ẑ`, field `B` and
magnetization `M`, written componentwise:
`(γ (M × B)_x − M_x / T₂, γ (M × B)_y − M_y / T₂, γ (M × B)_z − (M_z − M₀) / T₁)`. -/
noncomputable def blochRHS (γ T₁ T₂ M₀ : ℝ) (B M : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![γ * (M ⨯₃ B) 0 - M 0 / T₂, γ * (M ⨯₃ B) 1 - M 1 / T₂, γ * (M ⨯₃ B) 2 - (M 2 - M₀) / T₁]

/-- The explicit solution in the constant field `B₀ ẑ` from the initial vector `m`, with
`ω₀ = γ B₀`: the transverse part `(m_x, m_y)` rotated by the angle `−ω₀ t` and damped by
`e^{−t/T₂}`, and `M_z = M₀ + (m_z − M₀) e^{−t/T₁}`. -/
noncomputable def blochSolution (γ T₁ T₂ M₀ B₀ : ℝ) (m : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (-t / T₂) * (m 0 * Real.cos (γ * B₀ * t) + m 1 * Real.sin (γ * B₀ * t)),
    Real.exp (-t / T₂) * (m 1 * Real.cos (γ * B₀ * t) - m 0 * Real.sin (γ * B₀ * t)),
    M₀ + (m 2 - M₀) * Real.exp (-t / T₁)]

/-- **Free precession conserves the length.** If `M' = γ M × B(t)` with no relaxation and an
arbitrary time-dependent field `B`, then `|M(t)|² = M(t) ⬝ M(t)` is constant. -/
theorem precession_dot_self_const (γ : ℝ) (B M : ℝ → Fin 3 → ℝ)
    (hPrec : ∀ t, HasDerivAt M (γ • (M t ⨯₃ B t)) t) (t : ℝ) :
    M t ⬝ᵥ M t = M 0 ⬝ᵥ M 0 := by
  have hD : ∀ s, HasDerivAt (fun s => M s ⬝ᵥ M s) 0 s := by
    intro s
    have hc := hasDerivAt_pi.mp (hPrec s)
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => (hc i).mul (hc i))
    convert h using 1
    · funext x; simp [dotProduct]
    · simp [Fin.sum_univ_three, cross_apply]; ring
  exact is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0

/-- **Free precession in a constant field conserves the projection on the field.** If
`M' = γ M × B` with `B` constant and no relaxation, then `M(t) ⬝ B` is constant. -/
theorem precession_dot_field_const (γ : ℝ) (B : Fin 3 → ℝ) (M : ℝ → Fin 3 → ℝ)
    (hPrec : ∀ t, HasDerivAt M (γ • (M t ⨯₃ B)) t) (t : ℝ) :
    M t ⬝ᵥ B = M 0 ⬝ᵥ B := by
  have hD : ∀ s, HasDerivAt (fun s => M s ⬝ᵥ B) 0 s := by
    intro s
    have hc := hasDerivAt_pi.mp (hPrec s)
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => (hc i).mul_const (B i))
    convert h using 1
    · funext x; simp [dotProduct]
    · simp [Fin.sum_univ_three, cross_apply]; ring
  exact is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0

private theorem hasDerivAt_decay (T t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s / T)) (-(1 / T) * Real.exp (-t / T)) t :=
  ((hasDerivAt_neg t).div_const T).exp.congr_deriv (by ring)

private theorem blochSolution_hasDerivAt (γ T₁ T₂ M₀ B₀ : ℝ) (m : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (blochSolution γ T₁ T₂ M₀ B₀ m)
      (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (blochSolution γ T₁ T₂ M₀ B₀ m t)) t := by
  have hC : HasDerivAt (fun s => Real.cos (γ * B₀ * s)) (-Real.sin (γ * B₀ * t) * (γ * B₀)) t :=
    ((hasDerivAt_id' t).const_mul (γ * B₀)).cos.congr_deriv (by ring)
  have hS : HasDerivAt (fun s => Real.sin (γ * B₀ * s)) (Real.cos (γ * B₀ * t) * (γ * B₀)) t :=
    ((hasDerivAt_id' t).const_mul (γ * B₀)).sin.congr_deriv (by ring)
  have hE₂ := hasDerivAt_decay T₂ t
  have hE₁ := hasDerivAt_decay T₁ t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h : HasDerivAt (fun s => blochSolution γ T₁ T₂ M₀ B₀ m s 0) _ t :=
      hE₂.mul ((hC.const_mul (m 0)).add (hS.const_mul (m 1)))
    refine h.congr_deriv ?_
    simp [blochRHS, blochSolution, cross_apply]; ring
  · have h : HasDerivAt (fun s => blochSolution γ T₁ T₂ M₀ B₀ m s 1) _ t :=
      hE₂.mul ((hC.const_mul (m 1)).sub (hS.const_mul (m 0)))
    refine h.congr_deriv ?_
    simp [blochRHS, blochSolution, cross_apply]; ring
  · have h : HasDerivAt (fun s => blochSolution γ T₁ T₂ M₀ B₀ m s 2) _ t :=
      (hE₁.const_mul (m 2 - M₀)).const_add M₀
    refine h.congr_deriv ?_
    simp [blochRHS, blochSolution, cross_apply]; ring

/-- The constant-field right-hand side is affine with linear part given by a matrix. -/
private theorem blochRHS_sub (γ T₁ T₂ M₀ B₀ : ℝ) (x y : Fin 3 → ℝ) :
    blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] x - blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] y =
      !![-(1 / T₂), γ * B₀, 0; -(γ * B₀), -(1 / T₂), 0; 0, 0, -(1 / T₁)] *ᵥ (x - y) := by
  funext i
  fin_cases i <;> simp [blochRHS, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Solution of the Bloch equations in a constant field `B₀ ẑ`.** Every solution equals the
explicit `blochSolution`: longitudinal relaxation `M_z(t) = M₀ + (M_z(0) − M₀) e^{−t/T₁}` and
transverse precession at `ω₀ = γ B₀` with decay `e^{−t/T₂}`. -/
theorem bloch_constant_field_solution (γ T₁ T₂ M₀ B₀ : ℝ)
    (M : ℝ → Fin 3 → ℝ) (hBloch : ∀ t, HasDerivAt M (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (M t)) t)
    (t : ℝ) :
    M t = blochSolution γ T₁ T₂ M₀ B₀ (M 0) t := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := !![-(1 / T₂), γ * B₀, 0; -(γ * B₀), -(1 / T₂), 0; 0, 0, -(1 / T₁)]
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hLip : LipschitzWith ‖L‖₊ (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀]) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, blochRHS_sub]
    have : A *ᵥ (x - y) = L (x - y) := by simp [L]
    rw [this]
    exact L.le_opNorm _
  have huniq : M = blochSolution γ T₁ T₂ M₀ B₀ (M 0) :=
    ODE_solution_unique_univ (v := fun _ x => blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] x)
      (s := fun _ => Set.univ) (t₀ := 0) (fun _ => hLip.lipschitzOnWith)
      (fun t => ⟨hBloch t, trivial⟩)
      (fun t => ⟨blochSolution_hasDerivAt γ T₁ T₂ M₀ B₀ (M 0) t, trivial⟩)
      (by funext i; fin_cases i <;> simp [blochSolution])
  exact congrFun huniq t

/-- **Transverse part in complex form.** With `ω₀ = γ B₀`, every solution satisfies
`M_x(t) + i M_y(t) = (M_x(0) + i M_y(0)) e^{(−i ω₀ − 1/T₂) t}`. -/
theorem bloch_transverse_complex (γ T₁ T₂ M₀ B₀ : ℝ)
    (M : ℝ → Fin 3 → ℝ) (hBloch : ∀ t, HasDerivAt M (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (M t)) t)
    (t : ℝ) :
    (M t 0 : ℂ) + M t 1 * Complex.I =
      (M 0 0 + M 0 1 * Complex.I) * Complex.exp ((-Complex.I * (γ * B₀) - 1 / T₂) * t) := by
  rw [bloch_constant_field_solution γ T₁ T₂ M₀ B₀ M hBloch t]
  apply Complex.ext <;>
    simp only [blochSolution, Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.one_re, Complex.one_im,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    simp <;> ring_nf

/-- **Approach to equilibrium.** For `T₁, T₂ > 0`, every solution in the constant field `B₀ ẑ`
tends to the equilibrium magnetization `(0, 0, M₀)` as `t → ∞`. -/
theorem bloch_tendsto (γ T₁ T₂ M₀ B₀ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (M : ℝ → Fin 3 → ℝ) (hBloch : ∀ t, HasDerivAt M (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (M t)) t) :
    Tendsto M atTop (𝓝 ![0, 0, M₀]) := by
  have hsol : M = blochSolution γ T₁ T₂ M₀ B₀ (M 0) :=
    funext (bloch_constant_field_solution γ T₁ T₂ M₀ B₀ M hBloch)
  have hdecay : ∀ T : ℝ, 0 < T → Tendsto (fun t : ℝ => Real.exp (-t / T)) atTop (𝓝 0) :=
    fun T hT => Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hT)
  have htrans : ∀ a b : ℝ, Tendsto (fun t => Real.exp (-t / T₂) *
      (a * Real.cos (γ * B₀ * t) + b * Real.sin (γ * B₀ * t))) atTop (𝓝 0) := by
    intro a b
    have hb := (hdecay T₂ hT₂).mul_const (|a| + |b|)
    rw [zero_mul] at hb
    refine squeeze_zero_norm (fun t => ?_) hb
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    gcongr
    calc |a * Real.cos (γ * B₀ * t) + b * Real.sin (γ * B₀ * t)|
        ≤ |a| * |Real.cos (γ * B₀ * t)| + |b| * |Real.sin (γ * B₀ * t)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |a| * 1 + |b| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |a| + |b| := by ring
  rw [hsol, tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [blochSolution] using htrans (M 0 0) (M 0 1)
  · simpa [blochSolution, sub_eq_add_neg, neg_mul] using htrans (M 0 1) (-M 0 0)
  · have h := ((hdecay T₁ hT₁).const_mul (M 0 2 - M₀)).const_add M₀
    simpa [blochSolution] using h

end Coelestis.AMOPhysics
