import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Arrhenius rate law

For a single elementary step, the pre-exponential factor and activation energy are
independent of temperature. The logarithmic rate law then gives an exact two-temperature
formula for the activation energy. On the positive temperature axis, the sign of the
activation energy determines monotonicity, and positive activation energy gives a
change in curvature at `Ea / (2 * R)`. Curved Arrhenius plots arising from
temperature-dependent pre-exponential factors or quantum tunneling lie outside
the scope of these exact statements.
-/

namespace ChemPaperLib.Kinetics.ArrheniusLaw

noncomputable section
open Filter Topology

/-- Parameters for a positive activation energy at a positive absolute temperature. -/
structure ModelAssumptions where
  A : ℝ
  A_pos : 0 < A
  Ea : ℝ
  Ea_pos : 0 < Ea
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T

/-- The rate constant for a temperature-independent pre-exponential factor `A`. -/
noncomputable def arrhenius (A Ea R T : ℝ) : ℝ := A * Real.exp (-(Ea / (R * T)))

/-- Temperature at which the curvature changes sign for positive `Ea` and `R`. -/
noncomputable def inflectionTemperature (Ea R : ℝ) : ℝ := Ea / (2 * R)

theorem arrhenius_pos {A Ea R T : ℝ} (hA : 0 < A) : 0 < arrhenius A Ea R T :=
  mul_pos hA (Real.exp_pos _)

theorem arrhenius_eq_preExp_mul_exp {A Ea R T : ℝ} :
    arrhenius A Ea R T = A * Real.exp (-(Ea / R) * (1 / T)) := by
  rw [arrhenius, div_mul_eq_div_div, one_div, neg_mul, ← div_eq_mul_inv]

theorem log_arrhenius {A Ea R T : ℝ} (hA : 0 < A) :
    Real.log (arrhenius A Ea R T) = Real.log A - Ea / (R * T) := by
  rw [arrhenius, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]

private theorem arrhenius_eq_exp_log {A Ea R T : ℝ} (hA : 0 < A) :
    arrhenius A Ea R T = Real.exp (Real.log A - Ea / (R * T)) := by
  rw [← log_arrhenius hA, Real.exp_log (arrhenius_pos hA)]

theorem arrhenius_hasDerivAt {A Ea R : ℝ} (hA : 0 < A) (hR : 0 < R) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (arrhenius A Ea R) (arrhenius A Ea R T * (Ea / (R * T ^ 2))) T := by
  have hden := (hasDerivAt_id T).const_mul R
  have hexponent : HasDerivAt (fun s => -(Ea / (R * s))) (Ea / (R * T ^ 2)) T := by
    apply ((hasDerivAt_const T Ea).fun_div hden (mul_pos hR hT).ne').fun_neg.congr_deriv
    dsimp
    field_simp
    ring
  change HasDerivAt (fun s => arrhenius A Ea R s) _ T
  simp only [arrhenius_eq_exp_log hA, sub_eq_add_neg]
  exact (hexponent.const_add (Real.log A)).exp

theorem arrhenius_deriv_hasDerivAt {A Ea R : ℝ} (hA : 0 < A) (hR : 0 < R) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (fun s => arrhenius A Ea R s * (Ea / (R * s ^ 2)))
      (arrhenius A Ea R T * (Ea / (R * T ^ 2)) * (Ea / (R * T ^ 2) - 2 / T)) T := by
  have hden := ((hasDerivAt_id T).pow 2).const_mul R
  have hfactor := (hasDerivAt_const T Ea).div hden (mul_pos hR (sq_pos_of_pos hT)).ne'
  apply ((arrhenius_hasDerivAt (Ea := Ea) hA hR hT).fun_mul hfactor).congr_deriv
  dsimp
  field_simp
  ring

theorem arrhenius_deriv_pos {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) {T : ℝ}
    (hT : 0 < T) : 0 < deriv (arrhenius A Ea R) T := by
  rw [(arrhenius_hasDerivAt hA hR hT).deriv]
  exact mul_pos (arrhenius_pos hA) (div_pos hEa (mul_pos hR (sq_pos_of_pos hT)))

theorem arrhenius_strictMonoOn_of_pos {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictMonoOn (arrhenius A Ea R) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun T hT => (arrhenius_hasDerivAt hA hR hT).continuousAt.continuousWithinAt
  · exact fun T hT => arrhenius_deriv_pos hA hEa hR (interior_subset hT)

theorem arrhenius_strictAntiOn_of_neg {A Ea R : ℝ} (hA : 0 < A) (hEa : Ea < 0) (hR : 0 < R) :
    StrictAntiOn (arrhenius A Ea R) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun T hT => (arrhenius_hasDerivAt hA hR hT).continuousAt.continuousWithinAt
  · intro T hT
    have hpos : 0 < T := interior_subset hT
    rw [(arrhenius_hasDerivAt hA hR hpos).deriv]
    exact mul_neg_of_pos_of_neg (arrhenius_pos hA)
      (div_neg_of_neg_of_pos hEa (mul_pos hR (sq_pos_of_pos hpos)))

theorem arrhenius_lt_preExp {A Ea R T : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R)
    (hT : 0 < T) : arrhenius A Ea R T < A := by
  apply mul_lt_of_lt_one_right hA
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hEa (mul_pos hR hT)))

theorem arrhenius_two_temperatures {A Ea R T₁ T₂ : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    Real.log (arrhenius A Ea R T₂ / arrhenius A Ea R T₁) =
      -(Ea / R) * (1 / T₂ - 1 / T₁) := by
  rw [Real.log_div (arrhenius_pos hA).ne' (arrhenius_pos hA).ne',
    log_arrhenius hA, log_arrhenius hA]
  field_simp
  ring

theorem activationEnergy_recovered {A Ea R T₁ T₂ : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hne : T₁ ≠ T₂) :
    Ea = R * Real.log (arrhenius A Ea R T₁ / arrhenius A Ea R T₂) / (1 / T₂ - 1 / T₁) := by
  have hdiff : 1 / T₂ - 1 / T₁ ≠ 0 := by
    simpa [sub_ne_zero, one_div] using hne.symm
  rw [arrhenius_two_temperatures hA hR hT₂ hT₁, eq_div_iff hdiff]
  field_simp
  ring

private theorem arrhenius_deriv2 {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R) (hT : 0 < T) :
    deriv (deriv (arrhenius A Ea R)) T =
      deriv (arrhenius A Ea R) T * ((Ea - T * (2 * R)) / (R * T ^ 2)) := by
  have heq : deriv (arrhenius A Ea R) =ᶠ[𝓝 T] fun s => arrhenius A Ea R s * (Ea / (R * s ^ 2)) := by
    filter_upwards [lt_mem_nhds hT] with s hs
    exact (arrhenius_hasDerivAt hA hR hs).deriv
  rw [((arrhenius_deriv_hasDerivAt hA hR hT).congr_of_eventuallyEq heq).deriv,
    (arrhenius_hasDerivAt hA hR hT).deriv]
  congr 1
  field_simp

theorem arrhenius_strictConvexOn_below_inflection {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea)
    (hR : 0 < R) : StrictConvexOn ℝ (Set.Ioo 0 (inflectionTemperature Ea R)) (arrhenius A Ea R) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact fun T hT => (arrhenius_hasDerivAt hA hR hT.1).continuousAt.continuousWithinAt
  · intro T hT
    change 0 < deriv (deriv _) T
    rw [arrhenius_deriv2 hA hR hT.1]
    exact mul_pos (arrhenius_deriv_pos hA hEa hR hT.1)
      (div_pos (sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hT.2))
        (mul_pos hR (sq_pos_of_pos hT.1)))

theorem arrhenius_strictConcaveOn_above_inflection {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea)
    (hR : 0 < R) : StrictConcaveOn ℝ (Set.Ioi (inflectionTemperature Ea R)) (arrhenius A Ea R) := by
  have hthreshold : 0 < inflectionTemperature Ea R := div_pos hEa (by positivity)
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi _)
  · intro T hT
    exact (arrhenius_hasDerivAt hA hR (hthreshold.trans hT)).continuousAt.continuousWithinAt
  · intro T hT
    have hpos := hthreshold.trans hT
    change deriv (deriv _) T < 0
    rw [arrhenius_deriv2 hA hR hpos]
    exact mul_neg_of_pos_of_neg (arrhenius_deriv_pos hA hEa hR hpos)
      (div_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_iff₀ (by positivity : 0 < 2 * R)).mp hT))
        (mul_pos hR (sq_pos_of_pos hpos)))

theorem arrhenius_tendsto_atTop {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    Tendsto (arrhenius A Ea R) atTop (nhds A) := by
  have hscaled := tendsto_id.const_mul_atTop (div_pos hR hEa)
  have henergy : Tendsto (fun T => Ea / (R * T)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      tendsto_inv_atTop_zero.comp hscaled
  change Tendsto (fun T => arrhenius A Ea R T) _ _
  simp only [arrhenius_eq_exp_log hA]
  simpa [Function.comp_def, Real.exp_log hA] using
    Real.continuous_exp.continuousAt.tendsto.comp (henergy.const_sub (Real.log A))

theorem arrhenius_tendsto_zero {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    Tendsto (arrhenius A Ea R) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have henergy : Tendsto (fun T => Ea / (R * T)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hEa hR)
  have hlog := tendsto_atBot_add_const_left _ (Real.log A) (tendsto_neg_atTop_atBot.comp henergy)
  change Tendsto (fun T => arrhenius A Ea R T) _ _
  simpa [arrhenius_eq_exp_log hA, sub_eq_add_neg, Function.comp_def] using
    Real.tendsto_exp_atBot.comp hlog

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < arrhenius M.A M.Ea M.R M.T ∧
      arrhenius M.A M.Ea M.R M.T < M.A ∧
      Real.log (arrhenius M.A M.Ea M.R M.T) = Real.log M.A - M.Ea / (M.R * M.T) ∧
      0 < inflectionTemperature M.Ea M.R :=
  ⟨arrhenius_pos M.A_pos, arrhenius_lt_preExp M.A_pos M.Ea_pos M.R_pos M.T_pos,
    log_arrhenius M.A_pos, div_pos M.Ea_pos (mul_pos (by norm_num) M.R_pos)⟩

end
end ChemPaperLib.Kinetics.ArrheniusLaw
