import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SF-06 · Langmuir–Hinshelwood and Eley–Rideal rate laws (proof)

Proofs of the statements in `CoelestisStatements/Surface/LangmuirHinshelwood.lean`, under the same
names. Catalogue id SF-06.

**Proof sketch.** The two closed forms are field identities once the Langmuir denominators are
known to be positive. For the Langmuir–Hinshelwood maximum write `D = 1 + K_B p_B` and
`x = K_A p_A`; the quotient rule gives the derivative
`k K_A K_B p_B (D − x) / (x + D)³`, whose sign is that of `D − x`. The strict global maximum is the
identity `k K_B p_B / (4D) − r_LH = k K_B p_B (x − D)² / (4D (x + D)²)`, positive unless `x = D`.
For Eley–Rideal, `x / (1 + x)` is strictly increasing on `x ≥ 0` because
`b/(1+b) − a/(1+a) = (b − a)/((1+a)(1+b))`, and `K_A p_A / (1 + K_A p_A) = 1 − 1/(1 + K_A p_A)`
tends to `1` as `p_A → ∞`.
-/

namespace Coelestis.Surface

open Filter Topology

/-- Competitive Langmuir coverage of species A on a single site type shared with species B:
`θ_A = K_A p_A / (1 + K_A p_A + K_B p_B)`. -/
noncomputable def coverageA (KA KB pA pB : ℝ) : ℝ := KA * pA / (1 + KA * pA + KB * pB)

/-- Competitive Langmuir coverage of species B: `θ_B = K_B p_B / (1 + K_A p_A + K_B p_B)`. -/
noncomputable def coverageB (KA KB pA pB : ℝ) : ℝ := KB * pB / (1 + KA * pA + KB * pB)

/-- Langmuir–Hinshelwood rate: the rate-determining surface reaction between adsorbed A and
adsorbed B, `r = k θ_A θ_B`. -/
noncomputable def lhRate (k KA KB pA pB : ℝ) : ℝ :=
  k * coverageA KA KB pA pB * coverageB KA KB pA pB

/-- Single-species Langmuir coverage of A when B does not adsorb:
`θ_A = K_A p_A / (1 + K_A p_A)`. -/
noncomputable def erCoverage (KA pA : ℝ) : ℝ := KA * pA / (1 + KA * pA)

/-- Eley–Rideal rate: adsorbed A reacts with B arriving from the gas phase, `r = k θ_A p_B`. -/
noncomputable def erRate (k KA pA pB : ℝ) : ℝ := k * erCoverage KA pA * pB

/-- **Langmuir–Hinshelwood rate law.**
`r_LH = k K_A K_B p_A p_B / (1 + K_A p_A + K_B p_B)²`. -/
theorem lhRate_eq (k KA KB pA pB : ℝ) (hKA : 0 < KA) (hKB : 0 < KB) (hpA : 0 < pA)
    (hpB : 0 < pB) :
    lhRate k KA KB pA pB = k * KA * KB * pA * pB / (1 + KA * pA + KB * pB) ^ 2 := by
  have hD : (1 + KA * pA + KB * pB) ≠ 0 := by positivity
  unfold lhRate coverageA coverageB
  field_simp

/-- **Eley–Rideal rate law.** `r_ER = k K_A p_A p_B / (1 + K_A p_A)`. -/
theorem erRate_eq (k KA pA pB : ℝ) (hKA : 0 < KA) (hpA : 0 < pA) :
    erRate k KA pA pB = k * KA * pA * pB / (1 + KA * pA) := by
  have hD : (1 + KA * pA) ≠ 0 := by positivity
  unfold erRate erCoverage
  field_simp

/-- Derivative of the Langmuir–Hinshelwood rate in `p_A` at fixed `p_B`:
`∂r_LH/∂p_A = k K_A K_B p_B (1 + K_B p_B − K_A p_A) / (1 + K_A p_A + K_B p_B)³`. -/
theorem lhRate_hasDerivAt (k KA KB pA pB : ℝ) (hKA : 0 < KA) (hKB : 0 < KB) (hpA : 0 < pA)
    (hpB : 0 < pB) :
    HasDerivAt (fun x => lhRate k KA KB x pB)
      (k * KA * KB * pB * (1 + KB * pB - KA * pA) / (1 + KA * pA + KB * pB) ^ 3) pA := by
  have hD : (1 + KA * pA + KB * pB) ≠ 0 := by positivity
  have hfun : (fun x => lhRate k KA KB x pB) =
      fun x => k * KA * KB * pB * x / (1 + KA * x + KB * pB) ^ 2 := by
    funext x
    unfold lhRate coverageA coverageB
    simp only [div_eq_mul_inv, sq, mul_inv]
    ring
  rw [hfun]
  have hnum : HasDerivAt (fun x => k * KA * KB * pB * x) (k * KA * KB * pB) pA := by
    simpa using (hasDerivAt_id pA).const_mul (k * KA * KB * pB)
  have hden : HasDerivAt (fun x => (1 + KA * x + KB * pB) ^ 2)
      (2 * (1 + KA * pA + KB * pB) * KA) pA := by
    have hlin : HasDerivAt (fun x => 1 + KA * x + KB * pB) KA pA := by
      have h := (((hasDerivAt_id' pA).const_mul KA).const_add 1).add_const (KB * pB)
      rwa [mul_one] at h
    convert hlin.pow 2 using 1
    push_cast
    ring
  convert hnum.div hden (pow_ne_zero 2 hD) using 1
  field_simp
  ring

/-- Below the optimum, `K_A p_A < 1 + K_B p_B`, the Langmuir–Hinshelwood rate increases with
`p_A`. -/
theorem lhRate_deriv_pos (k KA KB pA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpA : 0 < pA) (hpB : 0 < pB) (hbelow : KA * pA < 1 + KB * pB) :
    0 < deriv (fun x => lhRate k KA KB x pB) pA := by
  rw [(lhRate_hasDerivAt k KA KB pA pB hKA hKB hpA hpB).deriv]
  have : 0 < 1 + KB * pB - KA * pA := by linarith
  positivity

/-- Above the optimum, `1 + K_B p_B < K_A p_A`, the Langmuir–Hinshelwood rate decreases with
`p_A`. -/
theorem lhRate_deriv_neg (k KA KB pA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpA : 0 < pA) (hpB : 0 < pB) (habove : 1 + KB * pB < KA * pA) :
    deriv (fun x => lhRate k KA KB x pB) pA < 0 := by
  rw [(lhRate_hasDerivAt k KA KB pA pB hKA hKB hpA hpB).deriv]
  have hneg : 1 + KB * pB - KA * pA < 0 := by linarith
  have hD : 0 < (1 + KA * pA + KB * pB) ^ 3 := by positivity
  apply div_neg_of_neg_of_pos _ hD
  exact mul_neg_of_pos_of_neg (by positivity) hneg

/-- The value of the Langmuir–Hinshelwood rate at `K_A p_A = 1 + K_B p_B` is
`k K_B p_B / (4 (1 + K_B p_B))`. -/
theorem lhRate_optimum_value (k KA KB pB : ℝ) (hKA : 0 < KA) (hKB : 0 < KB) (hpB : 0 < pB) :
    lhRate k KA KB ((1 + KB * pB) / KA) pB = k * KB * pB / (4 * (1 + KB * pB)) := by
  have hD : (1 + KB * pB) ≠ 0 := by positivity
  have hKA' : KA ≠ 0 := hKA.ne'
  unfold lhRate coverageA coverageB
  field_simp
  ring

/-- **Langmuir–Hinshelwood maximum.** At fixed `p_B`, among all `p_A > 0` the rate is strictly
largest at `K_A p_A = 1 + K_B p_B`. -/
theorem lhRate_lt_optimum (k KA KB pA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpA : 0 < pA) (hpB : 0 < pB) (hne : pA ≠ (1 + KB * pB) / KA) :
    lhRate k KA KB pA pB < lhRate k KA KB ((1 + KB * pB) / KA) pB := by
  rw [lhRate_optimum_value k KA KB pB hKA hKB hpB, lhRate_eq k KA KB pA pB hKA hKB hpA hpB]
  have hx : KA * pA ≠ 1 + KB * pB := by
    intro h
    apply hne
    rw [← h]
    field_simp
  have hsq : 0 < (KA * pA - (1 + KB * pB)) ^ 2 := by
    have : KA * pA - (1 + KB * pB) ≠ 0 := sub_ne_zero.mpr hx
    positivity
  have hD : 0 < 1 + KB * pB := by positivity
  have hS : 0 < (1 + KA * pA + KB * pB) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hS (by positivity)]
  have key : k * KB * pB * (1 + KA * pA + KB * pB) ^ 2 -
      k * KA * KB * pA * pB * (4 * (1 + KB * pB)) =
      k * KB * pB * (KA * pA - (1 + KB * pB)) ^ 2 := by ring
  have : 0 < k * KB * pB * (KA * pA - (1 + KB * pB)) ^ 2 := by positivity
  linarith

/-- The Langmuir–Hinshelwood optimum is a maximum of the rate over `p_A ∈ (0, ∞)`. -/
theorem lhRate_isMaxOn (k KA KB pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpB : 0 < pB) :
    IsMaxOn (fun x => lhRate k KA KB x pB) (Set.Ioi 0) ((1 + KB * pB) / KA) := by
  intro x hx
  by_cases hxe : x = (1 + KB * pB) / KA
  · simp [hxe]
  · exact (lhRate_lt_optimum k KA KB x pB hk hKA hKB hx hpB hxe).le

/-- **Eley–Rideal monotonicity.** The Eley–Rideal rate strictly increases with `p_A ≥ 0`. -/
theorem erRate_strictMonoOn (k KA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hpB : 0 < pB) :
    StrictMonoOn (fun x => erRate k KA x pB) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only [erRate, erCoverage]
  have hA : 0 < 1 + KA * a := by positivity
  have hB : 0 < 1 + KA * b := by positivity
  have hcov : KA * a / (1 + KA * a) < KA * b / (1 + KA * b) := by
    rw [div_lt_div_iff₀ hA hB]
    nlinarith [mul_lt_mul_of_pos_left hab hKA]
  have := mul_lt_mul_of_pos_left hcov hk
  exact mul_lt_mul_of_pos_right this hpB

/-- **Eley–Rideal saturation.** As `p_A → ∞` the Eley–Rideal rate tends to `k p_B`. -/
theorem erRate_tendsto (k KA pB : ℝ) (hKA : 0 < KA) :
    Tendsto (fun x => erRate k KA x pB) atTop (𝓝 (k * pB)) := by
  have hlin : Tendsto (fun x : ℝ => 1 + KA * x) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hKA)
  have hinv : Tendsto (fun x : ℝ => 1 - (1 + KA * x)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlin)
  have hcov : Tendsto (fun x => erCoverage KA x) atTop (𝓝 1) := by
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have hD : (1 + KA * x) ≠ 0 := by positivity
    unfold erCoverage
    field_simp
    ring
  have := (hcov.const_mul k).mul_const pB
  simpa [erRate, mul_assoc] using this

end Coelestis.Surface
