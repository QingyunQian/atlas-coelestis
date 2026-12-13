import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

/-!
# AC-04 · Saha ionization equation (proof)

Proofs of the statements in `CoelestisStatements/Astrophysics/Saha.lean`, under the same names.
Catalogue id AC-04.

**Proof sketch.** The thermal wavelength satisfies `λₑ⁻³ = (2π mₑ kT/h²)^{3/2}`, because
`(A/h²)^{3/2} = (√A/h)³`. With equal heavy masses the heavy-particle wavelengths cancel, and
expanding every logarithm of a product turns `μ_A = μ_I + μ_e` into
`kT · log (nₑ n_I / n_A) = kT · log (2 z_I/z_A · (2π mₑ kT/h²)^{3/2} · e^{−χ/kT})`, a linear
identity among logarithms. Dividing by `kT > 0` and using that `log` is injective on positive
reals gives the Saha equation.

For hydrogen, `n_e = n_p = x n` and `n_H = (1 − x) n` turn the left side into `n x²/(1 − x)`. On
`x < 1` the equation `x²/(1 − x) = s` is the quadratic `x² + s x − s = 0`; its root
`(−s + √(s² + 4s))/2` lies in `(0, 1)` because `s² < s² + 4s < (s + 2)²`, and any other root in
`(0, 1)` equals it, since the difference of the two roots times `x + y + s > 0` is zero. The map
`x ↦ x²/(1 − x)` is strictly increasing on `(0, 1)`, so its inverse, the ionization fraction, is
strictly increasing in `s`. At fixed `n`, `S(T)` is strictly increasing in `T` when `χ ≥ 0` and the
partition functions are independent of `T`, so the fraction is too.
-/

namespace Coelestis.Astrophysics

open Real Set

noncomputable def thermalWavelength (h m kT : ℝ) : ℝ := h / √(2 * π * m * kT)

noncomputable def chemicalPotential (kT ε n ℓ z : ℝ) : ℝ := ε + kT * Real.log (n * ℓ ^ 3 / z)

noncomputable def sahaFactor (h mₑ kT : ℝ) : ℝ := (2 * π * mₑ * kT / h ^ (2 : ℕ)) ^ (3 / 2 : ℝ)

def ionizationEquilibrium (h kT χ mA mI mₑ nA nI nₑ zA zI : ℝ) : Prop :=
  chemicalPotential kT 0 nA (thermalWavelength h mA kT) zA =
    chemicalPotential kT χ nI (thermalWavelength h mI kT) zI +
      chemicalPotential kT 0 nₑ (thermalWavelength h mₑ kT) 2

noncomputable def hydrogenIonizationFraction (s : ℝ) : ℝ := (-s + √(s ^ 2 + 4 * s)) / 2

private theorem thermalWavelength_pos {h m kT : ℝ} (hh : 0 < h) (hm : 0 < m) (hkT : 0 < kT) :
    0 < thermalWavelength h m kT := by
  unfold thermalWavelength; positivity

/-- `(2π m kT/h²)^{3/2} · λ³ = 1`. -/
private theorem sahaFactor_mul_cube {h m kT : ℝ} (hh : 0 < h) (hm : 0 < m) (hkT : 0 < kT) :
    sahaFactor h m kT * thermalWavelength h m kT ^ 3 = 1 := by
  have hA : 0 < 2 * π * m * kT := by positivity
  have hsq : 0 < √(2 * π * m * kT) := Real.sqrt_pos.2 hA
  have hpow : sahaFactor h m kT = (√(2 * π * m * kT) / h) ^ 3 := by
    unfold sahaFactor
    have hx : 0 ≤ 2 * π * m * kT / h ^ (2 : ℕ) := by positivity
    have h32 : (2 * π * m * kT / h ^ (2 : ℕ)) ^ (3 / 2 : ℝ) =
        (√(2 * π * m * kT / h ^ (2 : ℕ))) ^ (3 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; norm_num
    rw [h32, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hh.le]
  rw [hpow]
  unfold thermalWavelength
  field_simp

/-- **Saha ionization equation.** For classical ideal gases of atoms (or ions) `A` in stage `i`,
ions `I` in stage `i + 1` and electrons, with equal heavy-particle masses, the chemical
equilibrium `μ_A = μ_I + μ_e` holds exactly when
`nₑ n_I / n_A = (2 z_I / z_A) (2π mₑ kT/h²)^{3/2} e^{−χ/kT}`. -/
theorem saha_equation {h kT χ mA mI mₑ nA nI nₑ zA zI : ℝ} (hh : 0 < h) (hkT : 0 < kT)
    (hmA : 0 < mA) (hmₑ : 0 < mₑ) (hHeavyMass : mI = mA) (hnA : 0 < nA) (hnI : 0 < nI)
    (hnₑ : 0 < nₑ) (hzA : 0 < zA) (hzI : 0 < zI) :
    ionizationEquilibrium h kT χ mA mI mₑ nA nI nₑ zA zI ↔
      nₑ * nI / nA = 2 * zI / zA * sahaFactor h mₑ kT * Real.exp (-χ / kT) := by
  subst hHeavyMass
  set ℓA := thermalWavelength h mI kT with hℓA
  set ℓe := thermalWavelength h mₑ kT with hℓe
  have hℓA0 : 0 < ℓA := thermalWavelength_pos hh hmA hkT
  have hℓe0 : 0 < ℓe := thermalWavelength_pos hh hmₑ hkT
  have hF : sahaFactor h mₑ kT = (ℓe ^ 3)⁻¹ :=
    eq_inv_of_mul_eq_one_left (sahaFactor_mul_cube hh hmₑ hkT)
  have hlog3 : ∀ {n z ℓ : ℝ}, 0 < n → 0 < z → 0 < ℓ →
      Real.log (n * ℓ ^ 3 / z) = Real.log n + 3 * Real.log ℓ - Real.log z := by
    intro n z ℓ hn hz hℓ
    rw [Real.log_div (by positivity) hz.ne', Real.log_mul hn.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hlA := hlog3 hnA hzA hℓA0
  have hlI := hlog3 hnI hzI hℓA0
  have hle := hlog3 hnₑ two_pos hℓe0
  have hL : 0 < nₑ * nI / nA := by positivity
  have hR : 0 < 2 * zI / zA * sahaFactor h mₑ kT * Real.exp (-χ / kT) := by
    unfold sahaFactor; positivity
  have hlogL : Real.log (nₑ * nI / nA) = Real.log nₑ + Real.log nI - Real.log nA := by
    rw [Real.log_div (by positivity) hnA.ne', Real.log_mul hnₑ.ne' hnI.ne']
  have hlogR : Real.log (2 * zI / zA * sahaFactor h mₑ kT * Real.exp (-χ / kT)) =
      Real.log 2 + Real.log zI - Real.log zA - 3 * Real.log ℓe + -χ / kT := by
    rw [Real.log_mul (by unfold sahaFactor; positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by unfold sahaFactor; positivity), Real.log_div (by positivity)
        hzA.ne', Real.log_mul two_ne_zero hzI.ne', hF, Real.log_inv, Real.log_pow]
    push_cast; ring
  have hχ : kT * (-χ / kT) = -χ := by field_simp
  unfold ionizationEquilibrium chemicalPotential
  rw [hlA, hlI, hle]
  constructor
  · intro hE
    apply Real.log_injOn_pos (mem_Ioi.2 hL) (mem_Ioi.2 hR)
    apply mul_left_cancel₀ hkT.ne'
    rw [hlogL, hlogR]
    linear_combination (-1 : ℝ) * hE - hχ
  · intro hEq
    have hk := congrArg (fun y => kT * Real.log y) hEq
    simp only [hlogL, hlogR] at hk
    linear_combination (-1 : ℝ) * hk - hχ

/-- **Pure hydrogen plasma.** With `nₑ = n_p = x n` and `n_H = (1 − x) n`, the Saha balance
`nₑ n_p / n_H = S` is `x²/(1 − x) = S/n`. -/
theorem hydrogen_saha_iff {n x S : ℝ} (hn : 0 < n) (hx1 : x < 1) :
    (x * n) * (x * n) / ((1 - x) * n) = S ↔ x ^ 2 / (1 - x) = S / n := by
  have h1x : 0 < 1 - x := by linarith
  rw [div_eq_iff (by positivity), div_eq_iff h1x.ne', div_mul_eq_mul_div, eq_div_iff hn.ne']
  constructor
  · intro hE
    exact mul_left_cancel₀ hn.ne' (by linear_combination hE)
  · intro hE
    linear_combination n * hE

private theorem frac_eq_iff_quadratic {x s : ℝ} (hx1 : x < 1) :
    x ^ 2 / (1 - x) = s ↔ x ^ 2 + s * x - s = 0 := by
  have h1x : (1 - x) ≠ 0 := by linarith
  rw [div_eq_iff h1x]
  constructor <;> intro hE <;> linear_combination hE

/-- **Hydrogen ionization fraction.** For `s = S/n > 0`, `x = (−s + √(s² + 4s))/2` lies in
`(0, 1)`, solves `x²/(1 − x) = s`, and is the only solution in `(0, 1)`. -/
theorem hydrogenIonizationFraction_unique {s : ℝ} (hs : 0 < s) :
    (0 < hydrogenIonizationFraction s ∧ hydrogenIonizationFraction s < 1 ∧
      hydrogenIonizationFraction s ^ 2 / (1 - hydrogenIonizationFraction s) = s) ∧
    ∀ x, 0 < x → x < 1 → x ^ 2 / (1 - x) = s → x = hydrogenIonizationFraction s := by
  have hr2 : √(s ^ 2 + 4 * s) ^ 2 = s ^ 2 + 4 * s := Real.sq_sqrt (by positivity)
  have hlo : s < √(s ^ 2 + 4 * s) := by
    rw [Real.lt_sqrt hs.le]; linarith
  have hhi : √(s ^ 2 + 4 * s) < s + 2 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hX0 : 0 < hydrogenIonizationFraction s := by
    unfold hydrogenIonizationFraction; linarith
  have hX1 : hydrogenIonizationFraction s < 1 := by
    unfold hydrogenIonizationFraction; linarith
  have hquad : hydrogenIonizationFraction s ^ 2 + s * hydrogenIonizationFraction s - s = 0 := by
    unfold hydrogenIonizationFraction; linear_combination hr2 / 4
  refine ⟨⟨hX0, hX1, (frac_eq_iff_quadratic hX1).2 hquad⟩, fun x hx0 hx1 hx => ?_⟩
  have hq := (frac_eq_iff_quadratic hx1).1 hx
  have hprod : (x - hydrogenIonizationFraction s) * (x + hydrogenIonizationFraction s + s) = 0 := by
    linear_combination hq - hquad
  rcases mul_eq_zero.1 hprod with h | h
  · linarith
  · linarith

/-- **Monotonicity in `S/n`.** The hydrogen ionization fraction is strictly increasing in
`s = S/n` on `s > 0`. -/
theorem hydrogenIonizationFraction_strictMonoOn :
    StrictMonoOn hydrogenIonizationFraction (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨⟨hX0, hX1, hXs⟩, -⟩ := hydrogenIonizationFraction_unique hs'
  obtain ⟨⟨hY0, hY1, hYt⟩, -⟩ := hydrogenIonizationFraction_unique ht'
  by_contra hle
  rw [not_lt] at hle
  have hmono : hydrogenIonizationFraction t ^ 2 / (1 - hydrogenIonizationFraction t) ≤
      hydrogenIonizationFraction s ^ 2 / (1 - hydrogenIonizationFraction s) := by
    apply div_le_div₀ (by positivity) (by nlinarith) (by linarith) (by linarith)
  rw [hXs, hYt] at hmono
  linarith

/-- **Monotonicity in temperature.** If `χ ≥ 0` and the partition-function ratio `c = 2 z_I/z_A`
is a positive constant independent of temperature, then `S(T) = c (2π mₑ kT/h²)^{3/2} e^{−χ/kT}`
is strictly increasing in `kT`, and at fixed `n` so is the hydrogen ionization fraction. -/
theorem hydrogenIonizationFraction_lt_of_temperature {h mₑ χ c n kT₁ kT₂ : ℝ} (hh : 0 < h)
    (hmₑ : 0 < mₑ) (hχ : 0 ≤ χ) (hc : 0 < c) (hn : 0 < n) (hkT₁ : 0 < kT₁) (hlt : kT₁ < kT₂) :
    hydrogenIonizationFraction (c * sahaFactor h mₑ kT₁ * Real.exp (-χ / kT₁) / n) <
      hydrogenIonizationFraction (c * sahaFactor h mₑ kT₂ * Real.exp (-χ / kT₂) / n) := by
  have hkT₂ : 0 < kT₂ := hkT₁.trans hlt
  have hF : sahaFactor h mₑ kT₁ < sahaFactor h mₑ kT₂ := by
    unfold sahaFactor
    apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
    apply div_lt_div_of_pos_right _ (by positivity)
    have : 0 < 2 * π * mₑ := by positivity
    nlinarith
  have hE : Real.exp (-χ / kT₁) ≤ Real.exp (-χ / kT₂) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hχ hkT₁ hlt.le
  have hS : c * sahaFactor h mₑ kT₁ * Real.exp (-χ / kT₁) <
      c * sahaFactor h mₑ kT₂ * Real.exp (-χ / kT₂) := by
    have := mul_lt_mul_of_pos_left hF hc
    calc c * sahaFactor h mₑ kT₁ * Real.exp (-χ / kT₁)
        < c * sahaFactor h mₑ kT₂ * Real.exp (-χ / kT₁) :=
          mul_lt_mul_of_pos_right this (Real.exp_pos _)
      _ ≤ c * sahaFactor h mₑ kT₂ * Real.exp (-χ / kT₂) :=
          mul_le_mul_of_nonneg_left hE (by unfold sahaFactor; positivity)
  apply hydrogenIonizationFraction_strictMonoOn
  · exact mem_Ioi.2 (by unfold sahaFactor; positivity)
  · exact mem_Ioi.2 (by unfold sahaFactor; positivity)
  · exact div_lt_div_of_pos_right hS hn

end Coelestis.Astrophysics
