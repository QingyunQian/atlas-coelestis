import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# SP-04 · Einstein A and B coefficients (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/EinsteinCoefficients.lean`, under
the same names. Catalogue id SP-04.

**Proof sketch.** Write `a = 8πhν³/c³` and `x = e^{hν/kT}`, so `x > 1` for `T > 0`,
`ρ = a/(x − 1)` and `e^{−hν/kT} = 1/x`. Then
`B₁₂ρN₁ − (A₂₁N₂ + B₂₁ρN₂) = N₁/(g₁ x (x − 1)) · L(x)` with the linear polynomial
`L(x) = (g₁B₁₂a − g₂A₂₁) x + g₂(A₂₁ − B₂₁a)` (`balance_sub_eq`). Hence detailed balance at
`T` is `L(x) = 0` when `N₁ > 0`. The temperatures `T = hν/k` and `T = hν/(2k)` give `x = e` and
`x = e²`, which differ, so both coefficients of `L` vanish: `A₂₁ = aB₂₁` and
`g₁B₁₂a = g₂A₂₁ = g₂aB₂₁`; cancelling `a > 0` gives `g₁B₁₂ = g₂B₂₁`. Conversely the two
relations make `L ≡ 0`, so the difference above is zero at every `T > 0`.
-/

namespace Coelestis.Spectroscopy

/-- Planck spectral energy density `ρ(ν,T) = (8πhν³/c³)/(e^{hν/kT} − 1)`, taken as an input. -/
noncomputable def planckDensity (h c k ν T : ℝ) : ℝ :=
  8 * Real.pi * h * ν ^ 3 / c ^ 3 / (Real.exp (h * ν / (k * T)) - 1)

/-- Einstein's detailed balance between absorption and emission for radiation density `ρ` and
populations `N₁`, `N₂`: `B₁₂ ρ N₁ = A₂₁ N₂ + B₂₁ ρ N₂`. -/
def detailedBalance (A₂₁ B₁₂ B₂₁ ρ N₁ N₂ : ℝ) : Prop :=
  B₁₂ * ρ * N₁ = A₂₁ * N₂ + B₂₁ * ρ * N₂

/-- Balance defect in terms of `x = e^{hν/kT}`: a nonzero factor times a linear polynomial. -/
private theorem balance_sub_eq {a x g₁ g₂ A₂₁ B₁₂ B₂₁ N₁ : ℝ} (hx : 1 < x) (hg₁ : 0 < g₁) :
    B₁₂ * (a / (x - 1)) * N₁ - (A₂₁ * (g₂ / g₁ * x⁻¹ * N₁) + B₂₁ * (a / (x - 1)) *
      (g₂ / g₁ * x⁻¹ * N₁)) =
      N₁ / (g₁ * x * (x - 1)) * ((g₁ * B₁₂ * a - g₂ * A₂₁) * x + g₂ * (A₂₁ - B₂₁ * a)) := by
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x - 1 ≠ 0 := by linarith
  have hg : g₁ ≠ 0 := hg₁.ne'
  field_simp
  ring

/-- Detailed balance at one temperature, in terms of the linear polynomial. -/
private theorem balance_at {h c k ν g₁ g₂ A₂₁ B₁₂ B₂₁ T N₁ N₂ : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hg₁ : 0 < g₁) (hT : 0 < T)
    (hBoltz : N₂ = g₂ / g₁ * Real.exp (-(h * ν / (k * T))) * N₁) :
    detailedBalance A₂₁ B₁₂ B₂₁ (planckDensity h c k ν T) N₁ N₂ ↔
      N₁ / (g₁ * Real.exp (h * ν / (k * T)) * (Real.exp (h * ν / (k * T)) - 1)) *
        ((g₁ * B₁₂ * (8 * Real.pi * h * ν ^ 3 / c ^ 3) - g₂ * A₂₁) * Real.exp (h * ν / (k * T)) +
          g₂ * (A₂₁ - B₂₁ * (8 * Real.pi * h * ν ^ 3 / c ^ 3))) = 0 := by
  have hx : 1 < Real.exp (h * ν / (k * T)) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [detailedBalance, ← sub_eq_zero, hBoltz, Real.exp_neg, planckDensity]
  rw [balance_sub_eq hx hg₁]

/-- **Einstein relations.** Detailed balance with Planck radiation and Boltzmann populations at
every temperature, with temperature-independent coefficients, forces `g₁ B₁₂ = g₂ B₂₁` and
`A₂₁ = (8πhν³/c³) B₂₁`. -/
theorem einstein_relations {h c k ν g₁ g₂ A₂₁ B₁₂ B₂₁ : ℝ} (N₁ N₂ : ℝ → ℝ)
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hN₁ : ∀ T, 0 < T → 0 < N₁ T)
    (hBoltz : ∀ T, 0 < T → N₂ T = g₂ / g₁ * Real.exp (-(h * ν / (k * T))) * N₁ T)
    (hBal : ∀ T, 0 < T →
      detailedBalance A₂₁ B₁₂ B₂₁ (planckDensity h c k ν T) (N₁ T) (N₂ T)) :
    g₁ * B₁₂ = g₂ * B₂₁ ∧ A₂₁ = 8 * Real.pi * h * ν ^ 3 / c ^ 3 * B₂₁ := by
  set a : ℝ := 8 * Real.pi * h * ν ^ 3 / c ^ 3 with ha
  have ha0 : 0 < a := by positivity
  -- the linear polynomial vanishes at every `x = e^{hν/kT}`, `T > 0`
  have hL : ∀ T, 0 < T → (g₁ * B₁₂ * a - g₂ * A₂₁) * Real.exp (h * ν / (k * T)) +
      g₂ * (A₂₁ - B₂₁ * a) = 0 := by
    intro T hT
    have hx : 1 < Real.exp (h * ν / (k * T)) := Real.one_lt_exp_iff.mpr (by positivity)
    have hfac : N₁ T / (g₁ * Real.exp (h * ν / (k * T)) * (Real.exp (h * ν / (k * T)) - 1))
        ≠ 0 := by
      have : 0 < Real.exp (h * ν / (k * T)) - 1 := by linarith
      have := hN₁ T hT
      positivity
    exact (mul_eq_zero.mp ((balance_at hh hk hν hg₁ hT (hBoltz T hT)).mp (hBal T hT))).resolve_left
      hfac
  have hT₁ : 0 < h * ν / k := by positivity
  have hT₂ : 0 < h * ν / (2 * k) := by positivity
  have e₁ : h * ν / (k * (h * ν / k)) = 1 := by field_simp
  have e₂ : h * ν / (k * (h * ν / (2 * k))) = 2 := by field_simp
  have L₁ := hL _ hT₁
  have L₂ := hL _ hT₂
  rw [e₁] at L₁
  rw [e₂] at L₂
  have hne : Real.exp 1 ≠ Real.exp 2 := by
    intro h12; have := Real.exp_injective h12; norm_num at this
  have hcoef : g₁ * B₁₂ * a - g₂ * A₂₁ = 0 := by
    have : (g₁ * B₁₂ * a - g₂ * A₂₁) * (Real.exp 1 - Real.exp 2) = 0 := by linear_combination L₁ - L₂
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hA : A₂₁ = a * B₂₁ := by
    have h0 : g₂ * (A₂₁ - B₂₁ * a) = 0 := by linear_combination L₁ - Real.exp 1 * hcoef
    have := (mul_eq_zero.mp h0).resolve_left hg₂.ne'
    linarith
  refine ⟨?_, hA⟩
  have : (g₁ * B₁₂ - g₂ * B₂₁) * a = 0 := by linear_combination hcoef + g₂ * hA
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ha0.ne')

/-- **Converse.** The Einstein relations give detailed balance with Planck radiation and
Boltzmann populations at every temperature. -/
theorem detailedBalance_of_einstein_relations {h c k ν g₁ g₂ A₂₁ B₁₂ B₂₁ : ℝ}
    (N₁ N₂ : ℝ → ℝ)
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hg₁ : 0 < g₁)
    (hBoltz : ∀ T, 0 < T → N₂ T = g₂ / g₁ * Real.exp (-(h * ν / (k * T))) * N₁ T)
    (hB : g₁ * B₁₂ = g₂ * B₂₁) (hA : A₂₁ = 8 * Real.pi * h * ν ^ 3 / c ^ 3 * B₂₁) :
    ∀ T, 0 < T → detailedBalance A₂₁ B₁₂ B₂₁ (planckDensity h c k ν T) (N₁ T) (N₂ T) := by
  intro T hT
  rw [balance_at hh hk hν hg₁ hT (hBoltz T hT)]
  have h1 : g₁ * B₁₂ * (8 * Real.pi * h * ν ^ 3 / c ^ 3) - g₂ * A₂₁ = 0 := by
    rw [hA]; linear_combination (8 * Real.pi * h * ν ^ 3 / c ^ 3) * hB
  have h2 : A₂₁ - B₂₁ * (8 * Real.pi * h * ν ^ 3 / c ^ 3) = 0 := by rw [hA]; ring
  rw [h1, h2]; ring

end Coelestis.Spectroscopy
