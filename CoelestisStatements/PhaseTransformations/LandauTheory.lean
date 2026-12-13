import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# PT-07 · Landau theory of phase transitions (statement)

**Theory.** Near a phase transition Landau expands the free energy (per volume) in powers of an
order parameter `η` allowed by symmetry, and takes the equilibrium state to be the global
minimizer.

*Continuous (second-order) transition.* With the symmetry `η ↦ −η`,
`F(η) = a + bη² + cη⁴`, `c > 0`, `b = b₀(T − T_c)`, `b₀ > 0`.
The global minimizer is `η = 0` (only) for `b ≥ 0` and `η = ±√(−b/(2c))` for `b < 0`, where
`F_min = a − b²/(4c)`. The equilibrium order parameter `η_eq(T) = √(b₀(T_c − T)/(2c))`
(nonnegative branch) is continuous, vanishes exactly for `T ≥ T_c` and equals
`√(b₀/(2c)) · √(T_c − T)` (critical exponent `1/2`). The equilibrium free energy `F_min(T)` is
`a − b₀²(T − T_c)²/(4c)` below `T_c` and `a` above; it is differentiable with continuous first
derivative (no latent heat), while the specific heat `C = −T d²F_min/dT²` tends to
`T_c b₀²/(2c)` from below and `0` from above: the jump is `ΔC = T_c b₀²/(2c)`.

*First-order transition with a cubic invariant.* Without the `η ↦ −η` symmetry,
`G(η) = a + bη² − dη³ + cη⁴`, `c, d > 0`. A global minimizer always exists. At
`b₁ = d²/(4c)` the global minimizers are exactly `0` and `η₁ = d/(2c)`, with `G(η₁) = G(0)`; for
`b > b₁` only `0`; for `b < b₁` every global minimizer exceeds `d/(2c)`. Hence no selection of
global minimizers is continuous at `b₁`: the order parameter jumps. Nonzero stationary points
(the ordered metastable state and the barrier) exist exactly for `b ≤ 9d²/(32c)` (spinodal).

**Setting.** Real numbers, one real scalar order parameter, coefficients independent of `η`;
`a`, `c`, `d`, `b₀`, `T_c` are temperature independent and only `b` is varied (linearly in `T` in
the quartic part; directly as the control parameter in the cubic part). All sign conditions
(`c > 0`, `b₀ > 0`, `d > 0`) are hypotheses of the theorems, not built into the definitions.
Global minimizers are expressed with Mathlib's `IsMinOn f Set.univ η`; derivatives with
`HasDerivAt` and `deriv`.

**Not covered here.** Spatially varying order parameters and gradient terms (Ginzburg–Landau);
fluctuations and the breakdown of mean-field exponents (Ginzburg criterion); multicomponent
order parameters and symmetry-group analysis of which invariants are allowed; the sixth-order
term and tricritical points; coupling to strain or other fields; hysteresis dynamics; the
temperature dependence of `b` in the cubic model (stated in terms of `b`, so the transition
temperature is wherever `b(T) = b₁`); the `b₀ > 0`, `c > 0` assumptions are not derived from a
microscopic model.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/LandauTheory.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-! ### Quartic model `a + bη² + cη⁴` -/

/-- Landau free energy `a + bη² + cη⁴` of a scalar order parameter `η` with the symmetry
`η ↦ −η`. -/
noncomputable def landauFreeEnergy (a b c η : ℝ) : ℝ :=
  a + b * η ^ 2 + c * η ^ 4

/-- **Disordered phase.** For `c > 0` and `b ≥ 0`, the only global minimizer of
`a + bη² + cη⁴` is `η = 0`. -/
theorem landauFreeEnergy_isMinOn_iff_of_nonneg {a b c η : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    IsMinOn (landauFreeEnergy a b c) univ η ↔ η = 0 := by
  sorry

/-- **Ordered phase, minimum value.** For `c > 0` and `b ≤ 0`, the free energy at
`η = √(−b/(2c))` is `a − b²/(4c)`. -/
theorem landauFreeEnergy_sqrt {a b c : ℝ} (hc : 0 < c) (hb : b ≤ 0) :
    landauFreeEnergy a b c (√(-b / (2 * c))) = a - b ^ 2 / (4 * c) := by
  sorry

/-- **Ordered phase, minimizers.** For `c > 0` and `b < 0`, the global minimizers of
`a + bη² + cη⁴` are exactly `η = ±√(−b/(2c))`. -/
theorem landauFreeEnergy_isMinOn_iff_of_neg {a b c η : ℝ} (hc : 0 < c) (hb : b < 0) :
    IsMinOn (landauFreeEnergy a b c) univ η ↔
      η = √(-b / (2 * c)) ∨ η = -√(-b / (2 * c)) := by
  sorry

/-! ### Temperature dependence, `b = b₀(T − T_c)` -/

/-- Equilibrium order parameter `η_eq(T) = √(b₀(T_c − T)/(2c))`: the nonnegative global minimizer
of the Landau free energy with `b = b₀(T − T_c)`. It is `0` for `T ≥ T_c` because `Real.sqrt`
of a nonpositive number is `0`. -/
noncomputable def landauOrderParameter (b₀ Tc c T : ℝ) : ℝ :=
  √(b₀ * (Tc - T) / (2 * c))

/-- Equilibrium free energy `F_min(T)`: the Landau free energy with `b = b₀(T − T_c)` evaluated at
the equilibrium order parameter. -/
noncomputable def landauMinFreeEnergy (a b₀ Tc c T : ℝ) : ℝ :=
  landauFreeEnergy a (b₀ * (T - Tc)) c (landauOrderParameter b₀ Tc c T)

/-- **Equilibrium.** For `c > 0`, `b₀ > 0`, at every temperature `η_eq(T)` is a global minimizer
of `a + b₀(T − T_c)η² + cη⁴`; hence `F_min(T)` is the global minimum value. -/
theorem landauOrderParameter_isMinOn {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    IsMinOn (landauFreeEnergy a (b₀ * (T - Tc)) c) univ (landauOrderParameter b₀ Tc c T) := by
  sorry

/-- **Order parameter vanishes exactly above `T_c`.** `η_eq(T) = 0 ↔ T_c ≤ T`. -/
theorem landauOrderParameter_eq_zero_iff {b₀ Tc c T : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    landauOrderParameter b₀ Tc c T = 0 ↔ Tc ≤ T := by
  sorry

/-- **Critical exponent `β = 1/2`.** `η_eq(T) = √(b₀/(2c)) · √(T_c − T)` for every `T` (both sides
vanish for `T ≥ T_c`). -/
theorem landauOrderParameter_eq_sqrt_mul_sqrt {b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    landauOrderParameter b₀ Tc c T = √(b₀ / (2 * c)) * √(Tc - T) := by
  sorry

/-- **Continuous transition.** `η_eq` is continuous in `T`. -/
theorem continuous_landauOrderParameter (b₀ Tc c : ℝ) :
    Continuous (landauOrderParameter b₀ Tc c) := by
  sorry

/-- **Continuous transition.** `η_eq(T) → 0` as `T → T_c⁻`. -/
theorem tendsto_landauOrderParameter_left {b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Tendsto (landauOrderParameter b₀ Tc c) (𝓝[<] Tc) (𝓝 0) := by
  sorry

/-- **Equilibrium free energy, piecewise.** `F_min(T) = a − b₀²(T − T_c)²/(4c)` for `T ≤ T_c` and
`F_min(T) = a` for `T > T_c`. -/
theorem landauMinFreeEnergy_eq {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    landauMinFreeEnergy a b₀ Tc c T =
      if T ≤ Tc then a - (b₀ * (T - Tc)) ^ 2 / (4 * c) else a := by
  sorry

/-- **First derivative (entropy).** `F_min` is differentiable at every `T`, with
`dF_min/dT = −b₀²(T − T_c)/(2c)` for `T ≤ T_c` and `0` for `T > T_c`; both branches give `0` at
`T_c`. -/
theorem hasDerivAt_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    HasDerivAt (landauMinFreeEnergy a b₀ Tc c)
      (if T ≤ Tc then -(b₀ ^ 2 * (T - Tc)) / (2 * c) else 0) T := by
  sorry

/-- **No latent heat.** The first derivative of `F_min` (minus the entropy) is continuous in `T`,
in particular at `T_c`. -/
theorem continuous_deriv_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Continuous (deriv (landauMinFreeEnergy a b₀ Tc c)) := by
  sorry

/-- **Specific-heat jump.** With `C(T) = −T · d²F_min/dT²`, the limit of `C` from below `T_c` is
`T_c b₀²/(2c)` and from above is `0`: the specific heat jumps by `ΔC = T_c b₀²/(2c)`. -/
theorem tendsto_specificHeat_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Tendsto (fun T => -T * deriv (deriv (landauMinFreeEnergy a b₀ Tc c)) T) (𝓝[<] Tc)
        (𝓝 (Tc * b₀ ^ 2 / (2 * c))) ∧
      Tendsto (fun T => -T * deriv (deriv (landauMinFreeEnergy a b₀ Tc c)) T) (𝓝[>] Tc)
        (𝓝 0) := by
  sorry

/-! ### Cubic invariant: `a + bη² − dη³ + cη⁴` -/

/-- Landau free energy with a cubic invariant, `a + bη² − dη³ + cη⁴` (no `η ↦ −η` symmetry). -/
noncomputable def landauCubicFreeEnergy (a b c d η : ℝ) : ℝ :=
  a + b * η ^ 2 - d * η ^ 3 + c * η ^ 4

/-- **Existence of equilibria.** For `c > 0` and any `b`, `d`, the free energy
`a + bη² − dη³ + cη⁴` has a global minimizer. -/
theorem exists_isMinOn_landauCubicFreeEnergy (a b c d : ℝ) (hc : 0 < c) :
    ∃ η, IsMinOn (landauCubicFreeEnergy a b c d) univ η := by
  sorry

/-- **Degenerate minima at `b₁ = d²/(4c)`.** For `c > 0` and `b = d²/(4c)`, the global
minimizers are exactly `η = 0` and `η₁ = d/(2c)`, with equal free energy `a` (they coincide if `d = 0`). -/
theorem landauCubicFreeEnergy_isMinOn_iff_of_eq {a c d η : ℝ} (hc : 0 < c) :
    IsMinOn (landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d) univ η ↔
      η = 0 ∨ η = d / (2 * c) := by
  sorry

/-- **Value at the degenerate point.** `G(d/(2c)) = G(0) = a` at `b = d²/(4c)`. -/
theorem landauCubicFreeEnergy_degenerate {a c d : ℝ} (hc : 0 < c) :
    landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d (d / (2 * c)) =
      landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d 0 := by
  sorry

/-- **Disordered side.** For `c > 0` and `b > d²/(4c)`, the only global minimizer is `η = 0`. -/
theorem landauCubicFreeEnergy_isMinOn_iff_of_gt {a b c d η : ℝ} (hc : 0 < c)
    (hb : d ^ 2 / (4 * c) < b) :
    IsMinOn (landauCubicFreeEnergy a b c d) univ η ↔ η = 0 := by
  sorry

/-- **Ordered side: no continuous branch from `0`.** For `c, d > 0` and `b < d²/(4c)`, every global
minimizer satisfies `η > d/(2c)`: the equilibrium order parameter stays above a fixed positive
bound right up to `b₁`. -/
theorem landauCubicFreeEnergy_isMinOn_gt {a b c d η : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : b < d ^ 2 / (4 * c)) (hmin : IsMinOn (landauCubicFreeEnergy a b c d) univ η) :
    d / (2 * c) < η := by
  sorry

/-- **First-order transition.** For `c, d > 0`, no choice `η*(b)` of global minimizers of
`a + bη² − dη³ + cη⁴` (one for each `b`) is continuous at `b₁ = d²/(4c)`: the order parameter
jumps from `0` (for `b > b₁`) to values above `d/(2c)` (for `b < b₁`). -/
theorem not_continuousAt_landauCubic_minimizer {a c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ηstar : ℝ → ℝ) (hmin : ∀ b, IsMinOn (landauCubicFreeEnergy a b c d) univ (ηstar b)) :
    ¬ ContinuousAt ηstar (d ^ 2 / (4 * c)) := by
  sorry

/-- **Spinodal.** For `c, d > 0`, the free energy `a + bη² − dη³ + cη⁴` has a stationary point
`η ≠ 0` (an ordered metastable or stable state, or the barrier between it and `0`) exactly when
`b ≤ 9d²/(32c)`. -/
theorem exists_ne_zero_hasDerivAt_landauCubic_iff {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∃ η, η ≠ 0 ∧ HasDerivAt (landauCubicFreeEnergy a b c d) 0 η) ↔
      b ≤ 9 * d ^ 2 / (32 * c) := by
  sorry

end Coelestis.PhaseTransformations
