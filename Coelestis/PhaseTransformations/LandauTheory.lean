import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# PT-07 · Landau theory of phase transitions (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/LandauTheory.lean`, under
the same names. Catalogue id PT-07.

**Proof sketch.** Quartic model: `F(η) − a = η²(b + cη²)`, which is `≥ 0` with equality only at
`η = 0` when `b ≥ 0`; for `b < 0` complete the square,
`F(η) − (a − b²/(4c)) = c(η² + b/(2c))²`. With `b = b₀(T − T_c)` this gives the closed form
`F_min(T) = a − b₀²/(4c) · min(T − T_c, 0)²`, whose derivative `−b₀²/(2c) · min(T − T_c, 0)` is
continuous and whose second derivative is `−b₀²/(2c)` below `T_c` and `0` above.

Cubic model: `G(η) − a = η²(cη² − dη + b)`; at `b₁ = d²/(4c)` this is `cη²(η − d/(2c))²`. For
`b > b₁` the quadratic factor is positive. For `b < b₁`, `G(d/(2c)) < a`, so a global minimizer
`η*` has `cη*² − dη* + b < 0` and `G'(η*) = 0`, i.e. `4cη*² − 3dη* + 2b = 0`; eliminating `b`
gives `η*(d − 2cη*) < 0`, hence `η* > d/(2c)`. Existence of minimizers uses coercivity and
`Continuous.exists_forall_le'`. Spinodal: `G'(η) = η(4cη² − 3dη + 2b)` and
`(8cη − 3d)² = 9d² − 32bc` on the nonzero stationary points.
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
  constructor
  · intro h
    have h0 : landauFreeEnergy a b c η ≤ landauFreeEnergy a b c 0 := h (mem_univ 0)
    simp only [landauFreeEnergy] at h0
    by_contra hη
    have hη2 : 0 < η ^ 2 := by positivity
    nlinarith [mul_pos hc (mul_pos hη2 hη2), mul_nonneg hb hη2.le]
  · rintro rfl ξ _
    simp only [landauFreeEnergy, mem_ofPred_eq]
    have hξ2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
    nlinarith [mul_nonneg hb hξ2, mul_nonneg hc.le (pow_nonneg hξ2 2)]

/-- Completing the square for `b < 0`. -/
private theorem landauFreeEnergy_sub_min {a b c : ℝ} (hc : 0 < c) (η : ℝ) :
    landauFreeEnergy a b c η - (a - b ^ 2 / (4 * c)) = c * (η ^ 2 + b / (2 * c)) ^ 2 := by
  simp only [landauFreeEnergy]
  field_simp
  ring

/-- **Ordered phase, minimum value.** For `c > 0` and `b ≤ 0`, the free energy at
`η = √(−b/(2c))` is `a − b²/(4c)`. -/
theorem landauFreeEnergy_sqrt {a b c : ℝ} (hc : 0 < c) (hb : b ≤ 0) :
    landauFreeEnergy a b c (√(-b / (2 * c))) = a - b ^ 2 / (4 * c) := by
  have hm : 0 ≤ -b / (2 * c) := div_nonneg (by linarith) (by linarith)
  have h := landauFreeEnergy_sub_min (a := a) (b := b) hc (√(-b / (2 * c)))
  rw [sq_sqrt hm] at h
  have hz : -b / (2 * c) + b / (2 * c) = 0 := by ring
  rw [hz] at h
  linarith [h, show c * (0 : ℝ) ^ 2 = 0 by ring]

/-- **Ordered phase, minimizers.** For `c > 0` and `b < 0`, the global minimizers of
`a + bη² + cη⁴` are exactly `η = ±√(−b/(2c))`. -/
theorem landauFreeEnergy_isMinOn_iff_of_neg {a b c η : ℝ} (hc : 0 < c) (hb : b < 0) :
    IsMinOn (landauFreeEnergy a b c) univ η ↔
      η = √(-b / (2 * c)) ∨ η = -√(-b / (2 * c)) := by
  have hm : 0 ≤ -b / (2 * c) := div_nonneg (by linarith) (by linarith)
  set s := √(-b / (2 * c)) with hs
  have hs2 : s ^ 2 = -b / (2 * c) := sq_sqrt hm
  have hmin : landauFreeEnergy a b c s = a - b ^ 2 / (4 * c) := landauFreeEnergy_sqrt hc hb.le
  have key : ∀ ξ, landauFreeEnergy a b c ξ - landauFreeEnergy a b c s =
      c * (ξ ^ 2 - s ^ 2) ^ 2 := by
    intro ξ
    rw [hmin, landauFreeEnergy_sub_min hc, hs2]
    ring
  constructor
  · intro h
    have h0 : landauFreeEnergy a b c η ≤ landauFreeEnergy a b c s := h (mem_univ s)
    have hk := key η
    have hsq : c * (η ^ 2 - s ^ 2) ^ 2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg hc.le (sq_nonneg _))
    have hsq' : (η ^ 2 - s ^ 2) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hc.ne'
    have hηs : (η - s) * (η + s) = 0 := by
      have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp hsq'
      linear_combination this
    rcases mul_eq_zero.mp hηs with h1 | h1
    · left; linarith
    · right; linarith
  · intro h ξ _
    have hηval : landauFreeEnergy a b c η = landauFreeEnergy a b c s := by
      have hk := key η
      have : η ^ 2 = s ^ 2 := by rcases h with h | h <;> rw [h]; ring
      rw [this, sub_self] at hk
      linarith [hk, show c * (0 : ℝ) ^ 2 = 0 by ring]
    simp only [mem_ofPred_eq]
    rw [hηval]
    linarith [key ξ, mul_nonneg hc.le (sq_nonneg (ξ ^ 2 - s ^ 2))]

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
  rcases lt_or_ge T Tc with hT | hT
  · have hb : b₀ * (T - Tc) < 0 := mul_neg_of_pos_of_neg hb₀ (by linarith)
    refine (landauFreeEnergy_isMinOn_iff_of_neg hc hb).mpr (Or.inl ?_)
    rw [landauOrderParameter]
    congr 1
    ring
  · have hb : 0 ≤ b₀ * (T - Tc) := mul_nonneg hb₀.le (by linarith)
    refine (landauFreeEnergy_isMinOn_iff_of_nonneg hc hb).mpr ?_
    rw [landauOrderParameter]
    apply sqrt_eq_zero'.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos hb₀.le (by linarith)

/-- **Order parameter vanishes exactly above `T_c`.** `η_eq(T) = 0 ↔ T_c ≤ T`. -/
theorem landauOrderParameter_eq_zero_iff {b₀ Tc c T : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    landauOrderParameter b₀ Tc c T = 0 ↔ Tc ≤ T := by
  rw [landauOrderParameter, sqrt_eq_zero', div_nonpos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · by_contra hT
      push Not at hT
      have : 0 < b₀ * (Tc - T) := mul_pos hb₀ (by linarith)
      linarith
  · intro hT
    right
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hb₀.le (by linarith), by linarith⟩

/-- **Critical exponent `β = 1/2`.** `η_eq(T) = √(b₀/(2c)) · √(T_c − T)` for every `T` (both sides
vanish for `T ≥ T_c`). -/
theorem landauOrderParameter_eq_sqrt_mul_sqrt {b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    landauOrderParameter b₀ Tc c T = √(b₀ / (2 * c)) * √(Tc - T) := by
  rw [landauOrderParameter, ← sqrt_mul (div_nonneg hb₀.le (by linarith))]
  congr 1
  ring

/-- **Continuous transition.** `η_eq` is continuous in `T`. -/
theorem continuous_landauOrderParameter (b₀ Tc c : ℝ) :
    Continuous (landauOrderParameter b₀ Tc c) := by
  unfold landauOrderParameter
  fun_prop

/-- **Continuous transition.** `η_eq(T) → 0` as `T → T_c⁻`. -/
theorem tendsto_landauOrderParameter_left {b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Tendsto (landauOrderParameter b₀ Tc c) (𝓝[<] Tc) (𝓝 0) := by
  have h := (continuous_landauOrderParameter b₀ Tc c).tendsto Tc
  rw [(landauOrderParameter_eq_zero_iff hc hb₀).mpr le_rfl] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Closed form `F_min(T) = a − b₀²/(4c) · min(T − T_c, 0)²`. -/
private theorem landauMinFreeEnergy_eq_min {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    landauMinFreeEnergy a b₀ Tc c T = a - b₀ ^ 2 / (4 * c) * (min (T - Tc) 0) ^ 2 := by
  rcases le_or_gt T Tc with hT | hT
  · have hb : b₀ * (T - Tc) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₀.le (by linarith)
    rw [min_eq_left (by linarith), landauMinFreeEnergy]
    have hη : landauOrderParameter b₀ Tc c T = √(-(b₀ * (T - Tc)) / (2 * c)) := by
      rw [landauOrderParameter]; congr 1; ring
    rw [hη, landauFreeEnergy_sqrt hc hb]
    ring
  · have h0 : landauOrderParameter b₀ Tc c T = 0 :=
      (landauOrderParameter_eq_zero_iff hc hb₀).mpr hT.le
    rw [min_eq_right (by linarith), landauMinFreeEnergy, h0, landauFreeEnergy]
    ring

/-- **Equilibrium free energy, piecewise.** `F_min(T) = a − b₀²(T − T_c)²/(4c)` for `T ≤ T_c` and
`F_min(T) = a` for `T > T_c`. -/
theorem landauMinFreeEnergy_eq {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    landauMinFreeEnergy a b₀ Tc c T =
      if T ≤ Tc then a - (b₀ * (T - Tc)) ^ 2 / (4 * c) else a := by
  rw [landauMinFreeEnergy_eq_min hc hb₀]
  split_ifs with hT
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

/-- Derivative of `x ↦ min(x, 0)²` is `2 min(x, 0)`, including at the kink `x = 0`. -/
private theorem hasDerivAt_min_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    rw [min_eq_left hx.le]
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [min_eq_left (le_of_lt hy)]
  · subst hx
    have h1 : HasDerivWithinAt (fun y : ℝ => (min y 0) ^ 2) 0 (Iic 0) 0 := by
      have h : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      refine h.hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
      rw [min_eq_left (mem_Iic.mp hy)]
    have h2 : HasDerivWithinAt (fun y : ℝ => (min y 0) ^ 2) 0 (Ici 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
      rw [min_eq_right (mem_Ici.mp hy)]; ring
    have h3 := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa using h3
  · rw [min_eq_right hx.le]
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    rw [show (2 : ℝ) * 0 = 0 by ring]
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [min_eq_right (le_of_lt hy)]; ring

/-- Derivative of `x ↦ min(x, 0)` away from `0`. -/
private theorem hasDerivAt_min_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => min y 0) (if x < 0 then 1 else 0) x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp only [hx, ↓reduceIte]
    apply (hasDerivAt_id x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact min_eq_left (le_of_lt hy)
  · simp only [not_lt.mpr hx.le, ↓reduceIte]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact min_eq_right (le_of_lt hy)

/-- The derivative of `F_min` at every `T`. -/
private theorem hasDerivAt_landauMinFreeEnergy' {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀)
    (T : ℝ) :
    HasDerivAt (landauMinFreeEnergy a b₀ Tc c) (-(b₀ ^ 2 / (2 * c)) * min (T - Tc) 0) T := by
  have hfun : landauMinFreeEnergy a b₀ Tc c =
      fun T => a - b₀ ^ 2 / (4 * c) * (min (T - Tc) 0) ^ 2 :=
    funext (landauMinFreeEnergy_eq_min hc hb₀)
  rw [hfun]
  have hin : HasDerivAt (fun x : ℝ => x - Tc) 1 T := (hasDerivAt_id' T).sub_const Tc
  have h' := (hasDerivAt_min_sq (T - Tc)).comp T hin
  have h : HasDerivAt (fun T => (min (T - Tc) 0) ^ 2) (2 * min (T - Tc) 0 * 1) T := h'
  have h2 := (h.const_mul (b₀ ^ 2 / (4 * c))).const_sub a
  exact h2.congr_deriv (by field_simp; ring)

private theorem deriv_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    deriv (landauMinFreeEnergy a b₀ Tc c) = fun T => -(b₀ ^ 2 / (2 * c)) * min (T - Tc) 0 :=
  funext fun T => (hasDerivAt_landauMinFreeEnergy' hc hb₀ T).deriv

/-- **First derivative (entropy).** `F_min` is differentiable at every `T`, with
`dF_min/dT = −b₀²(T − T_c)/(2c)` for `T ≤ T_c` and `0` for `T > T_c`; both branches give `0` at
`T_c`. -/
theorem hasDerivAt_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) (T : ℝ) :
    HasDerivAt (landauMinFreeEnergy a b₀ Tc c)
      (if T ≤ Tc then -(b₀ ^ 2 * (T - Tc)) / (2 * c) else 0) T := by
  convert hasDerivAt_landauMinFreeEnergy' (a := a) hc hb₀ T using 1
  split_ifs with hT
  · rw [min_eq_left (by linarith)]; field_simp
  · rw [min_eq_right (by linarith)]; ring

/-- **No latent heat.** The first derivative of `F_min` (minus the entropy) is continuous in `T`,
in particular at `T_c`. -/
theorem continuous_deriv_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Continuous (deriv (landauMinFreeEnergy a b₀ Tc c)) := by
  rw [deriv_landauMinFreeEnergy hc hb₀]
  fun_prop

private theorem deriv_deriv_landauMinFreeEnergy {a b₀ Tc c T : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀)
    (hT : T ≠ Tc) :
    deriv (deriv (landauMinFreeEnergy a b₀ Tc c)) T =
      if T < Tc then -(b₀ ^ 2 / (2 * c)) else 0 := by
  rw [deriv_landauMinFreeEnergy hc hb₀]
  have hin : HasDerivAt (fun x : ℝ => x - Tc) 1 T := (hasDerivAt_id' T).sub_const Tc
  have h0' := (hasDerivAt_min_zero (sub_ne_zero.mpr hT)).comp T hin
  have h0 : HasDerivAt (fun T => min (T - Tc) 0) ((if T - Tc < 0 then 1 else 0) * 1) T := h0'
  rw [(h0.const_mul (-(b₀ ^ 2 / (2 * c)))).deriv]
  by_cases hlt : T < Tc
  · have : T - Tc < 0 := by linarith
    simp [hlt, this]
  · have : ¬ T - Tc < 0 := by intro h; exact hlt (by linarith)
    simp [hlt, this]

/-- **Specific-heat jump.** With `C(T) = −T · d²F_min/dT²`, the limit of `C` from below `T_c` is
`T_c b₀²/(2c)` and from above is `0`: the specific heat jumps by `ΔC = T_c b₀²/(2c)`. -/
theorem tendsto_specificHeat_landauMinFreeEnergy {a b₀ Tc c : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Tendsto (fun T => -T * deriv (deriv (landauMinFreeEnergy a b₀ Tc c)) T) (𝓝[<] Tc)
        (𝓝 (Tc * b₀ ^ 2 / (2 * c))) ∧
      Tendsto (fun T => -T * deriv (deriv (landauMinFreeEnergy a b₀ Tc c)) T) (𝓝[>] Tc)
        (𝓝 0) := by
  constructor
  · have hlim : Tendsto (fun T : ℝ => T * b₀ ^ 2 / (2 * c)) (𝓝[<] Tc)
        (𝓝 (Tc * b₀ ^ 2 / (2 * c))) := by
      have hc' : Continuous (fun T : ℝ => T * b₀ ^ 2 / (2 * c)) := by fun_prop
      exact (hc'.tendsto Tc).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hT' : T < Tc := hT
    rw [deriv_deriv_landauMinFreeEnergy hc hb₀ (ne_of_lt hT)]
    simp only [hT', ↓reduceIte]
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hT' : ¬ T < Tc := not_lt.mpr (le_of_lt (show Tc < T from hT))
    rw [deriv_deriv_landauMinFreeEnergy hc hb₀ (ne_of_gt hT)]
    simp only [hT', ↓reduceIte]
    ring

/-! ### Cubic invariant: `a + bη² − dη³ + cη⁴` -/

/-- Landau free energy with a cubic invariant, `a + bη² − dη³ + cη⁴` (no `η ↦ −η` symmetry). -/
noncomputable def landauCubicFreeEnergy (a b c d η : ℝ) : ℝ :=
  a + b * η ^ 2 - d * η ^ 3 + c * η ^ 4

private theorem landauCubicFreeEnergy_sub (a b c d η : ℝ) :
    landauCubicFreeEnergy a b c d η - a = η ^ 2 * (c * η ^ 2 - d * η + b) := by
  simp only [landauCubicFreeEnergy]; ring

private theorem hasDerivAt_landauCubicFreeEnergy (a b c d η : ℝ) :
    HasDerivAt (landauCubicFreeEnergy a b c d)
      (η * (4 * c * η ^ 2 - 3 * d * η + 2 * b)) η := by
  have hp : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ n) (n * η ^ (n - 1)) η :=
    fun n => hasDerivAt_pow n η
  have h := ((((hp 2).const_mul b).const_add a).sub ((hp 3).const_mul d)).add
    ((hp 4).const_mul c)
  have hfun : landauCubicFreeEnergy a b c d =
      fun x => a + b * x ^ 2 - d * x ^ 3 + c * x ^ 4 := rfl
  rw [hfun]
  convert h using 1
  push_cast
  ring

/-- **Existence of equilibria.** For `c > 0` and any `b`, `d`, the free energy
`a + bη² − dη³ + cη⁴` has a global minimizer. -/
theorem exists_isMinOn_landauCubicFreeEnergy (a b c d : ℝ) (hc : 0 < c) :
    ∃ η, IsMinOn (landauCubicFreeEnergy a b c d) univ η := by
  have hcont : Continuous (landauCubicFreeEnergy a b c d) := by
    unfold landauCubicFreeEnergy; fun_prop
  set R : ℝ := (|d| + |b|) / c + 1 with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (|d| + |b|) / c := div_nonneg (by positivity) hc.le
    linarith
  have hev : ∀ᶠ x in cocompact ℝ,
      landauCubicFreeEnergy a b c d 0 ≤ landauCubicFreeEnergy a b c d x := by
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun x hx => ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, norm_eq_abs] at hx
    simp only [mem_ofPred_eq]
    have h0 : landauCubicFreeEnergy a b c d 0 = a := by simp [landauCubicFreeEnergy]
    rw [h0]
    have hsub := landauCubicFreeEnergy_sub a b c d x
    have hcR : c * R = |d| + |b| + c := by rw [hR]; field_simp
    have hxR : c * |x| ≥ |d| + |b| + c := by
      rw [← hcR]; exact mul_le_mul_of_nonneg_left hx.le hc.le
    have hq : 0 ≤ c * x ^ 2 - d * x + b := by
      have hx2 : x ^ 2 = |x| * |x| := by rw [sq, abs_mul_abs_self]
      have hdx : d * x ≤ |d| * |x| := by rw [← abs_mul]; exact le_abs_self _
      have hbb : -|b| ≤ b := neg_abs_le b
      have hx1 : 1 ≤ |x| := le_trans hR1 hx.le
      nlinarith [abs_nonneg x, abs_nonneg b, abs_nonneg d]
    nlinarith [sq_nonneg x]
  obtain ⟨η, hη⟩ := hcont.exists_forall_le' 0 hev
  exact ⟨η, fun ξ _ => hη ξ⟩

/-- **Degenerate minima at `b₁ = d²/(4c)`.** For `c > 0` and `b = d²/(4c)`, the global
minimizers are exactly `η = 0` and `η₁ = d/(2c)`, with equal free energy `a` (they coincide if `d = 0`). -/
theorem landauCubicFreeEnergy_isMinOn_iff_of_eq {a c d η : ℝ} (hc : 0 < c) :
    IsMinOn (landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d) univ η ↔
      η = 0 ∨ η = d / (2 * c) := by
  have key : ∀ ξ, landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d ξ - a =
      c * (ξ * (ξ - d / (2 * c))) ^ 2 := by
    intro ξ; rw [landauCubicFreeEnergy_sub]; field_simp; ring
  have hval0 : landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d 0 = a := by
    simp [landauCubicFreeEnergy]
  constructor
  · intro h
    have h0 := h (mem_univ 0)
    simp only [mem_ofPred_eq, hval0] at h0
    have hk := key η
    have hsq : c * (η * (η - d / (2 * c))) ^ 2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg hc.le (sq_nonneg _))
    have h2 := (mul_eq_zero.mp hsq).resolve_left hc.ne'
    rcases mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2) with h3 | h3
    · left; exact h3
    · right; linarith
  · intro h ξ _
    simp only [mem_ofPred_eq]
    have hη : landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d η = a := by
      have hk := key η
      rcases h with h | h <;> rw [h] at hk ⊢ <;> [exact hval0; skip]
      simp at hk; linarith
    rw [hη]
    nlinarith [key ξ, mul_nonneg hc.le (sq_nonneg (ξ * (ξ - d / (2 * c))))]

/-- **Value at the degenerate point.** `G(d/(2c)) = G(0) = a` at `b = d²/(4c)`. -/
theorem landauCubicFreeEnergy_degenerate {a c d : ℝ} (hc : 0 < c) :
    landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d (d / (2 * c)) =
      landauCubicFreeEnergy a (d ^ 2 / (4 * c)) c d 0 := by
  simp only [landauCubicFreeEnergy]
  field_simp
  ring

/-- **Disordered side.** For `c > 0` and `b > d²/(4c)`, the only global minimizer is `η = 0`. -/
theorem landauCubicFreeEnergy_isMinOn_iff_of_gt {a b c d η : ℝ} (hc : 0 < c)
    (hb : d ^ 2 / (4 * c) < b) :
    IsMinOn (landauCubicFreeEnergy a b c d) univ η ↔ η = 0 := by
  have hdisc : d ^ 2 < 4 * c * b := by
    rw [div_lt_iff₀ (by linarith)] at hb; linarith
  have hq : ∀ ξ, 0 < c * ξ ^ 2 - d * ξ + b := by
    intro ξ
    nlinarith [sq_nonneg (2 * c * ξ - d)]
  have hval0 : landauCubicFreeEnergy a b c d 0 = a := by simp [landauCubicFreeEnergy]
  constructor
  · intro h
    have h0 := h (mem_univ 0)
    simp only [mem_ofPred_eq, hval0] at h0
    by_contra hη
    have hη2 : 0 < η ^ 2 := by positivity
    have := landauCubicFreeEnergy_sub a b c d η
    nlinarith [mul_pos hη2 (hq η)]
  · rintro rfl ξ _
    simp only [mem_ofPred_eq, hval0]
    nlinarith [landauCubicFreeEnergy_sub a b c d ξ, mul_nonneg (sq_nonneg ξ) (hq ξ).le]

/-- **Ordered side: no continuous branch from `0`.** For `c, d > 0` and `b < d²/(4c)`, every global
minimizer satisfies `η > d/(2c)`: the equilibrium order parameter stays above a fixed positive
bound right up to `b₁`. -/
theorem landauCubicFreeEnergy_isMinOn_gt {a b c d η : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : b < d ^ 2 / (4 * c)) (hmin : IsMinOn (landauCubicFreeEnergy a b c d) univ η) :
    d / (2 * c) < η := by
  set η₁ := d / (2 * c) with hη₁
  have hval1 : landauCubicFreeEnergy a b c d η₁ - a = η₁ ^ 2 * (b - d ^ 2 / (4 * c)) := by
    rw [landauCubicFreeEnergy_sub, hη₁]; field_simp; ring
  have hη₁pos : 0 < η₁ := div_pos hd (by linarith)
  have hneg1 : landauCubicFreeEnergy a b c d η₁ - a < 0 := by
    rw [hval1]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hle : landauCubicFreeEnergy a b c d η ≤ landauCubicFreeEnergy a b c d η₁ :=
    hmin (mem_univ _)
  have hGη : η ^ 2 * (c * η ^ 2 - d * η + b) < 0 := by
    rw [← landauCubicFreeEnergy_sub a b c d η]; linarith
  have hq : c * η ^ 2 - d * η + b < 0 := by
    by_contra hcon; push Not at hcon
    linarith [mul_nonneg (sq_nonneg η) hcon]
  have hη0 : η ≠ 0 := by rintro rfl; simp at hGη
  have hderiv : η * (4 * c * η ^ 2 - 3 * d * η + 2 * b) = 0 := by
    have hloc : IsLocalMin (landauCubicFreeEnergy a b c d) η :=
      (hmin.isLocalMin (Filter.univ_mem))
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_landauCubicFreeEnergy a b c d η)
  have hstat : 4 * c * η ^ 2 - 3 * d * η + 2 * b = 0 :=
    (mul_eq_zero.mp hderiv).resolve_left hη0
  have hprod : η * (d - 2 * c * η) < 0 := by nlinarith
  rcases lt_or_gt_of_ne hη0 with hneg | hpos
  · exfalso
    have hle' : landauCubicFreeEnergy a b c d η ≤ landauCubicFreeEnergy a b c d (-η) :=
      hmin (mem_univ _)
    have hdiff : landauCubicFreeEnergy a b c d (-η) - landauCubicFreeEnergy a b c d η =
        2 * d * η ^ 3 := by
      simp only [landauCubicFreeEnergy]; ring
    have hη3 : η ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    nlinarith
  · have h2 : d - 2 * c * η < 0 := by
      by_contra hcon; push Not at hcon; nlinarith
    rw [hη₁, div_lt_iff₀ (by linarith)]
    linarith

/-- **First-order transition.** For `c, d > 0`, no choice `η*(b)` of global minimizers of
`a + bη² − dη³ + cη⁴` (one for each `b`) is continuous at `b₁ = d²/(4c)`: the order parameter
jumps from `0` (for `b > b₁`) to values above `d/(2c)` (for `b < b₁`). -/
theorem not_continuousAt_landauCubic_minimizer {a c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ηstar : ℝ → ℝ) (hmin : ∀ b, IsMinOn (landauCubicFreeEnergy a b c d) univ (ηstar b)) :
    ¬ ContinuousAt ηstar (d ^ 2 / (4 * c)) := by
  intro hcont
  set b₁ := d ^ 2 / (4 * c)
  have hright : ηstar b₁ = 0 := by
    have h : Tendsto ηstar (𝓝[>] b₁) (𝓝 (ηstar b₁)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto ηstar (𝓝[>] b₁) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact ((landauCubicFreeEnergy_isMinOn_iff_of_gt hc hb).mp (hmin b)).symm
    exact tendsto_nhds_unique h h0
  have hleft : d / (2 * c) ≤ ηstar b₁ := by
    have h : Tendsto ηstar (𝓝[<] b₁) (𝓝 (ηstar b₁)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (landauCubicFreeEnergy_isMinOn_gt hc hd hb (hmin b)).le
  have : 0 < d / (2 * c) := div_pos hd (by linarith)
  linarith

/-- **Spinodal.** For `c, d > 0`, the free energy `a + bη² − dη³ + cη⁴` has a stationary point
`η ≠ 0` (an ordered metastable or stable state, or the barrier between it and `0`) exactly when
`b ≤ 9d²/(32c)`. -/
theorem exists_ne_zero_hasDerivAt_landauCubic_iff {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∃ η, η ≠ 0 ∧ HasDerivAt (landauCubicFreeEnergy a b c d) 0 η) ↔
      b ≤ 9 * d ^ 2 / (32 * c) := by
  constructor
  · rintro ⟨η, hη0, hη⟩
    have h := (hasDerivAt_landauCubicFreeEnergy a b c d η).unique hη
    have hstat : 4 * c * η ^ 2 - 3 * d * η + 2 * b = 0 := (mul_eq_zero.mp h).resolve_left hη0
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (8 * c * η - 3 * d)]
  · intro hb
    have hD : 0 ≤ 9 * d ^ 2 - 32 * b * c := by
      rw [le_div_iff₀ (by linarith)] at hb; linarith
    set s := √(9 * d ^ 2 - 32 * b * c) with hs
    have hs2 : s ^ 2 = 9 * d ^ 2 - 32 * b * c := sq_sqrt hD
    have hs0 : 0 ≤ s := sqrt_nonneg _
    refine ⟨(3 * d + s) / (8 * c), ?_, ?_⟩
    · exact (div_pos (by linarith) (by linarith)).ne'
    · convert hasDerivAt_landauCubicFreeEnergy a b c d ((3 * d + s) / (8 * c)) using 1
      field_simp
      nlinarith [hs2]

end Coelestis.PhaseTransformations
