import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# PT-05 · Bragg–Williams mean-field order–disorder (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/BraggWilliams.lean`, under
the same names. Catalogue id PT-05.

**Proof sketch.** Differentiating `x ↦ x ln x` along `(1 ± η)/2` gives
`f'(η) = −k T_c η + kT artanh η` and `f''(η) = −k T_c + kT/(1 − η²)` on `(−1, 1)`. Since `artanh`
inverts `tanh`, `f'(η) = 0` iff `artanh η = (T_c/T) η` iff `η = tanh(T_c η/T)`. The power series
`ln(1 + η) − ln(1 − η) = 2 Σ η^{2j+1}/(2j + 1)` has nonnegative terms for `η ≥ 0`, so
`artanh η ≥ η + η³/3` there, and by oddness `η artanh η ≥ η² + η⁴/3` on `(−1, 1)`. For a solution
this reads `(T_c/T) η² ≥ η² + η⁴/3`, hence `η = 0` when `T ≥ T_c` and `η² ≤ 3(T_c − T)/T` when
`T ≤ T_c`; the latter bound squeezes `η(T) → 0` as `T → T_c⁻`. For existence below `T_c`, with
`a = T_c/T > 1`, the function `g(x) = tanh(a x) − x` is continuous, `g(1) = tanh a − 1 < 0`, and
`tanh x ≥ x/(1 + x)` (from `e^{2x} ≥ 1 + 2x`) gives `g((a − 1)/(2a)) > 0`; the intermediate value
theorem yields a root in `[(a − 1)/(2a), 1]`.
-/

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- Bragg–Williams critical temperature `T_c = zV/(2k)` for coordination number `z`, ordering
energy `V` (normalized so that the configurational energy per site relative to the disordered
state is `−(zV/4) η²`) and Boltzmann constant `k`. -/
noncomputable def braggWilliamsCriticalTemperature (z V k : ℝ) : ℝ := z * V / (2 * k)

/-- Bragg–Williams free energy per site as a function of the long-range order parameter `η`:
`f(η) = −(k T_c/2) η² + kT [((1 + η)/2) ln((1 + η)/2) + ((1 − η)/2) ln((1 − η)/2)]`.
Meaningful for `−1 < η < 1`. -/
noncomputable def braggWilliamsFreeEnergy (k Tc T η : ℝ) : ℝ :=
  -(k * Tc / 2) * η ^ 2 +
    k * T * ((1 + η) / 2 * log ((1 + η) / 2) + (1 - η) / 2 * log ((1 - η) / 2))

private theorem artanh_eq_half_log_sub {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    artanh η = (log (1 + η) - log (1 - η)) / 2 := by
  have h1 : (1 + η) ≠ 0 := by linarith [hη.1]
  have h2 : (1 - η) ≠ 0 := by linarith [hη.2]
  rw [artanh_eq_half_log ⟨hη.1.le, hη.2.le⟩, log_div h1 h2]; ring

/-- First derivative: `f'(η) = −k T_c η + kT artanh η` on `(−1, 1)`. -/
theorem hasDerivAt_braggWilliamsFreeEnergy (k Tc T : ℝ) {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (braggWilliamsFreeEnergy k Tc T) (-(k * Tc) * η + k * T * artanh η) η := by
  have hp : (1 + η) / 2 ≠ 0 := by have := hη.1; intro h; linarith
  have hm : (1 - η) / 2 ≠ 0 := by have := hη.2; intro h; linarith
  have hP : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) η := by
    simpa using ((hasDerivAt_id η).const_add 1).div_const 2
  have hM : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-1 / 2) η := by
    simpa using ((hasDerivAt_id η).const_sub 1).div_const 2
  have hA := (Real.hasDerivAt_mul_log hp).comp η hP
  have hB := (Real.hasDerivAt_mul_log hm).comp η hM
  have hQ := ((hasDerivAt_pow 2 η).const_mul (-(k * Tc / 2)))
  have := hQ.add ((hA.add hB).const_mul (k * T))
  convert this using 1
  · funext x; simp [braggWilliamsFreeEnergy, Function.comp]
  · have h1 : (1 + η) ≠ 0 := by linarith [hη.1]
    have h2 : (1 - η) ≠ 0 := by linarith [hη.2]
    rw [artanh_eq_half_log_sub hη, log_div h1 (two_ne_zero), log_div h2 (two_ne_zero)]
    push_cast; ring

private theorem hasDerivAt_fd (k Tc T : ℝ) {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => -(k * Tc) * x + k * T * ((log (1 + x) - log (1 - x)) / 2))
      (-(k * Tc) + k * T / (1 - η ^ 2)) η := by
  have h1 : (1 + η) ≠ 0 := by linarith [hη.1]
  have h2 : (1 - η) ≠ 0 := by linarith [hη.2]
  have hL1 := ((hasDerivAt_id η).const_add 1).log h1
  have hL2 := ((hasDerivAt_id η).const_sub 1).log h2
  have := ((hasDerivAt_id η).const_mul (-(k * Tc))).add
    (((hL1.sub hL2).div_const 2).const_mul (k * T))
  convert this using 1
  · funext x; simp only [Pi.add_apply, Pi.sub_apply, id]
  · simp only [id]
    have h3 : (1 - η ^ 2) ≠ 0 := by
      have : (1 - η ^ 2) = (1 + η) * (1 - η) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    field_simp
    ring

/-- Second derivative: `f''(η) = −k T_c + kT/(1 − η²)` on `(−1, 1)`; at `η = 0` it is `k(T − T_c)`,
so the disordered state loses local stability exactly at `T = T_c`. -/
theorem deriv_deriv_braggWilliamsFreeEnergy (k Tc T : ℝ) {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv (braggWilliamsFreeEnergy k Tc T)) η = -(k * Tc) + k * T / (1 - η ^ 2) := by
  have hev : deriv (braggWilliamsFreeEnergy k Tc T) =ᶠ[𝓝 η]
      fun x => -(k * Tc) * x + k * T * ((log (1 + x) - log (1 - x)) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hη] with x hx
    rw [(hasDerivAt_braggWilliamsFreeEnergy k Tc T hx).deriv, artanh_eq_half_log_sub hx]
  rw [hev.deriv_eq]
  exact (hasDerivAt_fd k Tc T hη).deriv

/-- Stationarity is the mean-field self-consistency equation: for `k > 0`, `T > 0` and
`η ∈ (−1, 1)`, `f'(η) = 0` iff `η = tanh(T_c η / T)`. -/
theorem braggWilliams_stationary_iff {k Tc T η : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hη : η ∈ Ioo (-1 : ℝ) 1) :
    deriv (braggWilliamsFreeEnergy k Tc T) η = 0 ↔ η = tanh (Tc * η / T) := by
  rw [(hasDerivAt_braggWilliamsFreeEnergy k Tc T hη).deriv]
  constructor
  · intro h
    have hA : artanh η = Tc * η / T := by
      field_simp
      nlinarith [h]
    rw [← hA, tanh_artanh hη]
  · intro h
    have hA : artanh η = Tc * η / T := by rw [h, artanh_tanh, ← h]
    rw [hA]; field_simp; ring

private theorem artanh_ge {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) : η + η ^ 3 / 3 ≤ artanh η := by
  have habs : |η| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hS := hasSum_log_sub_log_of_abs_lt_one habs
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hS
  rw [artanh_eq_half_log_sub ⟨by linarith, h1⟩]
  simp [Finset.sum_range_succ] at hle
  norm_num at hle
  linarith

private theorem mul_artanh_ge {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    η ^ 2 + η ^ 4 / 3 ≤ η * artanh η := by
  rcases le_total 0 η with h0 | h0
  · have := artanh_ge h0 hη.2
    nlinarith
  · have hn := artanh_ge (η := -η) (by linarith) (by linarith [hη.1])
    have hodd : artanh (-η) = -artanh η := by
      rw [artanh_eq_half_log_sub ⟨by linarith [hη.2], by linarith [hη.1]⟩,
        artanh_eq_half_log_sub hη]
      ring_nf
    rw [hodd] at hn
    nlinarith

private theorem selfConsistent_key {Tc T η : ℝ} (hη : η = tanh (Tc * η / T)) :
    η ^ 2 + η ^ 4 / 3 ≤ Tc / T * η ^ 2 := by
  have hmem : η ∈ Ioo (-1 : ℝ) 1 := by rw [hη]; exact ⟨neg_one_lt_tanh _, tanh_lt_one _⟩
  have hA : artanh η = Tc * η / T := by rw [hη, artanh_tanh, ← hη]
  have := mul_artanh_ge hmem
  rw [hA] at this
  calc η ^ 2 + η ^ 4 / 3 ≤ η * (Tc * η / T) := this
    _ = Tc / T * η ^ 2 := by ring

/-- At or above the critical temperature the only solution of the self-consistency equation is the
disordered state: for `0 < T` and `T_c ≤ T`, `η = tanh(T_c η / T)` forces `η = 0`. -/
theorem braggWilliams_selfConsistent_eq_zero {Tc T η : ℝ} (hT : 0 < T) (hle : Tc ≤ T)
    (hη : η = tanh (Tc * η / T)) : η = 0 := by
  have hkey := selfConsistent_key hη
  have hr : Tc / T ≤ 1 := (div_le_one hT).mpr hle
  have h4 : η ^ 4 ≤ 0 := by nlinarith [sq_nonneg η]
  have : η ^ 4 = 0 := le_antisymm h4 (by positivity)
  exact pow_eq_zero_iff (by norm_num) |>.mp this

private theorem tanh_eq_exp (x : ℝ) : tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  have he : exp (2 * x) = exp x * exp x := by rw [← exp_add]; ring_nf
  have hpos := exp_pos x
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, he]
  field_simp

private theorem div_one_add_le_tanh {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ tanh x := by
  rw [tanh_eq_exp, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [add_one_le_exp (2 * x)]

private theorem continuous_tanh' : Continuous tanh := by
  have : tanh = fun x => sinh x / cosh x := funext fun x => tanh_eq_sinh_div_cosh x
  rw [this]
  exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'

/-- Below the critical temperature an ordered solution exists: for `0 < T < T_c` there is
`η ∈ (0, 1)` with `η = tanh(T_c η / T)` (intermediate value theorem). -/
theorem braggWilliams_exists_pos_selfConsistent {Tc T : ℝ} (hT : 0 < T) (hlt : T < Tc) :
    ∃ η ∈ Ioo (0 : ℝ) 1, η = tanh (Tc * η / T) := by
  set a := Tc / T with ha_def
  have ha : 1 < a := (one_lt_div hT).mpr hlt
  have ha0 : 0 < a := by linarith
  set ε := (a - 1) / (2 * a) with hε_def
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε_def, div_le_one (by positivity)]; linarith
  set g : ℝ → ℝ := fun x => tanh (a * x) - x with hg
  have hcont : ContinuousOn g (Icc ε 1) :=
    ((continuous_tanh'.comp (continuous_const.mul continuous_id)).sub continuous_id).continuousOn
  have hg1 : g 1 ≤ 0 := by simp only [hg, mul_one]; linarith [tanh_lt_one a]
  have hgε : 0 ≤ g ε := by
    have hax : a * ε = (a - 1) / 2 := by rw [hε_def]; field_simp
    have hlow := div_one_add_le_tanh (x := a * ε) (by positivity)
    simp only [hg]
    rw [hax] at hlow ⊢
    have : (a - 1) / 2 / (1 + (a - 1) / 2) = (a - 1) / (a + 1) := by
      field_simp; ring
    rw [this] at hlow
    have : (a - 1) / (2 * a) ≤ (a - 1) / (a + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    linarith
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hε1 hcont ⟨hg1, hgε⟩
  have hxeq : x = tanh (a * x) := by simp only [hg] at hgx; linarith
  refine ⟨x, ⟨by linarith [hx.1], ?_⟩, ?_⟩
  · rw [hxeq]; exact tanh_lt_one _
  · have hax : Tc * x / T = a * x := by rw [ha_def]; ring
    rw [hax]; exact hxeq

/-- The critical temperature: for `T > 0`, an ordered solution `η > 0` of `η = tanh(T_c η / T)`
exists iff `T < T_c`. -/
theorem braggWilliams_exists_pos_selfConsistent_iff {Tc T : ℝ} (hT : 0 < T) :
    (∃ η, 0 < η ∧ η = tanh (Tc * η / T)) ↔ T < Tc := by
  constructor
  · rintro ⟨η, hpos, hη⟩
    by_contra hge
    have := braggWilliams_selfConsistent_eq_zero hT (not_lt.mp hge) hη
    linarith
  · intro hlt
    obtain ⟨η, hmem, hη⟩ := braggWilliams_exists_pos_selfConsistent hT hlt
    exact ⟨η, hmem.1, hη⟩

/-- Mean-field bound on the long-range order: for `0 < T ≤ T_c`, every solution of
`η = tanh(T_c η / T)` satisfies `η² ≤ 3(T_c − T)/T`. -/
theorem braggWilliams_sq_le {Tc T η : ℝ} (hT : 0 < T) (hle : T ≤ Tc)
    (hη : η = tanh (Tc * η / T)) : η ^ 2 ≤ 3 * (Tc - T) / T := by
  have hkey := selfConsistent_key hη
  have hr : Tc / T - 1 = (Tc - T) / T := by field_simp
  rcases eq_or_ne η 0 with h0 | h0
  · rw [h0, sq, mul_zero]; exact div_nonneg (by linarith) hT.le
  · have hsq : 0 < η ^ 2 := by positivity
    have h4 : η ^ 4 = η ^ 2 * η ^ 2 := by ring
    have : η ^ 2 * η ^ 2 ≤ 3 * (Tc / T - 1) * η ^ 2 := by rw [← h4]; linarith
    have := le_of_mul_le_mul_right this hsq
    rw [hr, ← mul_div_assoc] at this; exact this

/-- Continuous vanishing of long-range order: if `η(T)` solves `η = tanh(T_c η / T)` for every
`T ∈ (0, T_c)`, then `η(T) → 0` as `T → T_c⁻`. -/
theorem tendsto_braggWilliams_orderParameter {Tc : ℝ} (hTc : 0 < Tc) (η : ℝ → ℝ)
    (hη : ∀ T ∈ Ioo (0 : ℝ) Tc, η T = tanh (Tc * η T / T)) :
    Tendsto η (𝓝[<] Tc) (𝓝 0) := by
  have hb : Tendsto (fun T => √(3 * (Tc - T) / T)) (𝓝[<] Tc) (𝓝 0) := by
    have hc : ContinuousAt (fun T => √(3 * (Tc - T) / T)) Tc :=
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div continuousAt_id
        hTc.ne').sqrt
    have := hc.tendsto
    simp only [sub_self, mul_zero, zero_div, Real.sqrt_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (braggWilliams_sq_le hT.1 hT.2.le (hη T hT))

end Coelestis.PhaseTransformations
