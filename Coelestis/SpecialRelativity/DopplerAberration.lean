import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import Physlib.Relativity.LorentzGroup.Boosts.Apply

/-!
# SR-04 · Relativistic Doppler shift and aberration of light (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/DopplerAberration.lean`, under
the same names. Four-vectors, the Minkowski product and the boost are Physlib's (`Lorentz.Vector 3`,
`⟪·, ·⟫ₘ` of signature `(+, -, -, -)`, `LorentzGroup.boost 0 β hβ` with factor `LorentzGroup.γ β`).
No boost is defined here, so its invariance of `⟪·, ·⟫ₘ` is Physlib's `minkowskiProduct_invariant`.

Proof sketch:
1. `⟪k, k⟫ₘ = (ω/c)² - (ω/c)² |n̂|² = 0` for `|n̂| = 1`; boosting keeps `k'` null.
2. Physlib's `boost_time_eq` gives `k'⁰ = γ (ω/c - β (ω/c) n̂ₓ)`, so `ω' = c k'⁰ = γ ω (1 - β n̂ₓ)`;
   likewise `k'ₓ = γ (ω/c)(n̂ₓ - β)` and `k'ⱼ = (ω/c) n̂ⱼ` for `j ≠ x`.
3. `|β n̂ₓ| ≤ |β| < 1` and `γ > 0` give `k'⁰ > 0`; a null vector with `k'⁰ ≥ 0` has
   `|k⃗'| = k'⁰`, so `cos θ' = k'ₓ/|k⃗'| = (n̂ₓ - β)/(1 - β n̂ₓ)`.
4. At `n̂ = x̂`, `ω'/ω = γ (1 - β)`, and `γ² (1 - β)² = (1 - β)²/(1 - β²) = (1 - β)/(1 + β)`;
   both sides are positive, so `γ (1 - β) = √((1 - β)/(1 + β))`.

Catalogue id SR-04.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector LorentzGroup

/-- The wave four-vector `k = (ω/c) (1, n̂)` of a plane light wave of angular frequency `ω`
travelling in direction `n̂`, as a Physlib Lorentz vector: time component `ω / c`, space components
`(ω / c) n̂ᵢ`. Nothing here requires `|n̂| = 1`; theorems that need it assume it. -/
noncomputable def waveVector (ω c : ℝ) (n : EuclideanSpace ℝ (Fin 3)) : Lorentz.Vector 3 :=
  fun μ => Sum.elim (fun _ => ω / c) (fun i => ω / c * n i) μ

/-- The time component of the wave four-vector is `ω / c`. -/
theorem waveVector_timeComponent (ω c : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (waveVector ω c n).timeComponent = ω / c := rfl

/-- The spatial part of the wave four-vector is `(ω / c) n̂`. -/
theorem waveVector_spatialPart (ω c : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (waveVector ω c n).spatialPart = (ω / c) • n := by
  ext i; simp [waveVector]

/-- For a unit direction `|n̂| = 1` the wave four-vector is null: `⟪k, k⟫ₘ = 0`. -/
theorem waveVector_null {ω c : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ⟪waveVector ω c n, waveVector ω c n⟫ₘ = 0 := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, waveVector_timeComponent,
    waveVector_spatialPart, real_inner_self_eq_norm_sq, norm_smul, hn, Real.norm_eq_abs, mul_one,
    sq_abs]
  ring

/-- The boosted wave four-vector `k' = Λ_β k` is still null (Physlib's `minkowskiProduct_invariant`,
SR-01.2). -/
theorem boost_waveVector_null {ω c β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hβ : |β| < 1)
    (hn : ‖n‖ = 1) :
    ⟪boost (0 : Fin 3) β hβ • waveVector ω c n,
      boost (0 : Fin 3) β hβ • waveVector ω c n⟫ₘ = 0 := by
  rw [minkowskiProduct_invariant, waveVector_null hn]

/-- **Relativistic Doppler shift.** The frequency `ω' = c k'⁰` measured in the frame moving with
velocity `βc` along `x` is `ω' = γ ω (1 - β cos θ)` with `cos θ = n̂ₓ`. -/
theorem doppler_frequency {ω c β : ℝ} (n : EuclideanSpace ℝ (Fin 3)) (hc : 0 < c)
    (hβ : |β| < 1) :
    c * (boost (0 : Fin 3) β hβ • waveVector ω c n).timeComponent = γ β * ω * (1 - β * n 0) := by
  rw [timeComponent, boost_time_eq]
  simp only [waveVector, Sum.elim_inl, Sum.elim_inr]
  field_simp

/-- The `x` component of the boosted wave vector: `k'ₓ = γ (ω/c) (cos θ - β)`. -/
theorem boost_waveVector_parallel {ω c β : ℝ} (n : EuclideanSpace ℝ (Fin 3)) (hβ : |β| < 1) :
    (boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart 0 = γ β * (ω / c) * (n 0 - β) := by
  rw [spatialPart_apply_eq_toCoord, boost_inr_self_eq]
  simp only [waveVector, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The components of the wave vector transverse to the boost are unchanged: `k'ⱼ = (ω/c) n̂ⱼ` for
`j ≠ x`. -/
theorem boost_waveVector_transverse {ω c β : ℝ} (n : EuclideanSpace ℝ (Fin 3)) (hβ : |β| < 1)
    {j : Fin 3} (hj : j ≠ 0) :
    (boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart j = ω / c * n j := by
  rw [spatialPart_apply_eq_toCoord, boost_inr_other_eq _ _ hj]
  rfl

private lemma γ_pos {β : ℝ} (hβ : |β| < 1) : 0 < γ β := by
  have : 0 < 1 - β ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one β).2 hβ; linarith
  unfold γ; positivity

private lemma one_sub_mul_pos {β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hβ : |β| < 1)
    (hn : ‖n‖ = 1) : 0 < 1 - β * n 0 := by
  have hn0 : |n 0| ≤ 1 := by
    have := PiLp.norm_apply_le n 0; rwa [Real.norm_eq_abs, hn] at this
  have : |β * n 0| < 1 := by
    rw [abs_mul]
    calc |β| * |n 0| ≤ |β| * 1 := mul_le_mul_of_nonneg_left hn0 (abs_nonneg _)
      _ < 1 := by rw [mul_one]; exact hβ
  linarith [le_abs_self (β * n 0)]

/-- For `ω > 0` the boosted frequency is positive: light stays future-directed. -/
theorem doppler_frequency_pos {ω c β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hω : 0 < ω) (hβ : |β| < 1) (hn : ‖n‖ = 1) :
    0 < c * (boost (0 : Fin 3) β hβ • waveVector ω c n).timeComponent := by
  rw [doppler_frequency n hc hβ]
  have := γ_pos hβ
  have := one_sub_mul_pos hβ hn
  positivity

/-- **Aberration of light.** With `cos θ' = k'ₓ / |k⃗'|` the direction cosine of the boosted wave
vector, `cos θ' = (cos θ - β) / (1 - β cos θ)`. -/
theorem aberration {ω c β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hω : 0 < ω)
    (hβ : |β| < 1) (hn : ‖n‖ = 1) :
    (boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart 0 /
        ‖(boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart‖ =
      (n 0 - β) / (1 - β * n 0) := by
  set k' := boost (0 : Fin 3) β hβ • waveVector ω c n with hk'
  have hpos : 0 < k'.timeComponent := by
    have := doppler_frequency_pos hc hω hβ hn
    exact pos_of_mul_pos_right this hc.le
  have hnull := boost_waveVector_null (ω := ω) (c := c) hβ hn
  rw [← hk', minkowskiProduct_eq_timeComponent_spatialPart, real_inner_self_eq_norm_sq,
    sub_eq_zero] at hnull
  have hnorm : ‖k'.spatialPart‖ = k'.timeComponent :=
    ((pow_left_inj₀ hpos.le (norm_nonneg _) two_ne_zero).1 (by rw [← hnull]; ring)).symm
  have ht : k'.timeComponent = γ β * (ω / c) * (1 - β * n 0) := by
    have := doppler_frequency n hc hβ (ω := ω)
    rw [← hk'] at this
    field_simp
    linear_combination this
  rw [hnorm, hk', boost_waveVector_parallel, ← hk', ht]
  have := γ_pos hβ
  have := one_sub_mul_pos hβ hn
  field_simp

/-- **Longitudinal Doppler shift.** For light along the boost direction (`θ = 0`),
`ω'/ω = √((1 - β)/(1 + β))`. -/
theorem doppler_longitudinal {ω c β : ℝ} (hc : 0 < c) (hω : 0 < ω) (hβ : |β| < 1) :
    c * (boost (0 : Fin 3) β hβ • waveVector ω c (EuclideanSpace.single 0 1)).timeComponent / ω =
      √((1 - β) / (1 + β)) := by
  have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
  rw [doppler_frequency _ hc hβ, h0, mul_one]
  have hb := abs_lt.1 hβ
  have hγ := γ_pos hβ
  have h1 : 0 < 1 - β := by linarith
  have hL : γ β * ω * (1 - β) / ω = γ β * (1 - β) := by field_simp
  rw [hL, eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hγ h1),
    eq_div_iff (by linarith)]
  have hsq : γ β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [γ_sq β hβ, one_div, inv_mul_cancel₀ (γ_det_not_zero β hβ)]
  linear_combination (1 - β) * hsq

end Coelestis.SpecialRelativity
