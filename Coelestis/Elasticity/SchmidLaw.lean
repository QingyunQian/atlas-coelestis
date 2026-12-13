import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-07 · Schmid law (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/SchmidLaw.lean`, under the same
names. Catalogue id EA-07.

**Proof sketch.** The resolved shear stress `sᵀ (σ t tᵀ) n` expands to `σ (t·s)(t·n)`.
For orthonormal `s`, `n`, the residual `w = t − (t·s) s − (t·n) n` satisfies
`0 ≤ w·w = t·t − (t·s)² − (t·n)²` (Bessel), so `(t·s)² + (t·n)² ≤ 1` for a unit `t`; then
`2 |ab| ≤ a² + b² ≤ 1` (AM–GM) gives the Schmid factor bound `1/2`. Equality forces
`a² + b² = 1` and `|a| = |b|`, hence `a² = b² = 1/2` and `w·w = 0`, so `w = 0`.
The yield law is the bound rewritten with `σ_y = τ_c / m`.
-/

namespace Coelestis.Elasticity

open Matrix

/-- Uniaxial stress of magnitude `σ` along the direction `t`: the stress tensor `σ t tᵀ`
(Cartesian `3 × 3` matrix; `σ > 0` tension, `σ < 0` compression). -/
def uniaxialStress (σ : ℝ) (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := σ • vecMulVec t t

/-- Resolved shear stress `τ = sᵀ T n` of the stress tensor `T` on the slip system with slip-plane
normal `n` and slip direction `s`: the `s`-component of the traction `T n` on the slip plane. -/
def resolvedShearStress (T : Matrix (Fin 3) (Fin 3) ℝ) (s n : Fin 3 → ℝ) : ℝ := s ⬝ᵥ (T *ᵥ n)

/-- Schmid factor `m = |cos φ cos λ| = |(t·n)(t·s)|` of the loading axis `t` and the slip system
`(n, s)`; `φ` is the angle between `t` and the plane normal `n`, `λ` the angle between `t` and the
slip direction `s` (all unit vectors). -/
def schmidFactor (t s n : Fin 3 → ℝ) : ℝ := |(t ⬝ᵥ s) * (t ⬝ᵥ n)|

/-- Schmid yield stress `σ_y = τ_c / m`: the uniaxial stress magnitude at which the resolved shear
stress on the slip system reaches the critical resolved shear stress `τ_c`. -/
noncomputable def yieldStress (τc : ℝ) (t s n : Fin 3 → ℝ) : ℝ := τc / schmidFactor t s n

/-- **Resolved shear stress of a uniaxial load.** `sᵀ (σ t tᵀ) n = σ (t·s)(t·n)`,
i.e. `τ = σ cos λ cos φ` for unit vectors. No hypotheses are needed for the tensor identity. -/
theorem resolvedShearStress_uniaxialStress (σ : ℝ) (t s n : Fin 3 → ℝ) :
    resolvedShearStress (uniaxialStress σ t) s n = σ * (t ⬝ᵥ s) * (t ⬝ᵥ n) := by
  simp only [resolvedShearStress, uniaxialStress, dotProduct, mulVec, vecMulVec, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- `v·v ≥ 0` for a real vector. -/
private theorem dotProduct_self_nonneg' (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- **Bessel inequality for the slip system.** For an orthonormal pair `s`, `n`,
`(t·s)² + (t·n)² ≤ t·t`; for a unit loading axis, `cos² λ + cos² φ ≤ 1`. -/
theorem sq_add_sq_le_of_orthonormal (t s n : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) (hn : n ⬝ᵥ n = 1)
    (hsn : s ⬝ᵥ n = 0) : (t ⬝ᵥ s) ^ 2 + (t ⬝ᵥ n) ^ 2 ≤ t ⬝ᵥ t := by
  set a := t ⬝ᵥ s
  set b := t ⬝ᵥ n
  have hns : n ⬝ᵥ s = 0 := by rw [dotProduct_comm]; exact hsn
  have key : (t - a • s - b • n) ⬝ᵥ (t - a • s - b • n) = t ⬝ᵥ t - a ^ 2 - b ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hs, hn, hsn, hns]
    rw [dotProduct_comm s t, dotProduct_comm n t]
    ring
  have h0 := dotProduct_self_nonneg' (t - a • s - b • n)
  linarith

/-- **Schmid factor bound.** For a unit loading axis `t`, a unit slip-plane normal `n` and a unit
slip direction `s` lying in the slip plane (`s·n = 0`), `|cos φ cos λ| = |(t·s)(t·n)| ≤ 1/2`. -/
theorem schmidFactor_le_half (t s n : Fin 3 → ℝ) (ht : t ⬝ᵥ t = 1) (hs : s ⬝ᵥ s = 1)
    (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) : schmidFactor t s n ≤ 1 / 2 := by
  have hB := sq_add_sq_le_of_orthonormal t s n hs hn hsn
  unfold schmidFactor
  rw [abs_mul]
  nlinarith [sq_abs (t ⬝ᵥ s), sq_abs (t ⬝ᵥ n), sq_nonneg (|t ⬝ᵥ s| - |t ⬝ᵥ n|)]

/-- **Equality case of the Schmid bound.** Under the hypotheses of `schmidFactor_le_half`, the
Schmid factor equals `1/2` exactly when the loading axis lies in the plane spanned by the slip
direction and the plane normal at `45°` to both: `t = a s + b n` with `a² = b² = 1/2`. -/
theorem schmidFactor_eq_half_iff (t s n : Fin 3 → ℝ) (ht : t ⬝ᵥ t = 1) (hs : s ⬝ᵥ s = 1)
    (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) :
    schmidFactor t s n = 1 / 2 ↔
      ∃ a b : ℝ, a ^ 2 = 1 / 2 ∧ b ^ 2 = 1 / 2 ∧ t = a • s + b • n := by
  have hns : n ⬝ᵥ s = 0 := by rw [dotProduct_comm]; exact hsn
  unfold schmidFactor
  constructor
  · intro hEq
    set a := t ⬝ᵥ s with ha
    set b := t ⬝ᵥ n with hb
    have hB : a ^ 2 + b ^ 2 ≤ 1 := ht ▸ sq_add_sq_le_of_orthonormal t s n hs hn hsn
    rw [abs_mul] at hEq
    have hA := sq_abs a
    have hB' := sq_abs b
    have hA0 := abs_nonneg a
    have hB0 := abs_nonneg b
    have hsq : (|a| - |b|) ^ 2 = 0 := by nlinarith [sq_nonneg (|a| - |b|)]
    have habs : |a| = |b| := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp hsq]
    have ha2 : a ^ 2 = 1 / 2 := by
      have : |a| * |a| = 1 / 2 := by rw [← habs] at hEq; exact hEq
      nlinarith
    have hb2 : b ^ 2 = 1 / 2 := by
      have : |b| * |b| = 1 / 2 := by rw [habs] at hEq; exact hEq
      nlinarith
    refine ⟨a, b, ha2, hb2, ?_⟩
    have key : (t - a • s - b • n) ⬝ᵥ (t - a • s - b • n) = t ⬝ᵥ t - a ^ 2 - b ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hs, hn, hsn, hns]
      rw [dotProduct_comm s t, dotProduct_comm n t]
      ring
    have hw : (t - a • s - b • n) ⬝ᵥ (t - a • s - b • n) = 0 := by rw [key, ht, ha2, hb2]; norm_num
    have := dotProduct_self_eq_zero.mp hw
    rw [sub_sub, sub_eq_zero] at this
    exact this
  · rintro ⟨a, b, ha2, hb2, rfl⟩
    have h1 : (a • s + b • n) ⬝ᵥ s = a := by
      simp [add_dotProduct, smul_dotProduct, hs, hns]
    have h2 : (a • s + b • n) ⬝ᵥ n = b := by
      simp [add_dotProduct, smul_dotProduct, hn, hsn]
    rw [h1, h2, abs_mul]
    have hA := sq_abs a
    have hB := sq_abs b
    have hA0 := abs_nonneg a
    have hB0 := abs_nonneg b
    have : (|a| * |b|) ^ 2 = (1 / 2) ^ 2 := by rw [mul_pow, hA, hB, ha2, hb2]; norm_num
    nlinarith [mul_nonneg hA0 hB0]

/-- **The bound `1/2` is attained.** For every orthonormal slip system, the loading axis
`t = (s + n)/√2` is a unit vector with Schmid factor exactly `1/2` (`φ = λ = 45°`). -/
theorem exists_schmidFactor_eq_half (s n : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) (hn : n ⬝ᵥ n = 1)
    (hsn : s ⬝ᵥ n = 0) : ∃ t : Fin 3 → ℝ, t ⬝ᵥ t = 1 ∧ schmidFactor t s n = 1 / 2 := by
  have hns : n ⬝ᵥ s = 0 := by rw [dotProduct_comm]; exact hsn
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := by positivity
  set c := 1 / Real.sqrt 2 with hc
  have hc2 : c ^ 2 = 1 / 2 := by rw [hc, div_pow, hr]; norm_num
  have htt : (c • s + c • n) ⬝ᵥ (c • s + c • n) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hs, hn, hsn, hns]
    nlinarith [hc2]
  refine ⟨c • s + c • n, htt, ?_⟩
  exact (schmidFactor_eq_half_iff _ s n htt hs hn hsn).mpr ⟨c, c, hc2, hc2, rfl⟩

/-- `|τ| = |σ| m`: the magnitude of the resolved shear stress of a uniaxial load is the stress
magnitude times the Schmid factor. -/
theorem abs_resolvedShearStress_uniaxialStress (σ : ℝ) (t s n : Fin 3 → ℝ) :
    |resolvedShearStress (uniaxialStress σ t) s n| = |σ| * schmidFactor t s n := by
  rw [resolvedShearStress_uniaxialStress, schmidFactor, mul_assoc, abs_mul]

/-- **Schmid critical-resolved-shear-stress law.** With a nonzero Schmid factor `m`, the slip
system is activated (`|τ| ≥ τ_c`) exactly when the applied stress magnitude reaches the yield
stress `σ_y = τ_c / m`. -/
theorem le_abs_resolvedShearStress_iff (σ τc : ℝ) (t s n : Fin 3 → ℝ)
    (hm : 0 < schmidFactor t s n) :
    τc ≤ |resolvedShearStress (uniaxialStress σ t) s n| ↔ yieldStress τc t s n ≤ |σ| := by
  rw [abs_resolvedShearStress_uniaxialStress, yieldStress, div_le_iff₀ hm]

/-- **Single-crystal yield stress is at least twice the critical resolved shear stress.**
For unit `t`, `n`, `s` with `s·n = 0`, nonzero Schmid factor and `τ_c ≥ 0`, `σ_y = τ_c/m ≥ 2 τ_c`. -/
theorem two_mul_le_yieldStress (τc : ℝ) (t s n : Fin 3 → ℝ) (ht : t ⬝ᵥ t = 1)
    (hs : s ⬝ᵥ s = 1) (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) (hm : 0 < schmidFactor t s n)
    (hτc : 0 ≤ τc) : 2 * τc ≤ yieldStress τc t s n := by
  have hle := schmidFactor_le_half t s n ht hs hn hsn
  rw [yieldStress, le_div_iff₀ hm]
  nlinarith

end Coelestis.Elasticity
