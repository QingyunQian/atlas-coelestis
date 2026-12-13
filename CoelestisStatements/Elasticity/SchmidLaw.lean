import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-07 · Schmid law (statement)

**Theory.** A single crystal under uniaxial stress `σ` along the unit loading axis `t` carries the
stress tensor `σ t tᵀ`. On a slip system with unit slip-plane normal `n` and unit slip direction
`s` lying in the slip plane (`s·n = 0`), the resolved shear stress is
`τ = sᵀ (σ t tᵀ) n = σ (t·s)(t·n) = σ cos λ cos φ`, where `φ` is the angle between the loading
axis and the plane normal and `λ` the angle between the loading axis and the slip direction.
The Schmid factor `m = |cos φ cos λ|` is at most `1/2`, with equality exactly when `t` lies in the
plane of `s` and `n` at `45°` to both. Schmid's law: slip starts when `|τ|` reaches the critical
resolved shear stress `τ_c`, i.e. at the yield stress `σ_y = τ_c / m ≥ 2 τ_c`.

**Setting.** Finite-dimensional: Cartesian vectors `Fin 3 → ℝ` with the dot product `⬝ᵥ`, the
stress tensor a real `3 × 3` matrix. "Unit" and "orthogonal" are explicit hypotheses
`v ⬝ᵥ v = 1` and `s ⬝ᵥ n = 0`; the cosines are dot products of unit vectors. The yield law needs
a nonzero Schmid factor (for `m = 0` the slip system is never activated).

**Not covered here.** Several slip systems (choosing the most favourably oriented one, multiple
slip, Taylor/Sachs polycrystal factors), non-uniaxial stress states (the tensor identity for a
general `T` is just the definition of `τ`), lattice rotation during slip, work hardening and the
temperature or rate dependence of `τ_c`, and non-Schmid effects (e.g. in bcc metals).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/SchmidLaw.lean` under the same names.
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
  sorry

/-- **Bessel inequality for the slip system.** For an orthonormal pair `s`, `n`,
`(t·s)² + (t·n)² ≤ t·t`; for a unit loading axis, `cos² λ + cos² φ ≤ 1`. -/
theorem sq_add_sq_le_of_orthonormal (t s n : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) (hn : n ⬝ᵥ n = 1)
    (hsn : s ⬝ᵥ n = 0) : (t ⬝ᵥ s) ^ 2 + (t ⬝ᵥ n) ^ 2 ≤ t ⬝ᵥ t := by
  sorry

/-- **Schmid factor bound.** For a unit loading axis `t`, a unit slip-plane normal `n` and a unit
slip direction `s` lying in the slip plane (`s·n = 0`), `|cos φ cos λ| = |(t·s)(t·n)| ≤ 1/2`. -/
theorem schmidFactor_le_half (t s n : Fin 3 → ℝ) (ht : t ⬝ᵥ t = 1) (hs : s ⬝ᵥ s = 1)
    (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) : schmidFactor t s n ≤ 1 / 2 := by
  sorry

/-- **Equality case of the Schmid bound.** Under the hypotheses of `schmidFactor_le_half`, the
Schmid factor equals `1/2` exactly when the loading axis lies in the plane spanned by the slip
direction and the plane normal at `45°` to both: `t = a s + b n` with `a² = b² = 1/2`. -/
theorem schmidFactor_eq_half_iff (t s n : Fin 3 → ℝ) (ht : t ⬝ᵥ t = 1) (hs : s ⬝ᵥ s = 1)
    (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) :
    schmidFactor t s n = 1 / 2 ↔
      ∃ a b : ℝ, a ^ 2 = 1 / 2 ∧ b ^ 2 = 1 / 2 ∧ t = a • s + b • n := by
  sorry

/-- **The bound `1/2` is attained.** For every orthonormal slip system, the loading axis
`t = (s + n)/√2` is a unit vector with Schmid factor exactly `1/2` (`φ = λ = 45°`). -/
theorem exists_schmidFactor_eq_half (s n : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) (hn : n ⬝ᵥ n = 1)
    (hsn : s ⬝ᵥ n = 0) : ∃ t : Fin 3 → ℝ, t ⬝ᵥ t = 1 ∧ schmidFactor t s n = 1 / 2 := by
  sorry

/-- `|τ| = |σ| m`: the magnitude of the resolved shear stress of a uniaxial load is the stress
magnitude times the Schmid factor. -/
theorem abs_resolvedShearStress_uniaxialStress (σ : ℝ) (t s n : Fin 3 → ℝ) :
    |resolvedShearStress (uniaxialStress σ t) s n| = |σ| * schmidFactor t s n := by
  sorry

/-- **Schmid critical-resolved-shear-stress law.** With a nonzero Schmid factor `m`, the slip
system is activated (`|τ| ≥ τ_c`) exactly when the applied stress magnitude reaches the yield
stress `σ_y = τ_c / m`. -/
theorem le_abs_resolvedShearStress_iff (σ τc : ℝ) (t s n : Fin 3 → ℝ)
    (hm : 0 < schmidFactor t s n) :
    τc ≤ |resolvedShearStress (uniaxialStress σ t) s n| ↔ yieldStress τc t s n ≤ |σ| := by
  sorry

/-- **Single-crystal yield stress is at least twice the critical resolved shear stress.**
For unit `t`, `n`, `s` with `s·n = 0`, nonzero Schmid factor and `τ_c ≥ 0`, `σ_y = τ_c/m ≥ 2 τ_c`. -/
theorem two_mul_le_yieldStress (τc : ℝ) (t s n : Fin 3 → ℝ) (ht : t ⬝ᵥ t = 1)
    (hs : s ⬝ᵥ s = 1) (hn : n ⬝ᵥ n = 1) (hsn : s ⬝ᵥ n = 0) (hm : 0 < schmidFactor t s n)
    (hτc : 0 ≤ τc) : 2 * τc ≤ yieldStress τc t s n := by
  sorry

end Coelestis.Elasticity
