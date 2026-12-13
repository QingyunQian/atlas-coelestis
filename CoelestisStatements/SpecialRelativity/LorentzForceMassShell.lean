import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# SR-07 · The Lorentz-force equation of motion preserves the mass shell (statement)

**Theory.** A point charge `q` of rest mass `m` in an electromagnetic field obeys the covariant
equation of motion `dp^μ/dτ = (q/m) F^μ_ν p^ν`, where `p` is its four-momentum, `τ` its proper time
and `F` the field tensor. Because `F_{μν} = -F_{νμ}`, the force is Minkowski-orthogonal to `p`, so
`d/dτ ⟨p, p⟩ = 2 ⟨p, dp/dτ⟩ = 0`: the Minkowski square of the momentum is constant, and a particle
that starts on the mass shell `⟨p, p⟩ = m²c²` stays on it. Equivalently the Lorentz force changes
the energy only through the work `q E⃗ · v⃗` and never changes the rest mass.

**Setting.** Flat spacetime with three space dimensions; four-vectors are Physlib's
`Lorentz.Vector 3` and `⟪x, y⟫ₘ` is Physlib's Minkowski product, signature `(+, -, -, -)`, as in
SR-06. The field tensor with one index up and one down, `F^μ_ν`, is a linear map
`F : Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3`, and the antisymmetry `F_{μν} = -F_{νμ}` is stated
index-free as `⟪F x, y⟫ₘ = -⟪x, F y⟫ₘ` for all `x, y` (`IsMinkowskiAntisymm`). `F` may depend on
proper time, `F = F(τ)`; this also covers fields evaluated along the worldline, `F(x(τ))`.
The worldline enters only through `p : ℝ → Lorentz.Vector 3`.

**Assumptions** (all explicit hypotheses):
* `hAnti`: every `F(τ)` is Minkowski-antisymmetric;
* `hEOM`: `p` is differentiable in `τ` with `dp/dτ = (q/m) F(τ) p(τ)` at every `τ`;
* `hShell`: `⟪p(τ₀), p(τ₀)⟫ₘ = m²c²` at one proper time `τ₀`.
No sign or size of `q`, `m` or `c` is assumed in the algebraic result (it holds for any real
factor `q/m`). Its massive-particle interpretation requires `m > 0` and `c > 0`; Lean's
totalized division at `m = 0` or `c = 0` is not that physical model.

**Field tensor.** `fieldTensorMatrix c E B` is the explicit `4 × 4` matrix `F^μ_ν` built from the
electric field `E⃗` and magnetic field `B⃗` (SI units, `x⁰ = ct`): `F^0_i = F^i_0 =
E_i / c` and `F^i_j = ε_{ijk} B_k`, so that `(F p)⁰ = E⃗ · p⃗ / c` and
`(F p)⃗ = p⁰ E⃗ / c + p⃗ × B⃗`.
For the physical units and work interpretation below, `c > 0` is understood; the algebraic
antisymmetry statement itself does not require it.
With `p = (γ m c, γ m v⃗)` this is `dp⃗/dτ = γ q (E⃗ + v⃗ × B⃗)` and `d(E/c)/dτ = γ q E⃗ · v⃗ / c`.
`fieldTensor_isMinkowskiAntisymm` proves the antisymmetry for any fixed `E⃗`, `B⃗`, and
`lorentzForce_mass_shell_fields` applies the conservation law to fields that vary along the
worldline.

**Not covered here.** Existence or uniqueness of solutions of the equation of motion; the relation
between `p` and the worldline `dx/dτ = p/m` and the dependence of the fields on position; the
derivation of `F` from a four-potential and Maxwell's equations; radiation reaction
(Abraham–Lorentz–Dirac force); spin (Bargmann–Michel–Telegdi equation); curved spacetime.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/LorentzForceMassShell.lean` under the same names,
and `lake comparator` checks that they prove exactly these statements. Catalogue id SR-07.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

/-- A linear map `A` on four-vectors is **antisymmetric with respect to the Minkowski metric** if
`⟪A x, y⟫ₘ = -⟪x, A y⟫ₘ` for all `x, y`. For the mixed tensor `A^μ_ν` this is the index-free form
of `A_{μν} = -A_{νμ}` with the index lowered by `η = diag(1, -1, -1, -1)`. -/
def IsMinkowskiAntisymm (A : Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3) : Prop :=
  ∀ x y : Lorentz.Vector 3, ⟪A x, y⟫ₘ = -⟪x, A y⟫ₘ

/-- The electromagnetic field tensor `F^μ_ν` of an electric field `E⃗` and a magnetic field `B⃗`, as
an explicit `4 × 4` matrix in block form (rows `μ`, columns `ν`, time index `Sum.inl 0` first):
```
        ⎛  0     E₁/c   E₂/c   E₃/c ⎞
F^μ_ν = ⎜ E₁/c    0      B₃    -B₂  ⎟
        ⎜ E₂/c   -B₃     0      B₁  ⎟
        ⎝ E₃/c    B₂    -B₁     0   ⎠
```
(components of `E⃗`, `B⃗` written `E₁, E₂, E₃` here and indexed `0, 1, 2` in Lean). With
`x = (x⁰, x⃗)` it gives `(F x)⁰ = E⃗ · x⃗ / c` and `(F x)⃗ = x⁰ E⃗ / c + x⃗ × B⃗`. -/
noncomputable def fieldTensorMatrix (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ j => E j / c) (Matrix.of fun i _ => E i / c)
    !![0, B 2, -B 1; -B 2, 0, B 0; B 1, -B 0, 0]

/-- The field tensor `F^μ_ν` acting on four-vectors by matrix multiplication,
`(F x)^μ = F^μ_ν x^ν`. -/
noncomputable def fieldTensor (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3 :=
  Matrix.mulVecLin (fieldTensorMatrix c E B)

/-- An antisymmetric `A` is Minkowski-orthogonal to its argument: `⟪A x, x⟫ₘ = 0`. -/
theorem minkowskiProduct_apply_self_eq_zero {A : Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3}
    (hAnti : IsMinkowskiAntisymm A) (x : Lorentz.Vector 3) : ⟪A x, x⟫ₘ = 0 := by
  sorry

/-- **The Minkowski square of the momentum is conserved.** If `dp/dτ = (q/m) F(τ) p` with every
`F(τ)` Minkowski-antisymmetric, then `d/dτ ⟪p, p⟫ₘ = 0`. -/
theorem hasDerivAt_minkowskiProduct_self {q m : ℝ}
    {F : ℝ → Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3} {p : ℝ → Lorentz.Vector 3}
    (hAnti : ∀ τ, IsMinkowskiAntisymm (F τ))
    (hEOM : ∀ τ, HasDerivAt p ((q / m) • F τ (p τ)) τ) (τ : ℝ) :
    HasDerivAt (fun s => ⟪p s, p s⟫ₘ) 0 τ := by
  sorry

/-- **Mass-shell conservation.** If `dp/dτ = (q/m) F(τ) p` with every `F(τ)` Minkowski-antisymmetric
and `⟪p(τ₀), p(τ₀)⟫ₘ = m²c²`, then `⟪p(τ), p(τ)⟫ₘ = m²c²` for every proper time `τ`. -/
theorem lorentzForce_mass_shell {q m c τ₀ : ℝ}
    {F : ℝ → Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3} {p : ℝ → Lorentz.Vector 3}
    (hAnti : ∀ τ, IsMinkowskiAntisymm (F τ))
    (hEOM : ∀ τ, HasDerivAt p ((q / m) • F τ (p τ)) τ)
    (hShell : ⟪p τ₀, p τ₀⟫ₘ = m ^ 2 * c ^ 2) (τ : ℝ) :
    ⟪p τ, p τ⟫ₘ = m ^ 2 * c ^ 2 := by
  sorry

/-- **The electromagnetic field tensor is Minkowski-antisymmetric**: `⟪F x, y⟫ₘ = -⟪x, F y⟫ₘ`, i.e.
`F_{μν} = -F_{νμ}`. -/
theorem fieldTensor_isMinkowskiAntisymm (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    IsMinkowskiAntisymm (fieldTensor c E B) := by
  sorry

/-- **Charged particle in an electromagnetic field.** If `dp/dτ = (q/m) F(E⃗(τ), B⃗(τ)) p`, with the
fields evaluated along the worldline, and `⟪p(τ₀), p(τ₀)⟫ₘ = m²c²`, then `⟪p(τ), p(τ)⟫ₘ = m²c²`
for all `τ`. -/
theorem lorentzForce_mass_shell_fields {q m c τ₀ : ℝ} {E B : ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → Lorentz.Vector 3}
    (hEOM : ∀ τ, HasDerivAt p ((q / m) • fieldTensor c (E τ) (B τ) (p τ)) τ)
    (hShell : ⟪p τ₀, p τ₀⟫ₘ = m ^ 2 * c ^ 2) (τ : ℝ) :
    ⟪p τ, p τ⟫ₘ = m ^ 2 * c ^ 2 := by
  sorry

end Coelestis.SpecialRelativity
