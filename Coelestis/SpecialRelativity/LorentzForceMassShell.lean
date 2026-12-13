import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# SR-07 · The Lorentz-force equation of motion preserves the mass shell (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/LorentzForceMassShell.lean`,
under the same names. Four-vectors and the Minkowski product are Physlib's (`Lorentz.Vector 3`,
`Lorentz.Vector.minkowskiProduct`, signature `(+, -, -, -)`), as in SR-06.

Proof sketch:
1. Antisymmetry at `y = x` with the symmetry of `⟪·,·⟫ₘ` gives `⟪A x, x⟫ₘ = -⟪A x, x⟫ₘ`, so it
   is `0`.
2. The Minkowski product is a continuous bilinear map, so by the product rule
   `d/dτ ⟪p, p⟫ₘ = ⟪p, p'⟫ₘ + ⟪p', p⟫ₘ` with `p' = (q/m) F p`; both terms vanish by step 1.
3. A function with zero derivative everywhere on `ℝ` is constant (mean value theorem), so
   `⟪p(τ), p(τ)⟫ₘ = ⟪p(τ₀), p(τ₀)⟫ₘ = m²c²`.
4. For the explicit field tensor, expand both sides of `⟪F x, y⟫ₘ = -⟪x, F y⟫ₘ` in components:
   the `E`-terms and the `B`-terms cancel pairwise (`ring`).

Catalogue id SR-07.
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

private lemma fieldTensor_apply (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) (x : Lorentz.Vector 3)
    (μ : Fin 1 ⊕ Fin 3) : fieldTensor c E B x μ = (fieldTensorMatrix c E B).mulVec x μ := rfl

/-- An antisymmetric `A` is Minkowski-orthogonal to its argument: `⟪A x, x⟫ₘ = 0`. -/
theorem minkowskiProduct_apply_self_eq_zero {A : Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3}
    (hAnti : IsMinkowskiAntisymm A) (x : Lorentz.Vector 3) : ⟪A x, x⟫ₘ = 0 := by
  have h := hAnti x x
  rw [minkowskiProduct_symm x (A x)] at h
  linarith

/-- **The Minkowski square of the momentum is conserved.** If `dp/dτ = (q/m) F(τ) p` with every
`F(τ)` Minkowski-antisymmetric, then `d/dτ ⟪p, p⟫ₘ = 0`. -/
theorem hasDerivAt_minkowskiProduct_self {q m : ℝ}
    {F : ℝ → Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3} {p : ℝ → Lorentz.Vector 3}
    (hAnti : ∀ τ, IsMinkowskiAntisymm (F τ))
    (hEOM : ∀ τ, HasDerivAt p ((q / m) • F τ (p τ)) τ) (τ : ℝ) :
    HasDerivAt (fun s => ⟪p s, p s⟫ₘ) 0 τ := by
  have h := minkowskiProduct.hasDerivAt_of_bilinear (fun _ => hEOM τ) (fun _ => hEOM τ)
  have hz := minkowskiProduct_apply_self_eq_zero (hAnti τ) (p τ)
  have hz' : ⟪p τ, F τ (p τ)⟫ₘ = 0 := by rw [minkowskiProduct_symm]; exact hz
  simpa [map_smul, hz, hz'] using h

/-- **Mass-shell conservation.** If `dp/dτ = (q/m) F(τ) p` with every `F(τ)` Minkowski-antisymmetric
and `⟪p(τ₀), p(τ₀)⟫ₘ = m²c²`, then `⟪p(τ), p(τ)⟫ₘ = m²c²` for every proper time `τ`. -/
theorem lorentzForce_mass_shell {q m c τ₀ : ℝ}
    {F : ℝ → Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3} {p : ℝ → Lorentz.Vector 3}
    (hAnti : ∀ τ, IsMinkowskiAntisymm (F τ))
    (hEOM : ∀ τ, HasDerivAt p ((q / m) • F τ (p τ)) τ)
    (hShell : ⟪p τ₀, p τ₀⟫ₘ = m ^ 2 * c ^ 2) (τ : ℝ) :
    ⟪p τ, p τ⟫ₘ = m ^ 2 * c ^ 2 := by
  have hd := hasDerivAt_minkowskiProduct_self hAnti hEOM
  rw [← hShell]
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) τ τ₀

/-- **The electromagnetic field tensor is Minkowski-antisymmetric**: `⟪F x, y⟫ₘ = -⟪x, F y⟫ₘ`, i.e.
`F_{μν} = -F_{νμ}`. -/
theorem fieldTensor_isMinkowskiAntisymm (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    IsMinkowskiAntisymm (fieldTensor c E B) := by
  intro x y
  simp only [minkowskiProduct_toCoord, fieldTensor_apply, fieldTensorMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
  simp
  ring

/-- **Charged particle in an electromagnetic field.** If `dp/dτ = (q/m) F(E⃗(τ), B⃗(τ)) p`, with the
fields evaluated along the worldline, and `⟪p(τ₀), p(τ₀)⟫ₘ = m²c²`, then `⟪p(τ), p(τ)⟫ₘ = m²c²`
for all `τ`. -/
theorem lorentzForce_mass_shell_fields {q m c τ₀ : ℝ} {E B : ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → Lorentz.Vector 3}
    (hEOM : ∀ τ, HasDerivAt p ((q / m) • fieldTensor c (E τ) (B τ) (p τ)) τ)
    (hShell : ⟪p τ₀, p τ₀⟫ₘ = m ^ 2 * c ^ 2) (τ : ℝ) :
    ⟪p τ, p τ⟫ₘ = m ^ 2 * c ^ 2 :=
  lorentzForce_mass_shell (F := fun s => fieldTensor c (E s) (B s))
    (fun s => fieldTensor_isMinkowskiAntisymm c (E s) (B s)) hEOM hShell τ

end Coelestis.SpecialRelativity
