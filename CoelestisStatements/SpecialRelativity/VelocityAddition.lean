import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.LinearAlgebra.Matrix.Notation
import Physlib.Relativity.LorentzGroup.Boosts.Basic

/-!
# SR-02 · Relativistic velocity addition and additivity of rapidity (statement)

**Theory.** Two boosts along the same axis compose to a boost along that axis. If a frame moves with
velocity `β₂` relative to a second frame, which itself moves with `β₁` relative to a third (velocities
in units of the speed of light, `β = v / c`), the first frame moves relative to the third with
`β₁ ⊕ β₂ = (β₁ + β₂) / (1 + β₁β₂)` (Einstein 1905), not `β₁ + β₂`. In terms of the rapidity
`η = artanh β` (so `β = tanh η`) this is the `tanh` addition formula, and rapidities simply add.
Consequences: composing speeds below `c` never gives `c` or more; composing `c` with any speed gives
`c` again; and the speeds below `c` with `⊕` form an abelian group, isomorphic to `(ℝ, +)` via `tanh`.

**Setting.** Finite-dimensional, collinear motion. The boost matrix in 1+1 dimensions (time, then
the boost axis) is `Λ(β) = [[γ, -γβ], [-γβ, γ]]` with Physlib's Lorentz factor
`LorentzGroup.γ β = 1 / √(1 - β²)`; it is the time/axis block of Physlib's
`LorentzGroup.boost i β` (SR-02.12), and the composition law is also stated directly for those Physlib boosts in
`LorentzGroup d` (any number `d` of spatial dimensions, same axis `i`). Speeds satisfy `|β| < 1`;
light speed is `β = ±1`, which the velocity-addition formula accepts but a boost matrix does not
(`γ` is infinite there).

**Not covered here.** Non-collinear velocity addition (boosts along different axes), whose
composition is a boost times a rotation (Thomas–Wigner rotation, SR-11) and is not commutative;
the transformation of a particle's velocity (rather than of frames) under a general boost;
derivation of the formula from the light postulate (Einstein's own argument) — here it is a
consequence of the boost matrices.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/VelocityAddition.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-02 (propositions
SR-02.1 … SR-02.12).
-/

namespace Coelestis.SpecialRelativity

open Matrix LorentzGroup

/-- Relativistic (collinear) velocity addition, in units of `c`:
`β₁ ⊕ β₂ = (β₁ + β₂) / (1 + β₁ β₂)`. -/
noncomputable def velAdd (β₁ β₂ : ℝ) : ℝ := (β₁ + β₂) / (1 + β₁ * β₂)

/-- The boost matrix in 1+1 dimensions (time, then the boost axis), with Physlib's Lorentz factor
`LorentzGroup.γ β = 1 / √(1 - β²)` and Physlib's sign convention:
`Λ(β) = [[γ, -γβ], [-γβ, γ]]`. -/
noncomputable def boostMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ β, -γ β * β; -γ β * β, γ β]

/-- The boost matrix written with the rapidity `η`: `[[cosh η, -sinh η], [-sinh η, cosh η]]`. -/
noncomputable def rapidityBoost (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, -Real.sinh η; -Real.sinh η, Real.cosh η]

/-- **SR-02.1 · `tanh` addition formula.** `tanh (a + b) = tanh a ⊕ tanh b`. -/
theorem tanh_add_eq_velAdd (a b : ℝ) :
    Real.tanh (a + b) = velAdd (Real.tanh a) (Real.tanh b) := by
  sorry

/-- **SR-02.2 · The speed of light is not exceeded.** If `|β₁| < 1` and `|β₂| < 1`, then
`|β₁ ⊕ β₂| < 1`. -/
theorem abs_velAdd_lt_one {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    |velAdd β₁ β₂| < 1 := by
  sorry

/-- **SR-02.3 · Rapidities add.** With rapidity `η = artanh β`,
`artanh (β₁ ⊕ β₂) = artanh β₁ + artanh β₂` for `|β₁|, |β₂| < 1`. -/
theorem artanh_velAdd {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    Real.artanh (velAdd β₁ β₂) = Real.artanh β₁ + Real.artanh β₂ := by
  sorry

/-- **SR-02.4 · The boost in rapidity form.** `Λ(tanh η) = [[cosh η, -sinh η], [-sinh η, cosh η]]`. -/
theorem boostMatrix_tanh (η : ℝ) : boostMatrix (Real.tanh η) = rapidityBoost η := by
  sorry

/-- **SR-02.5 · Rapidity boosts compose additively.** `Λ_η₁ Λ_η₂ = Λ_(η₁ + η₂)`. -/
theorem rapidityBoost_mul (η₁ η₂ : ℝ) :
    rapidityBoost η₁ * rapidityBoost η₂ = rapidityBoost (η₁ + η₂) := by
  sorry

/-- **SR-02.6 · Composition of collinear boosts (1+1 dimensions).** For `|β₁|, |β₂| < 1`,
`Λ(β₁) Λ(β₂) = Λ(β₁ ⊕ β₂)`. -/
theorem boostMatrix_mul {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    boostMatrix β₁ * boostMatrix β₂ = boostMatrix (velAdd β₁ β₂) := by
  sorry

/-- **SR-02.7 · Composition of collinear boosts in Physlib's Lorentz group.** For Physlib's boosts
`LorentzGroup.boost i β` along the same spatial axis `i` (any number `d` of spatial dimensions),
`boost i β₁ * boost i β₂ = boost i (β₁ ⊕ β₂)`. -/
theorem boost_mul_boost {d : ℕ} (i : Fin d) {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (h : |velAdd β₁ β₂| < 1) :
    boost i β₁ h₁ * boost i β₂ h₂ = boost i (velAdd β₁ β₂) h := by
  sorry

/-- **SR-02.8 · The speed of light is invariant.** Composing light speed `1` with any velocity
`β ≠ -1` gives light speed: `1 ⊕ β = 1` and `β ⊕ 1 = 1`. -/
theorem velAdd_one {β : ℝ} (hβ : β ≠ -1) : velAdd 1 β = 1 ∧ velAdd β 1 = 1 := by
  sorry

/-- **SR-02.9 · Velocity addition is commutative.** -/
theorem velAdd_comm (β₁ β₂ : ℝ) : velAdd β₁ β₂ = velAdd β₂ β₁ := by
  sorry

/-- **SR-02.10 · Group laws of velocity addition.** For speeds below `c`, `⊕` is associative, `0`
(rest) is its identity and `-β` is the inverse of `β`; with closure (SR-02.2) and commutativity
(SR-02.9), `({β | |β| < 1}, ⊕)` is an abelian group. -/
theorem velAdd_group_laws {β₁ β₂ β₃ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) (h₃ : |β₃| < 1) :
    velAdd (velAdd β₁ β₂) β₃ = velAdd β₁ (velAdd β₂ β₃) ∧
    velAdd 0 β₁ = β₁ ∧ velAdd (-β₁) β₁ = 0 := by
  sorry

/-- **SR-02.11 · `tanh` is a group isomorphism `(ℝ, +) ≅ ({β | |β| < 1}, ⊕)`.** `tanh` maps the
rapidity line bijectively onto the speeds below `c` and turns addition of rapidities into
relativistic velocity addition. -/
theorem tanh_isomorphism :
    Set.BijOn Real.tanh Set.univ {β : ℝ | |β| < 1} ∧
    ∀ a b : ℝ, Real.tanh (a + b) = velAdd (Real.tanh a) (Real.tanh b) := by
  sorry

/-- **SR-02.12 · The 1+1 boost matrix is the time/axis block of Physlib's boost.** Restricting
Physlib's `LorentzGroup.boost i β` to the time coordinate and the boost axis `i` gives `Λ(β)`. -/
theorem boost_submatrix_eq_boostMatrix {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    (boost i β hβ).1.submatrix ![Sum.inl 0, Sum.inr i] ![Sum.inl 0, Sum.inr i] = boostMatrix β := by
  sorry

end Coelestis.SpecialRelativity
