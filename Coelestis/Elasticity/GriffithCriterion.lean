import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# EA-06 · Griffith criterion (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/GriffithCriterion.lean`, under the same
names. Catalogue id EA-06.

**Theory.** Griffith (1921): a crack grows when the elastic energy it releases exceeds the
surface energy of the new faces. For a through-crack of length `2a` in an infinite plate of unit
thickness under remote tension `σ` normal to the crack, the energy (relative to the uncracked
plate) is `U(a) = 4 γ a − π σ² a² / E`. It has a unique maximum at `a_c = 2 γ E / (π σ²)`;
growth is favourable (`dU/da < 0`) exactly when the energy release rate per tip
`G = π σ² a / E` exceeds `2 γ`, equivalently `σ > σ_f = √(2 E γ / (π a))` or `a > a_c`.
Plane strain: replace `E` by `E' = E / (1 − ν²)`.

**Setting and assumptions (assumption-based).** Real calculus on the energy function only.
The elastic energy release `π σ² a² / E` is an **assumption** taken from the Inglis/Griffith
solution of the elliptical-hole problem; the Inglis stress field and the energy integral are not
formalized. Linear elastic, ideally brittle, isotropic plate; `γ` is the reversible surface
energy; positivity of `E`, `σ` (tension) and `a` is an explicit hypothesis where needed.

**Not covered.** The derivation of `π σ² a² / E` from 2D elasticity; finite plates and geometry
factors; Irwin's stress-intensity form `G = K² / E'` (EA-15); plastic dissipation (Orowan–Irwin
modification), R-curves, dynamics and kinetics of crack propagation, mixed-mode loading.

**Proof sketch.** The derivative follows from the sum, constant-multiple and power rules. Completing
the square gives `U(a_c) − U(a) = (π σ² / E)(a − a_c)²`, from which monotonicity on either side of
`a_c`, the maximum and its uniqueness follow. The criteria are `dU/da = 2 (2γ − G)` and elementary
manipulation of inequalities (clearing positive denominators, `√x < σ ⇔ x < σ²` for `σ > 0`).
-/

namespace Coelestis.Elasticity

open Real

/-- **Griffith energy** of a straight through-crack of length `2a` in an infinite plate of unit
thickness under remote tension `σ` perpendicular to the crack (Griffith 1921, plane stress):
`U(a) = 4 γ a − π σ² a² / E`. The first term is the surface energy of the two new crack faces
(`2 × 2a × γ`); the second is the elastic strain energy released by opening the crack, taken from
the Inglis stress field as an *input* (not derived here). Energies are measured from the
uncracked plate. `γ` is the surface energy per unit area and `E` Young's modulus (plane stress;
use `planeStrainModulus` for plane strain). -/
noncomputable def griffithEnergy (γ E σ a : ℝ) : ℝ := 4 * γ * a - π * σ ^ 2 * a ^ 2 / E

/-- **Energy release rate** `G = π σ² a / E` per crack tip: the elastic energy released per unit
area of new crack (per tip), i.e. the derivative of the released energy `π σ² a² / E` with
respect to the crack length `2a`. -/
noncomputable def energyReleaseRate (E σ a : ℝ) : ℝ := π * σ ^ 2 * a / E

/-- **Griffith critical half-length** `a_c = 2 γ E / (π σ²)`: the crack half-length at which the
Griffith energy is maximal, for a given stress `σ`. -/
noncomputable def criticalHalfLength (γ E σ : ℝ) : ℝ := 2 * γ * E / (π * σ ^ 2)

/-- **Griffith fracture stress** `σ_f = √(2 E γ / (π a))` of a crack of half-length `a`. -/
noncomputable def fractureStress (γ E a : ℝ) : ℝ := √(2 * E * γ / (π * a))

/-- **Plane-strain modulus** `E' = E / (1 − ν²)` (`ν` Poisson's ratio), which replaces `E` in the
Griffith energy for a thick plate in plane strain. -/
noncomputable def planeStrainModulus (E ν : ℝ) : ℝ := E / (1 - ν ^ 2)

/-- **Derivative of the Griffith energy.** `dU/da = 4 γ − 2 π σ² a / E`. -/
theorem hasDerivAt_griffithEnergy (γ E σ a : ℝ) :
    HasDerivAt (griffithEnergy γ E σ) (4 * γ - 2 * π * σ ^ 2 * a / E) a := by
  unfold griffithEnergy
  have h1 := HasDerivAt.const_mul (4 * γ) (hasDerivAt_id a)
  have h2 := HasDerivAt.div_const (HasDerivAt.const_mul (π * σ ^ 2) (hasDerivAt_pow 2 a)) E
  exact HasDerivAt.congr_deriv (HasDerivAt.sub h1 h2) (by simp; ring)

/-- **Energy balance per crack tip.** `dU/da = 2 (2 γ − G)`: growing each of the two tips costs
the surface energy `2γ` per unit area and releases `G`. -/
theorem deriv_griffithEnergy (γ E σ a : ℝ) :
    deriv (griffithEnergy γ E σ) a = 2 * (2 * γ - energyReleaseRate E σ a) := by
  rw [(hasDerivAt_griffithEnergy γ E σ a).deriv, energyReleaseRate]; ring

/-- **`G` is the release rate of the stated elastic energy.** The released energy `π σ² a² / E`
has derivative `2 G` in the half-length `a` (equivalently `G` per unit increase of the crack
length `2a`). -/
theorem hasDerivAt_elasticRelease (E σ a : ℝ) :
    HasDerivAt (fun x => π * σ ^ 2 * x ^ 2 / E) (2 * energyReleaseRate E σ a) a := by
  have h2 := HasDerivAt.div_const (HasDerivAt.const_mul (π * σ ^ 2) (hasDerivAt_pow 2 a)) E
  exact HasDerivAt.congr_deriv h2 (by simp [energyReleaseRate]; ring)

/-- **The Griffith energy is a downward parabola with vertex `a_c`.**
`U(a_c) − U(a) = (π σ² / E) (a − a_c)²` for `E > 0`, `σ > 0`. -/
theorem griffithEnergy_criticalHalfLength_sub {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) (a : ℝ) :
    griffithEnergy γ E σ (criticalHalfLength γ E σ) - griffithEnergy γ E σ a
      = π * σ ^ 2 / E * (a - criticalHalfLength γ E σ) ^ 2 := by
  unfold griffithEnergy criticalHalfLength
  have : π * σ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Energy barrier.** The maximal Griffith energy is `U(a_c) = 4 γ² E / (π σ²)`. -/
theorem griffithEnergy_criticalHalfLength {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) :
    griffithEnergy γ E σ (criticalHalfLength γ E σ) = 4 * γ ^ 2 * E / (π * σ ^ 2) := by
  unfold griffithEnergy criticalHalfLength
  have : π * σ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The critical half-length is positive for `γ, E, σ > 0`. -/
theorem criticalHalfLength_pos {γ E σ : ℝ} (hγ : 0 < γ) (hE : 0 < E) (hσ : 0 < σ) :
    0 < criticalHalfLength γ E σ := by
  unfold criticalHalfLength; positivity

/-- Difference of two Griffith energies from the vertex form. -/
private theorem key {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) (a b : ℝ) :
    griffithEnergy γ E σ b - griffithEnergy γ E σ a
      = π * σ ^ 2 / E * ((a - criticalHalfLength γ E σ) ^ 2 - (b - criticalHalfLength γ E σ) ^ 2) := by
  have ha := griffithEnergy_criticalHalfLength_sub (γ := γ) hE hσ a
  have hb := griffithEnergy_criticalHalfLength_sub (γ := γ) hE hσ b
  linear_combination ha - hb

/-- **Short cracks are stable.** `U` is strictly increasing on `[0, a_c]`: growth would cost
energy. -/
theorem strictMonoOn_griffithEnergy {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) :
    StrictMonoOn (griffithEnergy γ E σ) (Set.Icc 0 (criticalHalfLength γ E σ)) := by
  intro a ha b hb hab
  rw [← sub_pos, key hE hσ a b]
  have hk : 0 < π * σ ^ 2 / E := by positivity
  apply mul_pos hk
  nlinarith [hb.2, ha.2]

/-- **Long cracks run.** `U` is strictly decreasing on `[a_c, ∞)`: growth releases energy. -/
theorem strictAntiOn_griffithEnergy {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) :
    StrictAntiOn (griffithEnergy γ E σ) (Set.Ici (criticalHalfLength γ E σ)) := by
  intro a ha b hb hab
  rw [← sub_pos, key hE hσ b a]
  have hk : 0 < π * σ ^ 2 / E := by positivity
  apply mul_pos hk
  simp only [Set.mem_Ici] at ha hb
  nlinarith

/-- **Maximum at `a_c`.** `U(a) ≤ U(a_c)` for every `a`. -/
theorem isMaxOn_griffithEnergy {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) :
    IsMaxOn (griffithEnergy γ E σ) Set.univ (criticalHalfLength γ E σ) := by
  intro a _
  have h := griffithEnergy_criticalHalfLength_sub (γ := γ) hE hσ a
  have : 0 ≤ π * σ ^ 2 / E * (a - criticalHalfLength γ E σ) ^ 2 := by positivity
  show griffithEnergy γ E σ a ≤ griffithEnergy γ E σ (criticalHalfLength γ E σ); linarith

/-- **The maximum is unique.** `U(a) = U(a_c)` only at `a = a_c`. -/
theorem griffithEnergy_eq_max_iff {γ E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) (a : ℝ) :
    griffithEnergy γ E σ a = griffithEnergy γ E σ (criticalHalfLength γ E σ)
      ↔ a = criticalHalfLength γ E σ := by
  have h := griffithEnergy_criticalHalfLength_sub (γ := γ) hE hσ a
  have hk : 0 < π * σ ^ 2 / E := by positivity
  constructor
  · intro heq
    have : π * σ ^ 2 / E * (a - criticalHalfLength γ E σ) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hk.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  · rintro rfl; rfl

/-- **Criterion in crack length (strict).** `G > 2 γ ⇔ a > a_c`. -/
theorem two_mul_lt_energyReleaseRate_iff_criticalHalfLength_lt {γ E σ : ℝ} (hE : 0 < E)
    (hσ : 0 < σ) (a : ℝ) :
    2 * γ < energyReleaseRate E σ a ↔ criticalHalfLength γ E σ < a := by
  unfold energyReleaseRate criticalHalfLength
  have hk : 0 < π * σ ^ 2 := by positivity
  rw [div_lt_iff₀ hk, lt_div_iff₀ hE]
  constructor <;> intro h <;> nlinarith

/-- **Criterion in crack length (non-strict).** `G ≥ 2 γ ⇔ a ≥ a_c`. -/
theorem two_mul_le_energyReleaseRate_iff_criticalHalfLength_le {γ E σ : ℝ} (hE : 0 < E)
    (hσ : 0 < σ) (a : ℝ) :
    2 * γ ≤ energyReleaseRate E σ a ↔ criticalHalfLength γ E σ ≤ a := by
  unfold energyReleaseRate criticalHalfLength
  have hk : 0 < π * σ ^ 2 := by positivity
  rw [div_le_iff₀ hk, le_div_iff₀ hE]
  constructor <;> intro h <;> nlinarith

/-- **Criterion in stress (strict).** For `a > 0`: `G > 2 γ ⇔ σ > σ_f = √(2 E γ / (π a))`. -/
theorem two_mul_lt_energyReleaseRate_iff_fractureStress_lt {γ E σ a : ℝ} (hE : 0 < E)
    (hσ : 0 < σ) (ha : 0 < a) :
    2 * γ < energyReleaseRate E σ a ↔ fractureStress γ E a < σ := by
  unfold energyReleaseRate fractureStress
  have hpa : 0 < π * a := by positivity
  rw [lt_div_iff₀ hE, Real.sqrt_lt' hσ, div_lt_iff₀ hpa]
  constructor <;> intro h <;> nlinarith

/-- **Criterion in stress (non-strict).** For `a > 0`: `G ≥ 2 γ ⇔ σ ≥ σ_f`. -/
theorem two_mul_le_energyReleaseRate_iff_fractureStress_le {γ E σ a : ℝ} (hE : 0 < E)
    (hσ : 0 < σ) (ha : 0 < a) :
    2 * γ ≤ energyReleaseRate E σ a ↔ fractureStress γ E a ≤ σ := by
  unfold energyReleaseRate fractureStress
  have hpa : 0 < π * a := by positivity
  rw [le_div_iff₀ hE, Real.sqrt_le_left hσ.le, div_le_iff₀ hpa]
  constructor <;> intro h <;> nlinarith

/-- **Critical state.** For `a > 0`: `G = 2 γ ⇔ σ = σ_f`. -/
theorem energyReleaseRate_eq_iff_fractureStress_eq {γ E σ a : ℝ} (hE : 0 < E)
    (hσ : 0 < σ) (ha : 0 < a) :
    energyReleaseRate E σ a = 2 * γ ↔ fractureStress γ E a = σ := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt (b := σ),
    two_mul_lt_energyReleaseRate_iff_fractureStress_lt hE hσ ha,
    two_mul_le_energyReleaseRate_iff_fractureStress_le hE hσ ha, and_comm]

/-- **Griffith criterion.** For `E, σ, a > 0`, growth of the crack is energetically favourable
(`dU/da < 0`) iff the energy release rate exceeds twice the surface energy (`G > 2 γ`), iff the
stress exceeds the fracture stress (`σ > √(2 E γ / (π a))`), iff the crack is longer than the
critical half-length (`a > 2 γ E / (π σ²)`). -/
theorem griffith_criterion {γ E σ a : ℝ} (hE : 0 < E) (hσ : 0 < σ) (ha : 0 < a) :
    (deriv (griffithEnergy γ E σ) a < 0 ↔ 2 * γ < energyReleaseRate E σ a) ∧
    (deriv (griffithEnergy γ E σ) a < 0 ↔ fractureStress γ E a < σ) ∧
    (deriv (griffithEnergy γ E σ) a < 0 ↔ criticalHalfLength γ E σ < a) := by
  have h0 : deriv (griffithEnergy γ E σ) a < 0 ↔ 2 * γ < energyReleaseRate E σ a := by
    rw [deriv_griffithEnergy]; constructor <;> intro h <;> linarith
  refine ⟨h0, h0.trans (two_mul_lt_energyReleaseRate_iff_fractureStress_lt hE hσ ha),
    h0.trans (two_mul_lt_energyReleaseRate_iff_criticalHalfLength_lt hE hσ a)⟩

/-- **Consistency of `σ_f` and `a_c`.** The fracture stress of a crack of critical half-length
`a_c(σ)` is `σ` itself. -/
theorem fractureStress_criticalHalfLength {γ E σ : ℝ} (hγ : 0 < γ) (hE : 0 < E) (hσ : 0 < σ) :
    fractureStress γ E (criticalHalfLength γ E σ) = σ := by
  unfold fractureStress criticalHalfLength
  have : π * σ ^ 2 ≠ 0 := by positivity
  have hγ' : γ ≠ 0 := hγ.ne'
  have hE' : E ≠ 0 := hE.ne'
  have : 2 * E * γ / (π * (2 * γ * E / (π * σ ^ 2))) = σ ^ 2 := by
    field_simp
  rw [this, Real.sqrt_sq hσ.le]

/-- `E' = E / (1 − ν²) > 0` for `E > 0` and `ν² < 1`. -/
theorem planeStrainModulus_pos {E ν : ℝ} (hE : 0 < E) (hν : ν ^ 2 < 1) :
    0 < planeStrainModulus E ν := by
  unfold planeStrainModulus; apply div_pos hE; linarith

/-- **Plane-strain Griffith criterion** (by substituting `E' = E / (1 − ν²)`): with
`U = 4 γ a − π σ² a² / E'`, crack growth is favourable iff `σ > √(2 E γ / ((1 − ν²) π a))`. -/
theorem griffith_criterion_planeStrain {γ E ν σ a : ℝ} (hE : 0 < E) (hν : ν ^ 2 < 1)
    (hσ : 0 < σ) (ha : 0 < a) :
    deriv (griffithEnergy γ (planeStrainModulus E ν) σ) a < 0
      ↔ √(2 * E * γ / ((1 - ν ^ 2) * π * a)) < σ := by
  have h := (griffith_criterion (γ := γ) (planeStrainModulus_pos hE hν) hσ ha).2.1
  have hν' : 1 - ν ^ 2 ≠ 0 := by linarith
  have : fractureStress γ (planeStrainModulus E ν) a = √(2 * E * γ / ((1 - ν ^ 2) * π * a)) := by
    unfold fractureStress planeStrainModulus
    congr 1
    field_simp
  rw [h, this]

end Coelestis.Elasticity
