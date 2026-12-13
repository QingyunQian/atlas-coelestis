import Stoodfast.Physics.Thermodynamics.PhaseEquilibrium
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# PT-01 · Gibbs–Thomson (Kelvin) relation (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/GibbsThomson.lean`, under
the same names. Catalogue id PT-01.

**Proof sketch.** `n(r) = (4/3)πr³/Ω` has derivative `4πr²/Ω ≠ 0` at `r > 0`, and its inverse
`R(n) = (3Ωn/(4π))^{1/3}` is continuous and undoes `n` near `n(r)`; the inverse-function rule for
derivatives gives `R'(n(r)) = Ω/(4πr²)`. By the chain rule the surface energy as a function of
the number of atoms, `G(R(n))` with `G(r) = 4πr²γ`, has derivative `8πγr · Ω/(4πr²) = 2γΩ/r`.
The solubility relations are algebra with `log` and `exp`; the linearization uses Mathlib's bound
`|exp x − 1 − x| ≤ x²` for `|x| ≤ 1`.
-/

namespace Coelestis.PhaseTransformations

open Real Filter Topology

/-- Surface free energy `4πr²γ` of a spherical particle of radius `r` with isotropic interfacial
free energy `γ` per area. -/
noncomputable def particleSurfaceEnergy (γ r : ℝ) : ℝ := 4 * π * r ^ 2 * γ

/-- Number of atoms `(4/3)πr³/Ω` in a spherical particle of radius `r`, each atom occupying
the volume `Ω`. -/
noncomputable def particleAtoms (Ω r : ℝ) : ℝ := 4 / 3 * π * r ^ 3 / Ω

/-- Radius `(3Ωn/(4π))^{1/3}` of a spherical particle of `n ≥ 0` atoms of volume `Ω`
(the inverse of `particleAtoms`). -/
noncomputable def radiusOfAtoms (Ω n : ℝ) : ℝ := (3 * Ω * n / (4 * π)) ^ (1 / 3 : ℝ)

/-- Surface free energy of a spherical particle as a function of its number of atoms `n`. -/
noncomputable def surfaceEnergyOfAtoms (γ Ω n : ℝ) : ℝ :=
  particleSurfaceEnergy γ (radiusOfAtoms Ω n)

/-- Chemical-potential shift `Δμ(r) = μ(r) − μ(∞)` of an atom in a particle of radius `r`,
**defined** as the derivative of the surface free energy with respect to the number of atoms,
`dG_surf/dn`, evaluated at `n = n(r)`. -/
noncomputable def chemicalPotentialShift (γ Ω r : ℝ) : ℝ :=
  deriv (surfaceEnergyOfAtoms γ Ω) (particleAtoms Ω r)

/-- Gibbs–Thomson solubility `c(r) = c∞ exp(2γΩ/(r kT))` of a particle of radius `r`, with `c∞`
the solubility at a flat interface and `kT` the thermal energy. -/
noncomputable def gibbsThomsonSolubility (cinf γ Ω kT r : ℝ) : ℝ :=
  cinf * exp (2 * γ * Ω / (r * kT))

/-- `dG_surf/dr = 8πγr`. -/
theorem hasDerivAt_particleSurfaceEnergy (γ r : ℝ) :
    HasDerivAt (particleSurfaceEnergy γ) (8 * π * γ * r) r := by
  have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h := (hp2.const_mul (4 * π)).mul_const γ
  have hfun : particleSurfaceEnergy γ = fun y => 4 * π * y ^ 2 * γ := rfl
  rw [hfun]
  convert h using 1
  ring

/-- `dn/dr = 4πr²/Ω`. -/
theorem hasDerivAt_particleAtoms (Ω r : ℝ) :
    HasDerivAt (particleAtoms Ω) (4 * π * r ^ 2 / Ω) r := by
  have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h := (hp3.const_mul (4 / 3 * π)).div_const Ω
  have hfun : particleAtoms Ω = fun y => 4 / 3 * π * y ^ 3 / Ω := rfl
  rw [hfun]
  convert h using 1
  ring

/-- `radiusOfAtoms` inverts `particleAtoms` on radii `r ≥ 0`. -/
theorem radiusOfAtoms_particleAtoms {Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 ≤ r) :
    radiusOfAtoms Ω (particleAtoms Ω r) = r := by
  have hin : 3 * Ω * particleAtoms Ω r / (4 * π) = r ^ 3 := by
    rw [particleAtoms]
    field_simp
  rw [radiusOfAtoms, hin]
  have h := Real.pow_rpow_inv_natCast (n := 3) hr (by norm_num)
  norm_num at h
  norm_num
  exact h

/-- **Gibbs–Thomson relation, derived.** For a sphere of radius `r > 0` made of atoms of volume
`Ω > 0`, the surface free energy `4πr²γ` regarded as a function of the number of atoms
`n = (4/3)πr³/Ω` has derivative `dG_surf/dn = 2γΩ/r` at `n(r)`. -/
theorem hasDerivAt_surfaceEnergyOfAtoms {γ Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 < r) :
    HasDerivAt (surfaceEnergyOfAtoms γ Ω) (2 * γ * Ω / r) (particleAtoms Ω r) := by
  set a := particleAtoms Ω r with ha
  have hga : radiusOfAtoms Ω a = r := radiusOfAtoms_particleAtoms hΩ hr.le
  have ha_pos : 0 < a := by rw [ha, particleAtoms]; positivity
  -- continuity of the inverse
  have hcont : ContinuousAt (radiusOfAtoms Ω) a := by
    have h1 : ContinuousAt (fun n : ℝ => 3 * Ω * n / (4 * π)) a := by fun_prop
    exact h1.rpow_const (Or.inr (by norm_num))
  have hf : HasDerivAt (particleAtoms Ω) (4 * π * r ^ 2 / Ω) (radiusOfAtoms Ω a) := by
    rw [hga]; exact hasDerivAt_particleAtoms Ω r
  have hf' : 4 * π * r ^ 2 / Ω ≠ 0 := by positivity
  have hfg : ∀ᶠ y in 𝓝 a, particleAtoms Ω (radiusOfAtoms Ω y) = y := by
    filter_upwards [lt_mem_nhds ha_pos] with y hy
    have hz : 0 ≤ 3 * Ω * y / (4 * π) := by positivity
    have h := Real.rpow_inv_natCast_pow (n := 3) hz (by norm_num)
    norm_num at h
    rw [particleAtoms, radiusOfAtoms]
    norm_num
    rw [h]
    field_simp
  have hinv := HasDerivAt.of_local_left_inverse hcont hf hf' hfg
  have hG : HasDerivAt (particleSurfaceEnergy γ) (8 * π * γ * r) (radiusOfAtoms Ω a) := by
    rw [hga]; exact hasDerivAt_particleSurfaceEnergy γ r
  have hcomp := hG.comp a hinv
  have hfun : surfaceEnergyOfAtoms γ Ω = particleSurfaceEnergy γ ∘ radiusOfAtoms Ω := rfl
  rw [hfun]
  convert hcomp using 1
  field_simp
  ring

/-- **Gibbs–Thomson chemical-potential shift.** `Δμ(r) = dG_surf/dn = 2γΩ/r` for `r > 0` and
`Ω > 0`. -/
theorem chemicalPotentialShift_eq {γ Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 < r) :
    chemicalPotentialShift γ Ω r = 2 * γ * Ω / r :=
  (hasDerivAt_surfaceEnergyOfAtoms hΩ hr).deriv

/-- **Gibbs–Thomson solubility, logarithmic form.** Let the solute in an ideal dilute solution
have chemical potential `μ° + kT ln c`. If the flat particle phase (chemical potential `μ∞`) is in
equilibrium with concentration `c∞`, `μ∞ = μ° + kT ln c∞`, and a particle of radius `r`
(chemical potential `μ∞ + Δμ(r)`) is in equilibrium with concentration `c`,
`μ∞ + Δμ(r) = μ° + kT ln c`, then `ln(c/c∞) = 2γΩ/(r kT)`. -/
theorem log_div_eq_of_chemicalPotential_eq {μinf μ0 kT c cinf γ Ω r : ℝ} (hkT : 0 < kT)
    (hc : 0 < c) (hcinf : 0 < cinf) (hΩ : 0 < Ω) (hr : 0 < r)
    (hflat : μinf = μ0 + kT * log cinf)
    (hcurved : μinf + chemicalPotentialShift γ Ω r = μ0 + kT * log c) :
    log (c / cinf) = 2 * γ * Ω / (r * kT) := by
  rw [chemicalPotentialShift_eq hΩ hr] at hcurved
  rw [log_div hc.ne' hcinf.ne']
  have hsub : kT * (log c - log cinf) = 2 * γ * Ω / r := by linarith
  rw [eq_div_iff (mul_pos hr hkT).ne']
  field_simp at hsub
  linear_combination hsub

/-- **Gibbs–Thomson solubility.** Under the same equilibrium conditions,
`c = c∞ exp(2γΩ/(r kT))`. -/
theorem eq_gibbsThomsonSolubility_of_chemicalPotential_eq {μinf μ0 kT c cinf γ Ω r : ℝ}
    (hkT : 0 < kT) (hc : 0 < c) (hcinf : 0 < cinf) (hΩ : 0 < Ω) (hr : 0 < r)
    (hflat : μinf = μ0 + kT * log cinf)
    (hcurved : μinf + chemicalPotentialShift γ Ω r = μ0 + kT * log c) :
    c = gibbsThomsonSolubility cinf γ Ω kT r := by
  have h := log_div_eq_of_chemicalPotential_eq hkT hc hcinf hΩ hr hflat hcurved
  rw [gibbsThomsonSolubility, ← h, exp_log (div_pos hc hcinf)]
  field_simp

/-- `ln(c(r)/c∞) = 2γΩ/(r kT)` for the Gibbs–Thomson solubility, `c∞ ≠ 0`. -/
theorem log_div_gibbsThomsonSolubility {cinf γ Ω kT r : ℝ} (hcinf : cinf ≠ 0) :
    log (gibbsThomsonSolubility cinf γ Ω kT r / cinf) = 2 * γ * Ω / (r * kT) := by
  rw [gibbsThomsonSolubility, mul_div_cancel_left₀ _ hcinf, log_exp]

/-- **Small particles are more soluble.** `c(r) > c∞` for `c∞, γ, Ω, kT, r > 0`. -/
theorem lt_gibbsThomsonSolubility {cinf γ Ω kT r : ℝ} (hcinf : 0 < cinf) (hγ : 0 < γ)
    (hΩ : 0 < Ω) (hkT : 0 < kT) (hr : 0 < r) :
    cinf < gibbsThomsonSolubility cinf γ Ω kT r := by
  rw [gibbsThomsonSolubility]
  have hx : 0 < 2 * γ * Ω / (r * kT) := by positivity
  have h1 : 1 < exp (2 * γ * Ω / (r * kT)) := by rw [← exp_zero]; exact exp_lt_exp.mpr hx
  nlinarith

/-- **Monotonicity.** For `c∞, γ, Ω, kT > 0`, the solubility `c(r)` is strictly decreasing in
the radius on `r > 0`. -/
theorem gibbsThomsonSolubility_strictAntiOn {cinf γ Ω kT : ℝ} (hcinf : 0 < cinf) (hγ : 0 < γ)
    (hΩ : 0 < Ω) (hkT : 0 < kT) :
    StrictAntiOn (gibbsThomsonSolubility cinf γ Ω kT) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [Set.mem_Ioi] at hr₁ hr₂
  rw [gibbsThomsonSolubility, gibbsThomsonSolubility]
  have hdiv : 2 * γ * Ω / (r₂ * kT) < 2 * γ * Ω / (r₁ * kT) :=
    div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_right hlt hkT)
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr hdiv) hcinf

/-- **Flat-interface limit.** `c(r) → c∞` as `r → ∞`, for `kT > 0`. -/
theorem tendsto_gibbsThomsonSolubility_atTop {cinf γ Ω kT : ℝ} (hkT : 0 < kT) :
    Tendsto (gibbsThomsonSolubility cinf γ Ω kT) atTop (𝓝 cinf) := by
  have h0 : Tendsto (fun r : ℝ => 2 * γ * Ω / (r * kT)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hkT)
  have h1 := (continuous_exp.tendsto 0).comp h0
  rw [exp_zero] at h1
  have h2 := h1.const_mul cinf
  rw [mul_one] at h2
  exact h2

/-- **Linearized Gibbs–Thomson relation with error bound.** If `x = 2γΩ/(r kT)` satisfies
`|x| ≤ 1`, then `|c(r) − c∞(1 + x)| ≤ |c∞| x²`. -/
theorem abs_gibbsThomsonSolubility_sub_linear_le {cinf γ Ω kT r : ℝ}
    (hsmall : |2 * γ * Ω / (r * kT)| ≤ 1) :
    |gibbsThomsonSolubility cinf γ Ω kT r - cinf * (1 + 2 * γ * Ω / (r * kT))| ≤
      |cinf| * (2 * γ * Ω / (r * kT)) ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hsmall
  have heq : gibbsThomsonSolubility cinf γ Ω kT r - cinf * (1 + 2 * γ * Ω / (r * kT)) =
      cinf * (exp (2 * γ * Ω / (r * kT)) - 1 - 2 * γ * Ω / (r * kT)) := by
    rw [gibbsThomsonSolubility]; ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **Kelvin equation.** For an ideal vapour with chemical potential `μ° + RT ln p` over a droplet
or particle of molar volume `v_m` and interfacial energy `γ`: if the flat condensed phase
(chemical potential `μ∞`) is in equilibrium at pressure `p∞`, `μ∞ = μ° + RT ln p∞`, and a
particle of radius `r` (molar chemical potential `μ∞ + Δμ(r)`, with `Ω = v_m` per mole) is in
equilibrium at pressure `p`, then `p/p∞ = exp(2γ v_m/(r R T))`. -/
theorem kelvin_div_eq {μinf μ0 R T p pinf γ vm r : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hp : 0 < p) (hpinf : 0 < pinf) (hvm : 0 < vm) (hr : 0 < r)
    (hflat : μinf = μ0 + R * T * log pinf)
    (hcurved : μinf + chemicalPotentialShift γ vm r = μ0 + R * T * log p) :
    p / pinf = exp (2 * γ * vm / (r * (R * T))) := by
  have h := log_div_eq_of_chemicalPotential_eq (mul_pos hR hT) hp hpinf hvm hr hflat hcurved
  rw [← h, exp_log (div_pos hp hpinf)]

/-- **Kelvin equation in the vendored Stoodfast form.** Under the hypotheses of `kelvin_div_eq`,
`p = p∞ exp(2γ v_m/(r R T))`, written with `Stoodfast.Physics.Thermo.kelvinPressure`. Stoodfast's
`kelvin_of_equilibrium` assumes the Laplace-pressure shift `RT ln(p/p∞) = v_m · 2γ/r`; here that
shift is supplied by the derived Gibbs–Thomson `Δμ(r)`. -/
theorem eq_kelvinPressure_of_chemicalPotential_eq {μinf μ0 R T p pinf γ vm r : ℝ} (hR : 0 < R)
    (hT : 0 < T) (hp : 0 < p) (hpinf : 0 < pinf) (hvm : 0 < vm) (hr : 0 < r)
    (hflat : μinf = μ0 + R * T * log pinf)
    (hcurved : μinf + chemicalPotentialShift γ vm r = μ0 + R * T * log p) :
    p = Stoodfast.Physics.Thermo.kelvinPressure pinf γ vm r R T := by
  rw [chemicalPotentialShift_eq hvm hr] at hcurved
  refine Stoodfast.Physics.Thermo.kelvin_of_equilibrium hp hpinf hR.ne' hT.ne' hr.ne' ?_
  have h2 : R * T * (log p - log pinf) = 2 * γ * vm / r := by linarith
  rw [log_div hp.ne' hpinf.ne', h2]
  ring

end Coelestis.PhaseTransformations
