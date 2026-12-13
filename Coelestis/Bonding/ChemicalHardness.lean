import Coelestis.Bonding.ElectronegativityEqualization
import Mathlib.Analysis.Convex.Function

/-!
# CB-07 · Chemical hardness in the three-point (finite-difference) model

**Theory.** Parr and Pearson (1983) introduced the *absolute hardness* of an atom, ion or molecule
as half the second derivative of its energy with respect to the electron number,
`η = ½ ∂²E/∂N²`, the companion of the electronic chemical potential `μ = ∂E/∂N`
(minus the absolute electronegativity, CB-06). Given only the three energies `E(N-1)`, `E(N)`,
`E(N+1)`, i.e. the ionization energy `I = E(N-1) - E(N)` and the electron affinity
`A = E(N) - E(N+1)`, one fits the unique quadratic through the three points and reads off
`μ = -(I + A)/2`, `η = (I - A)/2`, and the Mulliken electronegativity `χ = (I + A)/2 = -μ`.

**Hardness convention.** This file uses the Parr–Pearson convention `η = ½ ∂²E/∂N²`, so
`η = (I - A)/2`. CB-09 (`Coelestis.Bonding.atomEnergy`) uses the *curvature* `∂²E/∂q²`, which in
the finite-difference model equals `I - A = 2η` (`hardnessCurvature`, `hardness_eq_half_curvature`).
Electron number change `ΔN` and CB-09's net charge `q` are related by `q = -ΔN`.

**Setting.** Real numbers `Em = E(N-1)`, `E0 = E(N)`, `Ep = E(N+1)`; the model energy is
`E(N + x) ≈ E0 + μ x + η x²` (`threePointQuad`, `x = ΔN`). No assumption beyond these numbers.

**Results.**
* `threePointQuad_interpolates`, `threePointQuad_unique`: the quadratic passes through the three
  points, and any quadratic `a₀ + a₁ x + a₂ x²` through them has `a₀ = E(N)`, `a₁ = μ`, `a₂ = η`.
* `threePointQuad_hasDerivAt`, `threePointQuad_deriv_deriv`: its slope at `x = 0` is
  `μ = -(I + A)/2` and its second derivative is `2η = I - A` everywhere.
* `hardness_eq_half_curvature`: `η = (I - A)/2 = ½ · curvature` (the factor-2 conversion to CB-09).
* `convex_iff_hardness_nonneg`: the three-point data are convex (`E(N) ≤ (E(N-1) + E(N+1))/2`)
  ⇔ `I ≥ A` ⇔ `η ≥ 0` ⇔ the fitted quadratic is a convex function on `ℝ`.
* `mulliken_eq_neg_chemPotential`: `χ_M = (I + A)/2 = -μ`.
* `chargeTransfer_min`: two such systems `A`, `B` with `η_A + η_B > 0`, `ΔN` electrons passing
  from `B` to `A`, total energy change `(μ_A - μ_B)ΔN + (η_A + η_B)ΔN²`. The unique minimizer is
  `ΔN* = (μ_B - μ_A)/(2(η_A + η_B))` and the minimum is
  `ΔE = -(μ_B - μ_A)²/(4(η_A + η_B)) ≤ 0` (Parr–Pearson 1983, eqs. for ΔN and ΔE).
* `chargeTransfer_eq_twoAtom`: the same `ΔN*` is minus CB-09's neutral-diatomic charge
  `q_A` with `χ = -μ` and CB-09 curvature `2η` (`twoAtom_charge`): the conventions line up with a
  factor 2 in the hardness and a sign in the charge.

**Proof sketch.** Linear algebra on three equations; completing the square
`(η_A + η_B)(ΔN - ΔN*)² - (μ_B - μ_A)²/(4(η_A + η_B))`; convexity of `c x²` for `c ≥ 0`.

**Not covered.** The *maximum hardness principle* (Pearson 1987; Parr–Chattaraj 1991: at fixed
chemical potential and fixed external potential a molecule arranges itself to be as hard as
possible) is **not** stated. Parr–Chattaraj's argument uses a grand-canonical fluctuation formula
and is not a theorem of the finite three-point model; every finite version we could write (e.g.
"the ground configuration maximizes η" in a two-level model) would need an assumed link between
energy and hardness that is the principle itself, so no such statement is made. Also not
covered: the derivative of the true `E(N)` (non-differentiable at integer `N`; the quadratic is a
finite-difference model, not a Taylor expansion), Koopmans' `η ≈ (ε_LUMO - ε_HOMO)/2`, local
hardness and hardness kernels, the HSAB principle, and the interatomic terms in charge transfer.

Catalogue id CB-07 (propositions CB-07.1 to CB-07.9).
-/

namespace Coelestis.Bonding

/-- Vertical ionization energy `I = E(N-1) - E(N)`. -/
def ionizationEnergy (Em E0 : ℝ) : ℝ := Em - E0

/-- Vertical electron affinity `A = E(N) - E(N+1)`. -/
def electronAffinity (E0 Ep : ℝ) : ℝ := E0 - Ep

/-- Finite-difference chemical potential `μ = -(I + A)/2`. -/
noncomputable def chemPotential (I A : ℝ) : ℝ := -(I + A) / 2

/-- Parr–Pearson absolute hardness `η = (I - A)/2` (half the curvature). -/
noncomputable def hardness (I A : ℝ) : ℝ := (I - A) / 2

/-- Finite-difference curvature `∂²E/∂N² ≈ I - A` (CB-09's hardness convention). -/
def hardnessCurvature (I A : ℝ) : ℝ := I - A

/-- Mulliken electronegativity `χ_M = (I + A)/2`. -/
noncomputable def mullikenElectronegativity (I A : ℝ) : ℝ := (I + A) / 2

/-- The quadratic model `E(N + x) = E(N) + μ x + η x²` built from the three energies
`Em = E(N-1)`, `E0 = E(N)`, `Ep = E(N+1)`; `x = ΔN`. -/
noncomputable def threePointQuad (Em E0 Ep : ℝ) (x : ℝ) : ℝ :=
  E0 + chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) * x +
    hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep) * x ^ 2

/-- Second-order energy change of one system that gains `x` electrons, Parr–Pearson form
`μ x + η x²`. -/
def quadEnergyChange (μ η x : ℝ) : ℝ := μ * x + η * x ^ 2

/-- Total energy change when `x` electrons pass from `B` to `A`. -/
def transferEnergy (μA ηA μB ηB x : ℝ) : ℝ := quadEnergyChange μA ηA x + quadEnergyChange μB ηB (-x)

/-- **(CB-07.1) Interpolation.** The quadratic model passes through the three data points. -/
theorem threePointQuad_interpolates (Em E0 Ep : ℝ) :
    threePointQuad Em E0 Ep (-1) = Em ∧ threePointQuad Em E0 Ep 0 = E0 ∧
      threePointQuad Em E0 Ep 1 = Ep := by
  unfold threePointQuad chemPotential hardness ionizationEnergy electronAffinity
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **(CB-07.2) Uniqueness.** A quadratic `a₀ + a₁ x + a₂ x²` through the three points has
`a₀ = E(N)`, `a₁ = μ = -(I + A)/2` and `a₂ = η = (I - A)/2`. -/
theorem threePointQuad_unique (Em E0 Ep a₀ a₁ a₂ : ℝ)
    (hm : a₀ + a₁ * (-1) + a₂ * (-1) ^ 2 = Em) (h0 : a₀ + a₁ * 0 + a₂ * 0 ^ 2 = E0)
    (hp : a₀ + a₁ * 1 + a₂ * 1 ^ 2 = Ep) :
    a₀ = E0 ∧ a₁ = chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) ∧
      a₂ = hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep) := by
  unfold chemPotential hardness ionizationEnergy electronAffinity
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **(CB-07.3) Slope.** The quadratic model has derivative `μ + 2η x` at every `x`; at the
reference point `x = 0` the slope is the chemical potential `μ = -(I + A)/2`. -/
theorem threePointQuad_hasDerivAt (Em E0 Ep x : ℝ) :
    HasDerivAt (threePointQuad Em E0 Ep)
      (chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) +
        2 * hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep) * x) x ∧
    HasDerivAt (threePointQuad Em E0 Ep)
      (-(ionizationEnergy Em E0 + electronAffinity E0 Ep) / 2) 0 := by
  set μ := chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep)
  set η := hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep)
  have key : ∀ y : ℝ, HasDerivAt (threePointQuad Em E0 Ep) (μ + 2 * η * y) y := by
    intro y
    have h : HasDerivAt (fun x : ℝ => E0 + μ * x + η * x ^ 2)
        (0 + μ * 1 + η * ((2 : ℕ) * y ^ (2 - 1))) y :=
      (((hasDerivAt_const y E0).add ((hasDerivAt_id' y).const_mul μ))).add
        ((hasDerivAt_pow 2 y).const_mul η)
    exact h.congr_deriv (by norm_num; ring)
  refine ⟨key x, ?_⟩
  have := key 0
  rwa [mul_zero, add_zero] at this

/-- **(CB-07.4) Curvature.** The second derivative of the quadratic model is `2η = I - A`
everywhere, so `η = ½ ∂²E/∂N²`, and `η` is half CB-09's curvature hardness. -/
theorem threePointQuad_deriv_deriv (Em E0 Ep x : ℝ) :
    deriv (deriv (threePointQuad Em E0 Ep)) x =
        2 * hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep) ∧
      2 * hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep) =
        hardnessCurvature (ionizationEnergy Em E0) (electronAffinity E0 Ep) := by
  set μ := chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep)
  set η := hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep)
  have hd : deriv (threePointQuad Em E0 Ep) = fun y => μ + 2 * η * y :=
    funext fun y => ((threePointQuad_hasDerivAt Em E0 Ep y).1).deriv
  refine ⟨?_, ?_⟩
  · rw [hd]
    have h : HasDerivAt (fun y : ℝ => μ + 2 * η * y) (0 + 2 * η * 1) x :=
      (hasDerivAt_const x μ).add ((hasDerivAt_id' x).const_mul (2 * η))
    rw [h.deriv]; ring
  · simp only [η, hardness, hardnessCurvature]; ring

/-- **(CB-07.5) Factor-2 conversion.** Parr–Pearson hardness is half the curvature:
`η = (I - A)/2 = (∂²E/∂N²)/2`. -/
theorem hardness_eq_half_curvature (I A : ℝ) : hardness I A = hardnessCurvature I A / 2 := rfl

/-- **(CB-07.6) Convexity ⇔ I ≥ A ⇔ η ≥ 0.** The three energies are convex
(`E(N) ≤ (E(N-1) + E(N+1))/2`) iff `I ≥ A` iff `η ≥ 0` iff the fitted quadratic is convex on `ℝ`. -/
theorem convex_iff_hardness_nonneg (Em E0 Ep : ℝ) :
    (E0 ≤ (Em + Ep) / 2 ↔ electronAffinity E0 Ep ≤ ionizationEnergy Em E0) ∧
    (electronAffinity E0 Ep ≤ ionizationEnergy Em E0 ↔
      0 ≤ hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep)) ∧
    (0 ≤ hardness (ionizationEnergy Em E0) (electronAffinity E0 Ep) ↔
      ConvexOn ℝ Set.univ (threePointQuad Em E0 Ep)) := by
  unfold hardness ionizationEnergy electronAffinity
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    unfold threePointQuad chemPotential hardness ionizationEnergy electronAffinity
    simp only [smul_eq_mul]
    have hab0 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
    have hsq : 0 ≤ ((Em - E0 - (E0 - Ep)) / 2) * (a * (1 - a)) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg h hab0) (sq_nonneg _)
    nlinarith [hsq]
  · have hc := h.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hc
    have e1 := threePointQuad_interpolates Em E0 Ep
    have hmid : (1 / 2 : ℝ) * (-1) + 1 / 2 * 1 = 0 := by norm_num
    rw [hmid, e1.1, e1.2.1, e1.2.2] at hc
    linarith

/-- **(CB-07.7) Mulliken electronegativity.** `χ_M = (I + A)/2 = -μ`. -/
theorem mulliken_eq_neg_chemPotential (I A : ℝ) :
    mullikenElectronegativity I A = (I + A) / 2 ∧
      mullikenElectronegativity I A = -chemPotential I A := by
  unfold mullikenElectronegativity chemPotential
  exact ⟨rfl, by ring⟩

/-- **(CB-07.8) Charge transfer (Parr–Pearson).** With `η_A + η_B > 0`, the energy change
`transferEnergy` of moving `x` electrons from `B` to `A` is uniquely minimized at
`ΔN* = (μ_B - μ_A)/(2(η_A + η_B))`, with minimum `-(μ_B - μ_A)²/(4(η_A + η_B)) ≤ 0`. -/
theorem chargeTransfer_min (μA ηA μB ηB : ℝ) (hη : 0 < ηA + ηB) :
    transferEnergy μA ηA μB ηB ((μB - μA) / (2 * (ηA + ηB))) =
        -(μB - μA) ^ 2 / (4 * (ηA + ηB)) ∧
      -(μB - μA) ^ 2 / (4 * (ηA + ηB)) ≤ 0 ∧
      ∀ x, x ≠ (μB - μA) / (2 * (ηA + ηB)) →
        transferEnergy μA ηA μB ηB ((μB - μA) / (2 * (ηA + ηB))) < transferEnergy μA ηA μB ηB x := by
  have hne : ηA + ηB ≠ 0 := hη.ne'
  have hval : transferEnergy μA ηA μB ηB ((μB - μA) / (2 * (ηA + ηB))) =
      -(μB - μA) ^ 2 / (4 * (ηA + ηB)) := by
    unfold transferEnergy quadEnergyChange
    field_simp
    ring
  refine ⟨hval, ?_, fun x hx => ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (μB - μA)]) (by linarith)
  · have hsq : transferEnergy μA ηA μB ηB x =
        (ηA + ηB) * (x - (μB - μA) / (2 * (ηA + ηB))) ^ 2 - (μB - μA) ^ 2 / (4 * (ηA + ηB)) := by
      unfold transferEnergy quadEnergyChange
      field_simp
      ring
    have hpos : 0 < (x - (μB - μA) / (2 * (ηA + ηB))) ^ 2 := by
      have : x - (μB - μA) / (2 * (ηA + ηB)) ≠ 0 := sub_ne_zero.mpr hx
      positivity
    rw [hval, hsq, neg_div]
    nlinarith [mul_pos hη hpos]

/-- **(CB-07.9) Agreement with CB-09.** The Parr–Pearson energy change of one system is CB-09's
`atomEnergy` with electronegativity `χ = -μ`, curvature hardness `2η` and charge `q = -x`; and for
`η_A, η_B > 0` the optimal transfer `ΔN*` is minus CB-09's neutral-diatomic charge `q_A`. -/
theorem chargeTransfer_eq_twoAtom (μ η : Fin 2 → ℝ) (hη : ∀ i, 0 < η i) :
    (∀ i x, quadEnergyChange (μ i) (η i) x = atomEnergy (-μ i) (2 * η i) (-x)) ∧
      (μ 1 - μ 0) / (2 * (η 0 + η 1)) =
        -eqCharge (fun i => -μ i) (fun i => 2 * η i) 0 0 := by
  refine ⟨fun i x => by unfold quadEnergyChange atomEnergy; ring, ?_⟩
  have h2 : ∀ i, 0 < (fun i => 2 * η i) i := fun i => by have := hη i; simp only; linarith
  rw [(twoAtom_charge (fun i => -μ i) (fun i => 2 * η i) h2).1]
  have h0 := hη 0
  have h1 := hη 1
  field_simp
  ring

end Coelestis.Bonding
