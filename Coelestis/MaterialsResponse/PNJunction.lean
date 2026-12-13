import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MR-14 · Ideal p-n junction: built-in potential and Shockley diode law (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/PNJunction.lean`, under the
same names; the assumptions are listed in that file's docstring. Catalogue id MR-14.

**Proof sketch.** Built-in potential: with the n-side bands lowered by `q V_bi` and a common
Fermi level, the product of the two majority densities is `N_A N_D = n_i² e^{q V_bi/kT}`
(the exponents add, as in MR-12), so `ln(N_A N_D / n_i²) = q V_bi/kT`. The Fermi-level form
reduces to this one because `q V_bi = μ_n − μ_p` makes the two n-side exponents equal. Shockley
law: `Δ(x) = Δ₀ e^{−x/L}` is differentiated twice with the chain rule for `exp`, and
`L² = D τ` from `√(Dτ)² = Dτ`. At `x = 0`, `−q D Δ′(0) = q D Δ₀/L`, and the law of the junction
gives `Δ₀ = p₀(e^{qV/kT} − 1)`. Summing the two minority currents and substituting
`p_{n0} = n_i²/N_D`, `n_{p0} = n_i²/N_A` is ring arithmetic. Monotonicity follows from that of
`exp`, and the reverse-bias limit from `e^{qV/kT} → 0` as `V → −∞`.
-/

namespace Coelestis.MaterialsResponse

open Filter Topology

/-- Non-degenerate electron density `n = N_c e^{−(E_c − μ)/kT}` (same form as MR-12). -/
noncomputable def junctionElectronDensity (Nc Ec μ kT : ℝ) : ℝ :=
  Nc * Real.exp (-(Ec - μ) / kT)

/-- Non-degenerate hole density `p = N_v e^{−(μ − E_v)/kT}` (same form as MR-12). -/
noncomputable def junctionHoleDensity (Nv Ev μ kT : ℝ) : ℝ :=
  Nv * Real.exp (-(μ - Ev) / kT)

/-- Squared intrinsic density `n_i² = N_c N_v e^{−(E_c − E_v)/kT}`. -/
noncomputable def junctionIntrinsicDensitySq (Nc Nv Ec Ev kT : ℝ) : ℝ :=
  Nc * Nv * Real.exp (-(Ec - Ev) / kT)

/-- Built-in potential `(kT/q) ln(N_A N_D / n_i²)`, with `ni2` standing for `n_i²`. -/
noncomputable def builtInPotential (kT q NA ND ni2 : ℝ) : ℝ :=
  kT / q * Real.log (NA * ND / ni2)

/-- Minority-carrier excess `Δ(x) = Δ₀ e^{−x/L}` at distance `x` from the depletion edge. -/
noncomputable def minorityExcess (Δ₀ L x : ℝ) : ℝ :=
  Δ₀ * Real.exp (-x / L)

/-- Slope `Δ′(x) = −(Δ₀/L) e^{−x/L}` of the minority-carrier excess. -/
noncomputable def minorityExcessSlope (Δ₀ L x : ℝ) : ℝ :=
  -(Δ₀ / L) * Real.exp (-x / L)

/-- Ideal-diode saturation current density `J_s = q n_i² (D_p/(L_p N_D) + D_n/(L_n N_A))`. -/
noncomputable def idealDiodeSaturation (q ni2 Dp Lp ND Dn Ln NA : ℝ) : ℝ :=
  q * ni2 * (Dp / (Lp * ND) + Dn / (Ln * NA))

/-- Ideal-diode current density `J = J_s (e^{qV/kT} − 1)` at applied bias `V`. -/
noncomputable def idealDiodeCurrent (Js q V kT : ℝ) : ℝ :=
  Js * (Real.exp (q * V / kT) - 1)

/-- **Built-in potential, equilibrium form.** With a common Fermi level `μ`, p-side band edges
`E_c`, `E_v` and n-side band edges lowered by `q V_bi`, full ionization `n = N_D` on the n side
and `p = N_A` on the p side give `V_bi = (kT/q) ln(N_A N_D / n_i²)`. -/
theorem builtInPotential_eq_of_equilibrium {Nc Nv kT q : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (hq : 0 < q) (Ec Ev μ Vbi NA ND : ℝ)
    (hDonor : junctionElectronDensity Nc (Ec - q * Vbi) μ kT = ND)
    (hAcceptor : junctionHoleDensity Nv Ev μ kT = NA) :
    Vbi = builtInPotential kT q NA ND (junctionIntrinsicDensitySq Nc Nv Ec Ev kT) := by
  have hni2 : 0 < junctionIntrinsicDensitySq Nc Nv Ec Ev kT := by
    unfold junctionIntrinsicDensitySq; positivity
  have hProd : NA * ND = junctionIntrinsicDensitySq Nc Nv Ec Ev kT * Real.exp (q * Vbi / kT) := by
    rw [← hDonor, ← hAcceptor]
    unfold junctionHoleDensity junctionElectronDensity junctionIntrinsicDensitySq
    have hExp : Real.exp (-(μ - Ev) / kT) * Real.exp (-(Ec - q * Vbi - μ) / kT) =
        Real.exp (-(Ec - Ev) / kT) * Real.exp (q * Vbi / kT) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc Nv * Real.exp (-(μ - Ev) / kT) * (Nc * Real.exp (-(Ec - q * Vbi - μ) / kT))
        = Nc * Nv * (Real.exp (-(μ - Ev) / kT) * Real.exp (-(Ec - q * Vbi - μ) / kT)) := by ring
      _ = _ := by rw [hExp]; ring
  rw [builtInPotential, hProd, mul_div_cancel_left₀ _ hni2.ne', Real.log_exp]
  field_simp

/-- **Built-in potential from the isolated Fermi levels.** If `μ_n` gives `n = N_D` and `μ_p`
gives `p = N_A` for the same bands, and `q V_bi = μ_n − μ_p`, then
`V_bi = (kT/q) ln(N_A N_D / n_i²)`. -/
theorem builtInPotential_eq_of_fermiLevels {Nc Nv kT q : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (hq : 0 < q) (Ec Ev μn μp Vbi NA ND : ℝ)
    (hDonor : junctionElectronDensity Nc Ec μn kT = ND)
    (hAcceptor : junctionHoleDensity Nv Ev μp kT = NA)
    (hStep : q * Vbi = μn - μp) :
    Vbi = builtInPotential kT q NA ND (junctionIntrinsicDensitySq Nc Nv Ec Ev kT) := by
  refine builtInPotential_eq_of_equilibrium hNc hNv hkT hq Ec Ev μp Vbi NA ND ?_ hAcceptor
  rw [← hDonor]
  unfold junctionElectronDensity
  have hShift : -(Ec - q * Vbi - μp) = -(Ec - μn) := by linarith
  rw [hShift]

/-- **Boltzmann ratio across the junction.** The n-side electron density `N_D` over the p-side
electron density `n_i²/N_A` is `e^{q V_bi/kT}`. -/
theorem majority_div_minority_eq_exp {kT q NA ND ni2 : ℝ} (hkT : 0 < kT) (hq : 0 < q)
    (hNA : 0 < NA) (hND : 0 < ND) (hni2 : 0 < ni2) :
    ND / (ni2 / NA) = Real.exp (q * builtInPotential kT q NA ND ni2 / kT) := by
  have hArg : q * builtInPotential kT q NA ND ni2 / kT = Real.log (NA * ND / ni2) := by
    unfold builtInPotential
    field_simp
  rw [hArg, Real.exp_log (by positivity)]
  field_simp

/-- **Minority diffusion equation.** For `D, τ > 0` and `L = √(D τ)`, `Δ(x) = Δ₀ e^{−x/L}` has
derivative `minorityExcessSlope`, whose derivative is `Δ/L²`, and `D Δ″ = Δ/τ`. -/
theorem minorityExcess_diffusion {D τ L : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hL : L = Real.sqrt (D * τ)) (Δ₀ x : ℝ) :
    HasDerivAt (minorityExcess Δ₀ L) (minorityExcessSlope Δ₀ L x) x ∧
      HasDerivAt (minorityExcessSlope Δ₀ L) (minorityExcess Δ₀ L x / L ^ 2) x ∧
      D * (minorityExcess Δ₀ L x / L ^ 2) = minorityExcess Δ₀ L x / τ := by
  have hL2 : L ^ 2 = D * τ := by
    rw [hL, Real.sq_sqrt (by positivity)]
  have hInner (y : ℝ) : HasDerivAt (fun x : ℝ => -x / L) (-1 / L) y :=
    (hasDerivAt_neg y).div_const L
  refine ⟨?_, ?_, ?_⟩
  · have := ((hInner x).exp).const_mul Δ₀
    show HasDerivAt (fun y => Δ₀ * Real.exp (-y / L)) _ x
    convert this using 1
    unfold minorityExcessSlope
    ring
  · have := ((hInner x).exp).const_mul (-(Δ₀ / L))
    show HasDerivAt (fun y => -(Δ₀ / L) * Real.exp (-y / L)) _ x
    convert this using 1
    unfold minorityExcess
    field_simp
  · rw [hL2]
    field_simp

/-- **Boundary values.** `Δ(0) = Δ₀`, and for `L > 0` the excess decays as `x → ∞`. -/
theorem minorityExcess_boundary (Δ₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    minorityExcess Δ₀ L 0 = Δ₀ ∧ Tendsto (minorityExcess Δ₀ L) atTop (𝓝 0) := by
  refine ⟨by simp [minorityExcess], ?_⟩
  have hArg : Tendsto (fun x : ℝ => -x / L) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const hL
  have := (Real.tendsto_exp_atBot.comp hArg).const_mul Δ₀
  show Tendsto (fun x => Δ₀ * Real.exp (-x / L)) atTop (𝓝 0)
  simpa [Function.comp_def] using this

/-- **Minority diffusion current at the depletion edge.** With the law of the junction
`p(edge) = p₀ e^{qV/kT}` and excess `Δ₀ = p(edge) − p₀`, the diffusion current
`−q D Δ′(0)` equals `(q D p₀ / L)(e^{qV/kT} − 1)`. -/
theorem minorityDiffusionCurrent_eq (q D L p₀ V kT pEdge Δ₀ : ℝ)
    (hLaw : pEdge = p₀ * Real.exp (q * V / kT)) (hExcess : Δ₀ = pEdge - p₀) :
    -q * D * minorityExcessSlope Δ₀ L 0 = q * D * p₀ / L * (Real.exp (q * V / kT) - 1) := by
  subst hLaw hExcess
  simp only [minorityExcessSlope, neg_zero, zero_div, Real.exp_zero]
  ring

/-- **Shockley diode law.** With equilibrium minority densities `p_{n0} = n_i²/N_D` and
`n_{p0} = n_i²/N_A`, the law of the junction at both depletion edges, and total current equal to
the sum of the two minority diffusion currents there (no depletion-region recombination),
`J = J_s (e^{qV/kT} − 1)` with `J_s = q n_i² (D_p/(L_p N_D) + D_n/(L_n N_A))`. -/
theorem shockley_diode_law (q kT V ni2 NA ND Dp Lp Dn Ln pn0 np0 pEdge nEdge Δp Δn J : ℝ)
    (hpn0 : pn0 = ni2 / ND) (hnp0 : np0 = ni2 / NA)
    (hLawP : pEdge = pn0 * Real.exp (q * V / kT)) (hLawN : nEdge = np0 * Real.exp (q * V / kT))
    (hExcessP : Δp = pEdge - pn0) (hExcessN : Δn = nEdge - np0)
    (hCurrent : J = -q * Dp * minorityExcessSlope Δp Lp 0 + -q * Dn * minorityExcessSlope Δn Ln 0) :
    J = idealDiodeCurrent (idealDiodeSaturation q ni2 Dp Lp ND Dn Ln NA) q V kT := by
  rw [hCurrent, minorityDiffusionCurrent_eq q Dp Lp pn0 V kT pEdge Δp hLawP hExcessP,
    minorityDiffusionCurrent_eq q Dn Ln np0 V kT nEdge Δn hLawN hExcessN, hpn0, hnp0]
  unfold idealDiodeCurrent idealDiodeSaturation
  ring

/-- The saturation current density is positive when every parameter is. -/
theorem idealDiodeSaturation_pos {q ni2 Dp Lp ND Dn Ln NA : ℝ} (hq : 0 < q) (hni2 : 0 < ni2)
    (hDp : 0 < Dp) (hLp : 0 < Lp) (hND : 0 < ND) (hDn : 0 < Dn) (hLn : 0 < Ln) (hNA : 0 < NA) :
    0 < idealDiodeSaturation q ni2 Dp Lp ND Dn Ln NA := by
  unfold idealDiodeSaturation
  positivity

/-- No current at zero bias. -/
theorem idealDiodeCurrent_zero (Js q kT : ℝ) : idealDiodeCurrent Js q 0 kT = 0 := by
  simp [idealDiodeCurrent]

/-- For `J_s, q, kT > 0` the current density is strictly increasing in the bias. -/
theorem idealDiodeCurrent_strictMono {Js q kT : ℝ} (hJs : 0 < Js) (hq : 0 < q) (hkT : 0 < kT) :
    StrictMono fun V => idealDiodeCurrent Js q V kT := by
  intro a b hab
  have hExp : Real.exp (q * a / kT) < Real.exp (q * b / kT) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hq) hkT)
  unfold idealDiodeCurrent
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hExp 1) hJs

/-- For `q, kT > 0` the current density tends to `−J_s` at large reverse bias. -/
theorem tendsto_idealDiodeCurrent_atBot (Js : ℝ) {q kT : ℝ} (hq : 0 < q) (hkT : 0 < kT) :
    Tendsto (fun V => idealDiodeCurrent Js q V kT) atBot (𝓝 (-Js)) := by
  have hArg : Tendsto (fun V : ℝ => q * V / kT) atBot atBot :=
    (tendsto_id.const_mul_atBot hq).atBot_div_const hkT
  have := ((Real.tendsto_exp_atBot.comp hArg).sub_const 1).const_mul Js
  simpa [idealDiodeCurrent, Function.comp_def] using this

end Coelestis.MaterialsResponse
