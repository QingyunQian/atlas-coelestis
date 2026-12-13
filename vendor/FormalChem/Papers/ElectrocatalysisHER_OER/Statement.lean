import Papers.ElectrocatalysisHER_OER.Defs
import Papers.ElectrocatalysisHER_OER.HER
import Papers.ElectrocatalysisHER_OER.OERConvergence
import Papers.ElectrocatalysisHER_OER.OERMonotonicity

namespace Papers.ElectrocatalysisHER_OER

open ChemPaperLib.Dynamics ChemPaperLib.SurfaceAndCatalysis ChemPaperLib.Electrochemistry ChemPaperLib.Thermodynamics

open Set
open scoped BigOperators
noncomputable section

/-- The projected path solves the scalar ODE and its lift recovers both coordinates.
The equivalence also applies directly to the lift of any scalar path. -/
theorem vht_2d_equiv_1d (r : VHTRates) (θ₀ : Fin 2 → ℝ) (θ : ℝ → Fin 2 → ℝ) :
    (IsGlobalForwardSolution (vhtVF2D r) θ₀ θ ∧
      ∀ t ≥ 0, ClosedSimplex (Fin 2) (θ t)) ↔
    (vhtForwardSolution r (θ₀ 1) (fun t => θ t 1) ∧
      (∀ t ≥ 0, θ t 1 ∈ Icc (0 : ℝ) 1) ∧ θ₀ = vhtLift (θ₀ 1) ∧
      EqOn θ (fun t => vhtLift (θ t 1)) (Ici 0)) :=
  HER.vht_2d_equiv_1d r θ₀ θ

theorem vht_existsUnique_ness_and_exp_convergence (r : VHTRates) (hr : r.Inward) :
    let s := vhtSteady r
    0 < vhtDecayRate r ∧ s ∈ Ioo (0 : ℝ) 1 ∧ vhtRHS1D r s = 0 ∧
    (∀ z ∈ Icc (0 : ℝ) 1, vhtRHS1D r z = 0 → z = s) ∧
    ∀ h₀ ∈ Icc (0 : ℝ) 1, ∃ h, vhtForwardSolution r h₀ h ∧
      (∀ g, vhtForwardSolution r h₀ g → EqOn g h (Ici 0)) ∧
      (∀ t ≥ 0, h t ∈ Icc (0 : ℝ) 1) ∧ (∀ t > 0, h t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ≥ 0, |h t - s| ≤ |h₀ - s| * Real.exp (-vhtDecayRate r * t) :=
  HER.vht_existsUnique_ness_and_exp_convergence r hr

theorem vht_ness_nonzero_current_of_overpotential (p : VHTBVParams)
    (hc : p.ThermodynamicallyConsistent) (η : ℝ) (hη : η ≠ 0) :
    let u := -p.f * η
    let r := p.ratesAtDrive u
    let s := vhtSteady r
    ¬ vhtDetailedBalance r s ∧
    0 < (vhtKinetics r (p.ratesAtDrive_pos u)).entropyProduction (vhtLift s) ∧
    vhtSteadyCurrent p u ≠ 0 ∧ η * vhtSteadyCurrent p u < 0 :=
  HER.vht_ness_nonzero_current_of_overpotential p hc η hη

theorem vht_no_wegscheider_zero_current_counterexample :
    let r : VHTRates := ⟨3, 1, 1, 3, 5, 1⟩
    let h : ℝ := 1 / 2
    r.Pos ∧ (r.kV / r.kmV) * (r.kT / r.kmT) ≠ r.kH / r.kmH ∧
    vhtRHS1D r h = 0 ∧ vhtFlux r (vhtLift h) = ![1, -1, 1] ∧
    ¬ vhtDetailedBalance r h ∧ vhtCurrent r h = 0 :=
  HER.vht_no_wegscheider_zero_current_counterexample

theorem vht_polarization_strictMono (p : VHTBVParams) :
    (∀ u, ∃ d > 0, HasDerivAt (vhtSteadyCurrent p) d u) ∧ StrictMono (vhtSteadyCurrent p) :=
  HER.vht_polarization_strictMono p

theorem oer_existsUnique_steady_and_exp_convergence (u v : Fin 4 → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    let π := oerSteady u v
    let γ := oerDecayRate u v
    0 < γ ∧ OpenSimplex (Fin 4) π ∧ ClosedSimplex (Fin 4) π ∧ oerVF u v π = 0 ∧
    (∀ i, oerEdgeFlux u v π i = oerNetFlux u v) ∧
    (∀ z, ClosedSimplex (Fin 4) z → oerVF u v z = 0 → z = π) ∧
    ∀ θ₀, ClosedSimplex (Fin 4) θ₀ → ∃ θ, IsGlobalForwardSolution (oerVF u v) θ₀ θ ∧
      (∀ y, IsGlobalForwardSolution (oerVF u v) θ₀ y → EqOn y θ (Ici 0)) ∧
      ∀ t ≥ 0, ClosedSimplex (Fin 4) (θ t) ∧
        oerChiSq π (θ t) ≤ oerChiSq π θ₀ * Real.exp (-2 * γ * t) ∧
        oerL1 π (θ t) ≤ Real.sqrt (oerChiSq π θ₀) * Real.exp (-γ * t) :=
  OERConvergence.oer_existsUnique_steady_and_exp_convergence u v hu hv

theorem oer_polarization_strictMono_of_alpha_mem_Icc (p : OERBVParams)
    (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1) :
    (∀ η, ∃ d > 0, HasDerivAt (oerNetFluxBV p) d η) ∧ StrictMono (oerNetFluxBV p) :=
  OERMonotonicity.oer_polarization_strictMono_of_alpha_mem_Icc p hα

theorem oer_polarization_ndc_of_alpha_not_mem_Icc (p : OERBVParams)
    (hα : ∃ i, p.α i < 0 ∨ 1 < p.α i) :
    ∃ η : ℝ, ∃ d < 0, HasDerivAt (oerNetFluxBV p) d η :=
  OERMonotonicity.oer_polarization_ndc_of_alpha_not_mem_Icc p hα

end
end Papers.ElectrocatalysisHER_OER
