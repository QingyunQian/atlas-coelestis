import Papers.FrumkinMultistationarity.Defs
import Papers.FrumkinMultistationarity.Monostability
import Papers.FrumkinMultistationarity.Bifurcation
import Papers.FrumkinMultistationarity.WitnessA6Eta0

namespace Papers.FrumkinMultistationarity

open ChemPaperLib.Dynamics ChemPaperLib.SurfaceAndCatalysis

open Set Filter Matrix
open scoped BigOperators Topology Matrix

noncomputable section

theorem frumkin_monostable_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.transpose = G) :
    FrumkinMonostableMatrix G ↔
      ∀ b : Fin n → ℝ, ∃! θ, ReducedOpenSimplex θ ∧ frumkinPhi G θ = b :=
  Monostability.frumkin_monostable_iff G hG

theorem frumkin_network_global_convergence {n m : ℕ}
    (net : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m)
    (hG : FrumkinMonostableMatrix net.G) (η : ℝ) :
    (∃! θStar, ReducedOpenSimplex θStar ∧ frumkinVF net η θStar = 0) ∧
    (∃ θStar, ReducedOpenSimplex θStar ∧
      UniquelyGloballyConvergesTo {θ | ReducedClosedSimplex θ} (frumkinVF net η) θStar) ∧
    (∀ θ₀, ReducedClosedSimplex θ₀ → ∀ θ,
      IsGlobalForwardSolution (frumkinVF net η) θ₀ θ →
      ∀ t ≥ 0, ReducedClosedSimplex (θ t)) ∧
    (∃! j : ℝ, ∃ θStar, ReducedOpenSimplex θStar ∧
      frumkinVF net η θStar = 0 ∧ frumkinCurrent net η θStar = j) :=
  Monostability.frumkin_network_global_convergence net hm hG η

theorem twoIntermJac_is_derivative (a η : ℝ) (θ v : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => twoIntermVF a η (θ + t • v))
      (twoIntermJac a η θ *ᵥ v) 0 :=
  Bifurcation.twoIntermJac_is_derivative a η θ v

theorem twoInterm_cycle_affinity (a η : ℝ) (θ : Fin 2 → ℝ)
    (hθ : ReducedOpenSimplex θ) :
    twoIntermCycleAffinity a η θ = Real.log 9 + η ∧
      (twoIntermCycleAffinity a η θ ≠ 0 ↔ η ≠ -Real.log 9) :=
  Bifurcation.twoInterm_cycle_affinity a η θ hθ

theorem twoInterm_network_identification (a η : ℝ) (θ : Fin 2 → ℝ) :
    frumkinVF (twoIntermNetwork a) η θ = twoIntermVF a η θ ∧
      frumkinCurrent (twoIntermNetwork a) η θ = twoIntermCurrent a η θ :=
  Bifurcation.twoInterm_network_identification a η θ

theorem twoInterm_matrix_threshold (a : ℝ) :
    FrumkinMonostableMatrix (twoIntermG a) ↔ a ≤ 4 :=
  Bifurcation.twoInterm_matrix_threshold a

theorem twoInterm_steady_state_iff (a η : ℝ) (θ : Fin 2 → ℝ) :
    (ReducedOpenSimplex θ ∧ twoIntermVF a η θ = 0) ↔
      (0 < θ 0 ∧ θ 0 < 1 ∧ θ = twoIntermState (θ 0) ∧
        hFold a (θ 0) = η / 2 - 3) :=
  Bifurcation.twoInterm_steady_state_iff a η θ

theorem twoInterm_monostable_of_le_four {a : ℝ} (ha : 0 ≤ a) (ha4 : a ≤ 4) :
    ∀ η : ℝ, ∃! θ, ReducedOpenSimplex θ ∧ twoIntermVF a η θ = 0 :=
  Bifurcation.twoInterm_monostable_of_le_four ha ha4

theorem twoInterm_global_convergence_of_le_four {a : ℝ} (ha : 0 ≤ a) (ha4 : a ≤ 4)
    (η : ℝ) :
    ∃ θStar, ReducedOpenSimplex θStar ∧
      UniquelyGloballyConvergesTo {θ | ReducedClosedSimplex θ} (twoIntermVF a η) θStar ∧
      (∀ θ₀, ReducedClosedSimplex θ₀ → ∀ θ,
        IsGlobalForwardSolution (twoIntermVF a η) θ₀ θ →
        ∀ t ≥ 0, ReducedClosedSimplex (θ t)) ∧
      (∀ θ, ReducedOpenSimplex θ → twoIntermVF a η θ = 0 →
        twoIntermCurrent a η θ = twoIntermCurrent a η θStar) :=
  Bifurcation.twoInterm_global_convergence_of_le_four ha ha4 η

theorem twoInterm_tristable_window_of_gt_four {a : ℝ} (ha : 4 < a) :
    (∀ η : ℝ, foldEtaLower a < η ∧ η < foldEtaUpper a →
      ∃ θ₁ θ₂ θ₃ : Fin 2 → ℝ,
        HasExactlyThreeOpenSteadyStates a η θ₁ θ₂ θ₃ ∧
        θ₁ 0 < θ₂ 0 ∧ θ₂ 0 < θ₃ 0 ∧
        IsStableNode (twoIntermJac a η θ₁) ∧
        Matrix.det (twoIntermJac a η θ₂) < 0 ∧
        IsStableNode (twoIntermJac a η θ₃)) ∧
    foldEtaLower a < foldEtaUpper a ∧
    IsNondegenerateSaddleNode a (foldEtaLower a) (twoIntermState (foldXPlus a)) ∧
    IsNondegenerateSaddleNode a (foldEtaUpper a) (twoIntermState (foldXMinus a)) :=
  Bifurcation.twoInterm_tristable_window_of_gt_four ha

theorem twoInterm_witness_a6_eta0 :
    ∃ θ₁ θ₂ θ₃ : Fin 2 → ℝ,
      HasExactlyThreeOpenSteadyStates 6 0 θ₁ θ₂ θ₃ ∧
      θ₂ = ![(1 / 2 : ℝ), 1 / 4] ∧
      Matrix.trace (twoIntermJac 6 0 θ₂) = -2 ∧
      Matrix.det (twoIntermJac 6 0 θ₂) = -2 ∧
      (1 / 16 : ℝ) < θ₁ 0 ∧ θ₁ 0 < 1 / 12 ∧
      IsStableNode (twoIntermJac 6 0 θ₁) ∧
      (1 / 32 : ℝ) < twoIntermCurrent 6 0 θ₁ ∧ twoIntermCurrent 6 0 θ₁ < 1 / 24 ∧
      (11 / 12 : ℝ) < θ₃ 0 ∧ θ₃ 0 < 15 / 16 ∧
      IsStableNode (twoIntermJac 6 0 θ₃) ∧
      (11 / 24 : ℝ) < twoIntermCurrent 6 0 θ₃ ∧ twoIntermCurrent 6 0 θ₃ < 15 / 32 :=
  WitnessA6Eta0.twoInterm_witness_a6_eta0

end
end Papers.FrumkinMultistationarity
