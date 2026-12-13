import Papers.ComplexBalancedGAC.Defs
import Papers.ComplexBalancedGAC.MassActionODE
import Papers.ComplexBalancedGAC.SingleLinkageGAC
import Papers.ComplexBalancedGAC.WiufExclusion
import Papers.ComplexBalancedGAC.WiufMainTheorem
import Papers.ComplexBalancedGAC.GeneralGAC

namespace Papers.ComplexBalancedGAC

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics

open scoped BigOperators Topology
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- Anderson (2011), GAC for a single linkage class.
The witness `c` may lie in a different compatibility class from `x₀`. -/
theorem single_linkage_complex_balanced_gac (N : ReactionNetwork S C R)
    (k : Rates R) (x₀ : S → ℝ)
    (hk : PosRates k) (hlink : N.IsSingleLinkageClass)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀) :
    ComplexBalancedGACAt N k x₀ :=
  SingleLinkageGAC.single_linkage_gac_of_global_positive_solution N k x₀ hk hlink hcb
    (MassActionODE.exists_global_pos_solution_of_complexBalanced N k x₀ hk hcb hx₀)

/-- Wiuf (2026), Theorem 7.2 (`thm:GAC`).
`RealisableSiphon` already includes nonemptiness, the siphon property, and an
exact zero-set witness in the closure of the positive compatibility class. -/
theorem wiuf_2026_complex_balanced_gac (N : ReactionNetwork S C R)
    (k : Rates R) (x₀ : S → ℝ)
    (hk : PosRates k) (hwr : N.IsWeaklyReversible)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀)
    (hfaces : ∀ σ : Finset S, N.RealisableSiphon x₀ σ →
      N.S0Subspace σ = N.SblindSubspace σ ∧ WiufDiamondCondition N σ) :
    ComplexBalancedGACAt N k x₀ :=
  WiufMainTheorem.wiuf_2026_complex_balanced_gac N k x₀ hk hwr hcb hx₀ hfaces

/-- Wiuf (2026), Theorem 1.2 (`thm:boundary`).
The eventual positive lower bound states positive extended liminf without the
boundedness side conditions of real-valued `Filter.liminf`. No convergence of
vanishing coordinates, realisability, or original-network complex balance is assumed.
In particular, no subsequence tending to infinity can have its σ-coordinates
converge to zero. The norm is the finite-product norm used by Mathlib. -/
theorem wiuf_2026_local_boundary_exclusion (N : ReactionNetwork S C R)
    (k : Rates R) (σ : Finset S) (x₀ : S → ℝ) (x : ℝ → S → ℝ)
    (b : {i : S // i ∉ σ} → ℝ)
    (hk : PosRates k) (hwr : N.IsWeaklyReversible)
    (hne : σ.Nonempty) (hsiphon : N.IsSiphon σ)
    (hsol : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hpos : ∀ t ≥ 0, IsPos (x t)) (hb : IsPos b)
    (hsurvive : Filter.Tendsto (fun t i => x t i.val) Filter.atTop (𝓝 b))
    (hfrozen : ∃ c : σ → ℝ, IsPos c ∧
      (N.embeddedNetwork σ).IsComplexBalanced (N.embeddedRates σ k b) c)
    (hdiamond : WiufDiamondCondition N σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ t ≥ T, ε ≤ ‖(fun i : σ => x t i.val)‖ :=
  WiufExclusion.wiuf_2026_local_boundary_exclusion N k σ x₀ x b hk hwr hne hsiphon
    hsol hpos hb hsurvive hfrozen hdiamond

theorem general_complex_balanced_gac (N : ReactionNetwork S C R)
    (k : Rates R) (x₀ : S → ℝ) (hk : PosRates k)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀) :
    ComplexBalancedGACAt N k x₀ :=
  GeneralGAC.general_complex_balanced_gac N k x₀ hk hcb hx₀

end
end Papers.ComplexBalancedGAC
