import Coelestis.SoftMatter.FreelyJointedChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for PS-07 · Ideal chain statistics

1. **The hypotheses can hold together** (the statements are not vacuous):
   * `freelyJointed_of_indep`: a one-bond chain on the line (`E = ℝ`) whose bond is `+1` or `-1`
     with probability `½` each (a fair coin) satisfies all hypotheses with `b = 1`.
   * `latticeChain_average`: the six directions `±x̂, ±ŷ, ±ẑ` of the simple cubic lattice in
     `EuclideanSpace ℝ (Fin 3)` have unit length and sum to zero.
   * `freelyRotating_meanSq`: a deterministic two-bond chain in the plane (`μ` a point mass) with
     bond vectors `(1, 0)` and `(3/5, 4/5)`, so `b = 1`, `c = cos θ = 3/5`.
   * `freelyRotating_characteristicRatio`: a deterministic infinite chain of orthonormal bonds in
     `ℓ²(ℕ)` realizes `c = 0`, `b = 1` (the freely jointed limit).
2. **Known answers**:
   * the two-bond planar chain: the theorem's formula gives `⟨R²⟩ = 2 (1 + c) = 16/5`, which equals
     the direct value `‖(8/5, 4/5)‖² = 64/25 + 16/25`;
   * the cubic-lattice chain has `⟨R²⟩ = N` (unit bonds), and the six-direction mean is `0`;
   * `C_∞ = 1` for `c = 0` (freely jointed), and `C_∞ = 2` for the tetrahedral value `cos θ = 1/3`
     (polyethylene-like backbone with free rotation).
-/

namespace Coelestis.SoftMatter.Test

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ### Fair-coin one-bond chain on the line -/

/-- The fair coin: probability `½` on each of `true`, `false`. -/
noncomputable def coin : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two, one_div]

/-- The bond `+1` (heads) or `-1` (tails). -/
def coinBond : Fin 1 → Bool → ℝ := fun _ ω => if ω then 1 else -1

lemma coin_map_not : coin.map not = coin := by
  rw [coin, Measure.map_smul, Measure.map_add _ _ measurable_from_top,
    Measure.map_dirac' measurable_from_top, Measure.map_dirac' measurable_from_top]
  all_goals first
    | exact measurable_from_top.aemeasurable
    | simp [add_comm]

/-- Test 1a: the hypotheses of `freelyJointed_of_indep` hold for the fair-coin bond. -/
theorem coin_hypotheses :
    (∀ i, AEStronglyMeasurable (coinBond i) coin) ∧
    (∀ i, ∀ᵐ ω ∂coin, ‖coinBond i ω‖ = 1) ∧
    (∀ i, coin.map (coinBond i) = coin.map (fun ω => -coinBond i ω)) ∧
    (Pairwise fun i j => IndepFun (coinBond i) (coinBond j) coin) := by
  refine ⟨fun i => (measurable_from_top).aestronglyMeasurable, fun i => ?_, fun i => ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω => by cases ω <;> simp [coinBond]
  · have : (fun ω => -coinBond i ω) = coinBond i ∘ not := by
      funext ω; cases ω <;> simp [coinBond]
    rw [this, ← Measure.map_map measurable_from_top measurable_from_top, coin_map_not]
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

example : ∫ ω, ‖∑ i, coinBond i ω‖ ^ 2 ∂coin = (1 : ℕ) * 1 ^ 2 :=
  (freelyJointed_of_indep coinBond 1 coin_hypotheses.1 coin_hypotheses.2.1
    coin_hypotheses.2.2.1 coin_hypotheses.2.2.2).2

/-! ### Simple cubic lattice -/

/-- The six bond directions of the simple cubic lattice. -/
noncomputable def cubic : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
    -EuclideanSpace.single 0 1, -EuclideanSpace.single 1 1, -EuclideanSpace.single 2 1]

lemma cubic_sum : ∑ d, cubic d = 0 := by
  simp [Fin.sum_univ_six, cubic]
  abel

lemma cubic_norm (d : Fin 6) : ‖cubic d‖ = 1 := by
  fin_cases d <;> simp [cubic]

/-- Test 2a: on the cubic lattice with unit bonds, `⟨R⟩ = 0` and `⟨R²⟩ = N`. -/
example (N : ℕ) :
    ((6 : ℝ) ^ N)⁻¹ • ∑ σ : Fin N → Fin 6, ∑ i, cubic (σ i) = 0 ∧
      (∑ σ : Fin N → Fin 6, ‖∑ i, cubic (σ i)‖ ^ 2) / (6 : ℝ) ^ N = N := by
  have h := latticeChain_average cubic 1 cubic_sum cubic_norm N
  simpa using h

/-! ### Two-bond freely rotating chain in the plane -/

/-- Bonds `(1, 0)` and `(3/5, 4/5)`: unit length, `cos θ = 3/5`. -/
noncomputable def planar : Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ => EuclideanSpace.single 0 1,
    fun _ => (3 / 5 : ℝ) • EuclideanSpace.single 0 1 + (4 / 5 : ℝ) • EuclideanSpace.single 1 1]

lemma planar_norm :
    ‖(3 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (4 / 5 : ℝ) • EuclideanSpace.single 1 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two, PiLp.single_apply]
  norm_num

lemma planar_corr (i j : Fin 2) :
    ∫ ω, ⟪planar i ω, planar j ω⟫ ∂(Measure.dirac ()) =
      1 ^ 2 * (3 / 5 : ℝ) ^ Int.natAbs ((i : ℤ) - j) := by
  rw [integral_dirac]
  fin_cases i <;> fin_cases j <;>
    simp [planar, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, planar_norm]

lemma planar_int (i j : Fin 2) :
    Integrable (fun ω => ⟪planar i ω, planar j ω⟫) (Measure.dirac ()) :=
  Integrable.of_finite

/-- Test 1c and 2b: the formula gives `16/5`, the direct computation gives `16/5`. -/
example : ∫ ω, ‖∑ i, planar i ω‖ ^ 2 ∂(Measure.dirac ()) = 16 / 5 := by
  rw [freelyRotating_meanSq planar 1 (3 / 5) (by norm_num) planar_int planar_corr]
  norm_num

example : ‖∑ i, planar i ()‖ ^ 2 = 16 / 5 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, planar, PiLp.single_apply]
  norm_num

/-! ### Infinite orthonormal chain (`c = 0`) -/

/-- Bond `i` is the `i`-th unit vector of `ℓ²(ℕ)`. -/
noncomputable def orthoBond : ℕ → Unit → lp (fun _ : ℕ => ℝ) 2 :=
  fun i _ => lp.single 2 i (1 : ℝ)

lemma orthoBond_corr (i j : ℕ) :
    ∫ ω, ⟪orthoBond i ω, orthoBond j ω⟫ ∂(Measure.dirac ()) =
      1 ^ 2 * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - j) := by
  rw [integral_dirac]
  simp only [orthoBond, lp.inner_single_left, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have : Int.natAbs ((i : ℤ) - j) ≠ 0 := by omega
    simp [Ne.symm hij, zero_pow this]

/-- Test 1d: the characteristic-ratio theorem applies to the orthonormal chain, `C_∞ = 1`. -/
example : Tendsto (fun N : ℕ =>
    (∫ ω, ‖∑ i ∈ Finset.range N, orthoBond i ω‖ ^ 2 ∂(Measure.dirac ())) / (N * 1 ^ 2))
    atTop (𝓝 1) := by
  have h := freelyRotating_characteristicRatio orthoBond 1 0 one_ne_zero (by norm_num)
    (fun i j => Integrable.of_finite) orthoBond_corr
  simpa using h

/-- Test 2c: the tetrahedral bond angle (`cos θ = 1/3`) gives `C_∞ = 2`. -/
example : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num

end Coelestis.SoftMatter.Test
