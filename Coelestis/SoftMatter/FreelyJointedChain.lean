import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# PS-07 · Ideal chain statistics: freely jointed and freely rotating chains (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/FreelyJointedChain.lean`, under the
same names; see that file for the theory, the setting and what is not covered.

Proof sketch:
1. `‖∑ᵢ rᵢ‖² = ∑ᵢ ∑ⱼ ⟪rᵢ, rⱼ⟫` pointwise, and the integral of a finite sum is the sum of the
   integrals: this gives `⟨‖R‖²⟩ = ∑ᵢⱼ ⟨⟪rᵢ, rⱼ⟫⟩`. With `δᵢⱼ b²` correlations only the `N`
   diagonal terms survive.
2. Freely jointed chain from independence: bonds of length `b` are bounded, hence integrable;
   inversion symmetry gives `⟨rᵢ⟩ = ⟨-rᵢ⟩`, so `⟨rᵢ⟩ = 0`; for `i ≠ j` Mathlib's
   `IndepFun.integral_bilin` applied to the inner product gives `⟨⟪rᵢ, rⱼ⟫⟩ = ⟪⟨rᵢ⟩, ⟨rⱼ⟩⟫ = 0`,
   and `⟨⟪rᵢ, rᵢ⟫⟩ = b²`.
3. Lattice model: for `i ≠ j`, splitting a conformation `σ` into its `j`-th bond and the rest
   (`Equiv.piSplitAt`) turns `∑_σ ⟪e(σᵢ), e(σⱼ)⟫` into `∑_rest ⟪e(σᵢ), ∑_d e d⟫ = 0`.
4. Freely rotating chain: `S(N) = ∑_{i,j<N} c^|i-j|` satisfies `S(N+1) = S(N) + 1 + 2 ∑_{i<N} c^(N-i)`
   and `(1 - c) ∑_{i<N} c^(N-i) = c (1 - c^N)`; induction gives the closed form. Dividing by `N b²`
   leaves `(1 + c)/(1 - c) - 2c/(1 - c)² · (1 - c^N)/N`, and `c^N → 0`, `1/N → 0`.

Catalogue id PS-07 (propositions PS-07.1–PS-07.7).
-/

namespace Coelestis.SoftMatter

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mean end-to-end vector vanishes.** If every bond vector `r i` of a chain of `N` bonds is
integrable with mean zero, the end-to-end vector `R = ∑ᵢ rᵢ` has mean zero: `⟨R⟩ = 0`. -/
theorem endToEnd_mean_eq_zero [CompleteSpace E] {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i, Integrable (r i) μ) (hmean : ∀ i, ∫ ω, r i ω ∂μ = 0) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 := by
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp [hmean]

/-- **Mean-square end-to-end distance as a sum of bond correlations.** For any chain of `N` bonds
whose pair products `⟪rᵢ, rⱼ⟫` are integrable, `⟨‖R‖²⟩ = ∑ᵢ ∑ⱼ ⟨⟪rᵢ, rⱼ⟫⟩`. -/
theorem endToEnd_meanSq_eq_sum_correlations {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = ∑ i, ∑ j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ := by
  have h : ∀ ω, ‖∑ i, r i ω‖ ^ 2 = ∑ i, ∑ j, ⟪r i ω, r j ω⟫ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hint i j)]

/-- **Freely jointed chain, `⟨R²⟩ = N b²` (uncorrelated bonds).** If the bond correlations are
`⟨⟪rᵢ, rⱼ⟫⟩ = b²` for `i = j` and `0` for `i ≠ j`, then `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  rw [endToEnd_meanSq_eq_sum_correlations r hint]
  simp [hcorr]

/-- **Freely jointed chain from independent, randomly oriented bonds.** On a probability space,
let the `N` bond vectors be a.e. strongly measurable, of length `b` almost surely, pairwise
independent, and each distributed symmetrically under inversion `r ↦ -r` (as for a uniformly
oriented bond). Then `⟨R⟩ = 0` and `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_of_indep [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (r i) μ)
    (hlen : ∀ i, ∀ᵐ ω ∂μ, ‖r i ω‖ = b)
    (hsymm : ∀ i, μ.map (r i) = μ.map (fun ω => -r i ω))
    (hindep : Pairwise fun i j => IndepFun (r i) (r j) μ) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 ∧ ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  have hint : ∀ i, Integrable (r i) μ := fun i =>
    Integrable.of_bound (hmeas i) b ((hlen i).mono fun ω h => h.le)
  have hmean : ∀ i, ∫ ω, r i ω ∂μ = 0 := by
    intro i
    have hm : AEMeasurable (r i) μ := (hmeas i).aemeasurable
    have hm' : AEMeasurable (fun ω => -r i ω) μ := hm.neg
    have h1 : ∫ ω, r i ω ∂μ = ∫ x, x ∂(μ.map (r i)) :=
      (integral_map hm (hmeas i).aestronglyMeasurable_id_map).symm
    have h2 : ∫ x, x ∂(μ.map (fun ω => -r i ω)) = ∫ ω, -r i ω ∂μ :=
      integral_map hm' (hmeas i).neg.aestronglyMeasurable_id_map
    rw [hsymm i] at h1
    rw [h2, integral_neg] at h1
    have : (2 : ℝ) • ∫ ω, r i ω ∂μ = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; simp
    simpa using this
  have hint2 : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ := by
    intro i j
    refine Integrable.of_bound ((hmeas i).inner (hmeas j)) (b * b) ?_
    filter_upwards [hlen i, hlen j] with ω hi hj
    rw [Real.norm_eq_abs]
    calc |⟪r i ω, r j ω⟫| ≤ ‖r i ω‖ * ‖r j ω‖ := abs_real_inner_le_norm _ _
      _ = b * b := by rw [hi, hj]
  refine ⟨endToEnd_mean_eq_zero r hint hmean, freelyJointed_meanSq r b hint2 ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have : (fun ω => ⟪r i ω, r i ω⟫) =ᵐ[μ] fun _ => b ^ 2 := by
      filter_upwards [hlen i] with ω h
      rw [real_inner_self_eq_norm_sq, h]
    rw [integral_congr_ae this]
    simp
  · simp only [hij, ite_false]
    have := (hindep hij).integral_bilin (hint i) (hint j) (innerSL ℝ)
    rw [hmean i, hmean j] at this
    simp only [map_zero] at this
    rw [← this]
    rfl

/- Auxiliary: `(∑_{i<N} c^(N-i)) (1-c) = c (1 - c^N)`. -/
private lemma geom_tail (c : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, c ^ (N - i)) * (1 - c) = c * (1 - c ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one]
    have : ∑ i ∈ Finset.range n, c ^ (n + 1 - i) = c * ∑ i ∈ Finset.range n, c ^ (n - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
    rw [this]
    linear_combination c * ih

private lemma natAbs_sub_eq (i N : ℕ) (h : i ≤ N) : Int.natAbs ((i : ℤ) - N) = N - i := by
  omega

private lemma natAbs_sub_eq' (i N : ℕ) (h : i ≤ N) : Int.natAbs ((N : ℤ) - i) = N - i := by
  omega

/- Auxiliary: the double sum `∑_{i,j<N} c^|i-j|` in closed form. -/
private lemma sum_corr_range (c : ℝ) (hc : c ≠ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c ^ Int.natAbs ((i : ℤ) - j) =
      N * (1 + c) / (1 - c) - 2 * c * (1 - c ^ N) / (1 - c) ^ 2 := by
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  induction N with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ i ∈ Finset.range n, c ^ Int.natAbs ((i : ℤ) - n) =
        ∑ i ∈ Finset.range n, c ^ (n - i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [natAbs_sub_eq i n (Finset.mem_range.mp hi).le]
    have hcol : ∑ j ∈ Finset.range n, c ^ Int.natAbs ((n : ℤ) - j) =
        ∑ i ∈ Finset.range n, c ^ (n - i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [natAbs_sub_eq' i n (Finset.mem_range.mp hi).le]
    have hsplit : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c ^ Int.natAbs ((i : ℤ) - j) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c ^ Int.natAbs ((i : ℤ) - j)) +
          2 * ∑ i ∈ Finset.range n, c ^ (n - i) + 1 := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ (n := n)]
      rw [Finset.sum_add_distrib, hrow, hcol]
      simp; ring
    have hg := geom_tail c n
    have hg' : ∑ i ∈ Finset.range n, c ^ (n - i) = c * (1 - c ^ n) / (1 - c) := by
      field_simp; linear_combination hg
    rw [hsplit, ih, hg']
    field_simp
    push_cast
    ring

/-- **Freely rotating chain, exact finite-`N` result.** If the bond correlations decay as
`⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|` with `c ≠ 1` (for the freely rotating chain `c = cos θ`), then
`⟨‖R‖²⟩ = N b² (1 + c)/(1 - c) - 2 b² c (1 - c^N)/(1 - c)²`. -/
theorem freelyRotating_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b c : ℝ)
    (hc : c ≠ 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ =
      N * b ^ 2 * (1 + c) / (1 - c) - 2 * b ^ 2 * c * (1 - c ^ N) / (1 - c) ^ 2 := by
  rw [endToEnd_meanSq_eq_sum_correlations r hint]
  simp_rw [hcorr, ← Finset.mul_sum]
  have h := sum_corr_range c hc N
  rw [Finset.sum_range (fun i => ∑ j ∈ Finset.range N, c ^ Int.natAbs ((i : ℤ) - j))] at h
  simp_rw [Finset.sum_range (fun j => c ^ Int.natAbs (((_ : ℕ) : ℤ) - j))] at h
  rw [h]
  ring

/-- **Freely rotating chain, characteristic ratio `C_∞ = (1 + c)/(1 - c)`.** For an infinite
sequence of bonds with `⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|`, `b ≠ 0` and `|c| < 1`, the characteristic ratio
`C_N = ⟨‖R_N‖²⟩/(N b²)` of the first `N` bonds tends to `(1 + c)/(1 - c)` as `N → ∞`. -/
theorem freelyRotating_characteristicRatio {μ : Measure Ω} (r : ℕ → Ω → E) (b c : ℝ)
    (hb : b ≠ 0) (hc : |c| < 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j : ℕ, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    Tendsto (fun N : ℕ => (∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ) / (N * b ^ 2))
      atTop (𝓝 ((1 + c) / (1 - c))) := by
  have hc1 : c ≠ 1 := by intro h; rw [h] at hc; norm_num at hc
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have key : ∀ N : ℕ, 1 ≤ N → (∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ) / (N * b ^ 2) =
      (1 + c) / (1 - c) - 2 * c / (1 - c) ^ 2 * ((1 - c ^ N) * (1 / (N : ℝ))) := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h := freelyRotating_meanSq (μ := μ) (N := N) (fun i : Fin N => r i) b c hc1
      (fun i j => hint i j) (fun i j => hcorr i j)
    have hsum : ∀ ω, ∑ i ∈ Finset.range N, r i ω = ∑ i : Fin N, r i ω := fun ω =>
      (Fin.sum_univ_eq_sum_range (fun i => r i ω) N).symm
    simp_rw [hsum, h]
    field_simp
  have hpow : Tendsto (fun N : ℕ => c ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc
  have hlim : Tendsto (fun N : ℕ =>
      (1 + c) / (1 - c) - 2 * c / (1 - c) ^ 2 * ((1 - c ^ N) * (1 / (N : ℝ))))
      atTop (𝓝 ((1 + c) / (1 - c) - 2 * c / (1 - c) ^ 2 * ((1 - 0) * 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub hpow).mul tendsto_one_div_atTop_nhds_zero_nat))
  simp only [sub_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (key N hN).symm

private lemma lattice_cross_sum {D : Type*} [Fintype D] (e : D → E) (hsum : ∑ d, e d = 0)
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∑ σ : Fin N → D, ⟪e (σ i), e (σ j)⟫ = 0 := by
  classical
  rw [← (Equiv.piSplitAt j (fun _ => D)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have : ∀ a : D, (Equiv.piSplitAt j (fun _ => D)).symm (a, τ) i = τ ⟨i, hij⟩ := fun a => by
    simp [Equiv.piSplitAt, hij]
  have h2 : ∀ a : D, (Equiv.piSplitAt j (fun _ => D)).symm (a, τ) j = a := fun a => by
    simp [Equiv.piSplitAt]
  simp_rw [this, h2, ← inner_sum, hsum, inner_zero_right]

omit [InnerProductSpace ℝ E] in
private lemma lattice_single_sum {D : Type*} [Fintype D] (e : D → E) (hsum : ∑ d, e d = 0)
    {N : ℕ} (i : Fin N) : ∑ σ : Fin N → D, e (σ i) = 0 := by
  classical
  rw [← (Equiv.piSplitAt i (fun _ => D)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h2 : ∀ a : D, (Equiv.piSplitAt i (fun _ => D)).symm (a, τ) i = a := fun a => by
    simp [Equiv.piSplitAt]
  simp_rw [h2, hsum]

/-- **Discrete freely jointed chain (lattice model).** Each bond takes one of finitely many
directions `e d` (`d : D`), all of length `b` and summing to zero (e.g. the six directions
`±b x̂, ±b ŷ, ±b ẑ` of the simple cubic lattice). Averaged with equal weight over all `|D|^N`
conformations of `N` bonds, the end-to-end vector has mean `0` and mean square `N b²`. -/
theorem latticeChain_average {D : Type*} [Fintype D] [Nonempty D] (e : D → E) (b : ℝ)
    (hsum : ∑ d, e d = 0) (hlen : ∀ d, ‖e d‖ = b) (N : ℕ) :
    ((Fintype.card D : ℝ) ^ N)⁻¹ • ∑ σ : Fin N → D, ∑ i, e (σ i) = 0 ∧
      (∑ σ : Fin N → D, ‖∑ i, e (σ i)‖ ^ 2) / (Fintype.card D : ℝ) ^ N = N * b ^ 2 := by
  constructor
  · rw [Finset.sum_comm]
    simp [lattice_single_sum e hsum]
  · have hD : (Fintype.card D : ℝ) ^ N ≠ 0 := by positivity
    have h : ∀ σ : Fin N → D, ‖∑ i, e (σ i)‖ ^ 2 = ∑ i, ∑ j, ⟪e (σ i), e (σ j)⟫ := by
      intro σ
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
    simp_rw [h]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → D)))]
    have hterm : ∀ i j : Fin N, ∑ σ : Fin N → D, ⟪e (σ i), e (σ j)⟫ =
        if i = j then (Fintype.card D : ℝ) ^ N * b ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [hlen]
      · simp [hij, lattice_cross_sum e hsum hij]
    simp_rw [hterm]
    simp
    field_simp

end Coelestis.SoftMatter
