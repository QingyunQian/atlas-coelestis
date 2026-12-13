import Coelestis.SoftMatter.FreelyJointedChain
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lattice random walk: ⟨r²⟩ = 2 d D t with D = Γ a²/(2d) (DD-05) (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/LatticeRandomWalk.lean`, under
the same names; see that file for the theory, the setting and what is not covered.

Proof sketch:
1. `±a eᵢ` cancel in pairs; `‖single i (±a)‖ = |a|`.
2. Discrete time: PS-07's `Coelestis.SoftMatter.latticeChain_average` applied to the `2d`
   directions (which are a finite direction set with zero sum and constant length) gives
   `⟨Xₙ⟩ = 0`, `⟨|Xₙ|²⟩ = n a²`; PS-07's `freelyJointed_of_indep` gives the measure-theoretic form.
3. Per axis: relabelling the axes by the transposition `(i j)` is a bijection of jump sequences,
   so `∑_σ xᵢ(σ)²` does not depend on `i`; summing over the `d` axes gives `∑_σ |X(σ)|²`, hence
   `⟨xᵢ²⟩ = n a²/d`.
4. Continuous time: the Poisson mean `∑ₙ e^{-r} rⁿ/n! · n = r` follows from Mathlib's
   `hasSum_one_poissonMeasure` by an index shift; Mathlib's `integral_poissonMeasure` turns the
   Poisson average into this series, and `Γ a² t = 2 d (Γ a²/(2d)) t` is algebra.

Catalogue id DD-05.
-/

namespace Coelestis.DefectsDiffusion

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

set_option autoImplicit false

/-- The `2d` nearest-neighbour jump vectors `±a eᵢ` of the simple cubic lattice in `ℝ^d`:
`(i, true) ↦ +a eᵢ` and `(i, false) ↦ −a eᵢ`. -/
noncomputable def nnJump (d : ℕ) (a : ℝ) (p : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single p.1 (if p.2 then a else -a)

/-- Mean displacement after `n` jumps: the average of `Xₙ = ∑ₖ e(σₖ)` over the `(2d)^n`
equally likely jump sequences `σ`. -/
noncomputable def walkMean (d : ℕ) (a : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((2 * d : ℝ) ^ n)⁻¹ • ∑ σ : Fin n → Fin d × Bool, ∑ k, nnJump d a (σ k)

/-- Mean-square displacement `⟨|Xₙ|²⟩` after `n` jumps, averaged over the `(2d)^n` equally
likely jump sequences. -/
noncomputable def walkMeanSq (d : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  (∑ σ : Fin n → Fin d × Bool, ‖∑ k, nnJump d a (σ k)‖ ^ 2) / (2 * d : ℝ) ^ n

/-- Mean-square displacement `⟨xᵢ²⟩` along axis `i` after `n` jumps. -/
noncomputable def walkAxisMeanSq (d : ℕ) (a : ℝ) (n : ℕ) (i : Fin d) : ℝ :=
  (∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) i) ^ 2) / (2 * d : ℝ) ^ n

/-- Diffusion coefficient `D = Γ a²/(2d)` of a walk with total jump rate `Γ` and jump length `a`
in `d` dimensions. -/
noncomputable def diffusionCoeff (d : ℕ) (Γ a : ℝ) : ℝ := Γ * a ^ 2 / (2 * d)

/-- Mean-square displacement at time `t` for total jump rate `Γ`: the `n`-jump value
`walkMeanSq d a n` averaged over a Poisson number `n` of jumps with mean `Γ t`. -/
noncomputable def poissonMeanSq (d : ℕ) (a : ℝ) (Γ t : ℝ≥0) : ℝ :=
  ∫ n, walkMeanSq d a n ∂(poissonMeasure (Γ * t))

/-- Per-axis mean-square displacement at time `t`, Poisson-averaged as in `poissonMeanSq`. -/
noncomputable def poissonAxisMeanSq (d : ℕ) (a : ℝ) (Γ t : ℝ≥0) (i : Fin d) : ℝ :=
  ∫ n, walkAxisMeanSq d a n i ∂(poissonMeasure (Γ * t))

/-- **The nearest-neighbour jump vectors sum to zero**: `∑ₚ e(p) = 0`. -/
theorem sum_nnJump (d : ℕ) (a : ℝ) : ∑ p, nnJump d a p = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [nnJump, ← PiLp.single_add]

/-- **Every nearest-neighbour jump has length `|a|`.** -/
theorem norm_nnJump (d : ℕ) (a : ℝ) (p : Fin d × Bool) : ‖nnJump d a p‖ = |a| := by
  rcases p with ⟨i, _ | _⟩ <;> simp [nnJump, PiLp.norm_single]

private lemma card_jumps (d : ℕ) : Fintype.card (Fin d × Bool) = 2 * d := by
  simp [mul_comm]

/-- **Discrete-time walk: `⟨Xₙ⟩ = 0` and `⟨|Xₙ|²⟩ = n a²`.** For `d ≥ 1`, averaged over the
`(2d)^n` equally likely sequences of `n` nearest-neighbour jumps. -/
theorem latticeWalk_average {d : ℕ} (hd : 0 < d) (a : ℝ) (n : ℕ) :
    walkMean d a n = 0 ∧ walkMeanSq d a n = n * a ^ 2 := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have h := Coelestis.SoftMatter.latticeChain_average (nnJump d a) |a| (sum_nnJump d a)
    (norm_nnJump d a) n
  rw [card_jumps, sq_abs] at h
  push_cast at h
  exact h

/- Relabelling the axes by a permutation `π` maps jump `(q, s)` to `(π q, s)`. -/
private lemma nnJump_perm {d : ℕ} (a : ℝ) (π : Equiv.Perm (Fin d)) (p : Fin d × Bool)
    (i : Fin d) : nnJump d a (π p.1, p.2) (π i) = nnJump d a p i := by
  simp [nnJump, PiLp.single_apply, π.injective.eq_iff]

/- The summed square of coordinate `π i` equals that of coordinate `i` (axis symmetry). -/
private lemma axisSum_perm {d : ℕ} (a : ℝ) (n : ℕ) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    ∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) (π i)) ^ 2 =
      ∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) i) ^ 2 := by
  let Φ : (Fin n → Fin d × Bool) ≃ (Fin n → Fin d × Bool) :=
    Equiv.arrowCongr (Equiv.refl _) (π.prodCongr (Equiv.refl Bool))
  rw [← Φ.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact nnJump_perm a π (σ k) i

/-- **Discrete-time walk, per axis: `⟨xᵢ²⟩ = n a²/d`.** -/
theorem latticeWalk_axisMeanSq {d : ℕ} (hd : 0 < d) (a : ℝ) (n : ℕ) (i : Fin d) :
    walkAxisMeanSq d a n i = n * a ^ 2 / d := by
  have hconst : ∀ j, ∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) j) ^ 2 =
      ∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) i) ^ 2 := by
    intro j
    have := axisSum_perm a n (Equiv.swap i j) i
    rwa [Equiv.swap_apply_left] at this
  have htot : ∑ j, ∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) j) ^ 2 =
      ∑ σ : Fin n → Fin d × Bool, ‖∑ k, nnJump d a (σ k)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hconst] at htot
  have hms := (latticeWalk_average hd a n).2
  unfold walkMeanSq at hms
  unfold walkAxisMeanSq
  rw [← htot] at hms
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hms
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [eq_div_iff hd', ← hms]
  ring

/-- **Independent nearest-neighbour jumps on a probability space: `⟨Xₙ⟩ = 0`, `⟨|Xₙ|²⟩ = n a²`.**
The `n` jumps `rₖ` are a.e. strongly measurable, almost surely one of the vectors `±a eᵢ`,
pairwise independent, and each distributed symmetrically under inversion `r ↦ −r`. -/
theorem latticeWalk_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} (a : ℝ) (r : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ k, AEStronglyMeasurable (r k) μ)
    (hjump : ∀ k, ∀ᵐ ω ∂μ, r k ω ∈ Set.range (nnJump d a))
    (hsymm : ∀ k, μ.map (r k) = μ.map (fun ω => -r k ω))
    (hindep : Pairwise fun k l => IndepFun (r k) (r l) μ) :
    ∫ ω, ∑ k, r k ω ∂μ = 0 ∧ ∫ ω, ‖∑ k, r k ω‖ ^ 2 ∂μ = n * a ^ 2 := by
  have hlen : ∀ k, ∀ᵐ ω ∂μ, ‖r k ω‖ = |a| := fun k => (hjump k).mono fun ω ⟨p, hp⟩ => by
    rw [← hp, norm_nnJump]
  have h := Coelestis.SoftMatter.freelyJointed_of_indep r |a| hmeas hlen hsymm hindep
  rwa [sq_abs] at h

/- `∑ₙ e^{-r} rⁿ/n! · n = r`, by shifting the index of the Poisson normalisation. -/
private lemma hasSum_poisson_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n ! * n) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  convert h using 1
  funext n
  push_cast
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Mean of the Poisson distribution**: `∫ n d Po(r) = r`. -/
theorem poissonMeasure_mean (r : ℝ≥0) : ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul] using (hasSum_poisson_mean r).tsum_eq

/-- **Continuous-time walk: `⟨r²⟩ = Γ a² t = 2 d D t` with `D = Γ a²/(2d)`.** For `d ≥ 1`,
total jump rate `Γ` and a Poisson number of jumps in time `t`. -/
theorem poissonWalk_meanSq {d : ℕ} (hd : 0 < d) (a : ℝ) (Γ t : ℝ≥0) :
    poissonMeanSq d a Γ t = Γ * a ^ 2 * t ∧
      poissonMeanSq d a Γ t = 2 * d * diffusionCoeff d Γ a * t := by
  have h : poissonMeanSq d a Γ t = Γ * a ^ 2 * t := by
    unfold poissonMeanSq
    simp_rw [(latticeWalk_average hd a _).2]
    rw [integral_mul_const, poissonMeasure_mean]
    push_cast; ring
  refine ⟨h, ?_⟩
  rw [h, diffusionCoeff]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- **Continuous-time walk, per axis: `⟨xᵢ²⟩ = 2 D t`.** -/
theorem poissonWalk_axisMeanSq {d : ℕ} (hd : 0 < d) (a : ℝ) (Γ t : ℝ≥0) (i : Fin d) :
    poissonAxisMeanSq d a Γ t i = 2 * diffusionCoeff d Γ a * t := by
  unfold poissonAxisMeanSq
  simp_rw [latticeWalk_axisMeanSq hd a _ i]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp_rw [mul_div_assoc]
  rw [integral_mul_const, poissonMeasure_mean, diffusionCoeff]
  push_cast
  field_simp

end Coelestis.DefectsDiffusion
