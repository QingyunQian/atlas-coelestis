import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ideal step-growth polymerization

The conversion is `p`, and `r` is the initial ratio of limiting to excess functional
groups. The Schulz–Flory distributions use index `k` for a chain of length `k + 1`.
The branching model describes tree-like clusters below the gel point.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.StepGrowth

open Filter Set
open scoped Topology
noncomputable section

def carothersDPn (p : ℝ) : ℝ := 1 / (1 - p)

def carothersNonStoichDPn (r p : ℝ) : ℝ := (1 + r) / (1 + r - 2 * r * p)

theorem carothersNonStoichDPn_one (p : ℝ) : carothersNonStoichDPn 1 p = carothersDPn p := by
  unfold carothersNonStoichDPn carothersDPn
  rw [show 1 + (1 : ℝ) - 2 * 1 * p = 2 * (1 - p) by ring, div_mul_eq_div_div]
  norm_num

theorem carothersNonStoichDPn_denom_pos {r p : ℝ} (hr : r ∈ Ioc 0 1) (hp : p < 1) :
    0 < 1 + r - 2 * r * p := by
  rw [show 1 + r - 2 * r * p = (1 - r) + 2 * r * (1 - p) by ring]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2)
    (mul_pos (mul_pos (by norm_num) hr.1) (sub_pos.mpr hp))

theorem carothersNonStoichDPn_ge_one {r p : ℝ} (hr : r ∈ Ioc 0 1) (hp : p ∈ Ico 0 1) :
    1 ≤ carothersNonStoichDPn r p := by
  apply (le_div_iff₀ (carothersNonStoichDPn_denom_pos hr hp.2)).2
  nlinarith [mul_nonneg hr.1.le hp.1]

theorem carothersNonStoichDPn_strictMono_p {r : ℝ} (hr : r ∈ Ioc 0 1) :
    StrictMonoOn (carothersNonStoichDPn r) (Ico 0 1) := by
  intro a ha b hb hab
  apply div_lt_div_of_pos_left (by linarith [hr.1] : 0 < 1 + r)
    (carothersNonStoichDPn_denom_pos hr hb.2)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hab (mul_pos (by norm_num) hr.1)) _

theorem carothersDPn_strictMonoOn : StrictMonoOn carothersDPn (Ico 0 1) := by
  intro a ha b hb hab
  rw [← carothersNonStoichDPn_one, ← carothersNonStoichDPn_one]
  exact carothersNonStoichDPn_strictMono_p (r := 1) ⟨by norm_num, le_rfl⟩ ha hb hab

theorem carothersNonStoichDPn_strictMono_r {p : ℝ} (hp : p ∈ Ioo 0 1) :
    StrictMonoOn (fun r => carothersNonStoichDPn r p) (Ioc 0 1) := by
  intro a ha b hb hab
  apply (div_lt_div_iff₀ (carothersNonStoichDPn_denom_pos ha hp.2)
    (carothersNonStoichDPn_denom_pos hb hp.2)).2
  nlinarith [mul_pos (sub_pos.mpr hab) hp.1]

theorem carothersNonStoichDPn_complete_conversion {r : ℝ} (_hr : r ∈ Ioo 0 1) :
    carothersNonStoichDPn r 1 = (1 + r) / (1 - r) := by
  unfold carothersNonStoichDPn
  ring_nf

def sfNumber (p : ℝ) (k : ℕ) : ℝ := (1 - p) * p ^ k

def sfNumberAt (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (1 - p) * p ^ (n - 1)

def sfWeight (p : ℝ) (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * (1 - p) ^ 2 * p ^ k

abbrev numberFrac := sfNumber
abbrev weightFrac := sfWeight

def sfDPn (p : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sfNumber p k

def sfDPw (p : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sfWeight p k

def dispersity (p : ℝ) : ℝ := sfDPw p / sfDPn p

/-- Conditional probabilities per chain length. Ring closure is a subset of reaction
events, so the probability of extending the chain is `reacted k - cyclized k`. -/
structure ModelAssumptions (p : ℝ) (reacted cyclized : ℕ → ℝ) : Prop where
  conversion : p ∈ Ico 0 1
  equalReactivity : ∀ k, reacted k = p
  noCyclization : ∀ k, cyclized k = 0

/-- If `survive k` is the fraction reaching length `k + 1`, the fraction terminating
at that length is the difference between consecutive survival fractions. -/
theorem sfNumber_of_model {p : ℝ} {reacted cyclized survive : ℕ → ℝ}
    (h : ModelAssumptions p reacted cyclized) (initial : survive 0 = 1)
    (step : ∀ k, survive (k + 1) = survive k * (reacted k - cyclized k)) (k : ℕ) :
    survive k - survive (k + 1) = sfNumber p k := by
  have survival (n : ℕ) : survive n = p ^ n := by
    induction n with
    | zero => simpa using initial
    | succ n ih => simp [step, ih, h.equalReactivity, h.noCyclization, pow_succ]
  rw [survival, survival, pow_succ, sfNumber]
  ring

private theorem norm_conversion_lt_one {p : ℝ} (hp : p ∈ Ico 0 1) : ‖p‖ < 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2

theorem hasSum_sfNumber {p : ℝ} (hp : p ∈ Ico 0 1) : HasSum (sfNumber p) 1 := by
  change HasSum (fun k : ℕ => (1 - p) * p ^ k) 1
  simpa [ne_of_gt (sub_pos.mpr hp.2)] using
    (hasSum_geometric_of_lt_one hp.1 hp.2).mul_left (1 - p)

theorem tsum_sfNumber {p : ℝ} (hp : p ∈ Ico 0 1) : ∑' k, sfNumber p k = 1 :=
  (hasSum_sfNumber hp).tsum_eq

theorem tsum_sfNumberAt {p : ℝ} (hp : p ∈ Ico 0 1) : ∑' n, sfNumberAt p n = 1 := by
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp [sfNumberAt]
  exact hasSum_sfNumber hp

private theorem hasSum_length_geometric {p : ℝ} (hp : p ∈ Ico 0 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * p ^ k) (1 / (1 - p) ^ 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_conversion_lt_one hp)).add
    (hasSum_geometric_of_lt_one hp.1 hp.2)
  convert h using 1
  · funext k
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hp.2)]
    ring

theorem hasSum_sfWeight {p : ℝ} (hp : p ∈ Ico 0 1) : HasSum (sfWeight p) 1 := by
  convert (hasSum_length_geometric hp).mul_left ((1 - p) ^ 2) using 1
  · funext k
    simp only [sfWeight, Nat.cast_add_one]
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hp.2)]

theorem tsum_sfWeight {p : ℝ} (hp : p ∈ Ico 0 1) : ∑' k, sfWeight p k = 1 :=
  (hasSum_sfWeight hp).tsum_eq

theorem sfDPn_eq_carothers {p : ℝ} (hp : p ∈ Ico 0 1) : sfDPn p = carothersDPn p := by
  apply HasSum.tsum_eq
  convert (hasSum_length_geometric hp).mul_left (1 - p) using 1
  · funext k
    simp only [sfNumber, Nat.cast_add_one]
    ring
  · unfold carothersDPn
    field_simp [ne_of_gt (sub_pos.mpr hp.2)]

theorem sfDPw_eq {p : ℝ} (hp : p ∈ Ico 0 1) : sfDPw p = (1 + p) / (1 - p) := by
  have hn := norm_conversion_lt_one hp
  have h := ((hasSum_sq_mul_geometric_of_norm_lt_one hn).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left 2)).add
    (hasSum_geometric_of_lt_one hp.1 hp.2)
  apply HasSum.tsum_eq
  convert h.mul_left ((1 - p) ^ 2) using 1
  · funext k
    simp only [sfWeight, Nat.cast_add_one]
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hp.2)]
    ring

theorem dispersity_eq {p : ℝ} (hp : p ∈ Ico 0 1) : dispersity p = 1 + p := by
  rw [dispersity, sfDPw_eq hp, sfDPn_eq_carothers hp, carothersDPn]
  field_simp [ne_of_gt (sub_pos.mpr hp.2)]

theorem dispersity_lt_two {p : ℝ} (hp : p ∈ Ico 0 1) :
    1 ≤ dispersity p ∧ dispersity p < 2 := by
  rw [dispersity_eq hp]
  constructor <;> linarith [hp.1, hp.2]

def gelPoint (f : ℕ) : ℝ := 1 / ((f : ℝ) - 1)

def floryStockmayerDPw (f : ℕ) (p : ℝ) : ℝ := (1 + p) / (1 - ((f : ℝ) - 1) * p)

abbrev pCrit := gelPoint
abbrev branchedDPw := floryStockmayerDPw

private theorem functionality_pos {f : ℕ} (hf : 3 ≤ f) : 0 < (f : ℝ) - 1 := by
  have : (3 : ℝ) ≤ f := by exact_mod_cast hf
  linarith

theorem gelPoint_pos {f : ℕ} (hf : 3 ≤ f) : 0 < gelPoint f :=
  one_div_pos.mpr (functionality_pos hf)

theorem gelPoint_le_half {f : ℕ} (hf : 3 ≤ f) : gelPoint f ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  have : (3 : ℝ) ≤ f := by exact_mod_cast hf
  linarith

private theorem pregel_denom_pos {f : ℕ} {p : ℝ} (hf : 3 ≤ f) (hp : p < gelPoint f) :
    0 < 1 - ((f : ℝ) - 1) * p := by
  rw [gelPoint, lt_div_iff₀ (functionality_pos hf), mul_comm] at hp
  exact sub_pos.mpr hp

theorem floryStockmayerDPw_ge_one {f : ℕ} {p : ℝ} (hf : 3 ≤ f) (hp : p ∈ Ico 0 (gelPoint f)) :
    1 ≤ floryStockmayerDPw f p := by
  apply (le_div_iff₀ (pregel_denom_pos hf hp.2)).2
  linarith [mul_nonneg (functionality_pos hf).le hp.1, hp.1]

theorem floryStockmayerDPw_strictMonoOn {f : ℕ} (hf : 3 ≤ f) :
    StrictMonoOn (floryStockmayerDPw f) (Ico 0 (gelPoint f)) := by
  intro a ha b hb hab
  apply (div_lt_div_iff₀ (pregel_denom_pos hf ha.2) (pregel_denom_pos hf hb.2)).2
  nlinarith [mul_pos (functionality_pos hf) (sub_pos.mpr hab)]

theorem tendsto_floryStockmayerDPw_atTop {f : ℕ} (hf : 3 ≤ f) :
    Tendsto (floryStockmayerDPw f) (𝓝[<] (gelPoint f)) atTop := by
  have hden : Tendsto (fun p : ℝ => 1 - ((f : ℝ) - 1) * p) (𝓝[<] (gelPoint f)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun p : ℝ => 1 - ((f : ℝ) - 1) * p) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have hz : 1 - ((f : ℝ) - 1) * gelPoint f = 0 := by
        simp [gelPoint, ne_of_gt (functionality_pos hf)]
      rw [← hz]
      exact h.continuousWithinAt
    · exact eventually_mem_nhdsWithin.mono fun _ hp => pregel_denom_pos hf hp
  have hnum : Tendsto (fun p : ℝ => 1 + p) (𝓝[<] (gelPoint f)) (𝓝 (1 + gelPoint f)) :=
    tendsto_const_nhds.add nhdsWithin_le_nhds
  change Tendsto (fun p : ℝ => (1 + p) / (1 - ((f : ℝ) - 1) * p)) _ _
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hnum.pos_mul_atTop (by linarith [gelPoint_pos hf]) hden.inv_tendsto_nhdsGT_zero

end
end ChemPaperLib.PolymerAndSoftMatter.StepGrowth
