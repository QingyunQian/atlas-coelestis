import Mathlib

/-!
# BC-05 · Monod–Wyman–Changeux concerted allosteric model

**Theory.** In the MWC (concerted, two-state) model an oligomeric protein with `n` identical
ligand-binding sites is in equilibrium between a relaxed state `R` and a tense state `T`; all
subunits switch together. Ligand binds each site independently, with microscopic dissociation
constant `K_R` in `R` and `K_T` in `T`. With `α = [S]/K_R`, `c = K_R/K_T` and `L = [T₀]/[R₀]`,
the binding polynomial is `P(α) = (1+α)^n + L(1+cα)^n` and the fractional saturation is
`Ȳ = (α(1+α)^{n-1} + Lcα(1+cα)^{n-1}) / ((1+α)^n + L(1+cα)^n) = α P'(α) / (n P(α))`.

**Setting and assumptions.** Equilibrium statistical weights, written by site counting
(`mwcPartition`, `mwcBoundSites`); `Ȳ` is the mean number of bound sites over `n`. `L ≥ 0`,
`c ≥ 0`, `α ≥ 0` (or `α > 0` where logarithms appear) are explicit hypotheses. The Hill
coefficient is `d ln(Ȳ/(1-Ȳ)) / d ln α` (`mwcHillCoefficient`).

**Results.** The closed forms of `P` and `Ȳ`; `Ȳ = α P'/(nP)`; for `n = 1`, `Ȳ = Kα/(1+Kα)` with
`K = (1+Lc)/(1+L)` (hyperbolic) and Hill coefficient exactly `1`; `0 ≤ Ȳ < 1` and `Ȳ` strictly
increasing in `α ≥ 0`; the exact Hill coefficient
`n_H = 1 + (n-1) L α (1-c)² (1+α)^{n-2} (1+cα)^{n-2} / ([(1+α)^{n-1} + Lc(1+cα)^{n-1}]
[(1+α)^{n-1} + L(1+cα)^{n-1}])`, hence `n_H ≥ 1` everywhere, and `n_H > 1` at every `α > 0`
(in particular at half saturation) when `n ≥ 2`, `L > 0` and `c ≠ 1` (positive cooperativity).

**Proof sketch.** `Σ C(n,i) x^i = (1+x)^n` and `Σ i C(n,i) x^i = n x (1+x)^{n-1}`. The logit is
`Ȳ/(1-Ȳ) = α F/G` with `F = (1+α)^{n-1} + Lc(1+cα)^{n-1}`, `G = (1+α)^{n-1} + L(1+cα)^{n-1}`, so
`ln(Ȳ/(1-Ȳ)) = ln α + ln F - ln G`; differentiate in `ln α`. Monotonicity follows because the
log-logit has derivative `≥ 1`.

**Not covered.** The sequential (KNF) and Adair models; heterotropic effectors (dependence of `L`
on other ligands); finite positive dissociation constants for both conformations (the formalization
also permits the limiting case `c = 0`, in which the `T` state has no ligand binding); the bound
`n_H ≤ n`; the location of half saturation; derivation of the statistical weights from mass-action
kinetics (BC-04 covers the all-or-none Hill limit only).

Catalogue id BC-05 (propositions BC-05.1–BC-05.10).
-/

namespace Coelestis.Biochemistry

open Finset Real

/-- MWC binding polynomial by site counting. A protein of `n` identical sites exists in a relaxed
state `R` and a tense state `T`. With `α = [S]/K_R` the ligand concentration in units of the
`R`-state microscopic dissociation constant, `c = K_R/K_T` and `L = [T₀]/[R₀]` the allosteric
constant, the `R` state with `i` bound ligands has statistical weight `C(n,i) α^i` and the `T`
state with `i` bound ligands has weight `L C(n,i) (cα)^i`. This is the sum of all weights. -/
noncomputable def mwcPartition (n : ℕ) (L c α : ℝ) : ℝ :=
  (∑ i ∈ range (n + 1), (n.choose i : ℝ) * α ^ i) +
    L * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (c * α) ^ i

/-- Weighted count of bound sites: each state with `i` ligands bound contributes `i` times its
weight. -/
noncomputable def mwcBoundSites (n : ℕ) (L c α : ℝ) : ℝ :=
  (∑ i ∈ range (n + 1), (i : ℝ) * (n.choose i : ℝ) * α ^ i) +
    L * ∑ i ∈ range (n + 1), (i : ℝ) * (n.choose i : ℝ) * (c * α) ^ i

/-- Fractional saturation `Ȳ`: mean number of bound sites divided by the number of sites `n`. -/
noncomputable def mwcSaturation (n : ℕ) (L c α : ℝ) : ℝ :=
  mwcBoundSites n L c α / (n * mwcPartition n L c α)

/-- Hill coefficient (slope of the Hill plot) at concentration `α`:
`n_H = d ln(Ȳ/(1-Ȳ)) / d ln α`, the derivative of the logit of the saturation with respect to
`u = ln α`, evaluated at `u = ln α`. -/
noncomputable def mwcHillCoefficient (n : ℕ) (L c α : ℝ) : ℝ :=
  deriv (fun u => Real.log (mwcSaturation n L c (Real.exp u) /
    (1 - mwcSaturation n L c (Real.exp u)))) (Real.log α)

lemma mwc_sum_choose_pow (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * x ^ i = (1 + x) ^ n := by
  rw [add_comm 1 x, add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma mwc_sum_mul_choose_pow (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n + 1), (i : ℝ) * (n.choose i : ℝ) * x ^ i =
      n * x * (1 + x) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', Nat.add_sub_cancel, ← mwc_sum_choose_pow m x, mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    have h : (i + 1) * (m + 1).choose (i + 1) = (m + 1) * m.choose i := by
      rw [mul_comm]; exact (Nat.add_one_mul_choose_eq m i).symm
    have h' : ((i : ℝ) + 1) * ((m + 1).choose (i + 1) : ℝ) = ((m : ℝ) + 1) * (m.choose i : ℝ) := by
      exact_mod_cast h
    push_cast
    linear_combination (x ^ i * x) * h'

/-- Site-counting binding polynomial equals `(1+α)^n + L(1+cα)^n`. -/
theorem mwc_partition_closed_form (n : ℕ) (L c α : ℝ) :
    mwcPartition n L c α = (1 + α) ^ n + L * (1 + c * α) ^ n := by
  simp [mwcPartition, mwc_sum_choose_pow]

/-- MWC saturation function in closed form (`n ≥ 1`). -/
theorem mwc_saturation_closed_form (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) :
    mwcSaturation n L c α =
      (α * (1 + α) ^ (n - 1) + L * c * α * (1 + c * α) ^ (n - 1)) /
        ((1 + α) ^ n + L * (1 + c * α) ^ n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mwcSaturation, mwc_partition_closed_form, mwcBoundSites, mwc_sum_mul_choose_pow,
    mwc_sum_mul_choose_pow]
  rw [show (n : ℝ) * α * (1 + α) ^ (n - 1) + L * (n * (c * α) * (1 + c * α) ^ (n - 1)) =
      n * (α * (1 + α) ^ (n - 1) + L * c * α * (1 + c * α) ^ (n - 1)) by ring]
  exact mul_div_mul_left _ _ hn0

/-- Saturation as the logarithmic derivative of the binding polynomial: `Ȳ = α P'(α)/(n P(α))`. -/
theorem mwc_saturation_eq_log_deriv (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) :
    mwcSaturation n L c α =
      α * deriv (fun x => (1 + x) ^ n + L * (1 + c * x) ^ n) α /
        (n * ((1 + α) ^ n + L * (1 + c * α) ^ n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd : HasDerivAt (fun x => (1 + x) ^ n + L * (1 + c * x) ^ n)
      ((n : ℝ) * (1 + α) ^ (n - 1) * 1 + L * ((n : ℝ) * (1 + c * α) ^ (n - 1) * (c * 1))) α :=
    (((hasDerivAt_id α).const_add 1).pow n).add
      ((((hasDerivAt_id α).const_mul c).const_add 1).pow n |>.const_mul L)
  rw [hd.deriv, mwc_saturation_closed_form n hn]
  rw [show α * ((n : ℝ) * (1 + α) ^ (n - 1) * 1 + L * ((n : ℝ) * (1 + c * α) ^ (n - 1) * (c * 1)))
      = n * (α * (1 + α) ^ (n - 1) + L * c * α * (1 + c * α) ^ (n - 1)) by ring]
  exact (mul_div_mul_left _ _ hn0).symm

/-- One site (`n = 1`): a hyperbolic (Langmuir) curve `Kα/(1+Kα)` with `K = (1+Lc)/(1+L)`. -/
theorem mwc_saturation_one (L c α : ℝ) (hL : 0 ≤ L) :
    mwcSaturation 1 L c α =
      ((1 + L * c) / (1 + L)) * α / (1 + ((1 + L * c) / (1 + L)) * α) := by
  rw [mwc_saturation_closed_form 1 le_rfl]
  have h1 : (1 + L) ≠ 0 := by linarith
  field_simp
  ring

lemma mwc_bounds_aux (m : ℕ) (L c α : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (hα : 0 ≤ α) :
    0 ≤ α * (1 + α) ^ m + L * c * α * (1 + c * α) ^ m ∧
    0 < (1 + α) ^ (m + 1) + L * (1 + c * α) ^ (m + 1) ∧
    0 < (1 + α) ^ m + L * (1 + c * α) ^ m := by
  refine ⟨by positivity, by positivity, by positivity⟩

/-- For `L, c, α ≥ 0`: `0 ≤ Ȳ < 1`. -/
theorem mwc_saturation_nonneg_lt_one (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hα : 0 ≤ α) :
    0 ≤ mwcSaturation n L c α ∧ mwcSaturation n L c α < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mwc_saturation_closed_form _ hn, Nat.add_sub_cancel]
  obtain ⟨hN, hD, hG⟩ := mwc_bounds_aux m L c α hL hc hα
  refine ⟨div_nonneg hN hD.le, (div_lt_one hD).2 ?_⟩
  nlinarith [show (1 + α) ^ (m + 1) + L * (1 + c * α) ^ (m + 1) -
      (α * (1 + α) ^ m + L * c * α * (1 + c * α) ^ m) =
      (1 + α) ^ m + L * (1 + c * α) ^ m by ring]

lemma mwc_saturation_pos (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hα : 0 < α) : 0 < mwcSaturation n L c α := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mwc_saturation_closed_form _ hn, Nat.add_sub_cancel]
  obtain ⟨-, hD, -⟩ := mwc_bounds_aux m L c α hL hc hα.le
  exact div_pos (by positivity) hD

/-- The logit of the saturation in log-concentration coordinates. -/
lemma mwc_log_logit (m : ℕ) (L c : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (u : ℝ) :
    Real.log (mwcSaturation (m + 1) L c (Real.exp u) /
      (1 - mwcSaturation (m + 1) L c (Real.exp u))) =
    u + Real.log ((1 + Real.exp u) ^ m + L * c * (1 + c * Real.exp u) ^ m) -
      Real.log ((1 + Real.exp u) ^ m + L * (1 + c * Real.exp u) ^ m) := by
  set α := Real.exp u with hαdef
  have hα : 0 < α := Real.exp_pos u
  obtain ⟨hN, hD, hG⟩ := mwc_bounds_aux m L c α hL hc hα.le
  have hF : 0 < (1 + α) ^ m + L * c * (1 + c * α) ^ m := by positivity
  rw [mwc_saturation_closed_form _ (by omega), Nat.add_sub_cancel]
  have hlogit : (α * (1 + α) ^ m + L * c * α * (1 + c * α) ^ m) /
      ((1 + α) ^ (m + 1) + L * (1 + c * α) ^ (m + 1)) /
      (1 - (α * (1 + α) ^ m + L * c * α * (1 + c * α) ^ m) /
      ((1 + α) ^ (m + 1) + L * (1 + c * α) ^ (m + 1))) =
      α * ((1 + α) ^ m + L * c * (1 + c * α) ^ m) / ((1 + α) ^ m + L * (1 + c * α) ^ m) := by
    rw [one_sub_div hD.ne', div_div_div_cancel_right₀ hD.ne']
    congr 1
    · ring
    · ring
  rw [hlogit, Real.log_div (by positivity) hG.ne', Real.log_mul hα.ne' hF.ne', hαdef,
    Real.log_exp]

lemma mwc_log_logit_hasDerivAt (m : ℕ) (L c : ℝ) (u : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) :
    HasDerivAt (fun u => u + Real.log ((1 + Real.exp u) ^ m + L * c * (1 + c * Real.exp u) ^ m) -
      Real.log ((1 + Real.exp u) ^ m + L * (1 + c * Real.exp u) ^ m))
      (1 + ((m : ℝ) * (1 + Real.exp u) ^ (m - 1) * Real.exp u +
          L * c * ((m : ℝ) * (1 + c * Real.exp u) ^ (m - 1) * (c * Real.exp u))) /
          ((1 + Real.exp u) ^ m + L * c * (1 + c * Real.exp u) ^ m) -
        ((m : ℝ) * (1 + Real.exp u) ^ (m - 1) * Real.exp u +
          L * ((m : ℝ) * (1 + c * Real.exp u) ^ (m - 1) * (c * Real.exp u))) /
          ((1 + Real.exp u) ^ m + L * (1 + c * Real.exp u) ^ m)) u := by
  have hα : 0 < Real.exp u := Real.exp_pos u
  have hA := ((Real.hasDerivAt_exp u).const_add 1).pow m
  have hB := (((Real.hasDerivAt_exp u).const_mul c).const_add 1).pow m
  have hF := hA.add (hB.const_mul (L * c))
  have hG := hA.add (hB.const_mul L)
  have hF0 : (1 + Real.exp u) ^ m + L * c * (1 + c * Real.exp u) ^ m ≠ 0 := by positivity
  have hG0 : (1 + Real.exp u) ^ m + L * (1 + c * Real.exp u) ^ m ≠ 0 := by positivity
  exact ((hasDerivAt_id u).add (hF.log hF0)).sub (hG.log hG0)

/-- Exact Hill coefficient of the MWC model at `α > 0`. -/
theorem mwc_hill_coefficient_eq (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hα : 0 < α) :
    mwcHillCoefficient n L c α =
      1 + ((n : ℝ) - 1) * L * α * (1 - c) ^ 2 * (1 + α) ^ (n - 2) * (1 + c * α) ^ (n - 2) /
        (((1 + α) ^ (n - 1) + L * c * (1 + c * α) ^ (n - 1)) *
          ((1 + α) ^ (n - 1) + L * (1 + c * α) ^ (n - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hfun : (fun u => Real.log (mwcSaturation (m + 1) L c (Real.exp u) /
      (1 - mwcSaturation (m + 1) L c (Real.exp u)))) =
      (fun u => u + Real.log ((1 + Real.exp u) ^ m + L * c * (1 + c * Real.exp u) ^ m) -
        Real.log ((1 + Real.exp u) ^ m + L * (1 + c * Real.exp u) ^ m)) :=
    funext (mwc_log_logit m L c hL hc)
  rw [mwcHillCoefficient, hfun, (mwc_log_logit_hasDerivAt m L c _ hL hc).deriv,
    Real.exp_log hα, Nat.add_sub_cancel]
  push_cast
  have hF : 0 < (1 + α) ^ m + L * c * (1 + c * α) ^ m := by positivity
  have hG : 0 < (1 + α) ^ m + L * (1 + c * α) ^ m := by positivity
  rcases m with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-- One site: Hill coefficient exactly `1` (no cooperativity). -/
theorem mwc_hill_coefficient_one (L c α : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (hα : 0 < α) :
    mwcHillCoefficient 1 L c α = 1 := by
  rw [mwc_hill_coefficient_eq 1 le_rfl L c α hL hc hα]
  simp

/-- The MWC model is never negatively cooperative: Hill coefficient `≥ 1`. -/
theorem mwc_hill_coefficient_ge_one (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hα : 0 < α) : 1 ≤ mwcHillCoefficient n L c α := by
  rw [mwc_hill_coefficient_eq n hn L c α hL hc hα]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 0 ≤ ((n : ℝ) - 1) * L * α * (1 - c) ^ 2 * (1 + α) ^ (n - 2) * (1 + c * α) ^ (n - 2) /
        (((1 + α) ^ (n - 1) + L * c * (1 + c * α) ^ (n - 1)) *
          ((1 + α) ^ (n - 1) + L * (1 + c * α) ^ (n - 1))) := by positivity
  linarith

/-- Positive cooperativity: for `n ≥ 2`, `L > 0`, `c ≠ 1`, the Hill coefficient exceeds `1` at every `α > 0`, in particular at half saturation. -/
theorem mwc_hill_coefficient_gt_one (n : ℕ) (hn : 2 ≤ n) (L c α : ℝ) (hL : 0 < L)
    (hc : 0 ≤ c) (hc1 : c ≠ 1) (hα : 0 < α) : 1 < mwcHillCoefficient n L c α := by
  rw [mwc_hill_coefficient_eq n (by omega) L c α hL.le hc hα]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1c : 0 < (1 - c) ^ 2 := by
    have : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
    positivity
  have : 0 < ((n : ℝ) - 1) * L * α * (1 - c) ^ 2 * (1 + α) ^ (n - 2) * (1 + c * α) ^ (n - 2) /
        (((1 + α) ^ (n - 1) + L * c * (1 + c * α) ^ (n - 1)) *
          ((1 + α) ^ (n - 1) + L * (1 + c * α) ^ (n - 1))) := by positivity
  linarith

/-- Saturation is strictly increasing in ligand concentration on `α ≥ 0`. -/
theorem mwc_saturation_strictMonoOn (n : ℕ) (hn : 1 ≤ n) (L c : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) : StrictMonoOn (mwcSaturation n L c) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have hbpos : 0 < b := lt_of_le_of_lt ha hab
  rcases ha.eq_or_lt with rfl | hapos
  · have h0 : mwcSaturation n L c 0 = 0 := by
      rw [mwc_saturation_closed_form n hn]; simp
    rw [h0]; exact mwc_saturation_pos n hn L c b hL hc hbpos
  · set g := fun u => Real.log (mwcSaturation n L c (Real.exp u) /
      (1 - mwcSaturation n L c (Real.exp u))) with hg
    have hmono : StrictMono g := strictMono_of_deriv_pos fun u => by
      have := mwc_hill_coefficient_ge_one n hn L c (Real.exp u) hL hc (Real.exp_pos u)
      rw [mwcHillCoefficient, Real.log_exp] at this
      linarith
    have hlt := hmono (Real.log_lt_log hapos hab)
    simp only [hg, Real.exp_log hapos, Real.exp_log hbpos] at hlt
    obtain ⟨-, ha1⟩ := mwc_saturation_nonneg_lt_one n hn L c a hL hc ha
    obtain ⟨-, hb1⟩ := mwc_saturation_nonneg_lt_one n hn L c b hL hc hbpos.le
    have ha0 := mwc_saturation_pos n hn L c a hL hc hapos
    have hb0 := mwc_saturation_pos n hn L c b hL hc hbpos
    rw [Real.log_lt_log_iff (div_pos ha0 (by linarith)) (div_pos hb0 (by linarith)),
      div_lt_div_iff₀ (by linarith) (by linarith)] at hlt
    nlinarith

end Coelestis.Biochemistry
