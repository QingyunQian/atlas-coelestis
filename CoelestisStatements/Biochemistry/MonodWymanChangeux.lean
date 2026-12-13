import Mathlib

/-!
# BC-05 · Monod–Wyman–Changeux concerted allosteric model (statement)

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

This file is a statement only: proofs are `sorry` and it is not part of the default build.
The proofs live in `Coelestis/Biochemistry/MonodWymanChangeux.lean` under the same names.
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

/-- Site-counting binding polynomial equals `(1+α)^n + L(1+cα)^n`. -/
theorem mwc_partition_closed_form (n : ℕ) (L c α : ℝ) :
    mwcPartition n L c α = (1 + α) ^ n + L * (1 + c * α) ^ n := by
  sorry

/-- MWC saturation function in closed form (`n ≥ 1`). -/
theorem mwc_saturation_closed_form (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) :
    mwcSaturation n L c α =
      (α * (1 + α) ^ (n - 1) + L * c * α * (1 + c * α) ^ (n - 1)) /
        ((1 + α) ^ n + L * (1 + c * α) ^ n) := by
  sorry

/-- Saturation as the logarithmic derivative of the binding polynomial: `Ȳ = α P'(α)/(n P(α))`. -/
theorem mwc_saturation_eq_log_deriv (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) :
    mwcSaturation n L c α =
      α * deriv (fun x => (1 + x) ^ n + L * (1 + c * x) ^ n) α /
        (n * ((1 + α) ^ n + L * (1 + c * α) ^ n)) := by
  sorry

/-- One site (`n = 1`): a hyperbolic (Langmuir) curve `Kα/(1+Kα)` with `K = (1+Lc)/(1+L)`. -/
theorem mwc_saturation_one (L c α : ℝ) (hL : 0 ≤ L) :
    mwcSaturation 1 L c α =
      ((1 + L * c) / (1 + L)) * α / (1 + ((1 + L * c) / (1 + L)) * α) := by
  sorry

/-- For `L, c, α ≥ 0`: `0 ≤ Ȳ < 1`. -/
theorem mwc_saturation_nonneg_lt_one (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hα : 0 ≤ α) :
    0 ≤ mwcSaturation n L c α ∧ mwcSaturation n L c α < 1 := by
  sorry

/-- Exact Hill coefficient of the MWC model at `α > 0`. -/
theorem mwc_hill_coefficient_eq (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hα : 0 < α) :
    mwcHillCoefficient n L c α =
      1 + ((n : ℝ) - 1) * L * α * (1 - c) ^ 2 * (1 + α) ^ (n - 2) * (1 + c * α) ^ (n - 2) /
        (((1 + α) ^ (n - 1) + L * c * (1 + c * α) ^ (n - 1)) *
          ((1 + α) ^ (n - 1) + L * (1 + c * α) ^ (n - 1))) := by
  sorry

/-- One site: Hill coefficient exactly `1` (no cooperativity). -/
theorem mwc_hill_coefficient_one (L c α : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (hα : 0 < α) :
    mwcHillCoefficient 1 L c α = 1 := by
  sorry

/-- The MWC model is never negatively cooperative: Hill coefficient `≥ 1`. -/
theorem mwc_hill_coefficient_ge_one (n : ℕ) (hn : 1 ≤ n) (L c α : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hα : 0 < α) : 1 ≤ mwcHillCoefficient n L c α := by
  sorry

/-- Positive cooperativity: for `n ≥ 2`, `L > 0`, `c ≠ 1`, the Hill coefficient exceeds `1` at every `α > 0`, in particular at half saturation. -/
theorem mwc_hill_coefficient_gt_one (n : ℕ) (hn : 2 ≤ n) (L c α : ℝ) (hL : 0 < L)
    (hc : 0 ≤ c) (hc1 : c ≠ 1) (hα : 0 < α) : 1 < mwcHillCoefficient n L c α := by
  sorry

/-- Saturation is strictly increasing in ligand concentration on `α ≥ 0`. -/
theorem mwc_saturation_strictMonoOn (n : ℕ) (hn : 1 ≤ n) (L c : ℝ) (hL : 0 ≤ L)
    (hc : 0 ≤ c) : StrictMonoOn (mwcSaturation n L c) (Set.Ici 0) := by
  sorry

end Coelestis.Biochemistry
