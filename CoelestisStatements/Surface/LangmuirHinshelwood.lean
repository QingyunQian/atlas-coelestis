import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SF-06 · Langmuir–Hinshelwood and Eley–Rideal rate laws (statement)

**Theory.** Two textbook mechanisms for a bimolecular surface-catalysed reaction A + B → products.
In the *Langmuir–Hinshelwood* mechanism both reactants adsorb competitively on the same sites and
react while adsorbed, so the rate is `r_LH = k θ_A θ_B` with the competitive Langmuir coverages
`θ_A = K_A p_A / (1 + K_A p_A + K_B p_B)` and `θ_B = K_B p_B / (1 + K_A p_A + K_B p_B)` (SF-02),
giving `r_LH = k K_A K_B p_A p_B / (1 + K_A p_A + K_B p_B)²`. In the *Eley–Rideal* mechanism only A
adsorbs, `θ_A = K_A p_A / (1 + K_A p_A)`, and it reacts with B striking from the gas, so
`r_ER = k θ_A p_B = k K_A p_A p_B / (1 + K_A p_A)`.

The diagnostic contrast: at fixed `p_B`, `r_LH` as a function of `p_A > 0` rises, peaks exactly at
`K_A p_A = 1 + K_B p_B` with value `k K_B p_B / (4 (1 + K_B p_B))`, and then falls, because A
crowds B off the surface; `r_ER` instead increases strictly with `p_A` and saturates at `k p_B`.

**Setting and assumptions.**
* Ideal Langmuir sites: a single type of identical, independent sites, each holding at most one
  adsorbate, with no lateral interactions between adsorbates.
* Adsorption is in equilibrium (fast compared with the surface reaction), so the coverages are the
  Langmuir equilibrium coverages; adsorption is molecular (non-dissociative).
* The surface step is rate-determining, with rate constant `k`; the rate is `k θ_A θ_B` (LH) or
  `k θ_A p_B` (ER, where B does not adsorb and so does not appear in the site balance).
* Equilibrium constants `K_A, K_B > 0`, partial pressures `p_A, p_B > 0`, and `k > 0` where
  needed. These are explicit hypotheses of each theorem; the definitions are plain rational
  functions.
* Product adsorption and the reverse reaction are neglected.

**Not covered here.** Dissociative adsorption (square-root coverages), general Hougen–Watson
forms with product inhibition or several site types, the Mars–van Krevelen mechanism, and the
derivation of the Langmuir coverages from site balance (that is SF-02, imported from FormalChem).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Surface/LangmuirHinshelwood.lean` under the same names.
-/

namespace Coelestis.Surface

open Filter Topology

/-- Competitive Langmuir coverage of species A on a single site type shared with species B:
`θ_A = K_A p_A / (1 + K_A p_A + K_B p_B)`. -/
noncomputable def coverageA (KA KB pA pB : ℝ) : ℝ := KA * pA / (1 + KA * pA + KB * pB)

/-- Competitive Langmuir coverage of species B: `θ_B = K_B p_B / (1 + K_A p_A + K_B p_B)`. -/
noncomputable def coverageB (KA KB pA pB : ℝ) : ℝ := KB * pB / (1 + KA * pA + KB * pB)

/-- Langmuir–Hinshelwood rate: the rate-determining surface reaction between adsorbed A and
adsorbed B, `r = k θ_A θ_B`. -/
noncomputable def lhRate (k KA KB pA pB : ℝ) : ℝ :=
  k * coverageA KA KB pA pB * coverageB KA KB pA pB

/-- Single-species Langmuir coverage of A when B does not adsorb:
`θ_A = K_A p_A / (1 + K_A p_A)`. -/
noncomputable def erCoverage (KA pA : ℝ) : ℝ := KA * pA / (1 + KA * pA)

/-- Eley–Rideal rate: adsorbed A reacts with B arriving from the gas phase, `r = k θ_A p_B`. -/
noncomputable def erRate (k KA pA pB : ℝ) : ℝ := k * erCoverage KA pA * pB

/-- **Langmuir–Hinshelwood rate law.**
`r_LH = k K_A K_B p_A p_B / (1 + K_A p_A + K_B p_B)²`. -/
theorem lhRate_eq (k KA KB pA pB : ℝ) (hKA : 0 < KA) (hKB : 0 < KB) (hpA : 0 < pA)
    (hpB : 0 < pB) :
    lhRate k KA KB pA pB = k * KA * KB * pA * pB / (1 + KA * pA + KB * pB) ^ 2 := by
  sorry

/-- **Eley–Rideal rate law.** `r_ER = k K_A p_A p_B / (1 + K_A p_A)`. -/
theorem erRate_eq (k KA pA pB : ℝ) (hKA : 0 < KA) (hpA : 0 < pA) :
    erRate k KA pA pB = k * KA * pA * pB / (1 + KA * pA) := by
  sorry

/-- Derivative of the Langmuir–Hinshelwood rate in `p_A` at fixed `p_B`:
`∂r_LH/∂p_A = k K_A K_B p_B (1 + K_B p_B − K_A p_A) / (1 + K_A p_A + K_B p_B)³`. -/
theorem lhRate_hasDerivAt (k KA KB pA pB : ℝ) (hKA : 0 < KA) (hKB : 0 < KB) (hpA : 0 < pA)
    (hpB : 0 < pB) :
    HasDerivAt (fun x => lhRate k KA KB x pB)
      (k * KA * KB * pB * (1 + KB * pB - KA * pA) / (1 + KA * pA + KB * pB) ^ 3) pA := by
  sorry

/-- Below the optimum, `K_A p_A < 1 + K_B p_B`, the Langmuir–Hinshelwood rate increases with
`p_A`. -/
theorem lhRate_deriv_pos (k KA KB pA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpA : 0 < pA) (hpB : 0 < pB) (hbelow : KA * pA < 1 + KB * pB) :
    0 < deriv (fun x => lhRate k KA KB x pB) pA := by
  sorry

/-- Above the optimum, `1 + K_B p_B < K_A p_A`, the Langmuir–Hinshelwood rate decreases with
`p_A`. -/
theorem lhRate_deriv_neg (k KA KB pA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpA : 0 < pA) (hpB : 0 < pB) (habove : 1 + KB * pB < KA * pA) :
    deriv (fun x => lhRate k KA KB x pB) pA < 0 := by
  sorry

/-- The value of the Langmuir–Hinshelwood rate at `K_A p_A = 1 + K_B p_B` is
`k K_B p_B / (4 (1 + K_B p_B))`. -/
theorem lhRate_optimum_value (k KA KB pB : ℝ) (hKA : 0 < KA) (hKB : 0 < KB) (hpB : 0 < pB) :
    lhRate k KA KB ((1 + KB * pB) / KA) pB = k * KB * pB / (4 * (1 + KB * pB)) := by
  sorry

/-- **Langmuir–Hinshelwood maximum.** At fixed `p_B`, among all `p_A > 0` the rate is strictly
largest at `K_A p_A = 1 + K_B p_B`. -/
theorem lhRate_lt_optimum (k KA KB pA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpA : 0 < pA) (hpB : 0 < pB) (hne : pA ≠ (1 + KB * pB) / KA) :
    lhRate k KA KB pA pB < lhRate k KA KB ((1 + KB * pB) / KA) pB := by
  sorry

/-- The Langmuir–Hinshelwood optimum is a maximum of the rate over `p_A ∈ (0, ∞)`. -/
theorem lhRate_isMaxOn (k KA KB pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hKB : 0 < KB)
    (hpB : 0 < pB) :
    IsMaxOn (fun x => lhRate k KA KB x pB) (Set.Ioi 0) ((1 + KB * pB) / KA) := by
  sorry

/-- **Eley–Rideal monotonicity.** The Eley–Rideal rate strictly increases with `p_A ≥ 0`. -/
theorem erRate_strictMonoOn (k KA pB : ℝ) (hk : 0 < k) (hKA : 0 < KA) (hpB : 0 < pB) :
    StrictMonoOn (fun x => erRate k KA x pB) (Set.Ici 0) := by
  sorry

/-- **Eley–Rideal saturation.** As `p_A → ∞` the Eley–Rideal rate tends to `k p_B`. -/
theorem erRate_tendsto (k KA pB : ℝ) (hKA : 0 < KA) :
    Tendsto (fun x => erRate k KA x pB) atTop (𝓝 (k * pB)) := by
  sorry

end Coelestis.Surface
