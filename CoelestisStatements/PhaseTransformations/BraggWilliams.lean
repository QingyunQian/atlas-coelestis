import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# PT-05 · Bragg–Williams mean-field order–disorder (statement)

**Theory.** (Bragg and Williams 1934.) An equiatomic binary alloy AB orders on a lattice that splits
into two equivalent sublattices (for example β-brass, CuZn, on the bcc lattice). The long-range
order parameter `η ∈ (−1, 1)` is defined so that a fraction `(1 + η)/2` of the sites of the first
sublattice carry A, and likewise B on the second; `η = 0` is the disordered alloy and `η = ±1` the
perfectly ordered one. In the Bragg–Williams (mean-field, random-mixing-within-each-sublattice)
approximation, with coordination number `z` and ordering energy `V`, the free energy per site is
`f(η) = −(k T_c/2) η² + kT [((1 + η)/2) ln((1 + η)/2) + ((1 − η)/2) ln((1 − η)/2)]`,
`T_c = zV/(2k)`.
The entropy term retains its additive constant: `f(0) = −kT ln 2`. Thus the free-energy
difference relative to the disordered state is `f(η) − f(0)`.

**Convention.** `V` is normalized so that the configurational energy per site relative to the
disordered state is `−(zV/4) η²`; with this normalization `k T_c/2 = zV/4`. Texts differ by factors
of 2 in how `V` is built from the pair energies (`V_AA`, `V_BB`, `V_AB`); those factors are absorbed
in `V`. The entropy is the ideal mixing entropy on each sublattice. The free energy is written in
terms of `k`, `T_c` and `T`; `braggWilliamsCriticalTemperature z V k` records `T_c = zV/(2k)`.

**Statements.**
* `f'(η) = −k T_c η + kT artanh η` and `f''(η) = −k T_c + kT/(1 − η²)` on `(−1, 1)`; in particular
  `f''(0) = k(T − T_c)`;
* for `k > 0`, `T > 0`: `f'(η) = 0` iff `η = tanh(T_c η / T)` (self-consistency equation);
* for `0 < T` and `T_c ≤ T` the only solution of `η = tanh(T_c η / T)` (all such solutions lie in
  `(−1, 1)`) is `η = 0`;
* for `0 < T < T_c` there is a solution `η ∈ (0, 1)`; so for `T > 0` an ordered solution exists iff
  `T < T_c` (this is the sense in which `T_c` is the critical temperature);
* for `0 < T ≤ T_c` every solution satisfies `η² ≤ 3(T_c − T)/T`, hence any choice of solutions
  `η(T)` tends to `0` as `T → T_c⁻`: long-range order vanishes continuously.

**Setting.** Real numbers, energies per site. `k > 0`, `T > 0`, `T_c ≤ T`, `T < T_c` and
`η ∈ (−1, 1)` are explicit hypotheses where used. `artanh` and `tanh` are Mathlib's `Real.artanh`
and `Real.tanh`; derivatives are Mathlib's `deriv`.

**Not covered here.** Which stationary point is the global minimizer of `f` (that the ordered
solution has lower free energy than `η = 0` below `T_c`), uniqueness of the positive solution, the
exponent `η ~ √(3(T_c − T)/T_c)` as an asymptotic equality (only the upper bound is proved), the
specific-heat jump; short-range order and the quasi-chemical (Bethe) approximation; first-order
transitions in non-equiatomic alloys (for example Cu₃Au); the derivation of `f` from a lattice
Hamiltonian; fluctuations beyond mean field. The equivalent Ising/Weiss mean-field statement is
catalogue entry CP-01.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/BraggWilliams.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- Bragg–Williams critical temperature `T_c = zV/(2k)` for coordination number `z`, ordering
energy `V` (normalized so that the configurational energy per site relative to the disordered
state is `−(zV/4) η²`) and Boltzmann constant `k`. -/
noncomputable def braggWilliamsCriticalTemperature (z V k : ℝ) : ℝ := z * V / (2 * k)

/-- Bragg–Williams free energy per site as a function of the long-range order parameter `η`:
`f(η) = −(k T_c/2) η² + kT [((1 + η)/2) ln((1 + η)/2) + ((1 − η)/2) ln((1 − η)/2)]`.
Meaningful for `−1 < η < 1`. -/
noncomputable def braggWilliamsFreeEnergy (k Tc T η : ℝ) : ℝ :=
  -(k * Tc / 2) * η ^ 2 +
    k * T * ((1 + η) / 2 * log ((1 + η) / 2) + (1 - η) / 2 * log ((1 - η) / 2))

/-- First derivative: `f'(η) = −k T_c η + kT artanh η` on `(−1, 1)`. -/
theorem hasDerivAt_braggWilliamsFreeEnergy (k Tc T : ℝ) {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (braggWilliamsFreeEnergy k Tc T) (-(k * Tc) * η + k * T * artanh η) η := by
  sorry

/-- Second derivative: `f''(η) = −k T_c + kT/(1 − η²)` on `(−1, 1)`; at `η = 0` it is `k(T − T_c)`,
so the disordered state loses local stability exactly at `T = T_c`. -/
theorem deriv_deriv_braggWilliamsFreeEnergy (k Tc T : ℝ) {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv (braggWilliamsFreeEnergy k Tc T)) η = -(k * Tc) + k * T / (1 - η ^ 2) := by
  sorry

/-- Stationarity is the mean-field self-consistency equation: for `k > 0`, `T > 0` and
`η ∈ (−1, 1)`, `f'(η) = 0` iff `η = tanh(T_c η / T)`. -/
theorem braggWilliams_stationary_iff {k Tc T η : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hη : η ∈ Ioo (-1 : ℝ) 1) :
    deriv (braggWilliamsFreeEnergy k Tc T) η = 0 ↔ η = tanh (Tc * η / T) := by
  sorry

/-- At or above the critical temperature the only solution of the self-consistency equation is the
disordered state: for `0 < T` and `T_c ≤ T`, `η = tanh(T_c η / T)` forces `η = 0`. -/
theorem braggWilliams_selfConsistent_eq_zero {Tc T η : ℝ} (hT : 0 < T) (hle : Tc ≤ T)
    (hη : η = tanh (Tc * η / T)) : η = 0 := by
  sorry

/-- Below the critical temperature an ordered solution exists: for `0 < T < T_c` there is
`η ∈ (0, 1)` with `η = tanh(T_c η / T)` (intermediate value theorem). -/
theorem braggWilliams_exists_pos_selfConsistent {Tc T : ℝ} (hT : 0 < T) (hlt : T < Tc) :
    ∃ η ∈ Ioo (0 : ℝ) 1, η = tanh (Tc * η / T) := by
  sorry

/-- The critical temperature: for `T > 0`, an ordered solution `η > 0` of `η = tanh(T_c η / T)`
exists iff `T < T_c`. -/
theorem braggWilliams_exists_pos_selfConsistent_iff {Tc T : ℝ} (hT : 0 < T) :
    (∃ η, 0 < η ∧ η = tanh (Tc * η / T)) ↔ T < Tc := by
  sorry

/-- Mean-field bound on the long-range order: for `0 < T ≤ T_c`, every solution of
`η = tanh(T_c η / T)` satisfies `η² ≤ 3(T_c − T)/T`. -/
theorem braggWilliams_sq_le {Tc T η : ℝ} (hT : 0 < T) (hle : T ≤ Tc)
    (hη : η = tanh (Tc * η / T)) : η ^ 2 ≤ 3 * (Tc - T) / T := by
  sorry

/-- Continuous vanishing of long-range order: if `η(T)` solves `η = tanh(T_c η / T)` for every
`T ∈ (0, T_c)`, then `η(T) → 0` as `T → T_c⁻`. -/
theorem tendsto_braggWilliams_orderParameter {Tc : ℝ} (hTc : 0 < Tc) (η : ℝ → ℝ)
    (hη : ∀ T ∈ Ioo (0 : ℝ) Tc, η T = tanh (Tc * η T / T)) :
    Tendsto η (𝓝[<] Tc) (𝓝 0) := by
  sorry

end Coelestis.PhaseTransformations
