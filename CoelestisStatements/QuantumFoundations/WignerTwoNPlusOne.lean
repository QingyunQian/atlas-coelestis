import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger
import Mathlib.Algebra.BigOperators.Intervals

/-!
# QM-08 · Wigner's 2n+1 rule (statement)

**Theory.** For `H(λ) = H₀ + λV` and a simple reference level, Rayleigh–Schrödinger perturbation
theory expands the eigenvector `ψ(λ) = Σ λᵏ ψ⁽ᵏ⁾` and the eigenvalue `E(λ) = Σ λᵏ E⁽ᵏ⁾`. Wigner's
2n+1 rule (Wigner 1935): knowing the state corrections through order `n` determines the energy
through order `2n + 1`. In intermediate normalization (`⟨ψ⁽⁰⁾|ψ⁽ᵏ⁾⟩ = 0` for `k ≥ 1`) and for
Hermitian `V`,

  `E⁽²ⁿ⁺¹⁾ = ⟨ψ⁽ⁿ⁾|V|ψ⁽ⁿ⁾⟩ − Σ_{k=1}^{n} Σ_{l=1}^{n} E⁽²ⁿ⁺¹⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`,
  `E⁽²ⁿ⁺²⁾ = ⟨ψ⁽ⁿ⁾|V|ψ⁽ⁿ⁺¹⁾⟩ − Σ_{k=1}^{n} Σ_{l=1}^{n+1} E⁽²ⁿ⁺²⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`,

both special cases of the interchange formula
`E⁽ᵖ⁺ᵠ⁺¹⁾ = ⟨ψ⁽ᵖ⁾|V|ψ⁽ᵠ⁾⟩ − Σ_{k=1}^{p} Σ_{l=1}^{q} E⁽ᵖ⁺ᵠ⁺¹⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`. The lower
energies on the right are themselves, recursively, expressions in the same states. For `n = 1`:
`E⁽³⁾ = ⟨ψ⁽¹⁾|V − E⁽¹⁾|ψ⁽¹⁾⟩`.

**Setting.** Finite-dimensional, in the orthonormal eigenbasis of `H₀`, as in QM-06 (whose fqchem
definitions `CoefficientEquations`, `Nondegenerate`, `firstResponse`, `quadraticShift` and theorem
`nondegenerateExpansion` are reused): basis states indexed by a finite type `ι`,
`H₀ = diagonal e` with real energies `e : ι → ℝ`, reference level `g`, complex perturbation matrix
`V`. The Rayleigh–Schrödinger equations to all orders are the predicate `RSEquations`; the
explicit recursive solution is `rsState`, `rsEnergy` (fqchem only goes to second order).
`⟨x|y⟩` is `star x ⬝ᵥ y = Σᵢ conj xᵢ yᵢ` and `⟨x|V|y⟩` is `star x ⬝ᵥ (V *ᵥ y)`.

**Statements.**
* QM-08.1 `rsEquations_rsState`: the recursion solves the equations (non-degenerate level).
* QM-08.2 `rsEquations_unique`: every solution is the recursive one (non-degenerate level).
* QM-08.3 `rsEquations_coefficientEquations`: through second order a solution solves fqchem's
  `CoefficientEquations` (QM-06.1).
* QM-08.4 `rsEquations_low_orders`: `E⁽¹⁾ = V_gg`, `ψ⁽¹⁾ = firstResponse`, `E⁽²⁾ = quadraticShift`.
* QM-08.5 `rsEquations_energy_real`: all `E⁽ᵐ⁾` are real (Hermitian `V`).
* QM-08.6 `wigner_energy_split`: the interchange formula for all `p, q`.
* QM-08.7 `wigner_two_n_plus_one`: the 2n+1 rule for every `n`.
* QM-08.8 `wigner_two_n_plus_two`: the companion rule for even orders `2n + 2`.
* QM-08.9 `wigner_third_order`: `E⁽³⁾ = ⟨ψ⁽¹⁾|V|ψ⁽¹⁾⟩ − E⁽¹⁾⟨ψ⁽¹⁾|ψ⁽¹⁾⟩`.
* QM-08.10 `wigner_energy_determined`: states through order `n` fix energies through `2n + 1`.
* QM-08.11 `thirdOrder_sumOverStates`: `E⁽³⁾` equals the textbook sum-over-states expression.

QM-08.3, 08.5–08.10 hold for any solution of the equations, with no gap assumption (for a
degenerate level solutions need not exist or be unique, and then the statements constrain whatever
solutions exist). QM-08.1, 08.2, 08.4 and 08.11 assume a non-degenerate level.

**Not covered here.** Convergence of the perturbation series and the identification of the
formal coefficients with Taylor coefficients of an exact eigenvalue branch; the variational
(stationarity) form of the rule, where an `O(λⁿ⁺¹)` error in a trial state gives an `O(λ²ⁿ⁺²)`
error in the energy functional; non-Hermitian `V` (which needs left and right states); degenerate
perturbation theory (QM-07); infinite-dimensional Hamiltonians.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumFoundations/WignerTwoNPlusOne.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QM-08
(propositions QM-08.1–QM-08.11).
-/

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory

/-! ### Definitions -/

/-- **Rayleigh–Schrödinger equations to all orders.** `ψ k` is the order-`k` state correction
`ψ⁽ᵏ⁾` and `E k` the order-`k` energy correction `E⁽ᵏ⁾` of the reference level `g` of
`H(λ) = diagonal e + λ V`, in intermediate normalization:
* `reference`: `ψ⁽⁰⁾ = |g⟩`;
* `normalization`: `⟨g|ψ⁽ᵏ⁾⟩ = 0` for `k ≥ 1`;
* `zeroth`: `E⁽⁰⁾ = e g`;
* `order k`: the coefficient of `λᵏ⁺¹` in `H(λ) ψ(λ) = E(λ) ψ(λ)`, componentwise,
  `e i ψ⁽ᵏ⁺¹⁾ᵢ + (V ψ⁽ᵏ⁾)ᵢ = Σ_{j=0}^{k+1} E⁽ʲ⁾ ψ⁽ᵏ⁺¹⁻ʲ⁾ᵢ`.
The order-0 equation `e i ψ⁽⁰⁾ᵢ = E⁽⁰⁾ ψ⁽⁰⁾ᵢ` follows from the first and third fields. These are
equations for formal power-series coefficients; nothing is said about convergence. Through second
order they are fqchem's `CoefficientEquations` (QM-06), see `rsEquations_coefficientEquations`. -/
structure RSEquations {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (V : Matrix ι ι ℂ)
    (g : ι) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) : Prop where
  reference : ψ 0 = Pi.single g 1
  normalization (k : ℕ) : ψ (k + 1) g = 0
  zeroth : E 0 = e g
  order (k : ℕ) (i : ι) : (e i : ℂ) * ψ (k + 1) i + (V *ᵥ ψ k) i =
    ∑ j ∈ Finset.range (k + 2), E j * ψ (k + 1 - j) i

/-- The explicit Rayleigh–Schrödinger state corrections, by recursion on the order:
`ψ⁽⁰⁾ = |g⟩`, `ψ⁽ᵏ⁺¹⁾_g = 0`, and for `i ≠ g`
`ψ⁽ᵏ⁺¹⁾ᵢ = [(V ψ⁽ᵏ⁾)ᵢ − Σ_{j=0}^{k−1} E⁽ʲ⁺¹⁾ ψ⁽ᵏ⁻ʲ⁾ᵢ] / (e g − e i)`, with
`E⁽ʲ⁺¹⁾ = (V ψ⁽ʲ⁾)_g` (`rsEnergy`) written out. This is the reduced-resolvent recursion
`ψ⁽ᵏ⁺¹⁾ = R₀ (V ψ⁽ᵏ⁾ − Σ E⁽ʲ⁺¹⁾ ψ⁽ᵏ⁻ʲ⁾)` with `R₀ = Q (E⁽⁰⁾ − H₀)⁻¹ Q`; at order one it is fqchem's
`firstResponse`. If some `e i = e g` with `i ≠ g`, Lean's convention `x / 0 = 0` still defines
the expression, but it is shown to solve the equations only for a non-degenerate level. -/
noncomputable def rsState {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) : ℕ → ι → ℂ
  | 0 => Pi.single g 1
  | k + 1 => fun i => if i = g then 0 else
      ((V *ᵥ rsState e V g k) i -
        ∑ j : Fin k, (V *ᵥ rsState e V g j) g * rsState e V g (k - j) i) /
        ((e g - e i : ℝ) : ℂ)
termination_by k => k
decreasing_by
  all_goals omega

/-- The explicit Rayleigh–Schrödinger energy corrections: `E⁽⁰⁾ = e g` and
`E⁽ᵏ⁺¹⁾ = ⟨g|V|ψ⁽ᵏ⁾⟩ = (V ψ⁽ᵏ⁾)_g` with `ψ⁽ᵏ⁾ = rsState e V g k`. -/
noncomputable def rsEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) : ℕ → ℂ
  | 0 => e g
  | k + 1 => (V *ᵥ rsState e V g k) g

/-! ### Existence, uniqueness and the link to QM-06 -/

/-- **QM-08.1 · The recursive corrections solve the Rayleigh–Schrödinger equations.** For a
non-degenerate reference level (`e i ≠ e g` for `i ≠ g`), `rsState`, `rsEnergy` satisfy
`RSEquations` to every order. No Hermiticity is needed here. -/
theorem rsEquations_rsState {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) :
    RSEquations e V g (rsState e V g) (rsEnergy e V g) := by
  sorry

/-- **QM-08.2 · Uniqueness of the Rayleigh–Schrödinger coefficients.** For a non-degenerate
reference level, every solution of `RSEquations` is the recursive one. -/
theorem rsEquations_unique {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) :
    ψ = rsState e V g ∧ E = rsEnergy e V g := by
  sorry

/-- **QM-08.3 · Agreement with QM-06 through second order.** Any all-order solution, truncated
after second order, solves fqchem's coefficient equations `CoefficientEquations` (QM-06) with
`a = ψ⁽¹⁾`, `b = ψ⁽²⁾`, `E₁ = E⁽¹⁾`, `E₂ = E⁽²⁾`. No hypotheses on `e` or `V`. -/
theorem rsEquations_coefficientEquations {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    CoefficientEquations e V g (ψ 1) (ψ 2) (E 1) (E 2) := by
  sorry

/-- **QM-08.4 · Low orders in closed form (QM-06).** For a non-degenerate level and Hermitian
`V`, every solution has `E⁽¹⁾ = V_gg`, `ψ⁽¹⁾ = firstResponse` (`V_ig / (e g − e i)` for `i ≠ g`) and
`E⁽²⁾ = quadraticShift = Σ_{i≠g} |V_ig|² / (e g − e i)`, by fqchem's `nondegenerateExpansion`. -/
theorem rsEquations_low_orders {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (hV : V.IsHermitian)
    (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    E 1 = V g g ∧ ψ 1 = firstResponse e V g ∧ E 2 = (quadraticShift e V g : ℂ) := by
  sorry

/-! ### Wigner's 2n+1 rule -/

/-- **QM-08.5 · Reality of all energy corrections.** For Hermitian `V` every energy correction
of a solution is real: `conj E⁽ᵐ⁾ = E⁽ᵐ⁾`. No non-degeneracy is assumed. -/
theorem rsEquations_energy_real {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (m : ℕ) :
    star (E m) = E m := by
  sorry

/-- **QM-08.6 · Interchange (split) formula.** For Hermitian `V` and every `p, q ≥ 0`,
`E⁽ᵖ⁺ᵠ⁺¹⁾ = ⟨ψ⁽ᵖ⁾|V|ψ⁽ᵠ⁾⟩ − Σ_{k=1}^{p} Σ_{l=1}^{q} E⁽ᵖ⁺ᵠ⁺¹⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`,
where `⟨x|y⟩ = Σᵢ conj xᵢ yᵢ` (`star x ⬝ᵥ y`). With `p = 0` this is `E⁽ᵐ⁾ = ⟨g|V|ψ⁽ᵐ⁻¹⁾⟩`.
The energies on the right have orders `≤ p + q − 1`. Holds for any solution of `RSEquations`,
non-degenerate or not. -/
theorem wigner_energy_split {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (p q : ℕ) :
    E (p + q + 1) = star (ψ p) ⬝ᵥ (V *ᵥ ψ q) -
      ∑ k ∈ Finset.Icc 1 p, ∑ l ∈ Finset.Icc 1 q,
        E (p + q + 1 - k - l) * (star (ψ k) ⬝ᵥ ψ l) := by
  sorry

/-- **QM-08.7 · Wigner's 2n+1 rule, odd orders.** For Hermitian `V`,
`E⁽²ⁿ⁺¹⁾ = ⟨ψ⁽ⁿ⁾|V|ψ⁽ⁿ⁾⟩ − Σ_{k=1}^{n} Σ_{l=1}^{n} E⁽²ⁿ⁺¹⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`:
the energy of order `2n+1` uses only `ψ⁽⁰⁾, …, ψ⁽ⁿ⁾` and energies of order `≤ 2n − 1`. -/
theorem wigner_two_n_plus_one {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (n : ℕ) :
    E (2 * n + 1) = star (ψ n) ⬝ᵥ (V *ᵥ ψ n) -
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        E (2 * n + 1 - k - l) * (star (ψ k) ⬝ᵥ ψ l) := by
  sorry

/-- **QM-08.8 · Wigner's rule, even orders.** For Hermitian `V`,
`E⁽²ⁿ⁺²⁾ = ⟨ψ⁽ⁿ⁾|V|ψ⁽ⁿ⁺¹⁾⟩ − Σ_{k=1}^{n} Σ_{l=1}^{n+1} E⁽²ⁿ⁺²⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`:
the energy of order `2m` (`m = n + 1`) uses only `ψ⁽⁰⁾, …, ψ⁽ᵐ⁾` (the `2n` rule). -/
theorem wigner_two_n_plus_two {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (n : ℕ) :
    E (2 * n + 2) = star (ψ n) ⬝ᵥ (V *ᵥ ψ (n + 1)) -
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 (n + 1),
        E (2 * n + 2 - k - l) * (star (ψ k) ⬝ᵥ ψ l) := by
  sorry

/-- **QM-08.9 · Third-order energy from the first-order state (n = 1).** For Hermitian `V`,
`E⁽³⁾ = ⟨ψ⁽¹⁾|V|ψ⁽¹⁾⟩ − E⁽¹⁾ ⟨ψ⁽¹⁾|ψ⁽¹⁾⟩ = ⟨ψ⁽¹⁾|V − E⁽¹⁾|ψ⁽¹⁾⟩`. -/
theorem wigner_third_order {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) :
    E 3 = star (ψ 1) ⬝ᵥ (V *ᵥ ψ 1) - E 1 * (star (ψ 1) ⬝ᵥ ψ 1) := by
  sorry

/-- **QM-08.10 · The states through order n determine the energies through order 2n+1.** For
Hermitian `V`, two solutions of `RSEquations` (same `e`, `V`, `g`) whose state corrections agree
through order `n` have the same energy corrections through order `2n + 1`. Under non-degeneracy
this also follows from uniqueness (QM-08.2); it is stated without that hypothesis. -/
theorem wigner_energy_determined {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ ψ' : ℕ → ι → ℂ) (E E' : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (h' : RSEquations e V g ψ' E') (n : ℕ)
    (hψ : ∀ k ≤ n, ψ k = ψ' k) :
    ∀ m ≤ 2 * n + 1, E m = E' m := by
  sorry

/-- **QM-08.11 · Third-order energy as a sum over states.** For a non-degenerate level and
Hermitian `V`, every solution has the textbook third-order energy
`E⁽³⁾ = Σ_{m,n≠g} V_gm V_mn V_ng / ((e g − e m)(e g − e n)) − V_gg Σ_{n≠g} |V_ng|² / (e g − e n)²`. -/
theorem thirdOrder_sumOverStates {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (hV : V.IsHermitian)
    (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    E 3 = ∑ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
        V g m * V m n * V n g / (((e g - e m : ℝ) : ℂ) * ((e g - e n : ℝ) : ℂ)) -
      V g g * ∑ n ∈ Finset.univ.erase g,
        (Complex.normSq (V n g) : ℂ) / ((e g - e n : ℝ) : ℂ) ^ 2 := by
  sorry
end Coelestis.QuantumFoundations
