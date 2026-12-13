import CoelestisStatements.CriticalPhenomena.FiniteIsing

/-!
# Griffiths (GKS) correlation inequalities for ferromagnetic Ising models (CP-12)

A configuration of `N` Ising spins assigns `true` (spin +1) or `false` (spin −1) to each site
`i : Fin N`, as in CP-02. For a set of sites `A`, the multi-spin product is
`σ_A = ∏_{i ∈ A} σ_i` (with `σ_∅ = 1`). Couplings `J_A`, one real number for every subset
`A ⊆ Fin N`, give the Boltzmann weight `w(σ) = exp(Σ_A J_A σ_A)`, the partition function
`Z = Σ_σ w(σ)` and the expectation `⟨f⟩ = Σ_σ f(σ) w(σ) / Z`. Each `J_A` already includes the
inverse temperature (`J_A = β × coupling`). Singletons `A = {i}` are external fields, pairs
`A = {i, j}` are exchange bonds, and larger sets are multi-spin interactions. The model is
*ferromagnetic* when every `J_A ≥ 0`.

* **GKS-I**, `gks_first`: if all `J_A ≥ 0`, then `⟨σ_B⟩ ≥ 0` for every set `B`.
* **GKS-II**, `gks_second`: if all `J_A ≥ 0`, then `⟨σ_B σ_C⟩ ≥ ⟨σ_B⟩⟨σ_C⟩` for all `B`, `C`.

Griffiths (1967) proved initial pair-interaction inequalities; Kelly and Sherman (1968)
extended them to Ising spins with arbitrary subset interactions.
* The same two inequalities for the finite-graph Ising model of CP-02 (uniform exchange `J` on
  the edges of a simple graph, uniform field `h`, weight `exp(-β E)`), when `β ≥ 0`, `J ≥ 0`
  and `h ≥ 0`: `ising_gks_first`, `ising_gks_second`, and the special cases `⟨σ_i⟩ ≥ 0` and
  `⟨σ_i σ_j⟩ ≥ 0` (`ising_spin_correlations_nonneg`). CP-02 has no subset couplings, so the
  general model above is a separate definition; its energy is rewritten as such a sum.

Proof sketch. Because `σ_A² = 1`, `exp(J σ_A) = cosh J + σ_A sinh J`, a combination of `σ_∅`
and `σ_A` with nonnegative coefficients when `J ≥ 0`. Products of such combinations stay such
combinations, since `σ_A σ_C = σ_{A Δ C}`; so `w = ∏_A exp(J_A σ_A)` is one, and no power series
is needed. Finally `Σ_σ σ_C = ∏_i Σ_{σ_i = ±1} (σ_i or 1)` is `2^N` for `C = ∅` and `0`
otherwise, hence `Σ_σ σ_B w(σ) ≥ 0`. GKS-II uses duplicate variables: with a second copy
`τ = σ·u` (spinwise product), `Z Σ σ_Bσ_C w − (Σ σ_B w)(Σ σ_C w)` becomes
`Σ_u (1 − u_C) Σ_σ σ_{B Δ C} exp(Σ_A J_A (1 + u_A) σ_A)`, and each inner sum is nonnegative by
the GKS-I argument with the nonnegative couplings `J_A (1 + u_A)`.

Not covered: the infinite-volume limit and its monotonicity consequences; couplings of mixed
sign; spins other than ±1 and extensions to general single-spin measures; the GHS and FKG
inequalities. Kelly and Sherman generalize the inequalities to arbitrary subset interactions
while retaining ±1 spins. The phasetr `ising-model` Lean library also contains GKS, but it
has no licence and is not vendored, so this proof is written directly.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

open CondensedMatter

variable {N : ℕ}

/-- The multi-spin product `σ_A = ∏_{i ∈ A} σ_i`, with `σ_i = ±1`; `σ_∅ = 1`. -/
noncomputable def spinProduct (A : Finset (Fin N)) (σ : Fin N → Bool) : ℝ :=
  ∏ i ∈ A, IsingModel.spin (σ i)

/-- The Boltzmann weight `exp(Σ_A J_A σ_A)` of the multi-spin Ising model. -/
noncomputable def gksWeight (J : Finset (Fin N) → ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (∑ A, J A * spinProduct A σ)

/-- The partition function `Z = Σ_σ exp(Σ_A J_A σ_A)`. -/
noncomputable def gksPartition (J : Finset (Fin N) → ℝ) : ℝ :=
  ∑ σ, gksWeight J σ

/-- The Gibbs expectation `⟨f⟩ = Σ_σ f(σ) exp(Σ_A J_A σ_A) / Z`. -/
noncomputable def gksExpect (J : Finset (Fin N) → ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ σ, f σ * gksWeight J σ) / gksPartition J

/-! ## Main results -/

/-- **First Griffiths (GKS-I) inequality.** For ferromagnetic multi-spin couplings
`J_A ≥ 0`, every spin-product correlation is nonnegative: `⟨σ_B⟩ ≥ 0`. -/
theorem gks_first (J : Finset (Fin N) → ℝ) (hJ : ∀ A, 0 ≤ J A) (B : Finset (Fin N)) :
    0 ≤ gksExpect J (spinProduct B) := by
  sorry

/-- **Second Griffiths (GKS-II) inequality.** For ferromagnetic multi-spin couplings
`J_A ≥ 0`, spin products are positively correlated: `⟨σ_B σ_C⟩ ≥ ⟨σ_B⟩⟨σ_C⟩`. -/
theorem gks_second (J : Finset (Fin N) → ℝ) (hJ : ∀ A, 0 ≤ J A) (B C : Finset (Fin N)) :
    gksExpect J (spinProduct B) * gksExpect J (spinProduct C) ≤
      gksExpect J (fun σ => spinProduct B σ * spinProduct C σ) := by
  sorry

/-! ## Pair couplings and a field: the finite-graph Ising model of CP-02 -/

section FiniteGraph

variable {n : ℕ} {g : SimpleGraph (Fin n)}

/-- **GKS-I for the CP-02 model.** For a ferromagnetic finite-graph Ising model
(`J ≥ 0`, `h ≥ 0`) at inverse temperature `β ≥ 0`, `⟨σ_B⟩ ≥ 0` for every set `B` of sites. -/
theorem ising_gks_first (model : IsingModel g) (β : ℝ) (hβ : 0 ≤ β) (hJ : 0 ≤ model.J)
    (hh : 0 ≤ model.h) (B : Finset (Fin n)) :
    0 ≤ ∑ σ, isingGibbs model β σ * spinProduct B σ := by
  sorry

/-- For a ferromagnetic finite-graph Ising model, the magnetization of every site and the
spin-spin correlation of every pair of sites are nonnegative:
`⟨σ_i⟩ ≥ 0` and `⟨σ_i σ_j⟩ ≥ 0`. -/
theorem ising_spin_correlations_nonneg (model : IsingModel g) (β : ℝ) (hβ : 0 ≤ β)
    (hJ : 0 ≤ model.J) (hh : 0 ≤ model.h) (i j : Fin n) :
    0 ≤ ∑ σ, isingGibbs model β σ * IsingModel.spin (σ i) ∧
      0 ≤ ∑ σ, isingGibbs model β σ * (IsingModel.spin (σ i) * IsingModel.spin (σ j)) := by
  sorry

/-- **GKS-II for the CP-02 model.** For a ferromagnetic finite-graph Ising model
(`J ≥ 0`, `h ≥ 0`, `β ≥ 0`), `⟨σ_B σ_C⟩ ≥ ⟨σ_B⟩⟨σ_C⟩` for all sets `B`, `C` of sites. -/
theorem ising_gks_second (model : IsingModel g) (β : ℝ) (hβ : 0 ≤ β) (hJ : 0 ≤ model.J)
    (hh : 0 ≤ model.h) (B C : Finset (Fin n)) :
    (∑ σ, isingGibbs model β σ * spinProduct B σ) *
        (∑ σ, isingGibbs model β σ * spinProduct C σ) ≤
      ∑ σ, isingGibbs model β σ * (spinProduct B σ * spinProduct C σ) := by
  sorry

end FiniteGraph

end Coelestis.CriticalPhenomena
