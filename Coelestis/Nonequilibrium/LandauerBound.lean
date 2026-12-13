import QM.Finite.GibbsVariational
import QuantumInfo.Entropy.SSA
import QuantumInfo.Operators.Unitary

/-!
# NE-13 · Landauer bound (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/LandauerBound.lean`, under the
same names. Catalogue id NE-13.

**Theory.** Landauer's principle: erasing information costs heat. Resetting one bit that is
equally likely to be `0` or `1` dissipates at least `k_B T ln 2` into a thermal environment at
temperature `T`.

**Setting (Reeb–Wolf model of the reservoir).** A system with finite state space `dS` and a
reservoir with finite state space `dR` and Hermitian Hamiltonian `H_R`. Initially the system is in
any density matrix `ρ`, the reservoir is in its Gibbs state `γ = e^{−βH_R}/Z` with
`β = 1/(k_B T)` (lean_dft `QM.Finite.gibbsState`), and the two are uncorrelated (`ρ ⊗ γ`). The
process is any joint unitary `U` on system plus reservoir (Physlib `U ◃ ·`); the final state is
`τ = U (ρ ⊗ γ) U†` with marginals `ρ'_S` and `σ'_R`. The heat dissipated is the increase of the
reservoir's mean energy, `Q = Tr(σ'_R H_R) − Tr(γ H_R)` (`heat`). Entropies are von Neumann
entropies in nats (Physlib `Sᵥₙ`); for diagonal states they are Shannon entropies (`Hₛ`).
The physical assumptions are exactly these: a finite reservoir that starts thermal, no initial
correlations, and closed unitary evolution of system plus reservoir; nothing is assumed about
the second law, which is derived.

**Main results.**
* `reservoir_entropy_le_heat`: Clausius for the reservoir, `S(σ'_R) − S(γ) ≤ β Q`, from the Gibbs
  variational principle (SM-02, `QM.Finite.freeEnergy_le`).
* `entropy_balance`: `S(ρ) + S(γ) ≤ S(ρ'_S) + S(σ'_R)`, from unitary invariance, additivity on
  product states and subadditivity of the von Neumann entropy.
* `landauer_bound`: `k_B T (S(ρ) − S(ρ'_S)) ≤ Q` (Reeb and Wolf, New J. Phys. 16, 103011 (2014),
  doi 10.1088/1367-2630/16/10/103011, checked against Crossref; not yet a catalogue `ref`).
* `landauer_bound_classical`: the same with Shannon entropies, `k_B T (H(p) − H(p')) ≤ Q`, when
  the initial and final system states are classical (diagonal) distributions `p`, `p'`.
* `landauer_erasure_bit`, `landauer_erasure_bits`: a maximally mixed bit (or `n`-bit register)
  is reset with `Q ≥ k_B T ln 2 − k_B T S(ρ'_S)` (respectively `n k_B T ln 2 − k_B T S(ρ'_S)`).
* `work_ge_neqFreeEnergy_change`: with a system Hamiltonian `H_S` and work
  `W = ΔTr(ρ_S H_S) + Q` (`work`, energy conservation for the driven unitary), `W ≥ ΔF` with
  the nonequilibrium free energy `F(ρ) = Tr(ρ H_S) − k_B T S(ρ)` (`neqFreeEnergy`).
* `entropy_balance_exact`: exact entropy balance, `I(S':R') = (S(σ'_R) − S(σ)) − (S(ρ) − S(ρ'_S))`,
  from unitary invariance and additivity on product states.
* `reservoir_relative_entropy_eq`: reservoir relative-entropy identity,
  `D(σ'_R ‖ γ) = β Q − (S(σ'_R) − S(γ))`, from `QM.Finite.qRelativeEnt_gibbsState` and
  `QM.Finite.freeEnergy_gibbsState` (finite because `γ` has full rank).
* `landauer_exact`: exact Reeb–Wolf Landauer equality (Theorem 3),
  `β Q = (S(ρ) − S(ρ'_S)) + I(S':R') + D(σ'_R ‖ γ)`.

**Why the erasure bound keeps the residual entropy `S(ρ'_S)`.** With a finite reservoir at
`T > 0` the Gibbs state has full rank, so `ρ ⊗ γ` and its unitary image have full rank whenever
`ρ` does, and the system can never be reset to an exactly pure state (a third-law statement that
Reeb and Wolf prove; it is not formalized here). A hypothesis "the final system state is pure"
would therefore be vacuous for a maximally mixed initial bit; the bound is stated with the entropy
left in the bit instead, and gives `k_B T ln 2` in the limit of a perfect reset.

**Not covered here.** The saturation characterization (`β Q = ΔS ↔ τ = ρ'_S ⊗ γ`) and
finite-size corrections of Reeb–Wolf; the third-law no-go above; infinite-dimensional reservoirs; initial system–reservoir
correlations; Markovian (master-equation) or stochastic-thermodynamics models of erasure; the
logical-irreversibility argument in Landauer's original paper. The vendored
`Englib.Nanotechnology.Landauer` concerns Landauer's *conductance* formula and is unrelated.

**Proof sketch.** Entropy is unitarily invariant and additive on products, so subadditivity of
the final state gives `S(ρ) + S(γ) = S(τ) ≤ S(ρ'_S) + S(σ'_R)`. The Gibbs variational principle
`F_eq ≤ Tr(σ'_R H_R) − β⁻¹ S(σ'_R)`, with equality at `γ`, gives `S(σ'_R) − S(γ) ≤ β Q`. Together:
`S(ρ) − S(ρ'_S) ≤ β Q`. Additivity on products comes from Physlib's identity of the mutual
information with a relative entropy, `I(ρ ⊗ σ) = D(ρ ⊗ σ ‖ ρ ⊗ σ) = 0`. The erasure corollaries
use `S(uniform) = log |dS|`. For the exact Reeb–Wolf equality, unfolding `qMutualInfo` with
unitary invariance and product additivity yields `I(S':R') = ΔS_R − ΔS`, while
`qRelativeEnt_gibbsState` and `freeEnergy_gibbsState` give `D(σ'_R ‖ γ) = β Q − ΔS_R`; adding
the two identities gives `β Q = ΔS + I(S':R') + D(σ'_R ‖ γ)`.
-/

namespace Coelestis.Nonequilibrium

open Matrix MState QM.Finite

/-- Heat dissipated into the reservoir: the increase `Tr(σ' H_R) − Tr(σ H_R)` of the reservoir's
mean energy when its state changes from `σ` to `σ'`. -/
noncomputable def heat {dR : Type*} [Fintype dR] [DecidableEq dR] (H : Matrix dR dR ℂ)
    (σ σ' : MState dR) : ℝ :=
  (trace (σ'.M.mat * H)).re - (trace (σ.M.mat * H)).re

/-- Nonequilibrium free energy `F(ρ) = Tr(ρ H) − k_B T S(ρ)` of a state `ρ` with Hamiltonian `H`
at temperature `T` (`kT` stands for the product `k_B T`). -/
noncomputable def neqFreeEnergy {d : Type*} [Fintype d] [DecidableEq d] (H : Matrix d d ℂ)
    (kT : ℝ) (ρ : MState d) : ℝ :=
  (trace (ρ.M.mat * H)).re - kT * Sᵥₙ ρ

/-- Work done on system plus reservoir by the driving unitary: the change of the system's mean
energy plus the heat that flows into the reservoir (energy conservation). -/
noncomputable def work {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR] [DecidableEq dR]
    (HS : Matrix dS dS ℂ) (HR : Matrix dR dR ℂ) (ρ : MState dS) (σ : MState dR)
    (τ : MState (dS × dR)) : ℝ :=
  ((trace (τ.traceRight.M.mat * HS)).re - (trace (ρ.M.mat * HS)).re) + heat HR σ τ.traceLeft

/-! ### Facts about von Neumann entropy -/

/-- Entropy is additive on product states: the mutual information of `ρ ⊗ σ` is the relative
entropy of `ρ ⊗ σ` to itself, which is zero. -/
private theorem Sᵥₙ_prod {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (ρ : MState d₁) (σ : MState d₂) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ := by
  have h := qMutualInfo_as_qRelativeEnt (ρ ⊗ᴹ σ)
  rw [traceRight_prod_eq, traceLeft_prod_eq, qRelEntropy_self] at h
  have h0 : qMutualInfo (ρ ⊗ᴹ σ) = 0 := EReal.coe_eq_zero.mp h
  simp only [qMutualInfo, traceRight_prod_eq, traceLeft_prod_eq] at h0
  linarith

/-- Entropy is invariant under unitary conjugation: the spectrum does not change. -/
private theorem Sᵥₙ_uConj {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (U : 𝐔[d]) :
    Sᵥₙ (U ◃ ρ) = Sᵥₙ ρ := by
  simp [Sᵥₙ]

/-- The entropy of a classical (diagonal) state is the Shannon entropy of its distribution. -/
private theorem Sᵥₙ_ofClassical' {d : Type*} [Fintype d] [DecidableEq d]
    (p : ProbDistribution d) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  have h_diag : (MState.ofClassical p).M = HermitianMat.diagonal ℂ (fun x => p x) := rfl
  rw [h_diag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp [Hₛ, H₁]

/-- The maximally mixed state on `d` has entropy `log |d|`. -/
private theorem Sᵥₙ_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    Sᵥₙ (MState.uniform : MState d) = Real.log (Finset.univ.card (α := d)) := by
  rw [MState.uniform, Sᵥₙ_ofClassical', Hₛ_uniform]

/-! ### Landauer's principle -/

/-- **Clausius inequality for a thermal reservoir** (from the Gibbs variational principle, SM-02).
If a reservoir starts in its Gibbs state `γ = e^{−βH}/Z` and ends in any state `σ'`, its entropy
grows by at most `β` times the heat it absorbs: `S(σ') − S(γ) ≤ β Q`. -/
theorem reservoir_entropy_le_heat {dR : Type*} [Fintype dR] [DecidableEq dR] [Nonempty dR]
    {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (σ' : MState dR) :
    Sᵥₙ σ' - Sᵥₙ (gibbsState hH β) ≤ β * heat H (gibbsState hH β) σ' := by
  have h1 := freeEnergy_le hH hβ σ'
  have h2 := freeEnergy_gibbsState hH hβ
  unfold heat
  have h3 : β⁻¹ * (Sᵥₙ σ' - Sᵥₙ (gibbsState hH β)) ≤
      (trace (σ'.M.mat * H)).re - (trace ((gibbsState hH β).M.mat * H)).re := by linarith
  have := mul_le_mul_of_nonneg_left h3 hβ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at this

/-- **Entropy balance.** If system and reservoir start uncorrelated, in `ρ ⊗ σ`, and evolve by a
joint unitary `U`, the sum of the final marginal entropies is at least the initial total entropy:
`S(ρ) + S(σ) ≤ S(ρ'_S) + S(σ'_R)`. -/
theorem entropy_balance {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR]
    [DecidableEq dR] (ρ : MState dS) (σ : MState dR) (U : 𝐔[dS × dR]) :
    Sᵥₙ ρ + Sᵥₙ σ ≤ Sᵥₙ (U ◃ (ρ ⊗ᴹ σ)).traceRight + Sᵥₙ (U ◃ (ρ ⊗ᴹ σ)).traceLeft := by
  have h := Sᵥₙ_subadditivity (U ◃ (ρ ⊗ᴹ σ))
  rwa [Sᵥₙ_uConj, Sᵥₙ_prod] at h

/-- **Landauer's principle (Reeb–Wolf form).** A system in state `ρ` interacts by a joint unitary
`U` with a reservoir that starts in its Gibbs state at temperature `T` (`β = 1/(k_B T)`). The heat
dissipated into the reservoir is at least `k_B T` times the decrease of the system's entropy:
`k_B T (S(ρ) − S(ρ'_S)) ≤ Q`. -/
theorem landauer_bound {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR]
    [DecidableEq dR] [Nonempty dR] {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {kB T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (ρ : MState dS) (U : 𝐔[dS × dR]) :
    kB * T * (Sᵥₙ ρ - Sᵥₙ (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceRight) ≤
      heat H (gibbsState hH (kB * T)⁻¹) (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceLeft := by
  have hkT : 0 < kB * T := mul_pos hkB hT
  have h1 := entropy_balance ρ (gibbsState hH (kB * T)⁻¹) U
  have h2 := reservoir_entropy_le_heat hH (inv_pos.mpr hkT)
    (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceLeft
  have h3 : Sᵥₙ ρ - Sᵥₙ (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceRight ≤
      (kB * T)⁻¹ * heat H (gibbsState hH (kB * T)⁻¹)
        (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceLeft := by
    linarith
  have := mul_le_mul_of_nonneg_left h3 hkT.le
  rwa [← mul_assoc, mul_inv_cancel₀ hkT.ne', one_mul] at this

/-- **Landauer's principle, classical (Shannon) form.** If the system starts in the classical
state of a probability distribution `p` and ends in the classical state of `p'`, the dissipated
heat is at least `k_B T (H(p) − H(p'))`, Shannon entropies in nats. -/
theorem landauer_bound_classical {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR]
    [DecidableEq dR] [Nonempty dR] {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {kB T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (p p' : ProbDistribution dS) (U : 𝐔[dS × dR])
    (hFinal : (U ◃ (MState.ofClassical p ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceRight =
      MState.ofClassical p') :
    kB * T * (Hₛ p - Hₛ p') ≤
      heat H (gibbsState hH (kB * T)⁻¹)
        (U ◃ (MState.ofClassical p ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceLeft := by
  have h := landauer_bound hH hkB hT (MState.ofClassical p) U
  rwa [hFinal, Sᵥₙ_ofClassical', Sᵥₙ_ofClassical'] at h

/-- **Erasure of one bit.** Resetting a bit that starts maximally mixed (each value with
probability `1/2`) dissipates at least `k_B T ln 2`, less `k_B T` times the entropy left in the
bit: `k_B T ln 2 − k_B T S(ρ'_S) ≤ Q`. For a perfect reset (`S(ρ'_S) = 0`) this is `k_B T ln 2`. -/
theorem landauer_erasure_bit {dR : Type*} [Fintype dR] [DecidableEq dR] [Nonempty dR]
    {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (U : 𝐔[Fin 2 × dR]) :
    kB * T * Real.log 2 -
        kB * T * Sᵥₙ (U ◃ (MState.uniform ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceRight ≤
      heat H (gibbsState hH (kB * T)⁻¹)
        (U ◃ (MState.uniform ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceLeft := by
  have h := landauer_bound hH hkB hT (MState.uniform : MState (Fin 2)) U
  rw [Sᵥₙ_uniform] at h
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  linarith

/-- **Erasure of `n` bits.** Resetting an `n`-bit register `Fin n → Fin 2` that starts maximally
mixed dissipates at least `n k_B T ln 2`, less `k_B T` times the entropy left in the register. -/
theorem landauer_erasure_bits {dR : Type*} [Fintype dR] [DecidableEq dR] [Nonempty dR]
    {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (n : ℕ)
    (U : 𝐔[(Fin n → Fin 2) × dR]) :
    n * (kB * T * Real.log 2) -
        kB * T * Sᵥₙ (U ◃ (MState.uniform ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceRight ≤
      heat H (gibbsState hH (kB * T)⁻¹)
        (U ◃ (MState.uniform ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceLeft := by
  have h := landauer_bound hH hkB hT (MState.uniform : MState (Fin n → Fin 2)) U
  rw [Sᵥₙ_uniform] at h
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] at h
  linarith

/-- **Second law, free-energy form.** If the system has Hamiltonian `H_S`, the work done by the
driving unitary (system energy change plus heat into the reservoir) is at least the change of the
system's nonequilibrium free energy `F(ρ) = Tr(ρ H_S) − k_B T S(ρ)`. -/
theorem work_ge_neqFreeEnergy_change {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR]
    [DecidableEq dR] [Nonempty dR] (HS : Matrix dS dS ℂ) {H : Matrix dR dR ℂ}
    (hH : H.IsHermitian) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (ρ : MState dS)
    (U : 𝐔[dS × dR]) :
    neqFreeEnergy HS (kB * T) (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)).traceRight -
        neqFreeEnergy HS (kB * T) ρ ≤
      work HS H ρ (gibbsState hH (kB * T)⁻¹) (U ◃ (ρ ⊗ᴹ gibbsState hH (kB * T)⁻¹)) := by
  have h := landauer_bound hH hkB hT ρ U
  unfold neqFreeEnergy work
  linarith

/-- **Exact entropy balance.** If system and reservoir start uncorrelated, in `ρ ⊗ σ`, and
evolve by a joint unitary `U`, the final system–reservoir quantum mutual information equals the
reservoir entropy increase minus the system entropy decrease:
`I(S':R') = (S(σ'_R) − S(σ)) − (S(ρ) − S(ρ'_S))`. -/
theorem entropy_balance_exact {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR]
    [DecidableEq dR] (ρ : MState dS) (σ : MState dR) (U : 𝐔[dS × dR]) :
    qMutualInfo (U ◃ (ρ ⊗ᴹ σ)) =
      (Sᵥₙ (U ◃ (ρ ⊗ᴹ σ)).traceLeft - Sᵥₙ σ) -
        (Sᵥₙ ρ - Sᵥₙ (U ◃ (ρ ⊗ᴹ σ)).traceRight) := by
  unfold qMutualInfo
  rw [Sᵥₙ_uConj, Sᵥₙ_prod]
  ring

/-- **Reservoir relative-entropy identity.** For a finite reservoir starting in its Gibbs state
`γ = e^{−βH}/Z` (`β > 0`) and ending in any state `σ'`, the quantum relative entropy to `γ`
equals `β Q − (S(σ') − S(γ))`. Since `γ` has full rank (`gibbs_posDef`), `𝐃(σ'‖γ) ≠ ⊤`, so
`.toReal` represents the relative entropy without truncation. -/
theorem reservoir_relative_entropy_eq {dR : Type*} [Fintype dR] [DecidableEq dR] [Nonempty dR]
    {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (σ' : MState dR) :
    (𝐃(σ'‖gibbsState hH β)).toReal =
      β * heat H (gibbsState hH β) σ' - (Sᵥₙ σ' - Sᵥₙ (gibbsState hH β)) := by
  calc
    (𝐃(σ'‖gibbsState hH β)).toReal =
        β * ((trace (σ'.M.mat * H)).re - β⁻¹ * Sᵥₙ σ' -
          ((trace ((gibbsState hH β).M.mat * H)).re - β⁻¹ * Sᵥₙ (gibbsState hH β))) := by
      rw [qRelativeEnt_gibbsState hH hβ σ', freeEnergy_gibbsState hH hβ]
    _ = β * ((trace (σ'.M.mat * H)).re - (trace ((gibbsState hH β).M.mat * H)).re) -
          (β * β⁻¹) * (Sᵥₙ σ' - Sᵥₙ (gibbsState hH β)) := by
      ring
    _ = β * heat H (gibbsState hH β) σ' - (Sᵥₙ σ' - Sᵥₙ (gibbsState hH β)) := by
      rw [mul_inv_cancel₀ hβ.ne', one_mul]
      rfl

/-- **Exact Landauer equality (Reeb–Wolf, Theorem 3).** For an initially uncorrelated finite
system `ρ` and thermal reservoir `γ = e^{−βH}/Z` (`β > 0`) evolving under a joint unitary `U`,
the dissipated heat obeys
`β Q = (S(ρ) − S(ρ'_S)) + I(S':R') + D(σ'_R ‖ γ)`.
Both extra terms are nonnegative, isolating the two sources of irreversibility: final
system–reservoir correlations and displacement of the reservoir from thermal equilibrium. -/
theorem landauer_exact {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR]
    [DecidableEq dR] [Nonempty dR] {H : Matrix dR dR ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) (ρ : MState dS) (U : 𝐔[dS × dR]) :
    β * heat H (gibbsState hH β) (U ◃ (ρ ⊗ᴹ gibbsState hH β)).traceLeft =
      (Sᵥₙ ρ - Sᵥₙ (U ◃ (ρ ⊗ᴹ gibbsState hH β)).traceRight) +
        qMutualInfo (U ◃ (ρ ⊗ᴹ gibbsState hH β)) +
        (𝐃((U ◃ (ρ ⊗ᴹ gibbsState hH β)).traceLeft‖gibbsState hH β)).toReal := by
  have hI := entropy_balance_exact ρ (gibbsState hH β) U
  have hD := reservoir_relative_entropy_eq hH hβ (U ◃ (ρ ⊗ᴹ gibbsState hH β)).traceLeft
  linarith

end Coelestis.Nonequilibrium
