import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OR-04 · Curtin–Hammett principle, pre-equilibrium form (statement)

**Theory.** Two conformers `A ⇌ B` interconvert with forward and backward rate constants
`k_f`, `k_b`, so that `K = k_f / k_b = [B]/[A]` at conformational equilibrium. Each conformer
reacts irreversibly to its own product, `A → P_A` with rate constant `k_A` and `B → P_B` with
rate constant `k_B`. When the interconversion is fast compared with product formation, the
conformers stay at equilibrium throughout the reaction, and the product ratio is
`[P_B]/[P_A] = K k_B / k_A`. Through the Eyring form `k = (k_B T / h) e^{−ΔG‡/RT}` and
`K = e^{−(G_B − G_A)/RT}`, this ratio is `exp(−(G‡_B − G‡_A)/RT)`: the conformer free energies
`G_A`, `G_B` cancel, and only the difference of the two transition-state free energies counts.

**Setting.** Concentrations are real functions of time `A B P_A P_B : ℝ → ℝ`, defined on all of
`ℝ` for convenience (only `t ≥ 0` is meaningful). In the physical model `K`, `k_A`, `R`, and
`T` are positive and `k_B` is nonnegative. The algebraic theorems below need only the hypotheses
shown in their individual signatures; in particular they allow nonphysical values of `k_B` or
`R`. All dynamical assumptions are explicit hypotheses:
* `hPre` (pre-equilibrium, the Curtin–Hammett assumption): `B t = K · A t` for all `t`;
* `hPA`, `hPB` (product formation): `d[P_A]/dt = k_A [A]`, `d[P_B]/dt = k_B [B]`;
* `hPA0`, `hPB0`: no product at `t = 0`;
* `hMass` (conformer depletion, used only for the ratio at `t > 0`): the total conformer
  concentration decreases by product formation, `d([A] + [B])/dt = −(k_A [A] + k_B [B])`;
* `hInit`: the initial conformer amounts are not both zero, `0 < A 0 + B 0`.
No initial ratio of `A 0` and `B 0` is imposed beyond the pre-equilibrium hypothesis itself.

The rate law with an Eyring rate constant is not derived here (that is RT-05); `eyringRate`
only records the Eyring form with the activation free energy `ΔG‡` measured from the reacting
conformer, and `conformerEquilibriumConstant` the Boltzmann form of `K`.

**Not covered here.** The exact linear system `A ⇌ B`, `A → P_A`, `B → P_B` with finite `k_f`,
`k_b`, and the statement that its product ratio tends to `K k_B / k_A` in the limit
`k_f, k_b → ∞` with `K` fixed; the opposite regime of slow interconversion (kinetic quench),
where the ratio reflects the initial conformer populations; transmission coefficients other than
`1`; more than two conformers.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Organic/CurtinHammett.lean` under the same names.
-/

namespace Coelestis.Organic

/-- Eyring rate constant `(k_B T / h) exp(−ΔG‡ / (R T))` with transmission coefficient `1`. -/
noncomputable def eyringRate (kBoltz h R T dG : ℝ) : ℝ :=
  kBoltz * T / h * Real.exp (-dG / (R * T))

/-- Conformational equilibrium constant `K = [B]/[A] = exp(−(G_B − G_A) / (R T))`. -/
noncomputable def conformerEquilibriumConstant (R T GA GB : ℝ) : ℝ :=
  Real.exp (-(GB - GA) / (R * T))

/-- **Curtin–Hammett, linear form.** Under pre-equilibrium `B = K A`, with products formed from
zero at rates `k_A A` and `k_B B`, the product amounts satisfy `P_B(t) = (K k_B / k_A) P_A(t)` at
every time. -/
theorem curtinHammett_products {A B PA PB : ℝ → ℝ} {K kA kB : ℝ} (hkA : kA ≠ 0)
    (hPre : ∀ t, B t = K * A t)
    (hPA : ∀ t, HasDerivAt PA (kA * A t) t) (hPB : ∀ t, HasDerivAt PB (kB * B t) t)
    (hPA0 : PA 0 = 0) (hPB0 : PB 0 = 0) (t : ℝ) :
    PB t = K * kB / kA * PA t := by
  sorry

/-- Under pre-equilibrium and conformer depletion by product formation, the conformer `A` stays
present at every time, provided the initial conformer amounts are not both zero. -/
theorem curtinHammett_conformer_pos {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t)
    (hInit : 0 < A 0 + B 0) (t : ℝ) :
    0 < A t := by
  sorry

/-- **Curtin–Hammett principle.** Under pre-equilibrium, conformer depletion by product formation
and product formation from zero, the product ratio at every positive time is `K k_B / k_A`,
whatever the (not both zero) initial conformer amounts. -/
theorem curtinHammett_ratio {A B PA PB : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K) (hkA : 0 < kA)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t)
    (hInit : 0 < A 0 + B 0)
    (hPA : ∀ t, HasDerivAt PA (kA * A t) t) (hPB : ∀ t, HasDerivAt PB (kB * B t) t)
    (hPA0 : PA 0 = 0) (hPB0 : PB 0 = 0) {t : ℝ} (ht : 0 < t) :
    PB t / PA t = K * kB / kA := by
  sorry

/-- **Curtin–Hammett, free-energy form.** With Eyring rate constants measured from each conformer,
`k_A` with barrier `G‡_A − G_A` and `k_B` with barrier `G‡_B − G_B`, and the Boltzmann `K`, the
product ratio `K k_B / k_A` equals `exp(−(G‡_B − G‡_A) / (R T))`: the conformer free energies
cancel. -/
theorem curtinHammett_freeEnergy (kBoltz h R T GA GB GTSA GTSB : ℝ)
    (hkBoltz : 0 < kBoltz) (hh : 0 < h) (hT : 0 < T) :
    conformerEquilibriumConstant R T GA GB * eyringRate kBoltz h R T (GTSB - GB) /
        eyringRate kBoltz h R T (GTSA - GA) =
      Real.exp (-(GTSB - GTSA) / (R * T)) := by
  sorry

end Coelestis.Organic
