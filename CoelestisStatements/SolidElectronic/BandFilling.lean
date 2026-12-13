import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# BS-04 · Band filling: a band insulator has an even number of electrons per cell (statement)

**Theory.** In Wilson's band theory of solids (1931), non-interacting electrons in a crystal fill
Bloch states in order of energy. Each band contains one orbital per crystal momentum, hence `N`
orbitals on a lattice of `N` primitive cells, and with spin degeneracy `2N` electron states. The
ground state is insulating when the Fermi level falls in a gap between whole bands, so that every
band is either completely filled or completely empty. Then the electron count is `2 m N` for `m`
filled bands, and the number of electrons per primitive cell `ν = N_e / N = 2 m` is even.
Contrapositively, an odd number of electrons per cell cannot give a band insulator: band theory
predicts a metal.

**Setting.** A finite crystal-momentum set `BZ` (any `Fintype`, for example `Fin N` or `ZMod N`
for a periodic chain of `N` cells), `N = |BZ|`; `b` bands indexed by `Fin b` and two spin states
`Fin 2`. The band energies `ε n k σ` are given real numbers (the eigenvalues of the Bloch
Hamiltonian, not constructed here). The electron count below an energy `μ` is the number of
spin-orbitals `(n, k, σ)` with `ε n k σ < μ`.

**Assumptions, all explicit hypotheses.**
* Non-interacting electrons: the ground state is the filled Fermi sea of the given energies; this
  is built into the counting `countBelow`.
* Spin degeneracy, `hSpin : ∀ n k, ε n k 0 = ε n k 1` (no spin-orbit splitting, no Zeeman field,
  no magnetic order). Without it a spin-split band can hold `N` electrons and `ν` may be odd.
* Band insulator, `IsBandInsulator`: some `μ` separates whole band channels
  (`SeparatesBands`). Merely having no state at `μ` (`NoStateAt`) is weaker: on a finite `k`
  grid a partly filled band can avoid `μ`, and then `N_e` is even but `ν` need not be.
* `N ≥ 1` (`0 < Fintype.card BZ`) wherever `ν` is extracted from `N_e = ν N`.
* For the sorted form, `hSorted`: at each `(k, σ)` the energies increase with the band index, and
  the gap condition `max_k ε_{m-1}(k) < μ < min_k ε_m(k)` is written pointwise for all `k`.

**Results.** One band holds `2N` electrons (`bandCount_of_filled`); with spin degeneracy the count
below any `μ` is `2 · #{(n, k) : ε_n(k) < μ}`, hence even (`countBelow_eq_two_mul`,
`even_countBelow`); under whole-band separation the count is `2 m N`
(`countBelow_of_separates`, `countBelow_of_sorted_gap`), so `ν` is even
(`filling_even_of_isBandInsulator`, `filling_eq_of_sorted_gap`), and odd `ν` rules out a band
insulator (`not_isBandInsulator_of_odd`).

**Not covered here.** Interactions: Mott insulators, which are insulating at odd filling because of
electron–electron repulsion, are exactly what this statement does not describe. The
Lieb–Schultz–Mattis theorem and its higher-dimensional extensions are not covered. Nor are
spin-orbit coupling, magnetic order, band topology, the construction of the bands from a Bloch
Hamiltonian, the thermodynamic limit, or semimetallic band overlap beyond the definitions here.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/BandFilling.lean` under the same names.
-/

namespace Coelestis.SolidElectronic

open Finset

variable {b : ℕ} {BZ : Type*} [Fintype BZ]

/-- Number of spin-orbitals `(n, k, σ)` with energy strictly below `μ`: the electron count of the
non-interacting ground state whose Fermi level lies at `μ`. -/
noncomputable def countBelow (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) : ℕ :=
  (univ.filter fun s : Fin b × BZ × Fin 2 => ε s.1 s.2.1 s.2.2 < μ).card

/-- Number of states `(k, σ)` of band `n` with energy strictly below `μ`. -/
noncomputable def bandCount (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (n : Fin b) : ℕ :=
  (univ.filter fun s : BZ × Fin 2 => ε n s.1 s.2 < μ).card

/-- No spin-orbital has energy exactly `μ`. On a finite `k` grid this alone is *not* a band gap. -/
def NoStateAt (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) : Prop :=
  ∀ n k σ, ε n k σ ≠ μ

/-- `μ` lies in a gap between whole bands: in every band and spin channel, all states lie
strictly below `μ` or all lie strictly above it. -/
def SeparatesBands (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) : Prop :=
  ∀ n σ, (∀ k, ε n k σ < μ) ∨ (∀ k, μ < ε n k σ)

/-- A band insulator with `Ne` electrons: some `μ` separates whole bands and exactly `Ne`
spin-orbitals lie below it, so the occupied set is a union of whole band channels. -/
def IsBandInsulator (ε : Fin b → BZ → Fin 2 → ℝ) (Ne : ℕ) : Prop :=
  ∃ μ, SeparatesBands ε μ ∧ countBelow ε μ = Ne

/-- **One band holds `2N` electrons.** A band lying wholly below `μ` contributes `2N` occupied
spin-orbitals, `N = |BZ|`. -/
theorem bandCount_of_filled (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (n : Fin b)
    (hFilled : ∀ k σ, ε n k σ < μ) :
    bandCount ε μ n = 2 * Fintype.card BZ := by
  sorry

/-- A band lying wholly above `μ` contributes no occupied spin-orbitals. -/
theorem bandCount_of_empty (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (n : Fin b)
    (hEmpty : ∀ k σ, μ < ε n k σ) :
    bandCount ε μ n = 0 := by
  sorry

/-- **Spin pairing.** With spin-degenerate energies, the count below any `μ` is twice the number
of orbitals `(n, k)` below `μ`. No gap is assumed. -/
theorem countBelow_eq_two_mul (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) :
    countBelow ε μ = 2 * (univ.filter fun p : Fin b × BZ => ε p.1 p.2 0 < μ).card := by
  sorry

/-- With spin-degenerate energies, the electron count below any `μ` is even. This is weaker than
an even number of electrons per cell. -/
theorem even_countBelow (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) :
    Even (countBelow ε μ) := by
  sorry

omit [Fintype BZ] in
/-- A gap between whole bands contains no state. -/
theorem noStateAt_of_separates (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSep : SeparatesBands ε μ) : NoStateAt ε μ := by
  sorry

/-- **Whole-band filling.** If `μ` separates whole bands and energies are spin-degenerate, the
electron count is `2 · (number of filled bands) · N`. -/
theorem countBelow_of_separates (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) (hSep : SeparatesBands ε μ) :
    countBelow ε μ =
      2 * (univ.filter fun n : Fin b => ∀ k, ε n k 0 < μ).card * Fintype.card BZ := by
  sorry

/-- **Wilson's band-filling rule.** A spin-degenerate band insulator with `ν` electrons per cell
on `N ≥ 1` cells has `ν` even. -/
theorem filling_even_of_isBandInsulator (ε : Fin b → BZ → Fin 2 → ℝ) (ν : ℕ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) (hN : 0 < Fintype.card BZ)
    (hIns : IsBandInsulator ε (ν * Fintype.card BZ)) :
    Even ν := by
  sorry

/-- **Contrapositive.** An odd number `ν` of electrons per cell admits no whole-band gap: such a
spin-degenerate non-interacting system is a metal in band theory. -/
theorem not_isBandInsulator_of_odd (ε : Fin b → BZ → Fin 2 → ℝ) (ν : ℕ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) (hN : 0 < Fintype.card BZ) (hOdd : Odd ν) :
    ¬ IsBandInsulator ε (ν * Fintype.card BZ) := by
  sorry

/-- **Sorted bands with a gap above band `m`.** If the energies are sorted in the band index at
each `(k, σ)`, the bands with zero-based index `m - 1` lie below `μ` and those with index `m` lie
above it (`max_k ε_{m-1} < μ < min_k ε_m`), then the count below `μ` is `2 m N`. -/
theorem countBelow_of_sorted_gap (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (m : ℕ)
    (hSorted : ∀ k σ, Monotone fun n => ε n k σ) (hm : m ≤ b)
    (hBelow : ∀ n : Fin b, n.val + 1 = m → ∀ k σ, ε n k σ < μ)
    (hAbove : ∀ n : Fin b, n.val = m → ∀ k σ, μ < ε n k σ) :
    countBelow ε μ = 2 * m * Fintype.card BZ := by
  sorry

/-- With `N ≥ 1` cells, a gap above the `m`-th sorted band forces `ν = 2 m` electrons per cell. -/
theorem filling_eq_of_sorted_gap (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (m ν : ℕ)
    (hSorted : ∀ k σ, Monotone fun n => ε n k σ) (hm : m ≤ b)
    (hBelow : ∀ n : Fin b, n.val + 1 = m → ∀ k σ, ε n k σ < μ)
    (hAbove : ∀ n : Fin b, n.val = m → ∀ k σ, μ < ε n k σ)
    (hN : 0 < Fintype.card BZ) (hFill : countBelow ε μ = ν * Fintype.card BZ) :
    ν = 2 * m := by
  sorry

end Coelestis.SolidElectronic
