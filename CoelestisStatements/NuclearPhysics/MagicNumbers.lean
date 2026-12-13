import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# NP-09 · Shell model with spin–orbit coupling: magic numbers (statement)

**Theory.** The nuclear shell model with spin–orbit coupling (Mayer 1949; Haxel, Jensen and Suess
1949) reproduces the observed magic numbers `2, 8, 20, 28, 50, 82, 126`, where the bare
harmonic-oscillator shells give `2, 8, 20, 40, 70, 112, 168`.

**Setting.** Finite combinatorics of single-particle levels for one kind of nucleon (protons or
neutrons separately). Oscillator shell `N` contains the orbitals `l = N, N − 2, …, 0 or 1`. Spin
`1/2` couples each orbital to `j = l ± 1/2` (only `j = 1/2` when `l = 0`); a level `(l, 2j)` holds
`2j + 1` nucleons by the Pauli principle, so `j = l + 1/2` holds `2l + 2` and `j = l − 1/2` holds
`2l`. A level is recorded as the pair `(l, 2j)`, so all arithmetic is in `ℕ`.

**Assumptions (inputs, not derived).**
* The level capacities `2j + 1` (Pauli principle with `2j + 1` magnetic substates).
* The level ordering is the Mayer–Jensen scheme, taken as an input. It is not derived from any
  potential and no energies appear. The strong spin–orbit force lowers the `j = l + 1/2` level of the
  largest orbital `l = N` of oscillator shell `N` (the intruder, capacity `2N + 2`). For `N = 3`
  the `1f₇/₂` level drops below the rest of its shell but stays above the `N = 2` shell, so it forms
  its own group and the gap at `20` survives. For `N ≥ 4` the intruder (`1g₉/₂`, `1h₁₁/₂`, `1i₁₃/₂`)
  joins the group of oscillator shell `N − 1`, and the oscillator gaps at `40, 70, 112` close. The
  groups, in order, are `mjShell 0, …, mjShell 6`:
  `1s | 1p | 1d 2s | 1f₇/₂ | 2p 1f₅/₂ 1g₉/₂ | 3s 2d 1g₇/₂ 1h₁₁/₂ | 3p 2f 1h₉/₂ 1i₁₃/₂`.
  Magic numbers are the cumulative capacities at the group boundaries, i.e. we assume the gaps
  between groups are the large ones.

**Results.** The spin–orbit doublet of orbital `l` holds `2(2l + 1)`; oscillator shell `N` holds
`(N + 1)(N + 2)` for every `N`; the oscillator cumulative sums are `2, 8, 20, 40, 70, 112, 168`; for
`k ≥ 4` the group `k` holds `k(k + 1) + 2`; and the cumulative capacities of the Mayer–Jensen groups
`0, …, 6` are `2, 8, 20, 28, 50, 82, 126`. Only shells up to `126` (oscillator shells `0`–`5` and the
`1i₁₃/₂` intruder from shell `6`) are included.

**Not covered here.** The Woods–Saxon or oscillator-plus-`l²` potential, single-particle energies and
the size of the gaps, the ordering of levels inside a group, magic numbers above `126` (e.g. the
predicted `184`), and differences between protons and neutrons (Coulomb shifts, subshell closures
such as `N = 32, 34` or `Z = 40`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/MagicNumbers.lean` under the same names.
-/

namespace Coelestis.NuclearPhysics

/-- Orbital angular momenta `l` in harmonic-oscillator shell `N`: `l = N, N − 2, …, 0 or 1`. -/
def hoOrbitals (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter fun l => l % 2 = N % 2

/-- Values of `2j` for orbital `l` once spin `1/2` is coupled: `j = l ± 1/2`, and only `j = 1/2`
for `l = 0`. -/
def twoJValues (l : ℕ) : Finset ℕ := if l = 0 then {1} else {2 * l - 1, 2 * l + 1}

/-- The `ℓj` levels of harmonic-oscillator shell `N`, each recorded as `(l, 2j)`. -/
def hoLevels (N : ℕ) : Finset (ℕ × ℕ) :=
  (hoOrbitals N).biUnion fun l => (twoJValues l).image fun twoJ => (l, twoJ)

/-- Pauli capacity of an `ℓj` level `(l, 2j)`: `2j + 1` nucleons of one kind. -/
def capacity (level : ℕ × ℕ) : ℕ := level.2 + 1

/-- Total capacity of a set of levels. -/
def shellCapacity (S : Finset (ℕ × ℕ)) : ℕ := ∑ level ∈ S, capacity level

/-- The intruder level of harmonic-oscillator shell `N`: `l = N`, `j = N + 1/2`. -/
def intruder (N : ℕ) : ℕ × ℕ := (N, 2 * N + 1)

/-- Level groups of the Mayer–Jensen scheme, in order of increasing energy (an input, see the
module docstring): groups `0, 1, 2` are the oscillator shells `0, 1, 2`; group `3` is the `1f₇/₂`
intruder alone; for `k ≥ 4`, group `k` is oscillator shell `k − 1` without its intruder, together
with the intruder of oscillator shell `k`. -/
def mjShell : ℕ → Finset (ℕ × ℕ)
  | 0 => hoLevels 0
  | 1 => hoLevels 1
  | 2 => hoLevels 2
  | 3 => {intruder 3}
  | k + 4 => insert (intruder (k + 4)) ((hoLevels (k + 3)).erase (intruder (k + 3)))

/-- **Spin–orbit splitting conserves the count.** The levels `j = l ± 1/2` of orbital `l` hold
`2(2l + 1)` nucleons in all (`2l + 2` and `2l` for `l ≥ 1`; `2` for `l = 0`). -/
theorem orbital_capacity (l : ℕ) :
    ∑ twoJ ∈ twoJValues l, (twoJ + 1) = 2 * (2 * l + 1) := by
  sorry

/-- **Oscillator degeneracy.** Harmonic-oscillator shell `N` holds `(N + 1)(N + 2)` nucleons of
one kind, counting spin. -/
theorem hoShell_capacity (N : ℕ) : shellCapacity (hoLevels N) = (N + 1) * (N + 2) := by
  sorry

/-- **Oscillator magic numbers.** The cumulative capacities of oscillator shells `0, …, 6` are
`2, 8, 20, 40, 70, 112, 168`. -/
theorem ho_magic_numbers :
    (List.range 7).map (fun n => ∑ N ∈ Finset.range (n + 1), shellCapacity (hoLevels N)) =
      [2, 8, 20, 40, 70, 112, 168] := by
  sorry

/-- The intruder `(N, 2N + 1)` is a level of oscillator shell `N` whenever `N ≥ 1`. -/
theorem intruder_mem_hoLevels {N : ℕ} (hN : 1 ≤ N) : intruder N ∈ hoLevels N := by
  sorry

/-- The intruder of oscillator shell `N` holds `2N + 2` nucleons. -/
theorem capacity_intruder (N : ℕ) : capacity (intruder N) = 2 * N + 2 := by
  sorry

/-- **Mayer–Jensen group capacity.** For `k ≥ 4`, group `k` holds `k(k + 1) + 2` nucleons:
oscillator shell `k − 1` loses `2k` and gains `2k + 2`. -/
theorem mjShell_capacity (k : ℕ) :
    shellCapacity (mjShell (k + 4)) = (k + 4) * (k + 5) + 2 := by
  sorry

/-- **Mayer–Jensen magic numbers.** The cumulative capacities of the level groups `0, …, 6` are
`2, 8, 20, 28, 50, 82, 126`. -/
theorem mj_magic_numbers :
    (List.range 7).map (fun n => ∑ k ∈ Finset.range (n + 1), shellCapacity (mjShell k)) =
      [2, 8, 20, 28, 50, 82, 126] := by
  sorry

end Coelestis.NuclearPhysics
