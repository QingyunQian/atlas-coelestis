import Coelestis.NuclearPhysics.MagicNumbers

/-!
# Tests for NP-09 · Shell model with spin–orbit coupling: magic numbers

1. **The hypotheses can hold together**: the only hypothesis, `1 ≤ N` in `intruder_mem_hoLevels`,
   holds for `N = 3`, and the `1f₇/₂` level `(3, 7)` is then a level of oscillator shell `3`.
2. **Known answer**: oscillator shell `2` is `{1d₅/₂, 1d₃/₂, 2s₁/₂}`, i.e. `(l, 2j) ∈ {(2,5), (2,3),
   (0,1)}`, with capacity `6 + 4 + 2 = 12 = 3 · 4`.
3. **Known answer**: the `1g₉/₂` intruder holds `10` nucleons and group `4` (`2p 1f₅/₂ 1g₉/₂`) holds
   `4 + 2 + 6 + 10 = 22`.
4. **Known answer**: oscillator shell `3` is `{1f₇/₂, 1f₅/₂, 2p₃/₂, 2p₁/₂}`.
-/

namespace Coelestis.NuclearPhysics.Test

open Coelestis.NuclearPhysics

/-- Test 1: the hypothesis of `intruder_mem_hoLevels` holds for `N = 3`. -/
example : intruder 3 ∈ hoLevels 3 := intruder_mem_hoLevels (by norm_num)

example : intruder 3 = (3, 7) := rfl

/-- Test 2: oscillator shell `2` and its capacity. -/
example : hoLevels 2 = {(0, 1), (2, 3), (2, 5)} := by decide

example : shellCapacity (hoLevels 2) = 12 := by decide

/-- Test 3: the `1g₉/₂` intruder and group `4`. -/
example : capacity (intruder 4) = 10 := rfl

example : mjShell 4 = {(4, 9), (1, 1), (1, 3), (3, 5)} := by decide

example : shellCapacity (mjShell 4) = 22 := by decide

/-- Test 4: oscillator shell `3`. -/
example : hoLevels 3 = {(1, 1), (1, 3), (3, 5), (3, 7)} := by decide

/-- The general formula agrees with direct evaluation for shell `5` (`42`). -/
example : shellCapacity (hoLevels 5) = 42 := by decide

example : shellCapacity (hoLevels 5) = 6 * 7 := hoShell_capacity 5

end Coelestis.NuclearPhysics.Test
