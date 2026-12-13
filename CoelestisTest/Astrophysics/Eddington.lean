import Coelestis.Astrophysics.Eddington

/-!
# Tests for AC-06 · Eddington luminosity limit

Use numerical fixtures in place of measured constants. With `G = 3`, `M = 2`,
`mp = 5`, `c = 2`, `σT = π` and `r = 2`, the luminosity threshold is `240`
and the gravitational force magnitude is `15/2`.
-/

namespace Coelestis.Astrophysics.Test

/-- Evaluate the threshold and instantiate the balance theorem with physical signs. -/
example :
    eddingtonLuminosity 3 2 5 2 Real.pi = 240 ∧
    thomsonRadiationForce Real.pi 240 2 2 = protonGravitationalForce 3 2 5 2 := by
  have hlimit : eddingtonLuminosity 3 2 5 2 Real.pi = 240 := by
    unfold eddingtonLuminosity
    field_simp [Real.pi_pos.ne']
    ring
  refine ⟨hlimit, (eddington_force_balance_iff ?_ ?_ ?_ ?_ Real.pi_pos ?_ ?_).2 hlimit.symm⟩ <;>
    norm_num

/-- Check the force comparison directly below and above the same threshold. -/
example :
    thomsonRadiationForce Real.pi 224 2 2 < protonGravitationalForce 3 2 5 2 ∧
    protonGravitationalForce 3 2 5 2 < thomsonRadiationForce Real.pi 256 2 2 := by
  have hbelow : thomsonRadiationForce Real.pi 224 2 2 = 7 := by
    unfold thomsonRadiationForce
    field_simp [Real.pi_pos.ne']
    ring
  have habove : thomsonRadiationForce Real.pi 256 2 2 = 8 := by
    unfold thomsonRadiationForce
    field_simp [Real.pi_pos.ne']
    ring
  norm_num [hbelow, habove, protonGravitationalForce]

end Coelestis.Astrophysics.Test
