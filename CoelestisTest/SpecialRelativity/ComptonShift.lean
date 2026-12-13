import Coelestis.SpecialRelativity.ComptonShift

/-!
# Tests for SR-10 · Compton wavelength shift

Units with `c = m = h = 1` (lengths in Compton wavelengths `h/(mc)`).

1. **The hypotheses can hold together** (the statements are not vacuous): a photon of energy `1`
   (`λ = 1`) along the first axis, `k = (1; 1, 0, 0)`, scatters off the electron at rest
   `(1; 0, 0, 0)` into `k' = (1/2; 0, 1/2, 0)` (`λ' = 2`, at right angles), with recoil electron
   `p' = (3/2; 1, -1/2, 0)`. Both photons are null, `⟨p', p'⟩ = 9/4 - 1 - 1/4 = 1 = m²c²`, and
   `k + p = k' + p'`.
2. **Known answer**: at `θ = π/2` the Compton formula gives `λ' - λ = h/(mc) = 1`, and indeed
   `2 - 1 = 1`; the energy form gives `E' = 1/(1 + 1) = 1/2`.
3. **Known answers** for the shift function: `Δλ(0) = 0`, `Δλ(π) = 2`, `Δλ(π/2) = 1`.
-/

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector InnerProductGeometry

/-- Incoming photon, energy `1`, along the first axis. -/
def kIn : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 1) ![1, 0, 0] μ
/-- Outgoing photon, energy `1/2`, along the second axis. -/
noncomputable def kOut : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 1 / 2) ![0, 1 / 2, 0] μ
/-- Recoil electron. -/
noncomputable def pOut : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 3 / 2) ![1, -(1 / 2), 0] μ

theorem kIn_null : ⟪kIn, kIn⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [kIn]

theorem kOut_null : ⟪kOut, kOut⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [kOut]

theorem pOut_shell : ⟪pOut, pOut⟫ₘ = 1 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pOut]; norm_num

theorem conservation : kIn + fourMomentum 1 1 0 = kOut + pOut := by
  apply Lorentz.Vector.ext_of_apply
  intro μ
  rcases μ with i | i
  · fin_cases i
    simp [apply_add, kIn, kOut, pOut, fourMomentum, energy_zero]; norm_num
  · fin_cases i <;> simp [apply_add, kIn, kOut, pOut, fourMomentum, momentum]

theorem angle_kIn_kOut : angle kIn.spatialPart kOut.spatialPart = Real.pi / 2 := by
  rw [← inner_eq_zero_iff_angle_eq_pi_div_two, PiLp.inner_apply, Fin.sum_univ_three]
  simp [kIn, kOut]

theorem hE_in : (1 : ℝ) * kIn.timeComponent = 1 * 1 / 1 := by simp [kIn]
theorem hE_out : (1 : ℝ) * kOut.timeComponent = 1 * 1 / 2 := by simp [kOut]

/-- Test 1 + 2: all hypotheses of `compton_shift` hold, and it gives `λ' - λ = Δλ(π/2)`. -/
example : (2 : ℝ) - 1 = comptonShift 1 1 1 (angle kIn.spatialPart kOut.spatialPart) :=
  compton_shift one_pos one_pos one_pos one_pos two_pos kIn_null kOut_null hE_in hE_out pOut_shell
    conservation

/-- Test 2: the known answer `Δλ(π/2) = h/(mc) = 1` matches `λ' - λ = 2 - 1`. -/
example : comptonShift 1 1 1 (angle kIn.spatialPart kOut.spatialPart) = 2 - 1 := by
  rw [angle_kIn_kOut, comptonShift, Real.cos_pi_div_two]; norm_num

/-- Test 2: the energy form `E' = E/(1 + (E/(mc²))(1 - cos θ))` holds for this event. -/
example : (1 : ℝ) * kOut.timeComponent = 1 * kIn.timeComponent /
    (1 + 1 * kIn.timeComponent / (1 * 1 ^ 2) * (1 - Real.cos (angle kIn.spatialPart kOut.spatialPart))) :=
  compton_energy one_pos one_pos kIn_null kOut_null (by simp [kIn]) (by simp [kOut])
    pOut_shell conservation

example : (1 : ℝ) * kIn.timeComponent /
    (1 + 1 * kIn.timeComponent / (1 * 1 ^ 2) * (1 - Real.cos (angle kIn.spatialPart kOut.spatialPart)))
      = 1 / 2 := by
  rw [angle_kIn_kOut, Real.cos_pi_div_two]; simp [kIn]; norm_num

/-- Test 3: `Δλ(0) = 0` and `Δλ(π) = 2h/(mc) = 2`. -/
example : comptonShift 1 1 1 0 = 0 := comptonShift_zero 1 1 1
example : comptonShift 1 1 1 Real.pi = 2 := by rw [comptonShift_pi]; norm_num

/-- Test 3: the electron Compton wavelength bound `0 ≤ Δλ ≤ 2` at any angle. -/
example (θ : ℝ) : 0 ≤ comptonShift 1 1 1 θ ∧ comptonShift 1 1 1 θ ≤ 2 * 1 / (1 * 1) :=
  comptonShift_nonneg_le zero_le_one one_pos one_pos θ

end Coelestis.SpecialRelativity.Test
