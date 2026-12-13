import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MR-12 · Law of mass action for carriers (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/MassAction.lean`, under the same
names. Catalogue id MR-12.

**Proof sketch.** The exponents of `n` and `p` add to `−(E_c − E_v)/kT`, so `exp_add` gives the
product formula for every `μ`. For `N_c, N_v > 0` write `N = e^{ln N}`; then `n = p` is an
equality of exponentials, hence of their (linear in `μ`) arguments
`ln N_c − (E_c − μ)/kT = ln N_v − (μ − E_v)/kT`, which for `kT > 0` solves uniquely to
`μ = μ_i` (using `ln(N_v/N_c) = ln N_v − ln N_c`). At `μ_i`, `n_i² = n p`, which is the product
formula; combining the two gives `n p = n_i²` for every `μ`.
-/

namespace Coelestis.MaterialsResponse

/-- Non-degenerate (Boltzmann) electron density `n = N_c e^{−(E_c − μ)/kT}` in the conduction
band, for effective density of states `N_c`, band edge `E_c`, chemical potential `μ` and thermal
energy `kT`. -/
noncomputable def electronDensity (Nc Ec μ kT : ℝ) : ℝ :=
  Nc * Real.exp (-(Ec - μ) / kT)

/-- Non-degenerate (Boltzmann) hole density `p = N_v e^{−(μ − E_v)/kT}` in the valence band, for
effective density of states `N_v`, band edge `E_v`, chemical potential `μ` and thermal energy
`kT`. -/
noncomputable def holeDensity (Nv Ev μ kT : ℝ) : ℝ :=
  Nv * Real.exp (-(μ - Ev) / kT)

/-- Intrinsic level `μ_i = (E_c + E_v)/2 + (kT/2) ln(N_v/N_c)`. -/
noncomputable def intrinsicLevel (Nc Nv Ec Ev kT : ℝ) : ℝ :=
  (Ec + Ev) / 2 + kT / 2 * Real.log (Nv / Nc)

/-- Intrinsic carrier density `n_i`: the electron density at the intrinsic level, where `n = p`
(see `electronDensity_eq_holeDensity_iff`). -/
noncomputable def intrinsicDensity (Nc Nv Ec Ev kT : ℝ) : ℝ :=
  electronDensity Nc Ec (intrinsicLevel Nc Nv Ec Ev kT) kT

/-- **Law of mass action.** Under non-degenerate statistics `n p = N_c N_v e^{−E_g/kT}` with
`E_g = E_c − E_v`; the product does not depend on the chemical potential `μ`. -/
theorem electronDensity_mul_holeDensity (Nc Nv Ec Ev μ kT : ℝ) :
    electronDensity Nc Ec μ kT * holeDensity Nv Ev μ kT =
      Nc * Nv * Real.exp (-(Ec - Ev) / kT) := by
  unfold electronDensity holeDensity
  have hsum : -(Ec - μ) / kT + -(μ - Ev) / kT = -(Ec - Ev) / kT := by ring
  rw [← hsum, Real.exp_add]
  ring

/-- **Intrinsic level.** For `N_c, N_v, kT > 0`, the intrinsic level `μ_i` is the unique
chemical potential at which `n = p`. -/
theorem electronDensity_eq_holeDensity_iff {Nc Nv kT : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (Ec Ev μ : ℝ) :
    electronDensity Nc Ec μ kT = holeDensity Nv Ev μ kT ↔ μ = intrinsicLevel Nc Nv Ec Ev kT := by
  unfold electronDensity holeDensity intrinsicLevel
  rw [Real.log_div hNv.ne' hNc.ne']
  nth_rw 1 [← Real.exp_log hNc]
  nth_rw 1 [← Real.exp_log hNv]
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    subst h
    field_simp
    ring

/-- **Intrinsic density.** For `N_c, N_v, kT > 0`, `n_i² = N_c N_v e^{−E_g/kT}` with
`E_g = E_c − E_v`. -/
theorem intrinsicDensity_sq {Nc Nv kT : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv) (hkT : 0 < kT)
    (Ec Ev : ℝ) :
    intrinsicDensity Nc Nv Ec Ev kT ^ 2 = Nc * Nv * Real.exp (-(Ec - Ev) / kT) := by
  have hEq := (electronDensity_eq_holeDensity_iff hNc hNv hkT Ec Ev
    (intrinsicLevel Nc Nv Ec Ev kT)).mpr rfl
  rw [intrinsicDensity, sq]
  nth_rw 2 [hEq]
  exact electronDensity_mul_holeDensity Nc Nv Ec Ev _ kT

/-- **Mass action in intrinsic form.** For `N_c, N_v, kT > 0` and any chemical potential `μ`,
`n p = n_i²`. -/
theorem electronDensity_mul_holeDensity_eq_sq {Nc Nv kT : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (Ec Ev μ : ℝ) :
    electronDensity Nc Ec μ kT * holeDensity Nv Ev μ kT = intrinsicDensity Nc Nv Ec Ev kT ^ 2 := by
  rw [electronDensity_mul_holeDensity, intrinsicDensity_sq hNc hNv hkT]

end Coelestis.MaterialsResponse
