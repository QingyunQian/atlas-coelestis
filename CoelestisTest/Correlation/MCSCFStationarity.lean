import Coelestis.Correlation.MCSCFStationarity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for CR-11 · Finite-dimensional MCSCF stationarity

Use two orthonormal configurations. For the identity Hamiltonian the reference state is
stationary even with every skew-adjoint direction allowed. For the off-diagonal Hamiltonian
that exchanges the configurations, rotating the first configuration toward the second has
energy derivative 2, and a pure CI variation in the same direction also has derivative 2.
-/

namespace Coelestis.Correlation.Test

open ContinuousLinearMap InnerProductSpace

noncomputable section

private abbrev Configurations := EuclideanSpace ℂ (Fin 2)
private abbrev e₀ : Configurations := EuclideanSpace.single 0 1
private abbrev e₁ : Configurations := EuclideanSpace.single 1 1
private abbrev embedding : Configurations →ₗᵢ[ℂ] Configurations := LinearIsometry.id
private abbrev exchange : Configurations →L[ℂ] Configurations :=
  rankOne ℂ e₀ e₁ + rankOne ℂ e₁ e₀
private abbrev rotation : Configurations →L[ℂ] Configurations :=
  rankOne ℂ e₁ e₀ - rankOne ℂ e₀ e₁

private theorem norm_e₀ : ‖e₀‖ = 1 := by
  simp [PiLp.norm_single]

private theorem exchange_isSelfAdjoint : IsSelfAdjoint exchange := by
  unfold IsSelfAdjoint
  simp [star_add, star_eq_adjoint, add_comm]

private theorem rotation_isSkewAdjoint : star rotation = -rotation := by
  simp [rotation, star_eq_adjoint, adjoint_rankOne, neg_sub, sub_eq_add_neg, add_comm]

private theorem exchange_e₀ : exchange e₀ = e₁ := by
  simp [rankOne_apply, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem exchange_e₁ : exchange e₁ = e₀ := by
  simp [rankOne_apply, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem rotation_e₀ : rotation e₀ = e₁ := by
  simp [rankOne_apply, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem rotation_e₁ : rotation e₁ = -e₀ := by
  simp [rankOne_apply, EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- A normalized stationary state with all skew-adjoint directions allowed. -/
example : ∀ K ∈ skewAdjoint (Configurations →L[ℂ] Configurations), ∀ d : Configurations,
    HasDerivAt (fun t : ℝ => mcscfEnergy embedding 1 K t (e₀ + t • d)) 0 0 := by
  let rotations := skewAdjoint.submodule ℝ (Configurations →L[ℂ] Configurations)
  have hRot : ∀ K ∈ rotations, star K = -K := fun _ h => skewAdjoint.mem_iff.mp h
  have hH : IsSelfAdjoint (1 : Configurations →L[ℂ] Configurations) := by
    simp [IsSelfAdjoint, star_eq_adjoint]
  apply (mcscf_stationary_iff embedding hH rotations hRot norm_e₀).mpr
  constructor
  · simp [mcscfCI, mcscfEnergy, one_def, norm_e₀, inner_self_eq_norm_sq_to_K]
  · intro K _
    simp [mcscfOrbitalGradient]

/-- The sign and factor of the orbital derivative for a nonstationary reference. -/
example : HasDerivAt (fun t : ℝ => mcscfEnergy embedding exchange rotation t e₀) 2 0 := by
  have h := mcscf_energy_hasDerivAt embedding exchange_isSelfAdjoint rotation_isSkewAdjoint
    norm_e₀ (0 : Configurations)
  have hgrad : mcscfOrbitalGradient embedding exchange rotation e₀ = 2 := by
    simp [mcscfOrbitalGradient, mul_apply_eq_comp, exchange_e₀, exchange_e₁, rotation_e₀,
      rotation_e₁, inner_sub_right, inner_self_eq_norm_sq_to_K, norm_e₀, e₀, e₁,
      EuclideanSpace.inner_single_left]
    norm_num
  simpa [hgrad] using h

/-- The coefficient gradient detects the same coupling with no orbital rotation. -/
example : HasDerivAt (fun t : ℝ => mcscfEnergy embedding exchange 0 t (e₀ + t • e₁)) 2 0 := by
  have h := mcscf_energy_hasDerivAt embedding exchange_isSelfAdjoint
    (show star (0 : Configurations →L[ℂ] Configurations) = -0 by
      rw [star_eq_adjoint]
      simp) norm_e₀ e₁
  simpa [mcscfOrbitalGradient, mcscfCI, mcscfEnergy, one_def, exchange_e₀,
    inner_self_eq_norm_sq_to_K, EuclideanSpace.inner_single_left, PiLp.single_apply, norm_e₀]
    using h

end

end Coelestis.Correlation.Test
