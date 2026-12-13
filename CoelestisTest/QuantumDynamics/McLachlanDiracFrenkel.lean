import Coelestis.QuantumDynamics.McLachlanDiracFrenkel

/-!
# Tests for QD-05 · McLachlan's variational principle and Dirac–Frenkel

1. **The hypotheses can hold together** (the statements are not vacuous): a complex tangent space,
   a state and a velocity in it (QD-05.3–05.5); a real tangent space containing the state with a
   self-adjoint `H` and a McLachlan-stationary velocity (QD-05.7).
2. **Known answers.**
   * Full tangent space `T = ℂ`, `H = id`, `ψ = 1`: the McLachlan velocity is the exact Schrödinger
     velocity `−i H ψ = −i`, with zero residual.
   * Two-level system `V = ℂ²`, one-dimensional complex tangent space `T = ℂ e₀`,
     `H = [[1, 1], [1, 0]]`, `ψ = e₀`, so `H ψ = e₀ + e₁`: the unique McLachlan velocity is `−i e₀`
     (the leakage `e₁` out of `T` is discarded), and it satisfies Dirac–Frenkel.
   * The real-line counterexample (QD-05.6): `v = 0` is McLachlan-stationary there.
-/

namespace Coelestis.QuantumDynamics.Test

open scoped InnerProductSpace

/-- Test 2a: with the full tangent space `ℂ`, the McLachlan velocity is the exact one, `−i`. -/
example : IsMcLachlanVelocity ((⊤ : Submodule ℂ ℂ).restrictScalars ℝ) LinearMap.id 1
    (-Complex.I) := by
  have hT : -Complex.I ∈ (⊤ : Submodule ℂ ℂ) := Submodule.mem_top
  refine ((mcLachlan_tfae ⊤ LinearMap.id hT).out 1 4).2 fun w _ => ?_
  have : residual (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 (-Complex.I) = 0 := by
    simp [residual]
  rw [this, inner_zero_right]

/-- The two-level space. -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- The basis vectors `e₀`, `e₁`. -/
noncomputable abbrev e (i : Fin 2) : C2 := EuclideanSpace.single i 1

/-- `H = [[1, 1], [1, 0]]`, a real symmetric two-level Hamiltonian. -/
noncomputable def H2 : C2 →ₗ[ℂ] C2 := Matrix.toEuclideanLin !![1, 1; 1, 0]

/-- The one-dimensional complex tangent space `ℂ e₀`. -/
noncomputable def T0 : Submodule ℂ C2 := Submodule.span ℂ {e 0}

theorem H2_e0 : H2 (e 0) = e 0 + e 1 := by
  ext i; fin_cases i <;> simp [H2, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem T0_diracFrenkel : DiracFrenkel (T0.restrictScalars ℝ) H2 (e 0) (-(Complex.I • e 0)) := by
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show w ∈ T0 from hw)
  have : residual H2 (e 0) (-(Complex.I • e 0)) = -e 1 := by
    rw [residual, H2_e0, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  rw [this, inner_neg_right, inner_smul_left]
  simp [EuclideanSpace.inner_single_left]

/-- Test 1 and 2b: the McLachlan velocity of the two-level example is `−i e₀`, and it is unique. -/
example : IsMcLachlanVelocity (T0.restrictScalars ℝ) H2 (e 0) (-(Complex.I • e 0)) ∧
    ∀ v, IsMcLachlanVelocity (T0.restrictScalars ℝ) H2 (e 0) v → v = -(Complex.I • e 0) := by
  have hmem : -(Complex.I • e 0) ∈ T0 :=
    T0.neg_mem (T0.smul_mem _ (Submodule.subset_span rfl))
  have hMc := ((mcLachlan_tfae T0 H2 hmem).out 1 4).2 T0_diracFrenkel
  refine ⟨hMc, fun v hv => ?_⟩
  exact (existsUnique_mcLachlan_velocity T0 H2 (e 0)).unique hv hMc

/-- Test 1 for QD-05.7 and 2c: on the real line, `ψ = 1 ∈ T`, `H = id` is self-adjoint, and `v = 0`
is McLachlan-stationary; the norm-conservation conclusion `Re ⟪1, 0⟫ = 0` holds. -/
example : (1 : ℂ) ∈ realLine ∧ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).IsSymmetric ∧
    McLachlanStationary realLine LinearMap.id 1 0 := by
  obtain ⟨-, hsym, hMc, -, -⟩ := mcLachlan_not_diracFrenkel_realLine
  exact ⟨Submodule.subset_span rfl, hsym,
    (isMcLachlanVelocity_iff_stationary _ _ hMc.1).1 hMc⟩

end Coelestis.QuantumDynamics.Test
