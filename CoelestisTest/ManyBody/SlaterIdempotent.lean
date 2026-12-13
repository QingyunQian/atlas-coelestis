import Coelestis.ManyBody.SlaterIdempotent

/-!
# Tests for MB-07 · Single determinant iff idempotent 1-RDM

1. **The hypotheses can hold together** (the statements are not vacuous): one orthonormal orbital in
   two spin orbitals with phase `1` (MB-07.1), and the one-electron configuration `|{0}⟩`, a
   normalized one-electron state with idempotent `γ` (MB-07.2, MB-07.3).
2. **Known answers**: the projector onto the first basis orbital is `diag(1, 0)`; the one-particle
   density matrix of `|{0}⟩` is `diag(1, 0)`; and the determinant of that orbital has a rank-one,
   idempotent `γ` whose transpose is that projector.
-/

namespace Coelestis.ManyBody.Test

open Matrix QM.ManyBody

/-- One orbital: the first basis vector of `ℂ²`. -/
def φ₀ : Fin 1 → Fin 2 → ℂ := fun _ => Pi.single 0 1

theorem φ₀_orth : ∀ a b, star (φ₀ a) ⬝ᵥ φ₀ b = if a = b then 1 else 0 := by
  intro a b
  fin_cases a; fin_cases b
  simp [φ₀, dotProduct, Fin.sum_univ_two]

/-- Test 1a: the hypotheses of `rdm1_idempotent_of_slater` are satisfiable. -/
example : ∃ (Φ : Fin 1 → Fin 2 → ℂ) (_ : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0)
    (c : ℂ), ‖c‖ = 1 :=
  ⟨φ₀, φ₀_orth, 1, norm_one⟩

/-- The configuration `|{0}⟩` with one electron in the first of two spin orbitals. -/
noncomputable def conf₀ : Fock 2 := EuclideanSpace.single ({0} : Finset (Fin 2)) 1

/-- Test 2a (known answer): `γ(|{0}⟩) = diag(1, 0)`. -/
theorem rdm1_conf₀ : rdm1 conf₀ = diagonal ![1, 0] := by
  rw [conf₀, rdm1_single]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Test 1b: the hypotheses of `slater_of_rdm1_idempotent` and `slater_iff_rdm1_idempotent` are
satisfiable: `|{0}⟩` is a one-electron state with idempotent `γ`. -/
theorem conf₀_hyp : IsNState 1 conf₀ ∧ rdm1 conf₀ * rdm1 conf₀ = rdm1 conf₀ := by
  refine ⟨isNState_single _, ?_⟩
  rw [rdm1_conf₀, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Test 2b (known answer): the projector onto the first basis orbital is `diag(1, 0)`. -/
theorem orbProj_φ₀ : orbProj φ₀ = diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orbProj, φ₀]

/-- Test 2c (known answer through MB-07.1): the determinant of `φ₀` has `γ = diag(1, 0)`, rank one. -/
example : rdm1 ((1 : ℂ) • WithLp.toLp 2 (strV φ₀)) = diagonal ![1, 0] ∧
    (rdm1 ((1 : ℂ) • WithLp.toLp 2 (strV φ₀))).rank = 1 := by
  obtain ⟨-, hT, -, hrank⟩ := rdm1_idempotent_of_slater φ₀ φ₀_orth 1 norm_one rfl
  refine ⟨?_, hrank⟩
  rw [← transpose_transpose (rdm1 _), hT, orbProj_φ₀, diagonal_transpose]

/-- Test 2d (MB-07.2 applied to `|{0}⟩`): the configuration is a determinant of one orbital. -/
example : ∃ Φ : Fin 1 → Fin 2 → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ conf₀ = c • WithLp.toLp 2 (strV Φ) :=
  (slater_iff_rdm1_idempotent conf₀_hyp.1).mp conf₀_hyp.2

end Coelestis.ManyBody.Test
