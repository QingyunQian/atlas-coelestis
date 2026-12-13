import Coelestis.MeanField.Thouless

/-!
# Tests for MF-06 · Thouless theorem

1. **The hypotheses can hold together** (the statements are not vacuous): the reference determinant
   itself has overlap `1` with `|Φ₀⟩` (MF-06.7, MF-06.8), and as a Fock vector it is a normalized
   `N`-electron state with idempotent `γ` (MF-06.9).
2. **Known answers** for two spin orbitals and one electron (`N = V = 1`):
   `exp(T₁)|Φ₀⟩ = (c₀† + t c₁†)|∅⟩ = |{0}⟩ + t |{1}⟩`; the rotated orbital
   `cos θ e₀ + sin θ e₁` (with `cos θ ≠ 0`) is `cos θ · exp(tan θ c₁† c₀)|Φ₀⟩`, and `t = tan θ`,
   `c = cos θ` are the only amplitude and prefactor that work.
-/

namespace Coelestis.MeanField.Test

open Matrix QM.ManyBody

/-- Test 1a: the reference orbitals have overlap `det 1 = 1` with the reference determinant, so the
hypotheses of `thouless_amplitudes` and `thouless_theorem` hold for `Φ = Φ₀`. -/
theorem refDet_overlap_self (N V : ℕ) : star (refDet N V) ⬝ᵥ strV (refOrb N V) = 1 := by
  rw [refDet_overlap]
  convert det_one (n := Fin N) (R := ℂ)
  ext i b
  simp [occBlock, refOrb, Pi.single_apply, Matrix.one_apply, Fin.castAdd_inj]

example (N V : ℕ) : (occBlock (refOrb N V)).det ≠ 0 := by
  rw [← refDet_overlap, refDet_overlap_self]; exact one_ne_zero

/-- For `Φ = Φ₀` the Thouless amplitudes vanish. -/
example (N V : ℕ) : ∃! t : Matrix (Fin V) (Fin N) ℂ, ∃ c : ℂ, c ≠ 0 ∧
    strV (refOrb N V) = c • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) :=
  thouless_theorem _ (by rw [refDet_overlap_self]; exact one_ne_zero)

/-- The reference determinant has zero amplitudes and unit prefactor. -/
example (N V : ℕ) :
    strV (refOrb N V) = (1 : ℂ) • (NormedSpace.exp (clusterOp (0 : Matrix (Fin V) (Fin N) ℂ)) *ᵥ refDet N V) := by
  have hz : clusterOp (0 : Matrix (Fin V) (Fin N) ℂ) = 0 := by simp [clusterOp]
  simp [hz, refDet]

theorem refOrb_orth (N V : ℕ) :
    ∀ a b, star (refOrb N V a) ⬝ᵥ refOrb N V b = if a = b then 1 else 0 := by
  intro a b
  by_cases h : a = b
  · subst h; simp [refOrb, dotProduct, Pi.single_apply]
  · simp [refOrb, dotProduct, Pi.single_apply, Fin.castAdd_inj, h, Ne.symm h]

/-- Test 1b: the hypotheses of `thouless_slater_state` hold for `Ψ = |Φ₀⟩`. -/
theorem refDet_hyp (N V : ℕ) :
    IsNState N (WithLp.toLp 2 (refDet N V) : Fock (N + V)) ∧
      rdm1 (WithLp.toLp 2 (refDet N V) : Fock (N + V)) *
          rdm1 (WithLp.toLp 2 (refDet N V) : Fock (N + V)) =
        rdm1 (WithLp.toLp 2 (refDet N V) : Fock (N + V)) ∧
      inner ℂ (WithLp.toLp 2 (refDet N V) : Fock (N + V)) (WithLp.toLp 2 (refDet N V)) ≠ 0 := by
  have h := Coelestis.ManyBody.rdm1_idempotent_of_slater
    (Ψ := (1 : ℂ) • (WithLp.toLp 2 (refDet N V) : Fock (N + V))) (refOrb N V) (refOrb_orth N V)
    1 (by simp) (by rw [refDet])
  rw [one_smul] at h
  refine ⟨h.1, h.2.2.1, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star (refDet N V) ⬝ᵥ strV (refOrb N V) ≠ 0
  rw [refDet_overlap_self]; exact one_ne_zero

example (N V : ℕ) : ∃! t : Matrix (Fin V) (Fin N) ℂ, ∃ c : ℂ, c ≠ 0 ∧
    (WithLp.toLp 2 (refDet N V) : Fock (N + V)) =
      c • WithLp.toLp 2 (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) :=
  thouless_slater_state (refDet_hyp N V).1 (refDet_hyp N V).2.1 (refDet_hyp N V).2.2

/-! ### Two spin orbitals, one electron -/

/-- Test 2a (known answer): `exp(t c₁† c₀)|{0}⟩ = |{0}⟩ + t |{1}⟩`. -/
theorem exp_clusterOp_one_one (t : Matrix (Fin 1) (Fin 1) ℂ) :
    NormedSpace.exp (clusterOp t) *ᵥ refDet 1 1 =
      Pi.single ({0} : Finset (Fin 2)) 1 + t 0 0 • Pi.single ({1} : Finset (Fin 2)) 1 := by
  rw [exp_clusterOp_mulVec_refDet, strV_succ, strV_zero, vac, creV, Fin.sum_univ_two,
    add_mulVec, smul_mulVec, smul_mulVec, cre_mulVec_single, cre_mulVec_single]
  simp [thoulessOrb, jwSign, below]

/-- The rotated orbital `cos θ e₀ + sin θ e₁`. -/
noncomputable def rotOrb1 (θ : ℝ) : Fin 1 → Fin (1 + 1) → ℂ :=
  fun _ => ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)]

theorem occBlock_rotOrb1 (θ : ℝ) : occBlock (rotOrb1 θ) = !![(Real.cos θ : ℂ)] := by
  ext i b
  fin_cases i; fin_cases b
  rfl

theorem amplitude_rotOrb1 (θ : ℝ) (hθ : Real.cos θ ≠ 0) :
    virBlock (rotOrb1 θ) * (occBlock (rotOrb1 θ))⁻¹ = !![(Real.tan θ : ℂ)] := by
  have hc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hinv : (occBlock (rotOrb1 θ))⁻¹ = !![(Real.cos θ : ℂ)⁻¹] := by
    rw [occBlock_rotOrb1]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [-Complex.ofReal_cos, hc]
  rw [hinv]
  ext i j
  fin_cases i; fin_cases j
  simp [virBlock, rotOrb1, Real.tan_eq_sin_div_cos, div_eq_mul_inv, Matrix.mul_apply]

/-- Test 2b (known answer): the rotated orbital `cos θ e₀ + sin θ e₁` with `cos θ ≠ 0` is
`cos θ · exp(tan θ c₁† c₀)|Φ₀⟩`, and `(t, c) = (tan θ, cos θ)` is the only choice. -/
example (θ : ℝ) (hθ : Real.cos θ ≠ 0) (t : Matrix (Fin 1) (Fin 1) ℂ) (c : ℂ) :
    strV (rotOrb1 θ) = c • (NormedSpace.exp (clusterOp t) *ᵥ refDet 1 1) ↔
      t = !![(Real.tan θ : ℂ)] ∧ c = Real.cos θ := by
  have hdet : (occBlock (rotOrb1 θ)).det = Real.cos θ := by
    rw [occBlock_rotOrb1, det_fin_one_of]
  rw [thouless_amplitudes (rotOrb1 θ) (by rw [hdet]; exact_mod_cast hθ), amplitude_rotOrb1 θ hθ,
    hdet]

/-- Test 2c: the Thouless state of Test 2a is a normalized determinant after dividing by `c`. -/
example (t : Matrix (Fin 1) (Fin 1) ℂ) : ∃ Ξ : Fin 1 → Fin (1 + 1) → ℂ,
    (∀ a b, star (Ξ a) ⬝ᵥ Ξ b = if a = b then 1 else 0) ∧ ∃ c : ℂ, c ≠ 0 ∧
      Pi.single ({0} : Finset (Fin 2)) 1 + t 0 0 • Pi.single ({1} : Finset (Fin 2)) 1 =
        c • strV Ξ := by
  obtain ⟨Ξ, hΞ, c, hc, h, -⟩ := thouless_state_isSlater t
  exact ⟨Ξ, hΞ, c, hc, by rw [← exp_clusterOp_one_one, h]⟩

end Coelestis.MeanField.Test
