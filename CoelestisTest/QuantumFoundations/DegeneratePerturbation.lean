import Coelestis.QuantumFoundations.DegeneratePerturbation

/-!
# Tests for QM-07 · Degenerate perturbation theory

1. **The hypotheses can hold together** (the branch statements are not vacuous): for
   `H₀ = diag(0, 0, 1)` (level `E₀ = 0`, `P = diag(1, 1, 0)`) and the perturbation `V` coupling the
   degenerate pair with strength `1`, `ψ±(λ) = (1, ±1, 0)` with `E±(λ) = ±λ` are exact eigenpair
   branches starting in the level.
2. **Known answer** (the pattern of the linear Stark effect): `PVP = [[0, 1], [1, 0]]` on the level,
   so the first-order shifts are `±1`, with zeroth-order states `(1, ±1, 0)`; QM-07.1 recovers
   `E′ = ±1` from the branches, QM-07.4 their orthogonality, QM-07.7 the separation of the branches.
3. **Known answer at second order** (block form, QM-07.8–07.9): level `G = Fin 2` at `E₀ = 0`, one
   excited state at `1`, coupled to the first level state with strength `2`. The second-order term
   `V_GQ (E₀ − D₀)⁻¹ V_QG` is `diag(−4, 0)` (`−|2|²/1`), and the decoupled level state `(0, 1; 0)`
   is an exact eigenvector, so QM-07.8 applies to it.
-/

namespace Coelestis.QuantumFoundations.Test

open Matrix Filter Topology Coelestis.Correlation

/-- `H₀ = diag(0, 0, 1)`. -/
def H₀d : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- The perturbation coupling the degenerate pair. -/
def Vd : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- Projector on the degenerate level. -/
def Pd : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

theorem Pd_H₀d : Pd * H₀d = (0 : ℂ) • Pd := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pd, H₀d, Matrix.mul_apply, Fin.sum_univ_three]

theorem Pd_idem : Pd * Pd = Pd := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pd, Matrix.mul_apply, Fin.sum_univ_three]

theorem Pd_herm : Pdᴴ = Pd := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pd, Matrix.conjTranspose_apply]

theorem Vd_herm : Vd.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Vd, Matrix.conjTranspose_apply]

/-- Exact eigenvectors `(1, ±1, 0)`. -/
def ψp : ℝ → Fin 3 → ℂ := fun _ => ![1, 1, 0]
def ψm : ℝ → Fin 3 → ℂ := fun _ => ![1, -1, 0]

theorem eig_plus (t : ℝ) : (H₀d + (t : ℂ) • Vd) *ᵥ ψp t = (t : ℂ) • ψp t := by
  ext i; fin_cases i <;> simp [H₀d, Vd, ψp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem eig_minus (t : ℝ) : (H₀d + (t : ℂ) • Vd) *ᵥ ψm t = (-(t : ℂ)) • ψm t := by
  ext i; fin_cases i <;> simp [H₀d, Vd, ψm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem hasDerivAt_ofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp

theorem hasDerivAt_neg_ofReal : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1) 0 :=
  hasDerivAt_ofReal.neg

theorem ψp_in_level : Pd *ᵥ ψp 0 = ψp 0 := by
  ext i; fin_cases i <;> simp [Pd, ψp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem ψm_in_level : Pd *ᵥ ψm 0 = ψm 0 := by
  ext i; fin_cases i <;> simp [Pd, ψm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Known answer: `PVP (1, 1, 0) = +1 · (1, 1, 0)`, obtained from QM-07.1 applied to the branch. -/
example : (Pd * Vd * Pd) *ᵥ ψp 0 = (1 : ℂ) • ψp 0 :=
  degenerate_first_order H₀d Vd Pd 0 ψp 0 (fun t => (t : ℂ)) 1 (hasDerivAt_const _ _)
    hasDerivAt_ofReal (Eventually.of_forall eig_plus) (by simp) Pd_H₀d ψp_in_level

/-- Known answer: `PVP (1, −1, 0) = −1 · (1, −1, 0)`, from QM-07.1. -/
example : (Pd * Vd * Pd) *ᵥ ψm 0 = (-1 : ℂ) • ψm 0 :=
  degenerate_first_order H₀d Vd Pd 0 ψm 0 (fun t => -(t : ℂ)) (-1) (hasDerivAt_const _ _)
    hasDerivAt_neg_ofReal (Eventually.of_forall eig_minus) (by simp) Pd_H₀d ψm_in_level

/-- Direct check of the same eigenvalue equation (independent of the theorem). -/
example : (Pd * Vd * Pd) *ᵥ ψm 0 = (-1 : ℂ) • ψm 0 := by
  ext i; fin_cases i <;>
    simp [Pd, Vd, ψm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

/-- QM-07.2: `+1` is an eigenvalue of `PVP`. -/
example : Module.End.HasEigenvalue (toLin' (Pd * Vd * Pd)) 1 :=
  degenerate_first_order_hasEigenvalue H₀d Vd Pd 0 ψp 0 (fun t => (t : ℂ)) 1
    (hasDerivAt_const _ _) hasDerivAt_ofReal (Eventually.of_forall eig_plus) (by simp) Pd_H₀d
    ψp_in_level (by intro h; simpa [ψp] using congrFun h 0)

/-- QM-07.3: `E′ ⟨ψ|ψ⟩ = ⟨ψ|V|ψ⟩`, here `1 · 2 = 2`. -/
example : (1 : ℂ) * (star (ψp 0) ⬝ᵥ ψp 0) = star (ψp 0) ⬝ᵥ (Vd *ᵥ ψp 0) :=
  degenerate_first_order_expectation H₀d Vd Pd 0 ψp 0 (fun t => (t : ℂ)) 1
    (hasDerivAt_const _ _) hasDerivAt_ofReal (Eventually.of_forall eig_plus) (by simp) Pd_H₀d
    Pd_herm ψp_in_level

/-- QM-07.4: the zeroth-order states `(1, 1, 0)` and `(1, −1, 0)` are orthogonal. -/
example : star (ψm 0) ⬝ᵥ ψp 0 = 0 :=
  degenerate_zeroth_order_orthogonal H₀d Vd Pd 0 Vd_herm Pd_H₀d Pd_herm ψp ψm 0 0
    (fun t => (t : ℂ)) (fun t => -(t : ℂ)) 1 (-1) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    hasDerivAt_ofReal hasDerivAt_neg_ofReal (Eventually.of_forall eig_plus)
    (Eventually.of_forall eig_minus) (by simp) (by simp) ψp_in_level ψm_in_level
    (by intro h; simpa [ψm] using congrFun h 0) (by norm_num)

/-- QM-07.6: at `λ = 1/2` the level splits into `±1/2`. -/
example : (Pd * (H₀d + (1 / 2 : ℂ) • Vd) * Pd) *ᵥ ψp 0 = (0 + 1 / 2 * 1 : ℂ) • ψp 0 ∧
    (Pd * (H₀d + (1 / 2 : ℂ) • Vd) * Pd) *ᵥ ψm 0 = (0 + 1 / 2 * (-1) : ℂ) • ψm 0 ∧
    (0 + 1 / 2 * 1 : ℂ) ≠ 0 + 1 / 2 * (-1) := by
  have hp : (Pd * Vd * Pd) *ᵥ ψp 0 = (1 : ℂ) • ψp 0 := by
    ext i; fin_cases i <;>
      simp [Pd, Vd, ψp, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  have hm : (Pd * Vd * Pd) *ᵥ ψm 0 = (-1 : ℂ) • ψm 0 := by
    ext i; fin_cases i <;>
      simp [Pd, Vd, ψm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  exact degenerate_block_splitting H₀d Vd Pd 0 Pd_idem Pd_H₀d (1 / 2) (by norm_num) _ _ 1 (-1)
    ψp_in_level ψm_in_level hp hm (by norm_num)

/-- QM-07.7: the branches `E± = ±λ` separate for small `λ ≠ 0`. -/
example : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ≠ -(t : ℂ) :=
  degenerate_branches_separate (fun t => (t : ℂ)) (fun t => -(t : ℂ)) 1 (-1) hasDerivAt_ofReal
    hasDerivAt_neg_ofReal (by norm_num)

/-! ### Second order, block form -/

/-- Excited block `D₀ = (1)`. -/
def D₀s : Matrix (Fin 1) (Fin 1) ℂ := !![1]

/-- Coupling of the first level state to the excited state, strength `2`. -/
def Bs : Matrix (Fin 2) (Fin 1) ℂ := !![2; 0]

/-- The perturbation in block form (no `V_GG`, no `V_QQ`). -/
def Vs : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ := fromBlocks 0 Bs Bsᴴ 0

theorem resolvent_s : ((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₀s)⁻¹ = !![-1] := by
  have h : (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₀s = !![-1] := by
    ext i j; fin_cases i; fin_cases j; simp [D₀s]
  rw [h]
  apply inv_eq_left_inv
  ext i j; fin_cases i; fin_cases j; simp

/-- Known answer: the second-order term `V_GQ (E₀ − D₀)⁻¹ V_QG = diag(−4, 0)`. -/
example : Vs.toBlocks₁₂ * ((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₀s)⁻¹ * Vs.toBlocks₂₁ =
    !![-4, 0; 0, 0] := by
  rw [resolvent_s]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Vs, Bs, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- QM-07.9 instance: the exact effective Hamiltonian at `λ = 1`, `E = 0`. -/
example : effHam ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • Vs.toBlocks₁₁)
      ((1 : ℂ) • Vs.toBlocks₁₂) ((1 : ℂ) • Vs.toBlocks₂₁) (D₀s + (1 : ℂ) • Vs.toBlocks₂₂) 0 =
    (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • Vs.toBlocks₁₁ +
      (1 : ℂ) ^ 2 • (Vs.toBlocks₁₂ * ((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₀s)⁻¹ *
        Vs.toBlocks₂₁) +
      (1 : ℂ) ^ 2 • (Vs.toBlocks₁₂ * ((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₀s)⁻¹ *
        ((1 : ℂ) • Vs.toBlocks₂₂ - (0 - 0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        ((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (D₀s + (1 : ℂ) • Vs.toBlocks₂₂))⁻¹ *
        Vs.toBlocks₂₁) :=
  degenerate_effHam_second_order 0 D₀s Vs 1 0
    (by rw [show (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₀s = !![-1] by
          ext i j; fin_cases i; fin_cases j; simp [D₀s]]; simp)
    (by rw [show (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (D₀s + (1 : ℂ) • Vs.toBlocks₂₂) =
          !![-1] by ext i j; fin_cases i; fin_cases j; simp [D₀s, Vs]]; simp)

/-- Non-vacuity of QM-07.8: the decoupled level state `(0, 1; 0)` is an exact eigenvector of
`H(1)` with eigenvalue `0`, so the effective-Hamiltonian equation holds for it. -/
example : effHam ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • Vs.toBlocks₁₁)
      ((1 : ℂ) • Vs.toBlocks₁₂) ((1 : ℂ) • Vs.toBlocks₂₁) (D₀s + (1 : ℂ) • Vs.toBlocks₂₂) 0 *ᵥ
        ![0, 1] = (0 : ℂ) • ![0, 1] := by
  have hE : ((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (D₀s + (1 : ℂ) • Vs.toBlocks₂₂)).det
      ≠ 0 := by
    rw [show (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (D₀s + (1 : ℂ) • Vs.toBlocks₂₂) =
      !![-1] by ext i j; fin_cases i; fin_cases j; simp [D₀s, Vs]]
    simp
  have hfull : (fromBlocks ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 D₀s + (1 : ℂ) • Vs) *ᵥ
      Sum.elim ![0, 1] 0 = (0 : ℂ) • Sum.elim ![0, 1] 0 := by
    ext (i | i)
    · fin_cases i <;> simp [Vs, Bs, D₀s, fromBlocks, Matrix.mulVec, dotProduct]
    · fin_cases i; simp [Vs, Bs, D₀s, fromBlocks, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((degenerate_effHam_eigenvector_iff 0 D₀s Vs 1 0 hE _ _).mp hfull).1

end Coelestis.QuantumFoundations.Test
