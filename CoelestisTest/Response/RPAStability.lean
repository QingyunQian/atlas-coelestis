import Coelestis.Response.RPAStability

/-!
# Tests for RS-09 · Finite real TDHF/RPA Casida stability

For the one-mode problem with A = 5 and B = 3, stability holds and the
amplitudes (3, −1) and (1, −3) directly give frequencies 4 and −4.
-/

set_option autoImplicit false

namespace Coelestis.Response.Test

open Matrix Module.End

private noncomputable def oneMode (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  diagonal fun _ => x

/-- Nonvacuity with nonzero coupling. -/
example : (oneMode 5 + oneMode 3).PosDef ∧ (oneMode 5 - oneMode 3).PosDef := by
  unfold oneMode
  rw [diagonal_add, diagonal_sub]
  constructor <;> apply Matrix.PosDef.diagonal <;> intro i <;> norm_num

private noncomputable def modeRPA : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  (QM.ManyBody.rpaMatrix (oneMode 5) (oneMode 3)).map Complex.ofReal

/-- Positive frequency check using the original RPA matrix and fixed amplitudes. -/
example : (4 : ℂ) ∈ spectrum ℂ modeRPA := by
  rw [← spectrum_mulVecLin, ← hasEigenvalue_iff_mem_spectrum]
  let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 3) (fun _ => -1)
  refine hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply]
  constructor
  · funext i
    cases i with
    | inl j | inr j =>
      fin_cases j
      norm_num [modeRPA, QM.ManyBody.rpaMatrix, fromBlocks_map, fromBlocks_mulVec,
        oneMode, Matrix.mulVec, dotProduct, v]
  · intro hv
    have h := congrFun hv (Sum.inl 0)
    norm_num [v] at h

/-- Negative frequency check using the original RPA matrix and fixed amplitudes. -/
example : (-4 : ℂ) ∈ spectrum ℂ modeRPA := by
  rw [← spectrum_mulVecLin, ← hasEigenvalue_iff_mem_spectrum]
  let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 1) (fun _ => -3)
  refine hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply]
  constructor
  · funext i
    cases i with
    | inl j | inr j =>
      fin_cases j
      norm_num [modeRPA, QM.ManyBody.rpaMatrix, fromBlocks_map, fromBlocks_mulVec,
        oneMode, Matrix.mulVec, dotProduct, v]
  · intro hv
    have h := congrFun hv (Sum.inl 0)
    norm_num [v] at h

end Coelestis.Response.Test
