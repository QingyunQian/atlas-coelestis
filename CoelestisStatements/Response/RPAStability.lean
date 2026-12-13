import QM.ManyBody.Response.RingRiccati
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# RS-09 · Finite real TDHF/RPA Casida stability (statements)

Let (A,B) be real symmetric matrices on a finite excitation index set. Assume
(A+B) and (A-B) are positive definite. The input is the RPA matrix with
blocks (A,B;-B,-A), obtained from the generalized Casida eigenproblem by
left multiplication by the excitation/de-excitation signature matrix.

Using (J=(A-B)^{1/2}), change amplitudes from ((X,Y)) to
((J^{-1}(X+Y),J(X-Y))). This conjugates the RPA matrix to the block matrix
with off-diagonal blocks (I,C), where (C=J(A+B)J) is the upstream Casida
matrix. Its complex eigenvector equations are (d=omega q) and
(Cq=omega^2q). This proves the signed spectral correspondence, including
reality and exclusion of zero. The model starts from the finite RPA equations
and does not derive the blocks by linearizing Hartree–Fock dynamics. Human scientific review
of these statements is pending.
-/

set_option autoImplicit false

open Matrix Module.End
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {A B : Matrix m m ℝ}

/-- **RS-09.3.** The RPA matrix is similar to the block matrix with identity and
Casida off-diagonal blocks, via the stated sum and difference coordinates. -/
theorem rpa_casida_intertwining (hS : (A - B).PosDef) :
    let J := CFC.sqrt (A - B)
    let T := fromBlocks J⁻¹ J⁻¹ J (-J)
    IsUnit T ∧ T * QM.ManyBody.rpaMatrix A B =
      fromBlocks 0 1 (QM.ManyBody.casidaMatrix A B) 0 * T := by
  sorry

/-- **RS-09.4.** For stable real RPA blocks, a complex frequency belongs to the
RPA spectrum exactly when its square equals a positive real Casida eigenvalue. -/
theorem rpa_spectrum_iff_casida (hP : (A + B).PosDef) (hS : (A - B).PosDef) (ω : ℂ) :
    ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) ↔
      ∃ μ ∈ spectrum ℝ (QM.ManyBody.casidaMatrix A B), 0 < μ ∧ ω ^ 2 = (μ : ℂ) := by
  sorry

/-- **RS-09.5.** Every stable RPA frequency is real and nonzero. -/
theorem rpa_spectrum_real_nonzero (hP : (A + B).PosDef) (hS : (A - B).PosDef)
    {ω : ℂ} (hω : ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal)) :
    ω.im = 0 ∧ ω ≠ 0 := by
  sorry

/-- **RS-09.6.** Each stable RPA frequency has a partner of opposite sign. -/
theorem rpa_spectrum_neg_iff (hP : (A + B).PosDef) (hS : (A - B).PosDef) (ω : ℂ) :
    -ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) ↔
      ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) := by
  sorry

end Coelestis.Response
