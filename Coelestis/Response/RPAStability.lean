import QM.ManyBody.Response.RingRiccati
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# RS-09 · Finite real TDHF/RPA Casida stability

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
and does not derive the blocks by linearizing Hartree–Fock dynamics.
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
  let J := CFC.sqrt (A - B)
  change IsUnit (fromBlocks J⁻¹ J⁻¹ J (-J)) ∧ _
  have hJ : J * J = A - B :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hu : IsUnit J := isUnit_of_mul_isUnit_left (hJ ▸ hS.isUnit)
  have hd : IsUnit J.det := (isUnit_iff_isUnit_det J).mp hu
  have hJi : J⁻¹ * J = 1 := nonsing_inv_mul J hd
  have hT : fromBlocks J⁻¹ J⁻¹ J (-J) =
      fromBlocks J⁻¹ 0 0 J * fromBlocks (1 : Matrix m m ℝ) 1 1 (-1) := by
    simp [fromBlocks_multiply, mul_neg]
  constructor
  · rw [hT]
    refine (isUnit_fromBlocks_zero₂₁.mpr ⟨?_, hu⟩).mul ?_
    · exact isUnit_of_mul_isUnit_left (hJi ▸ isUnit_one)
    · let H : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks (1 : Matrix m m ℝ) 1 1 (-1)
      have hH : H * ((1 / 2 : ℝ) • H) = 1 := by
        rw [Matrix.mul_smul]
        simp only [H, fromBlocks_multiply, Matrix.mul_one, neg_mul,
          mul_neg, neg_neg, add_neg_cancel, fromBlocks_smul, smul_zero]
        rw [← two_smul ℝ (1 : Matrix m m ℝ), smul_smul]
        norm_num [fromBlocks_one]
      exact isUnit_of_mul_isUnit_left (hH ▸ isUnit_one)
  · change fromBlocks J⁻¹ J⁻¹ J (-J) * QM.ManyBody.rpaMatrix A B =
      fromBlocks 0 1 (J * (A + B) * J) 0 * fromBlocks J⁻¹ J⁻¹ J (-J)
    simp only [QM.ManyBody.rpaMatrix, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul,
      zero_add, add_zero, mul_neg, neg_mul, neg_neg]
    have hs : J⁻¹ * A + -(J⁻¹ * B) = J := by
      rw [← sub_eq_add_neg, ← Matrix.mul_sub, ← hJ, ← Matrix.mul_assoc, hJi, Matrix.one_mul]
    have hJi' : J * J⁻¹ = 1 := mul_nonsing_inv J hd
    have hp : (J * (A + B) * J) * J⁻¹ = J * A + J * B := by
      rw [Matrix.mul_assoc, hJi', Matrix.mul_one, Matrix.mul_add]
    have hdifference : J⁻¹ * B + -(J⁻¹ * A) = -J := by
      simpa only [neg_add_rev, neg_neg] using congrArg Neg.neg hs
    rw [hs, hp, hdifference, neg_zero, add_zero, add_comm (J * B) (J * A)]

private lemma spectrum_casidaBlock {K : Type*} [Field K] (C : Matrix m m K) (ω : K) :
    ω ∈ spectrum K (fromBlocks (0 : Matrix m m K) (1 : Matrix m m K) C 0) ↔ ω ^ 2 ∈ spectrum K C := by
  rw [← spectrum_mulVecLin, ← spectrum_mulVecLin,
    ← hasEigenvalue_iff_mem_spectrum, ← hasEigenvalue_iff_mem_spectrum]
  have evalBlock (x : m ⊕ m → K) :
      fromBlocks 0 1 C 0 *ᵥ x =
        Sum.elim (x ∘ Sum.inr) (C *ᵥ (x ∘ Sum.inl)) := by
    simp [fromBlocks_mulVec]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply, evalBlock] at hx
    have h₁ : x ∘ Sum.inr = ω • (x ∘ Sum.inl) := funext fun i => congrFun hx.1 (.inl i)
    have h₂ : C *ᵥ (x ∘ Sum.inl) = ω • (x ∘ Sum.inr) :=
      funext fun i => congrFun hx.1 (.inr i)
    refine hasEigenvalue_of_hasEigenvector (x := x ∘ Sum.inl) ?_
    rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply]
    refine ⟨by rw [h₂, h₁, smul_smul, sq], ?_⟩
    intro hzero
    apply hx.2
    funext i
    cases i with
    | inl j => exact congrFun hzero j
    | inr j =>
      have hr : x ∘ Sum.inr = 0 := by rw [h₁, hzero, smul_zero]
      exact congrFun hr j
  · intro h
    obtain ⟨q, hq⟩ := h.exists_hasEigenvector
    rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply] at hq
    refine hasEigenvalue_of_hasEigenvector (x := Sum.elim q (ω • q)) ?_
    rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply, evalBlock]
    refine ⟨?_, fun hzero => hq.2 (funext fun i => congrFun hzero (.inl i))⟩
    funext i
    cases i with
    | inl j => rfl
    | inr j =>
      have he : C *ᵥ q = ω • (ω • q) := by rw [hq.1, smul_smul, sq]
      exact congrFun he j

private lemma spectrum_complexification {C : Matrix m m ℝ} (hC : C.IsHermitian) :
    spectrum ℂ (C.map Complex.ofReal) = Complex.ofReal '' spectrum ℝ C := by
  have hHerm : (C.map Complex.ofReal).IsHermitian :=
    hC.map Complex.ofReal (fun r => by simp)
  ext z
  constructor
  · intro hz
    obtain ⟨r, _, hr⟩ := hHerm.spectrum_eq_image_range ▸ hz
    change (r : ℂ) = z at hr
    refine ⟨r, ?_, hr⟩
    change z ∈ spectrum ℂ (C.map Complex.ofRealHom) at hz
    change Complex.ofRealHom r = z at hr
    rw [← hr, Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map
      (f := Complex.ofRealHom), Polynomial.IsRoot, Polynomial.eval_map_apply] at hz
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Complex.ofReal_eq_zero.mp hz)
  · rintro ⟨r, hr, rfl⟩
    change Complex.ofRealHom r ∈ spectrum ℂ (C.map Complex.ofRealHom)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map (f := Complex.ofRealHom),
      Polynomial.IsRoot, Polynomial.eval_map_apply]
    exact Complex.ofReal_eq_zero.mpr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr)

/-- **RS-09.4.** For stable real RPA blocks, a complex frequency belongs to the
RPA spectrum exactly when its square equals a positive real Casida eigenvalue. -/
theorem rpa_spectrum_iff_casida (hP : (A + B).PosDef) (hS : (A - B).PosDef) (ω : ℂ) :
    ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) ↔
      ∃ μ ∈ spectrum ℝ (QM.ManyBody.casidaMatrix A B), 0 < μ ∧ ω ^ 2 = (μ : ℂ) := by
  let C := QM.ManyBody.casidaMatrix A B
  let R := QM.ManyBody.rpaMatrix A B
  let K := fromBlocks (0 : Matrix m m ℝ) (1 : Matrix m m ℝ) C 0
  obtain ⟨T, hT⟩ := (rpa_casida_intertwining hS).1
  have hsim : (T : Matrix (m ⊕ m) (m ⊕ m) ℝ) * R = K * (T : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
    rw [hT]
    exact (rpa_casida_intertwining hS).2
  let f : Matrix (m ⊕ m) (m ⊕ m) ℝ →+* Matrix (m ⊕ m) (m ⊕ m) ℂ :=
    Complex.ofRealHom.mapMatrix
  let U := Units.map f.toMonoidHom T
  have hsim' : (U : Matrix (m ⊕ m) (m ⊕ m) ℂ) * f R = f K * (U : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by
    change f (↑T) * f R = f K * f (↑T)
    simpa only [map_mul] using congrArg f hsim
  have hconj : (U : Matrix (m ⊕ m) (m ⊕ m) ℂ) * f R *
      (↑(U⁻¹) : Matrix (m ⊕ m) (m ⊕ m) ℂ) = f K := by
    rw [hsim', Units.mul_inv_cancel_right]
  have hspec : spectrum ℂ (f K) = spectrum ℂ (f R) :=
    hconj ▸ spectrum.units_conjugate
  change ω ∈ spectrum ℂ (f R) ↔ _
  rw [← hspec]
  have hblocks : f K = fromBlocks 0 1 (C.map Complex.ofReal) 0 := by
    change K.map Complex.ofRealHom = _
    simp [K, fromBlocks_map]
    rfl
  have hC : C.PosDef := QM.ManyBody.casidaMatrix_posDef hP hS
  rw [hblocks, spectrum_casidaBlock, spectrum_complexification hC.isHermitian]
  constructor
  · rintro ⟨μ, hμ, heq⟩
    obtain ⟨i, hi⟩ := hC.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
    exact ⟨_, hμ, hi ▸ hC.eigenvalues_pos i, heq.symm⟩
  · rintro ⟨μ, hμ, _, heq⟩
    exact ⟨μ, hμ, heq.symm⟩

/-- **RS-09.5.** Every stable RPA frequency is real and nonzero. -/
theorem rpa_spectrum_real_nonzero (hP : (A + B).PosDef) (hS : (A - B).PosDef)
    {ω : ℂ} (hω : ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal)) :
    ω.im = 0 ∧ ω ≠ 0 := by
  obtain ⟨μ, _, hμ, heq⟩ := (rpa_spectrum_iff_casida hP hS ω).mp hω
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hReal : ω.re ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hre
    nlinarith [sq_nonneg ω.im]
  have hImag : ω.im = 0 := by
    have hmul : ω.re * ω.im = 0 := by linarith only [him]
    exact (mul_eq_zero.mp hmul).resolve_left hReal
  exact ⟨hImag, fun hz => hReal (by rw [hz, Complex.zero_re])⟩

/-- **RS-09.6.** Each stable RPA frequency has a partner of opposite sign. -/
theorem rpa_spectrum_neg_iff (hP : (A + B).PosDef) (hS : (A - B).PosDef) (ω : ℂ) :
    -ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) ↔
      ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) := by
  rw [rpa_spectrum_iff_casida hP hS, rpa_spectrum_iff_casida hP hS, neg_sq]

end Coelestis.Response
