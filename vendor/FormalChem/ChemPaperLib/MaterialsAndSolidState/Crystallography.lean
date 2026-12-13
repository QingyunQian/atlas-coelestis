import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reciprocal lattices and diffraction geometry

## ModelAssumptions

The rows of a real matrix are the three primitive basis vectors of a periodic
lattice in Cartesian coordinates. A physical cell has nonzero determinant, and
its volume here is oriented. The reciprocal basis uses the physicists' convention
with a factor of 2π. Miller indices and direct lattice coordinates are integers.
Plane spacing uses the Euclidean norm on `EuclideanSpace ℝ (Fin 3)`. The sup norm
on coordinate functions would overestimate the spacing for the cubic (110) plane.

The Bragg relation describes geometric diffraction with positive wavelength,
plane spacing and diffraction order. The model omits structure factors, atomic
form factors, absorption, superlattices, aperiodic structures and space-group chirality.
-/

noncomputable section

open scoped BigOperators

namespace ChemPaperLib.MaterialsAndSolidState.Crystallography

abbrev Lattice := Matrix (Fin 3) (Fin 3) ℝ

/-- Each row is a reciprocal basis vector in the 2π convention. -/
def reciprocal (A : Lattice) : Lattice := (2 * Real.pi) • A⁻¹.transpose

/-- Oriented primitive cell volume. -/
def cellVolume (A : Lattice) : ℝ := A.det

/-- Reciprocal vector with the given Miller indices, in Euclidean coordinates. -/
def recipVec (A : Lattice) (hkl : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k => ∑ j, (hkl j : ℝ) * reciprocal A j k)

/-- Spacing of the planes perpendicular to the reciprocal vector. -/
def dSpacing (A : Lattice) (hkl : Fin 3 → ℤ) : ℝ := 2 * Real.pi / ‖recipVec A hkl‖

theorem reciprocal_biorthogonal (A : Lattice) (hA : A.det ≠ 0) (i j : Fin 3) :
    ∑ k, reciprocal A j k * A i k = if i = j then 2 * Real.pi else 0 := by
  calc
    _ = (2 * Real.pi) * (A * A⁻¹) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (2 * Real.pi * A⁻¹ k j) * A i k = _
      ring
    _ = _ := by
      rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_apply]
      split <;> simp

theorem det_reciprocal (A : Lattice) (hA : A.det ≠ 0) :
    (reciprocal A).det = (2 * Real.pi) ^ 3 / A.det := by
  apply (eq_div_iff hA).mpr
  rw [reciprocal, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, mul_assoc,
    Matrix.det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr hA), mul_one]

theorem volume_product (A : Lattice) (hA : A.det ≠ 0) :
    A.det * (reciprocal A).det = (2 * Real.pi) ^ 3 := by
  rw [det_reciprocal A hA, mul_comm, div_mul_cancel₀ _ hA]

private theorem recipVec_dot_row (A : Lattice) (hA : A.det ≠ 0) (m : Fin 3 → ℤ) (i : Fin 3) :
    ∑ k, recipVec A m k * A i k = (m i : ℝ) * (2 * Real.pi) := by
  change ∑ k, (∑ j, (m j : ℝ) * reciprocal A j k) * A i k = _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, reciprocal_biorthogonal A hA]
  simp [mul_ite]

theorem dSpacing_pos (A : Lattice) (hA : A.det ≠ 0) (hkl : Fin 3 → ℤ) (hhkl : hkl ≠ 0) :
    0 < dSpacing A hkl := by
  apply div_pos (by positivity) (norm_pos_iff.mpr ?_)
  intro hz
  apply hhkl
  funext i
  have h := recipVec_dot_row A hA hkl i
  rw [hz] at h
  simpa [Real.pi_ne_zero] using h.symm

/-- The scalar Bragg condition in direct and reciprocal coordinates. -/
theorem bragg_iff_laue (d lam θ : ℝ) (n : ℤ) (hd : 0 < d) (hlam : 0 < lam) (_hn : 0 < n)
    (_hsin1 : 0 < Real.sin θ) (_hsin2 : Real.sin θ ≤ 1) :
    (2 * d * Real.sin θ = n * lam) ↔ (4 * Real.pi * Real.sin θ / lam = 2 * Real.pi * n / d) := by
  -- Only the two positive denominators are needed for the algebraic conversion.
  rw [div_eq_div_iff hlam.ne' hd.ne',
    show 4 * Real.pi * Real.sin θ * d = (2 * Real.pi) * (2 * d * Real.sin θ) by ring,
    mul_assoc (2 * Real.pi), mul_right_inj' (by positivity : 2 * Real.pi ≠ 0)]

theorem laue_phase (A : Lattice) (hA : A.det ≠ 0) (n m : Fin 3 → ℤ)
    (R G : Fin 3 → ℝ) (hR : R = fun k => ∑ i, (n i : ℝ) * A i k)
    (hG : G = fun k => ∑ j, (m j : ℝ) * reciprocal A j k) :
    ∃ M : ℤ, ∑ k, G k * R k = 2 * Real.pi * (M : ℝ) := by
  refine ⟨∑ i, n i * m i, ?_⟩
  subst R G
  change ∑ k, recipVec A m k * (∑ i, (n i : ℝ) * A i k) = _
  simp_rw [Finset.mul_sum, mul_left_comm (recipVec A m _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, recipVec_dot_row A hA]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dSpacing_neg (A : Lattice) (hkl : Fin 3 → ℤ) :
    dSpacing A (fun i => -hkl i) = dSpacing A hkl := by
  have h : recipVec A (fun i => -hkl i) = -recipVec A hkl := by
    ext k
    change (∑ j, ((-hkl j : ℤ) : ℝ) * reciprocal A j k) = -(∑ j, (hkl j : ℝ) * reciprocal A j k)
    simp
  simp only [dSpacing, h, norm_neg]

theorem dSpacing_scale (A : Lattice) (hA : A.det ≠ 0) (c : ℝ) (hc : 0 < c) (hkl : Fin 3 → ℤ) :
    dSpacing (c • A) hkl = c * dSpacing A hkl := by
  let := invertibleOfNonzero hc.ne'
  have h : recipVec (c • A) hkl = c⁻¹ • recipVec A hkl := by
    ext k
    change (∑ j, (hkl j : ℝ) * reciprocal (c • A) j k) =
      c⁻¹ * ∑ j, (hkl j : ℝ) * reciprocal A j k
    rw [Finset.mul_sum]
    simp only [reciprocal, Matrix.inv_smul A c (isUnit_iff_ne_zero.mpr hA), invOf_eq_inv,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [dSpacing, h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), dSpacing]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Unit cubic cell calibration for the (110) planes. -/
theorem dSpacing_cubic_110 :
    dSpacing (1 : Lattice) (![1, 1, 0] : Fin 3 → ℤ) = 1 / Real.sqrt 2 := by
  let v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (![1, 1, 0] : Fin 3 → ℝ)
  have h : recipVec 1 ![1, 1, 0] = (2 * Real.pi) • v := by
    ext k
    change (∑ j, ((![1, 1, 0] j : ℤ) : ℝ) * reciprocal 1 j k) = 2 * Real.pi * ![1, 1, 0] k
    fin_cases k <;> norm_num [reciprocal, Fin.sum_univ_three, Matrix.one_apply]
  have hv : ‖v‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖(![1, 1, 0] : Fin 3 → ℝ) i‖ ^ 2) = _
    norm_num [Fin.sum_univ_three]
  rw [dSpacing, h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hv]
  field_simp

end ChemPaperLib.MaterialsAndSolidState.Crystallography
