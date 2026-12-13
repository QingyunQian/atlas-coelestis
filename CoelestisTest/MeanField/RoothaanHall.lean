import Coelestis.MeanField.RoothaanHall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Nonorthogonal two-AO, one-occupied-orbital checks for MF-03. -/

namespace CoelestisTest.MeanField

open Matrix Coelestis.MeanField
open scoped ComplexOrder

private def basisFactor : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

private def overlap : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 2]

private def fock : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]

private def occupied : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]

/-- Closed-shell one-body energy with vanishing two-electron part. -/
private noncomputable def energy (Z : Matrix (Fin 2) (Fin 1) ℂ) : ℝ :=
  2 * (((Z 0 0).re + (Z 1 0).re)^2 + ((Z 0 0).im + (Z 1 0).im)^2)

private theorem overlap_positive : overlap.PosDef := by
  have hUnit : IsUnit basisFactor := by
    rw [Matrix.isUnit_iff_isUnit_det, basisFactor, Matrix.det_fin_two_of]
    norm_num
  have hGram : basisFactorᴴ * basisFactor = overlap := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [basisFactor, overlap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_one, hGram] using
    (hUnit.posDef_star_left_conjugate_iff (x := (1 : Matrix (Fin 2) (Fin 2) ℂ))).2 Matrix.PosDef.one

private theorem fock_hermitian : fock.IsHermitian := by
  change fockᴴ = fock
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fock, Matrix.conjTranspose_apply]

private theorem occupied_normalized : occupiedᴴ * overlap * occupied = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [occupied, overlap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply]

private theorem energy_differential (D : Matrix (Fin 2) (Fin 1) ℂ) :
    HasDerivAt (fun t : ℝ => energy (occupied + t • D))
      (4 * (Dᴴ * fock * occupied).trace.re) 0 := by
  let a := (D 0 0).re + (D 1 0).re
  let b := (D 0 0).im + (D 1 0).im
  have ha : HasDerivAt (fun t : ℝ => 1 + t * a) a 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const a)
    change HasDerivAt (fun t : ℝ => 1 + t * a) (0 + 1 * a) 0 at h
    rwa [zero_add, one_mul] at h
  have hb : HasDerivAt (fun t : ℝ => t * b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
  have h := ((ha.pow 2).add (hb.pow 2)).const_mul 2
  have hf : (fun t : ℝ => energy (occupied + t • D)) =
      (fun t : ℝ => 2 * ((1 + t * a)^2 + (t * b)^2)) := by
    funext t
    simp [energy, occupied, a, b, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im]
    ring
  have ht : (Dᴴ * fock * occupied).trace.re = a := by
    simp [a, Matrix.trace_fin_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
      fock, occupied, Fin.sum_univ_two, Complex.add_re]
  rw [hf, ht]
  convert h using 1
  simp
  ring

/-- The overlap is genuinely nonorthogonal and the generalized orbital energy is one. -/
example : overlap 0 1 = 1 ∧
    fock * occupied = overlap * occupied * Matrix.diagonal (fun _ : Fin 1 => (1 : ℂ)) := by
  refine ⟨rfl, ?_⟩
  rw [Matrix.diagonal_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fock, overlap, occupied, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-vacuity of the differential, overlap and stationarity hypotheses together. -/
example : roothaanHallStationary energy overlap occupied ∧
    (occupiedᴴ * fock * occupied) 0 0 = 1 := by
  have hMultiplier : occupiedᴴ * fock * occupied = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [occupied, fock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply]
  refine ⟨(roothaanHall_multipliers energy overlap fock occupied overlap_positive fock_hermitian
    occupied_normalized energy_differential).2.mpr ?_, by simp [hMultiplier]⟩
  rw [hMultiplier, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fock, overlap, occupied, Matrix.mul_apply, Fin.sum_univ_two]

end CoelestisTest.MeanField
