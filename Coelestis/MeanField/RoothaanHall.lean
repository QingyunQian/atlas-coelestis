import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# MF-03 · Finite-basis Roothaan–Hall equations

The columns of `C` give the occupied spatial orbitals of a closed shell in a finite
complex atomic-orbital basis. The overlap `S` is positive definite and `Cᴴ S C = 1`.
The Hermitian AO Fock matrix `F` is supplied at this density. The energy hypothesis is
the usual closed-shell differential `dE(C)[D] = 4 Re Tr(Dᴴ F C)` for every AO coefficient
direction `D`. Its evaluation from molecular integrals is outside the statement.

Stationarity means that this differential vanishes on the linearized orthonormality
constraint. Projecting the Euler residual onto the tangent space gives a unique
Hermitian occupied-space multiplier. The spectral theorem then gives a unitary
change of occupied orbitals to real diagonal orbital energies, preserving the AO
density and overlap normalization. The statements do not address SCF convergence,
a minimum, or virtual-orbital energies.
-/

namespace Coelestis.MeanField

open Matrix
open scoped ComplexOrder

variable {ao occ : Type*} [Fintype ao] [Fintype occ] [DecidableEq occ]

/-- First-order stationarity on the constraint `Cᴴ S C = 1`. -/
def roothaanHallStationary (E : Matrix ao occ ℂ → ℝ)
    (S : Matrix ao ao ℂ) (C : Matrix ao occ ℂ) : Prop :=
  ∀ D : Matrix ao occ ℂ, Cᴴ * S * D + Dᴴ * S * C = 0 →
    HasDerivAt (fun t : ℝ => E (C + t • D)) 0 0

/-- **MF-03.1.** Constrained stationarity is equivalent to the occupied Euler equation
with the Hermitian multiplier `Cᴴ F C`. -/
theorem roothaanHall_multipliers (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    (Cᴴ * F * C).IsHermitian ∧
      (roothaanHallStationary E S C ↔ F * C = S * C * (Cᴴ * F * C)) := by
  let Λ := Cᴴ * F * C
  have hΛ : Λ.IsHermitian := by
    change Λᴴ = Λ
    simp only [Λ, conjTranspose_mul, conjTranspose_conjTranspose, hFock.eq, Matrix.mul_assoc]
  refine ⟨hΛ, ?_⟩
  constructor
  · intro hStationary
    let R := F * C - S * C * Λ
    have hCR : Cᴴ * R = 0 := by
      dsimp [R]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc Cᴴ F C, ← Matrix.mul_assoc Cᴴ (S * C) Λ,
        ← Matrix.mul_assoc Cᴴ S C, hNormalize, Matrix.one_mul, sub_self]
    let D := R - C * (Cᴴ * S * R)
    have hCD : Cᴴ * S * D = 0 := by
      dsimp [D]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (Cᴴ * S) C, hNormalize, Matrix.one_mul, sub_self]
    have hDC : Dᴴ * S * C = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_zero, conjTranspose_conjTranspose,
        hOverlap.isHermitian.eq, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hCD
    have hTangent : Cᴴ * S * D + Dᴴ * S * C = 0 := by rw [hCD, hDC, add_zero]
    have hZero := (hDifferential D).unique (hStationary D hTangent)
    have hFC : F * C = R + S * C * Λ := by
      dsimp [R]
      abel
    have hResid : Dᴴ * F * C = Rᴴ * R := by
      rw [Matrix.mul_assoc, hFC, Matrix.mul_add,
        ← Matrix.mul_assoc Dᴴ (S * C) Λ, ← Matrix.mul_assoc Dᴴ S C, hDC, Matrix.zero_mul, add_zero]
      simp only [D, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc,
        hCR, Matrix.mul_zero, sub_zero]
    rw [hResid] at hZero
    have hTraceRe : (Rᴴ * R).trace.re = 0 :=
      (mul_eq_zero.mp hZero).resolve_left (by norm_num)
    have hTraceSelf : star (Rᴴ * R).trace = (Rᴴ * R).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have hTraceIm : (Rᴴ * R).trace.im = 0 := by
      have h := congrArg Complex.im hTraceSelf
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    have hR : R = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp
      (Complex.ext (by simpa using hTraceRe) (by simpa using hTraceIm))
    exact sub_eq_zero.mp hR
  · intro hEuler D hTangent
    let A := Dᴴ * S * C
    have hSkew : Aᴴ = -A := by
      have h : Cᴴ * S * D = -A := eq_neg_of_add_eq_zero_left hTangent
      simpa only [A, conjTranspose_mul, conjTranspose_conjTranspose, hOverlap.isHermitian.eq,
        Matrix.mul_assoc] using h
    have hPure : star (A * Λ).trace = -(A * Λ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hΛ.eq, hSkew, Matrix.mul_neg,
        trace_neg, trace_mul_comm Λ A]
    have hTraceRe : (A * Λ).trace.re = 0 := by
      have h := congrArg Complex.re hPure
      rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hProduct : Dᴴ * F * C = A * Λ := by
      rw [Matrix.mul_assoc, hEuler]
      simp only [A, Λ, Matrix.mul_assoc]
    simpa only [hProduct, hTraceRe, mul_zero] using hDifferential D

/-- **MF-03.2.** Constrained stationarity is equivalent to the generalized eigenproblem
after an occupied unitary rotation preserving the overlap normalization and AO density. -/
theorem roothaanHall_canonical (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    roothaanHallStationary E S C ↔
      ∃ (U : Matrix.unitaryGroup occ ℂ) (ε : occ → ℝ),
        let C' := C * (U : Matrix occ occ ℂ)
        C'ᴴ * S * C' = 1 ∧ C' * C'ᴴ = C * Cᴴ ∧
          F * C' = S * C' * Matrix.diagonal (fun i => (ε i : ℂ)) := by
  let Λ := Cᴴ * F * C
  obtain ⟨hΛ, hEuler⟩ := roothaanHall_multipliers E S F C hOverlap hFock hNormalize hDifferential
  constructor
  · intro hStationary
    let U := hΛ.eigenvectorUnitary
    let V : Matrix occ occ ℂ := U
    let Δ := Matrix.diagonal (fun i => (hΛ.eigenvalues i : ℂ))
    have hVU : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
    have hUV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
    have hDiag : Vᴴ * Λ * V = Δ := by
      have h := hΛ.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at h
      exact h
    have hLV : Λ * V = V * Δ := by
      rw [← hDiag, ← Matrix.mul_assoc V (Vᴴ * Λ) V, ← Matrix.mul_assoc V Vᴴ Λ, hUV, Matrix.one_mul]
    refine ⟨U, hΛ.eigenvalues, ?_, ?_, ?_⟩
    · change (C * V)ᴴ * S * (C * V) = 1
      rw [conjTranspose_mul, Matrix.mul_assoc Vᴴ Cᴴ S,
        Matrix.mul_assoc Vᴴ (Cᴴ * S) (C * V), ← Matrix.mul_assoc (Cᴴ * S) C V,
        hNormalize, Matrix.one_mul, hVU]
    · change (C * V) * (C * V)ᴴ = C * Cᴴ
      rw [conjTranspose_mul, ← Matrix.mul_assoc (C * V) Vᴴ Cᴴ, Matrix.mul_assoc C V Vᴴ,
        hUV, Matrix.mul_one]
    · change F * (C * V) = S * (C * V) * Δ
      rw [← Matrix.mul_assoc F C V, hEuler.mp hStationary,
        Matrix.mul_assoc (S * C) Λ V, hLV]
      simp only [Matrix.mul_assoc]
  · rintro ⟨U, ε, _, _, hCanonical⟩
    let V : Matrix occ occ ℂ := U
    let Δ := Matrix.diagonal (fun i => (ε i : ℂ))
    change F * (C * V) = S * (C * V) * Δ at hCanonical
    have hUV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
    let Λ' := V * Δ * Vᴴ
    have hRaw : F * C = S * C * Λ' := by
      have h := congrArg (fun M : Matrix ao occ ℂ => M * Vᴴ) hCanonical
      simpa only [Matrix.mul_assoc, hUV, Matrix.mul_one, Λ'] using h
    have hProjected : Λ = Λ' := by
      dsimp [Λ]
      rw [Matrix.mul_assoc, hRaw, ← Matrix.mul_assoc Cᴴ (S * C) Λ',
        ← Matrix.mul_assoc Cᴴ S C, hNormalize, Matrix.one_mul]
    exact hEuler.mpr (hRaw.trans (congrArg ((S * C) * ·) hProjected.symm))

end Coelestis.MeanField
