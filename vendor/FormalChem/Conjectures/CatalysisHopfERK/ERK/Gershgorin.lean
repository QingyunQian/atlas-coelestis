import Conjectures.CatalysisHopfERK.ERK.Jacobian
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Complex.Norm

namespace CatalysisHopfERK.ERK
open Matrix
noncomputable section

abbrev Mat9 (F : Type) := Matrix (Fin 9) (Fin 9) F

def complexify (A : Mat9 ℝ) := Complex.ofRealHom.mapMatrix A

theorem negative_discs {A : Mat9 ℝ}
    (h : ∀ i, A i i + ∑ j ∈ Finset.univ.erase i, |A i j| < 0) {ev : ℂ} {v : Fin 9 → ℂ}
    (hv : v ≠ 0) (he : (complexify A).mulVec v = ev • v) : ev.re < 0 := by
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_of_hasEigenvector
    (f := (complexify A).toLin') ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩)
  rw [Metric.mem_closedBall,dist_eq_norm] at hi
  have hh := (Complex.re_le_norm (ev - (A i i : ℂ))).trans hi
  simp only [complexify,RingHom.mapMatrix_apply,Matrix.map_apply,Complex.ofRealHom_eq_coe,
    Complex.norm_real,Real.norm_eq_abs,Complex.sub_re,Complex.ofReal_re] at hh
  linarith [h i]

theorem scaled_similarity_stable {A B T : Mat9 ℝ} {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hinv : T*B = d • (1 : Mat9 ℝ))
    (h : ∀ i, (B*(k • A)*T) i i + ∑ j ∈ Finset.univ.erase i, |(B*(k • A)*T) i j| < 0)
    {ev : ℂ} {v : Fin 9 → ℂ} (hv : v ≠ 0) (he : (complexify A).mulVec v = ev • v) : ev.re < 0 := by
  have csmul (a : ℝ) (M : Mat9 ℝ) : complexify (a • M) = (a:ℂ) • complexify M := by
    ext i j
    exact Complex.ofReal_mul _ _
  have hmul (X Y : Mat9 ℝ) : complexify (X*Y) = complexify X * complexify Y :=
    map_mul _ _ _
  have hinv' : complexify T * complexify B = (d:ℂ) • 1 := by
    rw [← hmul,hinv,csmul]
    simp [complexify]
  let w := (complexify B).mulVec v
  have hT : (complexify T).mulVec w = (d:ℂ) • v := by
    dsimp only [w]
    rw [mulVec_mulVec,hinv',smul_mulVec,one_mulVec]
  have hw : w ≠ 0 := by
    intro h0
    rw [h0,mulVec_zero] at hT
    exact (smul_ne_zero (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0) hv) hT.symm
  have hy : (complexify (B*(k • A)*T)).mulVec w = (((d:ℂ)*k)*ev) • w := by
    rw [hmul,hmul,csmul,← mulVec_mulVec,← mulVec_mulVec,hT,smul_mulVec]
    simp only [w,mulVec_smul,he,smul_smul]
    congr 1
    ring
  have hh := negative_discs h hw hy
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,add_zero,sub_zero] at hh
  exact neg_of_mul_neg_right hh (mul_nonneg hd.le hk.le)

end
end CatalysisHopfERK.ERK
