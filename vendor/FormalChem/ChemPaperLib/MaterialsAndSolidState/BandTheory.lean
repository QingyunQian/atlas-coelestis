import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional tight-binding bands

## ModelAssumptions

The chain has one orbital per site, real nearest-neighbor hopping, and no
interactions or spin–orbit coupling. In the monatomic chain the lattice
constant is positive and the hopping is nonzero. The prescribed dispersion
gives the group velocity as E′/ħ and the effective mass as ħ²/E″ wherever
the curvature is nonzero.

The SSH chain has two sites per unit cell of length `a` and alternating real
hoppings `t1` and `t2`. The direct gap compares the two energies at the same
wave vector. Dimerization is prescribed independently of lattice energetics.

## SSH spectrum

The squared branch energy is nonnegative for all real hopping amplitudes.
Its lower bound in terms of the hopping magnitudes also handles opposite signs.
-/

namespace ChemPaperLib.MaterialsAndSolidState.BandTheory

noncomputable section

/-- Monatomic tight-binding dispersion. -/
def disp (ε0 t a : ℝ) (k : ℝ) : ℝ := ε0 - 2 * t * Real.cos (k * a)

/-- Dispersion slope, equal to ħ times the group velocity. -/
def dispDeriv (t a : ℝ) (k : ℝ) : ℝ := 2 * t * a * Real.sin (k * a)

/-- Band curvature with respect to the wave vector. -/
def dispCurv (t a : ℝ) (k : ℝ) : ℝ := 2 * t * a ^ 2 * Real.cos (k * a)

/-- Squared energy of either SSH branch, measured from the common on-site energy. -/
def sshBranchSq (t1 t2 a : ℝ) (k : ℝ) : ℝ :=
  t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 * Real.cos (k * a)

/-- Direct gap between the two SSH branches. -/
def sshGap (t1 t2 a : ℝ) (k : ℝ) : ℝ := 2 * Real.sqrt (sshBranchSq t1 t2 a k)

theorem disp_periodic (ε0 t a : ℝ) (ha : a ≠ 0) (k : ℝ) :
    disp ε0 t a (k + 2 * Real.pi / a) = disp ε0 t a k := by
  simp [disp, add_mul, div_mul_cancel₀ _ ha, Real.cos_add_two_pi]

theorem disp_even (ε0 t a : ℝ) (k : ℝ) : disp ε0 t a (-k) = disp ε0 t a k := by
  simp [disp]

theorem dispDeriv_hasDerivAt (ε0 t a : ℝ) (k : ℝ) :
    HasDerivAt (disp ε0 t a) (dispDeriv t a k) k := by
  have hphase := (hasDerivAt_id k).mul_const a
  apply ((hphase.cos.const_mul (2 * t)).const_sub ε0).congr_deriv
  dsimp [dispDeriv]
  ring

theorem dispCurv_hasDerivAt (t a : ℝ) (k : ℝ) :
    HasDerivAt (dispDeriv t a) (dispCurv t a k) k := by
  have hphase := (hasDerivAt_id k).mul_const a
  apply (hphase.sin.const_mul (2 * t * a)).congr_deriv
  dsimp [dispCurv]
  ring

theorem disp_second_deriv (ε0 t a : ℝ) (k : ℝ) :
    HasDerivAt (deriv (disp ε0 t a)) (dispCurv t a k) k := by
  have h : deriv (disp ε0 t a) = dispDeriv t a :=
    funext fun x => (dispDeriv_hasDerivAt ε0 t a x).deriv
  rw [h]
  exact dispCurv_hasDerivAt t a k

theorem groupVel_zero_center (t a : ℝ) : dispDeriv t a 0 = 0 := by
  simp [dispDeriv]

theorem groupVel_zero_boundary (t a : ℝ) (ha : a ≠ 0) :
    dispDeriv t a (Real.pi / a) = 0 := by
  simp [dispDeriv, div_mul_cancel₀ _ ha]

theorem curv_bottom_pos (t a : ℝ) (ht : 0 < t) (ha : a ≠ 0) : 0 < dispCurv t a 0 := by
  simpa [dispCurv] using mul_pos (mul_pos zero_lt_two ht) (sq_pos_of_ne_zero ha)

theorem curv_top_neg (t a : ℝ) (ht : 0 < t) (ha : a ≠ 0) :
    dispCurv t a (Real.pi / a) < 0 := by
  simpa [dispCurv, div_mul_cancel₀ _ ha] using curv_bottom_pos t a ht ha

theorem curv_eq_zero_iff (t a : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) (k : ℝ) :
    dispCurv t a k = 0 ↔ Real.cos (k * a) = 0 := by
  simp [dispCurv, ht, ha]

private theorem sshBranchSq_lower_bound (t1 t2 a k : ℝ) :
    (|t1| - |t2|) ^ 2 ≤ sshBranchSq t1 t2 a k := by
  have h : |t1 * t2 * Real.cos (k * a)| ≤ |t1| * |t2| := by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hcross := (abs_le.mp h).1
  unfold sshBranchSq
  nlinarith only [hcross, sq_abs t1, sq_abs t2]

theorem sshBranchSq_nonneg (t1 t2 a k : ℝ) : 0 ≤ sshBranchSq t1 t2 a k :=
  (sq_nonneg _).trans (sshBranchSq_lower_bound t1 t2 a k)

theorem sshGap_ge (t1 t2 a k : ℝ) : 2 * |(|t1| - |t2|)| ≤ sshGap t1 t2 a k := by
  simpa [sshGap, Real.sqrt_sq_eq_abs] using
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sshBranchSq_lower_bound t1 t2 a k)) zero_le_two

theorem ssh_gap_global (t1 t2 a : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) (ha : 0 < a) :
    sshGap t1 t2 a (Real.pi / a) = 2 * |t1 - t2| ∧
      ∀ k : ℝ, 2 * |t1 - t2| ≤ sshGap t1 t2 a k := by
  constructor
  · have hb : sshBranchSq t1 t2 a (Real.pi / a) = (t1 - t2) ^ 2 := by
      simp only [sshBranchSq, div_mul_cancel₀ _ ha.ne', Real.cos_pi]
      ring
    rw [sshGap, hb, Real.sqrt_sq_eq_abs]
  · intro k
    simpa [abs_of_pos ht1, abs_of_pos ht2] using sshGap_ge t1 t2 a k

theorem ssh_gap_opposite_sign (t1 t2 a : ℝ) (hopp : t1 * t2 < 0) :
    sshGap t1 t2 a 0 = 2 * |(|t1| - |t2|)| ∧
      ∀ k : ℝ, 2 * |(|t1| - |t2|)| ≤ sshGap t1 t2 a k := by
  refine ⟨?_, sshGap_ge t1 t2 a⟩
  have hprod : |t1| * |t2| = -(t1 * t2) := by rw [← abs_mul, abs_of_neg hopp]
  have hc : sshBranchSq t1 t2 a 0 = (|t1| - |t2|) ^ 2 := by
    simp only [sshBranchSq, zero_mul, Real.cos_zero, mul_one]
    nlinarith only [hprod, sq_abs t1, sq_abs t2]
  rw [sshGap, hc, Real.sqrt_sq_eq_abs]

theorem peierls_gap (t1 t2 a : ℝ) (ht : |t1| ≠ |t2|) (k : ℝ) : 0 < sshGap t1 t2 a k :=
  (mul_pos zero_lt_two (abs_pos.mpr (sub_ne_zero.mpr ht))).trans_le (sshGap_ge t1 t2 a k)

theorem sshGap_zero_iff (t1 t2 a : ℝ) (ha : a ≠ 0) (ht1 : 0 < t1) (ht2 : 0 < t2) (k : ℝ) :
    sshGap t1 t2 a k = 0 ↔ t1 = t2 ∧ Real.cos (k * a) = -1 := by
  have _ := ha -- The lattice is nondegenerate; the criterion only uses the phase k * a.
  constructor
  · intro hgap
    have ht : t1 = t2 := by
      by_contra hne
      have h := peierls_gap t1 t2 a (by simpa [abs_of_pos ht1, abs_of_pos ht2] using hne) k
      exact h.ne' hgap
    subst t2
    have hs : sshBranchSq t1 t1 a k = 0 := by
      simpa [sshGap, Real.sqrt_eq_zero (sshBranchSq_nonneg t1 t1 a k)] using hgap
    have hf : (2 * t1 ^ 2) * (Real.cos (k * a) + 1) = 0 := by
      calc
        _ = sshBranchSq t1 t1 a k := by unfold sshBranchSq; ring
        _ = 0 := hs
    have hc := (mul_eq_zero.mp hf).resolve_left (by positivity)
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, hc⟩
    have hs : sshBranchSq t1 t1 a k = 0 := by rw [sshBranchSq, hc]; ring
    simp [sshGap, hs]

end

end ChemPaperLib.MaterialsAndSolidState.BandTheory
