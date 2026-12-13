import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# The Nernst equation and reversible cell thermodynamics

For an ideal solution with a unit activity reference, the reaction quotient determines
the correction to the standard cell potential. At zero current, the equilibrium condition
relates the standard potential to the equilibrium constant. The Gibbs energy derivatives
give the temperature and pressure coefficients. The model excludes kinetic overpotentials,
junction potentials, and non-ideal activity coefficients.
-/

namespace ChemPaperLib.Electrochemistry.NernstEquation

noncomputable section

/-- Standard potential and positive parameters of a reversible cell. -/
structure ModelAssumptions where
  E0 : ℝ
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  n : ℝ
  n_pos : 0 < n
  F : ℝ
  F_pos : 0 < F
  Q : ℝ
  Q_pos : 0 < Q

/-- The Nernst potential of a cell reaction with reaction quotient `Q`. -/
noncomputable def nernst (E0 R T n F Q : ℝ) : ℝ := E0 - (R * T / (n * F)) * Real.log Q

/-- The Nernst slope `R T / (n F)`. -/
noncomputable def nernstSlope (R T n F : ℝ) : ℝ := R * T / (n * F)

/-- The equilibrium constant implied by the standard potential. -/
noncomputable def equilibriumConstantFromE0 (E0 R T n F : ℝ) : ℝ :=
  Real.exp (n * F * E0 / (R * T))

/-- The cell potential obtained from the Gibbs energy of reaction, `E = -dG / (n F)`. -/
noncomputable def cellPotentialOfGibbs (dG n F : ℝ) : ℝ := -dG / (n * F)

theorem nernst_eq_standard_add_log_inv {E0 R T n F Q : ℝ} (hQ : 0 < Q) :
    nernst E0 R T n F Q = E0 + (R * T / (n * F)) * Real.log (1 / Q) := by
  rw [nernst, Real.log_div one_ne_zero hQ.ne', Real.log_one]
  ring

theorem nernst_at_unit_quotient {E0 R T n F : ℝ} : nernst E0 R T n F 1 = E0 := by
  simp [nernst]

theorem nernst_strictAntiOn {E0 R T n F : ℝ} (hRT : 0 < R * T) (hnF : 0 < n * F) :
    StrictAntiOn (nernst E0 R T n F) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy) (div_pos hRT hnF)) E0

theorem nernst_hasDerivAt_log {E0 R T n F Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (nernst E0 R T n F) (-(R * T / (n * F)) / Q) Q := by
  unfold nernst
  simpa [div_eq_mul_inv] using
    (((Real.hasDerivAt_log hQ.ne').const_mul (R * T / (n * F))).const_sub E0)

theorem nernst_slope_pos {R T n F : ℝ} (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) :
    0 < nernstSlope R T n F := by
  exact div_pos (mul_pos hR hT) (mul_pos hn hF)

theorem equilibrium_constant_from_E0 {E0 R T n F : ℝ} :
    Real.log (equilibriumConstantFromE0 E0 R T n F) = n * F * E0 / (R * T) := by
  exact Real.log_exp _

theorem nernst_eq_zero_iff {E0 R T n F Q : ℝ} (hQ : 0 < Q) (hRT : R * T ≠ 0)
    (hnF : n * F ≠ 0) : nernst E0 R T n F Q = 0 ↔ Real.log Q = n * F * E0 / (R * T) := by
  rw [nernst_eq_standard_add_log_inv hQ, one_div, Real.log_inv, mul_neg, ← sub_eq_add_neg,
    sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hnF, eq_div_iff hRT]
  constructor <;> intro h <;> linarith only [h]

theorem nernst_conc_cell {R T n F Q : ℝ} (hQ : 0 < Q) :
    nernst 0 R T n F Q = -(R * T / (n * F)) * Real.log Q := by
  rw [nernst_eq_standard_add_log_inv hQ, one_div, Real.log_inv]
  ring

theorem nernst_temperature_slope {E0 R n F Q : ℝ} (hQ : 0 < Q) (T : ℝ) :
    HasDerivAt (fun T => nernst E0 R T n F Q) (-(R / (n * F)) * Real.log Q) T := by
  simp_rw [nernst_eq_standard_add_log_inv hQ]
  simpa [one_div, neg_mul] using
    (((((hasDerivAt_id T).const_mul R).div_const (n * F)).mul_const (Real.log (1 / Q))).const_add E0)

theorem nernst_eq_gibbs {dG0 R T n F Q : ℝ} :
    nernst (-(dG0 / (n * F))) R T n F Q = cellPotentialOfGibbs (dG0 + R * T * Real.log Q) n F := by
  unfold nernst cellPotentialOfGibbs
  simp only [div_eq_mul_inv]
  ring

theorem nernst_temperatureCoefficient_of_gibbs {E dG : ℝ → ℝ → ℝ} {n F dS : ℝ} (hnF : n * F ≠ 0)
    (hE : ∀ T p : ℝ, E T p = -dG T p / (n * F)) {T p : ℝ}
    (hgibbs : HasDerivAt (fun T => dG T p) (-dS) T) :
    HasDerivAt (fun T => E T p) (dS / (n * F)) T := by
  simp_rw [hE]
  apply (hgibbs.neg.div (hasDerivAt_const T (n * F)) hnF).congr_deriv
  simp [sq, mul_div_mul_right _ _ hnF]

theorem nernst_pressureCoefficient_of_gibbs {E dG : ℝ → ℝ → ℝ} {n F dV : ℝ} (hnF : n * F ≠ 0)
    (hE : ∀ T p : ℝ, E T p = -dG T p / (n * F)) {T p : ℝ}
    (hgibbs : HasDerivAt (fun p => dG T p) dV p) :
    HasDerivAt (fun p => E T p) (-(dV / (n * F))) p := by
  simp_rw [hE]
  apply (hgibbs.neg.div (hasDerivAt_const p (n * F)) hnF).congr_deriv
  simp [sq, mul_div_mul_right _ _ hnF, neg_div]

theorem nernst_strictMono_in_E0 {R T n F : ℝ} (hRT : 0 < R * T) (hnF : 0 < n * F) {Q : ℝ}
    (hQ : 0 < Q) {E₁ E₂ : ℝ} (h : E₁ < E₂) : nernst E₁ R T n F Q < nernst E₂ R T n F Q := by
  -- Express both potentials in units of the positive Nernst slope.
  have hs := div_pos hRT hnF
  rw [nernst_eq_standard_add_log_inv hQ, nernst_eq_standard_add_log_inv hQ]
  apply (div_lt_div_iff_of_pos_right hs).mp
  simpa only [add_div, add_lt_add_iff_right] using (div_lt_div_iff_of_pos_right hs).mpr h

theorem nernst_additive_in_log {E0 R T n F Q₁ Q₂ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) :
    nernst E0 R T n F (Q₁ * Q₂) = nernst E0 R T n F Q₁ + nernst E0 R T n F Q₂ - E0 := by
  rw [nernst, Real.log_mul h₁.ne' h₂.ne']
  unfold nernst
  ring

theorem nernst_le_standard_of_quotient_ge_one {E0 R T n F Q : ℝ} (hRT : 0 < R * T)
    (hnF : 0 < n * F) (hQ : 0 < Q) (hQ1 : 1 ≤ Q) : nernst E0 R T n F Q ≤ E0 := by
  exact sub_le_self _ (mul_nonneg (div_pos hRT hnF).le ((Real.log_nonneg_iff hQ).2 hQ1))

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < nernstSlope M.R M.T M.n M.F ∧
      nernst M.E0 M.R M.T M.n M.F M.Q - M.E0 =
        -(M.R * M.T / (M.n * M.F)) * Real.log M.Q ∧
      0 < equilibriumConstantFromE0 M.E0 M.R M.T M.n M.F := by
  refine ⟨nernst_slope_pos M.R_pos M.T_pos M.n_pos M.F_pos, ?_, Real.exp_pos _⟩
  rw [nernst_eq_standard_add_log_inv M.Q_pos, one_div, Real.log_inv]
  ring

end
end ChemPaperLib.Electrochemistry.NernstEquation
