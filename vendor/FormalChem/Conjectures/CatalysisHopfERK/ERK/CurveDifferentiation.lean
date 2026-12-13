import Conjectures.CatalysisHopfERK.ERK.PhysicalBranch
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace CatalysisHopfERK.ERK.Parameters
open ChemPaperLib.Kinetics
noncomputable section

variable {a : Parameters}

private theorem r_differentiable (ha : a.Valid) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ a.r4 u ∧ DifferentiableAt ℝ a.r6 u ∧
    DifferentiableAt ℝ a.r8 u ∧ DifferentiableAt ℝ a.r11 u := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  unfold r4 r11 r6 r8
  exact ⟨by fun_prop (disch := positivity),by fun_prop (disch := positivity),
    by fun_prop (disch := positivity),by fun_prop (disch := positivity)⟩

theorem weights_differentiable (ha : a.Valid) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ a.A u ∧ DifferentiableAt ℝ a.B u ∧ DifferentiableAt ℝ a.H u := by
  obtain ⟨h4,h6,h8,h11⟩ := r_differentiable ha hu
  unfold A B H
  exact ⟨by fun_prop,by fun_prop,by fun_prop (disch := positivity)⟩

theorem free_bound_differentiable (ha : a.Valid) {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    DifferentiableAt ℝ (a.freeP s c) u ∧ DifferentiableAt ℝ (a.boundP s c) u := by
  obtain ⟨hA,hB,hH⟩ := weights_differentiable ha hu
  obtain ⟨hAp,hBp,hHp⟩ := positive_factors ha hu
  have hF : DifferentiableAt ℝ (a.fraction s c) u := by
    unfold fraction Quadratic.smallRoot Quadratic.disc
    fun_prop (disch := positivity)
  exact ⟨by unfold freeP; fun_prop,by unfold boundP; fun_prop (disch := positivity)⟩

theorem lift_differentiable (ha : a.Valid) {U Z Y : ℝ → ℝ} {t : ℝ}
    (hdU : DifferentiableAt ℝ U t) (hdZ : DifferentiableAt ℝ Z t) (hdY : DifferentiableAt ℝ Y t)
    (hu : 0 < U t) (hz : 0 < Z t) :
    DifferentiableAt ℝ (fun q => a.lift (U q) (Z q) (Y q)) t := by
  obtain ⟨h4,h6,h8,h11⟩ := r_differentiable ha hu
  have h10 := ha.h10
  have h11p := ha.h11
  have h12 := ha.h12
  have h13 := ha.h13
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [lift] <;> fun_prop (disch := positivity)

theorem curve_differentiable (ha : a.Valid) {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    DifferentiableAt ℝ (a.curve s c) u := by
  obtain ⟨hz,hy⟩ := free_bound_differentiable ha hs hc hu
  exact lift_differentiable ha differentiableAt_id hz hy hu (curve_spec ha hs hc hu).1

theorem kinase_differentiable (ha : a.Valid) {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    DifferentiableAt ℝ (a.kinaseCurve s c) u := by
  have h := curve_differentiable ha hs hc hu
  unfold kinaseCurve totalKinase
  fun_prop

theorem curve_contDiffOn {s c : ℝ} (ha : a.Valid) (hs : 0 < s) (hc : 0 < c) :
    ContDiffOn ℝ 1 (a.curve s c) (Set.Ioi 0) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hz,_,_⟩ := curve_spec ha hs hc hu
  obtain ⟨hAp,hBp,hHp⟩ := positive_factors ha hu
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  change 0 < u at hu
  have d6 : ContDiffAt ℝ 1 a.r6 u := by unfold r6; fun_prop (disch := positivity)
  have d8 : ContDiffAt ℝ 1 a.r8 u := by unfold r8; fun_prop (disch := positivity)
  have d4 : ContDiffAt ℝ 1 a.r4 u := by unfold r4; fun_prop
  have d11 : ContDiffAt ℝ 1 a.r11 u := by unfold r11; fun_prop
  have dA : ContDiffAt ℝ 1 a.A u := by unfold A; fun_prop
  have dB : ContDiffAt ℝ 1 a.B u := by unfold B; fun_prop
  have dH : ContDiffAt ℝ 1 a.H u := by unfold H; fun_prop (disch := positivity)
  have dF : ContDiffAt ℝ 1 (a.fraction s c) u := by
    unfold fraction Quadratic.smallRoot Quadratic.disc
    fun_prop (disch := positivity)
  have dZ : ContDiffAt ℝ 1 (a.freeP s c) u := by unfold freeP; fun_prop
  have dY : ContDiffAt ℝ 1 (a.boundP s c) u := by unfold boundP; fun_prop (disch := positivity)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [curve,lift] <;> fun_prop (disch := positivity)

theorem curve_recovers {k : Rates (Fin 18)} (hk : Admissible k) {x : State} (hx : IsPos x)
    (he : paperODE k x = 0) {u s c : ℝ} (hu : 0 < u) (hz : u*x 2 = x 1)
    (hs : 0 < s) (hc : 0 < c) (hxS : totalSubstrate x = s) (hxP : totalPhosphatase x = c) :
    x = (effective k).curve s c u := by
  let a := effective k
  have ha := effective_valid hk
  have h1 := a.reconstruct ha hx (kineticRelations_of_ODE hk he) hz hu
  obtain ⟨hZ,hY,h2⟩ := a.curve_spec ha hs hc hu
  obtain ⟨hA,hB,hH⟩ := a.positive_factors ha hu
  have h3 := a.totals_lift ha hu (hx 2) (x 4)
  have h4 := a.totals_lift ha hu hZ (a.boundP s c u)
  change totals (a.lift _ _ _) = _ at h2
  rw [h4] at h2
  rw [← h1] at h3
  simp only [totals,Prod.mk.injEq,hxS,hxP] at h2 h3
  have hy := bound_unique hA hB hH (hx 2) hZ (hx 4) hY (h3.2.2.symm.trans h2.2.2.symm)
    (h3.1.symm.trans h2.1.symm)
  have hz' : x 2 = a.freeP s c u := by linarith [h3.2.2,h2.2.2,congrArg (a.B u * ·) hy]
  exact h1.trans (by rw [hy,hz']; rfl)

end
end CatalysisHopfERK.ERK.Parameters
