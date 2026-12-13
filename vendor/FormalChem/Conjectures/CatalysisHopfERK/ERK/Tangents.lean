import Mathlib.Analysis.Calculus.Deriv.Inv
import Conjectures.CatalysisHopfERK.ERK.Frames
import Conjectures.CatalysisHopfERK.ERK.CurveDifferentiation

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix Filter
open scoped Topology
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]

private theorem measure_deriv {f : ℝ → State} {v : State} {t : ℝ} (h : HasDerivAt f v t) (i : Fin 3) :
    HasDerivAt (fun q => measure i (f q)) (measure i v) t :=
  ((measure i).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h

private theorem vf_tangent (N : Network R) (k : Rates R) {x : State} {f : ℝ → State} {v : State} {t : ℝ}
    (hx : x=f t) (hd : HasDerivAt f v t) (hf : ∀ᶠ q in 𝓝 t, N.massActionVF k (f q) = 0) :
    erkFDeriv N k x v = 0 :=
  ((hasFDerivAt_erk N k x).comp_hasDerivAt_of_eq t hd hx).unique
    ((hasDerivAt_const t (0:State)).congr_of_eventuallyEq hf)

def tangentCols (a : Parameters) (s c u : ℝ) : Fin 3 → State :=
  let z := a.freeP s c u
  let y := a.boundP s c u
  ![deriv (a.curve s c) u, deriv (fun t => a.lift u t y) z, deriv (fun t => a.lift u z t) y]

structure TangentData (N : Network R) (k : Rates R) (a : Parameters) (s c u : ℝ) : Prop where
  vanish : ∀ j, erkFDeriv N k (a.curve s c u) (tangentCols a s c u j) = 0
  free : ∀ j, ![(tangentCols a s c u j) 1,(tangentCols a s c u j) 2,(tangentCols a s c u j) 4] =
    ![![a.freeP s c u+u*deriv (a.freeP s c) u,deriv (a.freeP s c) u,deriv (a.boundP s c) u],
      ![u,1,0], ![0,0,1]] j
  substrate : ∀ j, measure 0 (tangentCols a s c u j) = ![0,-(a.H u*a.boundP s c u)/(a.freeP s c u)^2,
    a.A u+a.B u+a.H u/a.freeP s c u] j
  phosphatase : ∀ j, measure 2 (tangentCols a s c u j) = ![0,1,a.B u] j
  kinase : measure 1 (tangentCols a s c u 0) = deriv (a.kinaseCurve s c) u

theorem curve_tangents (N : Network R) (k : Rates R) (k' : Rates (Fin 18))
    (hode : ∀ x, N.massActionVF k x = paperODE k' x) (hk : Admissible k')
    {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) : TangentData N k (effective k') s c u := by
  let a := effective k'
  let z := a.freeP s c u
  let y := a.boundP s c u
  let U := a.curve s c
  let Z := fun t => a.lift u t y
  let Y := fun t => a.lift u z t
  have ha := effective_valid hk
  obtain ⟨hz,hy,_⟩ := a.curve_spec ha hs hc hu
  have hU := (a.curve_differentiable ha hs hc hu).hasDerivAt
  have hZ : HasDerivAt Z (deriv Z z) z := (a.lift_differentiable ha (differentiableAt_const u)
    differentiableAt_id (differentiableAt_const y) hu hz).hasDerivAt
  have hY : HasDerivAt Y (deriv Y y) y := (a.lift_differentiable ha (differentiableAt_const u)
    (differentiableAt_const z) differentiableAt_id hu hz).hasDerivAt
  obtain ⟨dz,dy⟩ := a.free_bound_differentiable ha hs hc hu
  have eq {v w t : ℝ} (hv : 0 < v) (hw : 0 < w) : N.massActionVF k (a.lift v w t) = 0 :=
    (hode _).trans (ode_of_kineticRelations hk (a.lift_relations ha hv hw t))
  have totU : ∀ᶠ t in 𝓝 u, totals (U t) = (s,a.kinaseCurve s c t,c) := by
    filter_upwards [lt_mem_nhds hu] with t ht using (a.curve_spec ha hs hc ht).2.2
  have totZ : ∀ᶠ t in 𝓝 z, totals (Z t) =
      ((a.A u+a.B u)*y+a.H u*y/t,u*t+a.A u*y,t+a.B u*y) := by
    filter_upwards [lt_mem_nhds hz] with t ht using a.totals_lift ha hu ht y
  have totY : ∀ t, totals (Y t) =
      ((a.A u+a.B u)*t+a.H u*t/z,u*z+a.A u*t,z+a.B u*t) := fun t => a.totals_lift ha hu hz t
  constructor
  · intro j
    fin_cases j
    · apply vf_tangent N k (f:=U) rfl hU
      filter_upwards [lt_mem_nhds hu] with t ht using eq ht (a.curve_spec ha hs hc ht).1
    · apply vf_tangent N k (f:=Z) rfl hZ
      filter_upwards [lt_mem_nhds hz] with t ht using eq hu ht
    · apply vf_tangent N k (f:=Y) rfl hY
      exact Filter.Eventually.of_forall fun _ => eq hu hz
  · intro j
    funext i
    fin_cases j <;> fin_cases i
    · exact (hasDerivAt_pi.mp hU 1).unique (by simpa [Pi.mul_def] using! (hasDerivAt_id u).mul dz.hasDerivAt)
    · exact (hasDerivAt_pi.mp hU 2).unique dz.hasDerivAt
    · exact (hasDerivAt_pi.mp hU 4).unique dy.hasDerivAt
    · exact (hasDerivAt_pi.mp hZ 1).unique (by simpa using! (hasDerivAt_id z).const_mul u)
    · exact (hasDerivAt_pi.mp hZ 2).unique (hasDerivAt_id z)
    · exact (hasDerivAt_pi.mp hZ 4).unique (hasDerivAt_const z y)
    · exact (hasDerivAt_pi.mp hY 1).unique (hasDerivAt_const y (u*z))
    · exact (hasDerivAt_pi.mp hY 2).unique (hasDerivAt_const y z)
    · exact (hasDerivAt_pi.mp hY 4).unique (hasDerivAt_id y)
  · intro j
    fin_cases j
    · exact (measure_deriv hU 0).unique ((hasDerivAt_const u s).congr_of_eventuallyEq
        (totU.mono fun _ h => congrArg Prod.fst h))
    · apply (measure_deriv hZ 0).unique
      apply HasDerivAt.congr_of_eventuallyEq _ (totZ.mono fun _ h => congrArg Prod.fst h)
      simpa [Pi.add_def] using! (((hasDerivAt_const z (a.H u*y)).div (hasDerivAt_id z) hz.ne').const_add ((a.A u+a.B u)*y))
    · apply (measure_deriv hY 0).unique
      apply HasDerivAt.congr_of_eventuallyEq _ (.of_forall fun t => congrArg Prod.fst (totY t))
      simpa [Pi.add_def] using! (((hasDerivAt_id y).const_mul (a.A u+a.B u)).add (((hasDerivAt_id y).const_mul (a.H u)).div_const z))
  · intro j
    fin_cases j
    · exact (measure_deriv hU 2).unique ((hasDerivAt_const u c).congr_of_eventuallyEq
        (totU.mono fun _ h => congrArg (fun w => w.2.2) h))
    · exact (measure_deriv hZ 2).unique (((hasDerivAt_id z).add_const (a.B u*y)).congr_of_eventuallyEq
        (totZ.mono fun _ h => congrArg (fun w => w.2.2) h))
    · apply (measure_deriv hY 2).unique
      apply HasDerivAt.congr_of_eventuallyEq (f:=fun t => z+a.B u*t) _
      · exact Filter.Eventually.of_forall fun t => congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (totY t)
      simpa [Pi.add_def] using! (((hasDerivAt_id y).const_mul (a.B u)).const_add z)
  · exact (measure_deriv hU 1).deriv.symm

end
end CatalysisHopfERK.ERK
