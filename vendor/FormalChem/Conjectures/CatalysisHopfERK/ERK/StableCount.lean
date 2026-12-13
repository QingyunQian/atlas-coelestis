import Conjectures.CatalysisHopfERK.ERK.Slope

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics
noncomputable section

attribute [local irreducible] Matrix.det in
theorem stable_count {R : Type} [Fintype R] [DecidableEq R] (N : Network R) (k : Rates R)
    (k' : Rates (Fin 18)) (hode : ∀ x, N.massActionVF k x = paperODE k' x) (hk : Admissible k')
    (compat : ∀ x x₀, x-x₀ ∈ N.stoichSubspace ↔ totals x = totals x₀)
    {x₀ : State} (hx₀ : IsPos x₀) {n : ℕ}
    (hcount : ∀ T : Finset State, (∀ x ∈ T, N.PosCompatClass x₀ x ∧ N.IsPosEquilibrium k x) → T.card ≤ n)
    (S : Finset State) (hS : ∀ x ∈ S, N.PosCompatClass x₀ x ∧ IsHurwitzStable N k x) :
    2*S.card ≤ n+1 := by
  classical
  let a := effective k'
  let s := totalSubstrate x₀
  let c := totalPhosphatase x₀
  let E := a.kinaseCurve s c
  let ratio := fun x : State => x 1 / x 2
  have ha := effective_valid hk
  have hs : 0 < s := by
    dsimp [s,totalSubstrate]
    linarith [hx₀ 0,hx₀ 3,hx₀ 4,hx₀ 5,hx₀ 6,hx₀ 7,hx₀ 8,hx₀ 9,hx₀ 10,hx₀ 11]
  have hc : 0 < c := by dsimp [c,totalPhosphatase]; linarith [hx₀ 2,hx₀ 3,hx₀ 4,hx₀ 5]
  have onCurve {x} (hx : x ∈ S) : 0 < ratio x ∧ x = a.curve s c (ratio x) ∧
      E (ratio x) = totalKinase x₀ ∧ 0 < deriv E (ratio x) := by
    obtain ⟨hC,he,hHur⟩ := hS x hx
    have hu : 0 < ratio x := div_pos (he.1 1) (he.1 2)
    have hT := (compat x x₀).1 hC.2
    have hrec := Parameters.curve_recovers hk he.1 ((hode x).symm.trans he.2) hu
      (div_mul_cancel₀ _ (he.1 2).ne') hs hc (congrArg Prod.fst hT) (congrArg (fun w => w.2.2) hT)
    have hdet := det_neg_of_hurwitz hHur
    obtain ⟨C,hpos,hid⟩ := determinant_slope N k k' hode hk hs hc hu
    rw [← hrec] at hid
    refine ⟨hu,hrec,?_,?_⟩
    · change totalKinase (a.curve s c (ratio x)) = _
      rw [← hrec]
      exact congrArg (fun w => w.2.1) hT
    · change 0 < deriv (a.kinaseCurve s c) (ratio x)
      rw [hid] at hdet
      exact pos_of_mul_neg_right hdet (neg_nonpos.mpr hpos.le)
  have hinj : Set.InjOn ratio S := by
    intro x hx y hy h
    exact (onCurve hx).2.1.trans ((congrArg (a.curve s c) h).trans (onCurve hy).2.1.symm)
  have hE : ContinuousOn E (Set.Ioi 0) := fun u hu =>
    (a.kinase_differentiable ha hs hc hu).continuousAt.continuousWithinAt
  obtain ⟨T,hcard,hT⟩ := increasing_roots_count hE (c:=totalKinase x₀) (S.image ratio) (by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(onCurve hx).1,(onCurve hx).2.2⟩)
  have imageh : ∀ x ∈ T.image (a.curve s c), N.PosCompatClass x₀ x ∧ N.IsPosEquilibrium k x := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz,hy,ht⟩ := a.curve_spec ha hs hc (hT u hu).1
    have hp := a.lift_pos ha (hT u hu).1 hz hy
    refine ⟨⟨hp,(compat _ _).2 ?_⟩,hp,(hode _).trans (ode_of_kineticRelations hk
      (a.lift_relations ha (hT u hu).1 hz _))⟩
    exact ht.trans (Prod.ext rfl (Prod.ext (hT u hu).2 rfl))
  have curveinj : Set.InjOn (a.curve s c) T := by
    have rat (u) (hu : u ∈ T) : ratio (a.curve s c u) = u := by
      change u*a.freeP s c u/a.freeP s c u = u
      exact mul_div_cancel_right₀ _ (a.curve_spec ha hs hc (hT u hu).1).1.ne'
    intro x hx y hy h
    exact (rat x hx).symm.trans ((congrArg ratio h).trans (rat y hy))
  have endBound := hcount _ imageh
  rw [Finset.card_image_of_injOn curveinj] at endBound
  rw [Finset.card_image_of_injOn hinj] at hcard
  omega

end
end CatalysisHopfERK.ERK
