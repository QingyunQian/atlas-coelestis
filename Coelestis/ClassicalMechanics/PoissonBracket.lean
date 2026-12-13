import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Jacobi identity and Poisson's theorem (CM-05)

For a real Hilbert space of positions and momenta, including Euclidean space in any
finite dimension, use Physlib's canonical Poisson bracket with arguments ordered
as momentum then position. The observables are jointly C² on the entire product
space. The Jacobi identity follows from symmetry of the second Fréchet derivative.
It implies that the bracket of two observables that globally commute with an
autonomous Hamiltonian also commutes with that Hamiltonian. This statement concerns
the linear phase space and time-independent observables.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open _root_.ClassicalMechanics (poissonBracket)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

open ContinuousLinearMap InnerProductSpace
open scoped Gradient RealInnerProductSpace

noncomputable section

/-- Send a differential to its canonical Hamiltonian direction in (p, q) order. -/
private def hamiltonianDirection :
    ((X × X) →L[ℝ] ℝ) →L[ℝ] (X × X) :=
  let riesz := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let restrict := (compL ℝ X (X × X) ℝ).flip
  (-(riesz.comp (restrict (inr ℝ X X)))).prod (riesz.comp (restrict (inl ℝ X X)))

private lemma hamiltonianDirection_skew (A B : (X × X) →L[ℝ] ℝ) :
    A (hamiltonianDirection B) = -B (hamiltonianDirection A) := by
  let riesz := (toDual ℝ X).symm
  let Ap := A.comp (inl ℝ X X)
  let Aq := A.comp (inr ℝ X X)
  let Bp := B.comp (inl ℝ X X)
  let Bq := B.comp (inr ℝ X X)
  change A (-riesz Bq, riesz Bp) = -B (-riesz Aq, riesz Ap)
  have split (L : (X × X) →L[ℝ] ℝ) (u v : X) :
      L (-u, v) = -(L.comp (inl ℝ X X)) u + (L.comp (inr ℝ X X)) v := by
    change L (-u, v) = -L (u, 0) + L (0, v)
    rw [← map_neg, ← map_add]
    simp
  rw [split, split]
  change -Ap (riesz Bq) + Aq (riesz Bp) = -(-Bp (riesz Aq) + Bq (riesz Ap))
  simp only [← toDual_symm_apply]
  rw [real_inner_comm (riesz Ap), real_inner_comm (riesz Aq)]
  ring

omit [CompleteSpace X] in
private lemma fderiv_slice (f : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, q)) :
    fderiv ℝ (fun p' => f p' q) p = (fderiv ℝ (Function.uncurry f) (p, q)).comp (inl ℝ X X) ∧
      fderiv ℝ (fun q' => f p q') q =
        (fderiv ℝ (Function.uncurry f) (p, q)).comp (inr ℝ X X) := by
  constructor
  · have hi : HasFDerivAt (fun p' : X => (p', q)) (inl ℝ X X) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const q p)
    exact (hf.hasFDerivAt.comp p hi).fderiv
  · have hi : HasFDerivAt (fun q' : X => (p, q')) (inr ℝ X X) q :=
      (hasFDerivAt_const p q).prodMk (hasFDerivAt_id q)
    exact (hf.hasFDerivAt.comp q hi).fderiv

private lemma poissonBracket_eq_direction (f g : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, q))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (p, q)) :
    poissonBracket f g p q =
      fderiv ℝ (Function.uncurry f) (p, q) (hamiltonianDirection
        (fderiv ℝ (Function.uncurry g) (p, q))) := by
  obtain ⟨hfp, hfq⟩ := fderiv_slice f p q hf
  obtain ⟨hgp, hgq⟩ := fderiv_slice g p q hg
  let F := fderiv ℝ (Function.uncurry f) (p, q)
  let G := fderiv ℝ (Function.uncurry g) (p, q)
  let riesz := (toDual ℝ X).symm
  rw [_root_.ClassicalMechanics.poissonBracket, gradient, gradient, gradient, gradient,
    hfp, hfq, hgp, hgq]
  change ⟪riesz (F.comp (inr ℝ X X)), riesz (G.comp (inl ℝ X X))⟫_ℝ -
    ⟪riesz (F.comp (inl ℝ X X)), riesz (G.comp (inr ℝ X X))⟫_ℝ =
      F (-riesz (G.comp (inr ℝ X X)), riesz (G.comp (inl ℝ X X)))
  rw [show (-(riesz (G.comp (inr ℝ X X))), riesz (G.comp (inl ℝ X X))) =
    -(riesz (G.comp (inr ℝ X X)), 0) + (0, riesz (G.comp (inl ℝ X X))) by simp]
  dsimp only [riesz]
  simp only [toDual_symm_apply, comp_apply, inl_apply, inr_apply, map_add, map_neg]
  ring

/-- Differentiate the bracket as evaluation of one differential on the Hamiltonian
direction of the other. Skew symmetry moves that direction to the first term's
differential, leaving only Hessians. -/
private lemma poissonBracket_nested (f g h : X → X → ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hh : Differentiable ℝ (Function.uncurry h)) (p q : X) :
    let F := fderiv ℝ (Function.uncurry f)
    let G := fderiv ℝ (Function.uncurry g)
    let H := fderiv ℝ (Function.uncurry h)
    let z := (p, q)
    poissonBracket (poissonBracket f g) h p q =
      fderiv ℝ F z (hamiltonianDirection (H z)) (hamiltonianDirection (G z)) -
      fderiv ℝ G z (hamiltonianDirection (H z)) (hamiltonianDirection (F z)) := by
  dsimp only
  let F := fderiv ℝ (Function.uncurry f)
  let G := fderiv ℝ (Function.uncurry g)
  let z := (p, q)
  have hfDiff : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by norm_num)
  have hgDiff : Differentiable ℝ (Function.uncurry g) := hg.differentiable (by norm_num)
  have hF : Differentiable ℝ F :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hG : Differentiable ℝ G :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hDir : HasFDerivAt (fun x => hamiltonianDirection (G x))
      (hamiltonianDirection.comp (fderiv ℝ G z)) z :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := G) (g := ⇑(hamiltonianDirection (X := X))) z
      (hamiltonianDirection.hasFDerivAt (x := G z)) (hG z).hasFDerivAt
  have hEq : Function.uncurry (poissonBracket f g) =
      fun x => F x (hamiltonianDirection (G x)) := by
    funext x
    exact poissonBracket_eq_direction f g x.1 x.2 (hfDiff x) (hgDiff x)
  have hBrDiff : DifferentiableAt ℝ (Function.uncurry (poissonBracket f g)) z :=
    hEq ▸ ((hF z).hasFDerivAt.clm_apply hDir).differentiableAt
  rw [poissonBracket_eq_direction _ _ p q hBrDiff (hh z), hEq,
    ((hF z).hasFDerivAt.clm_apply hDir).fderiv]
  set u := hamiltonianDirection (fderiv ℝ (Function.uncurry h) z)
  change F z (hamiltonianDirection (fderiv ℝ G z u)) +
    fderiv ℝ F z u (hamiltonianDirection (G z)) =
    fderiv ℝ F z u (hamiltonianDirection (G z)) -
    fderiv ℝ G z u (hamiltonianDirection (F z))
  rw [hamiltonianDirection_skew (F z)]
  ring

/-- Jacobi identity for the canonical Poisson bracket of jointly C² observables. -/
theorem poissonBracket_jacobi (f g h : X → X → ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (p q : X) :
    poissonBracket (poissonBracket f g) h p q +
      poissonBracket (poissonBracket g h) f p q +
      poissonBracket (poissonBracket h f) g p q = 0 := by
  rw [poissonBracket_nested f g h hf hg (hh.differentiable (by norm_num)),
    poissonBracket_nested g h f hg hh (hf.differentiable (by norm_num)),
    poissonBracket_nested h f g hh hf (hg.differentiable (by norm_num))]
  have hfSymm := (hf.contDiffAt (x := (p, q))).isSymmSndFDerivAt (by simp)
  have hgSymm := (hg.contDiffAt (x := (p, q))).isSymmSndFDerivAt (by simp)
  have hhSymm := (hh.contDiffAt (x := (p, q))).isSymmSndFDerivAt (by simp)
  rw [hfSymm (hamiltonianDirection (fderiv ℝ (Function.uncurry h) (p, q))),
    hgSymm (hamiltonianDirection (fderiv ℝ (Function.uncurry f) (p, q))),
    hhSymm (hamiltonianDirection (fderiv ℝ (Function.uncurry g) (p, q)))]
  ring

/-- Poisson's theorem: the bracket of two observables commuting with an autonomous
Hamiltonian also commutes with that Hamiltonian. -/
theorem poissonBracket_commutes_of_commutes (f g H : X → X → ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hfH : ∀ p q, poissonBracket f H p q = 0)
    (hgH : ∀ p q, poissonBracket g H p q = 0) (p q : X) :
    poissonBracket (poissonBracket f g) H p q = 0 := by
  have hLeft : poissonBracket g H = fun _ _ => 0 := funext fun p => funext fun q => hgH p q
  have hRight : poissonBracket H f = fun _ _ => 0 := by
    funext p q
    rw [_root_.ClassicalMechanics.poissonBracket_antisymm H f, hfH, neg_zero]
  have hZero (k : X → X → ℝ) : poissonBracket (fun _ _ => 0) k p q = 0 := by
    simp [_root_.ClassicalMechanics.poissonBracket, gradient]
  simpa [hLeft, hRight, hZero] using poissonBracket_jacobi f g H hf hg hH p q

end

end Coelestis.ClassicalMechanics
