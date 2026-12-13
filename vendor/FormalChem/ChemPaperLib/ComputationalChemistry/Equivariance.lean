import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # Forces from rigid-motion invariant potentials -/

noncomputable section

namespace ChemPaperLib.ComputationalChemistry.Equivariance

open Matrix
open scoped BigOperators

abbrev Config (N : Type*) := N → Fin 3 → ℝ

variable {N : Type*}

def translate (a : Fin 3 → ℝ) (r : Config N) : Config N := fun i => r i + a

def applyOrth (Q : Matrix (Fin 3) (Fin 3) ℝ) (r : Config N) : Config N :=
  fun i => Q *ᵥ r i

def IsTranslationInvariant (V : Config N → ℝ) : Prop :=
  ∀ a r, V (translate a r) = V r

def IsO3Invariant (V : Config N → ℝ) : Prop :=
  ∀ Q ∈ orthogonalGroup (Fin 3) ℝ, ∀ r, V (applyOrth Q r) = V r

def IsSO3Invariant (V : Config N → ℝ) : Prop :=
  ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ r, V (applyOrth Q r) = V r

variable [Fintype N] [DecidableEq N]

def grad (V : Config N → ℝ) (r : Config N) : Config N :=
  fun i k => fderiv ℝ V r (Pi.single i (Pi.single k 1))

def force (V : Config N → ℝ) (r : Config N) : Config N := fun i => -grad V r i

variable {V : Config N → ℝ} {r : Config N}

theorem fderiv_eq_sum_dotProduct (_hV : DifferentiableAt ℝ V r) (h : Config N) :
    fderiv ℝ V r h = ∑ i, grad V r i ⬝ᵥ h i := by
  have decomp : h = ∑ i : N, ∑ k : Fin 3, h i k • Pi.single i (Pi.single k (1 : ℝ)) := by
    ext j l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    simp [ite_apply, Pi.single_apply]
  conv_lhs => rw [decomp]
  simp [dotProduct, grad, map_sum, mul_comm]

theorem force_translate (inv : IsTranslationInvariant V) (_hV : DifferentiableAt ℝ V r)
    (a : Fin 3 → ℝ) (i : N) : force V (translate a r) i = force V r i := by
  have hinv : (fun s : Config N => V (s + fun _ => a)) = V := funext (inv a)
  have heq := congrArg (fun f : Config N → ℝ => fderiv ℝ f r) hinv
  rw [fderiv_comp_add_right] at heq
  have heq' : fderiv ℝ V (translate a r) = fderiv ℝ V r := heq
  funext k
  simp only [force, Pi.neg_apply, grad, heq']

private def applyOrthCLM (Q : Matrix (Fin 3) (Fin 3) ℝ) : Config N →L[ℝ] Config N :=
  LinearMap.toContinuousLinearMap
    { toFun := applyOrth Q
      map_add' := fun x y => funext fun i => Q.mulVec_add (x i) (y i)
      map_smul' := fun c x => funext fun i => Q.mulVec_smul c (x i) }

omit [DecidableEq N] in
private theorem applyOrthCLM_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Config N) (i : N) :
    applyOrthCLM Q x i = Q *ᵥ x i := rfl

omit [DecidableEq N] in
private theorem fderiv_applyOrth (inv : IsO3Invariant V) (hV : DifferentiableAt ℝ V r)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) :
    fderiv ℝ V (applyOrth Q r) = (fderiv ℝ V r).comp (applyOrthCLM Qᵀ) := by
  have hinverse : Qᵀ * Q = 1 := by rwa [← mem_orthogonalGroup_iff']
  have hQT : Qᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
    simpa only [mem_orthogonalGroup_iff, transpose_transpose] using
      hinverse
  let T : Config N →L[ℝ] Config N := applyOrthCLM Qᵀ
  have hback : T (applyOrth Q r) = r := by
    funext j
    change Qᵀ *ᵥ (Q *ᵥ r j) = r j
    rw [mulVec_mulVec, hinverse, one_mulVec]
  have hcomp : V ∘ T = V := funext (inv Qᵀ hQT)
  have hd : HasFDerivAt V (fderiv ℝ V r) (T (applyOrth Q r)) := by
    rw [hback]
    exact hV.hasFDerivAt
  have hder := hd.comp (applyOrth Q r) T.hasFDerivAt
  rw [hcomp] at hder
  exact hder.fderiv

theorem force_orthogonal_equivariant (inv : IsO3Invariant V) (hV : DifferentiableAt ℝ V r)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) (i : N) :
    force V (applyOrth Q r) i = Q *ᵥ force V r i := by
  unfold force
  rw [mulVec_neg]
  apply congrArg Neg.neg
  funext k
  change fderiv ℝ V (applyOrth Q r) (Pi.single i (Pi.single k 1)) = _
  rw [fderiv_applyOrth inv hV hQ, ContinuousLinearMap.comp_apply, fderiv_eq_sum_dotProduct hV]
  simp only [applyOrthCLM_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mulVec_single_one]
    exact dotProduct_comm _ _
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem derivative_on_constant_orbit {p : ℝ → Config N} {v : Config N}
    (hV : DifferentiableAt ℝ V r) (hp : HasDerivAt p v 0) (p0 : p 0 = r)
    (inv : ∀ t, V (p t) = V r) : ∑ i, grad V r i ⬝ᵥ v i = 0 := by
  rw [← fderiv_eq_sum_dotProduct hV]
  have hd := hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp p0.symm
  rw [show V ∘ p = fun _ => V r from funext inv] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem sum_force_eq_zero (inv : IsTranslationInvariant V) (hV : DifferentiableAt ℝ V r) :
    ∑ i, force V r i = 0 := by
  funext k
  let e : Fin 3 → ℝ := Pi.single k 1
  have hp : HasDerivAt (fun t : ℝ => translate (t • e) r) (fun _ => e) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [translate] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (r i))
  have hz := derivative_on_constant_orbit hV hp (by funext j; simp [translate])
    (fun t => inv (t • e) r)
  simpa [force, Finset.sum_apply, e] using congrArg Neg.neg hz

/-- Right-handed rotations about the three coordinate axes. -/
def rotAxis (k : Fin 3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := Real.cos t
  let s := Real.sin t
  ![!![1, 0, 0; 0, c, -s; 0, s, c],
    !![c, 0, s; 0, 1, 0; -s, 0, c],
    !![c, -s, 0; s, c, 0; 0, 0, 1]] k

private theorem rotAxis_mem (k : Fin 3) (t : ℝ) :
    rotAxis k t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [rotAxis, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · fin_cases k <;> simp [rotAxis, det_fin_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

private theorem rotAxis_zero (k : Fin 3) : rotAxis k 0 = 1 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [rotAxis]

omit [Fintype N] [DecidableEq N] in
private theorem rotAxis_deriv (k : Fin 3) (r : Config N) :
    HasDerivAt (fun t => applyOrth (rotAxis k t) r)
      (fun i => crossProduct (Pi.single k 1) (r i)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hc (x : ℝ) : HasDerivAt (fun t => Real.cos t * x) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).mul_const x
  have hs (x : ℝ) : HasDerivAt (fun t => Real.sin t * x) x 0 := by
    simpa using (Real.hasDerivAt_sin 0).mul_const x
  fin_cases k <;> fin_cases j <;>
    simp [applyOrth, rotAxis, mulVec, dotProduct, cross_apply, Fin.sum_univ_three] <;>
    first
    | exact hasDerivAt_const _ _
    | simpa [Pi.add_def, Pi.neg_def] using (hc _).add (hs _).neg
    | simpa [Pi.add_def, Pi.neg_def] using (hs _).add (hc _)
    | simpa [Pi.add_def, Pi.neg_def] using (hc _).add (hs _)
    | simpa [Pi.add_def, Pi.neg_def] using (hs _).neg.add (hc _)

theorem sum_torque_eq_zero_of_SO3 (inv : IsSO3Invariant V) (hV : DifferentiableAt ℝ V r) :
    ∑ i, crossProduct (r i) (force V r i) = 0 := by
  funext k
  have hz := derivative_on_constant_orbit hV (rotAxis_deriv k r)
    (by funext i; simp [rotAxis_zero, applyOrth]) (fun t => inv _ (rotAxis_mem k t) r)
  simp_rw [triple_product_permutation (grad V r _) (Pi.single k 1), single_one_dotProduct] at hz
  simp only [force, map_neg, Finset.sum_apply, Pi.neg_apply, Finset.sum_neg_distrib,
    Pi.zero_apply, hz, neg_zero]

theorem sum_torque_eq_zero_of_O3 (inv : IsO3Invariant V) (hV : DifferentiableAt ℝ V r) :
    ∑ i, crossProduct (r i) (force V r i) = 0 :=
  sum_torque_eq_zero_of_SO3 (fun Q hQ => inv Q (mem_specialOrthogonalGroup_iff.mp hQ).1) hV

def harmonicPairPotential (r : Config (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((r 0 - r 1) ⬝ᵥ (r 0 - r 1))

theorem harmonicPairPotential_witness :
    Differentiable ℝ harmonicPairPotential ∧ IsTranslationInvariant harmonicPairPotential ∧
    IsO3Invariant harmonicPairPotential ∧
    force harmonicPairPotential ![0, Pi.single 0 1] 0 ≠ 0 := by
  have hd : Differentiable ℝ harmonicPairPotential := by
    unfold harmonicPairPotential dotProduct
    simp only [Pi.sub_apply]
    fun_prop
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro a r
    simp [harmonicPairPotential, translate]
  · intro Q hQ r
    have hinverse : Qᵀ * Q = 1 := by rwa [← mem_orthogonalGroup_iff']
    simp only [harmonicPairPotential, applyOrth, ← mulVec_sub]
    congr 1
    let d := r 0 - r 1
    change (Q *ᵥ d) ⬝ᵥ (Q *ᵥ d) = d ⬝ᵥ d
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      hinverse, one_mulVec]
  · let e : Fin 3 → ℝ := Pi.single 0 1
    let p (t : ℝ) : Config (Fin 2) := ![t • e, e]
    have hp : HasDerivAt p (Pi.single 0 e) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [p] using (hasDerivAt_id' (0 : ℝ)).smul_const e
      · simpa [p] using (hasDerivAt_const (0 : ℝ) e)
    have p0 : p 0 = ![0, e] := by simp [p]
    have energy : harmonicPairPotential ∘ p = fun t => (1 / 2 : ℝ) * ((t - 1) * (t - 1)) := by
      funext t
      simp [harmonicPairPotential, p, e, Function.comp_apply, dotProduct,
        Fin.sum_univ_three, Pi.single_apply]
    have horbit := (hd ![0, e]).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp p0.symm
    rw [energy] at horbit
    have ht := (hasDerivAt_id' (0 : ℝ)).sub_const 1
    have he := horbit.unique ((ht.mul ht).const_mul (1 / 2 : ℝ))
    intro h
    have hz := congrFun h 0
    change -(fderiv ℝ harmonicPairPotential ![0, e] (Pi.single 0 e)) = 0 at hz
    norm_num at he
    linarith

end ChemPaperLib.ComputationalChemistry.Equivariance
