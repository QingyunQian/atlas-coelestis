import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChemPaperLib.ComputationalChemistry.MolecularDynamics

noncomputable section

open Matrix
open scoped Matrix

abbrev Phase (ι : Type*) := (ι → ℝ) × (ι → ℝ)

def phaseEquiv (ι : Type*) : Phase ι ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow ι ι ℝ ℝ).symm

variable {ι : Type*}

structure MassAssumptions (m : ι → ℝ) : Prop where
  pos : ∀ i, 0 < m i

def kickStep (F : (ι → ℝ) → (ι → ℝ)) (τ : ℝ) (z : Phase ι) : Phase ι :=
  (z.1, z.2 + τ • F z.1)

def driftStep (m : ι → ℝ) (τ : ℝ) (z : Phase ι) : Phase ι :=
  (z.1 + τ • (fun i => z.2 i / m i), z.2)

def verletStep (m : ι → ℝ) (F : (ι → ℝ) → (ι → ℝ)) (h : ℝ) : Phase ι → Phase ι :=
  kickStep F (h / 2) ∘ driftStep m h ∘ kickStep F (h / 2)

def momFlip (z : Phase ι) : Phase ι := (z.1, -z.2)

variable (m : ι → ℝ) (F : (ι → ℝ) → (ι → ℝ)) (h : ℝ)

theorem verletStep_eq_explicit (q p : ι → ℝ) (i : ι) :
    let q' := (driftStep m h (kickStep F (h / 2) (q, p))).1
    (verletStep m F h (q, p)).1 i =
        q i + h * (p i / m i) + (h ^ 2 / 2) * (F q i / m i) ∧
      (verletStep m F h (q, p)).2 i = p i + (h / 2) * (F q i + F q' i) := by
  dsimp [verletStep, kickStep, driftStep]
  constructor <;> ring

private theorem kick_cancel (τ : ℝ) (z : Phase ι) :
    kickStep F (-τ) (kickStep F τ z) = z := by
  simp [kickStep]

private theorem drift_cancel (τ : ℝ) (z : Phase ι) :
    driftStep m (-τ) (driftStep m τ z) = z := by
  simp [driftStep]

theorem verletStep_reversible (z : Phase ι) :
    verletStep m F (-h) (verletStep m F h z) = z := by
  simp only [verletStep, Function.comp_apply, neg_div, kick_cancel, drift_cancel]

private theorem flip_kick (τ : ℝ) (z : Phase ι) :
    momFlip (kickStep F τ z) = kickStep F (-τ) (momFlip z) := by
  simp [momFlip, kickStep, add_comm]

private theorem flip_drift (τ : ℝ) (z : Phase ι) :
    momFlip (driftStep m τ z) = driftStep m (-τ) (momFlip z) := by
  ext i <;> simp [momFlip, driftStep, neg_div]

theorem verletStep_momFlip_symm (z : Phase ι) :
    momFlip (verletStep m F h (momFlip (verletStep m F h z))) = z := by
  have conjugate (x : Phase ι) : momFlip (verletStep m F h (momFlip x)) =
      verletStep m F (-h) x := by
    simp only [verletStep, Function.comp_apply, neg_div, flip_kick, flip_drift]
    simp [momFlip]
  exact (conjugate _).trans (verletStep_reversible m F h z)

variable [Fintype ι] [DecidableEq ι]

def jacobianPhase (Φ : Phase ι → Phase ι) (z : Phase ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  LinearMap.toMatrix' ((phaseEquiv ι).conj (fderiv ℝ Φ z).toLinearMap)

def jacobianForce (F : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F q).toLinearMap

def potentialForce (V : (ι → ℝ) → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  -fderiv ℝ V q (Pi.single i 1)

def kickMat (τ : ℝ) (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 0 (τ • A) 1

def driftMat (m : ι → ℝ) (τ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 (τ • diagonal (fun i => (m i)⁻¹)) 0 1

private theorem jacobianPhase_comp {f g : Phase ι → Phase ι} {z : Phase ι}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    jacobianPhase (g ∘ f) z = jacobianPhase g (f z) * jacobianPhase f z := by
  unfold jacobianPhase
  rw [fderiv_comp z hg hf, ← LinearMap.toMatrix'_comp, ← LinearEquiv.conj_comp]
  rfl

omit [DecidableEq ι] in
private theorem kick_deriv (τ : ℝ) (z : Phase ι) (hq : DifferentiableAt ℝ F z.1) :
    HasFDerivAt (kickStep F τ)
      ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _) +
        τ • (fderiv ℝ F z.1).comp (ContinuousLinearMap.fst ℝ _ _))) z :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
    ((hq.hasFDerivAt.comp z hasFDerivAt_fst).const_smul τ))

private theorem kick_jacobian (τ : ℝ) (z : Phase ι) (hq : DifferentiableAt ℝ F z.1) :
    jacobianPhase (kickStep F τ) z = kickMat τ (jacobianForce F z.1) := by
  apply Matrix.toLin'.injective
  rw [jacobianPhase, (kick_deriv F τ z hq).fderiv, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply, kickMat, Matrix.fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
    jacobianForce, LinearMap.toMatrix'_mulVec]
  change Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr + τ • fderiv ℝ F z.1 (x ∘ Sum.inl)) = _
  rw [add_comm (x ∘ Sum.inr)]
  rfl

private def driftLinear (τ : ℝ) : Phase ι →L[ℝ] Phase ι :=
  let velocity : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => (m i)⁻¹ • ContinuousLinearMap.proj i
  ((ContinuousLinearMap.fst ℝ _ _) + τ • velocity.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

omit [Fintype ι] [DecidableEq ι] in
private theorem drift_as_linear (τ : ℝ) : driftStep m τ = ⇑(driftLinear m τ) := by
  funext z
  apply Prod.ext
  · funext i
    change _ + τ * (z.2 i / m i) = _ + τ * ((m i)⁻¹ * z.2 i)
    rw [div_eq_mul_inv, mul_comm (z.2 i)]
    rfl
  · rfl

private theorem drift_jacobian (τ : ℝ) (z : Phase ι) :
    jacobianPhase (driftStep m τ) z = driftMat m τ := by
  apply Matrix.toLin'.injective
  rw [jacobianPhase, drift_as_linear, (driftLinear m τ).fderiv, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply, driftMat, Matrix.fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec]
  funext i
  cases i with
  | inl i =>
    change _ + τ * ((m i)⁻¹ * _) = _ + τ * ((diagonal _ *ᵥ _) i)
    rw [Matrix.mulVec_diagonal]
    rfl
  | inr i => rfl

theorem jacobianPhase_verletStep (q p : ι → ℝ) (hq : DifferentiableAt ℝ F q)
    (hq' : DifferentiableAt ℝ F (driftStep m h (kickStep F (h / 2) (q, p))).1) :
    jacobianPhase (verletStep m F h) (q, p) =
      kickMat (h / 2) (jacobianForce F (driftStep m h (kickStep F (h / 2) (q, p))).1) *
        driftMat m h * kickMat (h / 2) (jacobianForce F q) := by
  have hk := (kick_deriv F (h / 2) (q, p) hq).differentiableAt
  have hd : Differentiable ℝ (driftStep m h) := by
    rw [drift_as_linear]
    exact (driftLinear m h).differentiable
  have hk' := (kick_deriv F (h / 2) _ hq').differentiableAt
  have hdk : DifferentiableAt ℝ (driftStep m h ∘ kickStep F (h / 2)) (q, p) :=
    (hd _).comp (q, p) hk
  rw [verletStep, jacobianPhase_comp (f := driftStep m h ∘ kickStep F (h / 2)) hk' hdk,
    jacobianPhase_comp (f := kickStep F (h / 2)) (hd _) hk, Function.comp_apply,
    kick_jacobian F (h / 2) _ hq', kick_jacobian F (h / 2) (q, p) hq,
    drift_jacobian, Matrix.mul_assoc]

theorem verletStep_det_eq_one (q p : ι → ℝ) (hq : DifferentiableAt ℝ F q)
    (hq' : DifferentiableAt ℝ F (driftStep m h (kickStep F (h / 2) (q, p))).1) :
    (jacobianPhase (verletStep m F h) (q, p)).det = 1 := by
  rw [jacobianPhase_verletStep m F h q p hq hq']
  simp [kickMat, driftMat]

private theorem kick_symplectic (τ : ℝ) (A : Matrix ι ι ℝ) (hA : Aᵀ = A) :
    kickMat τ A ∈ Matrix.symplecticGroup ι ℝ := by
  rw [SymplecticGroup.mem_iff']
  simp [kickMat, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hA]

private theorem drift_symplectic (τ : ℝ) :
    driftMat m τ ∈ Matrix.symplecticGroup ι ℝ := by
  rw [SymplecticGroup.mem_iff']
  simp [driftMat, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

theorem verletStep_symplectic (q p : ι → ℝ) (hq : DifferentiableAt ℝ F q)
    (hq' : DifferentiableAt ℝ F (driftStep m h (kickStep F (h / 2) (q, p))).1)
    (hs : (jacobianForce F q)ᵀ = jacobianForce F q)
    (hs' : (jacobianForce F (driftStep m h (kickStep F (h / 2) (q, p))).1)ᵀ =
      jacobianForce F (driftStep m h (kickStep F (h / 2) (q, p))).1) :
    jacobianPhase (verletStep m F h) (q, p) ∈ Matrix.symplecticGroup ι ℝ := by
  rw [jacobianPhase_verletStep m F h q p hq hq']
  exact mul_mem (mul_mem (kick_symplectic _ _ hs') (drift_symplectic m h)) (kick_symplectic _ _ hs)

theorem verletStep_preserves_J (q p : ι → ℝ) (hq : DifferentiableAt ℝ F q)
    (hq' : DifferentiableAt ℝ F (driftStep m h (kickStep F (h / 2) (q, p))).1)
    (hs : (jacobianForce F q)ᵀ = jacobianForce F q)
    (hs' : (jacobianForce F (driftStep m h (kickStep F (h / 2) (q, p))).1)ᵀ =
      jacobianForce F (driftStep m h (kickStep F (h / 2) (q, p))).1) :
    let M := jacobianPhase (verletStep m F h) (q, p)
    Mᵀ * Matrix.J ι ℝ * M = Matrix.J ι ℝ :=
  SymplecticGroup.mem_iff'.mp (verletStep_symplectic m F h q p hq hq' hs hs')

theorem verletStep_symplectic_of_potential (V : (ι → ℝ) → ℝ) (hV : ContDiff ℝ 2 V)
    (hF : F = potentialForce V) (q p : ι → ℝ) :
    jacobianPhase (verletStep m F h) (q, p) ∈ Matrix.symplecticGroup ι ℝ := by
  subst F
  have hd : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let eval (i : ι) := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : ι → ℝ)
  have hf (x : ι → ℝ) : HasFDerivAt (potentialForce V)
      (ContinuousLinearMap.pi fun i => -((eval i).comp (fderiv ℝ (fderiv ℝ V) x))) x :=
    hasFDerivAt_pi.mpr fun i => ((eval i).hasFDerivAt.comp x (hd x).hasFDerivAt).neg
  have hs (x : ι → ℝ) : (jacobianForce (potentialForce V) x)ᵀ =
      jacobianForce (potentialForce V) x := by
    ext i j
    simp only [jacobianForce, Matrix.transpose_apply, LinearMap.toMatrix'_apply, (hf x).fderiv]
    exact congrArg Neg.neg (hV.contDiffAt.isSymmSndFDerivAt (by simp) _ _)
  exact verletStep_symplectic m _ h q p (hf _).differentiableAt (hf _).differentiableAt (hs _) (hs _)

/-- Velocity Verlet for the scalar force `q ↦ -k * q`. -/
def harmonicVerletStep (m k h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let pHalf := z.2 + (h / 2) * (-k * z.1)
  let qNext := z.1 + h * (pHalf / m)
  (qNext, pHalf + (h / 2) * (-k * qNext))

theorem harmonicVerletStep_eq_verletStep (m k h q p : ℝ) :
    let z := verletStep (fun _ : Unit => m) (fun x _ => -k * x ()) h
      (fun _ => q, fun _ => p)
    harmonicVerletStep m k h (q, p) = (z.1 (), z.2 ()) := rfl

def harmonicEnergy (m k q p : ℝ) : ℝ :=
  p ^ 2 / (2 * m) + (1 / 2) * k * q ^ 2

def harmonicShadowEnergy (m k h q p : ℝ) : ℝ :=
  p ^ 2 / (2 * m) + (1 / 2) * k * (1 - k * h ^ 2 / (4 * m)) * q ^ 2

theorem harmonicShadowEnergy_step (m k h : ℝ) (hm : 0 < m) (z : ℝ × ℝ) :
    let z' := harmonicVerletStep m k h z
    harmonicShadowEnergy m k h z'.1 z'.2 = harmonicShadowEnergy m k h z.1 z.2 := by
  dsimp [harmonicVerletStep, harmonicShadowEnergy]
  field_simp [hm.ne']
  ring

theorem harmonicShadowEnergy_conserved (m k h : ℝ) (hm : 0 < m) (z : ℝ × ℝ) (n : ℕ) :
    let zn := (harmonicVerletStep m k h)^[n] z
    harmonicShadowEnergy m k h zn.1 zn.2 = harmonicShadowEnergy m k h z.1 z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      (harmonicShadowEnergy_step m k h hm ((harmonicVerletStep m k h)^[n] z)).trans ih

theorem harmonicShadowEnergy_pos_def (m k h q p : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hstable : h ^ 2 * k < 4 * m) :
    0 ≤ harmonicShadowEnergy m k h q p ∧
      (harmonicShadowEnergy m k h q p = 0 ↔ q = 0 ∧ p = 0) := by
  have hweight : 0 < (1 / 2 : ℝ) * k * (1 - k * h ^ 2 / (4 * m)) := by
    have : k * h ^ 2 / (4 * m) < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith [mul_comm k (h ^ 2)]
    exact mul_pos (by positivity) (sub_pos.mpr this)
  unfold harmonicShadowEnergy
  have hkin : 0 ≤ p ^ 2 / (2 * m) := by positivity
  have hpot := mul_nonneg hweight.le (sq_nonneg q)
  refine ⟨add_nonneg hkin hpot, ?_⟩
  rw [add_eq_zero_iff_of_nonneg hkin hpot]
  rw [mul_eq_zero, or_iff_right hweight.ne']
  simp [hm.ne', and_comm]

/-- The physical energy excess over the shadow energy lies between zero and a fixed
multiple of the shadow energy throughout the strict stability region. -/
private theorem harmonicEnergy_excess (m k h q p : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hstable : h ^ 2 * k < 4 * m) :
    let excess := harmonicEnergy m k q p - harmonicShadowEnergy m k h q p
    0 ≤ excess ∧ excess ≤ (k * h ^ 2 / (4 * m - k * h ^ 2)) * harmonicShadowEnergy m k h q p := by
  have hden : 0 < 4 * m - k * h ^ 2 := sub_pos.mpr (mul_comm k (h ^ 2) ▸ hstable)
  let r := k * h ^ 2 / (4 * m - k * h ^ 2)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hk.le (sq_nonneg h)) hden.le
  dsimp only
  constructor
  · have hid : harmonicEnergy m k q p - harmonicShadowEnergy m k h q p =
        k ^ 2 * h ^ 2 * q ^ 2 / (8 * m) := by
      unfold harmonicEnergy harmonicShadowEnergy
      field_simp [hm.ne']
      ring
    rw [hid]
    positivity
  · have hid : r * harmonicShadowEnergy m k h q p -
        (harmonicEnergy m k q p - harmonicShadowEnergy m k h q p) = r * (p ^ 2 / (2 * m)) := by
      unfold r harmonicEnergy harmonicShadowEnergy
      field_simp [hm.ne', hden.ne']
      ring
    exact sub_nonneg.mp (hid.symm ▸ mul_nonneg hr (by positivity))

theorem harmonicEnergy_error_bound_all_time (m k h : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hstable : h ^ 2 * k < 4 * m) (z : ℝ × ℝ) (n : ℕ) :
    let zn := (harmonicVerletStep m k h)^[n] z
    |harmonicEnergy m k zn.1 zn.2 - harmonicEnergy m k z.1 z.2| ≤
      (k * h ^ 2 / (4 * m - k * h ^ 2)) * harmonicShadowEnergy m k h z.1 z.2 := by
  let zn := (harmonicVerletStep m k h)^[n] z
  have hn := harmonicEnergy_excess m k h zn.1 zn.2 hm hk hstable
  have hzero := harmonicEnergy_excess m k h z.1 z.2 hm hk hstable
  have hcon : harmonicShadowEnergy m k h zn.1 zn.2 = harmonicShadowEnergy m k h z.1 z.2 :=
    harmonicShadowEnergy_conserved m k h hm z n
  dsimp only at hn hzero ⊢
  rw [hcon] at hn
  change |harmonicEnergy m k zn.1 zn.2 - harmonicEnergy m k z.1 z.2| ≤ _
  exact abs_le.mpr ⟨by linarith [hn.1, hzero.2], by linarith [hn.2, hzero.1]⟩

end

end ChemPaperLib.ComputationalChemistry.MolecularDynamics
