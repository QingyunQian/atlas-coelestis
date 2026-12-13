import Conjectures.PhaseEqThermo.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Sigmoid

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PhaseEqThermo
open scoped BigOperators
noncomputable section

structure RegParams where
  ω12 : ℝ
  ω23 : ℝ
  ω31 : ℝ

def RegParams.sym (ω : ℝ) : RegParams := ⟨ω, ω, ω⟩
def RegParams.iso (α β : ℝ) : RegParams := ⟨α, β, α⟩

private abbrev Comp := Fin 3 → ℝ

def regPairEnergy (p : RegParams) (x : Fin 3 → ℝ) : ℝ :=
  p.ω12 * x 0 * x 1 + p.ω23 * x 1 * x 2 + p.ω31 * x 2 * x 0

def regSolGmix (p : RegParams) (x : Fin 3 → ℝ) : ℝ :=
  let S := ∑ i, x i
  (∑ i, x i * Real.log (x i / S)) + regPairEnergy p x / S

private def pairGrad (p : RegParams) (x : Comp) : Comp :=
  ![p.ω12*x 1 + p.ω31*x 2, p.ω12*x 0 + p.ω23*x 2, p.ω23*x 1 + p.ω31*x 0]

def regSolChemPot (p : RegParams) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let S := ∑ j, x j
  Real.log (x i / S) + pairGrad p x i / S - regPairEnergy p x / S^2

variable {x v : Fin 3 → ℝ} (p : RegParams)

private theorem total_pos (hx : x ∈ PosOrthant 3) : 0 < ∑ i, x i :=
  Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

theorem regSolGmix_simplex (hx : x ∈ OpenSimplex 3) :
    regSolGmix p x = ∑ i, x i * Real.log (x i) + p.ω12*x 0*x 1 +
      p.ω23*x 1*x 2 + p.ω31*x 2*x 0 := by
  simp [regSolGmix, regPairEnergy, hx.2]; ring

theorem regSolGmix_homogeneous (hx : x ∈ PosOrthant 3) {c : ℝ} (hc : 0 < c) :
    regSolGmix p (c • x) = c * regSolGmix p x := by
  simp only [regSolGmix, regPairEnergy, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp only [mul_div_mul_left _ _ hc.ne', mul_assoc, ← Finset.mul_sum]
  field_simp [(total_pos hx).ne', hc.ne']

theorem regSol_euler (hx : x ∈ PosOrthant 3) :
    ∑ i, x i * regSolChemPot p x i = regSolGmix p x := by
  have h := (total_pos hx).ne'
  simp only [Fin.sum_univ_three] at h
  simp [regSolChemPot, regSolGmix, regPairEnergy, pairGrad, Fin.sum_univ_three]
  field_simp [h]; ring

theorem regSol_hasFDerivAt (hx : x ∈ PosOrthant 3) :
    HasFDerivAt (regSolGmix p) (∑ i, regSolChemPot p x i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) x := by
  let P (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have d i : HasFDerivAt (fun w : Comp => w i) (P i) x := hasFDerivAt_apply i x
  have dS := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)
  have hS := (total_pos hx).ne'
  have dI i := (d i).mul (((d i).log (hx i).ne').sub (dS.log hS))
  have dQ := (((d 0).const_mul p.ω12).mul (d 1)).add
    ((((d 1).const_mul p.ω23).mul (d 2)))
  have dE := (dQ.add (((d 2).const_mul p.ω31).mul (d 0))).mul ((hasDerivAt_inv hS).comp_hasFDerivAt x dS)
  have H := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => dI i)).add dE
  apply (H.congr_of_eventuallyEq (f₁ := regSolGmix p) ?_).congr_fderiv
  · ext w
    have hs' := hS
    simp only [Fin.sum_univ_three] at hs'
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.add_apply, Pi.mul_apply, P, ContinuousLinearMap.proj_apply,
      regSolChemPot, regPairEnergy, pairGrad, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp [Function.comp_apply, Fin.sum_univ_three, Real.log_div (hx 0).ne' hs',
      Real.log_div (hx 1).ne' hs', Real.log_div (hx 2).ne' hs']
    field_simp [hs', (hx 0).ne', (hx 1).ne', (hx 2).ne']; ring
  · have hp : ∀ᶠ w in nhds x, ∀ i, w i ≠ 0 :=
      Filter.eventually_all.mpr fun i => (d i).continuousAt.eventually_ne (hx i).ne'
    filter_upwards [hp, dS.continuousAt.eventually_ne hS] with w hw hs
    simp only [regSolGmix, regPairEnergy, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    simp_rw [Real.log_div (hw _) hs]; rfl

def regHess11 (p : RegParams) (x : Fin 3 → ℝ) : ℝ := 1/x 0 + 1/x 2 - 2*p.ω31
def regHess22 (p : RegParams) (x : Fin 3 → ℝ) : ℝ := 1/x 1 + 1/x 2 - 2*p.ω23
def regHess12 (p : RegParams) (x : Fin 3 → ℝ) : ℝ := 1/x 2 + p.ω12 - p.ω23 - p.ω31
def regHessDet (p : RegParams) (x : Fin 3 → ℝ) : ℝ :=
  regHess11 p x * regHess22 p x - (regHess12 p x)^2

def regDelta (p : RegParams) : ℝ :=
  p.ω12^2 + p.ω23^2 + p.ω31^2 - 2*(p.ω12*p.ω23 + p.ω23*p.ω31 + p.ω31*p.ω12)

def regSpinodalPoly (p : RegParams) (x : Fin 3 → ℝ) : ℝ :=
  1 - 2*regPairEnergy p x - regDelta p * x 0 * x 1 * x 2

theorem regHessDet_spinodal (hx : x ∈ OpenSimplex 3) :
    regHessDet p x * (x 0 * x 1 * x 2) = regSpinodalPoly p x := by
  have hs := hx.2
  rw [Fin.sum_univ_three] at hs
  unfold regHessDet regHess11 regHess22 regHess12 regSpinodalPoly regPairEnergy regDelta
  field_simp [(hx.1 0).ne', (hx.1 1).ne', (hx.1 2).ne']
  linear_combination (norm := ring_nf) (x 2) * hs

def regSecondDeriv (p : RegParams) (x v : Fin 3 → ℝ) : ℝ :=
  ∑ i, (v i)^2/x i + 2*regPairEnergy p v

private def line (x v : Comp) (t : ℝ) : Comp := fun i => x i+t*v i

private theorem dline (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => line x v s i) (v i) t := by
  simpa [line] using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)

private theorem line_total (hs : ∑ i, x i = 1) (hv : ∑ i, v i = 0) (t : ℝ) :
    ∑ i, line x v t i = 1 := by
  simp [line, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hv]

private def lineSlope (p : RegParams) (x v : Comp) (t : ℝ) : ℝ :=
  (∑ i, v i * (Real.log (line x v t i) + 1)) +
    p.ω12*(v 0*line x v t 1 + line x v t 0*v 1) +
    p.ω23*(v 1*line x v t 2 + line x v t 1*v 2) +
    p.ω31*(v 2*line x v t 0 + line x v t 2*v 0)

private theorem dGline (hs : ∑ i, x i = 1) (hv : ∑ i, v i = 0) {t : ℝ}
    (ht : ∀ i, 0 < line x v t i) :
    HasDerivAt (fun s => regSolGmix p (line x v s)) (lineSlope p x v t) t := by
  have di i := (Real.hasDerivAt_mul_log (ht i).ne').comp t (dline (x := x) (v := v) t i)
  have dp i j (c : ℝ) := ((dline (x := x) (v := v) t i).mul (dline (x := x) (v := v) t j)).const_mul c
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => di i).add
    (dp 0 1 p.ω12)).add (dp 1 2 p.ω23)).add (dp 2 0 p.ω31)
  convert h using 1
  · ext s
    simp [regSolGmix, regPairEnergy, line_total hs hv]; ring
  · simp [lineSlope, mul_comm]

private theorem dSlope (t : ℝ) (ht : ∀ i, 0 < line x v t i) :
    HasDerivAt (lineSlope p x v) (regSecondDeriv p (line x v t) v) t := by
  have di i := (((dline (x := x) (v := v) t i).log (ht i).ne').add_const 1).const_mul (v i)
  have dp i j (c : ℝ) := (((dline (x := x) (v := v) t j).const_mul (v i)).add
    ((dline (x := x) (v := v) t i).mul_const (v j))).const_mul c
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => di i).add
    (dp 0 1 p.ω12)).add (dp 1 2 p.ω23)).add (dp 2 0 p.ω31)
  convert h using 1 <;> try rfl
  simp only [regSecondDeriv, regPairEnergy, Fin.sum_univ_three]; ring

private theorem line_curvature (hs : ∑ i, x i = 1) (hv : ∑ i, v i = 0) {t : ℝ}
    (ht : ∀ i, 0 < line x v t i) :
    HasDerivAt (deriv (fun s => regSolGmix p (line x v s))) (regSecondDeriv p (line x v t) v) t := by
  apply (dSlope p t ht).congr_of_eventuallyEq
  have hp : ∀ᶠ s in nhds t, ∀ i, 0 < line x v s i :=
    Filter.eventually_all.mpr fun i => (dline (x := x) (v := v) t i).continuousAt (lt_mem_nhds (ht i))
  exact hp.mono fun s h => (dGline p hs hv h).deriv

theorem regSol_directional_second (hx : x ∈ OpenSimplex 3) (hv : ∑ i, v i = 0) :
    HasDerivAt (deriv (fun t : ℝ => regSolGmix p (x + t • v))) (regSecondDeriv p x v) 0 := by
  change HasDerivAt (deriv (fun s => regSolGmix p (line x v s))) _ 0
  have he : line x v 0 = x := by funext i; simp [line]
  simpa only [he] using line_curvature p hx.2 hv (t := 0) (by simpa [line] using hx.1)

theorem regSecondDeriv_reduced (hv : ∑ i, v i = 0) :
    regSecondDeriv p x v = regHess11 p x * (v 0)^2 + 2*regHess12 p x * v 0 * v 1 +
      regHess22 p x * (v 1)^2 := by
  rw [Fin.sum_univ_three] at hv
  simp only [regSecondDeriv, regPairEnergy, regHess11, regHess12, regHess22,
    Fin.sum_univ_three, show v 2 = -(v 0 + v 1) by linarith, div_eq_mul_inv]; ring

theorem regHess_posDef_iff :
    (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < regHess11 p x*a^2 + 2*regHess12 p x*a*b + regHess22 p x*b^2) ↔
    ∀ v : Fin 3 → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < regSecondDeriv p x v := by
  constructor
  · intro h w hs hn
    rw [regSecondDeriv_reduced p hs]
    apply h
    by_contra! he
    apply hn
    have ht := hs
    simp [Fin.sum_univ_three, he] at ht
    funext i; fin_cases i <;> simp [he, ht]
  · intro h a b hab
    let w : Comp := ![a,b,-(a+b)]
    have hs : ∑ i, w i = 0 := by simp [w, Fin.sum_univ_three]
    have hn : w ≠ 0 := by
      intro he
      rcases hab with ha | hb
      · exact ha (congrFun he 0)
      · exact hb (congrFun he 1)
    have hh := h w hs hn
    rw [regSecondDeriv_reduced p hs] at hh
    exact hh

def regQuadFace (a b c t : ℝ) : ℝ := 2 - a*t - b*(1-t) + c*t*(1-t)

/-! ## Global curvature on the composition simplex -/

private def ray (k : Fin 3) (t : ℝ) : Comp :=
  ![![-1,t,1-t], ![t,-1,1-t], ![1-t,t,-1]] k

private def face (p : RegParams) (k : Fin 3) (t : ℝ) : ℝ :=
  ![regQuadFace p.ω12 p.ω31 p.ω23 t, regQuadFace p.ω12 p.ω23 p.ω31 t,
    regQuadFace p.ω23 p.ω31 p.ω12 t] k

private theorem ray_pair (k : Fin 3) (t : ℝ) :
    4 + 2*regPairEnergy p (ray k t) = 2*face p k t := by
  fin_cases k <;> simp [face, regQuadFace, ray, regPairEnergy] <;> ring

private theorem ray_abs (k : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∑ i, |ray k t i| = 2 := by
  fin_cases k <;> simp [Fin.sum_univ_three, ray, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] <;> ring

private theorem normalize_pair {a b : ℝ} (h : 0 ≤ a*b) (hn : a+b ≠ 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, a = (a+b)*t ∧ b = (a+b)*(1-t) := by
  have ht : (a/(a+b)) ∈ Set.Icc (0:ℝ) 1 := by
    rcases mul_nonneg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hn)
      exact ⟨div_nonneg ha hp.le, (div_le_one hp).mpr (by linarith)⟩
    · have hp : a+b < 0 := lt_of_le_of_ne (add_nonpos ha hb) hn
      exact ⟨(div_nonneg_iff.mpr (Or.inr ⟨ha, hp.le⟩)), (div_le_one_of_neg hp).mpr (by linarith)⟩
  exact ⟨_, ht, by field_simp, by field_simp; ring⟩

private theorem tangent_ray (hs : ∑ i, v i = 0) (hn : v ≠ 0) :
    ∃ (k : Fin 3) (t c : ℝ), t ∈ Set.Icc (0:ℝ) 1 ∧ c ≠ 0 ∧ v = c • ray k t := by
  rw [Fin.sum_univ_three] at hs
  have nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h; apply hn; funext i; fin_cases i <;> simp [h]
  have aux {a b : ℝ} (h : 0 ≤ a*b) (h' : a+b=0) : a=0 ∧ b=0 := by
    have hb : b = -a := by linarith
    rw [hb] at h; constructor <;> nlinarith [sq_nonneg a]
  by_cases h : 0 ≤ v 1*v 2
  · have hc : v 1+v 2 ≠ 0 := by
      intro e; obtain ⟨a,b⟩ := aux h e; rcases nz with n|n|n <;> apply n <;> linarith
    obtain ⟨t,ht,ha,hb⟩ := normalize_pair h hc
    exact ⟨0,t,_,ht,hc,by funext i; fin_cases i <;> simp [ray] <;> linarith⟩
  by_cases h' : 0 ≤ v 0*v 2
  · have hc : v 0+v 2 ≠ 0 := by
      intro e; obtain ⟨a,b⟩ := aux h' e; simp [b] at h
    obtain ⟨t,ht,ha,hb⟩ := normalize_pair h' hc
    exact ⟨1,t,_,ht,hc,by funext i; fin_cases i <;> simp [ray] <;> linarith⟩
  have h'' : 0 ≤ v 1*v 0 := by
    rcases lt_or_ge (v 2) 0 with h2|h2
    · exact mul_nonneg (le_of_not_ge (fun e => h (mul_nonneg_of_nonpos_of_nonpos e h2.le)))
        (le_of_not_ge (fun e => h' (mul_nonneg_of_nonpos_of_nonpos e h2.le)))
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge (fun e => h (mul_nonneg e h2)))
        (le_of_not_ge (fun e => h' (mul_nonneg e h2)))
  have hc : v 1+v 0 ≠ 0 := by
    intro e; obtain ⟨a,b⟩ := aux h'' e; simp [a] at h
  obtain ⟨t,ht,ha,hb⟩ := normalize_pair h'' hc
  exact ⟨2,t,_,ht,hc,by funext i; fin_cases i <;> simp [ray] <;> linarith⟩

private theorem ray_curvature (hx : x ∈ OpenSimplex 3) (k : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    regSecondDeriv p x (ray k t) = 2*face p k t +
      ∑ i, (|ray k t i| - 2*x i)^2 / x i := by
  have hi i : (|ray k t i| - 2*x i)^2 / x i =
      (ray k t i)^2 / x i - 4*|ray k t i| + 4*x i := by
    field_simp [(hx.1 i).ne']; nlinarith [sq_abs (ray k t i)]
  simp only [regSecondDeriv, hi, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ray_abs k ht, hx.2]
  linarith [ray_pair p k t]

private theorem scaled_curvature (c : ℝ) :
    regSecondDeriv p x (c • v) = c^2 * regSecondDeriv p x v := by
  simp [regSecondDeriv, regPairEnergy, Fin.sum_univ_three]; ring

/-- Each face uses the singleton component of a tangent direction as its index. -/
def regFaceValues (p : RegParams) (t : ℝ) : Fin 3 → ℝ :=
  ![regQuadFace p.ω12 p.ω31 p.ω23 t, regQuadFace p.ω12 p.ω23 p.ω31 t,
    regQuadFace p.ω23 p.ω31 p.ω12 t]

theorem regGlobal_posDef_iff :
    (∀ z ∈ OpenSimplex 3, ∀ w : Fin 3 → ℝ, ∑ i, w i = 0 → w ≠ 0 →
      0 < regSecondDeriv p z w) ↔
    (∀ k t, t ∈ Set.Ioo (0:ℝ) 1 → 0 < regFaceValues p t k) ∧
      (∀ k, 0 ≤ regFaceValues p 0 k ∧ 0 ≤ regFaceValues p 1 k) := by
  change _ ↔ (∀ k t, t ∈ Set.Ioo (0:ℝ) 1 → 0 < face p k t) ∧
    (∀ k, 0 ≤ face p k 0 ∧ 0 ≤ face p k 1)
  constructor
  · intro h
    have hi k t (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < face p k t := by
      let z : Comp := fun i => |ray k t i|/2
      have hz : z ∈ OpenSimplex 3 := by
        refine ⟨?_, ?_⟩
        · intro i; fin_cases k <;> fin_cases i <;> simp [z, ray, abs_of_pos ht.1,
            abs_of_pos (sub_pos.mpr ht.2)] <;> linarith [ht.1, ht.2]
        · simp [z, ← Finset.sum_div, ray_abs _ ⟨ht.1.le,ht.2.le⟩]
      have hs : ∑ i, ray k t i = 0 := by
        fin_cases k <;> simp [Fin.sum_univ_three, ray]
        ring
      have hn : ray k t ≠ 0 := by
        intro e; have he := congrFun e k; fin_cases k <;> norm_num [ray] at he
      have hh := h z hz _ hs hn
      rw [ray_curvature p hz k ⟨ht.1.le, ht.2.le⟩] at hh
      simp [z, show ∀ u : ℝ, 2*(u/2)=u by intro u; ring] at hh; linarith
    refine ⟨hi, fun k => ?_⟩
    have hc : Continuous (face p k) := by fin_cases k <;> unfold face regQuadFace <;> dsimp <;> fun_prop
    have he : Set.Icc (0:ℝ) 1 ⊆ {t | 0 ≤ face p k t} := by
      rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
      exact closure_minimal (fun t ht => (hi k t ht).le) (isClosed_le continuous_const hc)
    exact ⟨he ⟨le_rfl,zero_le_one⟩, he ⟨zero_le_one,le_rfl⟩⟩
  · rintro ⟨hi,he⟩ z hz w hs hn
    obtain ⟨k,t,c,ht,hc,rfl⟩ := tangent_ray hs hn
    rw [scaled_curvature, ray_curvature p hz k ht]
    apply mul_pos (sq_pos_of_ne_zero hc)
    have hnn i : 0 ≤ (|ray k t i| - 2*z i)^2/z i := div_nonneg (sq_nonneg _) (hz.1 i).le
    by_cases hin : t ∈ Set.Ioo (0:ℝ) 1
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (hi k t hin)) (Finset.sum_nonneg fun i _ => hnn i)
    have hend : t = 0 ∨ t = 1 := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hin; rcases hin with h|h
      · exact Or.inl (le_antisymm h ht.1)
      · exact Or.inr (le_antisymm ht.2 h)
    have hface : 0 ≤ face p k t := hend.elim (fun e => e ▸ (he k).1) (fun e => e ▸ (he k).2)
    have hzv : ∃ i, ray k t i = 0 := by
      rcases hend with rfl|rfl <;> fin_cases k <;> norm_num [Fin.exists_fin_succ, ray]
    obtain ⟨i, hi0⟩ := hzv
    apply add_pos_of_nonneg_of_pos (by linarith)
    apply Finset.sum_pos' (fun j _ => hnn j)
    exact ⟨i, Finset.mem_univ _, by rw [hi0, abs_zero, zero_sub, neg_sq]; exact div_pos (sq_pos_of_pos (by linarith [hz.1 i])) (hz.1 i)⟩

/-- Endpoint values, the affine degeneracy, and the discriminant at an interior minimum. -/
def regFaceDiscriminant (a b c : ℝ) : Prop :=
  a ≤ 2 ∧ b ≤ 2 ∧ (c=0 → a<2 ∨ b<2) ∧
    (c<0 → (b-a+c)/(2*c) ∈ Set.Ioo (0:ℝ) 1 → (b-a+c)^2 < 4*(-c)*(2-b))

theorem regQuadFace_discriminant_iff (a b c : ℝ) :
    ((∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < regQuadFace a b c t) ∧
      0 ≤ regQuadFace a b c 0 ∧ 0 ≤ regQuadFace a b c 1) ↔ regFaceDiscriminant a b c := by
  let m := (b-a+c)/(2*c)
  have square (t : ℝ) :
      4*(-c)*regQuadFace a b c t = (2*c*t-(b-a+c))^2+4*(-c)*(2-b)-(b-a+c)^2 := by
    unfold regQuadFace; ring
  have hm (hc : c≠0) : 2*c*m = b-a+c := by dsimp [m]; field_simp
  constructor
  · rintro ⟨hi,h0,h1⟩
    simp [regQuadFace] at h0 h1
    refine ⟨by linarith,by linarith,?_,?_⟩
    · rintro rfl
      have hh := hi (1/2) (by constructor <;> norm_num)
      unfold regQuadFace at hh; by_contra! H; linarith [H.1,H.2]
    · intro hc ht
      have he := square m; rw [hm hc.ne,sub_self,zero_pow (by decide),zero_add] at he
      nlinarith [mul_pos (neg_pos.mpr hc) (hi m ht)]
  · rintro ⟨ha,hb,haff,hdisc⟩
    refine ⟨?_,by simp [regQuadFace]; linarith,by simp [regQuadFace]; linarith⟩
    intro t ht
    have ht1 := sub_pos.mpr ht.2
    have fa := mul_nonneg ht.1.le (sub_nonneg.mpr ha)
    have fb := mul_nonneg ht1.le (sub_nonneg.mpr hb)
    rcases lt_trichotomy c 0 with hc|rfl|hc
    · by_cases hmid : m ∈ Set.Ioo (0:ℝ) 1
      · have H := hdisc hc hmid
        have hh := square t
        by_contra! h; nlinarith [sq_nonneg (2*c*t-(b-a+c)),mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hc.le) h]
      · have H := hm hc.ne
        change ¬ (0<m ∧ m<1) at hmid
        push Not at hmid
        by_cases hl : m≤0
        · have hB : 0≤b-a+c := H ▸ mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
          unfold regQuadFace
          nlinarith [mul_nonneg ht.1.le hB,mul_pos (neg_pos.mpr hc) (sq_pos_of_pos ht.1)]
        · have hr := hmid (lt_of_not_ge hl)
          have hB : b-a+c ≤ 2*c := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hc.le (sub_nonneg.mpr hr)]
          unfold regQuadFace
          nlinarith [mul_nonneg ht1.le (sub_nonneg.mpr hB),mul_pos (neg_pos.mpr hc) (sq_pos_of_pos ht1)]
    · rcases haff rfl with h|h
      · unfold regQuadFace; nlinarith [mul_pos ht.1 (sub_pos.mpr h)]
      · unfold regQuadFace; nlinarith [mul_pos ht1 (sub_pos.mpr h)]
    · unfold regQuadFace; nlinarith [mul_pos (mul_pos hc ht.1) ht1]

theorem regGlobal_posDef_discriminant_iff :
    (∀ z ∈ OpenSimplex 3, ∀ w : Fin 3 → ℝ, ∑ i, w i = 0 → w ≠ 0 →
      0 < regSecondDeriv p z w) ↔
    regFaceDiscriminant p.ω12 p.ω31 p.ω23 ∧ regFaceDiscriminant p.ω12 p.ω23 p.ω31 ∧
    regFaceDiscriminant p.ω23 p.ω31 p.ω12 := by
  rw [regGlobal_posDef_iff]
  simp only [← regQuadFace_discriminant_iff]
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨⟨hi 0,he 0⟩,⟨hi 1,he 1⟩,⟨hi 2,he 2⟩⟩
  · rintro ⟨h0,h1,h2⟩
    constructor <;> intro k <;> fin_cases k
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h0.2
    · exact h1.2
    · exact h2.2

private theorem line_mix (a b s t : ℝ) (hab : a+b=1) :
    line x v (a*s+b*t) = a • line x v s + b • line x v t := by
  funext i
  simp [line]
  linear_combination (-(x i))*hab

private theorem line_mem_nhds (hs : ∑ i, x i = 1) (hv : ∑ i, v i = 0) {t : ℝ}
    (ht : line x v t ∈ OpenSimplex 3) : {s | line x v s ∈ OpenSimplex 3} ∈ nhds t := by
  have hp : ∀ᶠ s in nhds t, ∀ i, 0 < line x v s i :=
    Filter.eventually_all.mpr fun i => (dline (x := x) (v := v) t i).continuousAt (lt_mem_nhds (ht.1 i))
  exact hp.mono fun s h => ⟨h, line_total hs hv s⟩

theorem regConvex_curvature_nonneg (h : ConvexOn ℝ (OpenSimplex 3) (regSolGmix p))
    (hx : x ∈ OpenSimplex 3) (hv : ∑ i, v i = 0) : 0 ≤ regSecondDeriv p x v := by
  let D := {s | line x v s ∈ OpenSimplex 3}
  have H : ConvexOn ℝ D (fun s => regSolGmix p (line x v s)) := by
    constructor
    · intro s hs t ht a b ha hb hab
      change line x v (a*s+b*t) ∈ OpenSimplex 3
      rw [line_mix _ _ _ _ hab]
      exact (convex_openSimplex 3) hs ht ha hb hab
    · intro s hs t ht a b ha hb hab
      change regSolGmix p (line x v (a*s+b*t)) ≤ _
      rw [line_mix _ _ _ _ hab]; exact h.2 hs ht ha hb hab
  have hd := H.monotoneOn_deriv fun s (hs : line x v s ∈ OpenSimplex 3) =>
    (dGline p hx.2 hv hs.1).differentiableAt
  have h0 : line x v 0 = x := by funext i; simp [line]
  have hD : D ∈ nhds 0 := line_mem_nhds hx.2 hv (by rw [h0]; exact hx)
  have hn := hd.derivWithin_nonneg (x := (0:ℝ))
  rw [derivWithin_of_mem_nhds hD, (line_curvature p hx.2 hv (t := 0) (by rw [h0]; exact hx.1)).deriv,
    h0] at hn
  exact hn

/-- A monotone derivative is strictly increasing if its slope can vanish at only one point. -/
private theorem strictMono_slope {f g : ℝ → ℝ} {u : ℝ}
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ g t)
    (hz : ∀ t ∈ Set.Icc (0:ℝ) 1, g t = 0 → t = u) : StrictMonoOn f (Set.Icc 0 1) := by
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht => hn t (interior_subset ht))
  intro a ha b hb hab
  apply lt_of_le_of_ne (hm ha hb hab.le)
  intro he
  have flat t (ht : t ∈ Set.Ioo a b) : t=u := by
    have hI : Set.Ioo a b ⊆ Set.Icc (0:ℝ) 1 := fun w hw => ⟨ha.1.trans hw.1.le, hw.2.le.trans hb.2⟩
    have H : f =ᶠ[nhds t] fun _ => f a := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with w hw
      exact le_antisymm ((hm (hI hw) hb hw.2.le).trans he.ge) (hm ha (hI hw) hw.1.le)
    exact hz t (hI ht) ((hd t (hI ht)).unique ((hasDerivAt_const t (f a)).congr_of_eventuallyEq H))
  obtain ⟨r,har,hrb⟩ := exists_between hab
  obtain ⟨s,hrs,hsb⟩ := exists_between hrb
  exact hrs.ne ((flat r ⟨har,hrb⟩).trans (flat s ⟨har.trans hrs,hsb⟩).symm)

theorem regStrictConvex_of_faces_nonneg
    (hf : ∀ k t, t ∈ Set.Icc (0:ℝ) 1 → 0 ≤ regFaceValues p t k) :
    StrictConvexOn ℝ (OpenSimplex 3) (regSolGmix p) := by
  refine ⟨convex_openSimplex 3, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let v := y-x
  have hv : ∑ i, v i = 0 := by simp [v, Finset.sum_sub_distrib, hx.2, hy.2]
  have hn : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨k,r,c,hr,hc,hvrep⟩ := tangent_ray hv hn
  have hvk : v k = -c := by
    rw [hvrep]; fin_cases k <;> simp [ray]
  have h0 : line x v 0 = x := by funext i; simp [line]
  have h1 : line x v 1 = y := by funext i; simp [line,v]
  have hmix t : line x v t = (1-t) • x + t • y := by funext i; simp [line,v]; ring
  have hz t (ht : t ∈ Set.Icc (0:ℝ) 1) : line x v t ∈ OpenSimplex 3 := by
    rw [hmix]; exact (convex_openSimplex 3) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let f := fun t => regSolGmix p (line x v t)
  have hder t (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (deriv f) (regSecondDeriv p (line x v t) v) t := line_curvature p hx.2 hv (hz t ht).1
  have hface : 0 ≤ face p k r := hf k r hr
  have q t (ht : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ regSecondDeriv p (line x v t) v ∧
      (regSecondDeriv p (line x v t) v = 0 → t = (x k-1/2)/c) := by
    let z := line x v t
    have hzi := (hz t ht).1
    let d := fun i => (|ray k r i|-2*z i)^2/z i
    have hd i : 0 ≤ d i := div_nonneg (sq_nonneg _) (hzi i).le
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hd i)
    have H : regSecondDeriv p z v = c^2 * (2*face p k r + ∑ i, d i) := by
      calc
        _ = regSecondDeriv p z (c • ray k r) := congrArg _ hvrep
        _ = _ := by rw [scaled_curvature, ray_curvature p (hz t ht) k hr]
    change 0 ≤ regSecondDeriv p z v ∧ _
    rw [H]
    refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
    intro he
    have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hc)
    have dk := Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ k)
    have dk0 : d k = 0 := by linarith [hd k]
    have hdiff : |ray k r k|-2*z k = 0 := by
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp dk0).resolve_right (hzi k).ne')
    have hk : |ray k r k| = 1 := by fin_cases k <;> norm_num [ray]
    change |ray k r k| - 2*(x k+t*v k) = 0 at hdiff
    rw [hk,hvk] at hdiff
    apply (eq_div_iff hc).mpr; linarith
  have H : StrictConvexOn ℝ (Set.Icc (0:ℝ) 1) f :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc ..)
      (fun t ht => (dGline p hx.2 hv (hz t ht).1).continuousAt.continuousWithinAt)
      ((strictMono_slope hder (fun t ht => (q t ht).1) (fun t ht => (q t ht).2)).mono interior_subset)
  have hh := H.2 (x := (0:ℝ)) (y := 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
    zero_ne_one ha hb hab
  simpa only [f, smul_eq_mul, mul_zero, mul_one, zero_add, hmix, sub_zero, sub_self, one_smul, zero_smul, add_zero,
    show 1-b=a by linarith] using hh

theorem regNoPhaseSplit_of_faces_nonneg
    (hf : ∀ k t, t ∈ Set.Icc (0:ℝ) 1 → 0 ≤ regFaceValues p t k)
    {k : ℕ} {a : Fin k → ℝ} {phases : Fin k → Fin 3 → ℝ} {z : Fin 3 → ℝ} :
    ¬ IsPhaseSplit (regSolGmix p) k a phases z :=
  StrictConvexOn_no_phase_split (regStrictConvex_of_faces_nonneg p hf)

theorem regNoCommonTangent_of_faces_nonneg
    (hf : ∀ k t, t ∈ Set.Icc (0:ℝ) 1 → 0 ≤ regFaceValues p t k)
    (x y : Fin 3 → ℝ) : ¬ IsCommonTangentEquilibrium (regSolChemPot p) x y := by
  rintro ⟨hx,hy,hne,he,hsupport⟩
  let m : Comp := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hh : (0:ℝ)<1/2 := by norm_num
  have hab : (1/2:ℝ)+1/2=1 := by norm_num
  have hm : m ∈ OpenSimplex 3 := convex_openSimplex 3 hx hy hh.le hh.le hab
  have hlt := (regStrictConvex_of_faces_nonneg p hf).2 hx hy hne hh hh hab
  have htp := hsupport m hm
  simp only [tpdFromChemPot,mul_sub,Finset.sum_sub_distrib,regSol_euler p hm.1,sub_nonneg] at htp
  have hs : ∑ i, m i*regSolChemPot p x i = (1/2)*regSolGmix p x+(1/2)*regSolGmix p y := by
    simp only [m,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,← Finset.mul_sum,regSol_euler p hx.1]
    simp_rw [he]; rw [regSol_euler p hy.1]
  change regSolGmix p m < (1/2)*regSolGmix p x+(1/2)*regSolGmix p y at hlt
  linarith

theorem regIsland_spinodal :
    let q : RegParams := ⟨-4, 19/10, 19/10⟩
    let z : Fin 3 → ℝ := ![1/4,1/4,1/2]
    q.ω12 < 2 ∧ q.ω23 < 2 ∧ q.ω31 < 2 ∧ z ∈ OpenSimplex 3 ∧
      regSpinodalPoly q z = -9/10 ∧ regSpinodalPoly q z < 0 := by
  norm_num [regSpinodalPoly, regPairEnergy, regDelta, OpenSimplex, Fin.sum_univ_three, Fin.forall_fin_succ]

theorem regIsland_not_convex :
    ¬ ConvexOn ℝ (OpenSimplex 3) (regSolGmix ⟨-4,19/10,19/10⟩) := by
  intro h
  have H := regConvex_curvature_nonneg _ h regIsland_spinodal.2.2.2.1
    (v := ![1,1,-2]) (by norm_num [Fin.sum_univ_three])
  norm_num [regSecondDeriv, regPairEnergy, Fin.sum_univ_three] at H

theorem regSym_strictConvex {ω : ℝ} (hω : ω ≤ 2) :
    StrictConvexOn ℝ (OpenSimplex 3) (regSolGmix (RegParams.sym ω)) := by
  apply regStrictConvex_of_faces_nonneg
  intro k t ht
  have h1 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h2 : 0 ≤ 1-t*(1-t) := by nlinarith [sq_nonneg (t-1/2)]
  have h := mul_nonneg (sub_nonneg.mpr hω) h2
  fin_cases k <;> simp [regFaceValues,RegParams.sym,regQuadFace] <;> linarith

def IsThreePhaseEquilibrium (μ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x₁ x₂ x₃ : Fin 3 → ℝ) : Prop :=
  x₁ ∈ OpenSimplex 3 ∧ x₂ ∈ OpenSimplex 3 ∧ x₃ ∈ OpenSimplex 3 ∧
  x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₃ ≠ x₁ ∧
  (∀ i, μ x₁ i = μ x₂ i) ∧ (∀ i, μ x₁ i = μ x₃ i) ∧
  (∀ w ∈ OpenSimplex 3, 0 ≤ tpdFromChemPot μ w x₁)

def regCenter : Fin 3 → ℝ := ![1/3,1/3,1/3]
def regOrdered (k : Fin 3) (i : Fin 3) : ℝ := if i=k then 2/3 else 1/6

theorem regCenter_spinodal (ω : ℝ) :
    regSpinodalPoly (RegParams.sym ω) regCenter = (1-ω/3)^2 := by
  norm_num [regSpinodalPoly, regPairEnergy, regDelta, RegParams.sym, regCenter]; ring

theorem regCenter_curvature (ω : ℝ) (hv : ∑ i, v i = 0) :
    regSecondDeriv (RegParams.sym ω) regCenter v = (3-ω)*∑ i, (v i)^2 := by
  rw [Fin.sum_univ_three] at hv
  simp [regSecondDeriv, regPairEnergy, RegParams.sym, regCenter, Fin.sum_univ_three,
    show v 2 = -(v 0+v 1) by linarith]; ring

theorem regCenter_posDef_iff (ω : ℝ) :
    (∀ v : Fin 3 → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < regSecondDeriv (RegParams.sym ω) regCenter v) ↔ ω < 3 := by
  constructor
  · intro h
    let v : Comp := ![1,-1,0]
    have hs : ∑ i, v i=0 := by norm_num [v,Fin.sum_univ_three]
    have hn : v≠0 := fun e => one_ne_zero (congrFun e 0)
    have H := h v hs hn
    rw [regCenter_curvature ω hs] at H; norm_num [v,Fin.sum_univ_three] at H; linarith
  · intro h v hs hn
    rw [regCenter_curvature ω hs]
    apply mul_pos (sub_pos.mpr h)
    have hi : ∃ i, v i≠0 := by by_contra! e; exact hn (funext e)
    obtain ⟨i,hi⟩ := hi
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

theorem regFourPhase_contacts :
    let μ := regSolChemPot (RegParams.sym (4*Real.log 2))
    regCenter ∈ OpenSimplex 3 ∧ (∀ k, regOrdered k ∈ OpenSimplex 3) ∧
    (∀ k, regCenter ≠ regOrdered k) ∧ Function.Injective regOrdered ∧
    ∀ k i, μ regCenter i = μ (regOrdered k) i := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [regCenter, OpenSimplex, Fin.sum_univ_three, Fin.forall_fin_succ]
  · intro k; fin_cases k <;> norm_num [regOrdered, OpenSimplex, Fin.sum_univ_three, Fin.forall_fin_succ]
  · intro k he
    have h := congrFun he k
    fin_cases k <;> norm_num [regCenter, regOrdered] at h
  · intro a b he
    by_contra h
    have := congrFun he a
    norm_num [regOrdered, h] at this
  · intro k i
    fin_cases k <;> fin_cases i <;>
      norm_num [regSolChemPot, RegParams.sym, regCenter, regOrdered, pairGrad, regPairEnergy,
        Fin.sum_univ_three, Real.log_div, h6, Real.log_inv] <;> ring

/-! ## Global supporting plane at the symmetric four-phase point -/

private def critBinary (r : ℝ) : ℝ :=
  r*Real.log r + (1-r)*Real.log (1-r) + 3*Real.log 2*r*(1-r)

private def critSlope (r : ℝ) : ℝ :=
  Real.log r - Real.log (1-r) + 3*Real.log 2*(1-2*r)

private theorem dCrit {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt critBinary (critSlope r) r := by
  have h := (hasDerivAt_id r).const_sub 1
  have H := ((Real.hasDerivAt_mul_log hr.1.ne').add
    ((Real.hasDerivAt_mul_log (sub_pos.mpr hr.2).ne').comp r h)).add
    (((hasDerivAt_id r).const_mul (3*Real.log 2)).mul h)
  convert H using 1 <;> first | rfl | (simp [critSlope]; ring)

private theorem dCritSlope {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt critSlope (1/r+1/(1-r)-6*Real.log 2) r := by
  have h := (hasDerivAt_id r).const_sub 1
  have H := ((Real.hasDerivAt_log hr.1.ne').sub (h.log (sub_pos.mpr hr.2).ne')).add
    ((((hasDerivAt_id r).const_mul 2).const_sub 1).const_mul (3*Real.log 2))
  convert H using 1 <;> first | rfl | (simp; ring)

private theorem critBinary_min_right {r : ℝ} (hr : r ∈ Set.Ico (1/2:ℝ) 1) :
    critBinary (2/3) ≤ critBinary r := by
  let D := Set.Ico (1/2:ℝ) 1
  have subD {t : ℝ} (ht : t ∈ D) : t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have hs : ConvexOn ℝ D critSlope := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => 1/t+1/(1-t)-6*Real.log 2)
      (f'' := fun t => -(t^2)⁻¹+((1-t)^2)⁻¹) (convex_Ico ..)
    · exact fun t ht => (dCritSlope (subD ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (dCritSlope (subD (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      have hi := subD (interior_subset ht)
      have h := ((((hasDerivAt_inv hi.1.ne').add
        ((hasDerivAt_inv (sub_pos.mpr hi.2).ne').comp t ((hasDerivAt_id t).const_sub 1)))).sub_const (6*Real.log 2))
      apply HasDerivAt.hasDerivWithinAt
      convert h using 1 <;> first | (ext z; simp) | simp
    · intro t ht
      have hi := subD (interior_subset ht)
      have htD : t ∈ D := interior_subset ht
      have h1 := sq_pos_of_pos hi.1
      have h2 := sq_pos_of_pos (sub_pos.mpr hi.2)
      change 0 ≤ -(t^2)⁻¹ + ((1-t)^2)⁻¹
      have he := (inv_le_inv₀ h1 h2).2 (show (1-t)^2 ≤ t^2 by nlinarith [htD.1])
      linarith
  have hL : critSlope (1/2) = 0 := by norm_num [critSlope]
  have hR : critSlope (2/3) = 0 := by norm_num [critSlope,Real.log_div,Real.log_inv]; ring
  by_cases h : r ≤ 2/3
  · have hm : AntitoneOn critBinary (Set.Icc (1/2:ℝ) (2/3)) := by
      have hsub : Set.Icc (1/2:ℝ) (2/3) ⊆ D := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        (fun t ht => (dCrit (subD (hsub ht))).continuousAt.continuousWithinAt)
        (fun t ht => (dCrit (subD (hsub (interior_subset ht)))).hasDerivWithinAt)
      intro t ht
      have ht' : t ∈ Set.Icc (1/2:ℝ) (2/3) := interior_subset ht
      let b := 6*(t-1/2)
      have hb : 0 ≤ b := by dsimp [b]; linarith [ht'.1]
      have ha : 0 ≤ 1-b := by dsimp [b]; linarith [ht'.2]
      have H := hs.2 (x := 1/2) (y := 2/3) (by constructor <;> norm_num) (by constructor <;> norm_num)
        ha hb (by ring)
      simp only [smul_eq_mul, hL,hR,mul_zero,add_zero] at H
      convert H using 2; dsimp [b]; ring
    exact hm ⟨hr.1,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have hm : MonotoneOn critBinary (Set.Ico (2/3:ℝ) 1) := by
      have hsub : Set.Ico (2/3:ℝ) 1 ⊆ D := fun t ht => ⟨by linarith [ht.1],ht.2⟩
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico ..)
        (fun t ht => (dCrit (subD (hsub ht))).continuousAt.continuousWithinAt)
        (fun t ht => (dCrit (subD (hsub (interior_subset ht)))).hasDerivWithinAt)
      intro t ht
      have ht' : t ∈ Set.Ioo (2/3:ℝ) 1 := by simpa using ht
      have H := hs.slope_mono_adjacent (x := 1/2) (y := 2/3) (z := t)
        (by constructor <;> norm_num) (hsub ⟨ht'.1.le, ht'.2⟩) (by norm_num) ht'.1
      simp only [hL,hR,sub_zero,sub_self,zero_div] at H
      exact nonneg_of_mul_nonneg_left (by simpa [div_eq_mul_inv] using H) (inv_pos.mpr (sub_pos.mpr ht'.1))
    exact hm ⟨le_rfl,by norm_num⟩ ⟨(lt_of_not_ge h).le,hr.2⟩ (lt_of_not_ge h).le

private theorem critBinary_min {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    critBinary (1/3) ≤ critBinary r := by
  have symm (u : ℝ) : critBinary (1-u) = critBinary u := by simp [critBinary]; ring
  rw [show (1/3:ℝ)=1-2/3 by norm_num,symm]
  by_cases h : 1/2 ≤ r
  · exact critBinary_min_right ⟨h,hr.2⟩
  · rw [← symm r]; exact critBinary_min_right ⟨by linarith,by linarith [hr.1]⟩

private def critTerm (t : ℝ) := t*Real.log t - 2*Real.log 2*t^2

private theorem pair_average {a b : ℝ} (ha : 0<a) (hb : 0<b) (hs : a+b≤2/3) :
    2*critTerm ((a+b)/2) ≤ critTerm a + critTerm b := by
  let s := a+b
  let f := fun t => critTerm t + critTerm (s-t)
  let g := fun t => Real.log t - Real.log (s-t) - 4*Real.log 2*(2*t-s)
  have d t (ht : t ∈ Set.Ioo (0:ℝ) s) : HasDerivAt f (g t) t := by
    have dt u (hu : u≠0) := (Real.hasDerivAt_mul_log hu).sub (((hasDerivAt_id u).pow 2).const_mul (2*Real.log 2))
    have H := (dt t ht.1.ne').add ((dt (s-t) (sub_pos.mpr ht.2).ne').comp t ((hasDerivAt_id t).const_sub s))
    convert H using 1 <;> first | rfl | (simp [g]; ring)
  have d' t (ht : t ∈ Set.Ioo (0:ℝ) s) : HasDerivAt g (1/t+1/(s-t)-8*Real.log 2) t := by
    have H := ((Real.hasDerivAt_log ht.1.ne').sub (((hasDerivAt_id t).const_sub s).log (sub_pos.mpr ht.2).ne')).sub
      ((((hasDerivAt_id t).const_mul 2).sub_const s).const_mul (4*Real.log 2))
    convert H using 1 <;> first | rfl | (simp; ring)
  have H : ConvexOn ℝ (Set.Ioo 0 s) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo ..)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (d' t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Set.Ioo (0:ℝ) s := interior_subset ht
    have ht0 := ht'.1
    have ht1 := sub_pos.mpr ht'.2
    have hs0 : 0<s := add_pos ha hb
    have hq : 4/s ≤ 1/t+1/(s-t) := by
      field_simp; nlinarith [sq_nonneg (s-2*t)]
    have h4 : 6 ≤ 4/s := (le_div_iff₀ hs0).mpr (by dsimp [s]; linarith)
    linarith [Real.log_two_lt_d9]
  have Hh := H.2 (x := a) (y := b) ⟨ha, by dsimp [s]; linarith⟩ ⟨hb, by dsimp [s]; linarith⟩
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, f, s, add_sub_cancel_left, add_sub_cancel_right] at Hh
  rw [show (1/2:ℝ)*a+1/2*b=(a+b)/2 by ring, show a+b-(a+b)/2=(a+b)/2 by ring] at Hh
  linarith

private theorem critical_energy (hw : x ∈ OpenSimplex 3) :
    regSolGmix (RegParams.sym (4*Real.log 2)) x = (∑ i, critTerm (x i)) + 2*Real.log 2 := by
  have hs := hw.2; rw [Fin.sum_univ_three] at hs
  rw [regSolGmix_simplex _ hw]
  simp only [RegParams.sym, Fin.sum_univ_three,critTerm]
  linear_combination (2*Real.log 2*(x 0+x 1+x 2+1))*hs

private theorem critical_axis {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    critTerm r + 2*critTerm ((1-r)/2) + 2*Real.log 2 = critBinary r := by
  unfold critTerm critBinary
  rw [Real.log_div (sub_pos.mpr hr.2).ne' (by norm_num)]; ring

theorem regFourPhase_global (hw : x ∈ OpenSimplex 3) :
    regSolGmix (RegParams.sym (4*Real.log 2)) regCenter ≤
    regSolGmix (RegParams.sym (4*Real.log 2)) x := by
  rw [critical_energy regFourPhase_contacts.1, critical_energy hw]
  simp only [Fin.sum_univ_three]
  have hs := hw.2; rw [Fin.sum_univ_three] at hs
  have H (r a b : ℝ) (hr : 0<r) (ha : 0<a) (hb : 0<b) (h : r+a+b=1) (hr' : 1/3 ≤ r) :
      critBinary (1/3) ≤ critTerm r + critTerm a + critTerm b + 2*Real.log 2 := by
    have hr1 : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr,by linarith⟩
    have hmin := critBinary_min hr1
    rw [← critical_axis hr1, show 1-r=a+b by linarith] at hmin
    linarith [pair_average ha hb (by linarith : a+b ≤ 2/3)]
  have he := critical_axis (r := 1/3) (by constructor <;> norm_num)
  norm_num at he
  change critTerm (1/3) + critTerm (1/3) + critTerm (1/3) + 2*Real.log 2 ≤ _
  have hbig : 1/3 ≤ x 0 ∨ 1/3 ≤ x 1 ∨ 1/3 ≤ x 2 := by by_contra! h; linarith
  rcases hbig with h|h|h
  · linarith [H _ _ _ (hw.1 0) (hw.1 1) (hw.1 2) hs h]
  · linarith [H _ _ _ (hw.1 1) (hw.1 2) (hw.1 0) (by linarith) h]
  · linarith [H _ _ _ (hw.1 2) (hw.1 0) (hw.1 1) (by linarith) h]

theorem regFourPhase_minimum_value :
    IsLeast (regSolGmix (RegParams.sym (4*Real.log 2)) '' OpenSimplex 3)
      (-Real.log 3 + (4/3)*Real.log 2) := by
  have he : regSolGmix (RegParams.sym (4*Real.log 2)) regCenter =
      -Real.log 3 + (4/3)*Real.log 2 := by
    rw [regSolGmix_simplex _ regFourPhase_contacts.1]
    norm_num [regCenter,RegParams.sym,Fin.sum_univ_three,Real.log_div,Real.log_inv]; ring
  refine ⟨⟨regCenter,regFourPhase_contacts.1,he⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact he ▸ regFourPhase_global hw

private theorem regCenter_constant (ω : ℝ) (i : Fin 3) :
    regSolChemPot (RegParams.sym ω) regCenter i = regSolChemPot (RegParams.sym ω) regCenter 0 := by
  fin_cases i <;> norm_num [regSolChemPot, RegParams.sym, regCenter, pairGrad, regPairEnergy, Fin.sum_univ_three]

theorem regFourPhase_support (hw : x ∈ OpenSimplex 3) :
    0 ≤ tpdFromChemPot (regSolChemPot (RegParams.sym (4*Real.log 2))) x regCenter := by
  let q := RegParams.sym (4*Real.log 2)
  have hc := regFourPhase_contacts.1
  have he := regSol_euler q hc.1
  change ∑ i, regCenter i * regSolChemPot (RegParams.sym _) regCenter i = _ at he
  conv_lhs at he => arg 2; intro i; rw [regCenter_constant _ i]
  rw [← Finset.sum_mul, hc.2,one_mul] at he
  change 0 ≤ ∑ i, x i * (regSolChemPot q x i - regSolChemPot q regCenter i)
  simp_rw [mul_sub]
  conv_rhs => arg 2; intro i; rw [regCenter_constant _ i]
  rw [Finset.sum_sub_distrib, regSol_euler q hw.1, ← Finset.sum_mul,hw.2,one_mul,he]
  exact sub_nonneg.mpr (regFourPhase_global hw)

theorem regFourPhase_LLLE :
    IsThreePhaseEquilibrium (regSolChemPot (RegParams.sym (4*Real.log 2)))
      (regOrdered 0) (regOrdered 1) (regOrdered 2) := by
  obtain ⟨_,hm,_,hin,he⟩ := regFourPhase_contacts
  refine ⟨hm _,hm _,hm _,hin.ne (by decide),hin.ne (by decide),hin.ne (by decide),
    fun i => (he 0 i).symm.trans (he 1 i),fun i => (he 0 i).symm.trans (he 2 i),?_⟩
  intro w hw
  simpa only [tpdFromChemPot,← he 0] using regFourPhase_support hw

/-- The isosceles composition in total minor-component fraction and transverse order. -/
def regIsoPoint (s m : ℝ) : Fin 3 → ℝ := ![1-s,s*(1+m)/2,s*(1-m)/2]

theorem regIso_restriction (α β s m : ℝ) :
    regSolGmix (RegParams.iso α β) (regIsoPoint s m) =
      (1-s)*Real.log (1-s) + (s*(1+m)/2)*Real.log (s*(1+m)/2) +
      (s*(1-m)/2)*Real.log (s*(1-m)/2) + α*s*(1-s) + β*s^2*(1-m^2)/4 := by
  have hs : ∑ i, regIsoPoint s m i = 1 := by simp [regIsoPoint, Fin.sum_univ_three]; ring
  simp only [regSolGmix, hs, div_one]
  simp [regIsoPoint, RegParams.iso, regPairEnergy, Fin.sum_univ_three]; ring

def regIsoAxisCurvature (α β s : ℝ) : ℝ := 1/s + 1/(1-s) - 2*α + β/2

def regIsoC2 (β s : ℝ) : ℝ := s/2 - β*s^2/4

/-- Quartic coefficient after longitudinal relaxation at fixed field. -/
def regIsoC4 (α β s : ℝ) : ℝ :=
  s/12 - (1/2-β*s/2)^2/(2*regIsoAxisCurvature α β s)

theorem regIso_tcp_iff (α β s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    regIsoC2 β s = 0 ∧ regIsoC4 α β s = 0 ↔
    β = 2/s ∧ α = 1/(4*s) + 1/(2*(1-s)) := by
  have hs0 := hs.1.ne'
  have hs1 := (sub_pos.mpr hs.2).ne'
  constructor
  · rintro ⟨h2,h4⟩
    have hb : β = 2/s := by
      unfold regIsoC2 at h2
      apply (eq_div_iff hs0).mpr
      apply mul_left_cancel₀ hs0; linarith
    subst β
    have hK : regIsoAxisCurvature α (2/s) s ≠ 0 := by
      intro e; simp [regIsoC4, e] at h4; linarith [hs.1]
    unfold regIsoC4 at h4
    rw [show 1/2 - (2/s)*s/2 = (-1/2:ℝ) by field_simp; norm_num] at h4
    field_simp [hK] at h4
    have hk : regIsoAxisCurvature α (2/s) s = 3/(2*s) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) hs0)).mpr; linarith
    unfold regIsoAxisCurvature at hk
    refine ⟨rfl, ?_⟩
    field_simp [hs0,hs1] at hk ⊢
    linarith
  · rintro ⟨rfl,rfl⟩
    have he : regIsoAxisCurvature (1/(4*s)+1/(2*(1-s))) (2/s) s = 3/(2*s) := by
      unfold regIsoAxisCurvature; field_simp [hs0,hs1]; ring
    simp only [regIsoC2, regIsoC4, he]; constructor <;> field_simp [hs0] <;> ring

theorem regIso_tcp_axis_curvature (α β s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (h : regIsoC2 β s = 0 ∧ regIsoC4 α β s = 0) :
    regIsoAxisCurvature α β s = 3/(2*s) ∧ 0 < regIsoAxisCurvature α β s := by
  obtain ⟨rfl,rfl⟩ := (regIso_tcp_iff α β s hs).mp h
  have he : regIsoAxisCurvature (1/(4*s)+1/(2*(1-s))) (2/s) s = 3/(2*s) := by
    unfold regIsoAxisCurvature; field_simp [hs.1.ne',(sub_pos.mpr hs.2).ne']; ring
  exact ⟨he, he.symm ▸ div_pos (by norm_num) (mul_pos (by norm_num) hs.1)⟩

theorem regIso_tcp_symmetric_iff (ω s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    regIsoC2 ω s = 0 ∧ regIsoC4 ω ω s = 0 ↔ s = 7/9 ∧ ω = 18/7 := by
  rw [regIso_tcp_iff ω ω s hs]
  constructor
  · rintro ⟨rfl, h⟩
    field_simp [hs.1.ne', (sub_pos.mpr hs.2).ne'] at h
    have he : s=7/9 := by linarith
    exact ⟨he,by rw [he]; norm_num⟩
  · rintro ⟨rfl,rfl⟩; norm_num

/-- Closed-simplex extension with the continuous convention for each entropy term. -/
def regSimplexEnergy (p : RegParams) (z : Fin 3 → ℝ) : ℝ :=
  (∑ i, z i * Real.log (z i)) + regPairEnergy p z

private def closedTri : Set Comp := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}
private def plane (a z : Comp) : ℝ := ∑ i, a i*z i
private def vertex (k : Fin 3) : Comp := fun i => if i=k then 1 else 0

private theorem closed_compact : IsCompact closedTri := by
  apply (isCompact_Icc (a := (0:Comp)) (b := 1)).of_isClosed_subset
  · have he : closedTri = (⋂ i : Fin 3, {z : Comp | 0 ≤ z i}) ∩ {z | ∑ i, z i = (1:ℝ)} := by
      ext z; simp [closedTri]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro z hz
    exact ⟨hz.1, fun i => (Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)).trans_eq hz.2⟩

private theorem vertex_mem (k : Fin 3) : vertex k ∈ closedTri := by
  refine ⟨fun i => ?_, by simp [vertex]⟩
  unfold vertex; split <;> norm_num

private theorem vertex_energy (k : Fin 3) : regSimplexEnergy p (vertex k) = 0 := by
  fin_cases k <;> norm_num [regSimplexEnergy, vertex, regPairEnergy,Fin.sum_univ_three]

private theorem energy_cont : Continuous (regSimplexEnergy p) := by
  unfold regSimplexEnergy regPairEnergy
  exact (continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (continuous_apply i)).add
    (by fun_prop)

private theorem simplex_energy_eq {z : Comp} (hs : ∑ i, z i = 1) :
    regSolGmix p z = regSimplexEnergy p z := by simp [regSolGmix,hs,regSimplexEnergy]

theorem regEntropy_lower {z : Fin 3 → ℝ} (hn : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1) :
    -Real.log 3 ≤ ∑ i, z i*Real.log (z i) := by
  have hi i : z i-1/3 ≤ z i*(Real.log (z i)+Real.log 3) := by
    rcases (hn i).eq_or_lt with h|h
    · rw [← h]; norm_num
    have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
      (mul_pos h (by norm_num : (0:ℝ)<3))) h.le
    rw [Real.log_mul h.ne' (by norm_num)] at H
    convert H using 1; field_simp [h.ne']
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,Finset.sum_sub_distrib,hs,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat,one_mul] at H
  linarith

theorem regCentralRegion_positive
    (h : 9/2*Real.log 3 < p.ω12 ∧ 9/2*Real.log 3 < p.ω23 ∧ 9/2*Real.log 3 < p.ω31)
    {z : Fin 3 → ℝ} (hn : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1) (hm : ∀ i, z i ≤ 2/3) :
    0 < regSolGmix p z := by
  let m := min p.ω12 (min p.ω23 p.ω31)
  have hmin : 9/2*Real.log 3 < m := lt_min h.1 (lt_min h.2.1 h.2.2)
  have hmp : 0<m := by linarith [Real.log_pos (by norm_num : (1:ℝ)<3)]
  have hs' := hs; rw [Fin.sum_univ_three] at hs'
  have mid : 1/3 ≤ z 0 ∨ 1/3 ≤ z 1 ∨ 1/3 ≤ z 2 := by by_contra! H; linarith
  have low (a b c : ℝ) (h1 : 1/3≤a) (h2 : a≤2/3) (hb : 0≤b) (hc : 0≤c) (habc : a+b+c=1) :
      2/9 ≤ a*b+b*c+c*a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),mul_nonneg hb hc,
      congrArg (fun u : ℝ => a*u) habc]
  have hpairs : 2/9 ≤ z 0*z 1+z 1*z 2+z 2*z 0 := by
    rcases mid with h|h|h
    · exact low _ _ _ h (hm _) (hn _) (hn _) hs'
    · linarith [low _ _ _ h (hm 1) (hn 2) (hn 0) (by linarith)]
    · linarith [low _ _ _ h (hm 2) (hn 0) (hn 1) (by linarith)]
  have hq : m*(z 0*z 1+z 1*z 2+z 2*z 0) ≤ regPairEnergy p z := by
    unfold regPairEnergy
    have aux i j {u : ℝ} (hu : m ≤ u) := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (hn i) (hn j))
    linarith [aux 0 1 (min_le_left .. : m≤p.ω12),
      aux 1 2 ((min_le_right ..).trans (min_le_left ..) : m≤p.ω23),
      aux 2 0 ((min_le_right ..).trans (min_le_right ..) : m≤p.ω31)]
  rw [simplex_energy_eq p hs,regSimplexEnergy]
  linarith [mul_le_mul_of_nonneg_left hpairs hmp.le,regEntropy_lower hn hs]

/-! ## Supporting planes for arbitrary pair interactions -/

private theorem plane_vertex (a : Comp) (k : Fin 3) : plane a (vertex k) = a k := by
  simp [plane,vertex,mul_ite]

private theorem plane_const (q : ℝ) {z : Comp} (hz : z ∈ closedTri) :
    plane (fun _ => q) z = q := by simp [plane,← Finset.mul_sum,hz.2]

private def minorant (p : RegParams) (a : Comp) := ∀ z ∈ closedTri, plane a z ≤ regSimplexEnergy p z

private theorem plane_nonpos {a : Comp} (h : minorant p a) (i : Fin 3) : a i ≤ 0 := by
  simpa only [plane_vertex,vertex_energy] using h _ (vertex_mem i)

private theorem optimal_plane : ∃ a, minorant p a ∧
    ∀ b, minorant p b → ∑ i, b i ≤ ∑ i, a i := by
  obtain ⟨z,hz,hmin⟩ := closed_compact.exists_isMinOn ⟨_,vertex_mem 0⟩ (energy_cont p).continuousOn
  let m := regSimplexEnergy p z
  let base : Comp := fun _ => m
  have hb : minorant p base := fun w hw => (plane_const _ hw).le.trans (hmin hw)
  have hm := plane_nonpos p hb 0
  change m ≤ 0 at hm
  let K := Set.Icc (fun _ : Fin 3 => 3*m) (0:Comp) ∩ {a | minorant p a}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    have he : {a | minorant p a} = ⋂ w ∈ closedTri, {a | plane a w ≤ regSimplexEnergy p w} := by
      ext a; simp [minorant]
    rw [he]
    exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le (by unfold plane; fun_prop) continuous_const
  have hbK : base ∈ K := ⟨⟨fun i => by change 3*m≤m; linarith,fun i => hm⟩,hb⟩
  obtain ⟨a,ha,ham⟩ := hK.exists_isMaxOn ⟨base,hbK⟩ (f := fun a : Comp => ∑ i, a i)
    (by fun_prop)
  refine ⟨a,ha.2,fun b h => ?_⟩
  by_cases hlow : ∀ i, 3*m ≤ b i
  · exact ham (show b ∈ K from ⟨⟨hlow,plane_nonpos p h⟩,h⟩)
  · push Not at hlow
    obtain ⟨i,hi⟩ := hlow
    have ha' := ham hbK
    have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => -b j)
      (fun j _ => neg_nonneg.mpr (plane_nonpos p h j)) (Finset.mem_univ i)
    simp only [Finset.sum_neg_distrib,neg_le_neg_iff] at hle
    simp [base] at ha'; linarith

/-- Tilt around the center, then raise the plane uniformly if a corner lacks contact. -/
private theorem optimal_corner_contact {a : Comp} (ha : minorant p a)
    (hopt : ∀ b, minorant p b → ∑ i, b i ≤ ∑ i, a i) (k : Fin 3) :
    ∃ z ∈ closedTri, 1/3 ≤ z k ∧ plane a z = regSimplexEnergy p z := by
  by_contra! h
  let B := closedTri ∩ {z : Comp | 1/3 ≤ z k}
  have hB : IsCompact B := closed_compact.inter_right (isClosed_le continuous_const (continuous_apply k))
  have hv : vertex k ∈ B := ⟨vertex_mem _,by simp [vertex]; norm_num⟩
  obtain ⟨u,hu,huMin⟩ := hB.exists_isMinOn ⟨_,hv⟩
    (f := fun z => regSimplexEnergy p z-plane a z) ((energy_cont p).sub (by unfold plane; fun_prop)).continuousOn
  let ε := regSimplexEnergy p u-plane a u
  have hε : 0<ε := sub_pos.mpr ((ha u hu.1).lt_of_ne (h u hu.1 hu.2))
  let b : Comp := fun i => a i+ε*(vertex k i-1/3)
  have hb z (hz : z ∈ closedTri) : plane b z = plane a z + ε*(z k-1/3) := by
    simp only [plane,b,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
      sub_mul,Finset.sum_sub_distrib,vertex,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hz.2,mul_one]
  have hbstrict z (hz : z ∈ closedTri) : plane b z < regSimplexEnergy p z := by
    rw [hb z hz]
    by_cases hk : 1/3 ≤ z k
    · have hi := huMin (show z ∈ B from ⟨hz,hk⟩)
      change ε ≤ regSimplexEnergy p z-plane a z at hi
      have hzk : z k ≤ 1 := hz.2 ▸ Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ k)
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hzk)]
    · linarith [mul_neg_of_pos_of_neg hε (sub_neg.mpr (lt_of_not_ge hk)), ha z hz]
  obtain ⟨w,hw,hwmin⟩ := closed_compact.exists_isMinOn ⟨_,vertex_mem k⟩
    (f := fun z => regSimplexEnergy p z-plane b z) ((energy_cont p).sub (by unfold plane; fun_prop)).continuousOn
  let d := regSimplexEnergy p w-plane b w
  have hd : 0<d := sub_pos.mpr (hbstrict w hw)
  let c : Comp := fun i => b i+d
  have hc : minorant p c := by
    intro t ht
    have H := hwmin ht
    change d ≤ regSimplexEnergy p t-plane b t at H
    simp [c,plane,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,ht.2]
    unfold plane at H; linarith
  have H := hopt c hc
  have total : ∑ i, vertex k i = 1 := (vertex_mem k).2
  simp only [c,b,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,total,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  linarith

private theorem contact_internal {a z : Comp} (ha : minorant p a) (hz : z ∈ closedTri)
    (he : plane a z = regSimplexEnergy p z) : z ∈ OpenSimplex 3 := by
  classical
  refine ⟨fun k => ?_,hz.2⟩
  by_contra! hk
  have hzero := le_antisymm hk (hz.1 k)
  let w := fun (t : ℝ) (i : Fin 3) => (1-t)*z i+t*vertex k i
  let E := ∑ i, z i*Real.log (z i)
  let f := fun t => (1-t)*E+(1-t)*Real.log (1-t) + regPairEnergy p (w t) - plane a (w t)
  have w0 : w 0 = z := by funext i; simp [w]
  have f0 : f 0 = 0 := by
    simp [f,w0,E]; unfold regSimplexEnergy at he; linarith
  have hd : DifferentiableAt ℝ f 0 := by
    unfold f regPairEnergy plane w
    fun_prop (disch := norm_num)
  have H t (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ t*Real.log t + f t := by
    have hwt : w t ∈ closedTri := by
      refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hz.1 j))
        (mul_nonneg ht.1.le ((vertex_mem k).1 j)),?_⟩
      simp [w, Finset.sum_add_distrib, ← Finset.mul_sum,hz.2,(vertex_mem k).2]
    have hi j : w t j * Real.log (w t j) =
        (if j=k then t*Real.log t else 0) +
        (1-t)*(z j*Real.log (z j)) + ((1-t)*Real.log (1-t))*z j := by
      by_cases hj : j=k
      · subst j; simp [w,vertex,hzero]
      · by_cases h0 : z j=0
        · simp [w,vertex,hj,h0]
        · simp [w,vertex,hj,Real.log_mul (sub_pos.mpr ht.2).ne' h0]; ring
    have HG := ha _ hwt
    unfold regSimplexEnergy at HG
    simp_rw [hi] at HG
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ← Finset.mul_sum,hz.2,mul_one] at HG
    dsimp only [f,E]; linarith
  have dlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-deriv f 0 - 1)
  have hlt : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), slope f 0 t < deriv f 0+1 := dlim (gt_mem_nhds (show deriv f 0 < deriv f 0+1 by linarith))
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t<1 :=
    Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)) (fun _ h => h)
  obtain ⟨t,⟨hlt',hlog'⟩,ht0,ht1⟩ := ((hlt.and hlog).and (hpos.and hone)).exists
  simp only [slope_def_field,f0,sub_zero] at hlt'
  have H' := (div_lt_iff₀ ht0).mp hlt'
  nlinarith [H t ⟨ht0,ht1⟩,mul_lt_mul_of_pos_left hlog' ht0]

private theorem contact_mu {a z : Comp} (ha : minorant p a) (hz : z ∈ OpenSimplex 3)
    (he : plane a z = regSimplexEnergy p z) : ∀ i, regSolChemPot p z i = a i := by
  have hbound (w : Comp) (hw : w ∈ PosOrthant 3) : plane a w ≤ regSolGmix p w := by
    let S := ∑ i, w i
    have hS : 0<S := total_pos hw
    let u : Comp := S⁻¹ • w
    have hu : u ∈ OpenSimplex 3 := by
      refine ⟨fun i => mul_pos (inv_pos.mpr hS) (hw i), ?_⟩
      simp only [u,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne'
    have huw : S • u = w := by simp [u,smul_smul,hS.ne']
    have hs := ha u ⟨fun i => (hu.1 i).le,hu.2⟩
    rw [← simplex_energy_eq p hu.2] at hs
    have heq := regSolGmix_homogeneous p hu.1 hS
    rw [huw] at heq
    rw [heq]
    convert mul_le_mul_of_nonneg_left hs hS.le using 1
    unfold plane; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    change a i*w i = S*(a i*(S⁻¹*w i)); field_simp
  have h0 : regSolGmix p z - plane a z = 0 := by rw [simplex_energy_eq p hz.2,he,sub_self]
  have hmin : IsLocalMin (fun w => regSolGmix p w-plane a w) z := by
    have hp : ∀ᶠ w in nhds z, ∀ i, 0 < w i := Filter.eventually_all.mpr
      fun i => Filter.Tendsto.eventually_const_lt (hz.1 i) (continuous_apply i).continuousAt
    exact hp.mono fun w hw => by simpa only [h0] using (sub_nonneg.mpr (hbound w hw))
  let P (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have d0 i : HasFDerivAt (fun w : Comp => w i) (P i) z := hasFDerivAt_apply i z
  have d i := (d0 i).const_mul (a i)
  have dh := hmin.hasFDerivAt_eq_zero ((regSol_hasFDerivAt p hz.1).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => d i))
  intro i
  have h := congrArg (fun L : Comp →L[ℝ] ℝ => L (vertex i)) dh
  simpa [P,sum_apply,sub_apply,smul_apply, vertex,mul_ite,sub_eq_zero] using h

theorem regThreePhase_of_large_pairs
    (hp : 9/2*Real.log 3 < p.ω12 ∧ 9/2*Real.log 3 < p.ω23 ∧ 9/2*Real.log 3 < p.ω31) :
    ∃ x₁ x₂ x₃, IsThreePhaseEquilibrium (regSolChemPot p) x₁ x₂ x₃ := by
  obtain ⟨a,ha,hopt⟩ := optimal_plane p
  choose z hz hlarge he using optimal_corner_contact p ha hopt
  have hi k := contact_internal p ha (hz k) (he k)
  have hm k := contact_mu p ha (hi k) (he k)
  have hcorner k : 2/3 < z k k := by
    have H : ¬ ∀ j, z k j ≤ 2/3 := by
      intro h
      have hg := regCentralRegion_positive p hp (hz k).1 (hz k).2 h
      rw [simplex_energy_eq p (hz k).2,← he k] at hg
      exact hg.not_ge (Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (plane_nonpos p ha j) ((hz k).1 j)))
    push Not at H
    obtain ⟨j,hj⟩ := H
    by_cases hjk : j=k
    · simpa [hjk] using hj
    · have hk := hlarge k
      have hs := (hz k).2
      have h0 := (hz k).1 0; have h1 := (hz k).1 1; have h2 := (hz k).1 2
      rw [Fin.sum_univ_three] at hs
      fin_cases k <;> fin_cases j <;> first | exact False.elim (hjk rfl) | dsimp at *; linarith
  have hinj : Function.Injective z := by
    intro i j eq
    by_contra h
    have h1 := hcorner i; have h2 := hcorner j; rw [← eq] at h2
    have hs := (hz i).2; rw [Fin.sum_univ_three] at hs
    have u := (hz i).1 0; have v := (hz i).1 1; have w := (hz i).1 2
    fin_cases i <;> fin_cases j <;> first | exact h rfl | dsimp at *; linarith
  refine ⟨z 0,z 1,z 2,hi _,hi _,hi _,hinj.ne (by decide),hinj.ne (by decide),hinj.ne (by decide),
    fun i => (hm 0 i).trans (hm 1 i).symm,fun i => (hm 0 i).trans (hm 2 i).symm,?_⟩
  intro w hw
  simp only [tpdFromChemPot,hm 0,mul_sub,Finset.sum_sub_distrib,regSol_euler p hw.1]
  rw [simplex_energy_eq p hw.2]
  simpa only [plane,mul_comm,sub_nonneg] using ha w ⟨fun j => (hw.1 j).le,hw.2⟩

theorem regTilted_support_below_center :
    ∃ (a z : Fin 3 → ℝ), z ∈ OpenSimplex 3 ∧ a 0 ≠ a 1 ∧
      (∀ w ∈ OpenSimplex 3, ∑ i, a i*w i ≤ regSolGmix (RegParams.sym (11/4)) w) ∧
      (∑ i, a i*z i) = regSolGmix (RegParams.sym (11/4)) z ∧
      (∑ i, a i*regCenter i) < regSolGmix (RegParams.sym (11/4)) regCenter := by
  let p := RegParams.sym (11/4)
  obtain ⟨z,hz,hm⟩ := closed_compact.exists_isMinOn ⟨_,vertex_mem 0⟩ (f := fun w => regSimplexEnergy p w-w 0)
    ((energy_cont p).sub (continuous_apply 0)).continuousOn
  let c := regSimplexEnergy p z-z 0
  let a : Comp := fun i => vertex 0 i+c
  have hform w (hw : w ∈ closedTri) : plane a w = w 0+c := by
    simp [plane,a,vertex,add_mul,ite_mul,Finset.sum_add_distrib,← Finset.mul_sum,hw.2]
  have ha : minorant p a := by intro w hw; rw [hform w hw]; have H : regSimplexEnergy p z-z 0 ≤ regSimplexEnergy p w-w 0 := hm hw; dsimp [c]; linarith
  have hcontact : plane a z = regSimplexEnergy p z := by rw [hform z hz]; dsimp [c]; ring
  have hi := contact_internal p ha hz hcontact
  have hc := regFourPhase_contacts.1
  have hc' : regCenter ∈ closedTri := ⟨fun i => (hc.1 i).le,hc.2⟩
  have hn : a 0 ≠ a 1 := by simp [a,vertex]
  refine ⟨a,z,hi,hn,fun w hw => ?_,?_,?_⟩
  · rw [simplex_energy_eq _ hw.2]; exact ha w ⟨fun i => (hw.1 i).le,hw.2⟩
  · rw [simplex_energy_eq _ hz.2]; exact hcontact
  · rw [simplex_energy_eq _ hc.2]
    apply lt_of_le_of_ne (ha _ hc')
    intro he
    have h := contact_mu p ha hc he
    exact hn ((h 0).symm.trans ((regCenter_constant _ 1).symm.trans (h 1)))

/-! ## The one-dimensional profile at fixed transverse chemical potential -/

private abbrev unitOpen := Set.Ioo (0:ℝ) 1

private def stripL (β δ q : ℝ) := β*q*(1-q)-δ*q
private def stripA (β δ q : ℝ) := β*(1-2*q)-δ
private def stripArg (β δ h s q : ℝ) := h-s*stripA β δ q

private theorem sigmoid_logit {q : ℝ} (hq : q ∈ unitOpen) :
    Real.sigmoid (Real.log q - Real.log (1-q)) = q := by
  rw [Real.sigmoid_def,neg_sub,Real.exp_sub,Real.exp_log (sub_pos.mpr hq.2),Real.exp_log hq.1]
  field_simp [hq.1.ne']; ring

private theorem strip_root_exists (β δ h s : ℝ) :
    ∃ q : ℝ, q = Real.sigmoid (stripArg β δ h s q) := by
  let F := fun q => q-Real.sigmoid (stripArg β δ h s q)
  have cf : Continuous F := by unfold F stripArg stripA; fun_prop
  have h0 : F 0 ≤ 0 := by dsimp [F]; linarith [Real.sigmoid_pos (stripArg β δ h s 0)]
  have h1 : 0 ≤ F 1 := sub_nonneg.mpr (Real.sigmoid_le_one _)
  obtain ⟨q,_,hq⟩ := intermediate_value_Icc zero_le_one cf.continuousOn (show (0:ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨h0,h1⟩)
  exact ⟨q,sub_eq_zero.mp hq⟩

private def stripQ (β δ h s : ℝ) := (strip_root_exists β δ h s).choose
private theorem strip_fp (β δ h s : ℝ) :
    stripQ β δ h s = Real.sigmoid (stripArg β δ h s (stripQ β δ h s)) := (strip_root_exists ..).choose_spec

private theorem strip_q_mem (β δ h s : ℝ) : stripQ β δ h s ∈ unitOpen := by
  apply (Eq.mpr (congrArg (fun z => z ∈ unitOpen) (strip_fp β δ h s)))
  exact (show Real.sigmoid (stripArg β δ h s (stripQ β δ h s)) ∈ unitOpen from ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩)

private theorem strip_logit (β δ h s : ℝ) :
    Real.log (stripQ β δ h s) - Real.log (1-stripQ β δ h s) = stripArg β δ h s (stripQ β δ h s) :=
  Real.sigmoid_injective ((sigmoid_logit (strip_q_mem ..)).trans (strip_fp ..))

private theorem strip_partial (β δ h s q : ℝ) :
    let u := Real.sigmoid (stripArg β δ h s q)
    HasDerivAt (fun z => z-Real.sigmoid (stripArg β δ h s z)) (1-u*(1-u)*(2*s*β)) q := by
  dsimp only
  have d := (((((hasDerivAt_id q).const_mul 2).const_sub 1).const_mul β).sub_const δ).const_mul s
  have H := (hasDerivAt_id q).sub ((Real.hasDerivAt_sigmoid _).comp q (d.const_sub h))
  convert H using 1 <;> first | rfl | (dsimp [stripArg, stripA]; ring)

private theorem strip_partial_pos {β δ h s q : ℝ} (hβ : |β| ≤ 1/4) (hs : s ∈ unitOpen) :
    let u := Real.sigmoid (stripArg β δ h s q)
    0 < 1-u*(1-u)*(2*s*β) := by
  let u := Real.sigmoid (stripArg β δ h s q)
  change 0 < 1-u*(1-u)*(2*s*β)
  have hu : 0 ≤ u*(1-u) := mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _))
  have hu' : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  have hsb : s*β ≤ 1/4 := by
    calc s*β ≤ s*(1/4) := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hβ) hs.1.le
         _ ≤ _ := by linarith [hs.2]
  nlinarith [mul_nonneg hu (show 0 ≤ 1/2-2*s*β by linarith)]

private theorem strip_unique {β δ h s q : ℝ} (hβ : |β| ≤ 1/4) (hs : s ∈ unitOpen)
    (hq : q = Real.sigmoid (stripArg β δ h s q)) : q = stripQ β δ h s := by
  let F := fun z => z-Real.sigmoid (stripArg β δ h s z)
  have H : StrictMono F := strictMono_of_deriv_pos fun t => (strip_partial β δ h s t).deriv ▸
    strip_partial_pos (δ := δ) (h := h) (q := t) hβ hs
  apply H.injective
  exact (sub_eq_zero.mpr hq).trans (sub_eq_zero.mpr (strip_fp ..)).symm

private theorem strip_smooth {β δ h s : ℝ} (hβ : |β| ≤ 1/4) (hs : s ∈ unitOpen) :
    ContDiffAt ℝ 4 (stripQ β δ h) s := by
  let q := stripQ β δ h s
  let F := fun u : ℝ × ℝ => u.2 - Real.sigmoid (stripArg β δ h u.1 u.2)
  have hc : ContDiffAt ℝ 4 F (s,q) := by unfold F stripArg stripA Real.sigmoid; fun_prop (disch := positivity)
  let D := fderiv ℝ F (s,q) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let u := Real.sigmoid (stripArg β δ h s q)
  let K := 1-u*(1-u)*(2*s*β)
  have hp : 0<K := strip_partial_pos hβ hs
  have he : D = ContinuousLinearMap.toSpanSingleton ℝ K := by
    have H := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp q
      ((hasFDerivAt_const s q).prodMk (hasFDerivAt_id q))
    have H' := (strip_partial β δ h s q).hasFDerivAt
    exact H.unique H'
  have hinv : D.IsInvertible := by
    rw [he]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.toSpanSingleton ℝ K⁻¹)
    all_goals ext; simp [hp.ne']
  let ψ := hc.implicitFunction (by norm_num) hinv
  have hψ : ContDiffAt ℝ 4 ψ s := hc.contDiffAt_implicitFunction _ hinv
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hc.eventually_apply_implicitFunction (by norm_num) hinv,isOpen_Ioo.mem_nhds hs] with t ht hts
  have h0 : F (s,q) = 0 := sub_eq_zero.mpr (strip_fp ..)
  exact (strip_unique hβ hts (sub_eq_zero.mp (ht.trans h0))).symm

private theorem strip_abs_sub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

private theorem zero_slope {f : ℝ → ℝ} {s d : ℝ} (hs : s ∈ unitOpen)
    (h : ∀ t ∈ unitOpen, f t = 0) (hd : HasDerivAt f d s) : d = 0 :=
  hd.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun t ht => h t ht))

/-- Implicit differentiation of the transverse equilibrium condition, uniformly in the field. -/
private theorem strip_q_bounds {β δ h s : ℝ} (hstrip : |β|+|δ|≤1/4) (hs : s ∈ unitOpen) :
    let Q := stripQ β δ h
    |deriv Q s| ≤ 1/8 ∧ |deriv (deriv Q) s| ≤ 1/8 ∧ |deriv (deriv (deriv Q)) s| ≤ 1/4 := by
  let Q := stripQ β δ h
  let Q₁ := deriv Q
  let Q₂ := deriv Q₁
  let Q₃ := deriv Q₂
  let C := -2*β
  let A := fun t => stripA β δ (Q t)
  let R := fun t => Q t*(1-Q t)
  let R₁ := fun t => (1-2*Q t)*Q₁ t
  let R₂ := fun t => (1-2*Q t)*Q₂ t-2*(Q₁ t)^2
  let B := fun t => A t+t*C*Q₁ t
  let B₁ := fun t => 2*C*Q₁ t+t*C*Q₂ t
  let B₂ := fun t => 3*C*Q₂ t+t*C*Q₃ t
  have hβ : |β|≤1/4 := by linarith [abs_nonneg δ]
  have dQ t (ht : t ∈ unitOpen) : HasDerivAt Q (Q₁ t) t :=
    ((strip_smooth (δ := δ) (h := h) hβ ht).differentiableAt (by norm_num)).hasDerivAt
  have dQ₁ t (ht : t ∈ unitOpen) : HasDerivAt Q₁ (Q₂ t) t :=
    (((strip_smooth (δ := δ) (h := h) hβ ht).derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dQ₂ t (ht : t ∈ unitOpen) : HasDerivAt Q₂ (Q₃ t) t :=
    ((((strip_smooth (δ := δ) (h := h) hβ ht).derivWithin (m := 3) (by norm_num)).derivWithin
      (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dA t (ht : t ∈ unitOpen) : HasDerivAt A (C*Q₁ t) t := by
    convert ((((dQ t ht).const_mul 2).const_sub 1).const_mul β).sub_const δ using 1 <;> first | rfl | (dsimp [C]; ring)
  have dR t (ht : t ∈ unitOpen) : HasDerivAt R (R₁ t) t := by
    convert (dQ t ht).mul ((dQ t ht).const_sub 1) using 1; dsimp [R₁]; ring
  have dR₁ t (ht : t ∈ unitOpen) : HasDerivAt R₁ (R₂ t) t := by
    convert (((dQ t ht).const_mul 2).const_sub 1).mul (dQ₁ t ht) using 1; dsimp [R₂]; ring
  have dB t (ht : t ∈ unitOpen) : HasDerivAt B (B₁ t) t := by
    convert (dA t ht).add (((hasDerivAt_id t).mul_const C).mul (dQ₁ t ht)) using 1 <;> first | rfl | (dsimp [B₁]; ring)
  have dB₁ t (ht : t ∈ unitOpen) : HasDerivAt B₁ (B₂ t) t := by
    convert ((dQ₁ t ht).const_mul (2*C)).add (((hasDerivAt_id t).mul_const C).mul (dQ₂ t ht)) using 1 <;> first | rfl | (dsimp [B₂]; ring)
  have eq1 t (ht : t ∈ unitOpen) : Q₁ t+R t*B t=0 := by
    have darg := (((hasDerivAt_id t).mul (dA t ht)).const_sub h)
    have H := (Real.hasDerivAt_sigmoid _).comp t darg
    have H' : HasDerivAt Q _ t := H.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => strip_fp β δ h w)
    have he := (dQ t ht).unique H'
    change Q₁ t = Real.sigmoid (stripArg β δ h t (Q t))*(1-Real.sigmoid (stripArg β δ h t (Q t)))*_ at he
    rw [← strip_fp] at he
    dsimp only [R,B]; simp only [one_mul,id_eq] at he
    change Q₁ t = Q t*(1-Q t)*(-(A t+t*(C*Q₁ t))) at he
    linarith
  have eq2 t (ht : t ∈ unitOpen) : Q₂ t+R₁ t*B t+R t*B₁ t=0 := by
    have H := zero_slope ht eq1 ((dQ₁ t ht).add ((dR t ht).mul (dB t ht)))
    linarith
  have eq3 : Q₃ s + R₂ s*B s+2*R₁ s*B₁ s+R s*B₂ s=0 := by
    have H := zero_slope hs eq2 (((dQ₂ s hs).add ((dR₁ s hs).mul (dB s hs))).add ((dR s hs).mul (dB₁ s hs)))
    linarith
  have hq := strip_q_mem β δ h s
  change 0<Q s ∧ Q s<1 at hq
  have hr0 : 0 ≤ R s := mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le)
  have hr : |R s| ≤ 1/4 := by rw [abs_of_nonneg hr0]; dsimp [R]; nlinarith [sq_nonneg (Q s-1/2)]
  have hm : |1-2*Q s| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hc : |C| ≤ 1/2 := by dsimp [C]; rw [abs_mul]; norm_num; linarith
  have ha : |A s| ≤ 1/4 := by
    apply (strip_abs_sub _ _).trans
    rw [abs_mul]; nlinarith [mul_nonneg (abs_nonneg β) (sub_nonneg.mpr hm)]
  have hsC : |s*C| ≤ 1/2 := by rw [abs_mul,abs_of_pos hs.1]; nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) (abs_nonneg C)]
  have mulB {a b A B : ℝ} (ha : |a|≤A) (hb : |b|≤B) : |a*b|≤A*B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hbnd : |B s| ≤ 1/4+1/2*|Q₁ s| :=
    (abs_add_le ..).trans (add_le_add ha (mulB hsC le_rfl))
  have h1 : |Q₁ s| ≤ 1/8 := by
    have H := congrArg abs (show Q₁ s = -(R s*B s) by linarith [eq1 s hs])
    rw [abs_neg] at H
    linarith [mulB hr hbnd]
  have hB : |B s| ≤ 5/16 := by linarith
  have hR₁ : |R₁ s| ≤ 1/8 := (mulB hm h1).trans (by norm_num)
  have hB₁' : |B₁ s| ≤ 1/8 + 1/2*|Q₂ s| := by
    apply (abs_add_le ..).trans; apply add_le_add _ (mulB hsC le_rfl)
    exact (mulB (mulB (a := (2:ℝ)) (by norm_num : |(2:ℝ)| ≤ 2) hc) h1).trans (by norm_num)
  have h2 : |Q₂ s| ≤ 1/8 := by
    have he := congrArg abs (show Q₂ s = -(R₁ s*B s+R s*B₁ s) by linarith [eq2 s hs])
    rw [abs_neg] at he
    linarith [(abs_add_le (R₁ s*B s) (R s*B₁ s)),mulB hR₁ hB,mulB hr hB₁']
  have hB₁ : |B₁ s| ≤ 3/16 := by linarith
  have hR₂ : |R₂ s| ≤ 5/32 := by
    apply (strip_abs_sub ..).trans
    have hsq := mulB h1 h1
    rw [← sq] at hsq
    linarith [mulB hm h2,mulB (by norm_num : |(2:ℝ)|≤2) hsq]
  have hB₂ : |B₂ s| ≤ 3/16+1/2*|Q₃ s| := by
    apply (abs_add_le ..).trans; apply add_le_add _ (mulB hsC le_rfl)
    exact (mulB (mulB (by norm_num : |(3:ℝ)|≤3) hc) h2).trans (by norm_num)
  have h3 : |Q₃ s| ≤ 1/4 := by
    have he := congrArg abs (show Q₃ s = -(R₂ s*B s+2*R₁ s*B₁ s+R s*B₂ s) by linarith)
    rw [abs_neg] at he
    linarith [abs_add_le (R₂ s*B s+2*R₁ s*B₁ s) (R s*B₂ s),
      abs_add_le (R₂ s*B s) (2*R₁ s*B₁ s),mulB hR₂ hB,
      mulB (mulB (by norm_num : |(2:ℝ)|≤2) hR₁) hB₁,mulB hr hB₂]
  exact ⟨h1,h2,h3⟩

private def binE (q : ℝ) := q*Real.log q+(1-q)*Real.log (1-q)
private def logit (q : ℝ) := Real.log q-Real.log (1-q)
private def bin2 (s : ℝ) := s⁻¹+(1-s)⁻¹
private def bin3 (s : ℝ) := -(s^2)⁻¹+((1-s)^2)⁻¹
private def bin4 (s : ℝ) := 2/s^3+2/(1-s)^3

private theorem dbin {t : ℝ} (ht : t ∈ unitOpen) : HasDerivAt binE (logit t) t := by
  convert (Real.hasDerivAt_mul_log ht.1.ne').add ((Real.hasDerivAt_mul_log (sub_pos.mpr ht.2).ne').comp t
    ((hasDerivAt_id t).const_sub 1)) using 1 <;> first | rfl | (simp [logit]; ring)

private theorem dlogit {t : ℝ} (ht : t ∈ unitOpen) : HasDerivAt logit (bin2 t) t := by
  convert (Real.hasDerivAt_log ht.1.ne').sub (((hasDerivAt_id t).const_sub 1).log (sub_pos.mpr ht.2).ne') using 1 <;> first | rfl | (simp [bin2]; ring)

private theorem binary_strict {ω : ℝ} (hω : ω < 2) :
    StrictConvexOn ℝ unitOpen (fun s => binE s+ω*s*(1-s)) := by
  let f := fun s => binE s+ω*s*(1-s)
  let g := fun s => logit s+ω*(1-2*s)
  have d t (ht : t ∈ unitOpen) : HasDerivAt f (g t) t := by
    convert (dbin ht).add (((hasDerivAt_id t).const_mul ω).mul ((hasDerivAt_id t).const_sub 1)) using 1 <;>
      first | rfl | (dsimp [g]; ring)
  have d' t (ht : t ∈ unitOpen) : HasDerivAt g (bin2 t-2*ω) t := by
    convert (dlogit ht).add ((((hasDerivAt_id t).const_mul 2).const_sub 1).const_mul ω) using 1 <;>
      first | rfl | ring
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
  intro t ht
  have he : deriv f =ᶠ[nhds t] g := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => (d s hs).deriv
  change 0 < deriv (deriv f) t
  rw [he.deriv_eq,(d' t ht).deriv]
  have h1 := sub_pos.mpr ht.2
  have ht0 := ht.1
  have h4 : 4 ≤ bin2 t := by dsimp [bin2]; field_simp; nlinarith [sq_nonneg (2*t-1)]
  linarith

theorem regIsland_binary_edges :
    let p : RegParams := ⟨-4,19/10,19/10⟩
    ∀ k : Fin 3, StrictConvexOn ℝ (Set.Ioo (0:ℝ) 1)
      (fun t => regSolGmix p (![![t,1-t,0],![0,t,1-t],![1-t,0,t]] k)) := by
  dsimp only; intro k
  have h (ω : ℝ) (hω : ω<2) := binary_strict hω
  fin_cases k
  · convert h (-4) (by norm_num) using 1; funext t
    simp [regSolGmix,regPairEnergy,Fin.sum_univ_three,binE]
  · convert h (19/10) (by norm_num) using 1; funext t
    simp [regSolGmix,regPairEnergy,Fin.sum_univ_three,binE]
  · convert h (19/10) (by norm_num) using 1; funext t
    simp [regSolGmix,regPairEnergy,Fin.sum_univ_three,binE]; ring

private theorem dbin2 {t : ℝ} (ht : t ∈ unitOpen) : HasDerivAt bin2 (bin3 t) t := by
  convert (hasDerivAt_inv ht.1.ne').add ((hasDerivAt_inv (sub_pos.mpr ht.2).ne').comp t
    ((hasDerivAt_id t).const_sub 1)) using 1 <;> first | rfl | simp [bin3]

private theorem dbin3 {t : ℝ} (ht : t ∈ unitOpen) : HasDerivAt bin3 (bin4 t) t := by
  have h := (hasDerivAt_id t).const_sub 1
  convert ((((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 ht.1.ne')).neg).add
    ((h.pow 2).inv (pow_ne_zero 2 (sub_pos.mpr ht.2).ne')) using 1 <;> try rfl
  simp [bin4]; field_simp [ht.1.ne',(sub_pos.mpr ht.2).ne']

private theorem strip_dL (β δ q : ℝ) : HasDerivAt (stripL β δ) (stripA β δ q) q := by
  convert (((hasDerivAt_id q).const_mul β).mul ((hasDerivAt_id q).const_sub 1)).sub
    ((hasDerivAt_id q).const_mul δ) using 1 <;> first | rfl | (simp [stripA]; ring)

private def stripProfile (β δ h γ b d s : ℝ) :=
  let q := stripQ β δ h s
  binE s+s*(binE q-h*q)+s^2*(stripL β δ q-γ)+b*s+d

/-- After transverse minimization the longitudinal profile has positive fourth derivative. -/
private theorem strip_profile_derivatives (β δ h γ b d : ℝ) (hs : |β|+|δ|≤1/4) :
    ∃ f₁ f₂ f₃ f₄ : ℝ → ℝ, ∀ t ∈ unitOpen,
      HasDerivAt (stripProfile β δ h γ b d) (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧
      HasDerivAt f₂ (f₃ t) t ∧ HasDerivAt f₃ (f₄ t) t ∧ 0 < f₄ t := by
  let Q := stripQ β δ h
  let u := deriv Q
  let v := deriv u
  let w := deriv v
  let L := fun t => stripL β δ (Q t)-γ
  let A := fun t => stripA β δ (Q t)
  let C := -2*β
  let E := fun t => binE (Q t)-h*Q t
  let J := fun t => C*(u t)^2+A t*v t
  let K := fun t => 3*C*u t*v t+A t*w t
  refine ⟨fun t => logit t+E t+2*t*L t+b,
    fun t => bin2 t+2*L t+t*(A t*u t),
    fun t => bin3 t+3*(A t*u t)+t*J t, fun t => bin4 t+4*J t+t*K t,?_⟩
  intro t ht
  have hβ : |β|≤1/4 := by linarith [abs_nonneg δ]
  have hc := strip_smooth (δ := δ) (h := h) hβ ht
  have dq : HasDerivAt Q (u t) t := (hc.differentiableAt (by norm_num)).hasDerivAt
  have du : HasDerivAt u (v t) t := ((hc.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dv : HasDerivAt v (w t) t := (((hc.derivWithin (m := 3) (by norm_num)).derivWithin
    (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hq := strip_q_mem β δ h t
  have hlog := strip_logit β δ h t
  change logit (Q t) = h-t*A t at hlog
  have dE : HasDerivAt E (-(t*A t*u t)) t := by
    convert ((dbin hq).comp t dq).sub (dq.const_mul h) using 1 <;> try rfl
    rw [hlog]; ring
  have dL := ((strip_dL β δ (Q t)).comp t dq).sub_const γ
  change HasDerivAt L (A t*u t) t at dL
  have dA : HasDerivAt A (C*u t) t := by
    convert ((((dq.const_mul 2).const_sub 1).const_mul β).sub_const δ) using 1 <;> first | rfl | (dsimp [C]; ring)
  have dAu : HasDerivAt (fun s => A s*u s) (J t) t := by
    convert dA.mul du using 1; dsimp [J]; ring
  have dJ : HasDerivAt J (K t) t := by
    convert ((du.pow 2).const_mul C).add (dA.mul dv) using 1; dsimp [K]; ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert (((((dbin ht).add ((hasDerivAt_id t).mul dE)).add
      (((hasDerivAt_id t).pow 2).mul dL)).add ((hasDerivAt_id t).const_mul b)).add_const d) using 1 <;>
      first | rfl | (dsimp; ring)
  · convert (((dlogit ht).add dE).add (((hasDerivAt_id t).const_mul 2).mul dL)).add_const b using 1 <;>
      first | rfl | (dsimp; ring)
  · convert ((dbin2 ht).add (dL.const_mul 2)).add ((hasDerivAt_id t).mul dAu) using 1 <;>
      first | rfl | (dsimp; ring)
  · convert ((dbin3 ht).add (dAu.const_mul 3)).add ((hasDerivAt_id t).mul dJ) using 1 <;>
      first | rfl | (dsimp; ring)
  · obtain ⟨hu,hv,hw⟩ := strip_q_bounds (h := h) hs ht
    change |u t|≤1/8 at hu
    change |v t|≤1/8 at hv
    change |w t|≤1/4 at hw
    have hm : |1-2*Q t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2],by linarith [hq.1]⟩
    have ha : |A t|≤1/4 := by
      apply (strip_abs_sub ..).trans; rw [abs_mul]; nlinarith [mul_nonneg (abs_nonneg β) (sub_nonneg.mpr hm)]
    have hC : |C|≤1/2 := by dsimp [C]; rw [abs_mul]; norm_num; linarith
    have mulB {a b A B : ℝ} (ha : |a|≤A) (hb : |b|≤B) : |a*b|≤A*B := by
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    have hJ : |J t| ≤ 1/16 := by
      dsimp only [J]; rw [sq]
      exact (abs_add_le ..).trans ((add_le_add (mulB hC (mulB hu hu)) (mulB ha hv)).trans (by norm_num))
    have hK : |K t| ≤ 1/8 := by
      exact (abs_add_le ..).trans ((add_le_add (mulB (mulB (mulB (by norm_num : |(3:ℝ)|≤3) hC) hu) hv)
        (mulB ha hw)).trans (by norm_num))
    have htk := mulB (show |t|≤1 by rw [abs_of_pos ht.1]; exact ht.2.le) hK
    have ht3 : t^3 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    have ht1 := sub_pos.mpr ht.2
    have ht3' : (1-t)^3≤1 := pow_le_one₀ ht1.le (by linarith [ht.1])
    have hbase : 4 ≤ bin4 t := by
      have h1 : 2 ≤ 2/t^3 := (le_div_iff₀ (pow_pos ht.1 3)).mpr (by linarith)
      have h2 : 2 ≤ 2/(1-t)^3 := (le_div_iff₀ (pow_pos ht1 3)).mpr (by linarith)
      dsimp [bin4]; linarith
    linarith [(abs_le.mp hJ).1,(abs_le.mp htk).1]

private def stripPoint (s q : ℝ) : Comp := ![1-s,s*q,s*(1-q)]
private theorem stripPoint_mem {s q : ℝ} (hs : s ∈ unitOpen) (hq : q ∈ unitOpen) :
    stripPoint s q ∈ OpenSimplex 3 := by
  refine ⟨?_,?_⟩
  · intro i; fin_cases i
    · exact sub_pos.mpr hs.2
    · exact mul_pos hs.1 hq.1
    · exact mul_pos hs.1 (sub_pos.mpr hq.2)
  · simp [stripPoint,Fin.sum_univ_three]; ring

private theorem strip_profile_energy (a : Comp) {s : ℝ} (hs : s ∈ unitOpen) :
    let δ := p.ω12-p.ω31
    let h := a 1-a 2-δ
    let q := stripQ p.ω23 δ h s
    stripProfile p.ω23 δ h p.ω31 (p.ω31+a 0-a 2) (-a 0) s =
      regSolGmix p (stripPoint s q)-plane a (stripPoint s q) := by
  dsimp only
  let q := stripQ p.ω23 (p.ω12-p.ω31) (a 1-a 2-(p.ω12-p.ω31)) s
  have hq := strip_q_mem p.ω23 (p.ω12-p.ω31) (a 1-a 2-(p.ω12-p.ω31)) s
  rw [regSolGmix_simplex p (stripPoint_mem hs hq)]
  simp [stripProfile,binE,plane,stripPoint,Fin.sum_univ_three,stripL,
    Real.log_mul hs.1.ne' hq.1.ne',Real.log_mul hs.1.ne' (sub_pos.mpr hq.2).ne']; ring

private def splitS (x : Comp) := x 1+x 2
private theorem phase_on_profile {a x : Comp} (hs : |p.ω23|+|p.ω12-p.ω31|≤1/4)
    (hx : x ∈ OpenSimplex 3) (ha : ∀ i, regSolChemPot p x i=a i) :
    splitS x ∈ unitOpen ∧ x = stripPoint (splitS x)
      (stripQ p.ω23 (p.ω12-p.ω31) (a 1-a 2-(p.ω12-p.ω31)) (splitS x)) := by
  let s := splitS x
  let q := x 1/s
  have htotal := hx.2; rw [Fin.sum_univ_three] at htotal
  have hs0 : s ∈ unitOpen := ⟨add_pos (hx.1 1) (hx.1 2),by dsimp [s,splitS]; linarith [hx.1 0]⟩
  have hq : q ∈ unitOpen := ⟨div_pos (hx.1 1) hs0.1,(div_lt_one hs0.1).mpr (by dsimp [s,splitS]; linarith [hx.1 2])⟩
  have he : 1-q = x 2/s := by dsimp [q]; field_simp [hs0.1.ne']; dsimp [s,splitS]; ring
  have hA := ha 1; have hB := ha 2
  simp [regSolChemPot,pairGrad,hx.2] at hA hB
  have hlog : Real.log q-Real.log (1-q) = stripArg p.ω23 (p.ω12-p.ω31) (a 1-a 2-(p.ω12-p.ω31)) s q := by
    rw [he]; simp only [q, Real.log_div (hx.1 1).ne' hs0.1.ne',Real.log_div (hx.1 2).ne' hs0.1.ne',
      stripArg,stripA]
    field_simp [hs0.1.ne']
    dsimp only [s,splitS]
    rw [show x 0=1-x 1-x 2 by linarith] at hA hB
    linear_combination (norm := ring_nf) hA-hB
  have hfix := (sigmoid_logit hq).symm.trans (congrArg Real.sigmoid hlog)
  have heq := strip_unique (by linarith [abs_nonneg (p.ω12-p.ω31)] : |p.ω23|≤1/4) hs0 hfix
  refine ⟨hs0,?_⟩; change x = stripPoint s _
  rw [← heq]
  funext i; fin_cases i
  · change x 0=1-(x 1+x 2); linarith
  · change x 1=s*(x 1/s); field_simp [hs0.1.ne']
  · change x 2=s*(1-q); rw [he]; field_simp [hs0.1.ne']

private theorem rolle_between {f g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ unitOpen) (hb : b ∈ unitOpen)
    (hab : a<b) (hf : ∀ t ∈ unitOpen, HasDerivAt f (g t) t) (he : f a=f b) :
    ∃ c ∈ Set.Ioo a b, c ∈ unitOpen ∧ g c=0 := by
  have subI : Set.Icc a b ⊆ unitOpen := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
  obtain ⟨c,hc,hg⟩ := exists_hasDerivAt_eq_zero hab
    (fun t ht => (hf t (subI ht)).continuousAt.continuousWithinAt) he
    (fun t ht => hf t (subI ⟨ht.1.le,ht.2.le⟩))
  exact ⟨c,hc,subI ⟨hc.1.le,hc.2.le⟩,hg⟩

private theorem no_three_zeros {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h : ∀ t ∈ unitOpen, HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧
      HasDerivAt f₂ (f₃ t) t ∧ HasDerivAt f₃ (f₄ t) t ∧ 0 < f₄ t)
    (hn : ∀ t ∈ unitOpen, 0 ≤ f t) {a b c : ℝ}
    (ha : a ∈ unitOpen) (hb : b ∈ unitOpen) (hc : c ∈ unitOpen)
    (hab : a<b) (hbc : b<c) (hea : f a=0) (heb : f b=0) (hec : f c=0) : False := by
  have d t (ht : t ∈ unitOpen) (he : f t=0) : f₁ t=0 := by
    have hm : IsLocalMin f t := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun u hu => he ▸ hn u hu
    exact hm.hasDerivAt_eq_zero (h t ht).1
  obtain ⟨m,hm,hmi,hem⟩ := rolle_between ha hb hab (fun t ht => (h t ht).1) (hea.trans heb.symm)
  have step := fun {x y : ℝ} (hx : x ∈ unitOpen) (hy : y ∈ unitOpen) (hxy : x<y)
    (he : f₁ x=f₁ y) => rolle_between hx hy hxy (fun t ht => (h t ht).2.1) he
  obtain ⟨u,hu,hui,heu⟩ := step ha hmi hm.1 ((d a ha hea).trans hem.symm)
  obtain ⟨v,hv,hvi,hev⟩ := step hmi hb hm.2 (hem.trans (d b hb heb).symm)
  obtain ⟨w,hw,hwi,hew⟩ := step hb hc hbc ((d b hb heb).trans (d c hc hec).symm)
  obtain ⟨j,hj,hji,hej⟩ := rolle_between hui hvi (hu.2.trans hv.1) (fun t ht => (h t ht).2.2.1) (heu.trans hev.symm)
  obtain ⟨k,hk,hki,hek⟩ := rolle_between hvi hwi (hv.2.trans hw.1) (fun t ht => (h t ht).2.2.1) (hev.trans hew.symm)
  obtain ⟨l,_,hli,hel⟩ := rolle_between hji hki (hj.2.trans hk.1) (fun t ht => (h t ht).2.2.2.1) (hej.trans hek.symm)
  exact (h l hli).2.2.2.2.ne' hel

theorem regStrip_no_LLLE (hs : |p.ω23|+|p.ω12-p.ω31|≤1/4) (x y z : Fin 3 → ℝ) :
    ¬ IsThreePhaseEquilibrium (regSolChemPot p) x y z := by
  rintro ⟨hx,hy,hz,hxy,hyz,hzx,hμy,hμz,hTP⟩
  let a := regSolChemPot p x
  let δ := p.ω12-p.ω31
  let h := a 1-a 2-δ
  let F := stripProfile p.ω23 δ h p.ω31 (p.ω31+a 0-a 2) (-a 0)
  obtain ⟨f₁,f₂,f₃,f₄,hd⟩ := strip_profile_derivatives p.ω23 δ h p.ω31 (p.ω31+a 0-a 2) (-a 0) hs
  have ht w (hw : w ∈ OpenSimplex 3) : tpdFromChemPot (regSolChemPot p) w x = regSolGmix p w-plane a w := by
    simp only [tpdFromChemPot,plane,mul_sub,Finset.sum_sub_distrib,regSol_euler p hw.1]
    congr 1; apply Finset.sum_congr rfl; intro i _; exact mul_comm ..
  have hn s (hs' : s ∈ unitOpen) : 0 ≤ F s := by
    change 0 ≤ stripProfile p.ω23 δ h p.ω31 (p.ω31+a 0-a 2) (-a 0) s; rw [strip_profile_energy p a hs',← ht _ (stripPoint_mem hs' (strip_q_mem ..))]
    exact hTP _ (stripPoint_mem hs' (strip_q_mem ..))
  have H {w : Comp} (hw : w ∈ OpenSimplex 3) (he : ∀ i, regSolChemPot p w i=a i) :
      splitS w ∈ unitOpen ∧ F (splitS w) = 0 ∧
        w = stripPoint (splitS w) (stripQ p.ω23 δ h (splitS w)) := by
    obtain ⟨hws,hwq⟩ := phase_on_profile p hs hw he
    refine ⟨hws,?_,hwq⟩
    change stripProfile p.ω23 δ h p.ω31 (p.ω31+a 0-a 2) (-a 0) (splitS w) = 0
    rw [strip_profile_energy p a hws,← hwq,← regSol_euler p hw.1]
    simp only [he,plane,sub_eq_zero]
    apply Finset.sum_congr rfl; intro i _; exact mul_comm ..
  obtain ⟨hxi,ex,hxp⟩ := H hx (fun _ => rfl)
  obtain ⟨hyi,ey,hyp⟩ := H hy (fun i => (hμy i).symm)
  obtain ⟨hzi,ez,hzp⟩ := H hz (fun i => (hμz i).symm)
  have nexy : splitS x ≠ splitS y := fun he => hxy (hxp.trans (he ▸ hyp.symm))
  have neyz : splitS y ≠ splitS z := fun he => hyz (hyp.trans (he ▸ hzp.symm))
  have nezx : splitS z ≠ splitS x := fun he => hzx (hzp.trans (he ▸ hxp.symm))
  have elim := @no_three_zeros F f₁ f₂ f₃ f₄ hd hn
  rcases lt_or_gt_of_ne nexy with h1|h1 <;> rcases lt_or_gt_of_ne neyz with h2|h2 <;>
    rcases lt_or_gt_of_ne nezx with h3|h3 <;> first
    | exact elim hxi hyi hzi h1 h2 ex ey ez | exact elim hxi hzi hyi h3 h2 ex ez ey
    | exact elim hyi hxi hzi h1 h3 ey ex ez | exact elim hyi hzi hxi h2 h3 ey ez ex
    | exact elim hzi hxi hyi h3 h1 ez ex ey | exact elim hzi hyi hxi h2 h1 ez ey ex

private def regRotate (z : Comp) : Comp := ![z 1,z 2,z 0]
private def rotateParams (p : RegParams) : RegParams := ⟨p.ω23,p.ω31,p.ω12⟩

private theorem rotate_mem {z : Comp} (hz : z ∈ OpenSimplex 3) : regRotate z ∈ OpenSimplex 3 := by
  have hs := hz.2; rw [Fin.sum_univ_three] at hs
  refine ⟨?_,?_⟩
  · intro i; fin_cases i
    · exact hz.1 1
    · exact hz.1 2
    · exact hz.1 0
  · simp [regRotate,Fin.sum_univ_three]; linarith

private theorem rotate_three (z : Comp) : regRotate (regRotate (regRotate z)) = z := by
  funext i; fin_cases i <;> rfl

private theorem rotate_injective : Function.Injective regRotate := by
  intro x y he; rw [← rotate_three x,← rotate_three y,he]

private theorem rotate_mu (z : Comp) :
    regSolChemPot (rotateParams p) (regRotate z) = regRotate (regSolChemPot p z) := by
  funext i; fin_cases i <;>
    simp [regRotate,rotateParams,regSolChemPot,pairGrad,regPairEnergy,Fin.sum_univ_three,
      add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc]

private theorem rotate_tpd (z w : Comp) :
    tpdFromChemPot (regSolChemPot (rotateParams p)) (regRotate w) (regRotate z) =
      tpdFromChemPot (regSolChemPot p) w z := by
  unfold tpdFromChemPot
  rw [rotate_mu,rotate_mu]
  simp [regRotate,Fin.sum_univ_three]; ring

private theorem rotate_equilibrium {x y z : Comp} (h : IsThreePhaseEquilibrium (regSolChemPot p) x y z) :
    IsThreePhaseEquilibrium (regSolChemPot (rotateParams p)) (regRotate x) (regRotate y) (regRotate z) := by
  obtain ⟨hx,hy,hz,hxy,hyz,hzx,h₁,h₂,hTP⟩ := h
  refine ⟨rotate_mem hx,rotate_mem hy,rotate_mem hz,rotate_injective.ne hxy,rotate_injective.ne hyz,
    rotate_injective.ne hzx,?_,?_,?_⟩
  · intro i; rw [rotate_mu,rotate_mu,funext h₁]
  · intro i; rw [rotate_mu,rotate_mu,funext h₂]
  · intro w hw
    have H := hTP _ (rotate_mem (rotate_mem hw))
    rw [← rotate_tpd p,rotate_three] at H
    exact H

theorem regStrip_no_LLLE_cyclic
    (hs : |p.ω23|+|p.ω12-p.ω31|≤1/4 ∨ |p.ω31|+|p.ω23-p.ω12|≤1/4 ∨
      |p.ω12|+|p.ω31-p.ω23|≤1/4) (x y z : Fin 3 → ℝ) :
    ¬ IsThreePhaseEquilibrium (regSolChemPot p) x y z := by
  intro h
  rcases hs with hs|hs|hs
  · exact regStrip_no_LLLE p hs _ _ _ h
  · exact regStrip_no_LLLE (rotateParams p) hs _ _ _ (rotate_equilibrium p h)
  · exact regStrip_no_LLLE (rotateParams (rotateParams p)) hs _ _ _ (rotate_equilibrium _ (rotate_equilibrium p h))

/-- Values of a function and its first four derivatives as functions of the expansion variable. -/
private structure Jet where
  val : ℝ → ℝ
  d1 : ℝ → ℝ
  d2 : ℝ → ℝ
  d3 : ℝ → ℝ
  d4 : ℝ → ℝ

private def Jet.Valid (j : Jet) := ∀ᶠ t in nhds (0:ℝ),
  HasDerivAt j.val (j.d1 t) t ∧ HasDerivAt j.d1 (j.d2 t) t ∧
  HasDerivAt j.d2 (j.d3 t) t ∧ HasDerivAt j.d3 (j.d4 t) t

private theorem Jet.derivatives {j : Jet} (h : j.Valid) :
    deriv (deriv j.val) 0 = j.d2 0 ∧ deriv (deriv (deriv (deriv j.val))) 0 = j.d4 0 := by
  have e1 : deriv j.val =ᶠ[nhds 0] j.d1 := h.mono fun _ ht => ht.1.deriv
  have e2 := e1.deriv.trans (h.mono fun _ ht => ht.2.1.deriv)
  have e3 := e2.deriv.trans (h.mono fun _ ht => ht.2.2.1.deriv)
  exact ⟨e2.self_of_nhds,(e3.deriv.trans (h.mono fun _ ht => ht.2.2.2.deriv)).self_of_nhds⟩

private def Jet.const (c : ℝ) : Jet := ⟨fun _ => c,0,0,0,0⟩
private def Jet.coord : Jet := ⟨id,1,0,0,0⟩
private def Jet.add (f g : Jet) : Jet := ⟨f.val+g.val,f.d1+g.d1,f.d2+g.d2,f.d3+g.d3,f.d4+g.d4⟩
private def Jet.mul (f g : Jet) : Jet :=
  ⟨f.val*g.val,f.d1*g.val+f.val*g.d1,
   f.d2*g.val+2*f.d1*g.d1+f.val*g.d2,
   f.d3*g.val+3*f.d2*g.d1+3*f.d1*g.d2+f.val*g.d3,
   f.d4*g.val+4*f.d3*g.d1+6*f.d2*g.d2+4*f.d1*g.d3+f.val*g.d4⟩

private theorem Jet.const_valid (c : ℝ) : (Jet.const c).Valid :=
  Filter.Eventually.of_forall fun t => ⟨hasDerivAt_const t _,hasDerivAt_const t _,hasDerivAt_const t _,hasDerivAt_const t _⟩
private theorem Jet.coord_valid : Jet.coord.Valid :=
  Filter.Eventually.of_forall fun t => ⟨hasDerivAt_id t,hasDerivAt_const t _,hasDerivAt_const t _,hasDerivAt_const t _⟩

private theorem Jet.Valid.add_valid {f g : Jet} (hf : f.Valid) (hg : g.Valid) : (f.add g).Valid := by
  filter_upwards [hf,hg] with t ⟨h0,h1,h2,h3⟩ ⟨k0,k1,k2,k3⟩
  exact ⟨h0.add k0,h1.add k1,h2.add k2,h3.add k3⟩

private theorem Jet.Valid.mul_valid {f g : Jet} (hf : f.Valid) (hg : g.Valid) : (f.mul g).Valid := by
  filter_upwards [hf,hg] with t ⟨h0,h1,h2,h3⟩ ⟨k0,k1,k2,k3⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact h0.mul k0
  · convert (h1.mul k0).add (h0.mul k1) using 1 <;> first | rfl | (dsimp [Jet.mul]; ring)
  · convert ((h2.mul k0).add ((h1.const_mul 2).mul k1)).add (h0.mul k2) using 1 <;>
      first | rfl | (dsimp [Jet.mul]; ring)
  · convert (((h3.mul k0).add ((h2.const_mul 3).mul k1)).add ((h1.const_mul 3).mul k2)).add (h0.mul k3) using 1 <;>
      first | rfl | (dsimp [Jet.mul]; ring)

private def Jet.entropy (j : Jet) : Jet :=
  ⟨fun t => j.val t * Real.log (j.val t),
   fun t => (Real.log (j.val t)+1)*j.d1 t,
   fun t => (Real.log (j.val t)+1)*j.d2 t+(j.d1 t)^2/j.val t,
   fun t => (Real.log (j.val t)+1)*j.d3 t+3*j.d1 t*j.d2 t/j.val t-(j.d1 t)^3/(j.val t)^2,
   fun t => (Real.log (j.val t)+1)*j.d4 t+(4*j.d1 t*j.d3 t+3*(j.d2 t)^2)/j.val t
     -6*(j.d1 t)^2*j.d2 t/(j.val t)^2+2*(j.d1 t)^4/(j.val t)^3⟩

private theorem Jet.Valid.entropy_valid {j : Jet} (hj : j.Valid) (hx : j.val 0 ≠ 0) : j.entropy.Valid := by
  filter_upwards [hj,(hj.self_of_nhds.1.continuousAt.eventually_ne hx)] with t ⟨d0,d1,d2,d3⟩ ht
  have dl := (d0.log ht).add_const 1
  refine ⟨(Real.hasDerivAt_mul_log ht).comp t d0,?_,?_,?_⟩
  · convert dl.mul d1 using 1 <;> first | rfl | (dsimp [Jet.entropy]; ring)
  · convert (dl.mul d2).add ((d1.pow 2).div d0 ht) using 1 <;> try rfl
    dsimp [Jet.entropy]; field_simp [ht]; ring
  · convert ((dl.mul d3).add (((d1.const_mul 3).mul d2).div d0 ht)).sub
      ((d1.pow 3).div (d0.pow 2) (pow_ne_zero 2 ht)) using 1 <;> try rfl
    dsimp [Jet.entropy]; field_simp [ht]; ring

/-- Field conjugate to the total minor-component fraction on the symmetry axis. -/
def regIsoAxisField (α β s : ℝ) :=
  Real.log (s/2)-Real.log (1-s)+α*(1-2*s)+β*s/2

def regIsoRelaxedPath (α β s u t : ℝ) :=
  regSolGmix (RegParams.iso α β) (regIsoPoint (s+u*t^2) t) -
    regIsoAxisField α β s*(s+u*t^2)

/-- Varying the longitudinal coordinate by u m² gives the complete second and fourth
derivatives of the fixed-field free energy at m = 0. -/
theorem regIso_relaxed_path_derivatives (α β s u : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    deriv (deriv (regIsoRelaxedPath α β s u)) 0 = 2*regIsoC2 β s ∧
    deriv (deriv (deriv (deriv (regIsoRelaxedPath α β s u)))) 0 =
      24*(s/12+(1/2-β*s/2)*u+regIsoAxisCurvature α β s*u^2/2) := by
  let S := (Jet.const s).add ((Jet.const u).mul (Jet.coord.mul Jet.coord))
  let X := (Jet.const 1).add ((Jet.const (-1)).mul S)
  let Y := ((Jet.const (1/2)).mul S).mul ((Jet.const 1).add Jet.coord)
  let Z := ((Jet.const (1/2)).mul S).mul ((Jet.const 1).add ((Jet.const (-1)).mul Jet.coord))
  let I := (X.entropy.add Y.entropy).add Z.entropy
  let P := (I.add (((Jet.const α).mul S).mul X)).add (((Jet.const β).mul Y).mul Z)
  let G := P.add ((Jet.const (-(regIsoAxisField α β s))).mul S)
  have hG : G.Valid := by
    have c := Jet.const_valid
    have t := Jet.coord_valid
    have hS : S.Valid := (c s).add_valid ((c u).mul_valid (t.mul_valid t))
    have hX : X.Valid := (c 1).add_valid ((c (-1)).mul_valid hS)
    have hY : Y.Valid := ((c (1/2)).mul_valid hS).mul_valid ((c 1).add_valid t)
    have hZ : Z.Valid := ((c (1/2)).mul_valid hS).mul_valid ((c 1).add_valid ((c (-1)).mul_valid t))
    have eX := hX.entropy_valid (by simp [X,S,Jet.add,Jet.mul,Jet.const,Jet.coord]; linarith [hs.2])
    have eY := hY.entropy_valid (by simp [Y,S,Jet.add,Jet.mul,Jet.const,Jet.coord,hs.1.ne'])
    have eZ := hZ.entropy_valid (by simp [Z,S,Jet.add,Jet.mul,Jet.const,Jet.coord,hs.1.ne'])
    have hI : I.Valid := (eX.add_valid eY).add_valid eZ
    have hP : P.Valid := (hI.add_valid (((c _).mul_valid hS).mul_valid hX)).add_valid (((c _).mul_valid hY).mul_valid hZ)
    exact hP.add_valid ((c _).mul_valid hS)
  have hval : regIsoRelaxedPath α β s u = G.val := by
    funext t
    rw [regIsoRelaxedPath,regIso_restriction]
    dsimp [G,P,I,X,Y,Z,S,Jet.entropy,Jet.mul,Jet.add,Jet.const,Jet.coord]
    ring_nf
  rw [hval]
  obtain ⟨h2,h4⟩ := Jet.derivatives hG
  rw [h2,h4]
  dsimp [G,P,I,X,Y,Z,S,Jet.entropy,Jet.mul,Jet.add,Jet.const,Jet.coord]
  simp [regIsoAxisField,regIsoC2,regIsoAxisCurvature]
  constructor <;> field_simp [hs.1.ne',(sub_pos.mpr hs.2).ne'] <;> ring_nf
  field_simp [(sub_pos.mpr hs.2).ne']; ring

/-- The effective quartic is the attained minimum over longitudinal relaxations. -/
theorem regIso_effective_quartic (α β s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hK : 0 < regIsoAxisCurvature α β s) :
    IsLeast (Set.range (fun u => deriv (deriv (deriv (deriv (regIsoRelaxedPath α β s u)))) 0 / 24))
      (regIsoC4 α β s) := by
  have he u := (regIso_relaxed_path_derivatives α β s u hs).2
  let A := 1/2-β*s/2
  let K := regIsoAxisCurvature α β s
  have H u : deriv (deriv (deriv (deriv (regIsoRelaxedPath α β s u)))) 0 / 24 =
      regIsoC4 α β s + (K/2)*(u+A/K)^2 := by
    rw [he]; unfold regIsoC4; dsimp [A,K]; field_simp [hK.ne']; ring
  constructor
  · exact ⟨-A/K, by dsimp only; rw [H]; ring⟩
  · rintro _ ⟨u,rfl⟩; dsimp only; rw [H]; exact le_add_of_nonneg_right (mul_nonneg (by dsimp [K]; positivity) (sq_nonneg _))

theorem regTilted_parameter_interval : (18:ℝ)/7 < 11/4 ∧ (11:ℝ)/4 < 4*Real.log 2 := by
  constructor
  · norm_num
  · linarith [Real.log_two_gt_d9]

end
end PhaseEqThermo
