import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Michaelis–Menten quasi-steady-state approximation

The mass-action equations imply a linear equation for the deviation from the complex
nullcline. An interval comparison estimate bounds its transient and forced components.
-/

namespace ChemPaperLib.Biochemistry.QSSA

open Set
noncomputable section

structure MMParams where
  k1 : ℝ
  km1 : ℝ
  k2 : ℝ
  e0 : ℝ
  s0 : ℝ
  hk1 : 0 < k1
  hkm1 : 0 ≤ km1
  hk2 : 0 < k2
  he0 : 0 < e0
  hs0 : 0 < s0

namespace MMParams

variable (P : MMParams)

def K_M := (P.km1 + P.k2) / P.k1
def t_C_at (s : ℝ) := (P.k1 * (s + P.K_M))⁻¹
def t_S_at (s : ℝ) := (P.K_M + s) / (P.k2 * P.e0)
def t_C := P.t_C_at P.s0
def t_S := P.t_S_at P.s0
def sigma := P.s0 / P.K_M
def kappa := P.km1 / P.k2
def eta := P.e0 / P.K_M
def epsSS := P.e0 / (P.K_M + P.s0)

theorem K_M_pos : 0 < P.K_M := div_pos (add_pos_of_nonneg_of_pos P.hkm1 P.hk2) P.hk1

end MMParams

variable (P : MMParams)

private theorem rate_identity : P.k1 * P.K_M = P.km1 + P.k2 := by
  unfold MMParams.K_M
  field_simp [P.hk1.ne']

private theorem one_add_kappa : 1 + P.kappa = P.k1 * P.K_M / P.k2 := by
  rw [rate_identity, MMParams.kappa]
  field_simp [P.hk2.ne']
  ring

private theorem one_add_sigma : 1 + P.sigma = (P.K_M + P.s0) / P.K_M := by
  rw [MMParams.sigma, add_div, div_self P.K_M_pos.ne']

theorem epsSS_eq_eta_div : P.epsSS = P.eta / (1 + P.sigma) := by
  rw [one_add_sigma, MMParams.epsSS, MMParams.eta]
  field_simp [P.K_M_pos.ne']

private theorem local_time_ratio {s : ℝ} (hs : 0 ≤ s) :
    P.t_C_at s / P.t_S_at s = P.k2 * P.e0 / (P.k1 * (P.K_M + s) ^ 2) := by
  rw [MMParams.t_C_at, MMParams.t_S_at, add_comm s]
  field_simp [P.hk1.ne', (add_pos_of_pos_of_nonneg P.K_M_pos hs).ne', P.hk2.ne', P.he0.ne']

theorem tC_div_tS_eq : P.t_C / P.t_S = P.epsSS / ((1 + P.kappa) * (1 + P.sigma)) := by
  rw [MMParams.t_C, MMParams.t_S, local_time_ratio P P.hs0.le, one_add_kappa, one_add_sigma,
    MMParams.epsSS]
  field_simp [P.hk1.ne', P.hk2.ne', P.K_M_pos.ne', (add_pos P.K_M_pos P.hs0).ne']

private theorem parameter_factor_ge_one : 1 ≤ (1 + P.kappa) * (1 + P.sigma) := by
  have hk := div_nonneg P.hkm1 P.hk2.le
  have hs := div_nonneg P.hs0.le P.K_M_pos.le
  change 0 ≤ P.kappa at hk
  change 0 ≤ P.sigma at hs
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem tC_div_tS_le_epsSS : P.t_C / P.t_S ≤ P.epsSS := by
  rw [tC_div_tS_eq]
  exact div_le_self (div_nonneg P.he0.le (add_pos P.K_M_pos P.hs0).le)
    (parameter_factor_ge_one P)

def cQSS (s : ℝ) := P.e0 * s / (P.K_M + s)
def cQSSDeriv (s : ℝ) := P.e0 * P.K_M / (P.K_M + s) ^ 2

structure IsMMTrajectory (T : ℝ) (e s c : ℝ → ℝ) : Prop where
  initial : e 0 + c 0 = P.e0
  enzyme : ∀ t ∈ Icc 0 T, HasDerivWithinAt e
    (-P.k1 * e t * s t + (P.km1 + P.k2) * c t) (Icc 0 T) t
  substrate : ∀ t ∈ Icc 0 T, HasDerivWithinAt s
    (-P.k1 * e t * s t + P.km1 * c t) (Icc 0 T) t
  complex : ∀ t ∈ Icc 0 T, HasDerivWithinAt c
    (P.k1 * e t * s t - (P.km1 + P.k2) * c t) (Icc 0 T) t

def IsNonnegTrajectory (T : ℝ) (e s c : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, 0 ≤ e t ∧ 0 ≤ s t ∧ 0 ≤ c t

variable {P} {T t : ℝ} {e s c : ℝ → ℝ}

theorem enzyme_conservation (h : IsMMTrajectory P T e s c) (ht : t ∈ Icc 0 T) :
    e t + c t = P.e0 := by
  have hd (x) (hx : x ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => e y + c y) 0 (Icc 0 T) x := by
    convert (h.enzyme x hx).add (h.complex x hx) using 1
    ring
  rw [← h.initial]
  simpa [sub_eq_zero] using (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht

theorem substrate_plus_complex_antitone (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) : AntitoneOn (fun x => s x + c x) (Icc 0 T) := by
  have hd (x) (hx : x ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => s y + c y) (-P.k2 * c x) (Icc 0 T) x := by
    convert (h.substrate x hx).add (h.complex x hx) using 1
    ring
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.hk2.le)
      (hn x (interior_subset hx)).2.2)

theorem substrate_plus_complex_le_initial (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) (ht : t ∈ Icc 0 T) : s t + c t ≤ s 0 + c 0 :=
  substrate_plus_complex_antitone h hn (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem invariant_box_bounds (h : IsMMTrajectory P T e s c) (hn : IsNonnegTrajectory T e s c)
    (hs : s 0 = P.s0) (hc : c 0 = 0) (ht : t ∈ Icc 0 T) :
    s t ∈ Icc 0 P.s0 ∧ c t ∈ Icc 0 P.e0 := by
  obtain ⟨he, hst, hct⟩ := hn t ht
  have hmass := substrate_plus_complex_le_initial h hn ht
  rw [hs, hc, add_zero] at hmass
  exact ⟨⟨hst, by linarith⟩, hct, by linarith [enzyme_conservation h ht]⟩

variable (P) {x : ℝ}

theorem cQSS_nonneg (hx : 0 ≤ x) : 0 ≤ cQSS P x :=
  div_nonneg (mul_nonneg P.he0.le hx) (add_nonneg P.K_M_pos.le hx)

theorem cQSS_lt_e0 (hx : 0 ≤ x) : cQSS P x < P.e0 := by
  apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg P.K_M_pos hx)).mpr
  nlinarith [mul_pos P.he0 P.K_M_pos]

theorem cQSS_strictMonoOn : StrictMonoOn (cQSS P) (Ici 0) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff₀ (add_pos_of_pos_of_nonneg P.K_M_pos hx)
    (add_pos_of_pos_of_nonneg P.K_M_pos hy)).mpr
  nlinarith [mul_pos (mul_pos P.he0 P.K_M_pos) (sub_pos.mpr hxy)]

theorem hasDerivAt_cQSS (hx : 0 ≤ x) : HasDerivAt (cQSS P) (cQSSDeriv P x) x := by
  have hK := (add_pos_of_pos_of_nonneg P.K_M_pos hx).ne'
  apply (((hasDerivAt_id x).const_mul P.e0).fun_div
    ((hasDerivAt_id x).const_add P.K_M) hK).congr_deriv
  simp only [id_eq, mul_one, cQSSDeriv]
  ring

theorem cQSS_deriv_le (hx : 0 ≤ x) : 0 < cQSSDeriv P x ∧ cQSSDeriv P x ≤ P.e0 / P.K_M := by
  have hK := add_pos_of_pos_of_nonneg P.K_M_pos hx
  refine ⟨div_pos (mul_pos P.he0 P.K_M_pos) (sq_pos_of_pos hK), ?_⟩
  apply (div_le_div_iff₀ (sq_pos_of_pos hK) P.K_M_pos).mpr
  calc
    _ = P.e0 * P.K_M ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr <;> linarith [P.K_M_pos]) P.he0.le

theorem cQSS_nullcline (hx : 0 ≤ x) :
    P.k1 * (P.e0 - cQSS P x) * x - (P.km1 + P.k2) * cQSS P x = 0 := by
  rw [← rate_identity, cQSS]
  field_simp [(add_pos_of_pos_of_nonneg P.K_M_pos hx).ne']
  ring

/-- Coefficient of the linear relaxation of the complex residual. -/
def mu (x : ℝ) := P.k1 * (x + P.K_M) + cQSSDeriv P x * (P.k1 * x + P.km1)

/-- Forcing of the complex residual along the moving nullcline. -/
def drift (x : ℝ) := P.k2 * cQSSDeriv P x * cQSS P x

theorem relaxation_rate_le_mu (hx : 0 ≤ x) : P.k1 * (x + P.K_M) ≤ mu P x :=
  le_add_of_nonneg_right (mul_nonneg (cQSS_deriv_le P hx).1.le
    (add_nonneg (mul_nonneg P.hk1.le hx) P.hkm1))

theorem drift_nonneg (hx : 0 ≤ x) : 0 ≤ drift P x :=
  mul_nonneg (mul_nonneg P.hk2.le (cQSS_deriv_le P hx).1.le) (cQSS_nonneg P hx)

theorem hasDerivWithinAt_qssaResidual (h : IsMMTrajectory P T e s c) (ht : t ∈ Icc 0 T)
    (hs : 0 ≤ s t) : HasDerivWithinAt (fun y => c y - cQSS P (s y))
      (-(mu P (s t)) * (c t - cQSS P (s t)) + drift P (s t)) (Icc 0 T) t := by
  have he : e t = P.e0 - c t := by linarith [enzyme_conservation h ht]
  apply ((h.complex t ht).sub ((hasDerivAt_cQSS P hs).comp_hasDerivWithinAt t
    (h.substrate t ht))).congr_deriv
  rw [he, mu, drift]
  have hn := cQSS_nullcline P hs
  rw [← rate_identity P] at hn ⊢
  linear_combination (cQSSDeriv P (s t) + 1) * hn +
    (cQSSDeriv P (s t) * cQSS P (s t)) * (rate_identity P)

/-- Comparison with an exponentially decaying barrier. Only the part of the trajectory
above the barrier needs a sign on its weighted derivative. -/
theorem exp_decay_of_deriv_le_neg_mul {u du μ : ℝ → ℝ} {L : ℝ}
    (hd : ∀ x ∈ Icc 0 T, HasDerivWithinAt u (du x) (Icc 0 T) x)
    (hine : ∀ x ∈ Icc 0 T, du x ≤ -(μ x) * u x)
    (hL : ∀ x ∈ Icc 0 T, L ≤ μ x) (ht : t ∈ Icc 0 T) :
    u t ≤ max (u 0) 0 * Real.exp (-L * t) := by
  let w (x : ℝ) := Real.exp (L * x) * u x
  let B := max (u 0) 0
  have hw (x) (hx : x ∈ Icc 0 T) : HasDerivWithinAt w
      (Real.exp (L * x) * (L * u x + du x)) (Icc 0 T) x := by
    apply ((((hasDerivAt_id x).const_mul L).exp.hasDerivWithinAt).mul (hd x hx)).congr_deriv
    simp only [id_eq, mul_one]
    ring
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hwle : w t ≤ B := by
    let S := Icc 0 t ∩ w ⁻¹' Iic B
    have hclosed : IsClosed S :=
      (show ContinuousOn w (Icc 0 t) from fun x hx =>
        ((hw x (hsub hx)).mono hsub).continuousWithinAt).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
    have hzero : 0 ∈ S := ⟨left_mem_Icc.mpr ht.1, by simp [w, B]⟩
    have hbdd : BddAbove S := ⟨t, fun _ hx => hx.1.2⟩
    obtain ⟨hr, hrB⟩ := hclosed.csSup_mem ⟨0, hzero⟩ hbdd
    have hsegment : Icc (sSup S) t ⊆ Icc 0 T := Icc_subset_Icc hr.1 ht.2
    have hinner (x) (hx : x ∈ Ioo (sSup S) t) : HasDerivAt w
        (Real.exp (L * x) * (L * u x + du x)) x :=
      ((hw x (hsegment (Ioo_subset_Icc_self hx))).mono hsegment).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have hanti : AntitoneOn w (Icc (sSup S) t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => ((hw x (hsegment hx)).mono hsegment).continuousWithinAt)
      · rw [interior_Icc]
        exact fun x hx => (hinner x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have hxT := hsegment (Ioo_subset_Icc_self hx)
        have hwpos : B < w x := by
          by_contra! hxB
          exact hx.1.not_ge (le_csSup hbdd (show x ∈ S from ⟨⟨hxT.1, hx.2.le⟩, hxB⟩))
        have hu : 0 ≤ u x := by
          by_contra! hneg
          exact hwpos.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg.le).trans
            (le_max_right (u 0) 0))
        rw [(hinner x hx).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        linarith [hine x hxT, mul_le_mul_of_nonneg_right (hL x hxT) hu]
    exact (hanti (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2).trans hrB
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hwle

/-- Error contributed by the motion of the nullcline at a given substrate floor. -/
def driftBound (sMin : ℝ) := P.e0 / 4 * (P.t_C_at sMin / P.t_S_at sMin)

theorem driftBound_eq {a : ℝ} (ha : 0 ≤ a) :
    driftBound P a = P.k2 * P.e0 ^ 2 / (4 * P.k1 * (P.K_M + a) ^ 2) := by
  rw [driftBound, local_time_ratio P ha]
  field_simp [P.hk1.ne', (add_pos_of_pos_of_nonneg P.K_M_pos ha).ne']

private theorem driftBound_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ driftBound P a := by
  rw [driftBound_eq P ha]
  exact div_nonneg (mul_nonneg P.hk2.le (sq_nonneg _))
    (mul_nonneg (by linarith [P.hk1]) (sq_nonneg _))

private theorem driftBound_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    driftBound P b ≤ driftBound P a := by
  rw [driftBound_eq P ha, driftBound_eq P (ha.trans hab)]
  apply div_le_div_of_nonneg_left (mul_nonneg P.hk2.le (sq_nonneg _))
    (mul_pos (by linarith [P.hk1]) (sq_pos_of_pos (add_pos_of_pos_of_nonneg P.K_M_pos ha)))
  gcongr <;> linarith [P.hk1, P.K_M_pos]

theorem drift_domination {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    drift P x ≤ P.k1 * (P.K_M + x) * driftBound P a ∧
      P.k1 * (P.K_M + x) * driftBound P a ≤ mu P x * driftBound P a := by
  have hx := ha.trans hax
  have hK := add_pos_of_pos_of_nonneg P.K_M_pos hx
  have hquad : 4 * P.K_M * x ≤ (P.K_M + x) ^ 2 := by nlinarith [sq_nonneg (P.K_M - x)]
  constructor
  · calc
      drift P x ≤ P.k1 * (P.K_M + x) * driftBound P x := by
        rw [drift, cQSSDeriv, cQSS, driftBound_eq P hx]
        field_simp [P.hk1.ne', hK.ne', hK, P.hk1]
        nlinarith only [mul_le_mul_of_nonneg_left hquad (mul_nonneg P.hk2.le (sq_nonneg P.e0))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (driftBound_antitone P ha hax) (mul_pos P.hk1 hK).le
  · rw [add_comm P.K_M x]
    exact mul_le_mul_of_nonneg_right (relaxation_rate_le_mu P hx) (driftBound_nonneg P ha)

/-- Two one-sided bounds retain the sign of the initial error. Their common absolute
envelope uses the local fast-to-slow time-scale ratio at the substrate floor. -/
theorem qssa_error_bound_of_substrate_floor (h : IsMMTrajectory P T e s c) {a : ℝ}
    (ha : 0 ≤ a) (hfloor : ∀ y ∈ Icc 0 T, a ≤ s y) (ht : t ∈ Icc 0 T) :
    let z := fun y => c y - cQSS P (s y)
    let E := Real.exp (-(P.k1 * (P.K_M + a)) * t);
    -(max (-(z 0)) 0) * E ≤ z t ∧
      z t ≤ driftBound P a + max (z 0 - driftBound P a) 0 * E ∧
      |z t| ≤ |z 0| * E + driftBound P a := by
  let z := fun y => c y - cQSS P (s y)
  let L := P.k1 * (P.K_M + a)
  let M := driftBound P a
  let E := Real.exp (-L * t)
  let μ := fun y => mu P (s y)
  let g := fun y => drift P (s y)
  let dz := fun y => -(μ y) * z y + g y
  have hd (y) (hy : y ∈ Icc 0 T) : HasDerivWithinAt z (dz y) (Icc 0 T) y :=
    hasDerivWithinAt_qssaResidual P h hy (ha.trans (hfloor y hy))
  have hL (y) (hy : y ∈ Icc 0 T) : L ≤ μ y := calc
    L ≤ P.k1 * (P.K_M + s y) := mul_le_mul_of_nonneg_left
      (add_le_add_right (hfloor y hy) _) P.hk1.le
    _ ≤ μ y := by rw [add_comm P.K_M]; exact relaxation_rate_le_mu P (ha.trans (hfloor y hy))
  have hlow : -z t ≤ max (-z 0) 0 * E :=
    exp_decay_of_deriv_le_neg_mul (u := fun y => -z y) (du := fun y => -dz y) (μ := μ) (L := L)
      (fun y hy => (hd y hy).neg)
      (fun y hy => by dsimp only [dz, g]; linarith only [drift_nonneg P (ha.trans (hfloor y hy))]) hL ht
  have hupp : z t - M ≤ max (z 0 - M) 0 * E :=
    exp_decay_of_deriv_le_neg_mul (u := fun y => z y - M) (du := dz) (μ := μ) (L := L)
      (fun y hy => (hd y hy).sub_const M)
      (fun y hy => by
        obtain ⟨h₁, h₂⟩ := drift_domination P ha (hfloor y hy)
        change -(μ y) * z y + g y ≤ -(μ y) * (z y - M)
        have hg : g y ≤ μ y * M := h₁.trans h₂
        linarith only [hg]) hL ht
  have hM : 0 ≤ M := driftBound_nonneg P ha
  have hE : 0 ≤ E := (Real.exp_pos _).le
  change -(max (-z 0) 0) * E ≤ z t ∧ z t ≤ M + max (z 0 - M) 0 * E ∧
    |z t| ≤ |z 0| * E + M
  refine ⟨by linarith only [hlow], by linarith only [hupp], abs_le.mpr ⟨?_, ?_⟩⟩
  · have hm : max (-z 0) 0 ≤ |z 0| := max_le (neg_le_abs _) (abs_nonneg _)
    linarith only [hlow, hM, mul_le_mul_of_nonneg_right hm hE]
  · have hm : max (z 0 - M) 0 ≤ |z 0| := max_le (by linarith only [hM, le_abs_self (z 0)]) (abs_nonneg _)
    linarith only [hupp, mul_le_mul_of_nonneg_right hm hE]

theorem qssa_error_bound_global (h : IsMMTrajectory P T e s c)
    (hs : ∀ y ∈ Icc 0 T, 0 ≤ s y) (ht : t ∈ Icc 0 T) :
    |c t - cQSS P (s t)| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-(P.km1 + P.k2) * t) +
      P.e0 / (4 * (1 + P.kappa)) * P.eta := by
  have hM : driftBound P 0 = P.e0 / (4 * (1 + P.kappa)) * P.eta := by
    rw [driftBound_eq P le_rfl, add_zero, one_add_kappa, MMParams.eta]
    field_simp [P.hk1.ne', P.hk2.ne', P.K_M_pos.ne']
  simpa only [add_zero, rate_identity, hM] using
    (qssa_error_bound_of_substrate_floor P h le_rfl hs ht).2.2

private theorem segel_slemrod_drift {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    driftBound P (α * P.s0) ≤
      P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS := by
  have hK := add_pos P.K_M_pos P.hs0
  have hf : α * (P.K_M + P.s0) ≤ P.K_M + α * P.s0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hα₁) P.K_M_pos.le]
  rw [driftBound_eq P (mul_pos hα P.hs0).le]
  calc
    _ ≤ P.k2 * P.e0 ^ 2 / (4 * P.k1 * (α * (P.K_M + P.s0)) ^ 2) := by
      apply div_le_div_of_nonneg_left (mul_nonneg P.hk2.le (sq_nonneg _))
        (mul_pos (by linarith [P.hk1]) (sq_pos_of_pos (mul_pos hα hK)))
      gcongr
      linarith [P.hk1]
    _ = _ := by
      rw [one_add_kappa, one_add_sigma, MMParams.epsSS]
      field_simp [P.hk1.ne', P.hk2.ne', P.K_M_pos.ne', hα.ne', hK.ne']

theorem qssa_error_bound_segel_slemrod (h : IsMMTrajectory P T e s c) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hs : ∀ y ∈ Icc 0 T, α * P.s0 ≤ s y) (ht : t ∈ Icc 0 T) :
    |c t - cQSS P (s t)| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-(P.k1 * (P.K_M + α * P.s0)) * t) +
      P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS :=
  (qssa_error_bound_of_substrate_floor P h (mul_pos hα P.hs0).le hs ht).2.2.trans
    (add_le_add_right (segel_slemrod_drift P hα hα₁) _)

theorem segel_slemrod_drift_term_le {α : ℝ} (hα : 0 < α) :
    P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS ≤
      P.e0 / (4 * α ^ 2) * P.epsSS := by
  have hd : 0 < 4 * α ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hα)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg P.he0.le (add_pos P.K_M_pos P.hs0).le)
  apply div_le_div_of_nonneg_left P.he0.le hd
  rw [mul_assoc (4 * α ^ 2)]
  exact le_mul_of_one_le_right hd.le (parameter_factor_ge_one P)

end
end ChemPaperLib.Biochemistry.QSSA
