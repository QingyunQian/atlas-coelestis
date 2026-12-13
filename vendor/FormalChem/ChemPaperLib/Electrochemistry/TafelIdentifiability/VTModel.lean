import ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.VTModel

open ChemPaperLib.SurfaceAndCatalysis Foundations Filter
open scoped Topology

noncomputable section

structure VTParams where
  k1p0 : ℝ
  k1m0 : ℝ
  kT : ℝ
  β1 : ℝ
  f : ℝ
  k1p0_pos : 0 < k1p0
  k1m0_pos : 0 < k1m0
  kT_pos : 0 < kT
  β1_pos : 0 < β1
  β1_lt_one : β1 < 1
  f_pos : 0 < f

def vtK1p (p : VTParams) := bvForward p.k1p0 p.β1 p.f

def vtK1m (p : VTParams) := bvReverse p.k1m0 p.β1 p.f

def vtBalanceResidual (p : VTParams) (c η θ : ℝ) : ℝ :=
  c * vtK1p p η * (1 - θ) - vtK1m p η * θ - 2 * p.kT * θ ^ 2

def vtSteadyTheta (p : VTParams) (c η : ℝ) : ℝ :=
  let a := c * vtK1p p η
  let b := vtK1m p η
  2 * a / ((a + b) + Real.sqrt ((a + b) ^ 2 + 8 * p.kT * a))

def vtSteadyCurrent (p : VTParams) (c η : ℝ) : ℝ :=
  2 * p.kT * (vtSteadyTheta p c η) ^ 2

private theorem forward_pos (p : VTParams) (η : ℝ) : 0 < vtK1p p η :=
  bvForward_pos p.k1p0_pos _ _ _

private theorem reverse_pos (p : VTParams) (η : ℝ) : 0 < vtK1m p η :=
  bvReverse_pos p.k1m0_pos _ _ _

variable (p : VTParams) {c : ℝ} (hc : 0 < c) (η : ℝ)

private theorem quadratic_root {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    let t := 2 * a / (a + b + Real.sqrt ((a + b) ^ 2 + 8 * k * a))
    0 < t ∧ a * (1 - t) - b * t - 2 * k * t ^ 2 = 0 := by
  let s := Real.sqrt ((a + b) ^ 2 + 8 * k * a)
  have hs : s ^ 2 = (a + b) ^ 2 + 8 * k * a := Real.sq_sqrt (by positivity)
  have hden : 0 < a + b + s := add_pos_of_pos_of_nonneg (add_pos ha hb) (Real.sqrt_nonneg _)
  dsimp only
  change 0 < 2 * a / (a + b + s) ∧ _
  refine ⟨div_pos (by positivity) hden, ?_⟩
  change a * (1 - 2 * a / (a + b + s)) - b * (2 * a / (a + b + s)) -
    2 * k * (2 * a / (a + b + s)) ^ 2 = 0
  field_simp [hden.ne']
  linear_combination a * hs

include hc

theorem vtSteadyTheta_solves_balance :
    vtBalanceResidual p c η (vtSteadyTheta p c η) = 0 :=
  (quadratic_root (mul_pos hc (forward_pos p η)) (reverse_pos p η) p.kT_pos).2

theorem vtSteadyTheta_mem_Ioo : vtSteadyTheta p c η ∈ Set.Ioo 0 1 := by
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have ht : 0 < vtSteadyTheta p c η := (quadratic_root ha hb p.kT_pos).1
  have he := vtSteadyTheta_solves_balance p hc η
  unfold vtBalanceResidual at he
  refine ⟨ht, ?_⟩
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h),
    mul_pos hb ht, mul_nonneg (by linarith [p.kT_pos] : 0 ≤ 2 * p.kT) (sq_nonneg (vtSteadyTheta p c η))]

theorem vtSteadyTheta_openSimplex :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => vtSteadyTheta p c η)) := by
  obtain ⟨hl, hu⟩ := vtSteadyTheta_mem_Ioo p hc η
  apply (withVacancy_open_iff _).2
  exact ⟨fun _ => hl, by simpa [vacancy] using sub_pos.mpr hu⟩

theorem vtSteadyTheta_unique {θ : ℝ} (hθ : 0 ≤ θ) (hbal : vtBalanceResidual p c η θ = 0) :
    θ = vtSteadyTheta p c η := by
  have he := vtSteadyTheta_solves_balance p hc η
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have ht := (vtSteadyTheta_mem_Ioo p hc η).1
  have hk := p.kT_pos
  unfold vtBalanceResidual at he hbal
  have h : (θ - vtSteadyTheta p c η) *
      (c * vtK1p p η + vtK1m p η + 2 * p.kT * (θ + vtSteadyTheta p c η)) = 0 := by
    linear_combination he - hbal
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

theorem vtSteadyCurrent_pos : 0 < vtSteadyCurrent p c η :=
  mul_pos (mul_pos (by norm_num) p.kT_pos) (pow_pos (vtSteadyTheta_mem_Ioo p hc η).1 _)

omit hc

private theorem hasDerivAt_forward :
    HasDerivAt (fun x => c * vtK1p p x) (p.β1 * p.f * (c * vtK1p p η)) η := by
  apply (((hasDerivAt_const_mul (x := η) (p.β1 * p.f)).exp.const_mul p.k1p0).const_mul c).congr_deriv
  unfold vtK1p bvForward
  ring

private theorem hasDerivAt_reverse :
    HasDerivAt (vtK1m p) (-(1 - p.β1) * p.f * vtK1m p η) η := by
  apply ((hasDerivAt_const_mul (x := η) (-(1 - p.β1) * p.f)).exp.const_mul p.k1m0).congr_deriv
  unfold vtK1m bvReverse
  ring

include hc

theorem hasDerivAt_vtSteadyTheta :
    let θ := vtSteadyTheta p c η
    HasDerivAt (vtSteadyTheta p c)
      (p.f * (p.β1 * c * vtK1p p η * (1 - θ) + (1 - p.β1) * vtK1m p η * θ) /
        (4 * p.kT * θ + c * vtK1p p η + vtK1m p η)) η := by
  dsimp only
  let t := vtSteadyTheta p c
  let a := fun x => c * vtK1p p x
  let b := vtK1m p
  have ha := hasDerivAt_forward (c := c) p η
  have hb := hasDerivAt_reverse p η
  have hA : 0 < a η := mul_pos hc (forward_pos p η)
  have hB : 0 < b η := reverse_pos p η
  have hk := p.kT_pos
  have ht : 0 < t η := (vtSteadyTheta_mem_Ioo p hc η).1
  have hd : DifferentiableAt ℝ t η := by
    have hsum : DifferentiableAt ℝ (fun x => a x + b x) η :=
      ha.differentiableAt.add hb.differentiableAt
    have hdisc := (hsum.pow 2).add (ha.differentiableAt.const_mul (8 * p.kT))
    apply (ha.differentiableAt.const_mul 2).div (hsum.add (hdisc.sqrt ?_)) ?_
    · change (a η + b η) ^ 2 + 8 * p.kT * a η ≠ 0
      positivity
    · change a η + b η + Real.sqrt _ ≠ 0
      positivity
  have hres := (((ha.mul (hd.hasDerivAt.const_sub 1)).sub (hb.mul hd.hasDerivAt)).sub
    ((hd.hasDerivAt.pow 2).const_mul (2 * p.kT)))
  have hzero : (fun x => a x * (1 - t x) - b x * t x - 2 * p.kT * t x ^ 2) = fun _ => 0 :=
    funext (vtSteadyTheta_solves_balance p hc)
  change HasDerivAt (fun x => a x * (1 - t x) - b x * t x - 2 * p.kT * t x ^ 2) _ η at hres
  rw [hzero] at hres
  have he := hres.unique (hasDerivAt_const η (0 : ℝ))
  apply hd.hasDerivAt.congr_deriv
  apply (eq_div_iff (show 4 * p.kT * t η + a η + b η ≠ 0 by positivity)).2
  dsimp only [t, a, b] at *
  linear_combination -he

theorem apparentAlpha_vtSteadyCurrent :
    let θ := vtSteadyTheta p c η
    apparentAlpha p.f (vtSteadyCurrent p c) η =
      2 * (p.β1 * c * vtK1p p η * (1 - θ) + (1 - p.β1) * vtK1m p η * θ) /
        (θ * (4 * p.kT * θ + c * vtK1p p η + vtK1m p η)) := by
  dsimp only
  have ht := hasDerivAt_vtSteadyTheta p hc η
  have h := (ht.pow 2).const_mul (2 * p.kT)
  have hθ := (vtSteadyTheta_mem_Ioo p hc η).1
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have hk := p.kT_pos
  have hf := p.f_pos
  change HasDerivAt (vtSteadyCurrent p c) _ η at h
  rw [apparentAlpha_eq_of_hasDerivAt h, vtSteadyCurrent]
  field_simp
  ring

omit hc

def vtQETheta (K0 c f η : ℝ) : ℝ :=
  LangmuirIsotherm.coverage (K0 * Real.exp (f * η)) c

def vtQECurrent (kT K0 c f η : ℝ) : ℝ :=
  2 * kT * (vtQETheta K0 c f η) ^ 2

theorem vtQETheta_eq_of_site_balance {θ : ℝ}
    (hbal : c * vtK1p p η * (1 - θ) = vtK1m p η * θ) :
    θ = vtQETheta (p.k1p0 / p.k1m0) c p.f η := by
  have h := LangmuirIsotherm.coverage_eq_of_site_balance (reverse_pos p η).ne'
    (show θ + (1 - θ) = 1 by ring) (by simpa only [mul_comm c (vtK1p p η)] using hbal)
  simpa only [LangmuirIsotherm.langmuirK, vtK1p, vtK1m, bv_ratio, vtQETheta] using h

private theorem hasDerivAt_qe_current {z : ℝ → ℝ} {x d k : ℝ} (hz : HasDerivAt z d x)
    (h : 0 < z x) :
    HasDerivAt (fun u => 2 * k * (z u / (1 + z u)) ^ 2)
      (2 * k * 2 * (z x / (1 + z x)) * d / (1 + z x) ^ 2) x := by
  have hd := hz.fun_div (hz.const_add 1) (show 1 + z x ≠ 0 by positivity)
  apply ((hd.pow 2).const_mul (2 * k)).congr_deriv
  ring

section QuasiEquilibrium

variable {kT K0 f : ℝ} (hk : 0 < kT) (hK : 0 < K0) (hf : 0 < f)
include hk hK hc

include hf in
theorem apparentAlpha_vtQECurrent :
    apparentAlpha f (vtQECurrent kT K0 c f) η = 2 * (1 - vtQETheta K0 c f η) := by
  have he := (((hasDerivAt_const_mul (x := η) f).exp.const_mul K0).mul_const c)
  have hz := hasDerivAt_qe_current (k := kT) he (mul_pos (mul_pos hK (Real.exp_pos _)) hc)
  change HasDerivAt (vtQECurrent kT K0 c f) _ η at hz
  rw [apparentAlpha_eq_of_hasDerivAt hz]
  unfold vtQECurrent vtQETheta LangmuirIsotherm.coverage
  have := Real.exp_pos (f * η)
  field_simp
  ring

theorem reactionOrder_vtQECurrent :
    reactionOrder (fun x y => vtQECurrent kT K0 x f y) c η = 2 * (1 - vtQETheta K0 c f η) := by
  have he := hasDerivAt_const_mul (x := c) (K0 * Real.exp (f * η))
  have hz := hasDerivAt_qe_current (k := kT) he (mul_pos (mul_pos hK (Real.exp_pos _)) hc)
  rw [reactionOrder_eq_of_hasDerivAt hz]
  unfold vtQECurrent vtQETheta LangmuirIsotherm.coverage
  have := Real.exp_pos (f * η)
  field_simp
  ring

omit hk in
private theorem qe_at_activity {z : ℝ} (hz : 0 < z) (hf : 0 < f) :
    vtQETheta K0 c f ((Real.log z - Real.log (c * K0)) / f) = z / (1 + z) := by
  unfold vtQETheta LangmuirIsotherm.coverage
  have hη : f * ((Real.log z - Real.log (c * K0)) / f) = Real.log z - Real.log (c * K0) := by
    field_simp [hf.ne']
  rw [hη, Real.exp_sub, Real.exp_log hz, Real.exp_log (mul_pos hc hK)]
  rw [show K0 * (z / (c * K0)) * c = z by field_simp]

include hf

theorem vtQETheta_eq_half_at :
    let η₀ := -Real.log (c * K0) / f
    vtQETheta K0 c f η₀ = 1 / 2 ∧ apparentAlpha f (vtQECurrent kT K0 c f) η₀ = 1 := by
  dsimp only
  have h := qe_at_activity (c := c) (K0 := K0) (z := 1) hc hK (by norm_num) hf
  norm_num at h
  rw [apparentAlpha_vtQECurrent hc _ hk hK hf, h]
  norm_num

theorem vtQETheta_eq_quarter_at :
    let η₀ := (Real.log (1 / 3) - Real.log (c * K0)) / f
    vtQETheta K0 c f η₀ = 1 / 4 ∧ apparentAlpha f (vtQECurrent kT K0 c f) η₀ = 3 / 2 := by
  dsimp only
  have h := qe_at_activity (c := c) (K0 := K0) (z := 1 / 3) hc hK (by norm_num) hf
  norm_num at h
  rw [apparentAlpha_vtQECurrent hc _ hk hK hf, h]
  norm_num

end QuasiEquilibrium

include hc

private theorem qe_eq_rate_fraction :
    vtQETheta (p.k1p0 / p.k1m0) c p.f η = c * vtK1p p η / (c * vtK1p p η + vtK1m p η) := by
  symm
  apply vtQETheta_eq_of_site_balance
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  field_simp
  ring

private theorem qe_difference :
    vtQETheta (p.k1p0 / p.k1m0) c p.f η - vtSteadyTheta p c η =
      2 * p.kT * (vtSteadyTheta p c η) ^ 2 / (c * vtK1p p η + vtK1m p η) := by
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have he := vtSteadyTheta_solves_balance p hc η
  unfold vtBalanceResidual at he
  rw [qe_eq_rate_fraction p hc η]
  field_simp
  linear_combination he

theorem vtSteadyTheta_lt_qe :
    vtSteadyTheta p c η < vtQETheta (p.k1p0 / p.k1m0) c p.f η := by
  apply sub_pos.mp
  rw [qe_difference p hc η]
  exact div_pos (vtSteadyCurrent_pos p hc η) (add_pos (mul_pos hc (forward_pos p η)) (reverse_pos p η))

theorem vtSteadyTheta_qe_error_bound :
    vtQETheta (p.k1p0 / p.k1m0) c p.f η - vtSteadyTheta p c η ≤
      2 * p.kT / (c * vtK1p p η + vtK1m p η) := by
  rw [qe_difference p hc η]
  obtain ⟨hl, hu⟩ := vtSteadyTheta_mem_Ioo p hc η
  apply div_le_div_of_nonneg_right _ (add_pos (mul_pos hc (forward_pos p η)) (reverse_pos p η)).le
  apply mul_le_of_le_one_right (by linarith [p.kT_pos])
  exact pow_le_one₀ hl.le hu.le

/-- Eliminate the forward vacancy flux using the coupled balance. -/
private theorem steadyAlpha_eq_rate_fraction :
    let θ := vtSteadyTheta p c η
    apparentAlpha p.f (vtSteadyCurrent p c) η =
      2 * (vtK1m p η + 2 * p.β1 * p.kT * θ) /
        (4 * p.kT * θ + c * vtK1p p η + vtK1m p η) := by
  dsimp only
  rw [apparentAlpha_vtSteadyCurrent p hc η]
  have ht := (vtSteadyTheta_mem_Ioo p hc η).1
  have he := vtSteadyTheta_solves_balance p hc η
  unfold vtBalanceResidual at he
  rw [← div_div]
  congr 1
  apply (div_eq_iff ht.ne').2
  linear_combination 2 * p.β1 * he

private theorem forward_tendsto : Tendsto (fun x => c * vtK1p p x) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos hc).2 ((tendsto_const_mul_atTop_of_pos p.k1p0_pos).2
    (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (mul_pos p.β1_pos p.f_pos)).2
      tendsto_id)))

omit hc in
private theorem reverse_tendsto : Tendsto (vtK1m p) atTop (𝓝 0) := by
  have h : -(1 - p.β1) * p.f < 0 := mul_neg_of_neg_of_pos (by linarith [p.β1_lt_one]) p.f_pos
  have e := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg h).2
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  change Tendsto (fun x : ℝ => p.k1m0 * Real.exp (-(1 - p.β1) * p.f * x)) atTop (𝓝 0)
  simpa only [Function.comp_apply, id_eq, mul_zero] using e.const_mul p.k1m0

private theorem sum_tendsto : Tendsto (fun x => c * vtK1p p x + vtK1m p x) atTop atTop :=
  tendsto_atTop_mono (fun x => le_add_of_nonneg_right (reverse_pos p x).le) (forward_tendsto p hc)

theorem vtSteadyTheta_tendsto_one_atTop : Tendsto (vtSteadyTheta p c) atTop (𝓝 1) := by
  let q := vtQETheta (p.k1p0 / p.k1m0) c p.f
  have hD := sum_tendsto p hc
  have hr := (reverse_tendsto p).div_atTop hD
  have hq : Tendsto q atTop (𝓝 1) := by
    have h := hr.const_sub 1
    rw [sub_zero] at h
    apply h.congr
    intro x
    change 1 - vtK1m p x / (c * vtK1p p x + vtK1m p x) = _
    rw [show q x = _ from qe_eq_rate_fraction p hc x]
    have h := add_pos (mul_pos hc (forward_pos p x)) (reverse_pos p x)
    field_simp
    ring
  have herror : Tendsto (fun x => 2 * p.kT / (c * vtK1p p x + vtK1m p x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  have hl := hq.sub herror
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hq
  · intro x
    exact sub_le_comm.mp (vtSteadyTheta_qe_error_bound p hc x)
  · exact fun x => (vtSteadyTheta_lt_qe p hc x).le

theorem vtSteadyCurrent_tendsto_plateau : Tendsto (vtSteadyCurrent p c) atTop (𝓝 (2 * p.kT)) := by
  change Tendsto (fun x => 2 * p.kT * (vtSteadyTheta p c x) ^ 2) atTop (𝓝 (2 * p.kT))
  simpa only [one_pow, mul_one] using
    ((vtSteadyTheta_tendsto_one_atTop p hc).pow 2).const_mul (2 * p.kT)

theorem apparentAlpha_vtSteadyCurrent_tendsto_zero :
    Tendsto (apparentAlpha p.f (vtSteadyCurrent p c)) atTop (𝓝 0) := by
  have ht := vtSteadyTheta_tendsto_one_atTop p hc
  have hn := ((reverse_tendsto p).add (ht.const_mul (2 * p.β1 * p.kT))).const_mul 2
  have hd : Tendsto (fun x => 4 * p.kT * vtSteadyTheta p c x + c * vtK1p p x + vtK1m p x)
      atTop atTop := by
    apply tendsto_atTop_mono _ (sum_tendsto p hc)
    intro x
    have hk := p.kT_pos
    have htpos := (vtSteadyTheta_mem_Ioo p hc x).1
    linarith [show 0 < 4 * p.kT * vtSteadyTheta p c x by positivity]
  exact (hn.div_atTop hd).congr fun x => (steadyAlpha_eq_rate_fraction p hc x).symm

/-- Vary the positive chemical rate with all electrochemical parameters fixed. -/
def VTParams.withKT (k : Set.Ioi (0 : ℝ)) : VTParams :=
  { p with kT := k.val, kT_pos := k.property }

theorem vtSteadyTheta_qe_tendsto :
    Tendsto (fun k => vtSteadyTheta (p.withKT k) c η)
      (comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] 0))
      (𝓝 (vtQETheta (p.k1p0 / p.k1m0) c p.f η)) := by
  let q := vtQETheta (p.k1p0 / p.k1m0) c p.f η
  have hk : Tendsto ((↑) : Set.Ioi (0 : ℝ) → ℝ) _ (𝓝 0) :=
    tendsto_comap.mono_right (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he := (hk.const_mul 2).div_const (c * vtK1p p η + vtK1m p η)
  have hl := he.const_sub q
  simp only [mul_zero, zero_div, sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro k
    have h := vtSteadyTheta_qe_error_bound (p.withKT k) hc η
    change q - vtSteadyTheta (p.withKT k) c η ≤ 2 * k.val / (c * vtK1p p η + vtK1m p η) at h
    exact sub_le_comm.mp h
  · exact fun k => (vtSteadyTheta_lt_qe (p.withKT k) hc η).le

theorem vtSteadyAlpha_qe_tendsto :
    Tendsto (fun k => apparentAlpha p.f (vtSteadyCurrent (p.withKT k) c) η)
      (comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] 0))
      (𝓝 (2 * (1 - vtQETheta (p.k1p0 / p.k1m0) c p.f η))) := by
  have hk : Tendsto ((↑) : Set.Ioi (0 : ℝ) → ℝ) _ (𝓝 0) :=
    tendsto_comap.mono_right (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht := vtSteadyTheta_qe_tendsto p hc η
  have hn := (((hk.const_mul (2 * p.β1)).mul ht).const_add (vtK1m p η)).const_mul 2
  have hd := ((((hk.const_mul 4).mul ht).add_const (c * vtK1p p η)).add_const (vtK1m p η))
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hn hd
  have hD := add_pos (mul_pos hc (forward_pos p η)) (reverse_pos p η)
  have hlimit : 2 * (1 - vtQETheta (p.k1p0 / p.k1m0) c p.f η) =
      2 * vtK1m p η / (c * vtK1p p η + vtK1m p η) := by
    rw [qe_eq_rate_fraction p hc η]
    field_simp
    ring
  rw [hlimit]
  exact (hn.div hd hD.ne').congr fun k => (steadyAlpha_eq_rate_fraction (p.withKT k) hc η).symm

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.VTModel
