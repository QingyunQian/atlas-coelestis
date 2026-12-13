import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fluorescence quenching and homogeneous spectral lines

## ModelAssumptions

* The single-molecule Jablonski model has states S₀, S₁ and T₁. The excited
  population is stationary. Radiative decay has first-order rate `kr > 0`,
  internal conversion and intersystem crossing have nonnegative first-order
  rates, and collisional quenching contributes `kq * Q` with both factors
  nonnegative. Excimer formation and photochemical products are excluded.
  The intensity ratio assumes equal excitation rates in the two measurements.
* The underdamped coherence has a single homogeneous decay time `T2 > 0`
  at arbitrary real resonance frequency `ω0`. Doppler and instrumental
  broadening are excluded. We use the negative sign for the Fourier phase.
* The two-level Bloch model uses the rotating-wave approximation, positive
  relaxation times and equilibrium polarization `M0 > 0`, with arbitrary real
  detuning. A positive drive gives a positive absorption peak. At zero drive
  the entire signal vanishes, so its half-height cannot pick out a width.
  The normalized signal has a two-sided punctured limit (`𝓝[≠] 0`): away
  from zero its drive dependence is through the square. This includes the
  physical right limit (`𝓝[>] 0`) and the left limit (`𝓝[<] 0`).
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics

noncomputable section

open Filter MeasureTheory
open scoped Topology

section Quenching

def totRate (kr kic kisc kq Q : ℝ) : ℝ := kr + kic + kisc + kq * Q

def phiR (kr kic kisc kq Q : ℝ) : ℝ := kr / totRate kr kic kisc kq Q

def phiIC (kr kic kisc kq Q : ℝ) : ℝ := kic / totRate kr kic kisc kq Q

def phiISC (kr kic kisc kq Q : ℝ) : ℝ := kisc / totRate kr kic kisc kq Q

def phiQ (kr kic kisc kq Q : ℝ) : ℝ := kq * Q / totRate kr kic kisc kq Q

def lifetime (kr kic kisc kq Q : ℝ) : ℝ := (totRate kr kic kisc kq Q)⁻¹

def lifetime0 (kr kic kisc : ℝ) : ℝ := (kr + kic + kisc)⁻¹

def sternVolmerK (kr kic kisc kq : ℝ) : ℝ := kq * lifetime0 kr kic kisc

def phiR0 (kr kic kisc : ℝ) : ℝ := kr / (kr + kic + kisc)

variable {kr kic kisc kq Q : ℝ}
variable (hr : 0 < kr) (hic : 0 ≤ kic) (hisc : 0 ≤ kisc) (hq : 0 ≤ kq) (hQ : 0 ≤ Q)
include hr hic hisc hq hQ

private theorem totRate_pos : 0 < totRate kr kic kisc kq Q := by
  unfold totRate
  positivity

theorem phi_total :
    phiR kr kic kisc kq Q + phiIC kr kic kisc kq Q +
      phiISC kr kic kisc kq Q + phiQ kr kic kisc kq Q = 1 := by
  unfold phiR phiIC phiISC phiQ
  rw [← add_div, ← add_div, ← add_div]
  exact div_self (totRate_pos hr hic hisc hq hQ).ne'

theorem phi_mem_Icc :
    phiR kr kic kisc kq Q ∈ Set.Icc 0 1 ∧ phiIC kr kic kisc kq Q ∈ Set.Icc 0 1 ∧
    phiISC kr kic kisc kq Q ∈ Set.Icc 0 1 ∧ phiQ kr kic kisc kq Q ∈ Set.Icc 0 1 := by
  have hd := totRate_pos hr hic hisc hq hQ
  have hquench := mul_nonneg hq hQ
  have bound (x : ℝ) (hx : 0 ≤ x) (hle : x ≤ totRate kr kic kisc kq Q) :
      x / totRate kr kic kisc kq Q ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hx hd.le, (div_le_one hd).2 hle⟩
  refine ⟨bound _ hr.le ?_, bound _ hic ?_, bound _ hisc ?_, bound _ hquench ?_⟩ <;>
    unfold totRate <;> linarith

theorem phi_radiative_le_one :
    phiR kr kic kisc kq Q + phiIC kr kic kisc kq Q + phiISC kr kic kisc kq Q ≤ 1 ∧
    (phiR kr kic kisc kq Q + phiIC kr kic kisc kq Q + phiISC kr kic kisc kq Q = 1 ↔
      kq * Q = 0) := by
  have hsum := phi_total hr hic hisc hq hQ
  have hnonneg := (phi_mem_Icc hr hic hisc hq hQ).2.2.2.1
  have hz : phiQ kr kic kisc kq Q = 0 ↔ kq * Q = 0 := by
    simp [phiQ, div_eq_zero_iff, (totRate_pos hr hic hisc hq hQ).ne']
  constructor
  · linarith
  · rw [← hz]
    constructor <;> intro h <;> linarith

theorem sternVolmer_intensity :
    phiR0 kr kic kisc / phiR kr kic kisc kq Q = 1 + sternVolmerK kr kic kisc kq * Q := by
  have hbase : 0 < kr + kic + kisc := by positivity
  unfold phiR0 phiR sternVolmerK lifetime0
  rw [div_eq_iff (div_pos hr (totRate_pos hr hic hisc hq hQ)).ne']
  field_simp [hr.ne', hbase.ne', (totRate_pos hr hic hisc hq hQ).ne']
  unfold totRate
  ring

theorem sternVolmer_lifetime :
    lifetime0 kr kic kisc / lifetime kr kic kisc kq Q = 1 + sternVolmerK kr kic kisc kq * Q := by
  have hbase : 0 < kr + kic + kisc := by positivity
  unfold lifetime lifetime0 sternVolmerK
  unfold lifetime0
  rw [div_eq_iff (inv_pos.mpr (totRate_pos hr hic hisc hq hQ)).ne']
  field_simp [hbase.ne', (totRate_pos hr hic hisc hq hQ).ne']
  unfold totRate
  ring

end Quenching

section Lineshape

def dampedPhase (T2 ω0 ω : ℝ) : ℂ := ((1 / T2 : ℝ) : ℂ) + Complex.I * ((ω - ω0 : ℝ) : ℂ)

def lorenzAbs (T2 ω0 ω : ℝ) : ℝ := (1 / T2) / ((1 / T2) ^ 2 + (ω - ω0) ^ 2)

def lorenzDisp (T2 ω0 ω : ℝ) : ℝ := -((ω - ω0) / ((1 / T2) ^ 2 + (ω - ω0) ^ 2))

variable {T2 : ℝ} (ω0 ω : ℝ)

theorem integral_dampedPhase (hT : 0 < T2) :
    ∫ t : ℝ in Set.Ioi 0, Complex.exp (-dampedPhase T2 ω0 ω * t) = (dampedPhase T2 ω0 ω)⁻¹ := by
  have h : (-dampedPhase T2 ω0 ω).re < 0 := by
    simpa [dampedPhase, Complex.add_re, Complex.mul_re] using neg_lt_zero.mpr (one_div_pos.mpr hT)
  rw [integral_exp_mul_complex_Ioi h]
  simp

theorem lorenzAbs_eq_re : lorenzAbs T2 ω0 ω = (dampedPhase T2 ω0 ω)⁻¹.re := by
  simp [Complex.inv_re, Complex.normSq_apply, dampedPhase, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, lorenzAbs, sq]

theorem lorenzDisp_eq_im : lorenzDisp T2 ω0 ω = (dampedPhase T2 ω0 ω)⁻¹.im := by
  simp [Complex.inv_im, Complex.normSq_apply, dampedPhase, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, lorenzDisp, sq]
  rw [← neg_div, neg_sub]

private theorem lorenzAbs_scaled (hT : 0 < T2) :
    lorenzAbs T2 ω0 ω = T2 / (1 + ((ω - ω0) * T2) ^ 2) := by
  have hd : 0 < (1 / T2) ^ 2 + (ω - ω0) ^ 2 := by positivity
  have hs : 0 < 1 + ((ω - ω0) * T2) ^ 2 := by positivity
  unfold lorenzAbs
  rw [div_eq_div_iff hd.ne' hs.ne']
  field_simp

theorem lorenzAbs_pos (hT : 0 < T2) : 0 < lorenzAbs T2 ω0 ω := by
  unfold lorenzAbs
  positivity

theorem lorenzAbs_max (hT : 0 < T2) :
    lorenzAbs T2 ω0 ω ≤ T2 ∧ (lorenzAbs T2 ω0 ω = T2 ↔ ω = ω0) := by
  rw [lorenzAbs_scaled ω0 ω hT]
  have hd : 0 < 1 + ((ω - ω0) * T2) ^ 2 := by positivity
  constructor
  · exact (div_le_self hT.le (by nlinarith [sq_nonneg ((ω - ω0) * T2)]))
  · rw [div_eq_iff hd.ne']
    conv_lhs => lhs; rw [← mul_one T2]
    simp [hT.ne', sub_eq_zero]

theorem lorenzAbs_half_max_iff (hT : 0 < T2) :
    lorenzAbs T2 ω0 ω = T2 / 2 ↔ |ω - ω0| = 1 / T2 := by
  have hd : 0 < 1 + ((ω - ω0) * T2) ^ 2 := by positivity
  have ha : |(ω - ω0) * T2| = |ω - ω0| * T2 := by rw [abs_mul, abs_of_pos hT]
  rw [lorenzAbs_scaled ω0 ω hT, div_eq_div_iff hd.ne' (by norm_num : (2 : ℝ) ≠ 0),
    mul_right_inj' hT.ne', eq_div_iff hT.ne', ← ha]
  rw [← sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), sq_abs]
  constructor <;> intro h <;> linarith

/-- The lower and upper half-height frequencies and their separation. -/
theorem lorenzAbs_fwhm (hT : 0 < T2) :
    lorenzAbs T2 ω0 (ω0 - 1 / T2) = T2 / 2 ∧
    lorenzAbs T2 ω0 (ω0 + 1 / T2) = T2 / 2 ∧
    (ω0 + 1 / T2) - (ω0 - 1 / T2) = 2 / T2 := by
  rw [lorenzAbs_half_max_iff _ _ hT, lorenzAbs_half_max_iff _ _ hT]
  have h : 0 ≤ 1 / T2 := (one_div_pos.mpr hT).le
  have hlow : ω0 - 1 / T2 - ω0 = -(1 / T2) := by ring
  simp only [hlow, add_sub_cancel_left, abs_neg, abs_of_nonneg h, true_and]
  ring

end Lineshape

section Bloch

def blochV (T1 T2 M0 ω1 Δω : ℝ) : ℝ :=
  ω1 * T2 * M0 / (1 + (Δω * T2) ^ 2 + ω1 ^ 2 * T1 * T2)

def fwhmSat (T1 T2 ω1 : ℝ) : ℝ := (2 / T2) * Real.sqrt (1 + ω1 ^ 2 * T1 * T2)

def IsBlochSteadyState (T1 T2 M0 ω1 Δω u v w : ℝ) : Prop :=
  u / T2 = Δω * v ∧ v / T2 = -Δω * u + ω1 * w ∧ ω1 * v = (M0 - w) / T1

variable {T1 T2 M0 ω1 Δω : ℝ}

theorem blochV_denom_pos (h1 : 0 < T1) (h2 : 0 < T2) (ω1 Δω : ℝ) :
    0 < 1 + (Δω * T2) ^ 2 + ω1 ^ 2 * T1 * T2 := by positivity

theorem blochV_pos (h1 : 0 < T1) (h2 : 0 < T2) (hM : 0 < M0) (hω : 0 < ω1) (Δω : ℝ) :
    0 < blochV T1 T2 M0 ω1 Δω :=
  div_pos (by positivity) (blochV_denom_pos h1 h2 ω1 Δω)

private theorem steadyState_iff {u v w : ℝ} (h1 : 0 < T1) (h2 : 0 < T2) :
    IsBlochSteadyState T1 T2 M0 ω1 Δω u v w ↔
      u = Δω * T2 * v ∧ v = blochV T1 T2 M0 ω1 Δω ∧ w = M0 - T1 * ω1 * v := by
  unfold IsBlochSteadyState blochV
  rw [div_eq_iff h2.ne', div_eq_iff h2.ne', eq_div_iff h1.ne',
    eq_div_iff (blochV_denom_pos h1 h2 ω1 Δω).ne']
  constructor
  · rintro ⟨hu, hv, hw⟩
    have hw' : w = M0 - T1 * ω1 * v := by linarith only [hw]
    rw [hu, hw'] at hv
    exact ⟨by linarith only [hu], by linarith only [hv], hw'⟩
  · rintro ⟨rfl, hv, rfl⟩
    exact ⟨by ring, by linarith only [hv], by ring⟩

theorem blochSteadyState_exists (h1 : 0 < T1) (h2 : 0 < T2) (M0 ω1 Δω : ℝ) :
    IsBlochSteadyState T1 T2 M0 ω1 Δω
      (Δω * T2 * blochV T1 T2 M0 ω1 Δω) (blochV T1 T2 M0 ω1 Δω)
      (M0 - T1 * ω1 * blochV T1 T2 M0 ω1 Δω) :=
  (steadyState_iff h1 h2).2 ⟨rfl, rfl, rfl⟩

theorem blochSteadyState_v_eq {u v w : ℝ} (h1 : 0 < T1) (h2 : 0 < T2)
    (hs : IsBlochSteadyState T1 T2 M0 ω1 Δω u v w) : v = blochV T1 T2 M0 ω1 Δω :=
  ((steadyState_iff h1 h2).1 hs).2.1

theorem blochSteadyState_unique (h1 : 0 < T1) (h2 : 0 < T2) (M0 ω1 Δω : ℝ) :
    ∃! p : ℝ × ℝ × ℝ, IsBlochSteadyState T1 T2 M0 ω1 Δω p.1 p.2.1 p.2.2 := by
  let v := blochV T1 T2 M0 ω1 Δω
  refine ⟨(Δω * T2 * v, v, M0 - T1 * ω1 * v), blochSteadyState_exists h1 h2 M0 ω1 Δω, ?_⟩
  rintro ⟨u, v, w⟩ hs
  change IsBlochSteadyState T1 T2 M0 ω1 Δω u v w at hs
  obtain ⟨rfl, hv, rfl⟩ := (steadyState_iff h1 h2).1 hs
  rw [hv]

theorem blochV_saturated_fwhm (h1 : 0 < T1) (h2 : 0 < T2) (hM : 0 < M0) (hω : 0 < ω1)
    (Δω : ℝ) :
    fwhmSat T1 T2 ω1 = (2 / T2) * Real.sqrt (1 + ω1 ^ 2 * T1 * T2) ∧
    (blochV T1 T2 M0 ω1 Δω = blochV T1 T2 M0 ω1 0 / 2 ↔
      |Δω| = Real.sqrt (1 + ω1 ^ 2 * T1 * T2) / T2) := by
  refine ⟨rfl, ?_⟩
  have hn : 0 < ω1 * T2 * M0 := by positivity
  have hs : 0 < 1 + ω1 ^ 2 * T1 * T2 := by positivity
  have ha : |Δω * T2| = |Δω| * T2 := by rw [abs_mul, abs_of_pos h2]
  simp only [blochV, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, div_div]
  rw [div_eq_div_iff (blochV_denom_pos h1 h2 ω1 Δω).ne' (mul_ne_zero hs.ne' (by norm_num)),
    mul_right_inj' hn.ne', eq_div_iff h2.ne', ← ha,
    ← sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hs.le]
  constructor <;> intro h <;> linarith only [h]

theorem tendsto_blochV_weak_punctured (h2 : 0 < T2) (hM : 0 < M0) (T1 ω0 Δω : ℝ) :
    Tendsto (fun ω1 => blochV T1 T2 M0 ω1 Δω / (ω1 * M0)) (𝓝[≠] 0)
      (𝓝 (lorenzAbs T2 ω0 (ω0 + Δω))) := by
  have hd : 0 < 1 + (Δω * T2) ^ 2 := by positivity
  have hc : Continuous (fun x : ℝ => 1 + (Δω * T2) ^ 2 + x ^ 2 * T1 * T2) := by fun_prop
  have hlim : Tendsto (fun x : ℝ => 1 + (Δω * T2) ^ 2 + x ^ 2 * T1 * T2)
      (𝓝[≠] 0) (𝓝 (1 + (Δω * T2) ^ 2)) := by
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
  rw [lorenzAbs_scaled _ _ h2, add_sub_cancel_left]
  apply ((tendsto_const_nhds (x := T2)).div hlim hd.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  simp only [Pi.div_apply, blochV]
  rw [eq_div_iff (mul_ne_zero hx' hM.ne')]
  ring

theorem tendsto_blochV_weak (h2 : 0 < T2) (hM : 0 < M0) (T1 ω0 Δω : ℝ) :
    Tendsto (fun ω1 => blochV T1 T2 M0 ω1 Δω / (ω1 * M0)) (𝓝[>] 0)
      (𝓝 (lorenzAbs T2 ω0 (ω0 + Δω))) :=
  (tendsto_blochV_weak_punctured h2 hM T1 ω0 Δω).mono_left (nhdsGT_le_nhdsNE 0)

theorem tendsto_fwhmSat_weak (T1 T2 : ℝ) :
    Tendsto (fwhmSat T1 T2) (𝓝[>] 0) (𝓝 (2 / T2)) := by
  have hc : Continuous (fwhmSat T1 T2) := by unfold fwhmSat; fun_prop
  simpa [fwhmSat] using (hc.continuousAt (x := 0)).continuousWithinAt
    (s := Set.Ioi 0) |>.tendsto

end Bloch

end

end ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics
