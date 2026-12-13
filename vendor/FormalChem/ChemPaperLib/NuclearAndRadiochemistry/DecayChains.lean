import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Serial radioactive decay and the Bateman solutions

## ModelAssumptions

Every radioactive species undergoes first-order decay at a constant positive rate.
Each decay produces exactly one nucleus of the next species. The terminal daughter
is stable. The system is closed, with no external production, neutron activation,
or other sources or sinks. Populations are real-valued and have nonnegative initial
values in the positivity results. The serial-chain ODE holds at every real time.

For two radioactive species, distinct rates and equal positive rates use separate
solutions. Daughter peaks and activity ratios assume a positive initial parent
population and an initially absent radioactive daughter. Transient equilibrium
requires the parent rate to be smaller than the daughter rate. Secular equilibrium
takes the long-time limit first and then sends the ratio of rates to zero.
-/

noncomputable section

namespace ChemPaperLib.NuclearAndRadiochemistry.DecayChains

open Filter Set
open scoped Topology BigOperators

/-- Inflow from the predecessor minus outflow to the next species. -/
def chainRate {n : ℕ} (lam : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℝ → ℝ)
    (k : Fin (n + 1)) (t : ℝ) : ℝ :=
  if (k : ℕ) = 0 then -lam k * N k t
  else
    let pred : Fin (n + 1) := ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    lam pred * N pred t - lam k * N k t

/-- A chain with indices zero through n for the radioactive species and a stable sink S. -/
structure SerialChain (n : ℕ) where
  lam : Fin (n + 1) → ℝ
  lam_pos : ∀ k, 0 < lam k
  N : Fin (n + 1) → ℝ → ℝ
  S : ℝ → ℝ
  ode : ∀ t, (∀ k, HasDerivAt (N k) (chainRate lam N k t) t) ∧
    HasDerivAt S (lam (Fin.last n) * N (Fin.last n) t) t

theorem serialChain_total_conserved {n : ℕ} (c : SerialChain n) (t : ℝ) :
    (∑ k, c.N k t) + c.S t = (∑ k, c.N k 0) + c.S 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => (∑ k, c.N k u) + c.S u) 0 s := by
    let flux (k : Fin (n+1)) := c.lam k * c.N k s
    have cancel : (∑ k, chainRate c.lam c.N k s) + flux (Fin.last n) = 0 := by
      rw [Fin.sum_univ_succ]
      change -c.lam 0 * c.N 0 s + (∑ i : Fin n, (flux i.castSucc - flux i.succ)) +
        flux (Fin.last n) = 0
      rw [Finset.sum_sub_distrib]
      have balance := (Fin.sum_univ_castSucc flux).symm.trans (Fin.sum_univ_succ flux)
      dsimp only [flux] at *
      linarith
    rw [← cancel]
    exact (HasDerivAt.fun_sum (fun k _ => (c.ode s).1 k)).add (c.ode s).2
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Population of the parent. -/
def batemanN1 (l1 N10 t : ℝ) : ℝ := N10 * Real.exp (-l1 * t)

/-- Radioactive daughter for distinct rates. -/
def batemanN2 (l1 l2 N10 N20 t : ℝ) : ℝ :=
  N10 * l1 / (l2 - l1) * (Real.exp (-l1 * t) - Real.exp (-l2 * t)) + N20 * Real.exp (-l2 * t)

/-- Stable daughter for distinct rates. -/
def batemanN3 (l1 l2 N10 N20 N30 t : ℝ) : ℝ :=
  N30 + N10 * (1 - (l2 * Real.exp (-l1 * t) - l1 * Real.exp (-l2 * t)) / (l2 - l1)) +
    N20 * (1 - Real.exp (-l2 * t))

/-- Radioactive daughter for equal rates. -/
def resonantN2 (l N10 N20 t : ℝ) : ℝ := (N10 * l * t + N20) * Real.exp (-l * t)

/-- Stable daughter for equal rates. -/
def batemanN3Res (l N10 N20 N30 t : ℝ) : ℝ :=
  N10 + N20 + N30 - batemanN1 l N10 t - resonantN2 l N10 N20 t

/-- Peak time for the initially absent radioactive daughter with distinct rates. -/
def daughterPeakTime (l1 l2 : ℝ) : ℝ := Real.log (l2 / l1) / (l2 - l1)

private theorem decayExp_deriv (l t : ℝ) :
    HasDerivAt (fun s => Real.exp (-l * s)) (Real.exp (-l * t) * -l) t := by
  simpa using ((hasDerivAt_id t).const_mul (-l)).exp

theorem hasDerivAt_batemanN1 {l1 : ℝ} (_hl1 : 0 < l1) (N10 t : ℝ) :
    HasDerivAt (batemanN1 l1 N10) (-l1 * batemanN1 l1 N10 t) t := by
  convert (decayExp_deriv l1 t).const_mul N10 using 1 <;> unfold batemanN1 <;> ring

theorem hasDerivAt_batemanN2 {l1 l2 : ℝ} (_hl1 : 0 < l1) (_hl2 : 0 < l2)
    (hne : l1 ≠ l2) (N10 N20 t : ℝ) :
    HasDerivAt (batemanN2 l1 l2 N10 N20)
      (l1 * batemanN1 l1 N10 t - l2 * batemanN2 l1 l2 N10 N20 t) t := by
  convert (((decayExp_deriv l1 t).sub (decayExp_deriv l2 t)).const_mul
    (N10 * l1 / (l2 - l1))).add ((decayExp_deriv l2 t).const_mul N20) using 1
  · rfl
  · unfold batemanN1 batemanN2
    field_simp [sub_ne_zero.mpr hne.symm]
    ring

theorem bateman_total_conserved {l1 l2 : ℝ} (hne : l1 ≠ l2) (N10 N20 N30 t : ℝ) :
    batemanN1 l1 N10 t + batemanN2 l1 l2 N10 N20 t + batemanN3 l1 l2 N10 N20 N30 t =
      N10 + N20 + N30 := by
  unfold batemanN1 batemanN2 batemanN3
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

theorem hasDerivAt_batemanN3 {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hne : l1 ≠ l2)
    (N10 N20 N30 t : ℝ) :
    HasDerivAt (batemanN3 l1 l2 N10 N20 N30) (l2 * batemanN2 l1 l2 N10 N20 t) t := by
  have terminal : batemanN3 l1 l2 N10 N20 N30 = fun s =>
      N10 + N20 + N30 - (batemanN1 l1 N10 s + batemanN2 l1 l2 N10 N20 s) := by
    funext s
    linarith [bateman_total_conserved hne N10 N20 N30 s]
  rw [terminal]
  convert ((hasDerivAt_batemanN1 hl1 N10 t).add
    (hasDerivAt_batemanN2 hl1 hl2 hne N10 N20 t)).const_sub (N10 + N20 + N30) using 1
  ring

theorem hasDerivAt_resonantN2 {l : ℝ} (_hl : 0 < l) (N10 N20 t : ℝ) :
    HasDerivAt (resonantN2 l N10 N20)
      (l * batemanN1 l N10 t - l * resonantN2 l N10 N20 t) t := by
  convert ((((hasDerivAt_id t).const_mul (N10 * l)).add_const N20).mul
    (decayExp_deriv l t)) using 1
  · rfl
  · unfold batemanN1 resonantN2
    simp only [id_eq]
    ring

theorem batemanN3Res_zero (l N10 N20 N30 : ℝ) :
    batemanN3Res l N10 N20 N30 0 = N30 := by
  simp [batemanN3Res, batemanN1, resonantN2]
  ring

theorem hasDerivAt_batemanN3Res {l : ℝ} (hl : 0 < l) (N10 N20 N30 t : ℝ) :
    HasDerivAt (batemanN3Res l N10 N20 N30) (l * resonantN2 l N10 N20 t) t := by
  convert ((hasDerivAt_batemanN1 hl N10 t).const_sub (N10 + N20 + N30)).sub
    (hasDerivAt_resonantN2 hl N10 N20 t) using 1
  · rfl
  · ring

theorem resonant_total_conserved (l N10 N20 N30 t : ℝ) :
    batemanN1 l N10 t + resonantN2 l N10 N20 t + batemanN3Res l N10 N20 N30 t =
      N10 + N20 + N30 := by
  unfold batemanN3Res
  ring

theorem bateman_initial {l1 l2 : ℝ} (hne : l1 ≠ l2) (N10 N20 N30 : ℝ) :
    batemanN1 l1 N10 0 = N10 ∧ batemanN2 l1 l2 N10 N20 0 = N20 ∧
      batemanN3 l1 l2 N10 N20 N30 0 = N30 := by
  simp [batemanN1, batemanN2, batemanN3, sub_ne_zero.mpr hne.symm]

theorem resonantN2_zero (l N10 N20 : ℝ) : resonantN2 l N10 N20 0 = N20 := by
  simp [resonantN2]

private theorem terminal_nonneg {f g : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s ≥ 0, 0 ≤ g s) (hzero : 0 ≤ f 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s).deriv ▸ hg s (interior_subset hs))
  exact hzero.trans (hm self_mem_Ici ht ht)

theorem bateman_nonneg {l1 l2 N10 N20 N30 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (h1 : 0 ≤ N10) (h2 : 0 ≤ N20) (h3 : 0 ≤ N30) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ batemanN1 l1 N10 t ∧ 0 ≤ batemanN2 l1 l2 N10 N20 t ∧
      0 ≤ batemanN3 l1 l2 N10 N20 N30 t := by
  have daughter (s : ℝ) (hs : 0 ≤ s) : 0 ≤ batemanN2 l1 l2 N10 N20 s := by
    unfold batemanN2
    apply add_nonneg _ (mul_nonneg h2 (Real.exp_pos _).le)
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact mul_nonneg (div_nonneg (mul_nonneg h1 hl1.le) (sub_nonneg.mpr hab.le))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab.le) hs)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 hl1.le) (sub_nonpos.mpr hba.le))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hba.le) hs)))
  refine ⟨mul_nonneg h1 (Real.exp_pos _).le, daughter t ht, ?_⟩
  apply terminal_nonneg (hasDerivAt_batemanN3 hl1 hl2 hne N10 N20 N30)
    (fun s hs => mul_nonneg hl2.le (daughter s hs)) _ ht
  rwa [(bateman_initial hne N10 N20 N30).2.2]

theorem resonant_nonneg {l N10 N20 N30 : ℝ} (hl : 0 < l) (h1 : 0 ≤ N10)
    (h2 : 0 ≤ N20) (h3 : 0 ≤ N30) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ batemanN1 l N10 t ∧ 0 ≤ resonantN2 l N10 N20 t ∧ 0 ≤ batemanN3Res l N10 N20 N30 t := by
  have daughter (s : ℝ) (hs : 0 ≤ s) : 0 ≤ resonantN2 l N10 N20 s :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg h1 hl.le) hs) h2) (Real.exp_pos _).le
  refine ⟨mul_nonneg h1 (Real.exp_pos _).le, daughter t ht, ?_⟩
  apply terminal_nonneg (hasDerivAt_batemanN3Res hl N10 N20 N30)
    (fun s hs => mul_nonneg hl.le (daughter s hs)) _ ht
  rwa [batemanN3Res_zero]

/-- Positivity of the peak time under the daughter-peak initial conditions. -/
theorem daughterPeakTime_pos {l1 l2 N10 N20 : ℝ} (h1 : 0 < l1) (h2 : 0 < l2)
    (hne : l1 ≠ l2) (_hN : 0 < N10) (_h0 : N20 = 0) : 0 < daughterPeakTime l1 l2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos (Real.log_pos ((one_lt_div h1).2 h)) (sub_pos.2 h)
  · exact div_pos_of_neg_of_neg (Real.log_neg (div_pos h2 h1) ((div_lt_one h1).2 h)) (sub_neg.2 h)

-- Factoring out a positive exponential leaves a divided difference. Its denominator
-- changes sign together with its numerator when the two decay rates exchange order.
private theorem peak_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (P t : ℝ) :
    deriv (batemanN2 a b P 0) t = P * a ^ 2 * Real.exp (-b * t) *
      ((Real.exp ((b - a) * daughterPeakTime a b) - Real.exp ((b - a) * t)) / (b - a)) := by
  have hd := sub_ne_zero.mpr hne.symm
  have hp : (b - a) * daughterPeakTime a b = Real.log (b / a) := by
    unfold daughterPeakTime
    field_simp
  have he : Real.exp (-a * t) = Real.exp (-b * t) * Real.exp ((b - a) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [(hasDerivAt_batemanN2 ha hb hne P 0 t).deriv, hp, Real.exp_log (div_pos hb ha)]
  unfold batemanN1 batemanN2
  rw [he]
  field_simp [ha.ne', hd]
  ring

private theorem exp_diff_div_pos {d s t : ℝ} (hd : d ≠ 0) (hst : s < t) :
    0 < (Real.exp (d * t) - Real.exp (d * s)) / d := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst h))) h
  · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst h))) h

private theorem peak_deriv_sign {a b P : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hP : 0 < P)
    (t : ℝ) : (t < daughterPeakTime a b → 0 < deriv (batemanN2 a b P 0) t) ∧
      (daughterPeakTime a b < t → deriv (batemanN2 a b P 0) t < 0) := by
  rw [peak_deriv ha hb hne]
  have hfac : 0 < P * a ^ 2 * Real.exp (-b * t) := by positivity
  constructor
  · exact fun ht => mul_pos hfac (exp_diff_div_pos (sub_ne_zero.mpr hne.symm) ht)
  · intro ht
    apply mul_neg_of_pos_of_neg hfac
    have h := exp_diff_div_pos (sub_ne_zero.mpr hne.symm) ht
    rwa [← neg_pos, ← neg_div, neg_sub]

theorem daughterPeak_time_iff {a b P B : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hP : 0 < P) (hB : B = 0) (t : ℝ) :
    deriv (batemanN2 a b P B) t = 0 ↔ t = daughterPeakTime a b := by
  subst B
  constructor
  · intro h
    rcases lt_trichotomy t (daughterPeakTime a b) with ht | ht | ht
    · exact ((peak_deriv_sign ha hb hne hP t).1 ht).ne' h |>.elim
    · exact ht
    · exact ((peak_deriv_sign ha hb hne hP t).2 ht).ne h |>.elim
  · rintro rfl
    simp [peak_deriv ha hb hne]

theorem daughterPeak_mono {a b P B : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hP : 0 < P) (hB : B = 0) :
    StrictMonoOn (batemanN2 a b P B) (Iic (daughterPeakTime a b)) := by
  subst B
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun t _ => (hasDerivAt_batemanN2 ha hb hne P 0 t).continuousAt.continuousWithinAt)
  simpa only [interior_Iic, mem_Iio] using fun t ht => (peak_deriv_sign ha hb hne hP t).1 ht

theorem daughterPeak_antitone {a b P B : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hP : 0 < P) (hB : B = 0) :
    StrictAntiOn (batemanN2 a b P B) (Ici (daughterPeakTime a b)) := by
  subst B
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (hasDerivAt_batemanN2 ha hb hne P 0 t).continuousAt.continuousWithinAt)
  simpa only [interior_Ici, mem_Ioi] using fun t ht => (peak_deriv_sign ha hb hne hP t).2 ht

/-- At resonance the sole stationary point is also a strict global maximum. -/
theorem resonantPeakTime {l P B : ℝ} (hl : 0 < l) (hP : 0 < P) (hB : B = 0) :
    (∀ t, deriv (resonantN2 l P B) t = 0 ↔ t = 1 / l) ∧
      ∀ t ≠ 1 / l, resonantN2 l P B t < resonantN2 l P B (1 / l) := by
  subst B
  have hd (t : ℝ) : deriv (resonantN2 l P 0) t =
      (P * l * Real.exp (-l * t)) * (1 - t * l) := by
    rw [(hasDerivAt_resonantN2 hl P 0 t).deriv]
    unfold batemanN1 resonantN2
    ring
  have hfac (t : ℝ) : 0 < P * l * Real.exp (-l * t) := by positivity
  have hc : Continuous (resonantN2 l P 0) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_resonantN2 hl P 0 t).continuousAt)
  constructor
  · intro t
    rw [hd, mul_eq_zero, or_iff_right (hfac t).ne', eq_div_iff hl.ne']
    constructor <;> intro h <;> linarith
  · intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have hm : StrictMonoOn (resonantN2 l P 0) (Iic (1 / l)) := by
        apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
        rw [interior_Iic]
        intro s hs
        rw [hd]
        exact mul_pos (hfac s) (sub_pos.mpr ((lt_div_iff₀ hl).mp hs))
      exact hm h.le self_mem_Iic h
    · have hm : StrictAntiOn (resonantN2 l P 0) (Ici (1 / l)) := by
        apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
        rw [interior_Ici]
        intro s hs
        rw [hd]
        exact mul_neg_of_pos_of_neg (hfac s) (sub_neg.mpr ((div_lt_iff₀ hl).mp hs))
      exact hm self_mem_Ici h.le h

private theorem population_ratio_eq {a b P : ℝ} (hP : 0 < P) (t : ℝ) :
    batemanN2 a b P 0 t / batemanN1 a P t =
      a / (b - a) * (1 - Real.exp ((a - b) * t)) := by
  have he : Real.exp (-b * t) = Real.exp (-a * t) * Real.exp ((a - b) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold batemanN1 batemanN2
  rw [he]
  field_simp [hP.ne', (Real.exp_pos (-a * t)).ne']
  ring

private theorem activity_ratio_eq (a b P t : ℝ) :
    b * batemanN2 a b P 0 t / (a * batemanN1 a P t) =
      (b / a) * (batemanN2 a b P 0 t / batemanN1 a P t) := by ring

theorem tendsto_transient_equilibrium {a b P : ℝ} (_ha : 0 < a) (hab : a < b) (hP : 0 < P) :
    Tendsto (fun t => batemanN2 a b P 0 t / batemanN1 a P t) atTop (𝓝 (a / (b - a))) := by
  have he : Tendsto (fun t : ℝ => Real.exp ((a - b) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hab))
  simp_rw [population_ratio_eq hP]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he |>.const_mul (a / (b - a))

theorem tendsto_activity_ratio {a b P : ℝ} (ha : 0 < a) (hab : a < b) (hP : 0 < P) :
    Tendsto (fun t => b * batemanN2 a b P 0 t / (a * batemanN1 a P t)) atTop
      (𝓝 (b / (b - a))) := by
  simp_rw [activity_ratio_eq]
  convert (tendsto_transient_equilibrium ha hab hP).const_mul (b / a) using 2
  field_simp [ha.ne', sub_ne_zero.mpr hab.ne']

/-- The long-time activity ratio in terms of the rate ratio r = a / b. -/
theorem activityRatio_eq_of_rates {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    b / (b - a) = 1 / (1 - a / b) := by
  have hb := (ha.trans hab).ne'
  have hr := (div_lt_one (ha.trans hab)).2 hab
  field_simp [hb, sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hr.ne']

/-- Second limit of secular equilibrium, after the time limit at fixed rates. -/
theorem activityRatio_tendsto_one :
    Tendsto (fun r : ℝ => 1 / (1 - r)) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun r : ℝ => 1 / (1 - r)) 0 := by fun_prop (disch := norm_num)
  simpa using h.continuousWithinAt.tendsto (s := Ioi 0)

theorem activityRatio_diverges_of_gt {a b P : ℝ} (hb : 0 < b) (hba : b < a) (hP : 0 < P) :
    Tendsto (fun t => batemanN2 a b P 0 t / batemanN1 a P t) atTop atTop ∧
      Tendsto (fun t => b * batemanN2 a b P 0 t / (a * batemanN1 a P t)) atTop atTop := by
  have ha := hb.trans hba
  have he : Tendsto (fun t : ℝ => Real.exp ((a - b) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 hba))
  have hp : Tendsto (fun t => batemanN2 a b P 0 t / batemanN1 a P t) atTop atTop := by
    simp_rw [population_ratio_eq hP]
    have hd := (tendsto_atTop_add_const_right _ (-1) he).const_mul_atTop (div_pos ha (sub_pos.mpr hba))
    convert hd using 1
    funext t
    rw [show b - a = -(a - b) by ring, div_neg]
    ring
  refine ⟨hp, ?_⟩
  simp_rw [activity_ratio_eq]
  exact hp.const_mul_atTop (div_pos hb ha)

end ChemPaperLib.NuclearAndRadiochemistry.DecayChains
