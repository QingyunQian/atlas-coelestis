import ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-!
# NR-03 · Secular and transient radioactive equilibrium

A two-member chain parent → daughter → (stable). The parent decays with constant `λ₁`, the
daughter with constant `λ₂`, `λ₁ ≠ λ₂`, and no daughter is present at `t = 0`. The populations
are FormalChem's Bateman solutions (KN-11, `ChemPaperLib.NuclearAndRadiochemistry.DecayChains`):

  `N₁(t) = N₁(0) e^{−λ₁t}` (`batemanN1`),
  `N₂(t) = N₁(0) λ₁/(λ₂ − λ₁) (e^{−λ₁t} − e^{−λ₂t})` (`batemanN2 λ₁ λ₂ N₁(0) 0`),

which solve `dN₁/dt = −λ₁N₁`, `dN₂/dt = λ₁N₁ − λ₂N₂` (FormalChem `hasDerivAt_batemanN1`,
`hasDerivAt_batemanN2`). Activities are `A₁ = λ₁N₁` and `A₂ = λ₂N₂`.

Results stated here (the transient limits `N₂/N₁ → λ₁/(λ₂−λ₁)`, `A₂/A₁ → λ₂/(λ₂−λ₁)` and the
divergence of `A₂/A₁` when `λ₁ > λ₂` are already proved in FormalChem and are imported):

* exact activity ratio `A₂/A₁ = λ₂/(λ₂ − λ₁) (1 − e^{−(λ₂−λ₁)t})` for every `t`;
* transient equilibrium (`0 < λ₁ < λ₂`): the daughter activity eventually exceeds the parent's;
* secular equilibrium as an explicit bound valid for all `t`:
  `|A₂/A₁ − 1| ≤ λ₁/(λ₂−λ₁) + λ₂/(λ₂−λ₁) e^{−(λ₂−λ₁)t}`, so `A₂ ≈ A₁` once `λ₁ ≪ λ₂` and
  `(λ₂ − λ₁)t ≫ 1`;
* no equilibrium (`λ₂ < λ₁`): `N₁/N₂ → 0`, and `A₂(t) e^{λ₂t} → N₁(0) λ₁λ₂/(λ₁ − λ₂)`, i.e. the
  daughter eventually decays with its own constant;
* the daughter activity has zero derivative exactly at
  `t_max = ln(λ₂/λ₁)/(λ₂ − λ₁)` (FormalChem `daughterPeakTime`), is strictly largest there, and
  equals the parent activity at that instant.

Proof sketch: factor `e^{−λ₁t}` out of `N₂`; the ratio is an affine function of
`e^{−(λ₂−λ₁)t}`; limits of exponentials; monotonicity of `N₂` on each side of `t_max` from
FormalChem.

Not covered: chains longer than two radioactive members, branching decay, an initially
present daughter (`N₂(0) ≠ 0`) in the equilibrium statements, and the degenerate case
`λ₁ = λ₂` (FormalChem `resonantN2` treats its solution separately). Catalogue id NR-03.
-/

namespace Coelestis.Nuclear

open Filter Topology
open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Exact activity ratio of daughter to parent for an initially absent daughter:
`λ₂N₂(t) / (λ₁N₁(t)) = λ₂/(λ₂ − λ₁) · (1 − e^{−(λ₂−λ₁)t})`. -/
theorem activityRatio_eq {l1 l2 N10 : ℝ} (hl1 : l1 ≠ 0) (hne : l1 ≠ l2) (hN : N10 ≠ 0)
    (t : ℝ) :
    l2 * batemanN2 l1 l2 N10 0 t / (l1 * batemanN1 l1 N10 t) =
      l2 / (l2 - l1) * (1 - Real.exp (-(l2 - l1) * t)) := by
  have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have he : Real.exp (-l2 * t) = Real.exp (-l1 * t) * Real.exp (-(l2 - l1) * t) := by
    rw [← Real.exp_add]; ring_nf
  unfold batemanN1 batemanN2
  rw [he]
  field_simp [hl1, hN, (Real.exp_pos (-l1 * t)).ne', hd]
  ring

/-- **Transient equilibrium.** For `0 < λ₁ < λ₂` and a positive initial parent population,
the daughter activity eventually exceeds the parent activity (their ratio tends to
`λ₂/(λ₂ − λ₁) > 1`). -/
theorem eventually_parentActivity_lt_daughterActivity {l1 l2 N10 : ℝ} (hl1 : 0 < l1)
    (hlt : l1 < l2) (hN : 0 < N10) :
    ∀ᶠ t in atTop, l1 * batemanN1 l1 N10 t < l2 * batemanN2 l1 l2 N10 0 t := by
  have hlim := tendsto_activity_ratio hl1 hlt hN
  have hgt : (1 : ℝ) < l2 / (l2 - l1) := by
    rw [one_lt_div (sub_pos.mpr hlt)]; linarith
  filter_upwards [hlim.eventually (lt_mem_nhds hgt)] with t ht
  have hden : 0 < l1 * batemanN1 l1 N10 t := by
    unfold batemanN1; positivity
  exact (one_lt_div hden).mp ht

/-- **Secular equilibrium, quantitative form.** For `0 < λ₁ < λ₂` and every time `t`,
`|A₂/A₁ − 1| ≤ λ₁/(λ₂ − λ₁) + λ₂/(λ₂ − λ₁) e^{−(λ₂−λ₁)t}`. -/
theorem abs_activityRatio_sub_one_le {l1 l2 N10 : ℝ} (hl1 : 0 < l1) (hlt : l1 < l2)
    (hN : N10 ≠ 0) (t : ℝ) :
    |l2 * batemanN2 l1 l2 N10 0 t / (l1 * batemanN1 l1 N10 t) - 1| ≤
      l1 / (l2 - l1) + l2 / (l2 - l1) * Real.exp (-(l2 - l1) * t) := by
  have hd : 0 < l2 - l1 := sub_pos.mpr hlt
  rw [activityRatio_eq hl1.ne' hlt.ne hN t]
  have hx : l2 / (l2 - l1) * (1 - Real.exp (-(l2 - l1) * t)) - 1 =
      l1 / (l2 - l1) - l2 / (l2 - l1) * Real.exp (-(l2 - l1) * t) := by
    field_simp; ring
  rw [hx]
  have ha : 0 ≤ l1 / (l2 - l1) := div_nonneg hl1.le hd.le
  have hb : 0 ≤ l2 / (l2 - l1) * Real.exp (-(l2 - l1) * t) :=
    mul_nonneg (div_nonneg (hl1.trans hlt).le hd.le) (Real.exp_pos _).le
  rw [abs_le]
  constructor <;> linarith

/-- **No equilibrium.** For `λ₂ < λ₁` (daughter longer-lived) and a positive initial parent
population, the parent-to-daughter population ratio tends to zero. -/
theorem tendsto_parent_div_daughter_of_gt {l1 l2 N10 : ℝ} (hl2 : 0 < l2) (hlt : l2 < l1)
    (hN : 0 < N10) :
    Tendsto (fun t => batemanN1 l1 N10 t / batemanN2 l1 l2 N10 0 t) atTop (𝓝 0) := by
  have h := (activityRatio_diverges_of_gt hl2 hlt hN).1.inv_tendsto_atTop
  refine h.congr fun t => ?_
  simp only [Pi.inv_apply, inv_div]

/-- **No equilibrium: the daughter decays with its own constant.** For `λ₂ < λ₁`,
`λ₂N₂(t) e^{λ₂t} → N₁(0) λ₁λ₂/(λ₁ − λ₂)`. -/
theorem tendsto_daughterActivity_mul_exp_of_gt {l1 l2 : ℝ} (hlt : l2 < l1) (N10 : ℝ) :
    Tendsto (fun t => l2 * batemanN2 l1 l2 N10 0 t * Real.exp (l2 * t)) atTop
      (𝓝 (N10 * l1 * l2 / (l1 - l2))) := by
  have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr hlt.ne
  have key : ∀ t, l2 * batemanN2 l1 l2 N10 0 t * Real.exp (l2 * t) =
      l2 * (N10 * l1 / (l2 - l1)) * (Real.exp ((l2 - l1) * t) - 1) := by
    intro t
    have h1 : Real.exp (-l1 * t) * Real.exp (l2 * t) = Real.exp ((l2 - l1) * t) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-l2 * t) * Real.exp (l2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    unfold batemanN2
    linear_combination (l2 * (N10 * l1 / (l2 - l1))) * h1 - (l2 * (N10 * l1 / (l2 - l1))) * h2
  have he : Tendsto (fun t : ℝ => Real.exp ((l2 - l1) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hlt))
  simp_rw [key]
  convert ((he.sub_const 1).const_mul (l2 * (N10 * l1 / (l2 - l1)))) using 2
  have hd' : l1 - l2 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp
  ring

/-- The daughter activity `λ₂N₂` has zero derivative exactly at
`t_max = ln(λ₂/λ₁)/(λ₂ − λ₁)`. -/
theorem daughterActivity_deriv_eq_zero_iff {l1 l2 N10 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (hN : 0 < N10) (t : ℝ) :
    deriv (fun s => l2 * batemanN2 l1 l2 N10 0 s) t = 0 ↔
      t = Real.log (l2 / l1) / (l2 - l1) := by
  have hdiff : DifferentiableAt ℝ (batemanN2 l1 l2 N10 0) t :=
    (hasDerivAt_batemanN2 hl1 hl2 hne N10 0 t).differentiableAt
  rw [deriv_const_mul l2 hdiff, mul_eq_zero, or_iff_right hl2.ne']
  exact daughterPeak_time_iff hl1 hl2 hne hN rfl t

/-- The daughter activity is strictly largest at `t_max`: for every other real time it is
smaller. -/
theorem daughterActivity_lt_peak {l1 l2 N10 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (hN : 0 < N10) {t : ℝ} (ht : t ≠ Real.log (l2 / l1) / (l2 - l1)) :
    l2 * batemanN2 l1 l2 N10 0 t <
      l2 * batemanN2 l1 l2 N10 0 (Real.log (l2 / l1) / (l2 - l1)) := by
  have htp : Real.log (l2 / l1) / (l2 - l1) = daughterPeakTime l1 l2 := rfl
  rw [htp] at ht ⊢
  apply mul_lt_mul_of_pos_left _ hl2
  rcases lt_or_gt_of_ne ht with h | h
  · exact daughterPeak_mono hl1 hl2 hne hN rfl (Set.mem_Iic.mpr h.le) Set.self_mem_Iic h
  · exact daughterPeak_antitone hl1 hl2 hne hN rfl Set.self_mem_Ici (Set.mem_Ici.mpr h.le) h

/-- At `t_max` the daughter and parent activities are equal: `λ₂N₂(t_max) = λ₁N₁(t_max)`. -/
theorem daughterActivity_eq_parentActivity_at_peak {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (N10 : ℝ) :
    l2 * batemanN2 l1 l2 N10 0 (Real.log (l2 / l1) / (l2 - l1)) =
      l1 * batemanN1 l1 N10 (Real.log (l2 / l1) / (l2 - l1)) := by
  have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set tp := Real.log (l2 / l1) / (l2 - l1) with htp
  have hp : (l2 - l1) * tp = Real.log (l2 / l1) := by
    rw [htp]; field_simp
  have hE : Real.exp (-(l2 - l1) * tp) = l1 / l2 := by
    rw [neg_mul, hp, Real.exp_neg, Real.exp_log (div_pos hl2 hl1), inv_div]
  have he : Real.exp (-l2 * tp) = Real.exp (-l1 * tp) * Real.exp (-(l2 - l1) * tp) := by
    rw [← Real.exp_add]; ring_nf
  unfold batemanN1 batemanN2
  rw [he, hE]
  field_simp
  ring

end Coelestis.Nuclear
