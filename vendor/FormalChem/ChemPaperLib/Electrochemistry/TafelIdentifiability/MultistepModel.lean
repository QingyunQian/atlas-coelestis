import ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.MultistepModel

open Foundations ChemPaperLib.SurfaceAndCatalysis Filter
open scoped Topology

noncomputable section

private theorem hasDerivAt_pow_relative {u : ℝ → ℝ} {x d : ℝ}
    (h : HasDerivAt u (u x * d) x) (n : ℕ) :
    HasDerivAt (fun t => u t ^ n) (u x ^ n * (n * d)) x := by
  apply (h.pow n).congr_deriv
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_one_sub_one, pow_succ]; ring

private theorem hasDerivAt_concentration_pow {c : ℝ} (hc : 0 < c) (n : ℕ) :
    HasDerivAt (fun x : ℝ => x ^ n) (c ^ n * (n / c)) c := by
  have h : HasDerivAt (fun x : ℝ => x) (c * c⁻¹) c := by
    simpa [hc.ne'] using hasDerivAt_id' c
  simpa only [div_eq_mul_inv] using hasDerivAt_pow_relative h n

/-- Logarithmic differentiation of a terminal-coverage power and an activated RDS. -/
private theorem alpha_of_coverage_rate {θ : ℝ → ℝ} {k r f η s : ℝ} (q : ℕ)
    (hk : 0 < k) (hf : 0 < f) (ht : 0 < θ η) (hd : HasDerivAt θ (θ η * (f * s)) η) :
    apparentAlpha f (fun x => k * θ x ^ q * Real.exp (r * f * x)) η = r + q * s := by
  have hpow := (hasDerivAt_pow_relative hd q).const_mul k
  have he := (hasDerivAt_const_mul (x := η) (r * f)).exp
  rw [apparentAlpha_mul hpow he (mul_pos hk (pow_pos ht q)) (Real.exp_pos _),
    apparentAlpha_eq_of_hasDerivAt hpow, apparentAlpha_eq_of_hasDerivAt he]
  field_simp
  exact add_comm _ _

structure TwoStateMultistepQEParams where
  Kpre0 : ℝ
  kr : ℝ
  β : ℝ
  f : ℝ
  np : ℕ
  mp : ℕ
  mr : ℕ
  nr : ℕ
  q : ℕ
  Kpre0_pos : 0 < Kpre0
  kr_pos : 0 < kr
  β_pos : 0 < β
  β_lt_one : β < 1
  f_pos : 0 < f
  nr_le_one : nr ≤ 1
  q_pos : 1 ≤ q
  stoich_pos : 0 < q * np + nr

section TwoState

variable (p : TwoStateMultistepQEParams) {c η : ℝ}

/-- Only the vacancy and the terminal pre-RDS intermediate enter the site balance. -/
structure EffectiveTwoStatePreEquilibrium (p : TwoStateMultistepQEParams) (c η θ θV : ℝ) : Prop where
  site_balance : θ + θV = 1
  terminal_balance : p.Kpre0 * Real.exp (p.np * p.f * η) * c ^ p.mp * θV = θ

def twoStatePreTheta (c η : ℝ) : ℝ :=
  LangmuirIsotherm.coverage (p.Kpre0 * Real.exp (p.np * p.f * η)) (c ^ p.mp)

theorem twoStatePreTheta_eq_of_site_balance {θ θV : ℝ}
    (h : EffectiveTwoStatePreEquilibrium p c η θ θV) : θ = twoStatePreTheta p c η := by
  simpa [twoStatePreTheta, LangmuirIsotherm.langmuirK] using
    LangmuirIsotherm.coverage_eq_of_site_balance (kd := 1) one_ne_zero h.site_balance
      (by simpa only [one_mul] using h.terminal_balance)

theorem twoStatePreTheta_mem_Ioo (hc : 0 < c) : twoStatePreTheta p c η ∈ Set.Ioo 0 1 := by
  have hK := mul_pos p.Kpre0_pos (Real.exp_pos (p.np * p.f * η))
  exact ⟨LangmuirIsotherm.coverage_pos hK (pow_pos hc _),
    LangmuirIsotherm.coverage_lt_one hK (pow_pos hc _)⟩

theorem twoStatePreTheta_openSimplex (hc : 0 < c) :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => twoStatePreTheta p c η)) := by
  obtain ⟨hp, hl⟩ := twoStatePreTheta_mem_Ioo p (η := η) hc
  apply (withVacancy_open_iff _).2
  exact ⟨fun _ => hp, by simpa [vacancy] using sub_pos.mpr hl⟩

def twoStateMultistepCurrent (c η : ℝ) : ℝ :=
  p.kr * c ^ p.mr * twoStatePreTheta p c η ^ p.q * Real.exp (p.nr * p.β * p.f * η)

theorem twoStateMultistepCurrent_pos (hc : 0 < c) : 0 < twoStateMultistepCurrent p c η :=
  mul_pos (mul_pos (mul_pos p.kr_pos (pow_pos hc _))
    (pow_pos (twoStatePreTheta_mem_Ioo p hc).1 _)) (Real.exp_pos _)

private theorem hasDerivAt_langmuir_weight {w : ℝ → ℝ} {x d : ℝ}
    (hw : 0 < w x) (hd : HasDerivAt w (w x * d) x) :
    HasDerivAt (fun t => w t / (1 + w t))
      (w x / (1 + w x) * (d * (1 - w x / (1 + w x)))) x := by
  have hden : 0 < 1 + w x := by positivity
  apply (hd.fun_div (hd.const_add 1) hden.ne').congr_deriv
  field_simp

theorem hasDerivAt_twoStatePreTheta_eta (hc : 0 < c) :
    HasDerivAt (twoStatePreTheta p c)
      (twoStatePreTheta p c η * (p.np * p.f * (1 - twoStatePreTheta p c η))) η := by
  let w := fun x : ℝ => p.Kpre0 * Real.exp (p.np * p.f * x) * c ^ p.mp
  have hw : 0 < w η := mul_pos (mul_pos p.Kpre0_pos (Real.exp_pos _)) (pow_pos hc _)
  have hd : HasDerivAt w (w η * (p.np * p.f)) η := by
    apply ((((hasDerivAt_const_mul (x := η) (p.np * p.f)).exp).const_mul p.Kpre0).mul_const
      (c ^ p.mp)).congr_deriv
    dsimp [w]
    ring
  exact hasDerivAt_langmuir_weight hw hd

theorem hasDerivAt_twoStatePreTheta_c (hc : 0 < c) :
    HasDerivAt (fun x => twoStatePreTheta p x η)
      (twoStatePreTheta p c η * (p.mp / c * (1 - twoStatePreTheta p c η))) c := by
  let K := p.Kpre0 * Real.exp (p.np * p.f * η)
  have hw := mul_pos (mul_pos p.Kpre0_pos (Real.exp_pos (p.np * p.f * η))) (pow_pos hc p.mp)
  have hd : HasDerivAt (fun x : ℝ => K * x ^ p.mp) (K * c ^ p.mp * (p.mp / c)) c := by
    simpa only [mul_assoc] using (hasDerivAt_concentration_pow hc p.mp).const_mul K
  exact hasDerivAt_langmuir_weight hw hd

theorem apparentAlpha_twoStateMultistep (hc : 0 < c) :
    apparentAlpha p.f (twoStateMultistepCurrent p c) η =
      p.nr * p.β + (p.q * p.np : ℝ) * (1 - twoStatePreTheta p c η) := by
  have hd := hasDerivAt_twoStatePreTheta_eta p (η := η) hc
  unfold twoStateMultistepCurrent
  rw [alpha_of_coverage_rate p.q (mul_pos p.kr_pos (pow_pos hc _))
    p.f_pos (twoStatePreTheta_mem_Ioo p hc).1
    (s := p.np * (1 - twoStatePreTheta p c η)) (hd.congr_deriv (by ring))]
  ring

theorem reactionOrder_twoStateMultistep (hc : 0 < c) :
    reactionOrder (twoStateMultistepCurrent p) c η =
      p.mr + (p.q * p.mp : ℝ) * (1 - twoStatePreTheta p c η) := by
  have ht := (twoStatePreTheta_mem_Ioo p (η := η) hc).1
  have hd := hasDerivAt_pow_relative (hasDerivAt_twoStatePreTheta_c p (η := η) hc) p.q
  have hj := (((hasDerivAt_concentration_pow hc p.mr).const_mul p.kr).mul hd).mul_const
    (Real.exp (p.nr * p.β * p.f * η))
  rw [reactionOrder_eq_of_hasDerivAt (u := twoStateMultistepCurrent p) hj]
  dsimp [twoStateMultistepCurrent]
  have hk := p.kr_pos
  field_simp

theorem apparentAlpha_twoStateMultistep_lt_stoich (hc : 0 < c) :
    apparentAlpha p.f (twoStateMultistepCurrent p c) η < (p.q * p.np + p.nr : ℝ) := by
  rw [apparentAlpha_twoStateMultistep p hc]
  have ht := (twoStatePreTheta_mem_Ioo p (η := η) hc).1
  have hs : 0 < (p.q * p.np + p.nr : ℝ) := by exact_mod_cast p.stoich_pos
  have hb := sub_pos.mpr p.β_lt_one
  suffices 0 < (p.nr : ℝ) * (1 - p.β) + (p.q * p.np : ℝ) * twoStatePreTheta p c η by
    linarith only [this]
  rcases eq_or_lt_of_le (Nat.zero_le p.nr) with hn | hn
  · rw [← hn] at hs ⊢
    simp only [Nat.cast_zero, zero_mul, zero_add, add_zero] at hs ⊢
    exact mul_pos hs ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hn) hb) (by positivity)

theorem twoStatePreTheta_tendsto_one_atTop (hc : 0 < c) (hn : 1 ≤ p.np) :
    Tendsto (twoStatePreTheta p c) atTop (𝓝 1) := by
  have hn' : 0 < (p.np : ℝ) := by exact_mod_cast hn
  have he := Real.tendsto_exp_atTop.comp
    ((tendsto_const_mul_atTop_of_pos (mul_pos hn' p.f_pos)).2 tendsto_id)
  apply ((LangmuirIsotherm.coverage_tendsto_one (mul_pos p.Kpre0_pos (pow_pos hc p.mp))).comp
    he).congr
  intro x
  simp [Function.comp_def, twoStatePreTheta, LangmuirIsotherm.coverage, mul_right_comm]

theorem apparentAlpha_twoStateMultistep_tendsto_atTop (hc : 0 < c) (hn : 1 ≤ p.np) :
    Tendsto (apparentAlpha p.f (twoStateMultistepCurrent p c)) atTop (𝓝 (p.nr * p.β)) := by
  have h := (((twoStatePreTheta_tendsto_one_atTop p hc hn).const_sub 1).const_mul
    (p.q * p.np : ℝ)).const_add (p.nr * p.β)
  simpa only [sub_self, mul_zero, add_zero,
    ← apparentAlpha_twoStateMultistep p hc] using h

end TwoState

structure ThreeStateMultistepQEParams where
  K10 : ℝ
  K20 : ℝ
  kr : ℝ
  β : ℝ
  f : ℝ
  mr : ℕ
  nr : ℕ
  q : ℕ
  K10_pos : 0 < K10
  K20_pos : 0 < K20
  kr_pos : 0 < kr
  β_pos : 0 < β
  β_lt_one : β < 1
  f_pos : 0 < f
  nr_le_one : nr ≤ 1
  q_pos : 1 ≤ q

section ThreeState

variable (p : ThreeStateMultistepQEParams) {c η : ℝ}

def stepA (c η : ℝ) : ℝ := c * p.K10 * Real.exp (p.f * η)

def stepB (c η : ℝ) : ℝ := c * p.K20 * Real.exp (p.f * η)

/-- Successive equilibria for * ⇌ X₁ ⇌ X₂ and conservation of all three site populations. -/
structure ThreeStateCompetitivePreEquilibrium (p : ThreeStateMultistepQEParams)
    (c η θ₁ θ₂ θV : ℝ) : Prop where
  site_balance : θ₁ + θ₂ + θV = 1
  first_balance : stepA p c η * θV = θ₁
  second_balance : stepB p c η * θ₁ = θ₂

def threeStateTheta2 (c η : ℝ) : ℝ :=
  LangmuirIsotherm.competitiveCoverage
    ![p.K10 * Real.exp (p.f * η), p.K10 * p.K20 * Real.exp (2 * p.f * η)] ![c, c ^ 2] 1

private theorem terminal_weight :
    p.K10 * p.K20 * Real.exp (2 * p.f * η) * c ^ 2 = stepA p c η * stepB p c η := by
  rw [show 2 * p.f * η = p.f * η + p.f * η by ring, Real.exp_add]
  unfold stepA stepB
  ring

theorem threeStateTheta2_eq (c η : ℝ) :
    threeStateTheta2 p c η =
      stepA p c η * stepB p c η / (1 + stepA p c η + stepA p c η * stepB p c η) := by
  simp [threeStateTheta2, LangmuirIsotherm.competitiveCoverage, Fin.sum_univ_two, terminal_weight,
    show p.K10 * Real.exp (p.f * η) * c = stepA p c η by unfold stepA; ring, add_assoc]

theorem threeStateTheta2_eq_of_site_balance {θ₁ θ₂ θV : ℝ}
    (h : ThreeStateCompetitivePreEquilibrium p c η θ₁ θ₂ θV) : θ₂ = threeStateTheta2 p c η := by
  let K : Fin 2 → ℝ := ![p.K10 * Real.exp (p.f * η), p.K10 * p.K20 * Real.exp (2 * p.f * η)]
  let conc : Fin 2 → ℝ := ![c, c ^ 2]
  let θ : Fin 2 → ℝ := ![θ₁, θ₂]
  have hs : (∑ i, θ i) + θV = 1 := by simpa [θ, Fin.sum_univ_two] using h.site_balance
  have hb (i : Fin 2) : K i * conc i * θV = 1 * θ i := by
    fin_cases i
    · change p.K10 * Real.exp (p.f * η) * c * θV = 1 * θ₁
      simpa [stepA, mul_comm, mul_left_comm, mul_assoc] using h.first_balance
    · change p.K10 * p.K20 * Real.exp (2 * p.f * η) * c ^ 2 * θV = 1 * θ₂
      rw [terminal_weight, one_mul, ← h.second_balance, ← h.first_balance]
      ring
  simpa [threeStateTheta2, K, conc, θ] using
    LangmuirIsotherm.competitive_coverage_eq_of_site_balance K (fun _ => 1) conc θ θV
      (fun _ => one_ne_zero) hs hb 1

def threeStateMultistepCurrent (c η : ℝ) : ℝ :=
  p.kr * c ^ p.mr * threeStateTheta2 p c η ^ p.q * Real.exp (p.nr * p.β * p.f * η)

private theorem step_pos (hc : 0 < c) : 0 < stepA p c η ∧ 0 < stepB p c η :=
  ⟨mul_pos (mul_pos hc p.K10_pos) (Real.exp_pos _), mul_pos (mul_pos hc p.K20_pos) (Real.exp_pos _)⟩

theorem apparentAlpha_threeStateMultistep (hc : 0 < c) :
    apparentAlpha p.f (threeStateMultistepCurrent p c) η = p.nr * p.β +
      (p.q : ℝ) * (2 + stepA p c η) / (1 + stepA p c η + stepA p c η * stepB p c η) := by
  let a := stepA p c
  let b := stepB p c
  let D := fun x => 1 + a x + a x * b x
  obtain ⟨ha, hb⟩ : 0 < a η ∧ 0 < b η := step_pos p hc
  have hD : 0 < D η := by dsimp [D]; positivity
  have ht : 0 < threeStateTheta2 p c η := by
    rw [threeStateTheta2_eq]
    exact div_pos (mul_pos ha hb) hD
  have he := (hasDerivAt_const_mul (x := η) p.f).exp
  have da : HasDerivAt a (a η * p.f) η := by
    apply (he.const_mul (c * p.K10)).congr_deriv
    dsimp [a, stepA]
    ring
  have db : HasDerivAt b (b η * p.f) η := by
    apply (he.const_mul (c * p.K20)).congr_deriv
    dsimp [b, stepB]
    ring
  have dab := da.mul db
  have hd : HasDerivAt (threeStateTheta2 p c)
      (threeStateTheta2 p c η * (p.f * ((2 + a η) / D η))) η := by
    simp_rw [funext (threeStateTheta2_eq p c)]
    apply (dab.fun_div ((da.const_add 1).add dab) hD.ne').congr_deriv
    change ((a η * p.f * b η + a η * (b η * p.f)) * D η -
      a η * b η * (a η * p.f + (a η * p.f * b η + a η * (b η * p.f)))) / D η ^ 2 =
      a η * b η / D η * (p.f * ((2 + a η) / D η))
    field_simp
    dsimp [D]
    ring
  unfold threeStateMultistepCurrent
  rw [alpha_of_coverage_rate p.q (mul_pos p.kr_pos (pow_pos hc _)) p.f_pos ht hd]
  rw [mul_div_assoc]

theorem threeState_vs_twoState_alpha_diff (hc : 0 < c) :
    let a := stepA p c η
    let b := stepB p c η
    |apparentAlpha p.f (threeStateMultistepCurrent p c) η -
      (p.nr * p.β + (p.q : ℝ) * 2 / (1 + a * b))| =
      (p.q : ℝ) * (a * |a * b - 1|) / ((1 + a * b) * (1 + a + a * b)) := by
  dsimp only
  rw [apparentAlpha_threeStateMultistep p hc]
  obtain ⟨ha, hb⟩ := step_pos p (η := η) hc
  set a := stepA p c η
  set b := stepB p c η
  have h : p.nr * p.β + (p.q : ℝ) * (2 + a) / (1 + a + a * b) -
      (p.nr * p.β + (p.q : ℝ) * 2 / (1 + a * b)) =
      (p.q : ℝ) * a * (a * b - 1) / ((1 + a * b) * (1 + a + a * b)) := by
    field_simp
    ring
  rw [h, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (p.q : ℝ) * a by positivity),
    abs_of_pos (show 0 < (1 + a * b) * (1 + a + a * b) by positivity), mul_assoc]

theorem threeState_vs_twoState_alpha_le (hc : 0 < c) :
    let a := stepA p c η
    let b := stepB p c η
    |apparentAlpha p.f (threeStateMultistepCurrent p c) η -
      (p.nr * p.β + (p.q : ℝ) * 2 / (1 + a * b))| ≤ (p.q : ℝ) * (a / (1 + a + a * b)) := by
  dsimp only
  rw [threeState_vs_twoState_alpha_diff p hc]
  obtain ⟨ha, hb⟩ := step_pos p (η := η) hc
  set a := stepA p c η
  set b := stepB p c η
  have hab := mul_pos ha hb
  have h : |a * b - 1| ≤ 1 + a * b := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← mul_div_assoc, ← div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- At unit terminal weight the slopes coincide. The first intermediate occupies at least
half of the sites whenever its own weight is at least two. -/
theorem threeState_zero_slope_error_with_large_theta1 (hc : 0 < c)
    (hunit : stepA p c η * stepB p c η = 1) :
    let a := stepA p c η
    let b := stepB p c η
    |apparentAlpha p.f (threeStateMultistepCurrent p c) η -
      (p.nr * p.β + (p.q : ℝ) * 2 / (1 + a * b))| = 0 ∧
      (1 / 2 ≤ a / (1 + a + a * b) ↔ 2 ≤ a) := by
  dsimp only
  constructor
  · rw [threeState_vs_twoState_alpha_diff p hc, hunit]
    simp
  · rw [hunit, le_div_iff₀ (by linarith [(step_pos p (η := η) hc).1])]
    constructor <;> intro h <;> linarith

/-- For weights 4 and 1/4 the two slopes coincide with two thirds of the sites in X₁. -/
theorem threeState_zero_slope_error_example :
    ∃ p : ThreeStateMultistepQEParams,
      ThreeStateCompetitivePreEquilibrium p 1 0 (2 / 3) (1 / 6) (1 / 6) ∧
      |apparentAlpha p.f (threeStateMultistepCurrent p 1) 0 -
        (p.nr * p.β + (p.q : ℝ) * 2 / (1 + stepA p 1 0 * stepB p 1 0))| = 0 := by
  let p : ThreeStateMultistepQEParams :=
    { K10 := 4, K20 := 1 / 4, kr := 1, β := 1 / 2, f := 1, mr := 0, nr := 1, q := 1,
      K10_pos := by norm_num, K20_pos := by norm_num, kr_pos := by norm_num,
      β_pos := by norm_num, β_lt_one := by norm_num, f_pos := by norm_num,
      nr_le_one := by decide, q_pos := by decide }
  have ha : stepA p 1 0 = 4 := by norm_num [stepA, p]
  have hb : stepB p 1 0 = 1 / 4 := by norm_num [stepB, p]
  refine ⟨p, ?_, (threeState_zero_slope_error_with_large_theta1 p (by norm_num : (0 : ℝ) < 1)
    (by norm_num [ha, hb] : stepA p 1 0 * stepB p 1 0 = 1)).1⟩
  constructor <;> norm_num [ha, hb]

end ThreeState

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.MultistepModel
