import Physlib.Relativity.Causality.CausallyFollows
import Coelestis.SpecialRelativity.EnergyMomentum

/-!
# SR-13 · Two-body kinematics and threshold energies from four-momentum conservation (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/TwoBodyKinematics.lean`, under
the same names, reusing SR-06 (`Coelestis/SpecialRelativity/EnergyMomentum.lean`) and Physlib's
Minkowski product and reverse triangle inequality for future causal vectors
(`Lorentz.Vector.sqrt_add_sqrt_le_sqrt_add_of_causallyFollows`, `Physlib.Relativity.Causality`).

Proof sketch:
1. Fixed target: expand `⟪p_a + p_b, p_a + p_b⟫ₘ` bilinearly; `⟪p_a, (m_b c, 0⃗)⟫ₘ = p_a⁰ m_b c`.
2. Invariant-mass bound: by induction over the `Finset`, `Σ p_i` stays in the causal future of the
   origin and `(Σ m_i) c ≤ √⟪Σ p_i, Σ p_i⟫ₘ`, because `√⟪p_i, p_i⟫ₘ = m_i c` and the Minkowski norm
   is superadditive on future causal vectors (Physlib's reverse triangle inequality). Squaring gives
   the bound.
3. Threshold: substitute conservation into 2; the lab threshold combines 1 and 2 and divides by
   `2 m_b > 0`.
4. Centre-of-momentum frame: conservation gives `p₁⁰ + p₂⁰ = M c` and `p⃗₂ = -p⃗₁`; subtracting the
   two mass shells gives `E₁*`, and `|p⃗₁|² = (p₁⁰)² - m₁² c²` factorises as
   `c² (M² - (m₁ + m₂)²)(M² - (m₁ - m₂)²) / (4 M²)`.
5. Existence iff: necessity is the reverse triangle inequality; sufficiency is the explicit pair
   `p₁ = (E₁*/c; q, 0, 0)`, `p₂ = (E₂*/c; -q, 0, 0)` with `q = c twoBodyMomentum M m₁ m₂`.

Catalogue id SR-13.
-/


namespace Coelestis.SpecialRelativity

open Lorentz.Vector

/-- The Mandelstam invariant `s = ⟨p_a + p_b, p_a + p_b⟩` of two incoming four-momenta. -/
noncomputable def mandelstamS (pa pb : Lorentz.Vector 3) : ℝ := ⟪pa + pb, pa + pb⟫ₘ

/-- The two-body momentum, in mass units, of a final state of masses `m₁`, `m₂` with
centre-of-momentum mass `M`: `√((M² - (m₁ + m₂)²)(M² - (m₁ - m₂)²)) / (2 M)`. The physical momentum
is `c` times this. -/
noncomputable def twoBodyMomentum (M m₁ m₂ : ℝ) : ℝ :=
  √((M ^ 2 - (m₁ + m₂) ^ 2) * (M ^ 2 - (m₁ - m₂) ^ 2)) / (2 * M)

private lemma rest_timeComponent (m : ℝ) {c : ℝ} (hc : 0 < c) :
    (fourMomentum m c 0).timeComponent = m * c := by
  rw [fourMomentum_timeComponent, energy_zero]; field_simp

private lemma rest_spatialPart (m c : ℝ) : (fourMomentum m c 0).spatialPart = 0 := by
  rw [fourMomentum_spatialPart]; simp [momentum]

private lemma minkowskiProduct_rest (m : ℝ) {c : ℝ} (hc : 0 < c) (k : Lorentz.Vector 3) :
    ⟪k, fourMomentum m c 0⟫ₘ = k.timeComponent * (m * c) := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, rest_timeComponent m hc,
    rest_spatialPart, inner_zero_right, sub_zero]

private lemma rest_self (m : ℝ) {c : ℝ} (hc : 0 < c) :
    ⟪fourMomentum m c 0, fourMomentum m c 0⟫ₘ = m ^ 2 * c ^ 2 := by
  rw [minkowskiProduct_rest m hc, rest_timeComponent m hc]; ring

private lemma spatialPart_add' (u v : Lorentz.Vector 3) :
    (u + v).spatialPart = u.spatialPart + v.spatialPart := rfl

private lemma timeComponent_add' (u v : Lorentz.Vector 3) :
    (u + v).timeComponent = u.timeComponent + v.timeComponent := rfl

private lemma causallyFollows_of_shell {m c : ℝ} {p : Lorentz.Vector 3}
    (hshell : ⟪p, p⟫ₘ = m ^ 2 * c ^ 2) (hfut : 0 ≤ p.timeComponent) : causallyFollows 0 p :=
  causallyFollows_zero_iff.2 ⟨by rw [hshell]; positivity, hfut⟩

private lemma sqrt_shell {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c) {p : Lorentz.Vector 3}
    (hshell : ⟪p, p⟫ₘ = m ^ 2 * c ^ 2) : √⟪p, p⟫ₘ = m * c := by
  rw [hshell, ← mul_pow, Real.sqrt_sq (by positivity)]

/-- Inductive form of the invariant-mass bound. -/
private lemma sum_aux {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) :
    causallyFollows 0 (∑ i ∈ s, p i) ∧
      (∑ i ∈ s, m i) * c ≤ √⟪∑ i ∈ s, p i, ∑ i ∈ s, p i⟫ₘ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨causallyFollows_zero_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> simp
  | insert a s ha ih =>
    have hm' : ∀ i ∈ s, 0 ≤ m i := fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hs' : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2 :=
      fun i hi => hshell i (Finset.mem_insert_of_mem hi)
    have hf' : ∀ i ∈ s, 0 ≤ (p i).timeComponent :=
      fun i hi => hfut i (Finset.mem_insert_of_mem hi)
    obtain ⟨hcf, hle⟩ := ih hm' hs' hf'
    have hsa := hshell a (Finset.mem_insert_self a s)
    have hca := causallyFollows_of_shell hsa (hfut a (Finset.mem_insert_self a s))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨causallyFollows_zero_add_of_causallyFollows hca hcf, ?_⟩
    have htri := sqrt_add_sqrt_le_sqrt_add_of_causallyFollows hca hcf
    rw [sqrt_shell (hm a (Finset.mem_insert_self a s)) hc hsa] at htri
    linarith

/-- **Fixed-target invariant.** For `b` at rest and `a` on its mass shell,
`s = m_a² c² + m_b² c² + 2 E_a m_b` with `E_a = c p_a⁰`. -/
theorem mandelstamS_fixedTarget {ma mb c : ℝ} (hc : 0 < c) {pa : Lorentz.Vector 3}
    (hpa : ⟪pa, pa⟫ₘ = ma ^ 2 * c ^ 2) :
    mandelstamS pa (fourMomentum mb c 0) =
      ma ^ 2 * c ^ 2 + mb ^ 2 * c ^ 2 + 2 * (c * pa.timeComponent) * mb := by
  rw [mandelstamS, minkowskiProduct_add_self, hpa, minkowskiProduct_rest mb hc, rest_self mb hc]
  ring

/-- **Invariant-mass bound.** For on-shell, future-directed four-momenta `p i` with masses
`m i ≥ 0`, `(Σ m i)² c² ≤ ⟨Σ p i, Σ p i⟩`. -/
theorem sum_mass_sq_le_minkowskiProduct_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) :
    (∑ i ∈ s, m i) ^ 2 * c ^ 2 ≤ ⟪∑ i ∈ s, p i, ∑ i ∈ s, p i⟫ₘ := by
  obtain ⟨hcf, hle⟩ := sum_aux s hc hm hshell hfut
  have hnn := (causallyFollows_zero_iff.1 hcf).1
  have h0 : 0 ≤ (∑ i ∈ s, m i) * c := mul_nonneg (Finset.sum_nonneg hm) hc.le
  have := pow_le_pow_left₀ h0 hle 2
  rw [Real.sq_sqrt hnn, mul_pow] at this
  exact this

/-- **Threshold condition.** If `p_a + p_b = Σ p_f` with on-shell, future-directed final momenta of
masses `m_f ≥ 0`, then `(Σ m_f)² c² ≤ s`. -/
theorem threshold_of_conservation {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) {pa pb : Lorentz.Vector 3}
    (hcons : pa + pb = ∑ i ∈ s, p i) :
    (∑ i ∈ s, m i) ^ 2 * c ^ 2 ≤ mandelstamS pa pb := by
  rw [mandelstamS, hcons]
  exact sum_mass_sq_le_minkowskiProduct_sum s hc hm hshell hfut

/-- **Lab threshold energy.** For a target of mass `m_b > 0` at rest, a projectile on its mass shell
with energy `E_a = c p_a⁰`, and a final state of on-shell, future-directed particles of total mass
`M = Σ m_f`, `(M² - m_a² - m_b²) c² / (2 m_b) ≤ E_a`. -/
theorem threshold_energy_fixedTarget {ι : Type*} (s : Finset ι) {ma mb c M : ℝ} (hc : 0 < c)
    (hmb : 0 < mb) {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) (hM : ∑ i ∈ s, m i = M) {pa : Lorentz.Vector 3}
    (hpa : ⟪pa, pa⟫ₘ = ma ^ 2 * c ^ 2) (hcons : pa + fourMomentum mb c 0 = ∑ i ∈ s, p i) :
    (M ^ 2 - ma ^ 2 - mb ^ 2) * c ^ 2 / (2 * mb) ≤ c * pa.timeComponent := by
  have hth := threshold_of_conservation s hc hm hshell hfut hcons
  rw [mandelstamS_fixedTarget hc hpa, hM] at hth
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Components of conservation in the centre-of-momentum frame. -/
private lemma cm_components {M c : ℝ} (hc : 0 < c) {p₁ p₂ : Lorentz.Vector 3}
    (hcons : fourMomentum M c 0 = p₁ + p₂) :
    p₁.timeComponent + p₂.timeComponent = M * c ∧ p₂.spatialPart = -p₁.spatialPart := by
  have ht := congrArg Lorentz.Vector.timeComponent hcons
  have hs := congrArg Lorentz.Vector.spatialPart hcons
  rw [rest_timeComponent M hc, timeComponent_add'] at ht
  rw [rest_spatialPart, spatialPart_add'] at hs
  refine ⟨ht.symm, ?_⟩
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs.symm

/-- **Two-body energy in the centre-of-momentum frame.** If `(M c, 0⃗) = p₁ + p₂` with
`⟨p_k, p_k⟩ = m_k² c²` and `M > 0`, then `E₁* = c p₁⁰ = (M² + m₁² - m₂²) c² / (2 M)`. -/
theorem twoBody_energy {M m₁ m₂ c : ℝ} (hc : 0 < c) (hM : 0 < M) {p₁ p₂ : Lorentz.Vector 3}
    (hp₁ : ⟪p₁, p₁⟫ₘ = m₁ ^ 2 * c ^ 2) (hp₂ : ⟪p₂, p₂⟫ₘ = m₂ ^ 2 * c ^ 2)
    (hcons : fourMomentum M c 0 = p₁ + p₂) :
    c * p₁.timeComponent = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) * c ^ 2 / (2 * M) := by
  obtain ⟨ht, hs⟩ := cm_components hc hcons
  rw [minkowskiProduct_self_eq] at hp₁ hp₂
  rw [hs, norm_neg] at hp₂
  have hE : p₂.timeComponent = M * c - p₁.timeComponent := by linarith
  rw [hE] at hp₂
  rw [eq_div_iff (by positivity)]
  have key : 2 * M * c * p₁.timeComponent = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) * c ^ 2 := by
    linear_combination hp₁ - hp₂
  linear_combination key

/-- **Two-body momentum in the centre-of-momentum frame.** Under the hypotheses of `twoBody_energy`,
the two momenta are opposite and `|p⃗₁| = c √((M² - (m₁ + m₂)²)(M² - (m₁ - m₂)²)) / (2 M)`. -/
theorem twoBody_momentum {M m₁ m₂ c : ℝ} (hc : 0 < c) (hM : 0 < M) {p₁ p₂ : Lorentz.Vector 3}
    (hp₁ : ⟪p₁, p₁⟫ₘ = m₁ ^ 2 * c ^ 2) (hp₂ : ⟪p₂, p₂⟫ₘ = m₂ ^ 2 * c ^ 2)
    (hcons : fourMomentum M c 0 = p₁ + p₂) :
    p₂.spatialPart = -p₁.spatialPart ∧ ‖p₁.spatialPart‖ = c * twoBodyMomentum M m₁ m₂ := by
  have hE := twoBody_energy hc hM hp₁ hp₂ hcons
  obtain ⟨-, hs⟩ := cm_components hc hcons
  refine ⟨hs, ?_⟩
  rw [minkowskiProduct_self_eq] at hp₁
  set X := (M ^ 2 - (m₁ + m₂) ^ 2) * (M ^ 2 - (m₁ - m₂) ^ 2) with hX
  have ht : p₁.timeComponent = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) * c / (2 * M) := by
    apply mul_left_cancel₀ hc.ne'; rw [hE]; field_simp
  have hq : ‖p₁.spatialPart‖ ^ 2 = c ^ 2 * X / (4 * M ^ 2) := by
    have : ‖p₁.spatialPart‖ ^ 2 = p₁.timeComponent ^ 2 - m₁ ^ 2 * c ^ 2 := by linarith
    rw [this, ht, hX]; field_simp; ring
  have hXnn : 0 ≤ X := by
    have h1 : 0 ≤ c ^ 2 * X / (4 * M ^ 2) := hq ▸ sq_nonneg _
    have h2 : 0 ≤ c ^ 2 * X := by
      have := mul_nonneg h1 (by positivity : (0 : ℝ) ≤ 4 * M ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < c ^ 2)).1 h2
  have hrhs : 0 ≤ c * twoBodyMomentum M m₁ m₂ := by
    unfold twoBodyMomentum; positivity
  refine (pow_left_inj₀ (norm_nonneg _) hrhs two_ne_zero).1 ?_
  rw [hq, twoBodyMomentum, ← hX, mul_pow, div_pow, Real.sq_sqrt hXnn]
  ring

/-- The explicit four-vector `(a; q, 0, 0)`. -/
private def axisVector (a q : ℝ) : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => a) ![q, 0, 0] μ

private lemma axisVector_add_inl (a b q r : ℝ) :
    (axisVector a q + axisVector b r) (Sum.inl 0) = a + b := rfl

private lemma axisVector_self (a q : ℝ) : ⟪axisVector a q, axisVector a q⟫ₘ = a ^ 2 - q ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [axisVector]; ring

/-- **Two-body threshold in the centre-of-momentum frame.** For `M > 0` and `m₁, m₂ ≥ 0`, total
four-momentum `(M c, 0⃗)` can be shared by two on-shell, future-directed particles of masses `m₁`,
`m₂` if and only if `m₁ + m₂ ≤ M`. -/
theorem exists_twoBody_iff {M m₁ m₂ c : ℝ} (hc : 0 < c) (hM : 0 < M) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) :
    (∃ p₁ p₂ : Lorentz.Vector 3, ⟪p₁, p₁⟫ₘ = m₁ ^ 2 * c ^ 2 ∧ ⟪p₂, p₂⟫ₘ = m₂ ^ 2 * c ^ 2 ∧
        0 ≤ p₁.timeComponent ∧ 0 ≤ p₂.timeComponent ∧ fourMomentum M c 0 = p₁ + p₂) ↔
      m₁ + m₂ ≤ M := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, hf₁, hf₂, hcons⟩
    have hc₁ := causallyFollows_of_shell hp₁ hf₁
    have hc₂ := causallyFollows_of_shell hp₂ hf₂
    have htri := sqrt_add_sqrt_le_sqrt_add_of_causallyFollows hc₁ hc₂
    rw [sqrt_shell hm₁ hc hp₁, sqrt_shell hm₂ hc hp₂, ← hcons,
      sqrt_shell hM.le hc (rest_self M hc)] at htri
    have : (m₁ + m₂) * c ≤ M * c := by linarith
    exact le_of_mul_le_mul_right this hc
  · intro hle
    set X := (M ^ 2 - (m₁ + m₂) ^ 2) * (M ^ 2 - (m₁ - m₂) ^ 2) with hX
    have hXnn : 0 ≤ X := by
      have : X = (M - m₁ - m₂) * (M + m₁ + m₂) * ((M - m₁ + m₂) * (M + m₁ - m₂)) := by
        rw [hX]; ring
      rw [this]
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
      exact mul_nonneg (by linarith) (by linarith)
    set q := c * twoBodyMomentum M m₁ m₂ with hq
    have hq2 : q ^ 2 = c ^ 2 * X / (4 * M ^ 2) := by
      rw [hq, twoBodyMomentum, ← hX, mul_pow, div_pow, Real.sq_sqrt hXnn]; ring
    refine ⟨axisVector ((M ^ 2 + m₁ ^ 2 - m₂ ^ 2) * c / (2 * M)) q,
      axisVector ((M ^ 2 - m₁ ^ 2 + m₂ ^ 2) * c / (2 * M)) (-q), ?_, ?_, ?_, ?_, ?_⟩
    · rw [axisVector_self, hq2, hX]; field_simp; ring
    · rw [axisVector_self, neg_sq, hq2, hX]; field_simp; ring
    · show 0 ≤ (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) * c / (2 * M)
      apply div_nonneg (mul_nonneg ?_ hc.le) (by positivity)
      nlinarith
    · show 0 ≤ (M ^ 2 - m₁ ^ 2 + m₂ ^ 2) * c / (2 * M)
      apply div_nonneg (mul_nonneg ?_ hc.le) (by positivity)
      nlinarith
    · funext μ
      rcases μ with i | i
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        show (fourMomentum M c 0).timeComponent = _
        rw [rest_timeComponent M hc, axisVector_add_inl]
        field_simp; ring
      · have h0 : fourMomentum M c 0 (Sum.inr i) = 0 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (rest_spatialPart M c)
          simpa [spatialPart_apply_eq_toCoord] using this
        rw [h0]
        fin_cases i <;> simp [axisVector]

end Coelestis.SpecialRelativity
