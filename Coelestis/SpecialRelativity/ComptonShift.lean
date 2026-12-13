import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Coelestis.SpecialRelativity.EnergyMomentum

/-!
# SR-10 · Compton wavelength shift from four-momentum conservation (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/ComptonShift.lean`, under the
same names, reusing SR-06 (`Coelestis/SpecialRelativity/EnergyMomentum.lean`) and Physlib's
Minkowski product.

Proof sketch:
1. `p' = k + p - k'`; expanding `⟪p', p'⟫ₘ = m²c²` bilinearly with `⟪k, k⟫ₘ = ⟪k', k'⟫ₘ = 0`,
   `⟪p, p⟫ₘ = m²c²` (SR-06.1) and `⟪q, p⟫ₘ = q⁰ m c` for the electron at rest gives
   `⟪k, k'⟫ₘ = m c (k⁰ - k'⁰)`.
2. For a null vector with `k⁰ ≥ 0`, `|k⃗| = k⁰` (SR-06.7), and `k⃗ · k⃗' = |k⃗| |k⃗'| cos θ`
   (Mathlib's `cos_angle_mul_norm_mul_norm`), so `⟪k, k'⟫ₘ = k⁰ k'⁰ (1 - cos θ)`.
3. Substituting `k⁰ = h/λ`, `k'⁰ = h/λ'` and clearing denominators gives `λ' - λ = (h/(mc))(1 - cos θ)`.
4. `0 ≤ 1 - cos θ ≤ 2`, with `cos θ = -1 ↔ θ = π` and `cos θ = 1 ↔ θ = 0` for the unoriented angle.

Catalogue id SR-10 (propositions SR-10.1–SR-10.7).
-/


namespace Coelestis.SpecialRelativity

open Lorentz.Vector InnerProductGeometry

/-- The Compton shift `Δλ(θ) = (h / (m c)) (1 - cos θ)` at scattering angle `θ`. -/
noncomputable def comptonShift (h m c θ : ℝ) : ℝ := h / (m * c) * (1 - Real.cos θ)

private lemma restFourMomentum_timeComponent (m : ℝ) {c : ℝ} (hc : 0 < c) :
    (fourMomentum m c 0).timeComponent = m * c := by
  rw [fourMomentum_timeComponent, energy_zero]; field_simp

private lemma restFourMomentum_spatialPart (m c : ℝ) : (fourMomentum m c 0).spatialPart = 0 := by
  rw [fourMomentum_spatialPart]; simp [momentum]

private lemma minkowskiProduct_restFourMomentum (m : ℝ) {c : ℝ} (hc : 0 < c)
    (k : Lorentz.Vector 3) : ⟪k, fourMomentum m c 0⟫ₘ = k.timeComponent * (m * c) := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, restFourMomentum_timeComponent m hc,
    restFourMomentum_spatialPart, inner_zero_right, sub_zero]

private lemma timeComponent_eq_norm_of_null {k : Lorentz.Vector 3} (hk : ⟪k, k⟫ₘ = 0)
    (hk0 : 0 ≤ k.timeComponent) : k.timeComponent = ‖k.spatialPart‖ := by
  simpa using massless_energy_eq 1 k hk hk0

/-- `Δλ = (h/(mc)) (1 - cos θ)` equals `2h/(mc)` exactly when `cos θ = -1`. -/
private lemma comptonShift_eq_max_iff {h m c : ℝ} (hh : 0 < h) (hm : 0 < m) (hc : 0 < c) (θ : ℝ) :
    comptonShift h m c θ = 2 * h / (m * c) ↔ Real.cos θ = -1 := by
  have hk : 0 < h / (m * c) := by positivity
  rw [comptonShift, show 2 * h / (m * c) = h / (m * c) * 2 by ring, mul_right_inj' hk.ne']
  constructor <;> intro e <;> linarith

private lemma comptonShift_eq_zero_iff {h m c : ℝ} (hh : 0 < h) (hm : 0 < m) (hc : 0 < c)
    (θ : ℝ) : comptonShift h m c θ = 0 ↔ Real.cos θ = 1 := by
  have hk : h / (m * c) ≠ 0 := by positivity
  rw [comptonShift, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (e | e)
    · exact absurd e hk
    · exact e.symm
  · intro e; exact Or.inr e.symm

/-- **Invariant form of conservation.** If `k + (mc, 0⃗) = k' + p'` with null `k`, `k'` and
`⟪p', p'⟫ₘ = m²c²`, then `⟪k, k'⟫ₘ = m c (k⁰ - k'⁰)`. -/
theorem compton_invariant {m c : ℝ} (hc : 0 < c) {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    ⟪k, k'⟫ₘ = m * c * (k.timeComponent - k'.timeComponent) := by
  have hp : p' = k + fourMomentum m c 0 - k' := by rw [hcons]; abel
  have hPP := minkowskiProduct_fourMomentum_self (m := m) hc (v := 0) (by simpa using hc)
  have h1 := minkowskiProduct_restFourMomentum m hc k
  have h2 := minkowskiProduct_restFourMomentum m hc k'
  rw [hp] at hp'
  simp only [map_add, map_sub, add_apply, sub_apply] at hp'
  rw [minkowskiProduct_symm (fourMomentum m c 0) k, minkowskiProduct_symm (fourMomentum m c 0) k',
    minkowskiProduct_symm k' k] at hp'
  linear_combination -hp' / 2 + hk / 2 + hk' / 2 + hPP / 2 + h1 - h2

/-- **Compton relation in momentum form.** With `θ` the angle between the photon momenta,
`k⁰ k'⁰ (1 - cos θ) = m c (k⁰ - k'⁰)`. -/
theorem compton_scattering_relation {m c : ℝ} (hc : 0 < c) {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hk0 : 0 ≤ k.timeComponent)
    (hk'0 : 0 ≤ k'.timeComponent) (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    k.timeComponent * k'.timeComponent * (1 - Real.cos (angle k.spatialPart k'.spatialPart)) =
      m * c * (k.timeComponent - k'.timeComponent) := by
  have h := compton_invariant hc hk hk' hp' hcons
  rw [minkowskiProduct_eq_timeComponent_spatialPart, ← cos_angle_mul_norm_mul_norm,
    ← timeComponent_eq_norm_of_null hk hk0, ← timeComponent_eq_norm_of_null hk' hk'0] at h
  linear_combination h

/-- **Compton formula, energy form.** With photon energies `E = c k⁰`, `E' = c k'⁰`,
`E' = E / (1 + (E / (m c²)) (1 - cos θ))`. -/
theorem compton_energy {m c : ℝ} (hm : 0 < m) (hc : 0 < c) {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hk0 : 0 ≤ k.timeComponent)
    (hk'0 : 0 ≤ k'.timeComponent) (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    c * k'.timeComponent = c * k.timeComponent /
      (1 + c * k.timeComponent / (m * c ^ 2) *
        (1 - Real.cos (angle k.spatialPart k'.spatialPart))) := by
  have h := compton_scattering_relation hc hk hk' hk0 hk'0 hp' hcons
  have hcos : 0 ≤ 1 - Real.cos (angle k.spatialPart k'.spatialPart) := by
    linarith [Real.cos_le_one (angle k.spatialPart k'.spatialPart)]
  have hden : 0 < 1 + c * k.timeComponent / (m * c ^ 2) *
      (1 - Real.cos (angle k.spatialPart k'.spatialPart)) := by positivity
  rw [eq_div_iff hden.ne']
  field_simp
  linear_combination h

/-- **Compton wavelength shift.** If the photon energies are `E = hc/λ` and `E' = hc/λ'`, then
`λ' - λ = (h / (m c)) (1 - cos θ)`. -/
theorem compton_shift {h m c lam lam' : ℝ} (hh : 0 < h) (hm : 0 < m) (hc : 0 < c)
    (hlam : 0 < lam) (hlam' : 0 < lam') {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hE : c * k.timeComponent = h * c / lam)
    (hE' : c * k'.timeComponent = h * c / lam') (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    lam' - lam = comptonShift h m c (angle k.spatialPart k'.spatialPart) := by
  have e : k.timeComponent = h / lam := by
    apply mul_left_cancel₀ hc.ne'; rw [hE]; ring
  have e' : k'.timeComponent = h / lam' := by
    apply mul_left_cancel₀ hc.ne'; rw [hE']; ring
  have hr := compton_scattering_relation hc hk hk' (by rw [e]; positivity) (by rw [e']; positivity)
    hp' hcons
  rw [e, e'] at hr
  rw [comptonShift]
  field_simp at hr ⊢
  linear_combination -hr

/-- No shift in the forward direction: `Δλ(0) = 0`. -/
theorem comptonShift_zero (h m c : ℝ) : comptonShift h m c 0 = 0 := by
  simp [comptonShift]

/-- Back-scattering: `Δλ(π) = 2h / (m c)`. -/
theorem comptonShift_pi (h m c : ℝ) : comptonShift h m c Real.pi = 2 * h / (m * c) := by
  rw [comptonShift, Real.cos_pi]; ring

/-- The shift lies between `0` and `2h / (m c)` (for `h ≥ 0`, `m > 0`, `c > 0`). -/
theorem comptonShift_nonneg_le {h m c : ℝ} (hh : 0 ≤ h) (hm : 0 < m) (hc : 0 < c) (θ : ℝ) :
    0 ≤ comptonShift h m c θ ∧ comptonShift h m c θ ≤ 2 * h / (m * c) := by
  have hk : 0 ≤ h / (m * c) := by positivity
  rw [comptonShift, show 2 * h / (m * c) = h / (m * c) * 2 by ring]
  constructor
  · exact mul_nonneg hk (by linarith [Real.cos_le_one θ])
  · exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos θ]) hk

/-- **Maximal and vanishing shift in a scattering event.** Under the hypotheses of `compton_shift`,
`λ' - λ ≤ 2h/(mc)` with equality exactly for back-scattering (`θ = π`), and `λ' = λ` exactly for
forward scattering (`θ = 0`). -/
theorem compton_shift_max_and_zero {h m c lam lam' : ℝ} (hh : 0 < h) (hm : 0 < m) (hc : 0 < c)
    (hlam : 0 < lam) (hlam' : 0 < lam') {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hE : c * k.timeComponent = h * c / lam)
    (hE' : c * k'.timeComponent = h * c / lam') (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    lam' - lam ≤ 2 * h / (m * c) ∧
      (lam' - lam = 2 * h / (m * c) ↔ angle k.spatialPart k'.spatialPart = Real.pi) ∧
      (lam' = lam ↔ angle k.spatialPart k'.spatialPart = 0) := by
  have hs := compton_shift hh hm hc hlam hlam' hk hk' hE hE' hp' hcons
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]; exact (comptonShift_nonneg_le hh.le hm hc _).2
  · rw [hs, comptonShift_eq_max_iff hh hm hc, cos_eq_neg_one_iff_angle_eq_pi]
  · rw [← sub_eq_zero, hs, comptonShift_eq_zero_iff hh hm hc, cos_eq_one_iff_angle_eq_zero]

end Coelestis.SpecialRelativity
