import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChemPaperLib.Thermodynamics.LegendreStability

open Set
open scoped Topology Pointwise
noncomputable section

variable {V N : Type*}

/-- Conjugation in the scalar variable, restricted to the given primal domain. -/
def legendreStar (u : ℝ → ℝ) (dom : Set ℝ) (t : ℝ) : ℝ :=
  sSup ((fun s => t * s - u s) '' dom)

/-- Partial transform in entropy. The spectator state may be a pair of volume and composition. -/
def helmholtzF (U : ℝ → V → ℝ) (domS : Set ℝ) (T : ℝ) (v : V) : ℝ :=
  sInf ((fun S => U S v - T * S) '' domS)

/-- Partial transform in volume at fixed temperature and composition. -/
def gibbsG (F : ℝ → ℝ → N → ℝ) (domV : Set ℝ) (T p : ℝ) (n : N) : ℝ :=
  sInf ((fun v => F T v n + p * v) '' domV)

/-- On a nonempty entropy domain these are exactly the temperatures with a finite infimum. -/
def temperatureDomain (U : ℝ → V → ℝ) (domS : Set ℝ) (v : V) : Set ℝ :=
  {T | BddBelow ((fun S => U S v - T * S) '' domS)}

theorem legendreStar_add_ge (u : ℝ → ℝ) {dom : Set ℝ} {s t : ℝ} (hs : s ∈ dom)
    (hb : BddAbove ((fun x => t * x - u x) '' dom)) :
    t * s ≤ legendreStar u dom t + u s :=
  sub_le_iff_le_add.mp (le_csSup hb (mem_image_of_mem _ hs))

theorem helmholtzF_eq_neg_legendreStar (U : ℝ → V → ℝ) (domS : Set ℝ) (T : ℝ) (v : V) :
    helmholtzF U domS T v = -legendreStar (fun s => U s v) domS T := by
  unfold helmholtzF legendreStar
  rw [← Real.sInf_neg, ← Set.image_neg_eq_neg, Set.image_image]
  simp

/-- A lower envelope of affine functions is concave on its whole finite domain. -/
private theorem concaveOn_affine_inf {X : Type*} {d : Set X} (hd : d.Nonempty)
    (c m : X → ℝ) :
    ConcaveOn ℝ {t : ℝ | BddBelow ((fun x => c x + t * m x) '' d)}
      (fun t => sInf ((fun x => c x + t * m x) '' d)) := by
  have bound {t u a b L M : ℝ} (ht : L ∈ lowerBounds ((fun x => c x + t * m x) '' d))
      (hu : M ∈ lowerBounds ((fun x => c x + u * m x) '' d))
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a * L + b * M ∈ lowerBounds ((fun x => c x + (a * t + b * u) * m x) '' d) := by
    rintro _ ⟨x, hx, rfl⟩
    calc
      _ ≤ a * (c x + t * m x) + b * (c x + u * m x) :=
        add_le_add (mul_le_mul_of_nonneg_left (ht (mem_image_of_mem _ hx)) ha)
          (mul_le_mul_of_nonneg_left (hu (mem_image_of_mem _ hx)) hb)
      _ = _ := by linear_combination c x * hab
  constructor
  · rintro t ⟨L, hL⟩ u ⟨M, hM⟩ a b ha hb hab
    exact ⟨_, bound hL hM ha hb hab⟩
  · intro t ht u hu a b ha hb hab
    exact le_csInf (hd.image _) (bound (fun _ hx => csInf_le ht hx)
      (fun _ hx => csInf_le hu hx) ha hb hab)

theorem helmholtzF_concave_in_T (U : ℝ → V → ℝ) {domS : Set ℝ} (hd : domS.Nonempty) (v : V) :
    ConcaveOn ℝ (temperatureDomain U domS v) (fun T => helmholtzF U domS T v) := by
  simpa [temperatureDomain, helmholtzF, sub_eq_add_neg] using
    concaveOn_affine_inf hd (fun s => U s v) (fun s => -s)

theorem gibbsG_concave_in_p (F : ℝ → ℝ → N → ℝ) {domV : Set ℝ} (hd : domV.Nonempty)
    (T : ℝ) (n : N) :
    ConcaveOn ℝ {p : ℝ | BddBelow ((fun v => F T v n + p * v) '' domV)}
      (fun p => gibbsG F domV T p n) :=
  concaveOn_affine_inf hd (fun v => F T v n) id

/-- Partial minimization preserves joint convexity in the remaining variables.
The product domain permits independent choices of approximately minimizing entropies. -/
theorem helmholtzF_convex_in_Vn [AddCommGroup V] [Module ℝ V] (U : ℝ → V → ℝ)
    {domS : Set ℝ} {domVn : Set V} (hd : domS.Nonempty) (T : ℝ)
    (hU : ConvexOn ℝ (domS ×ˢ domVn) (fun z => U z.1 z.2))
    (hfin : ∀ v ∈ domVn, T ∈ temperatureDomain U domS v) :
    ConvexOn ℝ domVn (helmholtzF U domS T) := by
  have mix {s r : ℝ} {v w : V} (hs : s ∈ domS) (hr : r ∈ domS) (hv : v ∈ domVn)
      (hw : w ∈ domVn) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :=
    hU.1 (x := (s, v)) ⟨hs, hv⟩ (y := (r, w)) ⟨hr, hw⟩ ha hb hab
  apply convexOn_iff_forall_pos.mpr
  constructor
  · intro v hv w hw a b ha hb hab
    exact (mix hd.some_mem hd.some_mem hv hw ha hb hab).2
  · intro v hv w hw a b ha hb hab
    simp only [smul_eq_mul]
    apply le_iff_forall_pos_lt_add.mpr
    intro ε hε
    obtain ⟨_, ⟨s, hs, rfl⟩, h₁⟩ := Real.lt_sInf_add_pos
      (hd.image (fun s => U s v - T * s)) hε
    obtain ⟨_, ⟨r, hr, rfl⟩, h₂⟩ := Real.lt_sInf_add_pos
      (hd.image (fun r => U r w - T * r)) hε
    have hmem := mix hs hr hv hw ha.le hb.le hab
    have hcv := hU.2 (x := (s, v)) ⟨hs, hv⟩ (y := (r, w)) ⟨hr, hw⟩ ha.le hb.le hab
    change U (a * s + b * r) (a • v + b • w) ≤ a * U s v + b * U r w at hcv
    change U s v - T * s < helmholtzF U domS T v + ε at h₁
    change U r w - T * r < helmholtzF U domS T w + ε at h₂
    calc
      _ ≤ U (a * s + b * r) (a • v + b • w) - T * (a * s + b * r) :=
        csInf_le (hfin _ hmem.2) (mem_image_of_mem _ hmem.1)
      _ ≤ a * (U s v - T * s) + b * (U r w - T * r) := by linarith only [hcv]
      _ < a * (helmholtzF U domS T v + ε) + b * (helmholtzF U domS T w + ε) :=
        add_lt_add (mul_lt_mul_of_pos_left h₁ ha) (mul_lt_mul_of_pos_left h₂ hb)
      _ = _ := by linear_combination ε * hab

/-- One-dimensional Fenchel–Moreau recovery on a closed convex entropy domain.
Membership of the evaluation point witnesses properness for the real-valued energy.
Only finite dual temperatures enter the supremum. -/
theorem biconjugate_eq_of_convex_lsc (U : ℝ → V → ℝ) {domS : Set ℝ} (v : V) {s : ℝ}
    (hs : s ∈ domS) (hclosed : IsClosed domS)
    (hcv : ConvexOn ℝ domS (fun x => U x v)) (hlsc : LowerSemicontinuousOn (fun x => U x v) domS) :
    U s v = sSup ((fun t => helmholtzF U domS t v + t * s) '' temperatureDomain U domS v) := by
  have lower {t c : ℝ} (h : ∀ y ∈ domS, t * y + c ≤ U y v) :
      c ∈ lowerBounds ((fun y => U y v - t * y) '' domS) := by
    rintro _ ⟨y, hy, rfl⟩
    linarith [h y hy]
  have upper : U s v ∈ upperBounds
      ((fun t => helmholtzF U domS t v + t * s) '' temperatureDomain U domS v) := by
    rintro _ ⟨t, ht, rfl⟩
    have h : helmholtzF U domS t v ≤ U s v - t * s := csInf_le ht (mem_image_of_mem _ hs)
    linarith
  apply le_antisymm
  · apply le_of_forall_lt_imp_le_of_dense
    intro z hz
    obtain ⟨t, c, h, he⟩ := hcv.exists_affine_le_of_lt_real hs hz hclosed hlsc
    have ht : t ∈ temperatureDomain U domS v := ⟨c, lower h⟩
    have hc : c ≤ helmholtzF U domS t v := le_csInf ((Set.nonempty_of_mem hs).image _) (lower h)
    exact (show z ≤ helmholtzF U domS t v + t * s by linarith).trans
      (le_csSup ⟨_, upper⟩ (mem_image_of_mem _ ht))
  · obtain ⟨t, c, h⟩ := hcv.exists_affine_le_real hclosed hlsc
    exact csSup_le (Nonempty.image _ ⟨t, c, lower h⟩) upper

/-- Constant-volume heat capacity at a regular temperature. -/
def heatCapacity (T FTT : ℝ) : ℝ := -T * FTT

theorem heatCapacity_nonneg {F : ℝ → ℝ} {I : Set ℝ} {T FTT : ℝ} (hI : IsOpen I)
    (hT : T ∈ I) (hpos : 0 < T) (hF : ContDiffOn ℝ 2 F I) (hc : ConcaveOn ℝ I F)
    (hTT : HasDerivAt (deriv F) FTT T) : 0 ≤ heatCapacity T FTT := by
  have hanti := hc.antitoneOn_deriv fun x hx =>
    (hF.contDiffAt (hI.mem_nhds hx)).differentiableAt (by decide)
  have h := hanti.derivWithin_nonpos (x := T)
  rw [derivWithin_of_isOpen hI hT, hTT.deriv] at h
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le) h

/-- Isothermal pressure as a function of volume, with temperature and composition fixed. -/
def pressure (F : ℝ → ℝ) (v : ℝ) : ℝ := -deriv F v

theorem pressure_strictAntiOn {F : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    (hF : ContDiffOn ℝ 2 F I) (hpos : ∀ v ∈ I, 0 < deriv (deriv F) v) :
    StrictAntiOn (pressure F) I := by
  have h₁ : ContDiffOn ℝ 1 (deriv F) I := hF.deriv_of_isOpen hI (by decide)
  apply strictAntiOn_of_deriv_neg hc h₁.continuousOn.neg
  intro v hv
  have hv' := interior_subset hv
  have hd := ((h₁.contDiffAt (hI.mem_nhds hv')).differentiableAt one_ne_zero).hasDerivAt.neg
  exact hd.deriv ▸ neg_lt_zero.mpr (hpos v hv')

/-- Isothermal compressibility on the regular branch of the pressure law. -/
def isothermalCompressibility (v FVV : ℝ) : ℝ := 1 / (v * FVV)

theorem isothermalCompressibility_pos {v FVV : ℝ} (hv : 0 < v) (hVV : 0 < FVV) :
    0 < isothermalCompressibility v FVV := one_div_pos.mpr (mul_pos hv hVV)

/-- The local inverse is the volume response to pressure. Its derivative gives the same
compressibility as the curvature formula. The two neighborhood identities specify the inverse. -/
theorem isothermalCompressibility_localInverse {F : ℝ → ℝ} {I : Set ℝ} {v FVV : ℝ}
    (hI : IsOpen I) (hvI : v ∈ I) (hF : ContDiffOn ℝ 2 F I)
    (h₂ : HasDerivAt (deriv F) FVV v) (hv : 0 < v) (hVV : 0 < FVV) :
    HasDerivAt (pressure F) (-FVV) v ∧
    ∃ volume : ℝ → ℝ,
      (∀ᶠ w in 𝓝 v, volume (pressure F w) = w) ∧
      (∀ᶠ p in 𝓝 (pressure F v), pressure F (volume p) = p) ∧
      HasDerivAt volume (-(1 / FVV)) (pressure F v) ∧
      deriv volume (pressure F v) < 0 ∧
      isothermalCompressibility v FVV = -(1 / v) * deriv volume (pressure F v) ∧
      0 < isothermalCompressibility v FVV := by
  have h₁ : ContDiffOn ℝ 1 (deriv F) I := hF.deriv_of_isOpen hI (by decide)
  have hd : HasStrictDerivAt (pressure F) (-FVV) v :=
    ((h₁.contDiffAt (hI.mem_nhds hvI)).hasStrictDerivAt h₂ one_ne_zero).neg
  have hn : -FVV ≠ 0 := neg_ne_zero.mpr hVV.ne'
  let volume := hd.localInverse (pressure F) (-FVV) v hn
  have hinv : HasDerivAt volume (-(1 / FVV)) (pressure F v) := by
    simpa [volume, one_div] using (hd.to_localInverse hn).hasDerivAt
  refine ⟨hd.hasDerivAt, volume, hd.eventually_left_inverse hn, hd.eventually_right_inverse hn,
    hinv, ?_, ?_, isothermalCompressibility_pos hv hVV⟩
  · rw [hinv.deriv]
    exact neg_lt_zero.mpr (one_div_pos.mpr hVV)
  · simp [isothermalCompressibility, hinv.deriv, one_div, mul_comm]

end
end ChemPaperLib.Thermodynamics.LegendreStability
