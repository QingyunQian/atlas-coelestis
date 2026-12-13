import Coelestis.Microstructure.HerringBalance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# MK-08 · von Neumann–Mullins law for a two-dimensional grain

**Theory.** In a two-dimensional polycrystal whose grain boundaries all have the same energy
(tension) `γ` and mobility `M`, every boundary moves along its normal with speed `v = M γ κ`
(curvature-driven motion, MK-09), and boundaries meet three at a time at triple junctions in
Herring balance (MK-05), hence at 120°. The area `A` of a grain with `n` sides then changes at the
rate `dA/dt = (π M γ / 3)(n − 6)`, independent of the grain's size and shape: grains with fewer
than six sides shrink, six-sided grains keep their area, grains with more than six sides grow.

**Setting.** One grain at one instant. Its boundary is a closed curve made of `n` smooth sides,
traversed counter-clockwise (interior on the left). Side `k` is parametrised by arc length on
`[0, L k]`; `κ k s` is its signed curvature (positive where the side bends towards the grain's
interior) and `v k s` its inward normal velocity. At the vertex `k` (where side `k` ends and side
`k + 1` begins) three boundaries meet, with unit tangent vectors `a k`, `b k`, `c k` in
`EuclideanSpace ℝ (Fin 2)` pointing away from the junction: `a k` and `b k` are the two sides of
this grain and `c k` is the third boundary, between the two neighbouring grains. `ext k` is the
exterior (turning) angle of the boundary at vertex `k`.

**Assumptions, all explicit hypotheses (none is proved here).**
* `hbal` — isotropic Herring balance at every junction, `γ a + γ b + γ c = 0` with `γ > 0` (MK-05).
* `hext` — the grain occupies the sector between its two sides, so the tangent turns by
  `π − ∠(a k, b k)` at the vertex (the exterior angle of a corner with unoriented interior angle
  `∠(a k, b k)`).
* `hUmlauf` — Hopf's Umlaufsatz for the closed piecewise-smooth boundary: the total turning of the
  tangent, curvature integrals of the sides plus exterior angles at the corners, is `2π`.
* `hv` — curvature-driven motion `v = M γ κ` along every side (MK-09).
* `harea` — the rate of change of the enclosed area is minus the integral of the inward normal
  velocity over the boundary, `dA/dt = −∮ v ds` (Reynolds transport for a moving domain).

**Statements.** Exterior angle `π/3` at each junction (from MK-05's 120° angles); total curvature of
the sides `∑ₖ ∫ κ ds = 2π − n π / 3`; the von Neumann–Mullins law; the sign of the rate; and, for
constant `n` on a time interval, the area is linear in time, `A(t) = A(0) + (π M γ / 3)(n − 6) t`.

**Proof sketch.** MK-05 (`isotropic_junction_angles`) gives `∠(a k, b k) = 2π/3`, so every exterior
angle is `π/3` and the Umlaufsatz leaves `∑ₖ ∫ κ ds = 2π − n π / 3`. Integrating `v = M γ κ` side
by side and inserting into `dA/dt = −∮ v ds` gives `−M γ (2π − n π / 3) = (π M γ / 3)(n − 6)`. The
linear evolution follows from the mean value theorem.

**Not covered.** The Umlaufsatz, the transport identity and the velocity law themselves (inputs);
existence and regularity of the boundary motion; topological events (side-switching T1 and grain
vanishing T2), which change `n`; anisotropic boundary energy or mobility; triple-junction drag;
three dimensions (MacPherson–Srolovitz).

Catalogue id MK-08 (propositions MK-08.1 to MK-08.5).
-/

namespace Coelestis.Microstructure

open InnerProductGeometry Real

/-- **Exterior angle at an isotropic triple junction (MK-08.1).** If three boundaries of equal
tension `γ > 0` with unit tangents `a, b, c` are in Herring balance, and the grain lies in the sector
between `a` and `b`, the boundary of the grain turns by `π/3` at the junction. -/
theorem exterior_angle_eq_pi_div_three (γ ext : ℝ) (a b c : EuclideanSpace ℝ (Fin 2))
    (hγ : 0 < γ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbal : γ • a + γ • b + γ • c = 0) (hext : ext = π - angle a b) :
    ext = π / 3 := by
  have h := (isotropic_junction_angles γ a b c hγ ha hb hc hbal).2.2
  rw [hext, h]
  ring

/-- **Total curvature of the sides (MK-08.2).** For a grain with `n` sides meeting its neighbours
at isotropic triple junctions, the integrated curvature of all sides together is `2π − n π / 3`. -/
theorem total_side_curvature (n : ℕ) (γ : ℝ) (hγ : 0 < γ) (L : Fin n → ℝ) (κ : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ s in (0)..(L k), κ k s) + ∑ k, ext k = 2 * π) :
    ∑ k, (∫ s in (0)..(L k), κ k s) = 2 * π - n * π / 3 := by
  have hx : ∀ k, ext k = π / 3 := fun k =>
    exterior_angle_eq_pi_div_three γ (ext k) (a k) (b k) (c k) hγ (ha k) (hb k) (hc k) (hbal k)
      (hext k)
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hUmlauf
  linarith

/-- **von Neumann–Mullins law (MK-08.3).** Under the hypotheses listed in the module docstring
(isotropic Herring balance at the `n` junctions, Umlaufsatz, `v = M γ κ`, `dA/dt = −∮ v ds`), the
area of the grain changes at the rate `dA/dt = (π M γ / 3)(n − 6)`. -/
theorem von_neumann_mullins (n : ℕ) (M γ dAdt : ℝ) (hγ : 0 < γ) (L : Fin n → ℝ)
    (κ v : Fin n → ℝ → ℝ) (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ s in (0)..(L k), κ k s) + ∑ k, ext k = 2 * π)
    (hv : ∀ k, ∀ s ∈ Set.uIcc 0 (L k), v k s = M * γ * κ k s)
    (harea : dAdt = -∑ k, ∫ s in (0)..(L k), v k s) :
    dAdt = π * M * γ / 3 * (n - 6) := by
  have hκ := total_side_curvature n γ hγ L κ ext a b c ha hb hc hbal hext hUmlauf
  have hvi : ∀ k, (∫ s in (0)..(L k), v k s) = M * γ * ∫ s in (0)..(L k), κ k s := by
    intro k
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (hv k)
  simp only [hvi, ← Finset.mul_sum, hκ] at harea
  rw [harea]
  ring

/-- **Sign of the rate (MK-08.4).** For positive mobility and tension, the von Neumann–Mullins rate
`(π M γ / 3)(n − 6)` is negative for `n < 6` (the grain shrinks), zero for `n = 6` and positive for
`n > 6` (the grain grows). -/
theorem von_neumann_mullins_sign (n : ℕ) (M γ : ℝ) (hM : 0 < M) (hγ : 0 < γ) :
    (π * M * γ / 3 * (n - 6) < 0 ↔ n < 6) ∧ (π * M * γ / 3 * (n - 6) = 0 ↔ n = 6) ∧
      (0 < π * M * γ / 3 * (n - 6) ↔ 6 < n) := by
  have hc : 0 < π * M * γ / 3 := by positivity
  have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact_mod_cast (show (n : ℝ) < 6 by linarith)
      · exact absurd h (not_lt.2 hc.le)
    · intro h
      have : (n : ℝ) < 6 := by exact_mod_cast h
      exact Or.inl ⟨hc, by linarith⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', sub_eq_zero]
    exact_mod_cast Iff.rfl
  · rw [mul_pos_iff_of_pos_left hc, sub_pos]
    exact_mod_cast Iff.rfl

/-- **Linear area evolution (MK-08.5).** If, on a time interval `[0, T]` during which the grain
keeps `n` sides, its area `A` is continuous and has derivative `(π M γ / 3)(n − 6)` at every interior
time (as MK-08.3 gives at each instant), then `A(t) = A(0) + (π M γ / 3)(n − 6) t` on `[0, T]`. -/
theorem area_linear_in_time (n : ℕ) (M γ T : ℝ) (A : ℝ → ℝ)
    (hcont : ContinuousOn A (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt A (π * M * γ / 3 * (n - 6)) t) :
    ∀ t ∈ Set.Icc 0 T, A t = A 0 + π * M * γ / 3 * (n - 6) * t := by
  intro t ht
  rcases ht.1.lt_or_eq with h0 | h0
  · set r := π * M * γ / 3 * (n - 6)
    have hcont' : ContinuousOn A (Set.Icc 0 t) := hcont.mono (Set.Icc_subset_Icc le_rfl ht.2)
    have hd : ∀ x ∈ Set.Ioo 0 t, HasDerivAt A r x := fun x hx =>
      hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope A (fun _ => r) h0 hcont' hd
    rw [sub_zero, eq_div_iff h0.ne'] at hc
    linarith
  · subst h0; ring

end Coelestis.Microstructure
