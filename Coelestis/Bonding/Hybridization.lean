import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# CB-04 · Orthonormal spⁿ hybrids and the interhybrid angle relation (proof)

**Theory.** Pauling (1931) built directed valence orbitals on one atom as real linear combinations
of its valence `s` orbital and its three `p` orbitals. A hybrid pointing along the unit vector `u`
is `h(a, u) = a·s + √(1 − a²)·(u_x p_x + u_y p_y + u_z p_z)`; `a²` is its *s-character*. Writing
`a² = 1/(1 + n)` gives the spⁿ hybrid `(s + √n·p_u)/√(1 + n)`. Because `s, p_x, p_y, p_z` are
orthonormal, the overlap of two hybrids is `a₁a₂ + √(1−a₁²)√(1−a₂²) cos θ₁₂`, with `θ₁₂` the angle
between their directions. Coulson's relation follows: two spⁿ and spᵐ hybrids are orthogonal iff
`cos θ = −1/√(nm)`, so two equivalent spⁿ hybrids are orthogonal iff `cos θ = −1/n`
(sp³: `−1/3`, θ = arccos(−1/3) ≈ 109.47°; sp²: 120°; sp: 180°).

**Setting and representation.** Finite-dimensional and real. The valence orbitals `s, p_x, p_y,
p_z` are the standard orthonormal basis of `EuclideanSpace ℝ (Fin 4)` (Mathlib's `ℝ⁴` with the
dot-product inner product): coordinate `0` is the `s` coefficient and coordinates `1, 2, 3` the
`p_x, p_y, p_z` coefficients. A direction is a vector `u : EuclideanSpace ℝ (Fin 3)`; the `p`
orbital pointing along a unit `u` is `u_x p_x + u_y p_y + u_z p_z`. The interhybrid angle is
Mathlib's unoriented angle `InnerProductGeometry.angle u₁ u₂ ∈ [0, π]`. The radial parts and the
real-space shape of the orbitals are not modelled: only their orthonormality is used.

**Statements.**
* `hybrid_inner`, `hybrid_inner_self`, `hybrid_inner_eq_cos_angle`: overlap formula and
  normalization of `h(a, u)` (CB-04.1 to CB-04.3).
* `spHybrid_orthogonal_iff`, `spHybrid_equivalent_orthogonal_iff`: Coulson's relation for spⁿ/spᵐ
  and for two equivalent spⁿ hybrids (CB-04.4, CB-04.5).
* `sp3_orthogonal_iff`, `sp2_orthogonal_iff`, `sp_orthogonal_iff`: the angles arccos(−1/3), 2π/3
  and π (CB-04.6 to CB-04.8).
* `tetrahedralHybrid_orthonormal`, `tetrahedralHybrid_eq_spHybrid`: the four tetrahedral sp³
  hybrids `(s ± p_x ± p_y ± p_z)/2` with an even number of minus signs are orthonormal sp³ hybrids
  (CB-04.9, CB-04.10).
* `s_character_sum`: in any orthonormal set of four hybrids the s-characters add up to 1
  (CB-04.11).
* `equivalent_hybrids_bound`: `k` mutually orthogonal equivalent spⁿ hybrids satisfy `k ≤ 4`,
  `k ≤ 1 + n`, and `cos θ = −1/n` for every pair (CB-04.12); `four_equivalent_hybrids_sp3`: four
  equivalent orthonormal hybrids are necessarily sp³ with `cos θ = −1/3` (CB-04.13).

**Not covered.** Hybrids involving d (or f) orbitals (dsp², d²sp³, …); complex orbitals; bent
bonds, where the hybrid directions differ from the internuclear axes; the energetics of
nonequivalent hybrids and Bent's rule; the maximum-overlap (bond-strength) criterion that Pauling
used to choose hybrids; anything about actual radial functions or molecular geometries.

**Proof sketch.** Expand the inner product of `ℝ⁴` coordinatewise: the `s` coordinates give
`a₁a₂` and the three `p` coordinates give `√(1−a₁²)√(1−a₂²)(u₁·u₂)`. For unit directions
`u₁·u₂ = cos θ₁₂` (`InnerProductGeometry.cos_angle`). With `a² = 1/(1+n)` the overlap becomes
`(1 + √(nm) cos θ)/√((1+n)(1+m))`, which vanishes iff `cos θ = −1/√(nm)`. The angles follow from
`arccos ∘ cos = id` on `[0, π]`. Four orthonormal vectors in `ℝ⁴` form an orthonormal basis, so
Parseval's identity for the `s` orbital gives `Σ a_i² = ‖s‖² = 1`; for fewer hybrids Bessel's
inequality gives `k/(1+n) ≤ 1`, and linear independence gives `k ≤ dim ℝ⁴ = 4`.

The statements are copied verbatim from `CoelestisStatements/Bonding/Hybridization.lean`.
Catalogue id CB-04 (propositions CB-04.1 to CB-04.13).
-/

namespace Coelestis.Bonding

open InnerProductGeometry Real

/-- The hybrid `h(a, u) = a·s + √(1 − a²)·(u_x p_x + u_y p_y + u_z p_z)` in the orthonormal valence
basis `(s, p_x, p_y, p_z)` of `ℝ⁴`. Its s-coefficient is `a`. -/
noncomputable def hybrid (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a, √(1 - a ^ 2) * u 0, √(1 - a ^ 2) * u 1, √(1 - a ^ 2) * u 2]

/-- The spⁿ hybrid `(s + √n·p_u)/√(1 + n)` along `u`, i.e. `h(1/√(1 + n), u)` (s-character
`1/(1 + n)`). -/
noncomputable def spHybrid (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  hybrid (1 / √(1 + n)) u

/-- The four tetrahedral sp³ hybrids `(s ± p_x ± p_y ± p_z)/2` with an even number of minus
signs. -/
noncomputable def tetrahedralHybrid : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![!₂[1/2, 1/2, 1/2, 1/2], !₂[1/2, 1/2, -1/2, -1/2], !₂[1/2, -1/2, 1/2, -1/2],
    !₂[1/2, -1/2, -1/2, 1/2]]

/-- The four tetrahedral directions `(±1, ±1, ±1)/√3` (even number of minus signs). -/
noncomputable def tetrahedralDirection : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1/√3, 1/√3, 1/√3], !₂[1/√3, -1/√3, -1/√3], !₂[-1/√3, 1/√3, -1/√3],
    !₂[-1/√3, -1/√3, 1/√3]]

/-- **Overlap of two hybrids.** `⟨h(a₁,u₁), h(a₂,u₂)⟩ = a₁a₂ + √(1−a₁²)√(1−a₂²) (u₁·u₂)`. -/
theorem hybrid_inner (a₁ a₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (hybrid a₁ u₁) (hybrid a₂ u₂) =
      a₁ * a₂ + √(1 - a₁ ^ 2) * √(1 - a₂ ^ 2) * inner ℝ u₁ u₂ := by
  simp only [hybrid, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  simp
  ring

/-- **Normalization.** For a unit direction `u` and `a² ≤ 1`, the hybrid `h(a, u)` is normalized. -/
theorem hybrid_inner_self (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (ha : a ^ 2 ≤ 1)
    (hu : ‖u‖ = 1) : inner ℝ (hybrid a u) (hybrid a u) = 1 := by
  rw [hybrid_inner, real_inner_self_eq_norm_sq, hu, Real.mul_self_sqrt (by linarith)]
  ring

/-- **Overlap in terms of the interhybrid angle.** For unit directions,
`⟨h(a₁,u₁), h(a₂,u₂)⟩ = a₁a₂ + √(1−a₁²)√(1−a₂²) cos θ₁₂`. -/
theorem hybrid_inner_eq_cos_angle (a₁ a₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 3))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    inner ℝ (hybrid a₁ u₁) (hybrid a₂ u₂) =
      a₁ * a₂ + √(1 - a₁ ^ 2) * √(1 - a₂ ^ 2) * Real.cos (angle u₁ u₂) := by
  rw [hybrid_inner, cos_angle, hu₁, hu₂]
  simp

/-- Overlap of two spⁿ and spᵐ hybrids: `(1 + √(nm)(u₁·u₂))/(√(1+n)√(1+m))`. -/
lemma spHybrid_inner (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (spHybrid n u₁) (spHybrid m u₂) =
      (1 + √(n * m) * inner ℝ u₁ u₂) / (√(1 + n) * √(1 + m)) := by
  have h1n : 0 < 1 + n := by linarith
  have h1m : 0 < 1 + m := by linarith
  have hsq : ∀ x : ℝ, 0 < 1 + x → 0 ≤ x → √(1 - (1 / √(1 + x)) ^ 2) = √x / √(1 + x) := by
    intro x hx hx0
    rw [div_pow, Real.sq_sqrt hx.le, one_pow,
      show 1 - 1 / (1 + x) = x / (1 + x) by field_simp; ring, Real.sqrt_div' x hx.le]
  rw [spHybrid, spHybrid, hybrid_inner, hsq n h1n hn, hsq m h1m hm, Real.sqrt_mul hn]
  have : 0 < √(1 + n) := Real.sqrt_pos.mpr h1n
  have : 0 < √(1 + m) := Real.sqrt_pos.mpr h1m
  field_simp

/-- For an angle in `[0, π]`, `cos θ = x ↔ θ = arccos x`. -/
lemma cos_angle_eq_iff (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    Real.cos (angle u₁ u₂) = x ↔ angle u₁ u₂ = Real.arccos x := by
  constructor
  · intro h; rw [← h, Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]
  · intro h; rw [h, Real.cos_arccos hx₁ hx₂]

/-- **Coulson's relation for spⁿ and spᵐ hybrids.** For `n, m > 0` and unit directions, the spⁿ
hybrid along `u₁` and the spᵐ hybrid along `u₂` are orthogonal iff `cos θ₁₂ = −1/√(nm)`. -/
theorem spHybrid_orthogonal_iff (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    inner ℝ (spHybrid n u₁) (spHybrid m u₂) = 0 ↔ Real.cos (angle u₁ u₂) = -1 / √(n * m) := by
  rw [spHybrid_inner n m hn.le hm.le, cos_angle, hu₁, hu₂, mul_one, div_one]
  have h1n : 0 < √(1 + n) := Real.sqrt_pos.mpr (by linarith)
  have h1m : 0 < √(1 + m) := Real.sqrt_pos.mpr (by linarith)
  have hnm : 0 < √(n * m) := Real.sqrt_pos.mpr (mul_pos hn hm)
  rw [div_eq_zero_iff, or_iff_left (by positivity)]
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- **Coulson's relation for equivalent hybrids.** For `n > 0` and unit directions, two spⁿ
hybrids are orthogonal iff `cos θ = −1/n`. -/
theorem spHybrid_equivalent_orthogonal_iff (n : ℝ) (hn : 0 < n)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    inner ℝ (spHybrid n u₁) (spHybrid n u₂) = 0 ↔ Real.cos (angle u₁ u₂) = -1 / n := by
  rw [spHybrid_orthogonal_iff n n hn hn u₁ u₂ hu₁ hu₂, Real.sqrt_mul_self hn.le]

/-- **sp³ angle.** Two sp³ hybrids along unit directions are orthogonal iff the angle between them
is `arccos(−1/3)` (≈ 109.47°). -/
theorem sp3_orthogonal_iff (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    inner ℝ (spHybrid 3 u₁) (spHybrid 3 u₂) = 0 ↔ angle u₁ u₂ = Real.arccos (-1 / 3) := by
  rw [spHybrid_equivalent_orthogonal_iff 3 (by norm_num) u₁ u₂ hu₁ hu₂]
  exact cos_angle_eq_iff u₁ u₂ (by norm_num) (by norm_num)

/-- **sp² angle.** Two sp² hybrids along unit directions are orthogonal iff the angle between them
is `2π/3` (120°). -/
theorem sp2_orthogonal_iff (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    inner ℝ (spHybrid 2 u₁) (spHybrid 2 u₂) = 0 ↔ angle u₁ u₂ = 2 * π / 3 := by
  rw [spHybrid_equivalent_orthogonal_iff 2 (by norm_num) u₁ u₂ hu₁ hu₂,
    cos_angle_eq_iff u₁ u₂ (by norm_num) (by norm_num)]
  have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- **sp angle.** Two sp hybrids along unit directions are orthogonal iff the angle between them is
`π` (180°). -/
theorem sp_orthogonal_iff (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    inner ℝ (spHybrid 1 u₁) (spHybrid 1 u₂) = 0 ↔ angle u₁ u₂ = π := by
  rw [spHybrid_equivalent_orthogonal_iff 1 (by norm_num) u₁ u₂ hu₁ hu₂,
    cos_angle_eq_iff u₁ u₂ (by norm_num) (by norm_num)]
  norm_num

/-- The sp³ hybrid has s-coefficient `1/2` and p-coefficient `√3/2`. -/
lemma spHybrid_three (u : EuclideanSpace ℝ (Fin 3)) :
    spHybrid 3 u = !₂[1 / 2, √3 / 2 * u 0, √3 / 2 * u 1, √3 / 2 * u 2] := by
  have h4 : √(1 + 3 : ℝ) = 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h34 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [spHybrid, h4, hybrid, h34]

/-- The `s` orbital, the first vector of the valence basis. -/
noncomputable def sOrbital : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1

lemma inner_sOrbital_left (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ sOrbital (hybrid a u) = a := by
  simp [sOrbital, EuclideanSpace.inner_single_left, hybrid]

lemma inner_sOrbital_right (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (hybrid a u) sOrbital = a := by
  rw [real_inner_comm]; exact inner_sOrbital_left a u

lemma sOrbital_inner_self : inner ℝ sOrbital sOrbital = 1 := by
  simp [sOrbital]

lemma norm_sOrbital : ‖sOrbital‖ = 1 := by
  simp [sOrbital]

/-- **Tetrahedral sp³ hybrids are orthonormal.** -/
theorem tetrahedralHybrid_orthonormal : Orthonormal ℝ tetrahedralHybrid := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
    simp [tetrahedralHybrid, Fin.sum_univ_four] <;> norm_num

/-- **The tetrahedral hybrids are sp³ hybrids** along unit tetrahedral directions whose pairwise
angle cosines are `−1/3`. -/
theorem tetrahedralHybrid_eq_spHybrid :
    (∀ i, tetrahedralHybrid i = spHybrid 3 (tetrahedralDirection i)) ∧
    (∀ i, ‖tetrahedralDirection i‖ = 1) ∧
    (∀ i j, i ≠ j →
      Real.cos (angle (tetrahedralDirection i) (tetrahedralDirection j)) = -1 / 3) := by
  have hdir : ∀ i j, inner ℝ (tetrahedralDirection i) (tetrahedralDirection j) =
      if i = j then 1 else -1 / 3 := by
    intro i j
    fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
      simp [tetrahedralDirection, Fin.sum_univ_three] <;>
      field_simp <;> norm_num
  have hnorm : ∀ i, ‖tetrahedralDirection i‖ = 1 := by
    intro i
    rw [norm_eq_sqrt_real_inner, hdir]; simp
  refine ⟨?_, hnorm, ?_⟩
  · intro i
    rw [spHybrid_three]
    ext k
    fin_cases i <;> fin_cases k <;> simp [tetrahedralHybrid, tetrahedralDirection] <;>
      field_simp
  · intro i j hij
    rw [cos_angle, hnorm, hnorm, hdir]
    simp [hij]

/-- **s-character sum rule.** If four hybrids `h(a_i, u_i)` form an orthonormal set (hence a basis
of the valence space), their s-characters add up to one: `Σ a_i² = 1`. -/
theorem s_character_sum (a : Fin 4 → ℝ) (u : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hOrth : Orthonormal ℝ fun i => hybrid (a i) (u i)) : ∑ i, a i ^ 2 = 1 := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  let b := (basisOfOrthonormalOfCardEqFinrank hOrth hcard).toOrthonormalBasis
    (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hOrth)
  have hsum := b.sum_inner_mul_inner sOrbital sOrbital
  have hb : ∀ i, b i = hybrid (a i) (u i) := by
    intro i; simp [b, coe_basisOfOrthonormalOfCardEqFinrank]
  simp only [hb, inner_sOrbital_left, inner_sOrbital_right, sOrbital_inner_self] at hsum
  simpa [sq] using hsum

/-- **Sets of equivalent hybrids.** If `k` spⁿ hybrids (`n > 0`) along unit directions are
orthonormal, then `k ≤ 4`, `k ≤ 1 + n`, and every pair of directions has `cos θ = −1/n`. -/
theorem equivalent_hybrids_bound {ι : Type} [Fintype ι] (n : ℝ) (hn : 0 < n)
    (u : ι → EuclideanSpace ℝ (Fin 3)) (hu : ∀ i, ‖u i‖ = 1)
    (hOrth : Orthonormal ℝ fun i => spHybrid n (u i)) :
    Fintype.card ι ≤ 4 ∧ (Fintype.card ι : ℝ) ≤ 1 + n ∧
      ∀ i j, i ≠ j → Real.cos (angle (u i) (u j)) = -1 / n := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hOrth.linearIndependent.fintype_card_le_finrank
  · have hB := hOrth.sum_inner_products_le sOrbital (s := Finset.univ)
    simp only [spHybrid, inner_sOrbital_right, norm_sOrbital] at hB
    have h1n : 0 < 1 + n := by linarith
    have hsq : ‖1 / √(1 + n)‖ ^ 2 = 1 / (1 + n) := by
      rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt h1n.le, one_pow]
    rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hB
    rw [mul_one_div, div_le_iff₀ h1n] at hB
    linarith
  · intro i j hij
    exact (spHybrid_equivalent_orthogonal_iff n hn (u i) (u j) (hu i) (hu j)).mp (hOrth.2 hij)

/-- **Four equivalent hybrids are sp³.** If four hybrids `h(a, u_i)` with a common s-coefficient
`a` along unit directions are orthonormal, then `a² = 1/4` (sp³) and every pair of directions has
`cos θ = −1/3`. -/
theorem four_equivalent_hybrids_sp3 (a : ℝ) (u : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ i, ‖u i‖ = 1) (hOrth : Orthonormal ℝ fun i => hybrid a (u i)) :
    a ^ 2 = 1 / 4 ∧ ∀ i j, i ≠ j → Real.cos (angle (u i) (u j)) = -1 / 3 := by
  have hsum := s_character_sum (fun _ => a) u hOrth
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have ha : a ^ 2 = 1 / 4 := by push_cast at hsum; linarith
  refine ⟨ha, fun i j hij => ?_⟩
  have h0 := hOrth.2 hij
  simp only at h0
  rw [hybrid_inner_eq_cos_angle a a (u i) (u j) (hu i) (hu j),
    Real.mul_self_sqrt (by linarith), ha] at h0
  have : a * a = 1 / 4 := by rw [← sq]; exact ha
  rw [this] at h0
  linarith

end Coelestis.Bonding
