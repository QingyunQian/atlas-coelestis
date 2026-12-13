import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Math.Lorentz.Minkowski
import Mathlib.Topology.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic

namespace Geometry
open Set Matrix Complex

def closed_forward_light_cone : Set (Fin 4 → ℝ) :=
  { x | x 0 ≥ 0 ∧ minkowskiInner x x ≥ 0 }

lemma continuous_minkowskiInner_diag : Continuous (fun (x : Fin 4 → ℝ) => minkowskiInner x x) := by
  simp_rw [minkowskiInner_explicit]
  have h0 : Continuous (fun (x : Fin 4 → ℝ) => x 0 * x 0) :=
    (continuous_apply 0).mul (continuous_apply 0)
  have h1 : Continuous (fun (x : Fin 4 → ℝ) => x 1 * x 1) :=
    (continuous_apply 1).mul (continuous_apply 1)
  have h2 : Continuous (fun (x : Fin 4 → ℝ) => x 2 * x 2) :=
    (continuous_apply 2).mul (continuous_apply 2)
  have h3 : Continuous (fun (x : Fin 4 → ℝ) => x 3 * x 3) :=
    (continuous_apply 3).mul (continuous_apply 3)
  exact ((h0.sub h1).sub h2).sub h3

lemma closed_forward_light_cone_isClosed : IsClosed closed_forward_light_cone := by
  have h1 : IsClosed { x : Fin 4 → ℝ | x 0 ≥ 0 } := isClosed_Ici.preimage (continuous_apply 0)
  have h2 : IsClosed { x : Fin 4 → ℝ | minkowskiInner x x ≥ 0 } :=
    isClosed_Ici.preimage continuous_minkowskiInner_diag
  exact h1.inter h2

lemma closed_forward_light_cone_inner_nonneg {x y : Fin 4 → ℝ}
  (hx : x ∈ closed_forward_light_cone) (hy : y ∈ closed_forward_light_cone) :
  minkowskiInner x y ≥ 0 := by
  have hx0 : x 0 ≥ 0 := hx.1
  have hy0 : y 0 ≥ 0 := hy.1
  have hxx : minkowskiInner x x ≥ 0 := hx.2
  have hyy : minkowskiInner y y ≥ 0 := hy.2
  rw [minkowskiInner_explicit] at hxx hyy ⊢
  have hxx2 : (x 0)^2 ≥ (x 1)^2 + (x 2)^2 + (x 3)^2 := by linarith
  have hyy2 : (y 0)^2 ≥ (y 1)^2 + (y 2)^2 + (y 3)^2 := by linarith
  have hA : (x 1)^2 + (x 2)^2 + (x 3)^2 ≥ 0 := by positivity
  have hB : (y 1)^2 + (y 2)^2 + (y 3)^2 ≥ 0 := by positivity
  have h_prod : (x 0)^2 * (y 0)^2 ≥
      ((x 1)^2 + (x 2)^2 + (x 3)^2) * ((y 1)^2 + (y 2)^2 + (y 3)^2) := by nlinarith
  have hCS := cauchy_schwarz_3 (x 1) (x 2) (x 3) (y 1) (y 2) (y 3)
  have h_sq : (x 0 * y 0)^2 ≥ (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)^2 := by linarith
  have h_xy0 : x 0 * y 0 ≥ 0 := mul_nonneg hx0 hy0
  have h_diff : (x 0 * y 0 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)) *
      (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)) ≥ 0 := by
    calc
      _ = (x 0 * y 0)^2 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)^2 := by ring
      _ ≥ 0 := by linarith
  rcases mul_nonneg_iff.mp h_diff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · have h_contra : x 0 * y 0 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ≥ 0 := by linarith
    linarith

lemma closed_forward_light_cone_convex : Convex ℝ closed_forward_light_cone := by
  intro x hx y hy a b ha hb hab
  dsimp [closed_forward_light_cone] at *
  constructor
  · have hx0 : x 0 ≥ 0 := hx.1
    have hy0 : y 0 ≥ 0 := hy.1
    change a * x 0 + b * y 0 ≥ 0
    positivity
  · have hxx : minkowskiInner x x ≥ 0 := hx.2
    have hyy : minkowskiInner y y ≥ 0 := hy.2
    have hxy : minkowskiInner x y ≥ 0 := closed_forward_light_cone_inner_nonneg hx hy
    have eq1 : minkowskiInner (a • x + b • y) (a • x + b • y) =
      a^2 * minkowskiInner x x + b^2 * minkowskiInner y y + 2 * a * b * minkowskiInner x y := by
      rw [minkowskiInner_explicit, minkowskiInner_explicit,
        minkowskiInner_explicit, minkowskiInner_explicit]
      dsimp
      ring
    rw [eq1]
    positivity

open Real

lemma forward_lightcone_self_dual (u : Fin 4 → ℝ)
  (h_dual : ∀ y ∈ closed_forward_light_cone, minkowskiInner u y ≥ 0) :
  u ∈ closed_forward_light_cone := by
  dsimp [closed_forward_light_cone]
  let y0 : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0
  have hy0 : y0 ∈ closed_forward_light_cone := by
    dsimp [closed_forward_light_cone]
    constructor
    · simp [y0]
    · simp [y0, minkowskiInner_explicit]
  have hu0 := h_dual y0 hy0
  have hu0_eq : minkowskiInner u y0 = u 0 := by
    simp [y0, minkowskiInner_explicit]
  rw [hu0_eq] at hu0
  constructor
  · exact hu0
  · by_contra h_neg
    have h_neg' := not_le.mp h_neg
    have h_space : u 0 ^ 2 < u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
      rw [minkowskiInner_explicit] at h_neg'
      have h1 : u 0 ^ 2 = u 0 * u 0 := by ring
      have h2 : u 1 ^ 2 = u 1 * u 1 := by ring
      have h3 : u 2 ^ 2 = u 2 * u 2 := by ring
      have h4 : u 3 ^ 2 = u 3 * u 3 := by ring
      linarith
    let S := u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2
    have hS : S ≥ 0 := by positivity
    have hS_pos : S > 0 := by
      calc
        0 ≤ u 0 ^ 2 := sq_nonneg (u 0)
        _ < S := h_space
    let y : Fin 4 → ℝ := fun i => if i = 0 then Real.sqrt S else u i
    have hy : y ∈ closed_forward_light_cone := by
      dsimp [closed_forward_light_cone]
      constructor
      · simp [y]
      · simp [y, minkowskiInner_explicit, S]
        have h_sqrt : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
        linarith
    have huy := h_dual y hy
    have huy_eq : minkowskiInner u y = u 0 * Real.sqrt S - S := by
      simp [y, minkowskiInner_explicit, S]
      ring
    rw [huy_eq] at huy
    have h_u0_sqrt : u 0 * Real.sqrt S ≥ S := by linarith
    have h_sqrt_pos : Real.sqrt S > 0 := Real.sqrt_pos.mpr hS_pos
    have h_u0_ge : Real.sqrt S ≤ u 0 := by
      have h1 : Real.sqrt S * Real.sqrt S ≤ u 0 * Real.sqrt S := by
        calc
          Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS
          _ ≤ u 0 * Real.sqrt S := h_u0_sqrt
      exact le_of_mul_le_mul_right h1 h_sqrt_pos
    have h_u0_sq_ge : S ≤ u 0 ^ 2 := by
      have h2 : (Real.sqrt S)^2 ≤ u 0 ^ 2 := by nlinarith [h_u0_ge]
      rwa [Real.sq_sqrt hS] at h2
    linarith

lemma exists_minkowskiInner_eq_apply (f : (Fin 4 → ℝ) →L[ℝ] ℝ) :
    ∃ u : Fin 4 → ℝ, ∀ x, f x = minkowskiInner u x := by
  let e (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then 1 else 0
  let u : Fin 4 → ℝ := fun i => if i = 0 then f (e 0) else - f (e i)
  use u
  intro x
  have h_x : x = ∑ i : Fin 4, (x i) • (e i) := by
    ext j
    simp [e, smul_eq_mul]
  have h_fx : f x = ∑ i : Fin 4, x i * f (e i) := by
    nth_rw 1 [h_x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h_smul : f (x i • e i) = x i * f (e i) := by
      exact ContinuousLinearMap.map_smul f (x i) (e i)
    rw [h_smul]
  rw [h_fx]
  dsimp [u]
  rw [minkowskiInner_explicit]
  have eq_sum : (∑ i : Fin 4, x i * f (e i)) =
      x 0 * f (e 0) + x 1 * f (e 1) + x 2 * f (e 2) + x 3 * f (e 3) := by
    repeat rw [Fin.sum_univ_four]
  rw [eq_sum]
  dsimp
  ring

lemma disjoint_K_lightcone (K : Set (Fin 4 → ℝ)) (hK_spacelike : ∀ x ∈ K, is_spacelike x) :
  Disjoint K closed_forward_light_cone := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hx_cone
  have hinner := hx_cone.2
  have h_space := hK_spacelike x hx
  dsimp [is_spacelike] at h_space
  linarith

lemma separation_hyperplane_exists (K : Set (Fin 4 → ℝ)) (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K) (hK_spacelike : ∀ x ∈ K, is_spacelike x)
  (_hK_nonempty : K.Nonempty) :
  ∃ (u : Fin 4 → ℝ), u ∈ closed_forward_light_cone ∧ ∀ x ∈ K, minkowskiInner u x < 0 := by
  have disj : Disjoint K closed_forward_light_cone := disjoint_K_lightcone K hK_spacelike
  have h_sep := geometric_hahn_banach_compact_closed hK_convex hK_compact
    closed_forward_light_cone_convex closed_forward_light_cone_isClosed disj
  rcases h_sep with ⟨f, u_val, v_val, hK, huv, hV⟩
  have h_rep := exists_minkowskiInner_eq_apply f
  rcases h_rep with ⟨u, hu⟩
  use u
  have h0_in : (0 : Fin 4 → ℝ) ∈ closed_forward_light_cone := by
    dsimp [closed_forward_light_cone]
    constructor
    · simp
    · simp [minkowskiInner_explicit]
  have hV0 := hV 0 h0_in
  have hf0 : f 0 = 0 := ContinuousLinearMap.map_zero f
  rw [hf0] at hV0
  have hu_val_neg : u_val < 0 := by linarith
  constructor
  · apply forward_lightcone_self_dual
    intro y hy
    by_contra h_neg
    have h_neg' := not_le.mp h_neg
    have huy_eq : f y = minkowskiInner u y := hu y
    have hfy_neg : f y < 0 := by linarith
    let c := (2 * -v_val) / (-f y)
    have hc_pos : c > 0 := div_pos (by linarith) (by linarith)
    let cy : Fin 4 → ℝ := fun i => c * y i
    have hcy_in : cy ∈ closed_forward_light_cone := by
      dsimp [closed_forward_light_cone] at hy ⊢
      constructor
      · exact mul_nonneg (le_of_lt hc_pos) hy.1
      · have h_cy_inner : minkowskiInner cy cy = c^2 * minkowskiInner y y := by
          simp [cy, minkowskiInner_explicit]
          ring
        rw [h_cy_inner]
        exact mul_nonneg (sq_nonneg c) hy.2
    have hV_cy := hV cy hcy_in
    have hf_cy : f cy = c * f y := by
      have h_smul : cy = c • y := by ext i; simp [cy]
      rw [h_smul]
      exact ContinuousLinearMap.map_smul f c y
    rw [hf_cy] at hV_cy
    have hc_fy_eq : c * f y = 2 * v_val := by
      dsimp [c]
      have h_den : -f y ≠ 0 := by linarith
      have h1 : (2 * -v_val) / (-f y) * (-f y) = 2 * -v_val := div_mul_cancel₀ _ h_den
      calc (2 * -v_val) / (-f y) * f y = - ((2 * -v_val) / (-f y) * (-f y)) := by ring
        _ = - (2 * -v_val) := by rw [h1]
        _ = 2 * v_val := by ring
    rw [hc_fy_eq] at hV_cy
    linarith
  · intro x hx
    have hKx := hK x hx
    have hfx_eq : f x = minkowskiInner u x := hu x
    rw [hfx_eq] at hKx
    linarith

lemma exists_strictly_timelike_separator (K : Set (Fin 4 → ℝ)) (hK_compact : IsCompact K)
  (u : Fin 4 → ℝ) (hu : u ∈ closed_forward_light_cone)
  (h_sep : ∀ x ∈ K, minkowskiInner u x < 0) :
  ∃ (w : Fin 4 → ℝ), w 0 > Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ∧
    ∀ x ∈ K, minkowskiInner w x < 0 := by
  by_cases hK_empty : K = ∅
  · use fun i => if i = 0 then 1 else 0
    constructor
    · simp
    · intro x hx
      rw [hK_empty] at hx
      exact False.elim hx
  · have hK_nonempty : K.Nonempty := nonempty_iff_ne_empty.mpr hK_empty
    have h_cont1 : Continuous (fun (x : Fin 4 → ℝ) => minkowskiInner u x) := by
      simp only [minkowskiInner_explicit]
      apply Continuous.sub
      · apply Continuous.sub
        · apply Continuous.sub
          · exact continuous_const.mul (continuous_apply 0)
          · exact continuous_const.mul (continuous_apply 1)
        · exact continuous_const.mul (continuous_apply 2)
      · exact continuous_const.mul (continuous_apply 3)
    rcases hK_compact.exists_isMaxOn hK_nonempty h_cont1.continuousOn with ⟨x_max, hx_max, h_max⟩
    have h_delta : minkowskiInner u x_max < 0 := h_sep x_max hx_max
    have h_cont2 : Continuous (fun (x : Fin 4 → ℝ) => x 0) := continuous_apply 0
    rcases hK_compact.exists_isMaxOn hK_nonempty h_cont2.continuousOn with ⟨x_max0, hx_max0, h_max0⟩
    let M := max (x_max0 0) 0
    let delta := - minkowskiInner u x_max
    have h_delta_pos : delta > 0 := neg_pos.mpr h_delta
    let eps := delta / (M + 1)
    have heps_pos : eps > 0 := div_pos h_delta_pos (by linarith [le_max_right (x_max0 0) 0])
    let w : Fin 4 → ℝ := fun i => if i = 0 then u 0 + eps else u i
    use w
    constructor
    · have hu_cone : u 0 ≥ Real.sqrt (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
        have hu0 : u 0 ≥ 0 := hu.1
        have huu : minkowskiInner u u ≥ 0 := hu.2
        rw [minkowskiInner_explicit] at huu
        have h_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 := by linarith
        exact (Real.sqrt_le_iff.mpr ⟨hu0, h_sq⟩)
      have hw_eq : Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) =
          Real.sqrt (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := rfl
      rw [hw_eq]
      simp [w]
      linarith [hu_cone, heps_pos]
    · intro x hx
      have hw_inner : minkowskiInner w x = minkowskiInner u x + eps * x 0 := by
        rw [minkowskiInner_explicit, minkowskiInner_explicit]
        dsimp [w]
        ring
      rw [hw_inner]
      have hx0_le : x 0 ≤ M := by
        calc
          x 0 ≤ x_max0 0 := h_max0 hx
          _ ≤ M := le_max_left (x_max0 0) 0
      have h_eps_x0 : eps * x 0 ≤ eps * M := mul_le_mul_of_nonneg_left hx0_le (le_of_lt heps_pos)
      have h_eps_M : eps * M < delta := by
        dsimp [eps]
        have h_div : delta / (M + 1) * M < delta := by
          rw [div_mul_eq_mul_div, div_lt_iff₀]
          · linarith
          · linarith [le_max_right (x_max0 0) 0]
        exact h_div
      have h_le : minkowskiInner u x ≤ minkowskiInner u x_max := h_max hx
      linarith

lemma dotProduct_mulVec_left_real (M : Matrix (Fin 4) (Fin 4) ℝ) (v w : Fin 4 → ℝ) :
  dotProduct (M *ᵥ v) w = dotProduct v (Mᵀ *ᵥ w) := by
  dsimp [dotProduct, Matrix.mulVec, Matrix.transpose]
  simp [Fin.sum_univ_four]
  ring

lemma lorentz_preserves_inner (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : Λᵀ * minkowskiMetricReal * Λ = minkowskiMetricReal) (x y : Fin 4 → ℝ) :
  minkowskiInner (Λ *ᵥ x) (Λ *ᵥ y) = minkowskiInner x y := by
  dsimp [minkowskiInner]
  have h_eq : dotProduct (Λ *ᵥ x) (minkowskiMetricReal *ᵥ (Λ *ᵥ y)) =
      dotProduct x (Λᵀ *ᵥ ((minkowskiMetricReal * Λ) *ᵥ y)) := by
    have h1 : minkowskiMetricReal *ᵥ (Λ *ᵥ y) = (minkowskiMetricReal * Λ) *ᵥ y := by
      exact Matrix.mulVec_mulVec y minkowskiMetricReal Λ
    rw [h1]
    exact dotProduct_mulVec_left_real Λ x ((minkowskiMetricReal * Λ) *ᵥ y)
  rw [h_eq]
  have h4 : Λᵀ * (minkowskiMetricReal * Λ) = Λᵀ * minkowskiMetricReal * Λ := by
    exact (Matrix.mul_assoc _ _ _).symm
  have h3 : Λᵀ *ᵥ ((minkowskiMetricReal * Λ) *ᵥ y) = (Λᵀ * (minkowskiMetricReal * Λ)) *ᵥ y := by
    exact Matrix.mulVec_mulVec y Λᵀ (minkowskiMetricReal * Λ)
  rw [h3, h4, hΛ]

lemma lorentz_spatial_zero (R : Matrix (Fin 4) (Fin 4) ℝ)
  (hR_lor : Matrix.transpose R * minkowskiMetricReal * R = minkowskiMetricReal)
  (hR_spatial : ∀ y : Fin 4 → ℝ, (R *ᵥ y) 0 = y 0) :
  R 3 0 = 0 := by
  let e0 : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  have he0_2 : e0 2 = 0 := by simp [e0]
  have he0_3 : e0 3 = 0 := by simp [e0]
  have h_inner_e0 : minkowskiInner e0 e0 = 1 := by
    rw [minkowskiInner_explicit]
    simp [he0_0, he0_1, he0_2, he0_3]
  have h_inner_Re0 : minkowskiInner (R *ᵥ e0) (R *ᵥ e0) = 1 := by
    rw [lorentz_preserves_inner R hR_lor e0 e0, h_inner_e0]
  have h_Re0_0 : (R *ᵥ e0) 0 = 1 := by
    rw [hR_spatial e0, he0_0]
  have h_Re0_1 : (R *ᵥ e0) 1 = R 1 0 := by
    change ∑ j, R 1 j * e0 j = R 1 0
    rw [Fin.sum_univ_four]
    simp [e0]
  have h_Re0_2 : (R *ᵥ e0) 2 = R 2 0 := by
    change ∑ j, R 2 j * e0 j = R 2 0
    rw [Fin.sum_univ_four]
    simp [e0]
  have h_Re0_3 : (R *ᵥ e0) 3 = R 3 0 := by
    change ∑ j, R 3 j * e0 j = R 3 0
    rw [Fin.sum_univ_four]
    simp [e0]
  have h_exp : minkowskiInner (R *ᵥ e0) (R *ᵥ e0) = 1 - (R 1 0)^2 - (R 2 0)^2 - (R 3 0)^2 := by
    rw [minkowskiInner_explicit, h_Re0_0, h_Re0_1, h_Re0_2, h_Re0_3]
    ring
  rw [h_exp] at h_inner_Re0
  have h_sum_zero : (R 1 0)^2 + (R 2 0)^2 + (R 3 0)^2 = 0 := by linarith
  have h_3_sq_zero : (R 3 0)^2 = 0 := by
    linarith [sq_nonneg (R 1 0), sq_nonneg (R 2 0), sq_nonneg (R 3 0)]
  exact sq_eq_zero_iff.mp h_3_sq_zero

lemma matrix_mulVec_three_eq
  (R T : Matrix (Fin 4) (Fin 4) ℝ)
  (h_R30 : R 3 0 = 0)
  (h_T0 : ∀ y, (T *ᵥ y) 0 = -y 0)
  (h_T1 : ∀ y, (T *ᵥ y) 1 = y 1)
  (h_T2 : ∀ y, (T *ᵥ y) 2 = y 2)
  (h_T3 : ∀ y, (T *ᵥ y) 3 = y 3)
  (y : Fin 4 → ℝ) :
  (R *ᵥ (T *ᵥ y)) 3 = (R *ᵥ y) 3 := by
  have h_R_val_T : ∀ a b, (R *ᵥ a) b = ∑ j, R b j * a j := fun a b => rfl
  have h1 : (R *ᵥ (T *ᵥ y)) 3 =
      R 3 0 * (T *ᵥ y) 0 + R 3 1 * (T *ᵥ y) 1 + R 3 2 * (T *ᵥ y) 2 + R 3 3 * (T *ᵥ y) 3 := by
    rw [h_R_val_T, Fin.sum_univ_four]
  have h2 : (R *ᵥ y) 3 = R 3 0 * y 0 + R 3 1 * y 1 + R 3 2 * y 2 + R 3 3 * y 3 := by
    rw [h_R_val_T, Fin.sum_univ_four]
  rw [h1, h2, h_T0, h_T1, h_T2, h_T3, h_R30]
  ring

lemma exists_lorentz_mapping_K_past
  (K : Set (Fin 4 → ℝ)) (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K) (hK_spacelike : ∀ x ∈ K, is_spacelike x)
  (hK_nonempty : K.Nonempty) :
  ∃ (Λ : Matrix.GeneralLinearGroup (Fin 4) ℝ),
    (Λ.valᵀ * minkowskiMetricReal * Λ.val = minkowskiMetricReal) ∧
    (Λ.val.det = 1) ∧
    ∀ x ∈ K, (Λ.val *ᵥ x) 0 < 0 := by
  have h_sep := separation_hyperplane_exists K hK_compact hK_convex hK_spacelike hK_nonempty
  rcases h_sep with ⟨u, hu_cone, h_sep_u⟩
  have h_strict_sep := exists_strictly_timelike_separator K hK_compact u hu_cone h_sep_u
  rcases h_strict_sep with ⟨w, hw_space, hw_sep⟩
  have hw_non_spacelike : ¬ is_spacelike w := by
    intro hw_sp
    have hw0_sq : w 0 ^ 2 > w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      have h_nonneg : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
      have h_sq : (Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))^2 < w 0 ^ 2 := by
        have h_sqrt_nonneg : 0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
        nlinarith
      rwa [Real.sq_sqrt h_nonneg] at h_sq
    have h_sp_eq : minkowskiInner w w = w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 := by
      rw [minkowskiInner_explicit]
      ring
    change minkowskiInner w w < 0 at hw_sp
    rw [h_sp_eq] at hw_sp
    linarith
  have h_align := lorentz_align_non_spacelike w hw_non_spacelike
  let R := Classical.choose h_align
  have hR := Classical.choose_spec h_align
  have hR_lor := hR.1
  have hR_det := hR.2.1
  have hR_1 := hR.2.2.1
  have hR_2 := hR.2.2.2.1
  have hR_0 := hR.2.2.2.2.1
  have hR_spatial := hR.2.2.2.2.2
  let w' := R.val *ᵥ w
  have hw_inner : minkowskiInner w' w' = minkowskiInner w w :=
    lorentz_preserves_inner R.val hR_lor w w
  have hw_inner_pos : minkowskiInner w w > 0 := by
    have hw0_sq : w 0 ^ 2 > w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      have h_nonneg : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
      have h_sq : (Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))^2 < w 0 ^ 2 := by
        have h_sqrt_nonneg : 0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
        nlinarith
      rwa [Real.sq_sqrt h_nonneg] at h_sq
    have h_inner_eq : minkowskiInner w w = w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 := by
      rw [minkowskiInner_explicit]
      ring
    rw [h_inner_eq]
    linarith
  have hw'_inner : w' 0 ^ 2 - w' 3 ^ 2 > 0 := by
    have hw'_inner_pos : minkowskiInner w' w' > 0 := by
      rw [hw_inner]
      exact hw_inner_pos
    have h_exp : minkowskiInner w' w' = w' 0 ^ 2 - w' 1 ^ 2 - w' 2 ^ 2 - w' 3 ^ 2 := by
      rw [minkowskiInner_explicit]
      ring
    rw [h_exp] at hw'_inner_pos
    have h_w'1 : w' 1 = 0 := hR_1
    have h_w'2 : w' 2 = 0 := hR_2
    rw [h_w'1, h_w'2] at hw'_inner_pos
    linarith
  have h_w'0_pos : w' 0 > 0 := by
    have h_w'0 : w' 0 = w 0 := hR_0
    rw [h_w'0]
    calc
      0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
      _ < w 0 := hw_space
  let v := w' 3 / w' 0
  have hv : v^2 < 1 := by
    have h_div : v^2 = w' 3 ^ 2 / w' 0 ^ 2 := by
      dsimp [v]
      ring
    rw [h_div, div_lt_iff₀]
    · linarith
    · positivity
  let Bz_val := real_boost_z v
  have hBz_lor : Bz_valᵀ * minkowskiMetricReal * Bz_val = minkowskiMetricReal :=
    real_boost_z_is_lorentz v hv
  let Bz_inv := real_boost_z (-v)
  have hBz_mul_inv : Bz_val * Bz_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    all_goals
      dsimp only [Matrix.mul_apply, Bz_val, Bz_inv, real_boost_z]
      rw [Matrix.one_apply]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one, cons_val]
      norm_num
    all_goals
      first
      | ring1
      | (have h_den : 1 - v ^ 2 ≠ 0 := by linarith
         have h_den2 : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by linarith)
         have h_inv : (Real.sqrt (1 - v ^ 2))⁻¹ ^ 2 = (1 - v ^ 2)⁻¹ := by
           calc (Real.sqrt (1 - v ^ 2))⁻¹ ^ 2
             _ = (Real.sqrt (1 - v ^ 2) ^ 2)⁻¹ := by rw [← inv_pow]
             _ = (1 - v ^ 2)⁻¹ := by rw [h_den2]
         have h_goal : (Real.sqrt (1 - v ^ 2))⁻¹ ^ 2 * (1 - v ^ 2) = 1 := by
           rw [h_inv]; exact inv_mul_cancel₀ h_den
         linear_combination h_goal)
  have hBz_inv_mul : Bz_inv * Bz_val = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    all_goals
      dsimp only [Matrix.mul_apply, Bz_val, Bz_inv, real_boost_z]
      rw [Matrix.one_apply]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one, cons_val]
      norm_num
    all_goals
      first
      | ring1
      | (have h_den : 1 - v ^ 2 ≠ 0 := by linarith
         have h_den2 : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by linarith)
         have h_inv : (Real.sqrt (1 - v ^ 2))⁻¹ ^ 2 = (1 - v ^ 2)⁻¹ := by
           calc (Real.sqrt (1 - v ^ 2))⁻¹ ^ 2
             _ = (Real.sqrt (1 - v ^ 2) ^ 2)⁻¹ := by rw [← inv_pow]
             _ = (1 - v ^ 2)⁻¹ := by rw [h_den2]
         have h_goal : (Real.sqrt (1 - v ^ 2))⁻¹ ^ 2 * (1 - v ^ 2) = 1 := by
           rw [h_inv]; exact inv_mul_cancel₀ h_den
         linear_combination h_goal)
  let Bz : Matrix.GeneralLinearGroup (Fin 4) ℝ := ⟨Bz_val, Bz_inv, hBz_mul_inv, hBz_inv_mul⟩
  let Λ := Bz * R
  use Λ
  constructor
  · exact lorentz_mul _ _ hBz_lor hR_lor
  constructor
  · change (Bz.val * R.val).det = 1
    rw [Matrix.det_mul, real_boost_z_det v hv, hR_det, mul_one]
  · intro x hx
    have h_mul : Λ.val = Bz_val * R.val := rfl
    have hΛ_lor : Matrix.transpose Λ.val * minkowskiMetricReal * Λ.val = minkowskiMetricReal := by
      rw [h_mul]
      exact lorentz_mul Bz_val R.val hBz_lor hR_lor
    have hl_inner : minkowskiInner (Λ.val *ᵥ w) (Λ.val *ᵥ x) = minkowskiInner w x := by
      exact lorentz_preserves_inner Λ.val hΛ_lor w x
    have hw_x_neg : minkowskiInner w x < 0 := hw_sep x hx
    have h_inner_neg : minkowskiInner (Λ.val *ᵥ w) (Λ.val *ᵥ x) < 0 := by linarith
    have h_Lam_w : Λ.val *ᵥ w = Bz_val *ᵥ w' := by
      rw [h_mul]
      exact (Matrix.mulVec_mulVec w Bz_val R.val).symm
    have h_inner_neg2 : minkowskiInner (Bz_val *ᵥ w') (Λ.val *ᵥ x) < 0 := by
      rwa [← h_Lam_w]
    have hBz_w'_0 : (Bz_val *ᵥ w') 0 = (1 / Real.sqrt (1 - v ^ 2)) * (w' 0 - v * w' 3) := by
      change (real_boost_z v *ᵥ w') 0 = _
      simp [real_boost_z, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hBz_w'_1 : (Bz_val *ᵥ w') 1 = 0 := by
      change (real_boost_z v *ᵥ w') 1 = _
      have : (real_boost_z v *ᵥ w') 1 = w' 1 := by
        simp [real_boost_z, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [this]
      exact hR_1
    have hBz_w'_2 : (Bz_val *ᵥ w') 2 = 0 := by
      change (real_boost_z v *ᵥ w') 2 = _
      have : (real_boost_z v *ᵥ w') 2 = w' 2 := by
        simp [real_boost_z, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [this]
      exact hR_2
    have hBz_w'_3 : (Bz_val *ᵥ w') 3 = 0 := by
      change (real_boost_z v *ᵥ w') 3 = _
      have : (real_boost_z v *ᵥ w') 3 =
          -((Real.sqrt (1 - v ^ 2))⁻¹ * v * w' 0) + (Real.sqrt (1 - v ^ 2))⁻¹ * w' 3 := by
        simp [real_boost_z, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [this]
      dsimp [v]
      have h_w'0_ne_0 : w' 0 ≠ 0 := by linarith
      have h_div : (w' 3 / w' 0) * w' 0 = w' 3 := div_mul_cancel₀ (w' 3) h_w'0_ne_0
      calc
        -((Real.sqrt (1 - (w' 3 / w' 0) ^ 2))⁻¹ * (w' 3 / w' 0) * w' 0) +
            (Real.sqrt (1 - (w' 3 / w' 0) ^ 2))⁻¹ * w' 3
          = (Real.sqrt (1 - (w' 3 / w' 0) ^ 2))⁻¹ * (-( (w' 3 / w' 0) * w' 0) + w' 3) := by ring
        _ = (Real.sqrt (1 - (w' 3 / w' 0) ^ 2))⁻¹ * (-w' 3 + w' 3) := by rw [h_div]
        _ = 0 := by ring
    have h_inner_exp : minkowskiInner (Bz_val *ᵥ w') (Λ.val *ᵥ x) =
        (Bz_val *ᵥ w') 0 * (Λ.val *ᵥ x) 0 := by
      rw [minkowskiInner_explicit]
      rw [hBz_w'_1, hBz_w'_2, hBz_w'_3]
      ring
    have h_c_neg : (Bz_val *ᵥ w') 0 * (Λ.val *ᵥ x) 0 < 0 := by
      rwa [h_inner_exp] at h_inner_neg2
    have h_c_pos : (Bz_val *ᵥ w') 0 > 0 := by
      rw [hBz_w'_0]
      have h_sqrt_pos : 1 / Real.sqrt (1 - v ^ 2) > 0 := by
        apply one_div_pos.mpr
        apply Real.sqrt_pos.mpr
        linarith
      have h_term2_pos : w' 0 - v * w' 3 > 0 := by
        dsimp [v]
        have h_w'0_ne_0 : w' 0 ≠ 0 := by linarith
        have h_eq : w' 0 - (w' 3 / w' 0) * w' 3 = (w' 0 ^ 2 - w' 3 ^ 2) / w' 0 := by
          calc
            w' 0 - (w' 3 / w' 0) * w' 3 = (w' 0 * w' 0) / w' 0 - w' 3 ^ 2 / w' 0 := by
              rw [mul_div_cancel_right₀ (w' 0) h_w'0_ne_0]
              ring
            _ = (w' 0 ^ 2 - w' 3 ^ 2) / w' 0 := by ring
        rw [h_eq]
        exact div_pos hw'_inner h_w'0_pos
      exact mul_pos h_sqrt_pos h_term2_pos
    have h_or := mul_neg_iff.mp h_c_neg
    exact h_or.resolve_right (fun h => not_lt_of_gt h_c_pos h.1) |>.2

lemma spatial_rotation_R_3_0 (R : Matrix.GeneralLinearGroup (Fin 4) ℝ)
  (hR_lor : R.valᵀ * minkowskiMetricReal * R.val = minkowskiMetricReal)
  (hR_spatial : ∀ x, (R.val *ᵥ x) 0 = x 0) :
  R.val 3 0 = 0 := by
  let e0 : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  have he0_2 : e0 2 = 0 := by simp [e0]
  have he0_3 : e0 3 = 0 := by simp [e0]
  have h_inner_e0 : minkowskiInner e0 e0 = 1 := by
    rw [minkowskiInner_explicit]
    simp [he0_0, he0_1, he0_2, he0_3]
  have h_inner_Re0 : minkowskiInner (R.val *ᵥ e0) (R.val *ᵥ e0) = 1 := by
    rw [lorentz_preserves_inner R.val hR_lor e0 e0, h_inner_e0]
  have h_Re0_0 : (R.val *ᵥ e0) 0 = 1 := by
    rw [hR_spatial e0, he0_0]
  have h_Re0_1 : (R.val *ᵥ e0) 1 = R.val 1 0 := by
    change ∑ j, R.val 1 j * e0 j = R.val 1 0
    rw [Fin.sum_univ_four]
    simp [e0]
  have h_Re0_2 : (R.val *ᵥ e0) 2 = R.val 2 0 := by
    change ∑ j, R.val 2 j * e0 j = R.val 2 0
    rw [Fin.sum_univ_four]
    simp [e0]
  have h_Re0_3 : (R.val *ᵥ e0) 3 = R.val 3 0 := by
    change ∑ j, R.val 3 j * e0 j = R.val 3 0
    rw [Fin.sum_univ_four]
    simp [e0]
  have h_exp : minkowskiInner (R.val *ᵥ e0) (R.val *ᵥ e0) =
      1 - (R.val 1 0)^2 - (R.val 2 0)^2 - (R.val 3 0)^2 := by
    rw [minkowskiInner_explicit, h_Re0_0, h_Re0_1, h_Re0_2, h_Re0_3]
    generalize v1 : R.val 1 0 = a
    generalize v2 : R.val 2 0 = b
    generalize v3 : R.val 3 0 = c
    ring
  rw [h_exp] at h_inner_Re0
  have h_sum_zero : (R.val 1 0)^2 + (R.val 2 0)^2 + (R.val 3 0)^2 = 0 := by
    generalize v1 : (R.val 1 0)^2 = a at h_inner_Re0 ⊢
    generalize v2 : (R.val 2 0)^2 = b at h_inner_Re0 ⊢
    generalize v3 : (R.val 3 0)^2 = c at h_inner_Re0 ⊢
    linarith
  have h_sq_nonneg : 0 ≤ (R.val 1 0)^2 + (R.val 2 0)^2 := by positivity
  have h_3_sq_zero : (R.val 3 0)^2 = 0 := by
    generalize v1 : (R.val 1 0)^2 + (R.val 2 0)^2 = a at h_sum_zero h_sq_nonneg ⊢
    generalize v3 : (R.val 3 0)^2 = c at h_sum_zero ⊢
    have h_c_nonneg : 0 ≤ c := by rw [←v3]; exact sq_nonneg (R.val 3 0)
    linarith
  exact sq_eq_zero_iff.mp h_3_sq_zero

def rotation_to_z_wedge_T : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

lemma rotation_to_z_wedge_aux_neg
  (K' : Set (Fin 4 → ℝ)) (hK'_past : ∀ y ∈ K', y 0 < 0)
  (w : Fin 4 → ℝ) (hw_space : w 0 > Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))
  (R : Matrix.GeneralLinearGroup (Fin 4) ℝ)
  (hR_lor : R.valᵀ * minkowskiMetricReal * R.val = minkowskiMetricReal)
  (hR_det : R.val.det = 1)
  (hR_1 : (R.val *ᵥ w) 1 = 0) (hR_2 : (R.val *ᵥ w) 2 = 0)
  (hR_0 : (R.val *ᵥ w) 0 = w 0) (hR_spatial : ∀ y, (R.val *ᵥ y) 0 = y 0)
  (hw_sep : ∀ y ∈ K', minkowskiInner w (rotation_to_z_wedge_T *ᵥ y) < 0)
  (hx_past : ∀ y ∈ K', (rotation_to_z_wedge_T *ᵥ y) 0 > 0)
  (hw'_0_pos : (R.val *ᵥ w) 0 > 0)
  (h_w'3_sq : (R.val *ᵥ w) 3 ^ 2 = w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)
  (h_w'3 : (R.val *ᵥ w) 3 < 0) :
  ∃ (Λ_rot : Matrix.GeneralLinearGroup (Fin 4) ℝ),
    Λ_rot.valᵀ * minkowskiMetricReal * Λ_rot.val = minkowskiMetricReal ∧
    (Λ_rot.val.det = 1) ∧
    ∀ y ∈ K', |(Λ_rot.val *ᵥ y) 0| < (Λ_rot.val *ᵥ y) 3 := by
  let w' := R.val *ᵥ w
  let S_val := algebraic_rotation_y (-1) 0
  have h_sq : (-1:ℝ)^2 + 0^2 = 1 := by norm_num
  have hS_lor := algebraic_rotation_y_is_lorentz (-1) 0 h_sq
  let S_inv := S_val
  have hS_inv : S_val * S_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> {
      simp only [Matrix.mul_apply, Matrix.one_apply]
      rw [Fin.sum_univ_four]
      simp [S_val, S_inv, algebraic_rotation_y]
    }
  have hS_inv2 : S_inv * S_val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> {
      simp only [Matrix.mul_apply, Matrix.one_apply]
      rw [Fin.sum_univ_four]
      simp [S_val, S_inv, algebraic_rotation_y]
    }
  let S : Matrix.GeneralLinearGroup (Fin 4) ℝ := ⟨S_val, S_inv, hS_inv, hS_inv2⟩
  let Λ := S * R
  use Λ
  refine ⟨?_, ?_, ?_⟩
  · exact lorentz_mul S_val R.val hS_lor hR_lor
  · change (S.val * R.val).det = 1
    rw [Matrix.det_mul, algebraic_rotation_y_det (-1) 0 h_sq, hR_det, mul_one]
  · intro y hy
    have h_x_past := hx_past y hy
    have hy_past : y 0 < 0 := hK'_past y hy
    have h_sep_x := hw_sep y hy
    have h_inner : minkowskiInner w' (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) =
        minkowskiInner w (rotation_to_z_wedge_T *ᵥ y) :=
      lorentz_preserves_inner R.val hR_lor w (rotation_to_z_wedge_T *ᵥ y)
    rw [←h_inner] at h_sep_x
    have h_exp : minkowskiInner w' (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) =
        w' 0 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 0 -
        w' 1 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 1 -
        w' 2 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 2 -
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      rw [minkowskiInner_explicit]
    rw [h_exp] at h_sep_x
    have hw'1 : w' 1 = 0 := hR_1
    have hw'2 : w' 2 = 0 := hR_2
    rw [hw'1, hw'2] at h_sep_x
    have h_x0 : (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 0 =
        (rotation_to_z_wedge_T *ᵥ y) 0 :=
      hR_spatial (rotation_to_z_wedge_T *ᵥ y)
    rw [h_x0] at h_sep_x
    have h_ineq : w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      have h_simp : w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 -
          0 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 1 -
          0 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 2 -
          w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 =
          w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 -
          w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by ring
      linarith
    have h_y0_eq : (rotation_to_z_wedge_T *ᵥ y) 0 = -y 0 := by
      change ∑ i : Fin 4, rotation_to_z_wedge_T 0 i * y i = -y 0
      rw [Fin.sum_univ_four]
      change (-1) * y 0 + 0 * y 1 + 0 * y 2 + 0 * y 3 = -y 0
      ring
    have h_abs_y0 : (rotation_to_z_wedge_T *ᵥ y) 0 = |y 0| := by
      rw [h_y0_eq, abs_of_neg hy_past]
    have h_T_val_y0_pos : (rotation_to_z_wedge_T *ᵥ y) 0 > 0 := h_x_past
    have h_neg_w'3_pos : -w' 3 > 0 := by exact neg_pos.mpr h_w'3
    have h_w'0_gt : w' 0 > -w' 3 := by
      have h_sq_gt : (-w' 3)^2 < w' 0^2 := by
        calc
          (-w' 3)^2 = w' 3^2 := by ring
          _ = w 1^2 + w 2^2 + w 3^2 := h_w'3_sq
          _ < w 0^2 := by
            have h_nonneg : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
            have h_sq_w : (Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))^2 < w 0 ^ 2 := by
              have h_sqrt_nonneg : 0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
              nlinarith
            rwa [Real.sq_sqrt h_nonneg] at h_sq_w
          _ = w' 0^2 := by
            have hw'0_eq : w' 0 = w 0 := hR_0
            rw [hw'0_eq]
      generalize hw0_var : w' 0 = v_0 at h_sq_gt hw'_0_pos
      generalize hw3_var : w' 3 = v_3 at h_sq_gt h_neg_w'3_pos
      nlinarith
    have h_step1 : (-w' 3) * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 := by
      exact mul_lt_mul_of_pos_right h_w'0_gt h_T_val_y0_pos
    have h_step2 : w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      generalize v1 : w' 0 = a
      generalize v2 : (rotation_to_z_wedge_T *ᵥ y) 0 = b
      generalize v3 : w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 = c
      have h_ineq_g : a * b < c := by rw [←v1, ←v2, ←v3]; exact h_ineq
      exact h_ineq_g
    have h_step3 : (-w' 3) * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      exact lt_trans h_step1 h_step2
    have h_step4 : (-w' 3) * (rotation_to_z_wedge_T *ᵥ y) 0 <
        (-w' 3) * (-(R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3) := by
      have h_eq : w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 =
          (-w' 3) * (-(R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3) := by
        generalize a : w' 3 = a_var
        generalize b : (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 = b_var
        ring
      rwa [h_eq] at h_step3
    have h_final : (rotation_to_z_wedge_T *ᵥ y) 0 < -(R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 :=
      lt_of_mul_lt_mul_left h_step4 (le_of_lt h_neg_w'3_pos)
    have h_R_val_0 : (Λ.val *ᵥ y) 0 = y 0 := by
      have h1 : (Λ.val *ᵥ y) 0 = ∑ i : Fin 4, (S_val * R.val) 0 i * y i := rfl
      have h2 : ∀ i, (S_val * R.val) 0 i = ∑ j : Fin 4, S_val 0 j * R.val j i := fun i => rfl
      rw [h1]
      simp_rw [h2]
      have h3 : ∀ i, ∑ j : Fin 4, S_val 0 j * R.val j i = R.val 0 i := by
        intro i
        have hS00 : S_val 0 0 = 1 := rfl
        have hS01 : S_val 0 1 = 0 := rfl
        have hS02 : S_val 0 2 = 0 := rfl
        have hS03 : S_val 0 3 = 0 := rfl
        rw [Fin.sum_univ_four, hS00, hS01, hS02, hS03]
        ring
      have h_sum : ∑ i : Fin 4, (∑ j : Fin 4, S_val 0 j * R.val j i) * y i =
          ∑ i : Fin 4, R.val 0 i * y i := by
        congr
        ext i
        rw [h3 i]
      rw [h_sum]
      have h_R0 : ∑ i : Fin 4, R.val 0 i * y i = (R.val *ᵥ y) 0 := rfl
      rw [h_R0]
      exact hR_spatial y
    have h_R_val_3 : (Λ.val *ᵥ y) 3 = -(R.val *ᵥ y) 3 := by
      have h1 : (Λ.val *ᵥ y) 3 = ∑ i : Fin 4, (S_val * R.val) 3 i * y i := rfl
      have h2 : ∀ i, (S_val * R.val) 3 i = ∑ j : Fin 4, S_val 3 j * R.val j i := fun i => rfl
      rw [h1]
      simp_rw [h2]
      have h3 : ∀ i, ∑ j : Fin 4, S_val 3 j * R.val j i = -R.val 3 i := by
        intro i
        have hS30 : S_val 3 0 = 0 := rfl
        have hS31 : S_val 3 1 = 0 := neg_zero
        have hS32 : S_val 3 2 = 0 := rfl
        have hS33 : S_val 3 3 = -1 := rfl
        rw [Fin.sum_univ_four, hS30, hS31, hS32, hS33]
        ring
      have h_sum : ∑ i : Fin 4, (∑ j : Fin 4, S_val 3 j * R.val j i) * y i =
          ∑ i : Fin 4, -R.val 3 i * y i := by
        congr
        ext i
        rw [h3 i]
      rw [h_sum]
      have h4 : ∑ i : Fin 4, -R.val 3 i * y i = -(∑ i : Fin 4, R.val 3 i * y i) := by
        rw [← Finset.sum_neg_distrib]
        congr
        ext i
        ring
      rw [h4]
      rfl
    have h_T_val_3 : (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 = (R.val *ᵥ y) 3 := by
      have h_R30 : R.val 3 0 = 0 := lorentz_spatial_zero R.val hR_lor hR_spatial
      have h_T0 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 0 = -y' 0 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 0 i * y' i = -y' 0
        rw [Fin.sum_univ_four]
        change (-1) * y' 0 + 0 * y' 1 + 0 * y' 2 + 0 * y' 3 = -y' 0
        ring
      have h_T1 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 1 = y' 1 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 1 i * y' i = y' 1
        rw [Fin.sum_univ_four]
        change 0 * y' 0 + 1 * y' 1 + 0 * y' 2 + 0 * y' 3 = y' 1
        ring
      have h_T2 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 2 = y' 2 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 2 i * y' i = y' 2
        rw [Fin.sum_univ_four]
        change 0 * y' 0 + 0 * y' 1 + 1 * y' 2 + 0 * y' 3 = y' 2
        ring
      have h_T3 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 3 = y' 3 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 3 i * y' i = y' 3
        rw [Fin.sum_univ_four]
        change 0 * y' 0 + 0 * y' 1 + 0 * y' 2 + 1 * y' 3 = y' 3
        ring
      exact matrix_mulVec_three_eq R.val rotation_to_z_wedge_T h_R30 h_T0 h_T1 h_T2 h_T3 y
    rw [h_T_val_3] at h_final
    rw [h_abs_y0] at h_final
    have h_R_val_0_abs : |(Λ.val *ᵥ y) 0| = |y 0| := by rw [h_R_val_0]
    rw [h_R_val_0_abs, h_R_val_3]
    exact h_final

lemma rotation_to_z_wedge_aux_pos
  (K' : Set (Fin 4 → ℝ)) (hK'_past : ∀ y ∈ K', y 0 < 0)
  (w : Fin 4 → ℝ) (hw_space : w 0 > Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))
  (R : Matrix.GeneralLinearGroup (Fin 4) ℝ)
  (hR_lor : R.valᵀ * minkowskiMetricReal * R.val = minkowskiMetricReal)
  (hR_det : R.val.det = 1)
  (hR_1 : (R.val *ᵥ w) 1 = 0) (hR_2 : (R.val *ᵥ w) 2 = 0)
  (hR_0 : (R.val *ᵥ w) 0 = w 0) (hR_spatial : ∀ y, (R.val *ᵥ y) 0 = y 0)
  (hw_sep : ∀ y ∈ K', minkowskiInner w (rotation_to_z_wedge_T *ᵥ y) < 0)
  (hx_past : ∀ y ∈ K', (rotation_to_z_wedge_T *ᵥ y) 0 > 0)
  (hw'_0_pos : (R.val *ᵥ w) 0 > 0)
  (hw'_3_nz : (R.val *ᵥ w) 3 ≠ 0)
  (h_w'3_sq : (R.val *ᵥ w) 3 ^ 2 = w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)
  (h_w'3 : ¬ (R.val *ᵥ w) 3 < 0) :
  ∃ (Λ_rot : Matrix.GeneralLinearGroup (Fin 4) ℝ),
    Λ_rot.valᵀ * minkowskiMetricReal * Λ_rot.val = minkowskiMetricReal ∧
    (Λ_rot.val.det = 1) ∧
    ∀ y ∈ K', |(Λ_rot.val *ᵥ y) 0| < (Λ_rot.val *ᵥ y) 3 := by
  let w' := R.val *ᵥ w
  let Λ := R
  use Λ
  refine ⟨?_, ?_, ?_⟩
  · exact hR_lor
  · exact hR_det
  · intro y hy
    have h_x_past := hx_past y hy
    have hy_past : y 0 < 0 := hK'_past y hy
    have h_sep_x := hw_sep y hy
    have h_inner : minkowskiInner w' (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) =
        minkowskiInner w (rotation_to_z_wedge_T *ᵥ y) :=
      lorentz_preserves_inner R.val hR_lor w (rotation_to_z_wedge_T *ᵥ y)
    rw [←h_inner] at h_sep_x
    have h_exp : minkowskiInner w' (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) =
        w' 0 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 0 -
        w' 1 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 1 -
        w' 2 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 2 -
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      rw [minkowskiInner_explicit]
    rw [h_exp] at h_sep_x
    have hw'1 : w' 1 = 0 := hR_1
    have hw'2 : w' 2 = 0 := hR_2
    rw [hw'1, hw'2] at h_sep_x
    have h_x0 : (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 0 =
        (rotation_to_z_wedge_T *ᵥ y) 0 :=
      hR_spatial (rotation_to_z_wedge_T *ᵥ y)
    rw [h_x0] at h_sep_x
    have h_ineq : w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      have h_simp : w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 -
          0 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 1 -
          0 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 2 -
          w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 =
          w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 -
          w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by ring
      linarith
    have h_y0_eq : (rotation_to_z_wedge_T *ᵥ y) 0 = -y 0 := by
      change ∑ i : Fin 4, rotation_to_z_wedge_T 0 i * y i = -y 0
      rw [Fin.sum_univ_four]
      change (-1) * y 0 + 0 * y 1 + 0 * y 2 + 0 * y 3 = -y 0
      ring
    have h_abs_y0 : (rotation_to_z_wedge_T *ᵥ y) 0 = |y 0| := by
      rw [h_y0_eq, abs_of_neg hy_past]
    have h_w'0_gt : w' 0 > w' 3 := by
      have h_sq : (w' 3)^2 < w' 0^2 := by
        calc
          (w' 3)^2 = w 1^2 + w 2^2 + w 3^2 := h_w'3_sq
          _ < w 0^2 := by
            have h_sqrt_nonneg : 0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
            have ht1 := mul_self_lt_mul_self h_sqrt_nonneg hw_space
            rw [←pow_two, ←pow_two] at ht1
            have h_nonneg : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
            rwa [Real.sq_sqrt h_nonneg] at ht1
          _ = w' 0^2 := by
            have hw'0_eq : w' 0 = w 0 := hR_0
            rw [hw'0_eq]
      have hs1 : Real.sqrt ((w' 3)^2) < Real.sqrt (w' 0^2) := by
        apply Real.sqrt_lt_sqrt
        · exact sq_nonneg (w' 3)
        · exact h_sq
      rwa [Real.sqrt_sq (not_lt.mp h_w'3), Real.sqrt_sq (le_of_lt hw'_0_pos)] at hs1
    have h_T_val_y0_pos : (rotation_to_z_wedge_T *ᵥ y) 0 > 0 := h_x_past
    have h_w'3_pos : w' 3 > 0 := by
      have h1 : 0 ≤ w' 3 := not_lt.mp h_w'3
      have h2 : 0 ≠ w' 3 := Ne.symm hw'_3_nz
      exact lt_of_le_of_ne h1 h2
    have h_step1 : w' 3 * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 := by
      exact mul_lt_mul_of_pos_right h_w'0_gt h_T_val_y0_pos
    have h_step2 : w' 0 * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      generalize v1 : w' 0 = a
      generalize v2 : (rotation_to_z_wedge_T *ᵥ y) 0 = b
      generalize v3 : w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 = c
      have h_ineq_g : a * b < c := by rw [←v1, ←v2, ←v3]; exact h_ineq
      exact h_ineq_g
    have h_step3 : w' 3 * (rotation_to_z_wedge_T *ᵥ y) 0 <
        w' 3 * (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 := by
      exact lt_trans h_step1 h_step2
    have h_final : (rotation_to_z_wedge_T *ᵥ y) 0 < (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 :=
      lt_of_mul_lt_mul_left h_step3 (le_of_lt h_w'3_pos)
    have h_R_val_0 : (Λ.val *ᵥ y) 0 = y 0 := hR_spatial y
    have h_T_val_3 : (R.val *ᵥ (rotation_to_z_wedge_T *ᵥ y)) 3 = (R.val *ᵥ y) 3 := by
      have h_R30 : R.val 3 0 = 0 := lorentz_spatial_zero R.val hR_lor hR_spatial
      have h_T0 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 0 = -y' 0 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 0 i * y' i = -y' 0
        rw [Fin.sum_univ_four]
        change (-1) * y' 0 + 0 * y' 1 + 0 * y' 2 + 0 * y' 3 = -y' 0
        ring
      have h_T1 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 1 = y' 1 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 1 i * y' i = y' 1
        rw [Fin.sum_univ_four]
        change 0 * y' 0 + 1 * y' 1 + 0 * y' 2 + 0 * y' 3 = y' 1
        ring
      have h_T2 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 2 = y' 2 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 2 i * y' i = y' 2
        rw [Fin.sum_univ_four]
        change 0 * y' 0 + 0 * y' 1 + 1 * y' 2 + 0 * y' 3 = y' 2
        ring
      have h_T3 : ∀ y', (rotation_to_z_wedge_T *ᵥ y') 3 = y' 3 := by
        intro y'
        change ∑ i : Fin 4, rotation_to_z_wedge_T 3 i * y' i = y' 3
        rw [Fin.sum_univ_four]
        change 0 * y' 0 + 0 * y' 1 + 0 * y' 2 + 1 * y' 3 = y' 3
        ring
      exact matrix_mulVec_three_eq R.val rotation_to_z_wedge_T h_R30 h_T0 h_T1 h_T2 h_T3 y
    rw [h_T_val_3] at h_final
    rw [h_abs_y0] at h_final
    have h_R_val_0_abs : |(Λ.val *ᵥ y) 0| = |y 0| := by
      have ht1 : (Λ.val *ᵥ y) 0 = y 0 := h_R_val_0
      rw [ht1]
    have ht2 : (R.val *ᵥ y) 3 = (Λ.val *ᵥ y) 3 := rfl
    rw [ht2] at h_final
    rw [h_R_val_0_abs]
    exact h_final

lemma rotation_to_z_wedge
  (K' : Set (Fin 4 → ℝ)) (hK'_compact : IsCompact K') (hK'_convex : Convex ℝ K')
  (hK'_spacelike : ∀ w' ∈ K', is_spacelike w')
  (hK'_past : ∀ w' ∈ K', w' 0 < 0)
  (hK'_nonempty : K'.Nonempty) :
  ∃ (Λ_rot : Matrix.GeneralLinearGroup (Fin 4) ℝ),
    Λ_rot.valᵀ * minkowskiMetricReal * Λ_rot.val = minkowskiMetricReal ∧
    (Λ_rot.val.det = 1) ∧
    ∀ w' ∈ K', |(Λ_rot.val *ᵥ w') 0| < (Λ_rot.val *ᵥ w') 3 := by
  let T_val := rotation_to_z_wedge_T
  have hT_cont : Continuous (fun x => T_val *ᵥ x) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    apply continuous_finsetSum
    intro j _
    exact (continuous_apply j).const_smul (T_val i j)
  let K'' := (fun x => T_val *ᵥ x) '' K'
  have hK''_compact : IsCompact K'' := hK'_compact.image hT_cont
  have hT_lin : IsLinearMap ℝ (fun x => T_val *ᵥ x) := by
    constructor
    · intro x y; exact Matrix.mulVec_add T_val x y
    · intro c x; exact Matrix.mulVec_smul T_val c x
  have hK''_convex : Convex ℝ K'' := hK'_convex.is_linear_image hT_lin
  have hK''_spacelike : ∀ w'' ∈ K'', is_spacelike w'' := by
    rintro w'' ⟨w', hw', rfl⟩
    have h_w'_space := hK'_spacelike w' hw'
    have h_inner_eq : minkowskiInner (T_val *ᵥ w') (T_val *ᵥ w') = minkowskiInner w' w' := by
      rw [minkowskiInner_explicit, minkowskiInner_explicit]
      have h0 : (T_val *ᵥ w') 0 = -w' 0 := by
        change ∑ i : Fin 4, T_val 0 i * w' i = -w' 0
        rw [Fin.sum_univ_four]
        change (-1) * w' 0 + 0 * w' 1 + 0 * w' 2 + 0 * w' 3 = -w' 0
        ring
      have h1 : (T_val *ᵥ w') 1 = w' 1 := by
        change ∑ i : Fin 4, T_val 1 i * w' i = w' 1
        rw [Fin.sum_univ_four]
        change 0 * w' 0 + 1 * w' 1 + 0 * w' 2 + 0 * w' 3 = w' 1
        ring
      have h2 : (T_val *ᵥ w') 2 = w' 2 := by
        change ∑ i : Fin 4, T_val 2 i * w' i = w' 2
        rw [Fin.sum_univ_four]
        change 0 * w' 0 + 0 * w' 1 + 1 * w' 2 + 0 * w' 3 = w' 2
        ring
      have h3 : (T_val *ᵥ w') 3 = w' 3 := by
        change ∑ i : Fin 4, T_val 3 i * w' i = w' 3
        rw [Fin.sum_univ_four]
        change 0 * w' 0 + 0 * w' 1 + 0 * w' 2 + 1 * w' 3 = w' 3
        ring
      rw [h0, h1, h2, h3]
      ring
    unfold is_spacelike at *
    rwa [h_inner_eq]
  have hK''_future : ∀ w'' ∈ K'', w'' 0 > 0 := by
    rintro w'' ⟨w', hw', rfl⟩
    have h_w'_past := hK'_past w' hw'
    have h_T_y0 : (T_val *ᵥ w') 0 = -w' 0 := by
      change ∑ i : Fin 4, T_val 0 i * w' i = -w' 0
      rw [Fin.sum_univ_four]
      change (-1) * w' 0 + 0 * w' 1 + 0 * w' 2 + 0 * w' 3 = -w' 0
      ring
    change (T_val *ᵥ w') 0 > 0
    rw [h_T_y0]
    linarith
  have hK''_nonempty : K''.Nonempty := hK'_nonempty.image (fun x => T_val *ᵥ x)
  have h_sep := separation_hyperplane_exists K'' hK''_compact hK''_convex
    hK''_spacelike hK''_nonempty
  rcases h_sep with ⟨u, hu_cone, h_sep_u⟩
  have h_strict_sep := exists_strictly_timelike_separator K'' hK''_compact u hu_cone h_sep_u
  rcases h_strict_sep with ⟨w, hw_space, hw_sep⟩
  have hw_non_spacelike : ¬ is_spacelike w := by
    intro hw_sp
    have hw0_sq : w 0 ^ 2 > w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      have h_nonneg : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
      have h_sq : (Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))^2 < w 0 ^ 2 := by
        have h_sqrt_nonneg : 0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
        nlinarith
      rwa [Real.sq_sqrt h_nonneg] at h_sq
    have h_sp_eq : minkowskiInner w w = w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 := by
      rw [minkowskiInner_explicit]
      ring
    change minkowskiInner w w < 0 at hw_sp
    rw [h_sp_eq] at hw_sp
    linarith
  have h_align := lorentz_align_non_spacelike w hw_non_spacelike
  let R := Classical.choose h_align
  have hR := Classical.choose_spec h_align
  have hR_lor := hR.1
  have hR_det := hR.2.1
  have hR_1 := hR.2.2.1
  have hR_2 := hR.2.2.2.1
  have hR_0 := hR.2.2.2.2.1
  have hR_spatial := hR.2.2.2.2.2
  let w' := R.val *ᵥ w
  have h_w'3_sq : w' 3 ^ 2 = w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    have h_inner : minkowskiInner w' w' = minkowskiInner w w :=
      lorentz_preserves_inner R.val hR_lor w w
    have h_w'_inner : minkowskiInner w' w' = w' 0 ^ 2 - w' 1 ^ 2 - w' 2 ^ 2 - w' 3 ^ 2 := by
      rw [minkowskiInner_explicit]
      ring
    have h_w_inner : minkowskiInner w w = w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 := by
      rw [minkowskiInner_explicit]
      ring
    have hw'1 : w' 1 = 0 := hR_1
    have hw'2 : w' 2 = 0 := hR_2
    have hw'0 : w' 0 = w 0 := hR_0
    rw [h_w'_inner, h_w_inner, hw'1, hw'2, hw'0] at h_inner
    linarith
  have hw'_0_pos : w' 0 > 0 := by
    have hw'0 : w' 0 = w 0 := hR_0
    rw [hw'0]
    calc
      0 ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := Real.sqrt_nonneg _
      _ < w 0 := hw_space
  have hw'_3_nz : w' 3 ≠ 0 := by
    intro h
    rw [h] at h_w'3_sq
    have h_sum_zero : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by linarith
    have h_w_zero : Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) = 0 :=
      Real.sqrt_eq_zero'.mpr (by linarith)
    have hw0_pos : w 0 > 0 := by linarith
    have hu_cone_prop := hu_cone.1
    rcases hK''_nonempty with ⟨x, hx⟩
    have h_sep_x := hw_sep x hx
    have hx0_pos := hK''_future x hx
    have h_inner_x : minkowskiInner w x =
        w 0 * x 0 - w 1 * x 1 - w 2 * x 2 - w 3 * x 3 := by rw [minkowskiInner_explicit]
    have hw1_zero : w 1 = 0 := by
      have h1 : 0 ≤ w 1 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ w 2 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ w 3 ^ 2 := sq_nonneg _
      nlinarith
    have hw2_zero : w 2 = 0 := by
      have h1 : 0 ≤ w 1 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ w 2 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ w 3 ^ 2 := sq_nonneg _
      nlinarith
    have hw3_zero : w 3 = 0 := by
      have h1 : 0 ≤ w 1 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ w 2 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ w 3 ^ 2 := sq_nonneg _
      nlinarith
    rw [hw1_zero, hw2_zero, hw3_zero] at h_inner_x
    have h_inner_x_pos : w 0 * x 0 > 0 := mul_pos hw0_pos hx0_pos
    linarith
  have hw_sep_T : ∀ y ∈ K', minkowskiInner w (rotation_to_z_wedge_T *ᵥ y) < 0 := by
    intro y hy
    exact hw_sep (rotation_to_z_wedge_T *ᵥ y) ⟨y, hy, rfl⟩
  have hx_past_T : ∀ y ∈ K', (rotation_to_z_wedge_T *ᵥ y) 0 > 0 := by
    intro y hy
    exact hK''_future (rotation_to_z_wedge_T *ᵥ y) ⟨y, hy, rfl⟩
  by_cases h_w'3 : w' 3 < 0
  · apply rotation_to_z_wedge_aux_neg K' hK'_past w hw_space R hR_lor hR_det hR_1 hR_2 hR_0
      hR_spatial hw_sep_T hx_past_T hw'_0_pos h_w'3_sq h_w'3
  · apply rotation_to_z_wedge_aux_pos K' hK'_past w hw_space R hR_lor hR_det hR_1 hR_2 hR_0
      hR_spatial hw_sep_T hx_past_T hw'_0_pos hw'_3_nz h_w'3_sq h_w'3

lemma bhw_geometric_lemma (K : Set (Fin 4 → ℝ)) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
  (hK_spacelike : ∀ w ∈ K, is_spacelike w)
  (u : Fin 4 → ℝ) (_hu : ¬ is_spacelike u)
  (_h_sep : ∀ w ∈ K, minkowskiInner u w ≥ 0) :
  ∃ (Λ : Matrix.GeneralLinearGroup (Fin 4) ℝ),
    (Matrix.transpose Λ.val * minkowskiMetricReal * Λ.val = minkowskiMetricReal) ∧
    (Λ.val.det = 1) ∧
    ∀ w ∈ K, |Matrix.mulVec Λ.val w 0| < Matrix.mulVec Λ.val w 3 := by
  by_cases hK_nonempty : K.Nonempty
  · obtain ⟨Λ_past, hΛ_past_lor, hΛ_past_det, h_past⟩ :=
      exists_lorentz_mapping_K_past K hK_compact hK_convex hK_spacelike hK_nonempty
    let K' := (fun w => Λ_past.val *ᵥ w) '' K
    have h_cont : Continuous (fun (w : Fin 4 → ℝ) => Λ_past.val *ᵥ w) := by
      apply continuous_pi
      intro i
      simp only [Matrix.mulVec, dotProduct]
      apply continuous_finsetSum
      intro j _
      have h_const : Continuous (fun (a : Fin 4 → ℝ) => Λ_past.val i j * a j) := by
        exact Continuous.const_smul (continuous_apply j) (Λ_past.val i j)
      exact h_const
    have hK'_compact : IsCompact K' := hK_compact.image h_cont
    have hK'_nonempty : K'.Nonempty := hK_nonempty.image _
    have h_lin : IsLinearMap ℝ (fun w => Λ_past.val *ᵥ w) := by
      constructor
      · intro x y; exact Matrix.mulVec_add Λ_past.val x y
      · intro c x; exact Matrix.mulVec_smul Λ_past.val c x
    have hK'_convex : Convex ℝ K' := hK_convex.is_linear_image h_lin
    have hK'_spacelike : ∀ w' ∈ K', is_spacelike w' := by
      rintro w' ⟨w, hw, rfl⟩
      have h_w_space := hK_spacelike w hw
      have h_inner_eq : minkowskiInner (Λ_past.val *ᵥ w) (Λ_past.val *ᵥ w) = minkowskiInner w w :=
        lorentz_preserves_inner Λ_past.val hΛ_past_lor w w
      unfold is_spacelike at *
      rwa [h_inner_eq]
    have hK'_past : ∀ w' ∈ K', w' 0 < 0 := by
      rintro w' ⟨w, hw, rfl⟩
      exact h_past w hw
    obtain ⟨Λ_rot, hΛ_rot_lor, hΛ_rot_det, h_wedge⟩ :=
      rotation_to_z_wedge K' hK'_compact hK'_convex hK'_spacelike hK'_past hK'_nonempty
    let Λ := Λ_rot * Λ_past
    use Λ
    refine ⟨?_, ?_, ?_⟩
    · change (Λ_rot.val * Λ_past.val)ᵀ * minkowskiMetricReal *
          (Λ_rot.val * Λ_past.val) = minkowskiMetricReal
      rw [Matrix.transpose_mul]
      have h1 : Λ_past.valᵀ * (Λ_rot.valᵀ * minkowskiMetricReal * Λ_rot.val) * Λ_past.val =
          Λ_past.valᵀ * minkowskiMetricReal * Λ_past.val := by rw [hΛ_rot_lor]
      have h2 : (Λ_past.valᵀ * Λ_rot.valᵀ) * minkowskiMetricReal * (Λ_rot.val * Λ_past.val) =
          Λ_past.valᵀ * (Λ_rot.valᵀ * minkowskiMetricReal * Λ_rot.val) * Λ_past.val := by
        simp only [Matrix.mul_assoc]
      rw [h2, h1, hΛ_past_lor]
    · change (Λ_rot.val * Λ_past.val).det = 1
      rw [Matrix.det_mul, hΛ_rot_det, hΛ_past_det, mul_one]
    · intro w hw
      have h_w' : Λ_past.val *ᵥ w ∈ K' := ⟨w, hw, rfl⟩
      have h_wedge_w := h_wedge (Λ_past.val *ᵥ w) h_w'
      have h_assoc : Λ_rot.val *ᵥ (Λ_past.val *ᵥ w) = (Λ_rot.val * Λ_past.val) *ᵥ w :=
        Matrix.mulVec_mulVec w Λ_rot.val Λ_past.val
      change |((Λ_rot.val * Λ_past.val) *ᵥ w) 0| < ((Λ_rot.val * Λ_past.val) *ᵥ w) 3
      rw [←h_assoc]
      exact h_wedge_w
  · use 1
    refine ⟨?_, ?_, ?_⟩
    · simp [minkowskiMetricReal]
    · change (1 : Matrix (Fin 4) (Fin 4) ℝ).det = 1
      exact Matrix.det_one
    · intro w hw
      have h_not_mem : w ∉ K := fun h => hK_nonempty ⟨w, h⟩
      exact False.elim (h_not_mem hw)


end Geometry
