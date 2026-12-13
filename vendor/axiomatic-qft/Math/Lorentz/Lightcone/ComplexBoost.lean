import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Math.Lorentz.Minkowski
import Mathlib.Topology.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Math.Lorentz.Lightcone.Cone

namespace Geometry
open Set Matrix Complex
open Real

lemma forward_tube_has_no_real_points (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hn : n > 1) :
  coeReal n x ∉ forward_tube_n n := by
  intro h
  have hi : (0 : ℕ) + 1 < n := hn
  have h1 := h ⟨0, by linarith⟩ hi
  have h2 : (fun (j : Fin 4) =>
      -((coeReal n x ⟨0, by linarith⟩ - coeReal n x ⟨(0:ℕ) + 1, hi⟩) j).im) 0 = 0 := by
    simp [coeReal]
  have h3 : (fun (j : Fin 4) =>
      -((coeReal n x ⟨0, by linarith⟩ - coeReal n x ⟨(0:ℕ) + 1, hi⟩) j).im) 0 > 0 := h1.1
  rw [h2] at h3
  exact lt_irrefl 0 h3

lemma jost_hull_disjoint_cone (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ jost_points_n n) :
  Disjoint forward_light_cone (jost_convex_hull n x) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext v
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv_cone hv_jost
  have hv_not_zero : v ≠ 0 := by
    intro h_zero
    rw [h_zero] at hv_cone
    have h_v0 : (0 : Fin 4 → ℝ) 0 = 0 := rfl
    have h_v0_pos : (0 : Fin 4 → ℝ) 0 > 0 := hv_cone.1
    rw [h_v0] at h_v0_pos
    exact lt_irrefl 0 h_v0_pos
  have h1 : is_spacelike v := hx v hv_jost
  have h2 : minkowskiInner v v > 0 := hv_cone.2
  have h3 : minkowskiInner v v < 0 := h1
  linarith

lemma forward_light_cone_isOpen : IsOpen forward_light_cone := by
  have h1 : IsOpen { x : Fin 4 → ℝ | x 0 > 0 } := by
    have hc : Continuous (fun x : Fin 4 → ℝ => x 0) := continuous_apply 0
    exact isOpen_lt continuous_const hc
  have h2 : IsOpen { x : Fin 4 → ℝ | minkowskiInner x x > 0 } := by
    have hc : Continuous (fun x : Fin 4 → ℝ => minkowskiInner x x) := by
      have h_eq : (fun x : Fin 4 → ℝ => minkowskiInner x x) =
          (fun x => x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3) := by
        ext x
        rw [minkowskiInner_explicit]
      rw [h_eq]
      continuity
    exact isOpen_lt continuous_const hc
  exact IsOpen.inter h1 h2

lemma jost_separation (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ jost_points_n n) :
  ∃ f : (Fin 4 → ℝ) →L[ℝ] ℝ, ∃ s : ℝ,
    (∀ v ∈ forward_light_cone, f v < s) ∧
    (∀ w ∈ jost_convex_hull n x, s ≤ f w) := by
  apply geometric_hahn_banach_open forward_light_cone_convex forward_light_cone_isOpen
    (jost_convex_hull_convex n x) (jost_hull_disjoint_cone n x hx)

noncomputable def complex_boost_1 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    Complex.cos (θ:ℂ), Complex.I * Complex.sin (θ:ℂ), 0, 0;
    Complex.I * Complex.sin (θ:ℂ), Complex.cos (θ:ℂ), 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1
  ]

lemma complex_boost_1_is_lorentz (θ : ℝ) :
  (complex_boost_1 θ)ᵀ * minkowskiMetric * (complex_boost_1 θ) = minkowskiMetric := by
  have hi : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
  have h_cs : (Complex.cos (θ:ℂ))^2 + (Complex.sin (θ:ℂ))^2 = 1 := Complex.cos_sq_add_sin_sq (θ:ℂ)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [complex_boost_1,
      minkowskiMetric, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val_zero,
      cons_val', cons_val_fin_one, Fin.sum_univ_four, cons_val_one, transpose_apply, cons_val,
      zero_mul, add_zero, mul_one, mul_zero, mul_neg, zero_add, neg_mul]
    calc Complex.cos ↑θ * Complex.cos ↑θ +
            -(Complex.I * Complex.sin ↑θ * (Complex.I * Complex.sin ↑θ))
        = (Complex.cos ↑θ)^2 - Complex.I * Complex.I * (Complex.sin ↑θ)^2 := by ring
      _ = (Complex.cos ↑θ)^2 - (-1) * (Complex.sin ↑θ)^2 := by rw [hi]
      _ = (Complex.cos ↑θ)^2 + (Complex.sin ↑θ)^2 := by ring
      _ = 1 := h_cs
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]; ring
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]; ring
  · simp only [complex_boost_1,
      minkowskiMetric, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val_one,
      cons_val_zero, cons_val', cons_val_fin_one, Fin.sum_univ_four, transpose_apply, cons_val,
      zero_mul, add_zero, mul_one, mul_zero, mul_neg, zero_add, neg_mul]
    calc Complex.I * Complex.sin ↑θ * (Complex.I * Complex.sin ↑θ) +
            -(Complex.cos ↑θ * Complex.cos ↑θ)
        = Complex.I * Complex.I * (Complex.sin ↑θ)^2 - (Complex.cos ↑θ)^2 := by ring
      _ = (-1) * (Complex.sin ↑θ)^2 - (Complex.cos ↑θ)^2 := by rw [hi]
      _ = -((Complex.cos ↑θ)^2 + (Complex.sin ↑θ)^2) := by ring
      _ = -(1 : ℂ) := by rw [h_cs]
      _ = -1 := by ring
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_1, minkowskiMetric, Fin.sum_univ_four]

lemma minkowski_riesz (f : (Fin 4 → ℝ) →L[ℝ] ℝ) :
  ∃ u : Fin 4 → ℝ, ∀ v, f v = minkowskiInner u v := by
  let e (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then 1 else 0
  let u : Fin 4 → ℝ := fun i => if i = 0 then f (e 0) else - f (e i)
  use u
  intro v
  have hv : v = ∑ i : Fin 4, v i • e i := by
    ext j
    simp [e, Finset.sum_apply]
  have hfv : f v = ∑ i : Fin 4, v i * f (e i) := by
    calc f v
      _ = f (∑ i : Fin 4, v i • e i) := by nth_rw 1 [hv]
      _ = ∑ i : Fin 4, f (v i • e i) := map_sum f _ _
      _ = ∑ i : Fin 4, v i * f (e i) := by simp
  have hinner : minkowskiInner u v = ∑ i : Fin 4, v i * f (e i) := by
    have : minkowskiInner u v =
        f (e 0) * v 0 - (-f (e 1)) * v 1 - (-f (e 2)) * v 2 - (-f (e 3)) * v 3 := by
      simp [minkowskiInner_explicit, u, e]
    rw [this]
    repeat rw [Fin.sum_univ_four]
    ring
  rw [hfv, hinner]

lemma separating_vector_is_timelike (u : Fin 4 → ℝ) (s : ℝ)
  (h_cone : ∀ v ∈ forward_light_cone, minkowskiInner u v < s) :
  ¬ is_spacelike u := by
  intro hu
  have h_le_zero : ∀ v ∈ forward_light_cone, minkowskiInner u v ≤ 0 := by
    intro v hv
    by_contra h_pos
    push Not at h_pos
    let a := |s| / minkowskiInner u v + 1
    have h1 : |s| / minkowskiInner u v ≥ 0 := div_nonneg (abs_nonneg s) (le_of_lt h_pos)
    have ha : a > 0 := by linarith
    let va : Fin 4 → ℝ := a • v
    have hva0 : va 0 = a * v 0 := rfl
    have h_in : va ∈ forward_light_cone := by
      constructor
      · rw [hva0]; have hv0 : v 0 > 0 := hv.1; positivity
      · have h_pos2 : minkowskiInner v v > 0 := hv.2
        have h_inner_va : minkowskiInner va va = a^2 * minkowskiInner v v := by
          simp [minkowskiInner_explicit, va]
          ring
        rw [h_inner_va]
        positivity
    have h_lt := h_cone va h_in
    have h_eval : minkowskiInner u va = a * minkowskiInner u v := by
      simp [minkowskiInner_explicit, va]
      ring
    rw [h_eval] at h_lt
    have h_calc : a * minkowskiInner u v = |s| + minkowskiInner u v := by
      calc a * minkowskiInner u v
        _ = (|s| / minkowskiInner u v + 1) * minkowskiInner u v := rfl
        _ = (|s| / minkowskiInner u v) * minkowskiInner u v + minkowskiInner u v := by ring
        _ = |s| + minkowskiInner u v := by rw [div_mul_cancel₀ _ (ne_of_gt h_pos)]
    rw [h_calc] at h_lt
    have h_abs : s ≤ |s| := le_abs_self s
    linarith
  have h_space : minkowskiInner u u < 0 := hu
  let R2 := (u 1)^2 + (u 2)^2 + (u 3)^2
  have h_u_inner : minkowskiInner u u = (u 0)^2 - R2 := by
    simp [minkowskiInner_explicit, R2]
    ring
  have h_R2 : R2 = (u 1)^2 + (u 2)^2 + (u 3)^2 := rfl
  rw [h_u_inner] at h_space
  have h_R2_pos : R2 > (u 0)^2 := by linarith
  have h_R2_nonneg : R2 ≥ 0 := by linarith [sq_nonneg (u 0)]
  let R := Real.sqrt R2
  have h_R : R^2 = R2 := Real.sq_sqrt h_R2_nonneg
  have h_u0_R : (u 0)^2 < R^2 := by linarith
  have h_R_pos : R > 0 := by
    by_contra h_neg
    push Not at h_neg
    have h_R_zero : R = 0 := le_antisymm h_neg (Real.sqrt_nonneg R2)
    rw [h_R_zero] at h_u0_R
    have h_sq : (u 0)^2 ≥ 0 := sq_nonneg (u 0)
    linarith
  have h_R2_pos_strict : R2 > 0 := by rw [←h_R]; exact pow_pos h_R_pos 2
  by_cases h_u0 : u 0 < 0
  · let c := - u 0
    have hc : c > 0 := neg_pos.mpr h_u0
    have hcR : c^2 < R^2 := by
      calc c^2 = (-u 0)^2 := by ring
        _ = (u 0)^2 := by ring
        _ < R^2 := h_u0_R
    have hcR_lin : c < R := by nlinarith [Real.sqrt_nonneg R2]
    let v0 := (R + R^2 / c) / 2
    have h_v0_pos : v0 > 0 := by
      have h1 : R^2 > 0 := by positivity
      have h2 : R^2 / c > 0 := div_pos h1 hc
      exact add_pos h_R_pos h2 |> (fun h => div_pos h (by norm_num))
    have h_v0_gt_R : v0 > R := by
      have h1 : R * c < R^2 := by
        calc R * c < R * R := mul_lt_mul_of_pos_left hcR_lin h_R_pos
          _ = R^2 := by ring
      have h2 : R < R^2 / c := (lt_div_iff₀ hc).mpr h1
      calc v0 = (R + R^2 / c) / 2 := rfl
        _ > (R + R) / 2 := by linarith
        _ = R := by ring
    let v : Fin 4 → ℝ := fun i => if i = 0 then v0 else - u i
    have h_v0 : v 0 = v0 := rfl
    have h_v_cone : v ∈ forward_light_cone := by
      constructor
      · exact h_v0_pos
      · have h_inner_vv : minkowskiInner v v = v0^2 - R2 := by
          have : minkowskiInner v v = v0 * v0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3 := by
            simp [minkowskiInner_explicit, v]
          rw [this]
          calc v0 * v0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3
            _ = v0^2 - ((u 1)^2 + (u 2)^2 + (u 3)^2) := by ring
            _ = v0^2 - R2 := by rw [h_R2]
        rw [h_inner_vv]
        have hv0R : v0^2 > R^2 := by
          have hv0pos : v0 > 0 := h_v0_pos
          nlinarith
        linarith
    have h_uv_pos : minkowskiInner u v > 0 := by
      have h_inner : minkowskiInner u v = u 0 * v0 + R2 := by
        have : minkowskiInner u v = u 0 * v0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 := by
          simp [minkowskiInner_explicit, v]
        rw [this]
        calc u 0 * v0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3
          _ = u 0 * v0 + ((u 1)^2 + (u 2)^2 + (u 3)^2) := by ring
          _ = u 0 * v0 + R2 := by rw [h_R2]
      rw [h_inner]
      have h2 : u 0 * v0 = - (c * v0) := by
        have h_c : c = - u 0 := rfl
        linarith
      rw [h2]
      have h4 : c * v0 = (c * R + R^2) / 2 := by
        calc c * v0 = c * ((R + R^2 / c) / 2) := rfl
          _ = (c * R + c * (R^2 / c)) / 2 := by ring
          _ = (c * R + R^2) / 2 := by rw [mul_div_cancel₀ _ (ne_of_gt hc)]
      have h5 : - (c * v0) + R2 = R2 - c * v0 := by ring
      rw [h5, h4, ←h_R]
      have hcR2 : c * R < R^2 := by
        calc c * R < R * R := mul_lt_mul_of_pos_right hcR_lin h_R_pos
          _ = R^2 := by ring
      linarith
    have h_le := h_le_zero v h_v_cone
    linarith
  · push Not at h_u0
    let v0 := R + 1
    have h_v0_gt_R : v0 > R := by linarith
    let v : Fin 4 → ℝ := fun i => if i = 0 then v0 else - u i
    have h_v0 : v 0 = v0 := rfl
    have h_v_cone : v ∈ forward_light_cone := by
      constructor
      · linarith
      · have h_inner_vv : minkowskiInner v v = v0^2 - R2 := by
          have : minkowskiInner v v = v0 * v0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3 := by
            simp [minkowskiInner_explicit, v]
          rw [this]
          calc v0 * v0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3
            _ = v0^2 - ((u 1)^2 + (u 2)^2 + (u 3)^2) := by ring
            _ = v0^2 - R2 := by rw [h_R2]
        rw [h_inner_vv]
        have hv0R : v0^2 > R^2 := by
          have hv0pos : v0 > 0 := by linarith
          nlinarith
        linarith
    have h_uv_pos : minkowskiInner u v > 0 := by
      have h_inner : minkowskiInner u v = u 0 * v0 + R2 := by
        have : minkowskiInner u v = u 0 * v0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 := by
          simp [minkowskiInner_explicit, v]
        rw [this]
        calc u 0 * v0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3
          _ = u 0 * v0 + ((u 1)^2 + (u 2)^2 + (u 3)^2) := by ring
          _ = u 0 * v0 + R2 := by rw [h_R2]
      rw [h_inner]
      have hv0pos : v0 > 0 := by linarith
      have hu0pos : u 0 ≥ 0 := h_u0
      have : u 0 * v0 ≥ 0 := mul_nonneg hu0pos (by linarith)
      linarith
    have h_le := h_le_zero v h_v_cone
    linarith

noncomputable def spatial_reflection (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3)
  let v : Fin 4 → ℝ :=
    fun i ↦ if i = 1 then u 1 else if i = 2 then u 2 else if i = 3 then u 3 - r else 0
  let v2_norm := v 1 * v 1 + v 2 * v 2 + v 3 * v 3
  if v2_norm = 0 then 1 else 1 - (2 / v2_norm) • Matrix.vecMulVec v v

lemma spatial_reflection_is_lorentz (u : Fin 4 → ℝ) :
  (spatial_reflection u)ᵀ * minkowskiMetricReal * (spatial_reflection u) = minkowskiMetricReal := by
  dsimp [spatial_reflection]
  split_ifs with h_v2
  · simp
  · let r := Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3)
    let v : Fin 4 → ℝ :=
      fun i ↦ if i = 1 then u 1 else if i = 2 then u 2 else if i = 3 then u 3 - r else 0
    let v2_norm := v 1 * v 1 + v 2 * v 2 + v 3 * v 3
    let M := Matrix.vecMulVec v v
    let c := 2 / v2_norm
    change (1 - c • M)ᵀ * minkowskiMetricReal * (1 - c • M) = minkowskiMetricReal
    have h_M_trans : Mᵀ = M := by
      ext i j; dsimp [M, Matrix.vecMulVec, transpose_apply]; ring
    have h_eta_M : minkowskiMetricReal * M = -M := by
      ext i j; dsimp [M, Matrix.vecMulVec, Matrix.mul_apply, minkowskiMetricReal, v]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
    have h_M_eta : M * minkowskiMetricReal = -M := by
      ext i j; dsimp [M, Matrix.vecMulVec, Matrix.mul_apply, minkowskiMetricReal, v]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
    have h_M_sq : M * M = v2_norm • M := by
      ext i j; dsimp [M, Matrix.vecMulVec, Matrix.mul_apply, v2_norm, v, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
      all_goals ring
    rw [transpose_sub, transpose_one, transpose_smul, h_M_trans]
    rw [sub_mul, mul_sub, one_mul, mul_one]
    rw [Matrix.smul_mul, h_M_eta, smul_neg, sub_neg_eq_add]
    rw [Matrix.mul_smul, Matrix.add_mul, h_eta_M, Matrix.smul_mul, h_M_sq]
    ext i j
    dsimp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.neg_apply]
    have hc : c = 2 / v2_norm := rfl
    calc minkowskiMetricReal i j + c * M i j - c * (-M i j + c * (v2_norm * M i j))
      _ = minkowskiMetricReal i j + (2 * c - c * c * v2_norm) * M i j := by ring
      _ = minkowskiMetricReal i j + (2 * c - 2 * c) * M i j := by
        congr 2
        congr 1
        calc c * c * v2_norm
          _ = c * (c * v2_norm) := by ring
          _ = c * (2 / v2_norm * v2_norm) := by rw [hc]
          _ = c * 2 := by rw [div_mul_cancel₀ 2 (by exact h_v2)]
          _ = 2 * c := by ring
      _ = minkowskiMetricReal i j := by ring

noncomputable def boost_z (γ β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then γ
    else if i = 0 ∧ j = 3 then - γ * β
    else if i = 3 ∧ j = 0 then - γ * β
    else if i = 3 ∧ j = 3 then γ
    else if i = j then 1
    else 0

lemma boost_z_is_lorentz (γ β : ℝ) (h : γ ^ 2 - (γ * β) ^ 2 = 1) :
  (boost_z γ β)ᵀ * minkowskiMetricReal * (boost_z γ β) = minkowskiMetricReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      boost_z, minkowskiMetricReal]
  all_goals nlinarith

lemma spatial_reflection_mulVec (u : Fin 4 → ℝ) :
  (spatial_reflection u) *ᵥ u =
    fun (i:Fin 4) ↦ if i = 0 then u 0
    else if i = 3 then Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3) else 0 := by
  dsimp [spatial_reflection]
  split_ifs with h_v2_eq
  · let r := Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3)
    have hu1 : u 1 = 0 := by nlinarith
    have hu2 : u 2 = 0 := by nlinarith
    have hu3 : u 3 = r := by nlinarith
    ext i
    dsimp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp_rw [Fin.sum_univ_four]
    fin_cases i
    · simp
    · rw [hu1]; simp
    · rw [hu2]; simp
    · simpa using hu3
  · let r := Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3)
    let v : Fin 4 → ℝ :=
      fun i ↦ if i = 1 then u 1 else if i = 2 then u 2 else if i = 3 then u 3 - r else 0
    let v2_norm := v 1 * v 1 + v 2 * v 2 + v 3 * v 3
    let c := 2 / v2_norm
    let M := Matrix.vecMulVec v v
    have hM_u : M *ᵥ u = (v 1 * u 1 + v 2 * u 2 + v 3 * u 3) • v := by
      ext i
      dsimp [M, Matrix.vecMulVec, Matrix.mulVec, dotProduct, v]
      simp_rw [Fin.sum_univ_four]
      fin_cases i <;> simp (config := {decide := true})
      all_goals ring
    have h_v_dot_u : v 1 * u 1 + v 2 * u 2 + v 3 * u 3 = v2_norm / 2 := by
      dsimp [v, v2_norm]
      have h_nonneg : 0 ≤ u 1 * u 1 + u 2 * u 2 + u 3 * u 3 := by
        calc 0 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by positivity
             _ = u 1 * u 1 + u 2 * u 2 + u 3 * u 3 := by ring
      have hr2 : r ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
        rw [Real.sq_sqrt h_nonneg]
        ring
      linarith [hr2]
    have hc_v_dot_u : c * (v 1 * u 1 + v 2 * u 2 + v 3 * u 3) = 1 := by
      rw [h_v_dot_u]
      dsimp [c]
      have hv2_ne_zero : v2_norm ≠ 0 := h_v2_eq
      calc 2 / v2_norm * (v2_norm / 2) = (2 / 2) * (v2_norm / v2_norm) := by ring
        _ = 1 * 1 := by rw [div_self (by norm_num), div_self hv2_ne_zero]
        _ = 1 := by ring
    change (1 - c • M) *ᵥ u = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hM_u]
    ext i
    dsimp [Matrix.sub_apply, Pi.smul_apply, Pi.sub_apply]
    rw [← mul_assoc, hc_v_dot_u, one_mul]
    dsimp [v, r]
    fin_cases i <;> simp (config := {decide := true})

lemma lorentz_align_timelike (u : Fin 4 → ℝ) (hu : minkowskiInner u u > 0) :
  ∃ Λ : RealLorentzGroup, ∀ i ≠ 0, (Λ • u) i = 0 := by
  let r2 := u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2
  let r := Real.sqrt r2
  have hr2_nonneg : 0 ≤ r2 := by
    dsimp [r2]; positivity
  have hu0_sq : u 0 ^ 2 > r2 := by
    have h_inner : minkowskiInner u u = u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3 :=
      minkowskiInner_explicit u u
    rw [h_inner] at hu
    dsimp [r2]
    calc u 0 ^ 2 = u 0 * u 0 := by ring
      _ > u 1 * u 1 + u 2 * u 2 + u 3 * u 3 := by linarith
      _ = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by ring
  have hu0_ne_zero : u 0 ≠ 0 := by
    intro h
    rw [h] at hu0_sq
    linarith
  let β := r / u 0
  have hβ_sq : β ^ 2 < 1 := by
    dsimp [β]
    rw [div_pow]
    have h_r_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_nonneg
    rw [h_r_sq]
    exact (div_lt_one (sq_pos_of_ne_zero hu0_ne_zero)).mpr hu0_sq
  let γ := 1 / Real.sqrt (1 - β^2)
  have hγ_β : γ ^ 2 - (γ * β) ^ 2 = 1 := by
    dsimp [γ]
    have h_sub_pos : 1 - β^2 > 0 := sub_pos.mpr hβ_sq
    have h_sqrt : (Real.sqrt (1 - β^2)) ^ 2 = 1 - β^2 := Real.sq_sqrt (by linarith)
    calc
      (1 / Real.sqrt (1 - β^2)) ^ 2 - (1 / Real.sqrt (1 - β^2) * β) ^ 2
        = 1 / (Real.sqrt (1 - β^2)) ^ 2 - β^2 / (Real.sqrt (1 - β^2)) ^ 2 := by ring
      _ = 1 / (1 - β^2) - β^2 / (1 - β^2) := by rw [h_sqrt]
      _ = (1 - β^2) / (1 - β^2) := by ring
      _ = 1 := div_self (ne_of_gt h_sub_pos)
  let Λ_mat := boost_z γ β * spatial_reflection u
  have hΛ_lorentz : Λ_matᵀ * minkowskiMetricReal * Λ_mat = minkowskiMetricReal := by
    dsimp [Λ_mat]
    rw [Matrix.transpose_mul]
    have h_assoc : (spatial_reflection u)ᵀ * (boost_z γ β)ᵀ * minkowskiMetricReal *
        (boost_z γ β * spatial_reflection u) =
        (spatial_reflection u)ᵀ * ((boost_z γ β)ᵀ * minkowskiMetricReal * boost_z γ β) *
        spatial_reflection u := by
      simp only [Matrix.mul_assoc]
    rw [h_assoc, boost_z_is_lorentz γ β hγ_β, spatial_reflection_is_lorentz u]
  have h_det_eta : minkowskiMetricReal.det = -1 := by
    have h1 : minkowskiMetricReal =
        Matrix.diagonal (fun (i:Fin 4) => if i = 0 then (1:ℝ) else -1) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h1, Matrix.det_diagonal, Fin.prod_univ_four]
    simp
  have h_det_eq : Λ_mat.det ^ 2 * minkowskiMetricReal.det = minkowskiMetricReal.det := by
    have h1 := congr_arg Matrix.det hΛ_lorentz
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    calc Λ_mat.det ^ 2 * minkowskiMetricReal.det
      _ = Λ_mat.det * minkowskiMetricReal.det * Λ_mat.det := by ring
      _ = minkowskiMetricReal.det := h1
  have h_det_sq : Λ_mat.det ^ 2 = 1 := by
    rw [h_det_eta] at h_det_eq
    linarith
  have h_det_ne_zero : Λ_mat.det ≠ 0 := by
    intro h
    rw [h] at h_det_sq
    linarith
  have h_det : IsUnit Λ_mat.det := isUnit_iff_ne_zero.mpr h_det_ne_zero
  let Λ_GL : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Λ_mat h_det_ne_zero
  have h_mem : Λ_GL.valᵀ * minkowskiMetricReal * Λ_GL.val = minkowskiMetricReal := hΛ_lorentz
  use ⟨Λ_GL, h_mem⟩
  intro i hi
  have h_action : Λ_mat *ᵥ u = fun (j:Fin 4) ↦
      if j = 0 then γ * u 0 - γ * β * r
      else if j = 3 then -(γ * β * u 0) + γ * r else 0 := by
    dsimp [Λ_mat]
    rw [← Matrix.mulVec_mulVec, spatial_reflection_mulVec u]
    ext j
    dsimp [boost_z, Matrix.mulVec, dotProduct]
    simp_rw [Fin.sum_univ_four]
    fin_cases j
    · have hr_eq : Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3) = r := by
        dsimp [r, r2]; congr 1; ring
      simp (config := { decide := true }) [hr_eq]
      ring
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · have hr_eq : Real.sqrt (u 1 * u 1 + u 2 * u 2 + u 3 * u 3) = r := by
        dsimp [r, r2]; congr 1; ring
      simp (config := { decide := true }) [hr_eq]
  have h_goal : (Λ_mat *ᵥ u) i = 0 := by
    rw [h_action]
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · dsimp [β]
      have hβ_u0 : (r / u 0) * u 0 = r := div_mul_cancel₀ r hu0_ne_zero
      calc -(γ * (r / u 0) * u 0) + γ * r
        _ = -(γ * ((r / u 0) * u 0)) + γ * r := by ring
        _ = -(γ * r) + γ * r := by rw [hβ_u0]
        _ = 0 := by ring
  exact h_goal

lemma separating_hyperplane_pos (f : (Fin 4 → ℝ) →L[ℝ] ℝ) (s : ℝ)
  (h_cone : ∀ v ∈ forward_light_cone, f v < s) : s ≥ 0 := by
  by_contra h_neg
  push Not at h_neg
  let v1 : Fin 4 → ℝ := fun i => if i = 0 then (1:ℝ) else 0
  have hv1 : (1 : ℝ) > 0 := by positivity
  by_cases hf : f v1 ≥ 0
  · have h_in : v1 ∈ forward_light_cone := by
      constructor
      · exact hv1
      · simp [minkowskiInner_explicit, v1]
    have h_lt := h_cone v1 h_in
    linarith
  · push Not at hf
    let a := s / (2 * f v1)
    have ha : a > 0 := div_pos_of_neg_of_neg h_neg (mul_neg_of_pos_of_neg (by positivity) hf)
    let va : Fin 4 → ℝ := a • v1
    have hva0 : va 0 = a := by
      calc va 0
        _ = (a • v1) 0 := rfl
        _ = a * v1 0 := rfl
        _ = a * 1 := by simp [v1]
        _ = a := by ring
    have h_in : va ∈ forward_light_cone := by
      constructor
      · rw [hva0]; exact ha
      · have : minkowskiInner va va = a * a := by
          simp [minkowskiInner_explicit, va, v1]
        rw [this]
        positivity
    have h_lt := h_cone va h_in
    have h_eval : f va = a * f v1 := by
      have h1 : f va = f (a • v1) := rfl
      rw [h1, ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [h_eval] at h_lt
    have h_calc : a * f v1 = s / 2 := by
      calc a * f v1
        _ = (s / (2 * f v1)) * f v1 := rfl
        _ = (s / 2) / f v1 * f v1 := by ring
        _ = s / 2 := div_mul_cancel₀ (s / 2) (ne_of_lt hf)
    rw [h_calc] at h_lt
    linarith

open Complex

noncomputable def complex_boost_z (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    Real.cos θ, 0, 0, -I * Real.sin θ;
    0, 1, 0, 0;
    0, 0, 1, 0;
    -I * Real.sin θ, 0, 0, Real.cos θ
  ]

lemma complex_boost_z_det (θ : ℝ) : (complex_boost_z θ).det = 1 := by
  have h_det : (complex_boost_z θ).det =
      Complex.cos (θ:ℂ) * Complex.cos (θ:ℂ) +
        (-1) ^ 3 * (I * Complex.sin (θ:ℂ)) *
          (![0, 0, 1, 0] (Fin.succAbove 3 2) * (I * Complex.sin (θ:ℂ))) := by
    dsimp [complex_boost_z]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  rw [h_det]
  have h1 : ![0, 0, (1 : ℂ), 0] (Fin.succAbove 3 2) = 1 := rfl
  rw [h1]
  have h_eq : Complex.cos (θ:ℂ) * Complex.cos (θ:ℂ) +
      (-1) ^ 3 * (I * Complex.sin (θ:ℂ)) * (1 * (I * Complex.sin (θ:ℂ))) =
      Complex.cos (θ:ℂ) ^ 2 + Complex.sin (θ:ℂ) ^ 2 := by
    calc Complex.cos (θ:ℂ) * Complex.cos (θ:ℂ) +
            (-1) ^ 3 * (I * Complex.sin (θ:ℂ)) * (1 * (I * Complex.sin (θ:ℂ)))
      _ = Complex.cos (θ:ℂ) ^ 2 - (I * Complex.sin (θ:ℂ)) ^ 2 := by ring
      _ = Complex.cos (θ:ℂ) ^ 2 - (I ^ 2 * Complex.sin (θ:ℂ) ^ 2) := by ring
      _ = Complex.cos (θ:ℂ) ^ 2 - (-1 * Complex.sin (θ:ℂ) ^ 2) := by rw [I_sq]
      _ = Complex.cos (θ:ℂ) ^ 2 + Complex.sin (θ:ℂ) ^ 2 := by ring
  rw [h_eq]
  exact Complex.cos_sq_add_sin_sq (θ:ℂ)

lemma complex_boost_z_is_lorentz (θ : ℝ) :
  (complex_boost_z θ)ᵀ * minkowskiMetric * (complex_boost_z θ) = minkowskiMetric := by
  have hi : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
  have h_cs : (Complex.cos (θ:ℂ))^2 + (Complex.sin (θ:ℂ))^2 = 1 := Complex.cos_sq_add_sin_sq (θ:ℂ)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [complex_boost_z, ofReal_cos, ofReal_sin, neg_mul,
      minkowskiMetric, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply,
      cons_val_zero, cons_val', cons_val_fin_one, Fin.sum_univ_four, cons_val_one, transpose_apply,
      zero_mul, add_zero, cons_val, mul_one, mul_zero, neg_zero, mul_neg, neg_neg, zero_add]
    calc Complex.cos ↑θ * Complex.cos ↑θ +
            -(Complex.I * Complex.sin ↑θ * (Complex.I * Complex.sin ↑θ))
        = (Complex.cos ↑θ)^2 - Complex.I * Complex.I * (Complex.sin ↑θ)^2 := by ring
      _ = (Complex.cos ↑θ)^2 - (-1) * (Complex.sin ↑θ)^2 := by rw [hi]
      _ = (Complex.cos ↑θ)^2 + (Complex.sin ↑θ)^2 := by ring
      _ = 1 := h_cs
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]; ring
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]; ring
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp [Matrix.mul_apply, complex_boost_z, minkowskiMetric, Fin.sum_univ_four]
  · simp only [complex_boost_z, ofReal_cos, ofReal_sin, neg_mul,
      minkowskiMetric, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply,
      cons_val, cons_val', cons_val_fin_one, Fin.sum_univ_four, cons_val_zero, cons_val_one,
      transpose_apply, zero_mul, add_zero, mul_one, mul_zero, mul_neg, neg_neg, neg_zero, zero_add]
    calc Complex.I * Complex.sin ↑θ * (Complex.I * Complex.sin ↑θ) +
            -(Complex.cos ↑θ * Complex.cos ↑θ)
        = Complex.I * Complex.I * (Complex.sin ↑θ)^2 - (Complex.cos ↑θ)^2 := by ring
      _ = (-1) * (Complex.sin ↑θ)^2 - (Complex.cos ↑θ)^2 := by rw [hi]
      _ = -((Complex.cos ↑θ)^2 + (Complex.sin ↑θ)^2) := by ring
      _ = -(1 : ℂ) := by rw [h_cs]
      _ = -1 := by ring

lemma complex_boost_z_action (θ : ℝ) (w : Fin 4 → ℝ) :
  (fun k => -((complex_boost_z θ).mulVec (fun i => (w i : ℂ)) k).im) =
  fun k => if k = 0 then (Real.sin θ) * w 3 else if k = 3 then (Real.sin θ) * w 0 else 0 := by
  ext k
  fin_cases k
  · simp only [mulVec, dotProduct, complex_boost_z, ofReal_cos, ofReal_sin, neg_mul,
      Fin.zero_eta, Fin.isValue,
      of_apply, cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_four, cons_val_one,
      zero_mul, add_zero, cons_val,
      add_im, mul_im, ofReal_im, mul_zero, cos_ofReal_im, ofReal_re, neg_im, mul_re, I_re,
      I_im, sin_ofReal_im, sub_self,
      one_mul, zero_add, neg_neg, ↓reduceIte, mul_eq_mul_right_iff]
    left
    have h : Complex.sin ↑θ = ↑(Real.sin θ) := by rw [← ofReal_sin]
    rw [h]
    rfl
  · simp [mulVec, dotProduct, complex_boost_z, Fin.sum_univ_four]
  · simp [mulVec, dotProduct, complex_boost_z, Fin.sum_univ_four]
  · simp only [mulVec, dotProduct, complex_boost_z, ofReal_cos, ofReal_sin, neg_mul,
      Fin.reduceFinMk, of_apply,
      Fin.isValue, cons_val', cons_val_fin_one, cons_val, cons_val_one, Fin.sum_univ_four,
      cons_val_zero, zero_mul,
      add_zero, add_im, neg_im, mul_im, mul_re, I_re, I_im, sin_ofReal_im, mul_zero, sub_self,
      ofReal_im, one_mul,
      zero_add, ofReal_re, cos_ofReal_im, neg_neg, Fin.reduceEq, ↓reduceIte,
      mul_eq_mul_right_iff]
    left
    have h : Complex.sin ↑θ = ↑(Real.sin θ) := by rw [← ofReal_sin]
    rw [h]
    rfl

lemma complex_boost_z_maps_to_cone (θ : ℝ) (hθ_sin : Real.sin θ > 0) (w : Fin 4 → ℝ)
  (_h_spacelike : minkowskiInner w w < 0) (h_z : w 3 > |w 0|) :
  (fun k => -((complex_boost_z θ).mulVec (fun i => (w i : ℂ)) k).im) ∈ forward_light_cone := by
  have hy_eq : (fun k => -((complex_boost_z θ).mulVec (fun i => (w i : ℂ)) k).im) =
      fun k => if k = 0 then (Real.sin θ) * w 3 else if k = 3 then (Real.sin θ) * w 0 else 0 :=
    complex_boost_z_action θ w
  have hy_k (k : Fin 4) : -((complex_boost_z θ).mulVec (fun i => (w i : ℂ)) k).im =
      if k = 0 then (Real.sin θ) * w 3 else if k = 3 then (Real.sin θ) * w 0 else 0 :=
    congr_fun hy_eq k
  rw [forward_light_cone]
  simp only [Set.mem_ofPred_eq]
  have h_y0 : (if (0 : Fin 4) = 0 then Real.sin θ * w 3
      else if (0 : Fin 4) = 3 then Real.sin θ * w 0 else 0) = Real.sin θ * w 3 := by rfl
  have h_y1 : (if (1 : Fin 4) = 0 then Real.sin θ * w 3
      else if (1 : Fin 4) = 3 then Real.sin θ * w 0 else 0) = 0 := by rfl
  have h_y2 : (if (2 : Fin 4) = 0 then Real.sin θ * w 3
      else if (2 : Fin 4) = 3 then Real.sin θ * w 0 else 0) = 0 := by rfl
  have h_y3 : (if (3 : Fin 4) = 0 then Real.sin θ * w 3
      else if (3 : Fin 4) = 3 then Real.sin θ * w 0 else 0) = Real.sin θ * w 0 := by rfl
  constructor
  · simp only [hy_k]
    change (if (0 : Fin 4) = 0 then Real.sin θ * w 3
      else if (0 : Fin 4) = 3 then Real.sin θ * w 0 else 0) > 0
    rw [h_y0]
    have hw3 : w 3 > 0 := by
      calc
        w 3 > |w 0| := h_z
        _ ≥ 0 := abs_nonneg (w 0)
    positivity
  · simp only [hy_k]
    rw [minkowskiInner_explicit]
    rw [h_y0, h_y1, h_y2, h_y3]
    have : (Real.sin θ * w 3) * (Real.sin θ * w 3) - 0 * 0 - 0 * 0 -
        (Real.sin θ * w 0) * (Real.sin θ * w 0) =
        (Real.sin θ)^2 * ((w 3)^2 - (w 0)^2) := by ring
    rw [this]
    have hs : (Real.sin θ)^2 > 0 := sq_pos_of_pos hθ_sin
    have hw : (w 3)^2 > (w 0)^2 := by
      have h1 : w 3 > |w 0| := h_z
      have h2 : |w 0| ≥ 0 := abs_nonneg (w 0)
      have h3 : |w 0|^2 = (w 0)^2 := sq_abs (w 0)
      nlinarith
    positivity

lemma complex_boost_maps_to_tube (n : ℕ) (x : Fin n → Fin 4 → ℝ) (_hn : n > 1)
  (hx : x ∈ jost_points_n n)
  (u : Fin 4 → ℝ) (hu : ¬ is_spacelike u)
  (h_hull : ∀ w ∈ jost_convex_hull n x, minkowskiInner u w ≥ 0) :
  coeReal n x ∈ extended_tube_n n := by
  have hK_compact : IsCompact (jost_convex_hull n x) := jost_convex_hull_compact n x
  have hK_convex : Convex ℝ (jost_convex_hull n x) := convex_convexHull ℝ _
  have hK_space : ∀ w ∈ jost_convex_hull n x, is_spacelike w := hx
  obtain ⟨Λ_R, hΛ_lorentz, hΛ_det, hΛ_w⟩ :=
    bhw_geometric_lemma _ hK_compact hK_convex hK_space u hu h_hull
  have h_theta : Real.sin (Real.pi / 2) > 0 := by norm_num
  let lift_matrix (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => (A i j : ℂ)
  have h_lift_mul : ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ),
      lift_matrix (A * B) = lift_matrix A * lift_matrix B := by
    intro A B; ext i j
    simp [lift_matrix, Matrix.mul_apply, Fin.sum_univ_four]
  have h_lift_transpose : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ), (lift_matrix A)ᵀ = lift_matrix Aᵀ := by
    intro A; rfl
  have h_lift_det : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ), (lift_matrix A).det = (A.det : ℂ) := by
    intro A
    have h : lift_matrix A = (algebraMap ℝ ℂ).mapMatrix A := rfl
    rw [h]
    exact (RingHom.map_det (algebraMap ℝ ℂ) A).symm
  have real_lorentz_preserves_inner (Λ_val : Matrix (Fin 4) (Fin 4) ℝ)
      (hΛ : Λ_valᵀ * minkowskiMetricReal * Λ_val = minkowskiMetricReal) (v : Fin 4 → ℝ) :
    minkowskiInner (Λ_val *ᵥ v) (Λ_val *ᵥ v) = minkowskiInner v v := by
    dsimp [minkowskiInner]
    have h1 : dotProduct (Λ_val *ᵥ v) (minkowskiMetricReal *ᵥ (Λ_val *ᵥ v)) =
        dotProduct v (Λ_valᵀ *ᵥ (minkowskiMetricReal *ᵥ (Λ_val *ᵥ v))) := by
      dsimp [dotProduct, Matrix.mulVec]
      simp [Fin.sum_univ_four]
      ring
    rw [h1]
    have h2 : Λ_valᵀ *ᵥ (minkowskiMetricReal *ᵥ (Λ_val *ᵥ v)) =
        (Λ_valᵀ * minkowskiMetricReal * Λ_val) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h2, hΛ]
  have h_minkowskiMetric_sq : minkowskiMetric * minkowskiMetric = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]
  have complex_lorentz_inv (A : Matrix (Fin 4) (Fin 4) ℂ)
      (hA : Aᵀ * minkowskiMetric * A = minkowskiMetric) :
      A * (minkowskiMetric * Aᵀ * minkowskiMetric) = 1 ∧
      (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
    have h_left : (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
      have h1 : (minkowskiMetric * Aᵀ * minkowskiMetric) * A =
          minkowskiMetric * (Aᵀ * minkowskiMetric * A) := by
        simp [Matrix.mul_assoc]
      rw [h1, hA, h_minkowskiMetric_sq]
    have h_right : A * (minkowskiMetric * Aᵀ * minkowskiMetric) = 1 := mul_eq_one_comm.mpr h_left
    exact ⟨h_right, h_left⟩
  have h_exists_Λ : ∃ (Λ : SpecialSpecialComplexLorentzGroup),
    ∃ (z : Fin n → Fin 4 → ℂ), z ∈ forward_tube_n n ∧ Λ • z = coeReal n x := by
    let Λ_C_val := lift_matrix Λ_R.val
    have h_Λ_C_lorentz : Λ_C_valᵀ * minkowskiMetric * Λ_C_val = minkowskiMetric := by
      have h1 : lift_matrix minkowskiMetricReal = minkowskiMetric := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lift_matrix, minkowskiMetricReal, minkowskiMetric]
      have h2 := congrArg lift_matrix hΛ_lorentz
      rw [h_lift_mul, h_lift_mul, ← h_lift_transpose, h1] at h2
      exact h2
    let Λ_C_GL : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
      { val := Λ_C_val,
        inv := minkowskiMetric * Λ_C_valᵀ * minkowskiMetric,
        val_inv := (complex_lorentz_inv _ h_Λ_C_lorentz).1,
        inv_val := (complex_lorentz_inv _ h_Λ_C_lorentz).2 }
    have h_Λ_C_det : Λ_C_GL.val.det = 1 := by
      change (lift_matrix Λ_R.val).det = 1
      rw [h_lift_det]
      rw [hΛ_det]
      simp
    let Λ_C : SpecialSpecialComplexLorentzGroup := ⟨Λ_C_GL, h_Λ_C_lorentz, h_Λ_C_det⟩
    let B_val := complex_boost_z (Real.pi / 2)
    have h_B_lorentz : B_valᵀ * minkowskiMetric * B_val = minkowskiMetric :=
      complex_boost_z_is_lorentz _
    let B_GL : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
      { val := B_val,
        inv := minkowskiMetric * B_valᵀ * minkowskiMetric,
        val_inv := (complex_lorentz_inv _ h_B_lorentz).1,
        inv_val := (complex_lorentz_inv _ h_B_lorentz).2 }
    have h_B_det : B_GL.val.det = 1 := complex_boost_z_det _
    let B_C : SpecialSpecialComplexLorentzGroup := ⟨B_GL, h_B_lorentz, h_B_det⟩
    let Λ := Λ_C⁻¹ * B_C⁻¹
    let z := fun i j => Matrix.mulVec B_val (Matrix.mulVec Λ_C_val (fun k => (x i k : ℂ))) j
    use Λ
    use z
    constructor
    · dsimp [forward_tube_n]
      intro i hi
      let w : Fin 4 → ℝ := fun k => (Λ_R.val *ᵥ fun j => (x i j - x ⟨i.val + 1, hi⟩ j)) k
      have hw_hull : (fun k => x i k - x ⟨i.val + 1, hi⟩ k) ∈ jost_convex_hull n x := by
        apply subset_convexHull
        simp only [jost_differences_n, Set.mem_ofPred_eq]
        use i
        use hi
        ext k
        rfl
      have h_w_wedge : |w 0| < w 3 := hΛ_w _ hw_hull
      have h_w_space : minkowskiInner w w < 0 := by
        have hw_diff_space :
            minkowskiInner (fun k => x i k - x ⟨i.val + 1, hi⟩ k)
              (fun k => x i k - x ⟨i.val + 1, hi⟩ k) < 0 :=
          hK_space _ hw_hull
        have h_w_eq_inner :
            minkowskiInner w w =
              minkowskiInner (fun k => x i k - x ⟨i.val + 1, hi⟩ k)
                (fun k => x i k - x ⟨i.val + 1, hi⟩ k) := by
          have hw_def : w = Λ_R.val *ᵥ (fun j => (x i j - x ⟨i.val + 1, hi⟩ j)) := rfl
          rw [hw_def]
          exact real_lorentz_preserves_inner Λ_R.val hΛ_lorentz _
        rw [h_w_eq_inner]
        exact hw_diff_space
      have h_im : (fun k => -((B_val *ᵥ (fun k => (w k : ℂ))) k).im) ∈ forward_light_cone := by
        apply complex_boost_z_maps_to_cone (Real.pi / 2)
        · norm_num
        · exact h_w_space
        · exact h_w_wedge
      have h_z_diff :
          (fun k => (z i k - z ⟨i.val + 1, hi⟩ k)) =
            fun k => (B_val *ᵥ (fun k => (w k : ℂ))) k := by
        ext k
        dsimp [z, w, B_val, Λ_C_val, lift_matrix, Matrix.mulVec, dotProduct]
        simp [Fin.sum_univ_four]
        ring
      have h_eq :
          (fun k => -((z i k).im - (z ⟨i.val + 1, hi⟩ k).im)) =
            (fun k => -((B_val *ᵥ (fun k => (w k : ℂ))) k).im) := by
        ext k
        have h_z_diff_k :
            (z i k - z ⟨i.val + 1, hi⟩ k) = (B_val *ᵥ (fun k => (w k : ℂ))) k :=
          congr_fun h_z_diff k
        have h_im_diff :
            (z i k - z ⟨i.val + 1, hi⟩ k).im = (z i k).im - (z ⟨i.val + 1, hi⟩ k).im := rfl
        rw [← h_im_diff, h_z_diff_k]
      rw [h_eq]
      exact h_im
    · ext i j
      have h1 : B_GL.inv * B_val = 1 := B_GL.inv_val
      have h2 : Λ_C_GL.inv * Λ_C_val = 1 := Λ_C_GL.inv_val
      have h_Λ_val : (Λ.val : Matrix (Fin 4) (Fin 4) ℂ) = Λ_C_GL.inv * B_GL.inv := rfl
      have h_z_val : z i = B_val *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ)) := rfl
      have hd : (Λ • z) i = Λ.val *ᵥ (z i) := rfl
      have hd_j : (Λ • z) i j = (Λ.val *ᵥ (z i)) j := rfl
      rw [hd_j, h_Λ_val, h_z_val]
      have h_assoc1 : ((Λ_C_GL.inv * B_GL.inv) *ᵥ (B_val *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ)))) =
                      Λ_C_GL.inv *ᵥ (B_GL.inv *ᵥ (B_val *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ)))) :=
        by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h_assoc2 : B_GL.inv *ᵥ (B_val *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ))) =
                      (B_GL.inv * B_val) *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ)) :=
        by simp only [←Matrix.mulVec_mulVec]
      have h_assoc3 : Λ_C_GL.inv *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ)) =
                      (Λ_C_GL.inv * Λ_C_val) *ᵥ fun k => (x i k : ℂ) :=
        by simp only [←Matrix.mulVec_mulVec]
      have h_full :
          ((Λ_C_GL.inv * B_GL.inv) *ᵥ (B_val *ᵥ (Λ_C_val *ᵥ fun k => (x i k : ℂ)))) j =
            (x i j : ℂ) := by
        rw [h_assoc1, h_assoc2, h1, Matrix.one_mulVec, h_assoc3, h2, Matrix.one_mulVec]
      exact h_full
  rw [extended_tube_n]
  simp only [Set.mem_iUnion, Set.mem_image]
  exact h_exists_Λ

noncomputable def minkowskiInnerC (z w : Fin 4 → ℂ) : ℂ :=
  z 0 * w 0 - z 1 * w 1 - z 2 * w 2 - z 3 * w 3

lemma dotProduct_mulVec_left (M : Matrix (Fin 4) (Fin 4) ℂ) (v w : Fin 4 → ℂ) :
  dotProduct (M.mulVec v) w = dotProduct v (Mᵀ.mulVec w) := by
  dsimp [dotProduct, Matrix.mulVec, Matrix.transpose]
  simp [Fin.sum_univ_four]
  ring

noncomputable def minkowskiInnerC_alt (z w : Fin 4 → ℂ) : ℂ :=
  dotProduct z (minkowskiMetric.mulVec w)

lemma minkowskiInnerC_eq_alt (z w : Fin 4 → ℂ) :
  minkowskiInnerC z w = minkowskiInnerC_alt z w := by
  dsimp [minkowskiInnerC, minkowskiInnerC_alt, dotProduct, Matrix.mulVec, minkowskiMetric]
  simp [Fin.sum_univ_four]
  ring

lemma complex_lorentz_preserves_inner_alt (Λ : SpecialSpecialComplexLorentzGroup) (z : Fin 4 → ℂ) :
  minkowskiInnerC_alt ((Λ.val.val).mulVec z) ((Λ.val.val).mulVec z) = minkowskiInnerC_alt z z := by
  dsimp [minkowskiInnerC_alt]
  have h_lorentz : (Λ.val.val)ᵀ * minkowskiMetric * (Λ.val.val) = minkowskiMetric := Λ.property.1
  have h1 : dotProduct ((Λ.val.val).mulVec z) (minkowskiMetric.mulVec ((Λ.val.val).mulVec z)) =
            dotProduct z (((Λ.val.val)ᵀ * minkowskiMetric * (Λ.val.val)).mulVec z) := by
    rw [dotProduct_mulVec_left]
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec]
  rw [h1, h_lorentz]

lemma complex_lorentz_preserves_inner (Λ : SpecialSpecialComplexLorentzGroup) (z : Fin 4 → ℂ) :
  minkowskiInnerC ((Λ.val.val).mulVec z) ((Λ.val.val).mulVec z) = minkowskiInnerC z z := by
  rw [minkowskiInnerC_eq_alt, minkowskiInnerC_eq_alt, complex_lorentz_preserves_inner_alt Λ z]

lemma minkowskiInner_eq (x y : Fin 4 → ℝ) :
  minkowskiInner x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := by
  dsimp [minkowskiInner, minkowskiMetricReal, dotProduct, Matrix.mulVec]
  simp [Fin.sum_univ_four]
  ring

lemma minkowskiInnerC_real_im (u v : Fin 4 → ℝ) :
  minkowskiInnerC (fun i => u i - I * v i) (fun i => u i - I * v i) =
  (minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) - 2 * I * (minkowskiInner u v : ℂ) := by
  dsimp [minkowskiInnerC]
  rw [minkowskiInner_eq u u, minkowskiInner_eq v v, minkowskiInner_eq u v]
  push_cast
  have hI : I ^ 2 = -1 := I_sq
  calc
    (u 0 - I * v 0) * (u 0 - I * v 0) - (u 1 - I * v 1) * (u 1 - I * v 1) -
        (u 2 - I * v 2) * (u 2 - I * v 2) - (u 3 - I * v 3) * (u 3 - I * v 3)
    _ = (u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3)
        - (v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3)
        - 2 * I * (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) := by
          linear_combination (v 0^2 - v 1^2 - v 2^2 - v 3^2) * hI

lemma orthogonal_to_timelike_is_spacelike (u v : Fin 4 → ℝ) (hv : minkowskiInner v v > 0)
  (h_ortho : minkowskiInner u v = 0) : minkowskiInner u u ≤ 0 := by
  rw [minkowskiInner_eq] at *
  have hv1 : v 0 ^ 2 > v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by linarith [hv]
  have hv_pos : v 0 ^ 2 > 0 := by
    have hsq : 0 ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
    linarith
  have ho : u 0 * v 0 = u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by linarith [h_ortho]
  have ho2 : (u 0 * v 0) ^ 2 = (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 := by rw [ho]
  have cs :
      (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
        (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    have id :
        (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 =
        (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 +
          (u 2 * v 3 - u 3 * v 2) ^ 2 := by ring
    linarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have h_bound :
      u 0 ^ 2 * v 0 ^ 2 ≤ (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    calc u 0 ^ 2 * v 0 ^ 2 = (u 0 * v 0) ^ 2 := by ring
         _ = (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 := ho2
         _ ≤ (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := cs
  have h_pos_u : 0 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by positivity
  have h_bound2 :
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤
        (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * v 0 ^ 2 := by
    nlinarith
  have h_final : u 0 ^ 2 * v 0 ^ 2 ≤ (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * v 0 ^ 2 := by linarith
  have h_div : u 0 ^ 2 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    nlinarith
  linarith

lemma jost_backward_invariant_core (z : Fin 4 → ℂ)
  (h_tube : (fun i => -(z i).im) ∈ forward_light_cone)
  (Λ : SpecialSpecialComplexLorentzGroup)
  (h_real : ∀ i, ((Λ.val.val).mulVec z i).im = 0) :
  is_spacelike (fun i => ((Λ.val.val).mulVec z i).re) := by
  have h_v_pos : minkowskiInner (fun i => -(z i).im) (fun i => -(z i).im) > 0 := h_tube.2
  have h_pres :
      minkowskiInnerC ((Λ.val.val).mulVec z) ((Λ.val.val).mulVec z) = minkowskiInnerC z z :=
    complex_lorentz_preserves_inner Λ z
  set W := (Λ.val.val).mulVec z
  have hW_im : ∀ i, (W i).im = 0 := h_real
  have hW_eq : W = fun i => ((W i).re : ℂ) := by
    ext i
    apply Complex.ext
    · simp
    · simp [hW_im i]
  have h_W_sq :
      minkowskiInnerC W W = (minkowskiInner (fun i => (W i).re) (fun i => (W i).re) : ℂ) := by
    rw [hW_eq, minkowskiInner_eq]
    dsimp [minkowskiInnerC]
    push_cast
    ring
  set u := fun i => (z i).re
  set v := fun i => -(z i).im
  have hz_eq : z = fun i => (u i : ℂ) - I * (v i : ℂ) := by
    ext i
    apply Complex.ext
    · simp [u, v]
    · simp [u, v]
  have hz_sq :
      minkowskiInnerC z z =
        (minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) - 2 * I * (minkowskiInner u v : ℂ) := by
    calc minkowskiInnerC z z =
        minkowskiInnerC (fun i => (u i : ℂ) - I * (v i : ℂ)) (fun i => (u i : ℂ) - I * (v i : ℂ)) :=
          by rw [hz_eq]
         _ = (minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) -
              2 * I * (minkowskiInner u v : ℂ) :=
          minkowskiInnerC_real_im u v
  have h_eq :
      (minkowskiInner (fun i => (W i).re) (fun i => (W i).re) : ℂ) =
        (minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) - 2 * I * (minkowskiInner u v : ℂ) := by
    rw [← h_W_sq, ← hz_sq, h_pres]
  have h_im :
      ((minkowskiInner (fun i => (W i).re) (fun i => (W i).re) : ℂ)).im =
        ((minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) -
          2 * I * (minkowskiInner u v : ℂ)).im := by
    rw [h_eq]
  have h_im_LHS : ((minkowskiInner (fun i => (W i).re) (fun i => (W i).re) : ℂ)).im = 0 := by
    simp
  have h_im_RHS :
      ((minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) - 2 * I * (minkowskiInner u v : ℂ)).im =
        -2 * (minkowskiInner u v) := by
    simp
  rw [h_im_LHS, h_im_RHS] at h_im
  have h_ortho : minkowskiInner u v = 0 := by linarith
  have h_u_space : minkowskiInner u u ≤ 0 := orthogonal_to_timelike_is_spacelike u v h_v_pos h_ortho
  have h_re :
      ((minkowskiInner (fun i => (W i).re) (fun i => (W i).re) : ℂ)).re =
        ((minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) -
          2 * I * (minkowskiInner u v : ℂ)).re := by
    rw [h_eq]
  have h_re_LHS : ((minkowskiInner (fun i => (W i).re) (fun i => (W i).re) : ℂ)).re =
                  minkowskiInner (fun i => (W i).re) (fun i => (W i).re) := by
    simp
  have h_re_RHS :
      ((minkowskiInner u u : ℂ) - (minkowskiInner v v : ℂ) - 2 * I * (minkowskiInner u v : ℂ)).re =
        minkowskiInner u u - minkowskiInner v v := by
    simp
  rw [h_re_LHS, h_re_RHS] at h_re
  dsimp [is_spacelike]
  linarith

lemma jost_backward_invariant (n : ℕ) (x : Fin n → Fin 4 → ℝ) (_hn : n > 1)
  (h_ext : coeReal n x ∈ extended_tube_n n) :
  x ∈ jost_points_n n := by
  dsimp [extended_tube_n] at h_ext
  rw [Set.mem_iUnion] at h_ext
  rcases h_ext with ⟨Λ, h_ext⟩
  rw [Set.mem_image] at h_ext
  rcases h_ext with ⟨z, hz_tube, hz_eq⟩
  dsimp [jost_points_n]
  intro v hv
  dsimp [jost_convex_hull] at hv
  rw [mem_convexHull_iff_exists_fintype] at hv
  rcases hv with ⟨ι, h_fintype, w, v_i, hw_nonneg, hw_sum, hv_in, hv_eq⟩
  have h_exists : ∀ i : ι, ∃ (j : Fin n) (hj : j.val + 1 < n), v_i i = x j - x ⟨j.val + 1, hj⟩ := by
    intro i
    exact hv_in i
  choose j hj h_vi using h_exists
  set Z_i : ι → Fin 4 → ℂ := fun i => z (j i) - z ⟨(j i).val + 1, hj i⟩
  set Z := ∑ i, w i • Z_i i
  have h_tube_Z : (fun k => -(Z k).im) ∈ forward_light_cone := by
    have h_im_sum : (fun k => -(Z k).im) = ∑ i, w i • (fun k => -(Z_i i k).im) := by
      ext k
      dsimp [Z]
      have : ((∑ i, w i • Z_i i) k).im = ∑ i, w i * (Z_i i k).im := by
        have h1 : ((∑ i, w i • Z_i i) k) = ∑ i, (w i : ℂ) * (Z_i i k) := by simp
        rw [h1]
        simp
      rw [this]
      simp [Finset.sum_neg_distrib]
    rw [h_im_sum]
    apply Convex.sum_mem forward_light_cone_convex
    · intro i _
      exact hw_nonneg i
    · exact hw_sum
    · intro i _
      exact hz_tube (j i) (hj i)
  have h_Lam_Z_i : ∀ i, (Λ.val.val).mulVec (Z_i i) = fun k => (v_i i k : ℂ) := by
    intro i
    have hz1 : (Λ.val.val).mulVec (z (j i)) = fun k => (x (j i) k : ℂ) := by
      have := congr_fun hz_eq (j i)
      exact this
    have hz2 :
        (Λ.val.val).mulVec (z ⟨(j i).val + 1, hj i⟩) =
          fun k => (x ⟨(j i).val + 1, hj i⟩ k : ℂ) := by
      have := congr_fun hz_eq ⟨(j i).val + 1, hj i⟩
      exact this
    ext k
    dsimp [Z_i]
    have : ((Λ.val.val).mulVec (z (j i) - z ⟨(j i).val + 1, hj i⟩)) k =
           ((Λ.val.val).mulVec (z (j i))) k - ((Λ.val.val).mulVec (z ⟨(j i).val + 1, hj i⟩)) k := by
      simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [this, hz1, hz2, h_vi i]
    simp
  have h_Lam_Z : (Λ.val.val).mulVec Z = fun k => (v k : ℂ) := by
    dsimp [Z]
    have : (Λ.val.val).mulVec (∑ i, w i • Z_i i) = ∑ i, w i • ((Λ.val.val).mulVec (Z_i i)) := by
      ext k
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, real_smul]
      have h1 : (∑ j_1 : Fin 4, (Λ.val.val) k j_1 * ∑ i : ι, ↑(w i) * Z_i i j_1) =
                ∑ j_1 : Fin 4, ∑ i : ι, (Λ.val.val) k j_1 * (↑(w i) * Z_i i j_1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      have h2 : (∑ i : ι, ↑(w i) * ∑ j_1 : Fin 4, (Λ.val.val) k j_1 * Z_i i j_1) =
                ∑ i : ι, ∑ j_1 : Fin 4, ↑(w i) * ((Λ.val.val) k j_1 * Z_i i j_1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      rw [h1, h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [this]
    ext k
    have h_v_k : (v k : ℂ) = ((∑ i, w i • v_i i) k : ℂ) := by rw [hv_eq]
    rw [h_v_k]
    simp [h_Lam_Z_i]
  have h_real_Z : ∀ k, ((Λ.val.val).mulVec Z k).im = 0 := by
    intro k
    rw [h_Lam_Z]
    simp
  have h_v_eq : v = fun k => ((Λ.val.val).mulVec Z k).re := by
    ext k
    rw [h_Lam_Z]
    simp
  have h_core := jost_backward_invariant_core Z h_tube_Z Λ h_real_Z
  rw [← h_v_eq] at h_core
  exact h_core

theorem jost_theorem (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hn : n > 1) :
  x ∈ jost_points_n n ↔ coeReal n x ∈ extended_tube_n n := by
  constructor
  · intro hx
    have ⟨f, s, h_cone, h_hull⟩ := jost_separation n x hx
    have ⟨u, hu_riesz⟩ := minkowski_riesz f
    have h_cone' : ∀ v ∈ forward_light_cone, minkowskiInner u v < s := by
      intro v hv
      rw [←hu_riesz v]
      exact h_cone v hv
    have h_time := separating_vector_is_timelike u s h_cone'
    have h_hull' : ∀ w ∈ jost_convex_hull n x, minkowskiInner u w ≥ 0 := by
      intro w hw
      have h_f : f w = minkowskiInner u w := hu_riesz w
      have h_s_nonneg : s ≥ 0 := separating_hyperplane_pos f s h_cone
      have h_s_w : s ≤ f w := h_hull w hw
      linarith
    exact complex_boost_maps_to_tube n x hn hx u h_time h_hull'
  · intro h_ext
    exact jost_backward_invariant n x hn h_ext

lemma forward_tube_n_isOpen (n : ℕ) : IsOpen (forward_tube_n n) := by
  dsimp [forward_tube_n]
  simp_rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro hi
  apply IsOpen.preimage
  · apply continuous_pi
    intro k
    apply Continuous.neg
    apply Continuous.sub
    · exact Complex.continuous_im.comp ((continuous_apply k).comp (continuous_apply i))
    · exact Complex.continuous_im.comp
        ((continuous_apply k).comp (continuous_apply (⟨i.val + 1, hi⟩ : Fin n)))
  · exact forward_light_cone_isOpen

end Geometry
