import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# 唐敖庆、江元生 1956：缩聚–裂解反应动力学（第一部分，AB 型）

原文：唐敖庆、江元生，《缩聚-裂解反應動力学的理论分析》，化学学报 1956, 22(4): 271–286。

* (1) 式（第 272 页）：n 聚体分子数 [Pₙ] 的动力学方程组
  d[Pₙ]/dt = −κ[Pₙ]Σᵢ[Pᵢ] + (κ/2)Σ_{i=1}^{n−1}[Pᵢ][P_{n−i}]
             + 2κ₋₁[H₂O]Σ_{i≥1}[P_{n+i}] − (n−1)κ₋₁[H₂O][Pₙ]。
* (5) 式：dp/dt = (κ/2)N₀(1−p)² − κ₋₁ p [H₂O]。
* (6) 式："不难证明" [Pₙ] = N₀ pⁿ⁻¹(1−p)² 是方程组 (1) 的解，且与水浓度是何种时间函数无关
  （第 273 页第二点）。原文未给证明。
* (3)(4) 式：N₀ = Σ i[Pᵢ]，p = (N₀ − Σ[Pᵢ])/N₀。
* (8)(9)(10) 式：封闭体系（[H₂O] = N₀p）的解；(11)–(13) 式：平均分子量及其比值。

## 建模约定
* 下标平移：`flory N₀ p m` 表示原文的 [P_{m+1}]，即 m+1 聚体。
* 无穷和用 `tsum`，要求 |p| < 1；水浓度 `w` 是任意时间函数。
* 平均分子量中 i 聚体分子量取 mᵢ = i·m₁（原文 (11) 式的写法隐含此约定）。
-/

open Finset

namespace TangKiang1956

/-! ## 几何级数及其矩 -/

theorem norm_lt_one {p : ℝ} (hp : |p| < 1) : ‖p‖ < 1 := by rwa [Real.norm_eq_abs]

theorem one_sub_ne_zero {p : ℝ} (hp : |p| < 1) : 1 - p ≠ 0 := by
  have := (abs_lt.mp hp).2
  linarith

/-- Σ n² pⁿ = p(1+p)/(1−p)³。 -/
theorem hasSum_sq_mul_geom {p : ℝ} (hp : |p| < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * p ^ n) (p * (1 + p) / (1 - p) ^ 3) := by
  obtain ⟨U, hU⟩ := summable_pow_mul_geometric_of_norm_lt_one 2 (norm_lt_one hp)
  have h0 := hasSum_geometric_of_abs_lt_one hp
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one hp)
  have hs : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * p ^ (n + 1)) U := by
    have := (hasSum_nat_add_iff' 1).mpr hU
    simpa using this
  have he : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * p ^ (n + 1))
      (p * (U + 2 * (p / (1 - p) ^ 2) + (1 - p)⁻¹)) := by
    have := ((hU.add (h1.mul_left 2)).add h0).mul_left p
    convert this using 1
    funext n
    ring
  have hq := hs.unique he
  have h1p := one_sub_ne_zero hp
  have hU' : U = p * (1 + p) / (1 - p) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 h1p)]
    field_simp at hq
    have : U * (1 - p) ^ 3 * (1 - p) = p * (1 + p) * (1 - p) := by linear_combination (1 - p) * hq
    exact mul_right_cancel₀ h1p this
  rw [← hU']
  exact hU

/-- Σ n³ pⁿ = p(1+4p+p²)/(1−p)⁴。 -/
theorem hasSum_cube_mul_geom {p : ℝ} (hp : |p| < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 3 * p ^ n) (p * (1 + 4 * p + p ^ 2) / (1 - p) ^ 4) := by
  obtain ⟨U, hU⟩ := summable_pow_mul_geometric_of_norm_lt_one 3 (norm_lt_one hp)
  have h0 := hasSum_geometric_of_abs_lt_one hp
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one hp)
  have h2 := hasSum_sq_mul_geom hp
  have hs : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * p ^ (n + 1)) U := by
    have := (hasSum_nat_add_iff' 1).mpr hU
    simpa using this
  have he : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * p ^ (n + 1))
      (p * (U + 3 * (p * (1 + p) / (1 - p) ^ 3) + 3 * (p / (1 - p) ^ 2) + (1 - p)⁻¹)) := by
    have := (((hU.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).mul_left p
    convert this using 1
    funext n
    ring
  have hq := hs.unique he
  have h1p := one_sub_ne_zero hp
  have hU' : U = p * (1 + 4 * p + p ^ 2) / (1 - p) ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 h1p)]
    field_simp at hq
    have : U * (1 - p) ^ 4 * (1 - p) ^ 3 = p * (1 + 4 * p + p ^ 2) * (1 - p) ^ 3 := by
      linear_combination (1 - p) ^ 3 * hq
    exact mul_right_cancel₀ (pow_ne_zero 3 h1p) this
  rw [← hU']
  exact hU

/-! ## Flory 分布 -/

/-- 原文 (6) 式：[P_{m+1}] = N₀ pᵐ (1−p)²。 -/
def flory (N₀ p : ℝ) (m : ℕ) : ℝ := N₀ * p ^ m * (1 - p) ^ 2

theorem hasSum_flory {N₀ p : ℝ} (hp : |p| < 1) :
    HasSum (fun m => flory N₀ p m) (N₀ * (1 - p)) := by
  have := (hasSum_geometric_of_abs_lt_one hp).mul_left (N₀ * (1 - p) ^ 2)
  have h1p := one_sub_ne_zero hp
  convert this using 1
  · funext m
    simp only [flory]
    ring
  · field_simp

/-- Σ_{i≥1} [P_{n+i}]（n = m+1）= N₀(1−p)p^{m+1}。 -/
theorem hasSum_flory_tail {N₀ p : ℝ} (hp : |p| < 1) (m : ℕ) :
    HasSum (fun i => flory N₀ p (m + 1 + i)) (N₀ * (1 - p) * p ^ (m + 1)) := by
  have := (hasSum_geometric_of_abs_lt_one hp).mul_left (N₀ * (1 - p) ^ 2 * p ^ (m + 1))
  have h1p := one_sub_ne_zero hp
  convert this using 1
  · funext i
    simp only [flory, pow_add]
    ring
  · field_simp

theorem flory_conv_term (N₀ p : ℝ) (m j : ℕ) (hj : j ∈ range m) :
    flory N₀ p j * flory N₀ p (m - 1 - j) = N₀ ^ 2 * p ^ (m - 1) * (1 - p) ^ 4 := by
  have hj' : j ≤ m - 1 := by
    have := mem_range.mp hj
    omega
  simp only [flory]
  have : p ^ j * p ^ (m - 1 - j) = p ^ (m - 1) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  calc N₀ * p ^ j * (1 - p) ^ 2 * (N₀ * p ^ (m - 1 - j) * (1 - p) ^ 2)
      = N₀ ^ 2 * (p ^ j * p ^ (m - 1 - j)) * (1 - p) ^ 4 := by ring
    _ = N₀ ^ 2 * p ^ (m - 1) * (1 - p) ^ 4 := by rw [this]


/-- Σ_{i=1}^{n−1} [Pᵢ][P_{n−i}]（n = m+1）= m N₀² p^{m−1} (1−p)⁴。 -/
theorem flory_conv (N₀ p : ℝ) (m : ℕ) :
    ∑ j ∈ range m, flory N₀ p j * flory N₀ p (m - 1 - j) =
      m * (N₀ ^ 2 * p ^ (m - 1) * (1 - p) ^ 4) := by
  have key : ∀ j ∈ range m, flory N₀ p j * flory N₀ p (m - 1 - j) =
      N₀ ^ 2 * p ^ (m - 1) * (1 - p) ^ 4 := by
    intro j hj
    exact flory_conv_term N₀ p m j hj
  rw [sum_congr rfl key, sum_const, card_range, nsmul_eq_mul]

/-- **原文 (6) 式是方程组 (1) 的解**：若 p(t) 满足 (5) 式（水浓度 w(t) 任意），
则 [P_{m+1}](t) = N₀ p(t)ᵐ(1−p(t))² 对每个 m 满足 (1) 式。 -/
theorem flory_solves (N₀ κ κm : ℝ) (p w : ℝ → ℝ) (t : ℝ)
    (hp : HasDerivAt p (κ / 2 * N₀ * (1 - p t) ^ 2 - κm * p t * w t) t)
    (habs : |p t| < 1) (m : ℕ) :
    HasDerivAt (fun s => flory N₀ (p s) m)
      (-κ * flory N₀ (p t) m * (∑' i, flory N₀ (p t) i)
        + κ / 2 * ∑ j ∈ range m, flory N₀ (p t) j * flory N₀ (p t) (m - 1 - j)
        + 2 * κm * w t * (∑' i, flory N₀ (p t) (m + 1 + i))
        - m * κm * w t * flory N₀ (p t) m) t := by
  rw [(hasSum_flory habs).tsum_eq, (hasSum_flory_tail habs m).tsum_eq, flory_conv]
  have h1p := one_sub_ne_zero habs
  unfold flory
  refine (((hp.pow m).const_mul N₀).mul ((hp.const_sub 1).pow 2)).congr_deriv ?_
  rcases m with _ | k
  · simp
    ring
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    ring

/-- (3) 式：Σ i[Pᵢ] = N₀（AB 单元总数守恒）。 -/
theorem flory_total {N₀ p : ℝ} (hp : |p| < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) * flory N₀ p m) N₀ := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one hp)
  have h0 := hasSum_geometric_of_abs_lt_one hp
  have := (h1.add h0).mul_left (N₀ * (1 - p) ^ 2)
  have h1p := one_sub_ne_zero hp
  convert this using 1
  · funext m
    simp only [flory]
    ring
  · field_simp
    ring

/-- (4) 式：p = (N₀ − Σ[Pᵢ])/N₀，即 (6) 式中的 p 就是缩聚程度。 -/
theorem flory_extent {N₀ p : ℝ} (hp : |p| < 1) (hN : N₀ ≠ 0) :
    (N₀ - ∑' m, flory N₀ p m) / N₀ = p := by
  rw [(hasSum_flory hp).tsum_eq]
  field_simp
  ring

/-! ## 平均分子量（(11)–(13) 式） -/

theorem hasSum_flory_moment2 {N₀ p : ℝ} (hp : |p| < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * flory N₀ p m) (N₀ * (1 + p) / (1 - p)) := by
  have h0 := hasSum_geometric_of_abs_lt_one hp
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one hp)
  have h2 := hasSum_sq_mul_geom hp
  have := ((h2.add (h1.mul_left 2)).add h0).mul_left (N₀ * (1 - p) ^ 2)
  have h1p := one_sub_ne_zero hp
  convert this using 1
  · funext m
    simp only [flory]
    ring
  · field_simp
    ring

theorem hasSum_flory_moment3 {N₀ p : ℝ} (hp : |p| < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) ^ 3 * flory N₀ p m)
      (N₀ * (1 + 4 * p + p ^ 2) / (1 - p) ^ 2) := by
  have h0 := hasSum_geometric_of_abs_lt_one hp
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one hp)
  have h2 := hasSum_sq_mul_geom hp
  have h3 := hasSum_cube_mul_geom hp
  have := (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).mul_left (N₀ * (1 - p) ^ 2)
  have h1p := one_sub_ne_zero hp
  convert this using 1
  · funext m
    simp only [flory]
    ring
  · field_simp
    ring

/-- 数均分子量 Mₙ = Σ mᵢNᵢ / Σ Nᵢ，mᵢ = i·m₁。 -/
noncomputable def Mn (m₁ N₀ p : ℝ) : ℝ :=
  m₁ * (∑' m : ℕ, ((m : ℝ) + 1) * flory N₀ p m) / ∑' m : ℕ, flory N₀ p m

/-- 重均分子量 M_w = Σ mᵢ²Nᵢ / Σ mᵢNᵢ。 -/
noncomputable def Mw (m₁ N₀ p : ℝ) : ℝ :=
  m₁ * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * flory N₀ p m) / ∑' m : ℕ, ((m : ℝ) + 1) * flory N₀ p m

/-- Z 均分子量 M_z = Σ mᵢ³Nᵢ / Σ mᵢ²Nᵢ。 -/
noncomputable def Mz (m₁ N₀ p : ℝ) : ℝ :=
  m₁ * (∑' m : ℕ, ((m : ℝ) + 1) ^ 3 * flory N₀ p m) /
    ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * flory N₀ p m

theorem Mn_eq {m₁ N₀ p : ℝ} (hp : |p| < 1) (hN : N₀ ≠ 0) : Mn m₁ N₀ p = m₁ / (1 - p) := by
  have h1p := one_sub_ne_zero hp
  rw [Mn, (flory_total hp).tsum_eq, (hasSum_flory hp).tsum_eq]
  field_simp

theorem Mw_eq {m₁ N₀ p : ℝ} (hp : |p| < 1) (hN : N₀ ≠ 0) :
    Mw m₁ N₀ p = m₁ * (1 + p) / (1 - p) := by
  have h1p := one_sub_ne_zero hp
  rw [Mw, (hasSum_flory_moment2 hp).tsum_eq, (flory_total hp).tsum_eq]
  field_simp

theorem Mz_eq {m₁ N₀ p : ℝ} (hp : |p| < 1) (hN : N₀ ≠ 0) (hp' : 1 + p ≠ 0) :
    Mz m₁ N₀ p = m₁ * (1 + 4 * p + p ^ 2) / ((1 - p) * (1 + p)) := by
  have h1p := one_sub_ne_zero hp
  rw [Mz, (hasSum_flory_moment3 hp).tsum_eq, (hasSum_flory_moment2 hp).tsum_eq]
  field_simp

/-- **(12)(13) 式**：平衡时 p = 1/(1+b)，
Mₙ : M_w : M_z = (1+b) : (2+b) : (3 + (b²+3b)/(2+b))；b = 0 时为 Flory 的 1 : 2 : 3。 -/
theorem equilibrium_ratios {m₁ N₀ b : ℝ} (hb : 0 < b) (hN : N₀ ≠ 0) (hm : m₁ ≠ 0) :
    Mw m₁ N₀ (1 / (1 + b)) / Mn m₁ N₀ (1 / (1 + b)) = (2 + b) / (1 + b) ∧
    Mz m₁ N₀ (1 / (1 + b)) / Mn m₁ N₀ (1 / (1 + b)) = (3 + (b ^ 2 + 3 * b) / (2 + b)) / (1 + b) := by
  have hp : |1 / (1 + b)| < 1 := by
    rw [abs_of_pos (by positivity)]
    rw [div_lt_one (by positivity)]
    linarith
  have h1b : (1 + b) ≠ 0 := by positivity
  have hp' : 1 + 1 / (1 + b) ≠ 0 := by positivity
  have h1p := one_sub_ne_zero hp
  rw [Mw_eq hp hN, Mz_eq hp hN hp', Mn_eq hp hN]
  have h2b : (2 + b) ≠ 0 := by positivity
  have hb0 : b ≠ 0 := hb.ne'
  constructor
  · field_simp
    ring_nf
    field_simp
  · field_simp
    ring_nf
    field_simp

theorem flory_ratios_at_zero : (2 + (0 : ℝ)) / (1 + 0) = 2 ∧
    (3 + ((0 : ℝ) ^ 2 + 3 * 0) / (2 + 0)) / (1 + 0) = 3 := by
  norm_num


/-! ## 封闭解（(8)(10)(18)(20)(22) 式；第二部分 (30)(35) 式）

所有解都写成 p(t) = (u·sinh θt + v·cosh θt)/(w·sinh θt + z·cosh θt)。
原文用 tanh 书写，分子分母同除以 cosh θt（> 0）即得，见 `ratio_eq_tanh_form`。 -/

open Real

/-- 比式 (u S + v C)/(w S + z C) 的导数（S = sinh θt, C = cosh θt）。
这里保留因子 C² − S²，不使用 cosh² − sinh² = 1，后面可直接用多项式恒等式。 -/
theorem hasDerivAt_ratio (θ u v w z t : ℝ)
    (hD : w * sinh (θ * t) + z * cosh (θ * t) ≠ 0) :
    HasDerivAt (fun s => (u * sinh (θ * s) + v * cosh (θ * s)) /
        (w * sinh (θ * s) + z * cosh (θ * s)))
      (θ * ((u * z - v * w) * (cosh (θ * t) ^ 2 - sinh (θ * t) ^ 2)) /
        (w * sinh (θ * t) + z * cosh (θ * t)) ^ 2) t := by
  have hS : HasDerivAt (fun s => sinh (θ * s)) (cosh (θ * t) * θ) t := by
    simpa using ((hasDerivAt_id t).const_mul θ).sinh
  have hC : HasDerivAt (fun s => cosh (θ * s)) (sinh (θ * t) * θ) t := by
    simpa using ((hasDerivAt_id t).const_mul θ).cosh
  have hN := (hS.const_mul u).add (hC.const_mul v)
  have hDd := (hS.const_mul w).add (hC.const_mul z)
  refine (hN.div hDd hD).congr_deriv ?_
  simp only [Pi.add_apply]
  ring

theorem cosh_sq_sub_sinh_sq' (x : ℝ) : cosh x ^ 2 - sinh x ^ 2 = 1 := by
  rw [cosh_sq]; ring

/-- 原文的 tanh 写法与 sinh/cosh 写法等价。 -/
theorem ratio_eq_tanh_form (u v w z x : ℝ) :
    (u * sinh x + v * cosh x) / (w * sinh x + z * cosh x) =
      (u * tanh x + v) / (w * tanh x + z) := by
  have hc := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh]
  rw [show u * (sinh x / cosh x) + v = (u * sinh x + v * cosh x) / cosh x by field_simp,
    show w * (sinh x / cosh x) + z = (w * sinh x + z * cosh x) / cosh x by field_simp,
    div_div_div_cancel_right₀ hc]

/-- t ≥ 0 时分母为正（只要 w ≥ 0, z > 0, θ ≥ 0）。 -/
theorem ratio_den_pos {θ w z t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hw : 0 ≤ w) (hz : 0 < z) :
    0 < w * sinh (θ * t) + z * cosh (θ * t) := by
  have h1 : 0 ≤ sinh (θ * t) := sinh_nonneg_iff.mpr (mul_nonneg hθ ht)
  have h2 := cosh_pos (θ * t)
  positivity

/-- 右端化为同分母形式的代数引理。 -/
theorem rhs_form (K r c Nm D : ℝ) (hD : D ≠ 0) :
    K * ((D - Nm) * (D - r * Nm) - c * Nm * D) / D ^ 2 =
      K * (1 - Nm / D) * (1 - r * (Nm / D)) - (c * K) * (Nm / D) := by
  field_simp

/-- **第二部分 (35)–(37) 式（AA+BB，恒定水浓度 g）**。记 N = N₀′，
c = κ₋₁ g r/(κN)，f′² = (r+1+c)² − 4r。则
p(t) = [(2 − (r+1+c)p₀) sinh θt + f′p₀ cosh θt] / [((r+1+c) − 2rp₀) sinh θt + f′ cosh θt]，
θ = κN f′/(2r)，满足 (26) 式 dp/dt = (κN/r)(1−p)(1−rp) − κ₋₁ g p（κ₋₁g = cκN/r），且 p(0) = p₀。 -/
theorem sol35 (κ N r c p₀ f t : ℝ) (hr : r ≠ 0) (hf : f ^ 2 = (r + 1 + c) ^ 2 - 4 * r)
    (hD : ((r + 1 + c) - 2 * r * p₀) * sinh (κ * N * f / (2 * r) * t)
        + f * cosh (κ * N * f / (2 * r) * t) ≠ 0) :
    let p := fun s => ((2 - (r + 1 + c) * p₀) * sinh (κ * N * f / (2 * r) * s)
        + f * p₀ * cosh (κ * N * f / (2 * r) * s)) /
      (((r + 1 + c) - 2 * r * p₀) * sinh (κ * N * f / (2 * r) * s)
        + f * cosh (κ * N * f / (2 * r) * s))
    HasDerivAt p (κ * N / r * (1 - p t) * (1 - r * p t) - (c * (κ * N / r)) * p t) t := by
  intro p
  set θ := κ * N * f / (2 * r)
  set S := sinh (θ * t)
  set C := cosh (θ * t)
  set u := 2 - (r + 1 + c) * p₀
  set v := f * p₀
  set w := (r + 1 + c) - 2 * r * p₀
  have hr2 : (2 * r ^ 2) ≠ 0 := by positivity
  have key : θ * ((u * f - v * w) * (C ^ 2 - S ^ 2)) =
      κ * N / r * ((w * S + f * C - (u * S + v * C)) * (w * S + f * C - r * (u * S + v * C))
        - c * (u * S + v * C) * (w * S + f * C)) := by
    apply mul_left_cancel₀ hr2
    have h1 : (2 * r ^ 2) * (θ * ((u * f - v * w) * (C ^ 2 - S ^ 2))) =
        r * (κ * N * f) * ((u * f - v * w) * (C ^ 2 - S ^ 2)) := by
      simp only [θ]; field_simp
    rw [h1, show (2 * r ^ 2) * (κ * N / r * ((w * S + f * C - (u * S + v * C)) *
        (w * S + f * C - r * (u * S + v * C)) - c * (u * S + v * C) * (w * S + f * C))) =
        2 * r * (κ * N) * ((w * S + f * C - (u * S + v * C)) *
        (w * S + f * C - r * (u * S + v * C)) - c * (u * S + v * C) * (w * S + f * C)) by
          field_simp]
    simp only [u, v, w]
    linear_combination (-2 * r * N * S ^ 2 * κ * (-c * p₀ + p₀ ^ 2 * r - p₀ * r - p₀ + 1)) * hf
  refine (hasDerivAt_ratio θ u v w f t hD).congr_deriv ?_
  show θ * ((u * f - v * w) * (C ^ 2 - S ^ 2)) / (w * S + f * C) ^ 2 = _
  rw [key, rhs_form _ _ _ _ _ hD]

theorem sol35_init (κ N r c p₀ f : ℝ) (hf0 : f ≠ 0) :
    ((2 - (r + 1 + c) * p₀) * sinh (κ * N * f / (2 * r) * 0)
        + f * p₀ * cosh (κ * N * f / (2 * r) * 0)) /
      (((r + 1 + c) - 2 * r * p₀) * sinh (κ * N * f / (2 * r) * 0)
        + f * cosh (κ * N * f / (2 * r) * 0)) = p₀ := by
  simp only [mul_zero, sinh_zero, cosh_zero, zero_add, mul_one]
  field_simp

theorem rhs_form_quad (α β Nm D : ℝ) (hD : D ≠ 0) :
    (α * (D - Nm) ^ 2 - β * Nm ^ 2) / D ^ 2 = α * (1 - Nm / D) ^ 2 - β * (Nm / D) ^ 2 := by
  field_simp

/-- **第二部分 (29)–(31) 式（AA+BB，封闭体系 [H₂O] = 2N₀′p）**。
b² = 2κ₋₁/κ，f² = (1−r)² + 4rb²，θ = κN f/(2r)。p(t) = 2 sinh θt/((r+1) sinh θt + f cosh θt)
满足 dp/dt = (κN/r)(1−p)(1−rp) − κ₋₁·(2Np)·p = (κN/r)(1−p)(1−rp) − κb²N p²。 -/
theorem sol30 (κ N r b f t : ℝ) (hr : r ≠ 0) (hf : f ^ 2 = (1 - r) ^ 2 + 4 * r * b ^ 2)
    (hD : (r + 1) * sinh (κ * N * f / (2 * r) * t) + f * cosh (κ * N * f / (2 * r) * t) ≠ 0) :
    let p := fun s => (2 * sinh (κ * N * f / (2 * r) * s) + 0 * cosh (κ * N * f / (2 * r) * s)) /
      ((r + 1) * sinh (κ * N * f / (2 * r) * s) + f * cosh (κ * N * f / (2 * r) * s))
    HasDerivAt p (κ * N / r * (1 - p t) * (1 - r * p t) - κ * b ^ 2 * N * p t ^ 2) t := by
  intro p
  set θ := κ * N * f / (2 * r)
  set S := sinh (θ * t)
  set C := cosh (θ * t)
  have hr2 : (2 * r ^ 2) ≠ 0 := by positivity
  have key : θ * ((2 * f - 0 * (r + 1)) * (C ^ 2 - S ^ 2)) =
      κ * N / r * (((r + 1) * S + f * C - (2 * S + 0 * C)) * ((r + 1) * S + f * C - r * (2 * S + 0 * C))
        - (r * b ^ 2) * (2 * S + 0 * C) ^ 2) := by
    apply mul_left_cancel₀ hr2
    have h1 : (2 * r ^ 2) * (θ * ((2 * f - 0 * (r + 1)) * (C ^ 2 - S ^ 2))) =
        r * (κ * N * f) * ((2 * f - 0 * (r + 1)) * (C ^ 2 - S ^ 2)) := by
      simp only [θ]; field_simp
    rw [h1, show (2 * r ^ 2) * (κ * N / r * (((r + 1) * S + f * C - (2 * S + 0 * C)) *
        ((r + 1) * S + f * C - r * (2 * S + 0 * C)) - (r * b ^ 2) * (2 * S + 0 * C) ^ 2)) =
        2 * r * (κ * N) * (((r + 1) * S + f * C - (2 * S + 0 * C)) *
        ((r + 1) * S + f * C - r * (2 * S + 0 * C)) - (r * b ^ 2) * (2 * S + 0 * C) ^ 2) by
          field_simp]
    linear_combination (-2 * r * N * S ^ 2 * κ) * hf
  refine (hasDerivAt_ratio θ 2 0 (r + 1) f t hD).congr_deriv ?_
  show θ * ((2 * f - 0 * (r + 1)) * (C ^ 2 - S ^ 2)) / ((r + 1) * S + f * C) ^ 2 = _
  rw [key]
  have hD' : (r + 1) * S + f * C ≠ 0 := hD
  show _ = κ * N / r * (1 - (2 * S + 0 * C) / ((r + 1) * S + f * C)) *
      (1 - r * ((2 * S + 0 * C) / ((r + 1) * S + f * C))) -
      κ * b ^ 2 * N * ((2 * S + 0 * C) / ((r + 1) * S + f * C)) ^ 2
  field_simp

/-- **(32) 式**：p_e = 2/((r+1)+f) 是 (29) 式右端的零点（平衡反应程度）。 -/
theorem eq32 (κ N r b f : ℝ) (hr : r ≠ 0) (hf : f ^ 2 = (1 - r) ^ 2 + 4 * r * b ^ 2)
    (hpos : (r + 1) + f ≠ 0) :
    let pe := 2 / ((r + 1) + f)
    κ * N / r * (1 - pe) * (1 - r * pe) - κ * b ^ 2 * N * pe ^ 2 = 0 := by
  intro pe
  have h : κ * N / r * (1 - pe) * (1 - r * pe) - κ * b ^ 2 * N * pe ^ 2 =
      (κ * N / r) * ((f ^ 2 - (1 - r) ^ 2) - 4 * r * b ^ 2) / ((r + 1) + f) ^ 2 := by
    simp only [pe]
    field_simp
    ring
  rw [h, hf]
  ring

/-- **第一部分 (8)(9) 式（AB 型封闭体系，[H₂O] = N₀p）**。κ b² = 2κ₋₁，θ = κN₀b/2，
p(t) = sinh θt/(sinh θt + b cosh θt) = tanh θt/(tanh θt + b) 满足
dp/dt = (κ/2)N₀(1−p)² − κ₋₁ p·(N₀ p)。 -/
theorem sol8 (κ κm N₀ b t : ℝ) (hb : κ * b ^ 2 = 2 * κm)
    (hD : 1 * sinh (κ * N₀ * b / 2 * t) + b * cosh (κ * N₀ * b / 2 * t) ≠ 0) :
    let p := fun s => (1 * sinh (κ * N₀ * b / 2 * s) + 0 * cosh (κ * N₀ * b / 2 * s)) /
      (1 * sinh (κ * N₀ * b / 2 * s) + b * cosh (κ * N₀ * b / 2 * s))
    HasDerivAt p (κ / 2 * N₀ * (1 - p t) ^ 2 - κm * p t * (N₀ * p t)) t := by
  intro p
  set θ := κ * N₀ * b / 2
  set S := sinh (θ * t)
  set C := cosh (θ * t)
  have key : θ * ((1 * b - 0 * 1) * (C ^ 2 - S ^ 2)) =
      κ / 2 * N₀ * (1 * S + b * C - (1 * S + 0 * C)) ^ 2 - κm * N₀ * (1 * S + 0 * C) ^ 2 := by
    simp only [θ]
    linear_combination (-(N₀ * S ^ 2 / 2)) * hb
  refine (hasDerivAt_ratio θ 1 0 1 b t hD).congr_deriv ?_
  show θ * ((1 * b - 0 * 1) * (C ^ 2 - S ^ 2)) / (1 * S + b * C) ^ 2 = _
  rw [key, rhs_form_quad _ _ _ _ hD]
  ring

/-- **(10) 式**：κ₋₁ = 0（无裂解）时 p = N₀κt/(N₀κt+2) 满足 dp/dt = (κ/2)N₀(1−p)²。 -/
theorem sol10 (κ N₀ t : ℝ) (hD : N₀ * κ * t + 2 ≠ 0) :
    HasDerivAt (fun s => N₀ * κ * s / (N₀ * κ * s + 2))
      (κ / 2 * N₀ * (1 - N₀ * κ * t / (N₀ * κ * t + 2)) ^ 2) t := by
  have h1 : HasDerivAt (fun s => N₀ * κ * s) (N₀ * κ) t := by
    simpa using (hasDerivAt_id t).const_mul (N₀ * κ)
  have h2 : HasDerivAt (fun s => N₀ * κ * s + 2) (N₀ * κ) t := h1.add_const 2
  refine (h1.div h2 hD).congr_deriv ?_
  field_simp
  ring

/-- **(18)(19) 式（AB 型，水浓度恒为 g）**。a = 2κ₋₁g/(κN₀)，s² = a² + 4a，θ = κN₀s/4，
p(t) = [(2 − p₀(2+a)) sinh θt + p₀ s cosh θt]/[(a+2−2p₀) sinh θt + s cosh θt]
满足 dp/dt = (κ/2)N₀(1−p)² − κ₋₁ g p。 -/
theorem sol18 (κ κm g N₀ a p₀ s t : ℝ) (ha : κ * N₀ * a = 2 * κm * g)
    (hs : s ^ 2 = a ^ 2 + 4 * a)
    (hD : (a + 2 - 2 * p₀) * sinh (κ * N₀ * s / 4 * t) + s * cosh (κ * N₀ * s / 4 * t) ≠ 0) :
    let p := fun x => ((2 - p₀ * (2 + a)) * sinh (κ * N₀ * s / 4 * x)
        + p₀ * s * cosh (κ * N₀ * s / 4 * x)) /
      ((a + 2 - 2 * p₀) * sinh (κ * N₀ * s / 4 * x) + s * cosh (κ * N₀ * s / 4 * x))
    HasDerivAt p (κ / 2 * N₀ * (1 - p t) ^ 2 - κm * g * p t) t := by
  intro p
  set θ := κ * N₀ * s / 4
  set S := sinh (θ * t)
  set C := cosh (θ * t)
  set u := 2 - p₀ * (2 + a)
  set v := p₀ * s
  set w := a + 2 - 2 * p₀
  have key : θ * ((u * s - v * w) * (C ^ 2 - S ^ 2)) =
      κ / 2 * N₀ * ((w * S + s * C - (u * S + v * C)) ^ 2 - a * (u * S + v * C) * (w * S + s * C)) := by
    simp only [θ, u, v, w]
    linear_combination (-N₀ * S ^ 2 * κ * (-a * p₀ + p₀ ^ 2 - 2 * p₀ + 1) / 2) * hs
  refine (hasDerivAt_ratio θ u v w s t hD).congr_deriv ?_
  show θ * ((u * s - v * w) * (C ^ 2 - S ^ 2)) / (w * S + s * C) ^ 2 = _
  rw [key]
  have hD' : w * S + s * C ≠ 0 := hD
  have hg : κm * g = κ / 2 * N₀ * a := by linarith
  show _ = κ / 2 * N₀ * (1 - (u * S + v * C) / (w * S + s * C)) ^ 2 -
      κm * g * ((u * S + v * C) / (w * S + s * C))
  rw [hg]
  field_simp

/-- **(22) 式**：κ = 0（只裂解，水浓度 g）时 p = p₀ e^{−κ₋₁ g t} 满足 dp/dt = −κ₋₁ g p。 -/
theorem sol22 (κm g p₀ t : ℝ) :
    HasDerivAt (fun s => p₀ * exp (-(κm * g) * s)) (-(κm * g) * (p₀ * exp (-(κm * g) * t))) t := by
  have := ((hasDerivAt_id t).const_mul (-(κm * g))).exp.const_mul p₀
  refine this.congr_deriv ?_
  simp
  ring

end TangKiang1956
