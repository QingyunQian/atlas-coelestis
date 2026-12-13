import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum

/-!
# 唐敖庆的加聚、凝胶化与溶胶–凝胶分配理论（据两篇综述）

**依据（二手文献）**
* [T05] 汤心颐，《统计理论在高分子反应中的应用》，高分子通报 2005 年第 4 期，42–50 页。
  它介绍"高分子缩聚、加聚和交联反应的统计理论"（唐敖庆、沈家骢、汤心颐、陈欣芳、颜德岳，
  国家自然科学二等奖，1989）。
* [YS89] 杨梅林、沈家骢，《加聚反应微观动力学》，高分子通报 1989 年第 2 期。
  该文 (4)–(8) 式转述唐敖庆 1962 年给出的加聚动力学方程组通解，并说"容易证明"其为严格解。

唐敖庆的原始文献（中国科学 1963, 11: 605；1961 年高分子学术会议专刊 163 页；
《高分子反应统计理论》第三章）本次未能取得。下面的陈述按 [T05] 的式号转录。

## 1. 非线型缩聚的凝胶化与凝胶化范围（[T05] (1)–(10) 式，同心环模型）
## 2. 自由基加聚活性链分布（[T05] (11)–(22)、(30)–(34) 式；[YS89] (4)–(8) 式）
核心定理：对任意给定的 α(t)（α′ = k_pM）、Φ(t)（Φ′ = ρ）和连续的引发速率 V(τ)，
  P_{m+1}(t) = e^{−Φ(t)} ∫₀ᵗ (α(t) − α(τ))^m/m! · e^{Φ(τ)} V(τ) dτ
满足 (15)(16) 式：P₁′ + ρP₁ = V，P_{m+1}′ + ρP_{m+1} = k_pM·P_m。
（ρ = k_pM + k_t + k_t′ΣP_j 本身依赖于解，定理对任意 ρ 成立，所以给出的是自洽表示。）
## 3. 溶胶–凝胶分配（[T05] (36)–(50) 式）

## [T05] 的排印问题（形式化时发现）
* (5) 式印作 (p_A)_c = (2r_A)^{1/2}，由 (4) 式应为 (2r_A)^{−1/2}。
* (18)–(21) 式中的 [α(t) − α(t)] 应为 [α(t) − α(τ)]（见 (22) 式）。
* (14) 式求和号下印作 j > i，(23) 式印作 j < i；后者正确。
* (45) 式右端指数印作 b，与 (43) 式对照应为 b − 1；按 b 则 (45) 与 (44) 联立推出 p′_B = p_B。
-/

open Real Finset intervalIntegral
open scoped Nat

namespace Polyaddition

/-! ## 1. 凝胶化条件与凝胶化范围 -/

/-- (1)–(3) 式：M^{(i+2)} = M^{(i)} p_A (b−1) p_B (a−1)，临界条件 M^{(i+2)} = M^{(i)} 给出
p_A p_B (a−1)(b−1) = 1。 -/
theorem eq3 (a b pA pB M0 M2 : ℝ) (hM : M0 ≠ 0)
    (h1 : M2 = M0 * pA * (b - 1) * pB * (a - 1)) (h2 : M2 / M0 = 1) :
    pA * pB * (a - 1) * (b - 1) = 1 := by
  rw [div_eq_one_iff_eq hM, h1] at h2
  have := mul_left_cancel₀ hM (by linear_combination h2 : M0 * (pA * pB * (a - 1) * (b - 1)) = M0 * 1)
  linarith

/-- (4) 式：p_B = r_A p_A 时，(3) 化为 (a−1)(b−1) r_A p_A² = 1。 -/
theorem eq4 (a b pA rA : ℝ) (h3 : pA * (rA * pA) * (a - 1) * (b - 1) = 1) :
    (a - 1) * (b - 1) * rA * pA ^ 2 = 1 := by linear_combination h3

/-- (5) 式（更正）：a = 2, b = 3 时临界反应程度 (p_A)_c = (2r_A)^{−1/2} 满足 (4) 式。 -/
theorem eq5 (rA : ℝ) (hr : 0 < rA) :
    (2 - 1) * (3 - 1) * rA * (1 / √(2 * rA)) ^ 2 = 1 := by
  have h : (2 : ℝ) * rA ≠ 0 := by positivity
  have e : (1 / √(2 * rA)) ^ 2 = 1 / (2 * rA) := by
    rw [div_pow, one_pow, sq_sqrt (by positivity)]
  rw [e]
  norm_num
  field_simp

/-- **(6)–(10) 式：凝胶化范围**。K = (a−1)(b−1) > 0，r_A > 0，最大反应程度
(p_A)_m = min(1, 1/r_A)（(6)(7) 式）。存在不超过 (p_A)_m 的临界反应程度
当且仅当 1/K ≤ r_A ≤ K。 -/
theorem gel_range (K rA : ℝ) (hK : 0 < K) (hr : 0 < rA) :
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ p ≤ 1 / rA ∧ K * rA * p ^ 2 = 1) ↔ (1 / K ≤ rA ∧ rA ≤ K) := by
  constructor
  · rintro ⟨p, hp, hp1, hpr, heq⟩
    have hrp : rA * p ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hpr hr.le
      rwa [mul_one_div_cancel hr.ne'] at this
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
    have hKr : 0 ≤ K * rA := by positivity
    constructor
    · rw [div_le_iff₀ hK]
      have := mul_le_mul_of_nonneg_left hp2 hKr
      linarith
    · have hq : (rA * p) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hrp
      have := mul_le_mul_of_nonneg_left hq hK.le
      have e : rA = K * (rA * p) ^ 2 := by linear_combination (-rA) * heq
      linarith
  · rintro ⟨h1, h2⟩
    have hKr : 0 < K * rA := by positivity
    have h1' : 1 ≤ K * rA := by
      rw [div_le_iff₀ hK] at h1; linarith
    refine ⟨1 / √(K * rA), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one (sqrt_pos.mpr hKr)]
      calc (1 : ℝ) = √1 := sqrt_one.symm
        _ ≤ √(K * rA) := sqrt_le_sqrt h1'
    · rw [div_le_div_iff₀ (sqrt_pos.mpr hKr) hr, one_mul, one_mul]
      calc rA = √(rA ^ 2) := (sqrt_sq hr.le).symm
        _ ≤ √(K * rA) := sqrt_le_sqrt (by nlinarith)
    · rw [div_pow, sq_sqrt hKr.le]
      field_simp

/-! ## 2. 自由基加聚：活性链分布 -/

section Distribution

variable (α Φ V : ℝ → ℝ)

/-- 被积函数中的 e^{Φ(τ)} V(τ)。 -/
noncomputable def hfun (τ : ℝ) : ℝ := exp (Φ τ) * V τ

/-- 辅助积分 H_j(t) = ∫₀ᵗ (−α(τ))^j/j! · e^{Φ(τ)}V(τ) dτ。 -/
noncomputable def Hint (j : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (-α τ) ^ j / (j ! : ℝ) * hfun Φ V τ

/-- 展开形式 F_m(t) = Σ_k α(t)^k/k! · H_{m−k}(t)。 -/
noncomputable def Fsum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), α t ^ k / (k ! : ℝ) * Hint α Φ V (m - k) t

/-- **活性链分布 (21)(22) 式 / [YS89] (4) 式**：P_{m+1}(t)（下标平移：`Pdist m` 是 (m+1) 聚体）。 -/
noncomputable def Pdist (m : ℕ) (t : ℝ) : ℝ :=
  exp (-Φ t) * ∫ τ in (0 : ℝ)..t, (α t - α τ) ^ m / (m ! : ℝ) * hfun Φ V τ

/-- 指数级数的有限形式：Σ_k x^k/k! · y^{m−k}/(m−k)! = (x+y)^m/m!。 -/
theorem sum_pow_div_fact (x y : ℝ) (m : ℕ) :
    ∑ k ∈ range (m + 1), x ^ k / (k ! : ℝ) * (y ^ (m - k) / ((m - k) ! : ℝ)) =
      (x + y) ^ m / (m ! : ℝ) := by
  rw [add_pow, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hc : ((m.choose k : ℕ) : ℝ) * (k ! : ℝ) * ((m - k) ! : ℝ) = (m ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((m - k) ! : ℝ) ≠ 0 := by positivity
  have h3 : (m ! : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hc]
  ring

variable {α Φ V}
variable {g ρ : ℝ → ℝ}

theorem hfun_cont (hΦ : ∀ t, HasDerivAt Φ (ρ t) t) (hV : Continuous V) :
    Continuous (hfun Φ V) := by
  have hc : Continuous Φ := continuous_iff_continuousAt.mpr fun t => (hΦ t).continuousAt
  exact (continuous_exp.comp hc).mul hV

theorem integrand_cont (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (j : ℕ) :
    Continuous fun τ => (-α τ) ^ j / (j ! : ℝ) * hfun Φ V τ := by
  have hc : Continuous α := continuous_iff_continuousAt.mpr fun t => (hα t).continuousAt
  exact ((hc.neg.pow j).div_const _).mul (hfun_cont hΦ hV)

theorem Hint_deriv (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (j : ℕ) (t : ℝ) :
    HasDerivAt (Hint α Φ V j) ((-α t) ^ j / (j ! : ℝ) * hfun Φ V t) t :=
  ((integrand_cont hα hΦ hV j).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- 展开形式与原文积分形式一致：F_m(t) = ∫₀ᵗ (α(t)−α(τ))^m/m! · e^{Φ(τ)}V(τ) dτ。 -/
theorem Fsum_eq (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (m : ℕ) (t : ℝ) :
    Fsum α Φ V m t = ∫ τ in (0 : ℝ)..t, (α t - α τ) ^ m / (m ! : ℝ) * hfun Φ V τ := by
  have hfun_eq : (fun τ => (α t - α τ) ^ m / (m ! : ℝ) * hfun Φ V τ) =
      fun τ => ∑ k ∈ range (m + 1),
        α t ^ k / (k ! : ℝ) * ((-α τ) ^ (m - k) / ((m - k) ! : ℝ) * hfun Φ V τ) := by
    funext τ
    rw [sub_eq_add_neg, ← sum_pow_div_fact, sum_mul]
    refine sum_congr rfl fun k _ => by ring
  rw [hfun_eq, intervalIntegral.integral_finsetSum]
  · unfold Fsum Hint
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro k _
    exact ((integrand_cont hα hΦ hV (m - k)).const_smul (α t ^ k / (k ! : ℝ))).intervalIntegrable _ _

theorem Fsum_deriv_zero (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (t : ℝ) :
    HasDerivAt (Fsum α Φ V 0) (hfun Φ V t) t := by
  have := Hint_deriv hα hΦ hV 0 t
  unfold Fsum
  simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, Nat.sub_zero] at this ⊢
  exact this

theorem Fsum_deriv_succ (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (n : ℕ) (t : ℝ) :
    HasDerivAt (Fsum α Φ V (n + 1)) (g t * Fsum α Φ V n t) t := by
  have hterm : ∀ k ∈ range (n + 1 + 1), HasDerivAt
      (fun s => α s ^ k / (k ! : ℝ) * Hint α Φ V (n + 1 - k) s)
      ((k : ℝ) * α t ^ (k - 1) * g t / (k ! : ℝ) * Hint α Φ V (n + 1 - k) t
        + α t ^ k / (k ! : ℝ) * ((-α t) ^ (n + 1 - k) / ((n + 1 - k) ! : ℝ) * hfun Φ V t)) t := by
    intro k _
    exact (((hα t).pow k).div_const _).mul (Hint_deriv hα hΦ hV _ t)
  have hs := HasDerivAt.fun_sum hterm
  unfold Fsum
  refine (hs.congr_deriv ?_)
  rw [sum_add_distrib]
  -- 第二部分：(α − α)^{n+1}/(n+1)! = 0
  have h2 : ∑ k ∈ range (n + 1 + 1),
      α t ^ k / (k ! : ℝ) * ((-α t) ^ (n + 1 - k) / ((n + 1 - k) ! : ℝ) * hfun Φ V t) = 0 := by
    have := sum_pow_div_fact (α t) (-α t) (n + 1)
    rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero n), zero_div] at this
    calc _ = (∑ k ∈ range (n + 1 + 1),
          α t ^ k / (k ! : ℝ) * ((-α t) ^ (n + 1 - k) / ((n + 1 - k) ! : ℝ))) * hfun Φ V t := by
            rw [sum_mul]; refine sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [this, zero_mul]
  rw [h2, add_zero, sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]
  simp only [Nat.sub_zero, Nat.add_sub_add_right]
  push_cast
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **(15) 式**：P₁′ + ρ P₁ = V。 -/
theorem eq15 (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (t : ℝ) :
    HasDerivAt (Pdist α Φ V 0) (V t - ρ t * Pdist α Φ V 0 t) t := by
  have hF := Fsum_deriv_zero hα hΦ hV t
  have hE := ((hΦ t).neg).exp
  have heq : Pdist α Φ V 0 = fun s => exp (-Φ s) * Fsum α Φ V 0 s := by
    funext s; unfold Pdist; rw [Fsum_eq hα hΦ hV]
  rw [heq]
  refine (hE.mul hF).congr_deriv ?_
  unfold hfun
  simp only [Pi.neg_apply]
  rw [show exp (-Φ t) * (exp (Φ t) * V t) = V t by rw [← mul_assoc, ← exp_add]; simp]
  ring

/-- **(16) 式**：P_{m+1}′ + ρ P_{m+1} = k_pM · P_m（m ≥ 1；这里 g = k_pM）。 -/
theorem eq16 (hα : ∀ t, HasDerivAt α (g t) t) (hΦ : ∀ t, HasDerivAt Φ (ρ t) t)
    (hV : Continuous V) (n : ℕ) (t : ℝ) :
    HasDerivAt (Pdist α Φ V (n + 1)) (g t * Pdist α Φ V n t - ρ t * Pdist α Φ V (n + 1) t) t := by
  have hF := Fsum_deriv_succ hα hΦ hV n t
  have hE := ((hΦ t).neg).exp
  have heq : ∀ m, Pdist α Φ V m = fun s => exp (-Φ s) * Fsum α Φ V m s := by
    intro m; funext s; unfold Pdist; rw [Fsum_eq hα hΦ hV]
  rw [heq (n + 1), heq n]
  refine (hE.mul hF).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- (22) 式的改写：若 Φ = α + Ψ 且 1 − p = e^{−Ψ}，则
e^{−Φ(t)} e^{Φ(τ)} = (1 − p(t)) e^{−(α(t)−α(τ))}/(1 − p(τ))。 -/
theorem eq22_factor (a_t a_τ ψ_t ψ_τ : ℝ) :
    exp (-(a_t + ψ_t)) * exp (a_τ + ψ_τ) = exp (-ψ_t) * exp (-(a_t - a_τ)) / exp (-ψ_τ) := by
  rw [div_eq_mul_inv, ← exp_neg, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

end Distribution

/-- **(30) 式（瞬间引发、无终止）**：P_{m+1} = N₀ α^m e^{−α}/m! 满足
P₁′ = −k_pM P₁，P_{m+1}′ = k_pM (P_m − P_{m+1})。 -/
theorem eq30 (N₀ : ℝ) {α g : ℝ → ℝ} (hα : ∀ t, HasDerivAt α (g t) t) (t : ℝ) :
    HasDerivAt (fun s => N₀ * α s ^ 0 * exp (-α s) / (0 ! : ℝ))
      (-g t * (N₀ * α t ^ 0 * exp (-α t) / (0 ! : ℝ))) t ∧
    ∀ n : ℕ, HasDerivAt (fun s => N₀ * α s ^ (n + 1) * exp (-α s) / ((n + 1) ! : ℝ))
      (g t * (N₀ * α t ^ n * exp (-α t) / (n ! : ℝ)
        - N₀ * α t ^ (n + 1) * exp (-α t) / ((n + 1) ! : ℝ))) t := by
  have hE := ((hα t).neg).exp
  constructor
  · have := (hE.const_mul N₀).div_const (0 ! : ℝ)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)).congr_deriv ?_
    simp
    ring
  · intro n
    have := ((((hα t).pow (n + 1)).const_mul N₀).mul hE).div_const ((n + 1) ! : ℝ)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]
    rw [Nat.factorial_succ]
    push_cast
    have hk : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **(32)–(34) 式（逐步引发）**：N(τ) = N₀(1 − e^{−Kα(τ)}) 满足
dN/dτ = K·k_pM·(N₀ − N) = k_i M (N₀ − N)（K = k_i/k_p，α′ = k_pM）。 -/
theorem eq34 (N₀ K : ℝ) {α g : ℝ → ℝ} (hα : ∀ t, HasDerivAt α (g t) t) (t : ℝ) :
    HasDerivAt (fun s => N₀ * (1 - exp (-(K * α s))))
      (K * g t * (N₀ - N₀ * (1 - exp (-(K * α t))))) t := by
  have := ((((hα t).const_mul K).neg.exp).const_sub 1).const_mul N₀
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-! ## 3. 溶胶–凝胶分配 -/

/-- (39) 式：Σ_l C(a,l) p^l (1−p)^{a−l} x^l = (1 − p + p x)^a（x 为条件概率）。 -/
theorem eq39 (a : ℕ) (p x : ℝ) :
    ∑ l ∈ range (a + 1), (a.choose l : ℝ) * p ^ l * (1 - p) ^ (a - l) * x ^ l =
      (1 - p + p * x) ^ a := by
  rw [show 1 - p + p * x = p * x + (1 - p) by ring, add_pow]
  refine sum_congr rfl fun l _ => by ring

/-- (42) 式：Σ_l (a−l) C(a,l) p^l (1−p)^{a−l} x^l = a (1−p)(1 − p + p x)^{a−1}。 -/
theorem eq42 (n : ℕ) (p x : ℝ) :
    ∑ l ∈ range (n + 1 + 1), ((n + 1 - l : ℕ) : ℝ) * ((n + 1).choose l : ℝ) * p ^ l
        * (1 - p) ^ (n + 1 - l) * x ^ l =
      (n + 1 : ℝ) * (1 - p) * (1 - p + p * x) ^ n := by
  rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul,
    add_zero, ← eq39, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hc : ((n.choose l : ℕ) : ℝ) * (n + 1) = ((n + 1).choose l : ℝ) * ((n + 1 - l : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n l
  rw [show n + 1 - l = (n - l) + 1 by omega, pow_succ]
  rw [show n + 1 - l = (n - l) + 1 by omega] at hc
  linear_combination (-(p ^ l * ((1 - p) ^ (n - l) * (1 - p)) * x ^ l)) * hc

/-- (38)–(40) 式：溶胶中 A_a 链节数的两种算法相等 ⇒ S_A = (1 − p_A + p_A u)^a。 -/
theorem eq40 (a : ℕ) (NA SA pA u : ℝ) (hN : NA ≠ 0)
    (h : NA * SA = NA * ∑ l ∈ range (a + 1), (a.choose l : ℝ) * pA ^ l * (1 - pA) ^ (a - l) * u ^ l) :
    SA = (1 - pA + pA * u) ^ a := by
  rw [eq39] at h
  exact mul_left_cancel₀ hN h

/-- (41)–(43) 式：溶胶中未反应 A 基数的两种算法相等 ⇒
S_A (1 − p′_A)/(1 − p_A) = (1 − p_A + p_A u)^{a−1}。 -/
theorem eq43 (n : ℕ) (NA SA pA pA' u : ℝ) (hN : NA ≠ 0) (hp : 1 - pA ≠ 0)
    (h : (n + 1 : ℝ) * NA * SA * (1 - pA') = NA * ∑ l ∈ range (n + 1 + 1),
      ((n + 1 - l : ℕ) : ℝ) * ((n + 1).choose l : ℝ) * pA ^ l * (1 - pA) ^ (n + 1 - l) * u ^ l) :
    SA * (1 - pA') / (1 - pA) = (1 - pA + pA * u) ^ n := by
  rw [eq42] at h
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hp]
  have := mul_left_cancel₀ (mul_ne_zero hn hN)
    (by linear_combination h : ((n + 1 : ℝ) * NA) * (SA * (1 - pA')) =
      ((n + 1 : ℝ) * NA) * ((1 - pA + pA * u) ^ n * (1 - pA)))
  exact this

/-- 由 (40)(43) 得 w = 1 − p_A + p_A u = (1 − p_A)/(1 − p′_A)（w ≠ 0）。 -/
theorem w_eq (n : ℕ) (SA pA pA' w : ℝ) (hw : w ≠ 0) (hp : 1 - pA ≠ 0) (hp' : 1 - pA' ≠ 0)
    (h40 : SA = w ^ (n + 1)) (h43 : SA * (1 - pA') / (1 - pA) = w ^ n) :
    w = (1 - pA) / (1 - pA') := by
  rw [h40, div_eq_iff hp, pow_succ] at h43
  have hwn : w ^ n ≠ 0 := pow_ne_zero _ hw
  rw [eq_div_iff hp']
  have := mul_left_cancel₀ hwn (by linear_combination h43 : w ^ n * (w * (1 - pA')) = w ^ n * (1 - pA))
  exact this

/-- **(48)–(50) 式（A₂–B₃）**。q_A = p′_A, q_B = p′_B。由 (48)(49) 定义 p_A, p_B，
w = (1−p_A)/(1−q_A), z = (1−p_B)/(1−q_B)，则 a = 2, b = 3 的分配方程
w = 1 − p_A + p_A z², z = 1 − p_B + p_B w 成立，且 S_A = w², S_B = z³ 给出 (50) 式。 -/
theorem eq48_50 (qA qB : ℝ) (h1 : 1 - qA ≠ 0) (h2 : 1 - qB ≠ 0)
    (hD : 1 - 2 * qA * qB + qB ^ 2 * qA ≠ 0) (hE : 1 - qA * qB ≠ 0) :
    let pA := (1 - 2 * qA * qB + qB ^ 2 * qA ^ 2) / (1 - 2 * qA * qB + qB ^ 2 * qA)
    let pB := (1 - 2 * qA * qB + qB ^ 2 * qA) / (1 - qA * qB)
    let w := (1 - pA) / (1 - qA)
    let z := (1 - pB) / (1 - qB)
    w = 1 - pA + pA * z ^ 2 ∧ z = 1 - pB + pB * w ∧
    w ^ 2 = (qA * qB ^ 2 / (1 - 2 * qA * qB + qA * qB ^ 2)) ^ 2 ∧
    z ^ 3 = (qA * qB / (1 - qA * qB)) ^ 3 := by
  intro pA pB w z
  have hD' : 1 - 2 * qA * qB + qA * qB ^ 2 ≠ 0 := by intro h; apply hD; linear_combination h
  have hw : w = qA * qB ^ 2 / (1 - 2 * qA * qB + qA * qB ^ 2) := by
    simp only [w, pA]
    rw [div_eq_div_iff h1 (by intro h; apply hD; linear_combination h)]
    field_simp
    ring
  have hz : z = qA * qB / (1 - qA * qB) := by
    simp only [z, pB]
    rw [div_eq_div_iff h2 hE]
    field_simp
    ring
  refine ⟨?_, ?_, by rw [hw], by rw [hz]⟩
  · rw [hw, hz]
    simp only [pA]
    rw [show (1 : ℝ) - 2 * qA * qB + qB ^ 2 * qA = 1 - 2 * qA * qB + qA * qB ^ 2 by ring]
    generalize hDg : (1 : ℝ) - 2 * qA * qB + qA * qB ^ 2 = D at hD' ⊢
    field_simp
    rw [← hDg]
    ring
  · rw [hw, hz]
    simp only [pB]
    rw [show (1 : ℝ) - 2 * qA * qB + qB ^ 2 * qA = 1 - 2 * qA * qB + qA * qB ^ 2 by ring]
    generalize hDg : (1 : ℝ) - 2 * qA * qB + qA * qB ^ 2 = D at hD' ⊢
    field_simp
    rw [← hDg]
    ring

end Polyaddition
