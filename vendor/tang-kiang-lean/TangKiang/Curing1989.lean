import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# 唐敖庆、李泽生、孙家钟、汤心颐 1989：一般的 A_aB_b 缩聚反应的固化理论 I、II

原文：中国科学 B 辑 1989 年第 5 期，
* I. 溶胶分数和凝胶化条件，第 449–452 页；
* II. 高分子矩问题，第 453–459 页。

## 第 I 部分
六个"溶胶–凝胶分配公式"(3)–(8)，由它们推出 (9)–(16)，再由 (17)(18) 推出凝胶化条件 (23)。
原文的推导是：(17)−(18) 得 (19)，在 X = Y = 1 处用 L'Hospital 规则得 (20)；
由 (17)(18) 消元得 Y 关于 X 的二次方程 (21)，隐函数求导得 (22)；(22) 代入 (20) 得 (23)。

本文件的处理：
* (21)：从 (17)(18) 与 u X = v Y（u = X^{a−1}Y^b, v = X^aY^{b−1}）直接给出线性组合证书。
* (20)：沿曲线 X ↦ (X, Y(X)) 对 (17)(18) 求导（L'Hospital 步骤等价于此）。
* (22)：对 (21) 沿曲线求导。
* (23)：(20)+(22)+(8) ⇒ (23)，**额外需要非退化条件 P_aa + P_ab ≠ P_bb + P_ba**。
  退化情形下 (22) 给出 Y′ = 1，(20) 变成恒等式，推导不能确定凝胶化条件；原文没有提到这一点。

## 第 II 部分
矩的循环公式 (13) 依赖于分布函数中未知的组合因子，无法从原文给出的信息形式化。
这里验证的是 (13) 之后的纯数学步骤：
* (13) + (21) ⇒ (40)（凝胶点以前 M₁ = 1）及 (41)(42)（M₂ = E/(1−D)）；
* (13) ⇒ (44)(45)：若 M_K = W_K/(1−D)^{2K−3}，则 M_{K+1} = W_{K+1}/(1−D)^{2K−1}，
  W_{K+1} = (2K−3)H W_K + (1−D)(E W_K + F ∂W_K/∂P_aa + I ∂W_K/∂P_bb + J ∂W_K/∂P_ba)。
  关键是恒等式 H = F ∂D/∂P_aa + I ∂D/∂P_bb + J ∂D/∂P_ba（(46) 式的来历，原文未写出）。
* (51) 式（Spouge 的特例）。

独立变量取 P_aa, P_bb, P_ba，P_ab = r P_ba，r = b/a（原文 (2) 式）。
-/

namespace Curing1989

/-! ## 第 I 部分 -/

/-- (9)(10)(11) 式：由 (3)(4)(6) 得 X、Y 用反应程度表示。 -/
theorem eq9_10_11 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (X Y S Paa Pab Pbb Pba Paa' Pab' Pbb' Pba' : ℝ)
    (hX : X ≠ 0) (hY : Y ≠ 0)
    (hd1 : 1 - Paa - Pab ≠ 0) (hd2 : 1 - Pbb - Pba ≠ 0)
    (h3 : S = X ^ a * Y ^ b)
    (h4 : S * ((1 - Paa' - Pab') / (1 - Paa - Pab)) = X ^ (a - 1) * Y ^ b)
    (h6 : S * ((1 - Pbb' - Pba') / (1 - Pbb - Pba)) = X ^ a * Y ^ (b - 1)) :
    X * (1 - Paa' - Pab') = 1 - Paa - Pab ∧ Y * (1 - Pbb' - Pba') = 1 - Pbb - Pba := by
  obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h4 h6
  subst h3
  have hXa : X ^ a ≠ 0 := pow_ne_zero _ hX
  have hYb : Y ^ b ≠ 0 := pow_ne_zero _ hY
  constructor
  · field_simp at h4
    have : X ^ a * Y ^ (b + 1) * (X * (1 - Paa' - Pab') - (1 - Paa - Pab)) = 0 := by
      linear_combination Y ^ (b + 1) * h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero hXa (pow_ne_zero _ hY))
    · linarith
  · field_simp at h6
    have : X ^ (a + 1) * Y ^ b * (Y * (1 - Pbb' - Pba') - (1 - Pbb - Pba)) = 0 := by
      linear_combination X ^ (a + 1) * h6
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hX) hYb)
    · linarith

/-- (14)(15)(16) 式：由 (12)(13)(4)(6)(8) 得 S P′_ab = P_ab X^{2a−1}Y^{2b−1}、
S P′_ba = P_ba X^{2a−1}Y^{2b−1}，从而 a P′_ab = b P′_ba。
（原文 (15) 式印作 X^{2a−1}X^{2b−1}，应为 X^{2a−1}Y^{2b−1}。） -/
theorem eq14_16 (a b S Pab Pba Pab' Pba' ka kb u v : ℝ) (hS : S ≠ 0)
    (h4 : S * ka = u) (h6 : S * kb = v)
    (h12 : S * Pab' = S * Pab * kb * u) (h13 : S * Pba' = S * Pba * ka * v)
    (h8 : a * Pab = b * Pba) :
    S * Pab' = Pab * v * u ∧ S * Pba' = Pba * u * v ∧ a * Pab' = b * Pba' := by
  have e14 : S * Pab' = Pab * v * u := by rw [h12, ← h6]; ring
  have e15 : S * Pba' = Pba * u * v := by rw [h13, ← h4]; ring
  refine ⟨e14, e15, mul_left_cancel₀ hS ?_⟩
  calc S * (a * Pab') = a * (S * Pab') := by ring
    _ = (a * Pab) * v * u := by rw [e14]; ring
    _ = (b * Pba) * u * v := by rw [h8]; ring
    _ = b * (S * Pba') := by rw [e15]; ring
    _ = S * (b * Pba') := by ring

/-- (21) 式左端。 -/
def G21 (Paa Pab Pbb Pba X Y : ℝ) : ℝ :=
  Y ^ 2 * Paa + ((1 - Paa - Pab - X) * Pba - Paa * (1 - Pbb - Pba) + Pab * X) * Y
    + Pbb * X * (1 - Paa - Pab - X) - Pab * (1 - Pbb - Pba) * X

/-- **(21) 式**：由 (17)(18) 消去 X^{a−1}Y^b 与 X^aY^{b−1} 得到 Y 的二次方程。
这里 u, v 只需满足 u X = v Y（对 u = X^{a−1}Y^b, v = X^aY^{b−1} 自动成立）。 -/
theorem eq21 (Paa Pab Pbb Pba X Y u v : ℝ)
    (h17 : X = 1 - Paa - Pab + Paa * u + Pab * v)
    (h18 : Y = 1 - Pbb - Pba + Pbb * v + Pba * u)
    (huv : u * X = v * Y) :
    G21 Paa Pab Pbb Pba X Y = 0 := by
  unfold G21
  linear_combination (-Pbb * X - Pba * Y) * h17 + (Pab * X + Paa * Y) * h18
    + (Pab * Pba - Paa * Pbb) * huv

theorem uv_rel (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (X Y : ℝ) :
    X ^ (a - 1) * Y ^ b * X = X ^ a * Y ^ (b - 1) * Y := by
  obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- (17)(18) ⇒ (21)，以原文的幂次形式陈述。 -/
theorem eq17_18_imp_21 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (Paa Pab Pbb Pba X Y : ℝ)
    (h17 : X = 1 - Paa - Pab + Paa * (X ^ (a - 1) * Y ^ b) + Pab * (X ^ a * Y ^ (b - 1)))
    (h18 : Y = 1 - Pbb - Pba + Pbb * (X ^ a * Y ^ (b - 1)) + Pba * (X ^ (a - 1) * Y ^ b)) :
    G21 Paa Pab Pbb Pba X Y = 0 :=
  eq21 Paa Pab Pbb Pba X Y _ _ h17 h18 (uv_rel a b ha hb X Y)

/-- (21) 在 X = Y = 1 处成立（凝胶点）。 -/
theorem G21_one (Paa Pab Pbb Pba : ℝ) : G21 Paa Pab Pbb Pba 1 1 = 0 := by
  unfold G21; ring

/-- **(22) 式**：若溶胶支 Y(X) 在 X = 1 处可导、Y(1) = 1、且沿此支 (21) 恒成立，则
(dY/dX)_{S=1} = (P_bb + P_ba + P_aaP_bb − P_abP_ba)/(P_aa + P_ab + P_aaP_bb − P_abP_ba)。 -/
theorem eq22 (Paa Pab Pbb Pba y' : ℝ) (Yf : ℝ → ℝ) (hY1 : Yf 1 = 1)
    (hd : HasDerivAt Yf y' 1) (hG : ∀ x, G21 Paa Pab Pbb Pba x (Yf x) = 0)
    (hden : Paa + Pab + Paa * Pbb - Pab * Pba ≠ 0) :
    y' = (Pbb + Pba + Paa * Pbb - Pab * Pba) / (Paa + Pab + Paa * Pbb - Pab * Pba) := by
  have hx := hasDerivAt_id (1 : ℝ)
  have hc : HasDerivAt (fun x => (1 - Paa - Pab - x) * Pba - Paa * (1 - Pbb - Pba) + Pab * x)
      (-Pba + Pab) 1 := by
    have := (((hx.const_sub (1 - Paa - Pab)).mul_const Pba).sub_const
      (Paa * (1 - Pbb - Pba))).add (hx.const_mul Pab)
    refine this.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun x => Pbb * x * (1 - Paa - Pab - x))
      (Pbb * (1 - Paa - Pab - 1) - Pbb * 1) 1 := by
    have := (hx.const_mul Pbb).mul (hx.const_sub (1 - Paa - Pab))
    refine this.congr_deriv ?_
    simp; ring
  have h4 : HasDerivAt (fun x => Pab * (1 - Pbb - Pba) * x) (Pab * (1 - Pbb - Pba)) 1 := by
    simpa using hx.const_mul (Pab * (1 - Pbb - Pba))
  have htot := ((((hd.pow 2).mul_const Paa).add (hc.mul hd)).add h3).sub h4
  have hfun : (fun x => G21 Paa Pab Pbb Pba x (Yf x)) = fun _ => (0 : ℝ) := funext hG
  have htot' : HasDerivAt (fun x => G21 Paa Pab Pbb Pba x (Yf x))
      ((2 : ℕ) * Yf 1 ^ (2 - 1) * y' * Paa +
        ((-Pba + Pab) * Yf 1 + ((1 - Paa - Pab - 1) * Pba - Paa * (1 - Pbb - Pba) + Pab * 1) * y')
        + (Pbb * (1 - Paa - Pab - 1) - Pbb * 1) - Pab * (1 - Pbb - Pba)) 1 := by
    unfold G21
    exact htot
  rw [hfun] at htot'
  have h0 := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).unique htot'
  rw [hY1] at h0
  rw [eq_div_iff hden]
  push_cast at h0
  linear_combination -h0

/-- **(20) 式**：沿溶胶支对 (17)(18) 求导，在 X = Y = 1 处得到
1 − Y′ = (a−1)(P_aa−P_ba) + a(P_ab−P_bb) + [b(P_aa−P_ba) + (b−1)(P_ab−P_bb)] Y′。 -/
theorem eq20 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (Paa Pab Pbb Pba y' : ℝ) (Yf : ℝ → ℝ)
    (hY1 : Yf 1 = 1) (hd : HasDerivAt Yf y' 1)
    (h17 : ∀ x, x = 1 - Paa - Pab + Paa * (x ^ (a - 1) * Yf x ^ b)
      + Pab * (x ^ a * Yf x ^ (b - 1)))
    (h18 : ∀ x, Yf x = 1 - Pbb - Pba + Pbb * (x ^ a * Yf x ^ (b - 1))
      + Pba * (x ^ (a - 1) * Yf x ^ b)) :
    1 - y' = (a - 1) * (Paa - Pba) + a * (Pab - Pbb)
      + (b * (Paa - Pba) + (b - 1) * (Pab - Pbb)) * y' := by
  have hx := hasDerivAt_id (1 : ℝ)
  -- u(x) = x^{a-1} Y^b, v(x) = x^a Y^{b-1}
  have hu := (hx.pow (a - 1)).mul (hd.pow b)
  have hv := (hx.pow a).mul (hd.pow (b - 1))
  simp only [Pi.pow_apply, id, hY1, one_pow, mul_one, one_mul] at hu hv
  have hA := ((hu.const_mul Paa).const_add (1 - Paa - Pab)).add (hv.const_mul Pab)
  have hB := ((hv.const_mul Pbb).const_add (1 - Pbb - Pba)).add (hu.const_mul Pba)
  have e1 : (fun x => 1 - Paa - Pab + Paa * (x ^ (a - 1) * Yf x ^ b)
      + Pab * (x ^ a * Yf x ^ (b - 1))) = id := by
    funext x; exact (h17 x).symm
  have e2 : (fun x => 1 - Pbb - Pba + Pbb * (x ^ a * Yf x ^ (b - 1))
      + Pba * (x ^ (a - 1) * Yf x ^ b)) = Yf := by
    funext x; exact (h18 x).symm
  have hA' : HasDerivAt (fun x => 1 - Paa - Pab + Paa * (x ^ (a - 1) * Yf x ^ b)
      + Pab * (x ^ a * Yf x ^ (b - 1))) _ 1 := hA
  have hB' : HasDerivAt (fun x => 1 - Pbb - Pba + Pbb * (x ^ a * Yf x ^ (b - 1))
      + Pba * (x ^ (a - 1) * Yf x ^ b)) _ 1 := hB
  rw [e1] at hA'
  rw [e2] at hB'
  have k1 := hx.unique hA'
  have k2 := hd.unique hB'
  have ca : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by push_cast [Nat.cast_sub ha]; ring
  have cb : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by push_cast [Nat.cast_sub hb]; ring
  rw [ca, cb] at k1 k2
  linear_combination k1 - k2

/-- 凝胶化条件 (23) 式右端的 D（与第 II 部分 (15) 式相同）。 -/
def Dgel (a b Paa Pab Pbb Pba : ℝ) : ℝ :=
  2 * a * Pab + (a - 1) * Paa + (b - 1) * Pbb + (a + b - 1) * Paa * Pbb - (a + b - 1) * Pab * Pba

/-- **(23) 式**：(20) + (22) + (8) ⇒ 1 = D，前提是 P_aa + P_ab ≠ P_bb + P_ba 且 (22) 的分母非零。 -/
theorem eq23 (a b Paa Pab Pbb Pba y' : ℝ)
    (h20 : 1 - y' = (a - 1) * (Paa - Pba) + a * (Pab - Pbb)
      + (b * (Paa - Pba) + (b - 1) * (Pab - Pbb)) * y')
    (hden : Paa + Pab + Paa * Pbb - Pab * Pba ≠ 0)
    (h22 : y' = (Pbb + Pba + Paa * Pbb - Pab * Pba) / (Paa + Pab + Paa * Pbb - Pab * Pba))
    (h8 : a * Pab = b * Pba) (hnd : Paa + Pab ≠ Pbb + Pba) :
    1 = Dgel a b Paa Pab Pbb Pba := by
  have hy : y' * (Paa + Pab + Paa * Pbb - Pab * Pba) = Pbb + Pba + Paa * Pbb - Pab * Pba := by
    rw [h22]; exact div_mul_cancel₀ _ hden
  have key : (Paa + Pab - Pbb - Pba) * (1 - Dgel a b Paa Pab Pbb Pba) = 0 := by
    unfold Dgel
    linear_combination (Paa + Pab + Paa * Pbb - Pab * Pba) * h20
      + (1 + (b * (Paa - Pba) + (b - 1) * (Pab - Pbb))) * hy
      - (Paa + Pab - Pba - Pbb) * h8
  have hne : Paa + Pab - Pbb - Pba ≠ 0 := by intro h; exact hnd (by linarith)
  have := (mul_eq_zero.mp key).resolve_left hne
  linarith

/-- (24) 式：只有 A–A 反应（P_bb = P_ba = 0, 从而 P_ab = 0）时 (23) 化为 (a−1)P_aa = 1。 -/
theorem eq24 (a b Paa : ℝ) : Dgel a b Paa 0 0 0 = (a - 1) * Paa := by
  unfold Dgel; ring

/-- (25) 式：只有 A–B 反应（P_aa = P_bb = 0）时，1 = D 等价于
(1 − aP_ab)(1 − bP_ba) = (a−1)(b−1)P_abP_ba（利用 aP_ab = bP_ba）。 -/
theorem eq25 (a b Pab Pba : ℝ) (h8 : a * Pab = b * Pba) :
    (1 = Dgel a b 0 Pab 0 Pba) ↔ (1 - a * Pab) * (1 - b * Pba) = (a - 1) * (b - 1) * Pab * Pba := by
  unfold Dgel
  constructor
  · intro h; linear_combination h + h8
  · intro h; linear_combination h - h8

/-! ## 第 II 部分 -/

section PartII

variable (a b r : ℝ)

/-- (15) 式 D，P_ab = r P_ba。 -/
def D (Paa Pbb Pba : ℝ) : ℝ :=
  2 * a * (r * Pba) + (a - 1) * Paa + (b - 1) * Pbb + (a + b - 1) * Paa * Pbb
    - (a + b - 1) * (r * Pba) * Pba
/-- (16) 式。 -/
def E (Paa Pbb Pba : ℝ) : ℝ := 1 + Paa + Pbb + Paa * Pbb - (r * Pba) * Pba
/-- (17) 式。 -/
def F (Paa Pbb Pba : ℝ) : ℝ := Paa * ((1 - Paa) * (1 + Pbb) - (r * Pba) * (1 - Pba) - r * Pba)
/-- (18) 式。 -/
def I (Paa Pbb Pba : ℝ) : ℝ := Pbb * ((1 - Pbb) * (1 + Paa) - Pba * (1 - r * Pba) - Pba)
/-- (19) 式。 -/
def J (Paa Pbb Pba : ℝ) : ℝ := Pba * ((1 - r * Pba) * (1 - Pba) - Paa * Pbb)
/-- (46) 式。 -/
def H (Paa Pbb Pba : ℝ) : ℝ :=
  F r Paa Pbb Pba * (a - 1 + (a + b - 1) * Pbb) + I r Paa Pbb Pba * (b - 1 + (a + b - 1) * Paa)
    + 2 * J r Paa Pbb Pba * (b - (a + b - 1) * (r * Pba))

theorem D_deriv_aa (Paa Pbb Pba : ℝ) :
    HasDerivAt (fun y => D a b r y Pbb Pba) ((a - 1) + (a + b - 1) * Pbb) Paa := by
  have := ((hasDerivAt_id Paa).const_mul ((a - 1) + (a + b - 1) * Pbb)).const_add
    (2 * a * (r * Pba) + (b - 1) * Pbb - (a + b - 1) * (r * Pba) * Pba)
  refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro y; simp only [D, id]; ring

theorem D_deriv_bb (Paa Pbb Pba : ℝ) :
    HasDerivAt (fun y => D a b r Paa y Pba) ((b - 1) + (a + b - 1) * Paa) Pbb := by
  have := ((hasDerivAt_id Pbb).const_mul ((b - 1) + (a + b - 1) * Paa)).const_add
    (2 * a * (r * Pba) + (a - 1) * Paa - (a + b - 1) * (r * Pba) * Pba)
  refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro y; simp only [D, id]; ring

theorem D_deriv_ba (Paa Pbb Pba : ℝ) :
    HasDerivAt (fun y => D a b r Paa Pbb y) (2 * a * r - 2 * (a + b - 1) * r * Pba) Pba := by
  have h1 := (hasDerivAt_id Pba).const_mul (2 * a * r)
  have h2 := ((hasDerivAt_id Pba).pow 2).const_mul ((a + b - 1) * r)
  have := (h1.sub h2).const_add ((a - 1) * Paa + (b - 1) * Pbb + (a + b - 1) * Paa * Pbb)
  refine (this.congr_deriv (by simp; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall ?_)
  intro y; simp only [D, id, Pi.sub_apply, Pi.pow_apply]; ring

/-- **(46) 式的来历**：H = F ∂D/∂P_aa + I ∂D/∂P_bb + J ∂D/∂P_ba（需 a r = b）。 -/
theorem H_eq (Paa Pbb Pba : ℝ) (har : a * r = b) :
    H a b r Paa Pbb Pba = F r Paa Pbb Pba * ((a - 1) + (a + b - 1) * Pbb)
      + I r Paa Pbb Pba * ((b - 1) + (a + b - 1) * Paa)
      + J r Paa Pbb Pba * (2 * a * r - 2 * (a + b - 1) * r * Pba) := by
  unfold H
  rw [← har]
  ring

/-- **(13) ⇒ (44)(45)**：若 M = V/(1−D)^m，则循环公式 (13) 给出
(E M + F ∂M/∂P_aa + I ∂M/∂P_bb + J ∂M/∂P_ba)/(1 − D)
  = [m H V + (1−D)(E V + F V_aa + I V_bb + J V_ba)]/(1−D)^{m+2}。
取 m = 2K − 3 即得 (44)(45)（系数 m = 2(K+1) − 5）。 -/
theorem recursion_closure (m : ℕ) (har : a * r = b) (V : ℝ → ℝ → ℝ → ℝ)
    (Paa Pbb Pba Va Vb Vc Ma Mb Mc : ℝ)
    (hVa : HasDerivAt (fun y => V y Pbb Pba) Va Paa)
    (hVb : HasDerivAt (fun y => V Paa y Pba) Vb Pbb)
    (hVc : HasDerivAt (fun y => V Paa Pbb y) Vc Pba)
    (hD : 1 - D a b r Paa Pbb Pba ≠ 0)
    (hMa : HasDerivAt (fun y => V y Pbb Pba / (1 - D a b r y Pbb Pba) ^ m) Ma Paa)
    (hMb : HasDerivAt (fun y => V Paa y Pba / (1 - D a b r Paa y Pba) ^ m) Mb Pbb)
    (hMc : HasDerivAt (fun y => V Paa Pbb y / (1 - D a b r Paa Pbb y) ^ m) Mc Pba) :
    (E r Paa Pbb Pba * (V Paa Pbb Pba / (1 - D a b r Paa Pbb Pba) ^ m)
        + F r Paa Pbb Pba * Ma + I r Paa Pbb Pba * Mb + J r Paa Pbb Pba * Mc)
      / (1 - D a b r Paa Pbb Pba)
      = (m * H a b r Paa Pbb Pba * V Paa Pbb Pba + (1 - D a b r Paa Pbb Pba) *
          (E r Paa Pbb Pba * V Paa Pbb Pba + F r Paa Pbb Pba * Va + I r Paa Pbb Pba * Vb
            + J r Paa Pbb Pba * Vc)) / (1 - D a b r Paa Pbb Pba) ^ (m + 2) := by
  have hDm : (1 - D a b r Paa Pbb Pba) ^ m ≠ 0 := pow_ne_zero _ hD
  have qa := hVa.div (((D_deriv_aa a b r Paa Pbb Pba).const_sub 1).pow m) hDm
  have qb := hVb.div (((D_deriv_bb a b r Paa Pbb Pba).const_sub 1).pow m) hDm
  have qc := hVc.div (((D_deriv_ba a b r Paa Pbb Pba).const_sub 1).pow m) hDm
  rw [hMa.unique qa, hMb.unique qb, hMc.unique qc, H_eq a b r Paa Pbb Pba har]
  rcases m with _ | k
  · simp
    field_simp
  · simp only [Nat.add_sub_cancel, Pi.pow_apply]
    field_simp
    ring

/-- (21) 式凝胶点以前的零次矩 M₀ = 1 − a(P_aa+P_ab)/2 − b(P_bb+P_ba)/2。 -/
noncomputable def M0 (Paa Pbb Pba : ℝ) : ℝ := 1 - a * (Paa + r * Pba) / 2 - b * (Pbb + Pba) / 2

/-- **(40) 式（凝胶点以前）**：循环公式 (13) 作用于 M₀ 给出 M₁ = 1。
M₀ 的三个偏导数分别是 −a/2, −b/2, −(ar+b)/2（见 `M0_derivs`）。 -/
theorem eq40 (Paa Pbb Pba : ℝ) (har : a * r = b) (hD : 1 - D a b r Paa Pbb Pba ≠ 0) :
    (E r Paa Pbb Pba * M0 a b r Paa Pbb Pba + F r Paa Pbb Pba * (-a / 2)
      + I r Paa Pbb Pba * (-b / 2) + J r Paa Pbb Pba * (-(a * r + b) / 2))
      / (1 - D a b r Paa Pbb Pba) = 1 := by
  rw [div_eq_one_iff_eq hD]
  unfold E F I J M0 D
  rw [← har]
  ring

theorem M0_derivs (Paa Pbb Pba : ℝ) :
    HasDerivAt (fun y => M0 a b r y Pbb Pba) (-a / 2) Paa ∧
    HasDerivAt (fun y => M0 a b r Paa y Pba) (-b / 2) Pbb ∧
    HasDerivAt (fun y => M0 a b r Paa Pbb y) (-(a * r + b) / 2) Pba := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_id Paa).const_mul (-a / 2)).const_add (1 - a * (r * Pba) / 2 - b * (Pbb + Pba) / 2)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y; simp only [M0, id]; ring
  · have := ((hasDerivAt_id Pbb).const_mul (-b / 2)).const_add (1 - a * (Paa + r * Pba) / 2 - b * Pba / 2)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y; simp only [M0, id]; ring
  · have := ((hasDerivAt_id Pba).const_mul (-(a * r + b) / 2)).const_add (1 - a * Paa / 2 - b * Pbb / 2)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y; simp only [M0, id]; ring

/-- **(41)(42) 式（凝胶点以前）**：M₁ ≡ 1（偏导为 0）代入 (13) 得 M₂ = E/(1−D)。 -/
theorem eq41 (Paa Pbb Pba : ℝ) :
    (E r Paa Pbb Pba * 1 + F r Paa Pbb Pba * 0 + I r Paa Pbb Pba * 0 + J r Paa Pbb Pba * 0)
      / (1 - D a b r Paa Pbb Pba) = E r Paa Pbb Pba / (1 - D a b r Paa Pbb Pba) := by
  ring

end PartII

/-- **(51) 式**（Spouge 的特例）：P_aa = P_bb = 0 时，凝胶点以前
DP_w = V₂/(D⁰ − D) = (1 − P_abP_ba)/[(1 − aP_ab)² − (a−1)(b−1)P_abP_ba]（用到 aP_ab = bP_ba）。 -/
theorem eq51 (a b Pab Pba : ℝ) (h8 : a * Pab = b * Pba) :
    (1 + 0 + 0 + 0 * 0 - Pab * Pba) / (1 - Dgel a b 0 Pab 0 Pba) =
      (1 - Pab * Pba) / ((1 - a * Pab) ^ 2 - (a - 1) * (b - 1) * Pab * Pba) := by
  congr 1
  · ring
  · unfold Dgel
    linear_combination (-(a * Pab)) * h8

/-- (52)(53) 式：凝胶化条件 D⁰ − D = 0 与第 I 部分 (23) 式是同一个条件。 -/
theorem eq53 (a b r Paa Pbb Pba : ℝ) :
    D a b r Paa Pbb Pba = Dgel a b Paa (r * Pba) Pbb Pba := by
  unfold D Dgel; ring

end Curing1989
