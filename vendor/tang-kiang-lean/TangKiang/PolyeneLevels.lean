import TangKiang.Polyene
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-!
# 原文 (7)、(8) 式：多烯烃能级

原文第 50–51 页：
* (7) 式：g_n(2 cos θ) = sin((n+1)θ) / sin θ；
* (8) 式：多烯烃 n 个 π 电子分子轨道能级 e_p = α + 2β cos(pπ/(n+1))，p = 1, …, n。

这里验证数学部分：x_p = 2 cos(pπ/(n+1))（p = 1…n）是 g_n 的 n 个互不相同的根，
而 g_n 首一、次数为 n，所以 g_n = ∏ (x − x_p)，即直链 Hückel 矩阵的全部本征值。
e = α + xβ 的化学解释不在 Lean 验证范围内。
-/

open Polynomial Real

namespace TangKiang

/-- **原文 (7) 式**（去分母形式）：g_n(2cos θ)·sin θ = sin((n+1)θ)。 -/
theorem g_eval_two_cos (θ : ℝ) : ∀ n : ℕ,
    (g ℝ n).eval (2 * cos θ) * sin θ = sin ((n + 1) * θ)
  | 0 => by simp
  | 1 => by
    simp only [g_one, eval_X, Nat.cast_one, one_add_one_eq_two, sin_two_mul]
    ring
  | (n + 2) => by
    rw [g_succ_succ, eval_sub, eval_mul, eval_X, sub_mul, mul_assoc,
      g_eval_two_cos θ (n + 1), g_eval_two_cos θ n]
    have e1 : ((n + 2 : ℕ) : ℝ) + 1 = ((n : ℝ) + 2) + 1 := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [e1, e2, show ((n : ℝ) + 2 + 1) * θ = (n + 2) * θ + θ by ring,
      show ((n : ℝ) + 1) * θ = (n + 2) * θ - θ by ring, sin_add, sin_sub]
    ring

/-- 第 p 个根 x_p = 2 cos(pπ/(n+1))。 -/
noncomputable def root (n p : ℕ) : ℝ := 2 * cos (p * π / (n + 1))

theorem angle_mem (n p : ℕ) (hp : p ≤ n + 1) : p * π / (n + 1) ∈ Set.Icc 0 π := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hp' : (p : ℝ) ≤ n + 1 := by exact_mod_cast hp
  constructor
  · positivity
  · rw [div_le_iff₀ hn]
    nlinarith [pi_pos]

/-- **原文 (8) 式（根）**：1 ≤ p ≤ n 时 g_n(x_p) = 0。 -/
theorem g_eval_root (n p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) : (g ℝ n).eval (root n p) = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set θ : ℝ := p * π / (n + 1) with hθ
  have hθpos : 0 < θ := by
    have : (0 : ℝ) < p := by exact_mod_cast hp1
    positivity
  have hθlt : θ < π := by
    rw [hθ, div_lt_iff₀ hn]
    have : (p : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hpn
    nlinarith [pi_pos]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθpos hθlt).ne'
  have key := g_eval_two_cos θ n
  have hz : sin ((n + 1) * θ) = 0 := by
    have : ((n : ℝ) + 1) * θ = p * π := by
      rw [hθ]
      field_simp
    rw [this]
    exact sin_nat_mul_pi p
  rw [hz] at key
  exact (mul_eq_zero.mp key).resolve_right hs

/-- 这 n 个根互不相同（能级无简并）。 -/
theorem root_injOn (n : ℕ) : Set.InjOn (root n) (Set.Icc 1 n) := by
  intro p hp q hq h
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hc : cos (p * π / (n + 1)) = cos (q * π / (n + 1)) := by
    simp only [root] at h
    linarith
  have := injOn_cos (angle_mem n p (by have := hp.2; omega))
    (angle_mem n q (by have := hq.2; omega)) hc
  have h2 : (p : ℝ) = q := by
    field_simp at this
    linarith
  exact_mod_cast h2

theorem g_monic (n : ℕ) : (g ℝ n).Monic := by
  rw [← charpoly_pathMat]
  exact Matrix.charpoly_monic _

theorem g_natDegree (n : ℕ) : (g ℝ n).natDegree = n := by
  rw [← charpoly_pathMat, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **原文 (8) 式（完整形式）**：g_n = ∏_{p=1}^{n} (x − 2cos(pπ/(n+1)))，
即 n 个碳直链 Hückel 矩阵的本征值恰为 2cos(pπ/(n+1))，p = 1, …, n。 -/
theorem g_eq_prod (n : ℕ) :
    g ℝ n = ((Finset.Icc 1 n).val.map fun p => X - C (root n p)).prod := by
  set s : Multiset ℝ := (Finset.Icc 1 n).val.map (root n) with hs
  have hnd : s.Nodup :=
    Multiset.Nodup.map_on (fun p hp q hq h => root_injOn n (by simpa using hp) (by simpa using hq) h)
      (Finset.Icc 1 n).nodup
  have hne : g ℝ n ≠ 0 := (g_monic n).ne_zero
  have hle : s ≤ (g ℝ n).roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    rw [hs, Multiset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Finset.mem_val, Finset.mem_Icc] at hp
    rw [mem_roots hne, IsRoot.def]
    exact g_eval_root n p hp.1 hp.2
  have hdvd : (s.map fun a => X - C a).prod ∣ g ℝ n :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hne s).mpr hle
  have hmon : (s.map fun a => X - C a).prod.Monic := monic_multiset_prod_of_monic _ _
    (fun a _ => monic_X_sub_C a)
  have hdeg : (g ℝ n).natDegree ≤ (s.map fun a => X - C a).prod.natDegree := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, g_natDegree, hs, Multiset.card_map,
      Finset.card_val, Nat.card_Icc]
    omega
  have := eq_of_monic_of_dvd_of_natDegree_le hmon (g_monic n) hdvd hdeg
  rw [this, hs, Multiset.map_map]
  rfl

end TangKiang
