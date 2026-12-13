import TangKiang.Theorem1
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# 唐敖庆—江元生 定理 2（环上的键）

原文：中国科学 1976(1)，第 54 页（含杂原子的修正见第 62 页）。
原文转述：设共轭分子含环，环上一根键经过下列步骤：
1. 割断该键得 G₁；
2. 抽去该键（连同两端原子）得 G₂，贡献因子 −1；
3. 用割断环中其它键的方法把抽去的键和它配成单环，得 G₃, …, G_K，每一配成的单环贡献因子 −2；
则 P_G = P_{G₁} + P_{G₂} + P_{G₃} + ⋯ + P_{G_K}。
第 62 页：含一个杂原子时，单环贡献从 −2 改为 −2η²（即环上各键权之积）。

## 建模
* "每一个含键 uv 的单环 C 配成后的图形" = 从 G 中删去 C 的全部原子（原文第 55 页算例确认：单环本身 P = −2，
  即剩余为空图，P = 1）。
* 含键 uv 的单环 ↔ G−e 中从 v 到 u 的简单路径 P（加上键 uv 闭合）。
* `pathSum A S a b` 按"第一步走到邻居 j，再从 j 走到 b 且不再回到 a"递归地对 S 内所有简单路径 a → b 求和，
  每条路径的权为 ∏ A(pᵢ, pᵢ₊₁) · φ(S 去掉路径上原子)。这是对简单路径的标准递归枚举，
  `thm2_check.py` 用 sympy 在 40 个随机加权图上与直接行列式比对过。
-/

open Matrix Polynomial Finset

namespace TangKiang

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 把原子集 S 之外的行换成单位行。`det (pad S N)` 等于 N 在 S 上的主子式。 -/
def pad {T : Type*} [Zero T] [One T] (S : Finset V) (N : Matrix V V T) : Matrix V V T :=
  fun i => if i ∈ S then N i else Pi.single i 1

variable {R : Type*} [CommRing R]

/-- φ_S：A 限制在原子集 S 上的本征多项式（S 之外的行补成单位行）。 -/
noncomputable def phiOn (A : Matrix V V R) (S : Finset V) : R[X] :=
  (pad S (charmatrix A)).det

/-- 对 S 内从 a 到 b 的全部简单路径求和：∑_P ∏ A(pᵢ,pᵢ₊₁) · φ(S ∖ P)。 -/
noncomputable def pathSum (A : Matrix V V R) (S : Finset V) (a b : V) : R[X] :=
  if h : a ∈ S then
    ∑ j ∈ S.erase a, C (A a j) *
      (if j = b then phiOn A ((S.erase a).erase b) else pathSum A (S.erase a) j b)
  else 0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem h

theorem pathSum_of_mem (A : Matrix V V R) (S : Finset V) (a b : V) (h : a ∈ S) :
    pathSum A S a b = ∑ j ∈ S.erase a, C (A a j) *
      (if j = b then phiOn A ((S.erase a).erase b) else pathSum A (S.erase a) j b) := by
  rw [pathSum, dif_pos h]

/-- `phiOn` 的含义：等于 A 在 S 上主子矩阵的本征多项式。 -/
theorem phiOn_eq_charpoly (A : Matrix V V R) (S : Finset V) :
    phiOn A S = (A.submatrix (Subtype.val : {i // i ∈ S} → V) Subtype.val).charpoly := by
  rw [phiOn, det_eq_mul_of_block (fun i => i ∉ S) _ ?_]
  · have h1 : ((pad S (charmatrix A)).submatrix (Subtype.val : {i // i ∉ S} → V)
        (Subtype.val : {i // i ∉ S} → V)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [pad, hi, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1, det_one, one_mul, Matrix.charpoly]
    let e : {i // i ∈ S} ≃ {i // ¬ (i ∉ S)} := Equiv.subtypeEquivRight (fun i => not_not.symm)
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [e, pad, hi, charmatrix_apply, diagonal_apply]
  · intro i j hi hj
    have hj' : j ∈ S := not_not.mp hj
    have hij : j ≠ i := fun h => hi (h ▸ hj')
    simp [pad, hi, Pi.single_apply, hij]

/-- **路径展开引理**：把第 u 行换成 e_v 后的行列式（即伴随矩阵的 (v,u) 元）
等于 S 内所有从 v 到 u 的简单路径之和。 -/
theorem det_pad_updateRow_eq_pathSum (A : Matrix V V R) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ u v, u ≠ v → u ∈ S → v ∈ S →
      ((pad S (charmatrix A)).updateRow u (Pi.single v 1)).det = pathSum A S v u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS u v huv hu hv
  set N := charmatrix A with hN
  set K := (pad S N).updateRow u (Pi.single v 1) with hK
  have hKv : K v = N v := by
    rw [hK, updateRow_ne (Ne.symm huv)]
    simp [pad, hv]
  rw [det_eq_sum_mul_adjugate_row K v, pathSum_of_mem A S v u hv]
  -- 只有 j ∈ S∖{v} 的项非零
  rw [← Finset.sum_subset (Finset.subset_univ (S.erase v))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjv : j ≠ v := Finset.ne_of_mem_erase hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    rw [adjugate_apply, hKv, hN, charmatrix_apply_ne _ _ _ (Ne.symm hjv)]
    -- 交换 u、v 两行
    set K2 := (pad (S.erase v) N).updateRow u (Pi.single j 1) with hK2
    have hswap : (K.updateRow v (Pi.single j 1)).submatrix (Equiv.swap u v) id = K2 := by
      ext i k
      by_cases hiu : i = u
      · subst hiu
        simp [hK2, Equiv.swap_apply_left]
      · by_cases hiv : i = v
        · subst hiv
          simp [hK, hK2, Equiv.swap_apply_right, updateRow_ne hiu, updateRow_ne huv, pad]
        · simp [hK, hK2, Equiv.swap_apply_of_ne_of_ne hiu hiv, updateRow_ne hiu, updateRow_ne hiv,
            pad, Finset.mem_erase, hiv]
    have hdet := det_permute (Equiv.swap u v) (K.updateRow v (Pi.single j 1))
    rw [hswap, Equiv.Perm.sign_swap huv] at hdet
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hdet
    have hterm : (K.updateRow v (Pi.single j 1)).det = - K2.det := by
      rw [hdet, neg_neg]
    rw [hterm]
    by_cases hju : j = u
    · subst hju
      rw [if_pos rfl]
      have : K2 = pad ((S.erase v).erase j) N := by
        ext i k
        by_cases hij : i = j
        · subst hij
          simp [hK2, pad]
        · simp [hK2, pad, updateRow_ne hij, hij]
      rw [this, phiOn]
      simp only [hN, map_neg, neg_mul_neg]
    · rw [if_neg hju]
      have hcard : (S.erase v).card < n := by
        rw [← hS]
        exact Finset.card_erase_lt_of_mem hv
      have := ih _ hcard (S.erase v) rfl u j (Ne.symm hju)
        (Finset.mem_erase.mpr ⟨huv, hu⟩) hj
      rw [← hK2] at this
      rw [this]
      ring
  · intro j _ hj
    rw [adjugate_apply]
    by_cases hjv : j = v
    · subst hjv
      apply mul_eq_zero_of_right
      apply det_zero_of_row_eq huv
      simp [updateRow_ne huv, hK]
    · have hjS : j ∉ S := by
        intro h
        exact hj (Finset.mem_erase.mpr ⟨hjv, h⟩)
      have hju : j ≠ u := fun h => hjS (h ▸ hu)
      apply mul_eq_zero_of_right
      apply det_zero_of_row_eq (Ne.symm hjv)
      rw [updateRow_self, updateRow_ne hjv, hK, updateRow_ne hju]
      simp [pad, hjS]

theorem pad_univ {T : Type*} [Zero T] [One T] (N : Matrix V V T) : pad Finset.univ N = N := by
  ext i j
  simp [pad]

/-- **唐敖庆—江元生 定理 2（一般矩阵形式）**：对任意一根键 uv，
`P_G = P_{G−e} − A_uv A_vu · P_{G−u−v} − A_uv·∑_{P: v→u} − A_vu·∑_{P: u→v}`，
其中两个求和取遍 G−e 中的简单路径（即含键 uv 的单环的两个走向）。 -/
theorem charpoly_bond (A : Matrix V V R) {u v : V} (huv : u ≠ v) :
    A.charpoly = (cutBond A u v).charpoly - C (A u v * A v u) * (removeBond A u v).charpoly
      - C (A u v) * pathSum (cutBond A u v) Finset.univ v u
      - C (A v u) * pathSum (cutBond A u v) Finset.univ u v := by
  set M' := charmatrix (cutBond A u v) with hM'
  have T1 : (M'.updateRow u (Pi.single v 1)).det = pathSum (cutBond A u v) Finset.univ v u := by
    have := det_pad_updateRow_eq_pathSum (cutBond A u v) _ Finset.univ rfl u v huv
      (Finset.mem_univ _) (Finset.mem_univ _)
    rwa [pad_univ] at this
  have T2 : (M'.updateRow v (Pi.single u 1)).det = pathSum (cutBond A u v) Finset.univ u v := by
    have := det_pad_updateRow_eq_pathSum (cutBond A u v) _ Finset.univ rfl v u (Ne.symm huv)
      (Finset.mem_univ _) (Finset.mem_univ _)
    rwa [pad_univ] at this
  have T3 := det_updateRow_swap M' huv
  rw [Matrix.charpoly, charmatrix_eq_update A huv, ← hM', det_two_row_update M' huv, T1, T2, T3,
    Matrix.charpoly, Matrix.charpoly, charmatrix_removeBond, ← hM']
  simp only [_root_.map_mul, map_neg]
  ring

theorem cutBond_isSymm (A : Matrix V V R) (hA : A.IsSymm) (u v : V) : (cutBond A u v).IsSymm :=
  IsSymm.ext fun i j => by
    simp only [cutBond]
    rw [hA.apply i j]
    congr 1
    exact propext ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
      fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

/-- 对称矩阵时两个走向的路径和相等（伴随矩阵对称）。 -/
theorem pathSum_symm (A : Matrix V V R) (hA : A.IsSymm) {u v : V} (huv : u ≠ v) :
    pathSum A Finset.univ u v = pathSum A Finset.univ v u := by
  have h1 := det_pad_updateRow_eq_pathSum A _ Finset.univ rfl v u (Ne.symm huv)
    (Finset.mem_univ _) (Finset.mem_univ _)
  have h2 := det_pad_updateRow_eq_pathSum A _ Finset.univ rfl u v huv
    (Finset.mem_univ _) (Finset.mem_univ _)
  rw [pad_univ, ← adjugate_apply] at h1 h2
  rw [← h1, ← h2]
  have hs : (charmatrix A)ᵀ = charmatrix A := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · rw [transpose_apply, charmatrix_apply_ne _ _ _ (Ne.symm hij), charmatrix_apply_ne _ _ _ hij,
        hA.apply i j]
  have := congrFun (congrFun (adjugate_transpose (charmatrix A)) v) u
  rw [hs, transpose_apply] at this
  exact this

/-- **定理 2（Hückel 对称矩阵形式，与原文对应）**：
`P_G = P_{G₁} − η²·P_{G₂'} − 2η·∑_{P: v→u} ∏(路径键权)·P_{G−P}`，
其中 η = A_uv。碳—碳键 η = 1 时：G₂ 贡献 −1，每个含该键的单环贡献 −2（环上其余键权为 1 时），
与原文第 54 页一致；环上含杂键时贡献为 −2 × (环上键权之积)，与第 62 页 "−2η²" 一致。 -/
theorem charpoly_bond_symm (A : Matrix V V R) (hA : A.IsSymm) {u v : V} (huv : u ≠ v) :
    A.charpoly = (cutBond A u v).charpoly - C (A u v) ^ 2 * (removeBond A u v).charpoly
      - 2 * C (A u v) * pathSum (cutBond A u v) Finset.univ v u := by
  rw [charpoly_bond A huv, pathSum_symm _ (cutBond_isSymm A hA u v) huv, hA.apply u v]
  simp only [_root_.map_mul]
  ring

end TangKiang
