import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# 唐敖庆—江元生 分子轨道图形理论 定理 1 的形式化

原文：唐敖庆、江元生，《分子轨道的图形理论》，中国科学 1976 年第 1 期，第 49–64 页；
定理 1 见第 51 页，杂原子推广（抽去含杂键贡献 −η²）见第 61 页。

原文转述：分子（图形 G）由两部分组成，中间由一根键相联，且该键不在环上。
割断该键得 G₁；把该键连同两端原子抽去得 G₂，抽去键的贡献为 −1；则 P_G = P_{G₁} + P_{G₂}。

## 建模约定
* 分子图形 = 任意有限指标集 `V` 上的矩阵 `A : Matrix V V R`（Hückel 矩阵，
  对角元为杂原子参数 δ，非对角元为键权 η；碳—碳键取 1）。
* 本征多项式 = Mathlib 的 `Matrix.charpoly A = det (X·I − A)`，首项系数为 1，与原文 (4) 式的归一一致。
* "两部分、中间仅由一根键相联" = 存在划分 `p : V → Prop`，`v` 在一侧、`u` 在另一侧，
  割断 uv 之后两侧之间所有矩阵元为 0（`hsep`）。
* 原文 P_{G₂} 已含 −1 因子，所以原文的 P_{G₂} 对应这里的 `- C (A u v * A v u) * (removeBond A u v).charpoly`。
-/

open Matrix Polynomial

namespace TangKiang

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 割断键 uv（原文 G₁）：把矩阵元 (u,v)、(v,u) 置零，其余不变。 -/
def cutBond {R : Type*} [Zero R] (A : Matrix V V R) (u v : V) : Matrix V V R :=
  fun i j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then 0 else A i j

/-- 去掉 u、v 两个原子后剩下的原子。 -/
abbrev Rest (u v : V) := {i : V // ¬(i = u ∨ i = v)}

/-- 把键 uv 连同两端原子抽去（原文 G₂，不含 −1 因子）：主子矩阵。 -/
def removeBond {R : Type*} (A : Matrix V V R) (u v : V) : Matrix (Rest u v) (Rest u v) R :=
  A.submatrix Subtype.val Subtype.val

section Det

variable {S : Type*} [CommRing S]

/-- 引理 1（分块）：若 `p` 一侧的行在 `¬p` 一侧的列上全为 0，则行列式等于两块对角块行列式之积。 -/
theorem det_eq_mul_of_block (p : V → Prop) [DecidablePred p] (N : Matrix V V S)
    (h : ∀ i j, p i → ¬ p j → N i j = 0) :
    N.det = (N.submatrix (Subtype.val : {i // p i} → V) Subtype.val).det *
      (N.submatrix (Subtype.val : {i // ¬ p i} → V) Subtype.val).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumCompl p) N]
  have hblk : N.submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      fromBlocks (N.submatrix (Subtype.val : {i // p i} → V) Subtype.val) 0
        (N.submatrix (Subtype.val : {i // ¬ p i} → V) (Subtype.val : {i // p i} → V))
        (N.submatrix (Subtype.val : {i // ¬ p i} → V) Subtype.val) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp
    · simp [h _ _ i.2 j.2]
    · simp
    · simp
  rw [hblk, det_fromBlocks_zero₁₂]

/-- 引理 2（余子式为零）：若 `v` 与 `u` 分处两侧，且 `¬p` 侧的行在 `p` 侧的列上为 0，
则把第 `v` 行换成单位向量 `e_u` 后行列式为 0。 -/
theorem det_updateRow_single_eq_zero (p : V → Prop) [DecidablePred p] (N : Matrix V V S)
    {u v : V} (hv : p v) (hu : ¬ p u) (h : ∀ i j, ¬ p i → p j → N i j = 0) :
    (N.updateRow v (Pi.single u 1)).det = 0 := by
  rw [det_eq_mul_of_block (fun i => ¬ p i) _ ?_]
  · apply mul_eq_zero_of_right
    apply det_eq_zero_of_row_eq_zero ⟨v, not_not.mpr hv⟩
    intro j
    have hj : (j : V) ≠ u := by
      intro e
      apply hu
      rw [← e]
      exact not_not.mp j.2
    simp [Pi.single_apply, hj]
  · intro i j hi hj
    have hiv : i ≠ v := by
      rintro rfl
      exact hi hv
    rw [updateRow_ne hiv]
    exact h i j hi (not_not.mp hj)

/-- 引理 3：第 u 行换成 e_v、第 v 行换成 e_u 后，行列式等于去掉 u、v 后主子式的相反数。 -/
theorem det_updateRow_swap (N : Matrix V V S) {u v : V} (huv : u ≠ v) :
    ((N.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1)).det =
      - (N.submatrix (Subtype.val : Rest u v → V) Subtype.val).det := by
  set N3 := (N.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1) with hN3
  have hperm := det_permute (Equiv.swap u v) N3
  have key : (N3.submatrix (Equiv.swap u v) id).det =
      (N.submatrix (Subtype.val : Rest u v → V) Subtype.val).det := by
    rw [det_eq_mul_of_block (fun i => i = u ∨ i = v) _ ?_]
    · have h1 : (N3.submatrix (Equiv.swap u v) id).submatrix
          (Subtype.val : {i // i = u ∨ i = v} → V)
          (Subtype.val : {i // i = u ∨ i = v} → V) = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          simp [hN3, one_apply, updateRow_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right, huv, huv.symm, Pi.single_apply]
      rw [h1, det_one, one_mul]
      congr 1
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hiu : i ≠ u := fun e => hi (Or.inl e)
      have hiv : i ≠ v := fun e => hi (Or.inr e)
      simp [hN3, Equiv.swap_apply_of_ne_of_ne hiu hiv, updateRow_ne hiu, updateRow_ne hiv]
    · intro i j hi hj
      have hju : j ≠ u := fun e => hj (Or.inl e)
      have hjv : j ≠ v := fun e => hj (Or.inr e)
      rcases hi with rfl | rfl
      · simp [hN3, updateRow_apply, huv, huv.symm, Pi.single_apply, hju, hjv,
          Ne.symm hju, Ne.symm hjv]
      · simp [hN3, updateRow_apply, huv, huv.symm, Pi.single_apply, hju, hjv,
          Ne.symm hju, Ne.symm hjv]
  rw [key, Equiv.Perm.sign_swap huv] at hperm
  simp at hperm ⊢
  rw [hperm, neg_neg]

/-- 引理 4：同时改动两行时行列式的多线性展开（四项）。 -/
theorem det_two_row_update (N : Matrix V V S) {u v : V} (huv : u ≠ v) (a b : S) :
    ((N.updateRow u (N u + a • (Pi.single v 1 : V → S))).updateRow v
      (N v + b • (Pi.single u 1 : V → S))).det =
      N.det + a * (N.updateRow u (Pi.single v 1)).det + b * (N.updateRow v (Pi.single u 1)).det
        + a * b * ((N.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1)).det := by
  have hc : ∀ x y : V → S,
      (N.updateRow u x).updateRow v y = (N.updateRow v y).updateRow u x := by
    intro x y
    ext i j
    simp only [updateRow_apply]
    split_ifs with h1 h2 <;> simp_all
  have e1 : ∀ x : V → S, (N.updateRow u x).updateRow v (N v) = N.updateRow u x := by
    intro x
    ext i j
    simp only [updateRow_apply]
    split_ifs with h1 h2 <;> simp_all
  have e2 : ∀ y : V → S, (N.updateRow v y).updateRow u (N u) = N.updateRow v y := by
    intro y
    ext i j
    simp only [updateRow_apply]
    split_ifs with h1 h2 <;> simp_all
  rw [det_updateRow_add, det_updateRow_smul, e1, det_updateRow_add, updateRow_eq_self,
    det_updateRow_smul, hc, det_updateRow_add, det_updateRow_smul, e2, ← hc]
  ring

end Det

section Main

variable {R : Type*} [CommRing R]

/-- 割断后两侧之间的特征矩阵元为 0。 -/
theorem charmatrix_cutBond_cross (A : Matrix V V R) (u v : V) (p : V → Prop)
    (hsep : ∀ i j, (p i ↔ ¬ p j) → cutBond A u v i j = 0) {i j : V} (hij : p i ↔ ¬ p j) :
    charmatrix (cutBond A u v) i j = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    tauto
  rw [charmatrix_apply_ne _ _ _ hne, hsep i j hij, map_zero, neg_zero]

/-- 去掉 u、v 后，割断前后的特征矩阵在剩余原子上相同，等于 `removeBond` 的特征矩阵。 -/
theorem charmatrix_removeBond (A : Matrix V V R) (u v : V) :
    charmatrix (removeBond A u v) =
      (charmatrix (cutBond A u v)).submatrix Subtype.val Subtype.val := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  push_neg at hi hj
  by_cases hij : i = j
  · subst hij
    simp [charmatrix_apply_eq, removeBond, cutBond, hi.1, hi.2]
  · have hij' : (⟨i, by tauto⟩ : Rest u v) ≠ ⟨j, by tauto⟩ := fun e => hij (congrArg Subtype.val e)
    simp only [submatrix_apply]
    rw [charmatrix_apply_ne _ _ _ hij', charmatrix_apply_ne _ _ _ hij]
    simp [removeBond, cutBond, hi.1, hi.2]

/-- 割断前后特征矩阵只在 (u,v)、(v,u) 两处不同。 -/
theorem charmatrix_eq_update (A : Matrix V V R) {u v : V} (huv : u ≠ v) :
    charmatrix A =
      ((charmatrix (cutBond A u v)).updateRow u
          (charmatrix (cutBond A u v) u + (-C (A u v)) • (Pi.single v 1 : V → R[X]))).updateRow v
        (charmatrix (cutBond A u v) v + (-C (A v u)) • (Pi.single u 1 : V → R[X])) := by
  ext i j
  by_cases hiv : i = v
  · subst hiv
    rw [updateRow_self]
    by_cases hju : j = u
    · subst hju
      simp [charmatrix_apply_ne _ _ _ (Ne.symm huv), cutBond]
    · by_cases hij : i = j
      · subst hij
        simp [charmatrix_apply_eq, cutBond, hju]
      · simp [charmatrix_apply_ne _ _ _ hij, cutBond, hju, Pi.single_apply, Ne.symm huv]
  · rw [updateRow_ne hiv]
    by_cases hiu : i = u
    · subst hiu
      rw [updateRow_self]
      by_cases hjv : j = v
      · subst hjv
        simp [charmatrix_apply_ne _ _ _ huv, cutBond]
      · by_cases hij : i = j
        · subst hij
          simp [charmatrix_apply_eq, cutBond, hjv]
        · simp [charmatrix_apply_ne _ _ _ hij, cutBond, hjv, Pi.single_apply, huv]
    · rw [updateRow_ne hiu]
      by_cases hij : i = j
      · subst hij
        simp [charmatrix_apply_eq, cutBond, hiu, hiv]
      · simp [charmatrix_apply_ne _ _ _ hij, cutBond, hiu, hiv]

/-- **唐敖庆—江元生 定理 1（一般矩阵形式）。**
分子分成两部分（`p` 一侧含 `v`，另一侧含 `u`），割断键 uv 后两部分之间再无相互作用，则
`P_G = P_{G−e} − (A u v · A v u) · P_{G−u−v}`。 -/
theorem charpoly_bridge (A : Matrix V V R) {u v : V} (huv : u ≠ v)
    (p : V → Prop) [DecidablePred p] (hv : p v) (hu : ¬ p u)
    (hsep : ∀ i j, (p i ↔ ¬ p j) → cutBond A u v i j = 0) :
    A.charpoly =
      (cutBond A u v).charpoly - C (A u v * A v u) * (removeBond A u v).charpoly := by
  set M' := charmatrix (cutBond A u v) with hM'
  have hcross : ∀ i j, (p i ↔ ¬ p j) → M' i j = 0 := fun i j hij =>
    charmatrix_cutBond_cross A u v p hsep hij
  -- 交叉项一：第 u 行换成 e_v
  have T1 : (M'.updateRow u (Pi.single v 1)).det = 0 :=
    det_updateRow_single_eq_zero (fun i => ¬ p i) M' (u := v) (v := u) hu (not_not.mpr hv)
      (fun i j hi hj => hcross i j (by tauto))
  -- 交叉项二：第 v 行换成 e_u
  have T2 : (M'.updateRow v (Pi.single u 1)).det = 0 :=
    det_updateRow_single_eq_zero p M' hv hu (fun i j hi hj => hcross i j (by tauto))
  have T3 := det_updateRow_swap M' huv
  rw [Matrix.charpoly, charmatrix_eq_update A huv, ← hM', det_two_row_update M' huv, T1, T2, T3,
    Matrix.charpoly, Matrix.charpoly, charmatrix_removeBond, ← hM']
  simp only [_root_.map_mul]
  ring

/-- **定理 1（Hückel 对称矩阵形式）**：A 对称时贡献为 −(A u v)²；
碳—碳键 A u v = 1 即原文 "贡献为 −1"，含杂键 A u v = η 即原文第 61 页 "贡献 −η²"。 -/
theorem charpoly_bridge_symm (A : Matrix V V R) (hA : A.IsSymm) {u v : V} (huv : u ≠ v)
    (p : V → Prop) [DecidablePred p] (hv : p v) (hu : ¬ p u)
    (hsep : ∀ i j, (p i ↔ ¬ p j) → cutBond A u v i j = 0) :
    A.charpoly =
      (cutBond A u v).charpoly - C (A u v) ^ 2 * (removeBond A u v).charpoly := by
  rw [charpoly_bridge A huv p hv hu hsep, hA.apply u v, _root_.map_mul, sq]

end Main

end TangKiang
