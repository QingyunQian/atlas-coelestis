import TangKiang.Theorem1

/-!
# 原文第一节：多烯烃（直链）的本征多项式

原文：唐敖庆、江元生，中国科学 1976(1)，第 49–51 页。
* (1) 式：n 个碳的直链，久期行列式为三对角（对角 −x，相邻为 1）。
* (4) 式：g_n(x) = x·g_{n−1}(x) − g_{n−2}(x)，首项系数为 +1；g_1 = x，g_2 = x² − 1。
* (6) 式：g_{l+m}(x) = g_l(x)·g_m(x) − g_{l−1}(x)·g_{m−1}(x)（约定 g_0 = 1）。

本文件：
1. 定义直链 Hückel 矩阵 `pathMat n` 与原文的 g_n（按 (4) 式递推定义）；
2. 用已证明的定理 1 推出 `pathMat n` 的本征多项式正是 g_n（即原文 (4) 式确为 (1) 式的展开）；
3. 由 (4) 式纯代数地推出 (6) 式。
-/

open Matrix Polynomial

namespace TangKiang

variable (R : Type*) [CommRing R]

/-- n 个碳的直链（多烯烃）Hückel 矩阵：相邻碳之间矩阵元为 1，其余为 0。 -/
def pathMat (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- 原文 (4) 式定义的 g_n：g_0 = 1，g_1 = x，g_{n+2} = x·g_{n+1} − g_n。 -/
noncomputable def g : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | (n + 2) => X * g (n + 1) - g n

variable {R}

@[simp] theorem g_zero : g R 0 = 1 := rfl
@[simp] theorem g_one : g R 1 = X := rfl
theorem g_succ_succ (n : ℕ) : g R (n + 2) = X * g R (n + 1) - g R n := rfl
theorem g_two : g R 2 = X * X - 1 := rfl

theorem pathMat_isSymm (n : ℕ) : (pathMat R n).IsSymm :=
  IsSymm.ext fun i j => by
    simp only [pathMat]
    congr 1
    exact propext or_comm

/-- `Fin (n+1)` 与"去掉最后一个碳"后剩余原子之间的对应。 -/
def eDropLast (n : ℕ) : Fin (n + 1) ≃ {i : Fin (n + 2) // i ≠ Fin.last (n + 1)} where
  toFun i := ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  invFun j := j.1.castPred j.2
  left_inv i := by simp
  right_inv j := by ext; simp

/-- `Fin n` 与"去掉最后两个碳"后剩余原子之间的对应。 -/
def eDropTwo (n : ℕ) : Fin n ≃ Rest (Fin.last (n + 1)) (Fin.last n).castSucc where
  toFun i := ⟨i.castSucc.castSucc, by
    have := i.isLt
    simp only [Fin.ext_iff, Fin.coe_castSucc, Fin.val_last]
    omega⟩
  invFun j := ⟨j.1.val, by
    have h1 := j.1.isLt
    have h2 := j.2
    simp only [Fin.ext_iff, Fin.coe_castSucc, Fin.val_last] at h2
    omega⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

/-- **原文 (4) 式**：直链本征多项式的递推，作为定理 1 的推论。
割断最后一根 C—C 键：G₁ = (n+1 链) + (孤立碳)，G₂ = (n 链)，贡献 −1。 -/
theorem charpoly_pathMat_succ_succ (n : ℕ) :
    (pathMat R (n + 2)).charpoly =
      X * (pathMat R (n + 1)).charpoly - (pathMat R n).charpoly := by
  set u : Fin (n + 2) := Fin.last (n + 1) with hu
  set v : Fin (n + 2) := (Fin.last n).castSucc with hv
  have huv : u ≠ v := by
    simp only [hu, hv, ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc]
    omega
  have hsep : ∀ i j, ((i ≠ u) ↔ ¬ (j ≠ u)) → cutBond (pathMat R (n + 2)) u v i j = 0 := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    simp only [hu, hv, ne_eq, not_not, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc] at hij
    simp only [cutBond, pathMat, hu, hv, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc]
    split_ifs <;> first | rfl | omega
  rw [charpoly_bridge_symm _ (pathMat_isSymm _) huv (fun i => i ≠ u)
    (by simpa [eq_comm] using huv.symm) (by simp) hsep]
  have hAuv : pathMat R (n + 2) u v = 1 := by
    simp [pathMat, hu, hv]
  -- G₁：两块（前 n+1 个碳、最后一个碳）互不相连
  have hcut : (cutBond (pathMat R (n + 2)) u v).charpoly = X * (pathMat R (n + 1)).charpoly := by
    rw [Matrix.charpoly, det_eq_mul_of_block (fun i => i ≠ u) _ (fun i j hi hj =>
      charmatrix_cutBond_cross _ u v (fun i => i ≠ u) hsep (by tauto))]
    have hA : ((charmatrix (cutBond (pathMat R (n + 2)) u v)).submatrix
        (Subtype.val : {i // i ≠ u} → Fin (n + 2)) Subtype.val).det =
        (pathMat R (n + 1)).charpoly := by
      rw [← det_submatrix_equiv_self (eDropLast n), Matrix.charpoly]
      congr 1
      ext i j
      have he : ∀ k : Fin (n + 1), ((eDropLast n k : {i : Fin (n + 2) // i ≠ Fin.last (n + 1)}) :
          Fin (n + 2)) = k.castSucc := fun _ => rfl
      simp only [submatrix_apply, he, charmatrix_apply, diagonal_apply,
        Fin.castSucc_inj]
      congr 2
      simp only [cutBond, pathMat, hu, hv, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc]
      have := i.isLt
      have := j.isLt
      split_ifs <;> first | rfl | omega
    haveI : Unique {i : Fin (n + 2) // ¬ i ≠ u} :=
      ⟨⟨⟨u, by simp⟩⟩, fun j => Subtype.ext (by simpa using j.2)⟩
    have hB : ((charmatrix (cutBond (pathMat R (n + 2)) u v)).submatrix
        (Subtype.val : {i // ¬ i ≠ u} → Fin (n + 2)) Subtype.val).det = X := by
      rw [det_unique]
      have hd : ((default : {i : Fin (n + 2) // ¬ i ≠ u}) : Fin (n + 2)) = u := by
        simpa using (default : {i : Fin (n + 2) // ¬ i ≠ u}).2
      simp only [submatrix_apply, hd, charmatrix_apply_eq, cutBond, pathMat]
      try simp
    rw [hA, hB, mul_comm]
  -- G₂：去掉最后两个碳，剩 n 链
  have hrem : (removeBond (pathMat R (n + 2)) u v).charpoly = (pathMat R n).charpoly := by
    rw [← charpoly_reindex (eDropTwo n).symm]
    congr 1
  rw [hcut, hrem, hAuv]
  simp

/-- **原文 (4) 式成立**：n 个碳直链的本征多项式就是 g_n。 -/
theorem charpoly_pathMat : ∀ n : ℕ, (pathMat R n).charpoly = g R n
  | 0 => by simp [Matrix.charpoly, det_isEmpty]
  | 1 => by
    rw [Matrix.charpoly, det_unique]
    simp [charmatrix_apply_eq, pathMat]
  | (n + 2) => by
    rw [charpoly_pathMat_succ_succ, charpoly_pathMat (n + 1), charpoly_pathMat n,
      g_succ_succ]

/-- **原文 (6) 式**：g_{(l+1)+(m+1)} = g_{l+1}·g_{m+1} − g_l·g_m。
（原文写作 g_{l+m} = g_l g_m − g_{l−1} g_{m−1}，l, m ≥ 1。） -/
theorem g_add (l : ℕ) : ∀ m : ℕ,
    g R (l + 1 + (m + 1)) = g R (l + 1) * g R (m + 1) - g R l * g R m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · rw [show l + 1 + (0 + 1) = l + 2 by omega, g_succ_succ, g_zero,
        show (0 + 1 : ℕ) = 1 by rfl, g_one]
      ring
    · rw [show l + 1 + (0 + 1 + 1) = (l + 1) + 2 by omega, g_succ_succ,
        show (0 + 1 + 1 : ℕ) = 2 by rfl, g_two, show (0 + 1 : ℕ) = 1 by rfl, g_one,
        show l + 1 + 1 = l + 2 by omega, g_succ_succ]
      ring
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      rw [show l + 1 + (k + 1 + 1 + 1) = (l + 1 + (k + 1)) + 2 by omega, g_succ_succ,
        show l + 1 + (k + 1) + 1 = l + 1 + (k + 1 + 1) by omega, h1, h0,
        show k + 1 + 1 + 1 = (k + 1) + 2 by omega, g_succ_succ (k + 1),
        show k + 1 + 1 = k + 2 by omega, g_succ_succ k]
      ring

end TangKiang
