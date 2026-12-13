import TangKiang.Polyene
import TangKiang.Theorem2
import Mathlib.Tactic.LinearCombination

/-!
# 唐敖庆 1975：电环化反应中 π 电子的本征多项式（(5) 式）

原文：唐敖庆，《分子轨道对称守恒原理的新发展》，中国科学 1975 年第 2 期，第 217–218 页。
n 个碳的直链，两端碳原子旋转角 φ：
* 第 1–2、(n−1)–n 两根键的作用由 β 变为 β cos φ；
* 两端碳原子 1 与 n 之间新产生作用 ±γ(1 − cos φ)，γ = ζβ，上号为对旋，下号为顺旋；
* 其余相邻碳之间作用为 β。
原文 (5) 式：x² g_{n−2} − ζ²(1 − cos φ)² g_{n−2} − 2cos²φ · x g_{n−3} + cos⁴φ · g_{n−4}
               ∓ 2ζ cos²φ (1 − cos φ) = 0。

这里对任意交换环 R、任意 c（= cos φ）、t（= ±ζ(1 − cos φ)）证明：
该体系 Hückel 矩阵（以 β 为单位）的本征多项式恰为
`X² g_{n−2} − t² g_{n−2} − 2c² X g_{n−3} + c⁴ g_{n−4} − 2 t c²`，
从而原文 (5) 式左边就是本征多项式。证明只用到前面已证明的定理 1（末端原子）与定理 2（成环的键）。
-/

open Matrix Polynomial Finset

namespace TangKiang

variable {R : Type*} [CommRing R]

/-! ## 末端原子引理（定理 1 的特例） -/

/-- 最后一个原子只与倒数第二个原子相连时：
`P(A) = X · P(去掉最后一个原子) − A_{k+1,k}² · P(去掉最后两个原子)`。 -/
theorem charpoly_pendant (k : ℕ) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R) (hA : A.IsSymm)
    (hd : A (Fin.last (k + 1)) (Fin.last (k + 1)) = 0)
    (hp : ∀ i : Fin (k + 2), (i : ℕ) < k → A i (Fin.last (k + 1)) = 0) :
    A.charpoly = X * (A.submatrix Fin.castSucc Fin.castSucc).charpoly
      - C (A (Fin.last (k + 1)) (Fin.last k).castSucc) ^ 2 *
        (A.submatrix (fun i : Fin k => i.castSucc.castSucc)
          (fun i : Fin k => i.castSucc.castSucc)).charpoly := by
  set u : Fin (k + 2) := Fin.last (k + 1) with hu
  set v : Fin (k + 2) := (Fin.last k).castSucc with hv
  have huv : u ≠ v := by
    simp only [hu, hv, ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc]
    omega
  have hsep : ∀ i j, ((i ≠ u) ↔ ¬ (j ≠ u)) → cutBond A u v i j = 0 := by
    intro i j hij
    by_cases hiu : i = u
    · have hju : j ≠ u := by
        intro h
        exact (hij.mpr (not_not.mpr h)) hiu
      subst hiu
      by_cases hjv : j = v
      · subst hjv
        simp [cutBond]
      · have hlt : (j : ℕ) < k := by
          have := j.isLt
          simp only [hu, hv, ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc] at hju hjv
          omega
        simp only [cutBond, hjv, and_false, hju, false_and, or_self, if_false]
        rw [← hA.apply]
        exact hp j hlt
    · have hju : j = u := by
        by_contra h
        exact (hij.mp hiu) h
      subst hju
      by_cases hiv : i = v
      · subst hiv
        simp [cutBond]
      · have hlt : (i : ℕ) < k := by
          have := i.isLt
          simp only [hu, hv, ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc] at hiu hiv
          omega
        simp only [cutBond, hiu, false_and, hiv, or_self, if_false]
        exact hp i hlt
  rw [charpoly_bridge_symm _ hA huv (fun i => i ≠ u)
    (by simpa [eq_comm] using huv.symm) (by simp) hsep]
  have hcut : (cutBond A u v).charpoly = X * (A.submatrix Fin.castSucc Fin.castSucc).charpoly := by
    rw [Matrix.charpoly, det_eq_mul_of_block (fun i => i ≠ u) _ (fun i j hi hj =>
      charmatrix_cutBond_cross _ u v (fun i => i ≠ u) hsep (by tauto))]
    have hA' : ((charmatrix (cutBond A u v)).submatrix
        (Subtype.val : {i // i ≠ u} → Fin (k + 2)) Subtype.val).det =
        (A.submatrix Fin.castSucc Fin.castSucc).charpoly := by
      rw [← det_submatrix_equiv_self (eDropLast k), Matrix.charpoly]
      congr 1
      ext i j : 1
      have hi : (i.castSucc : Fin (k + 2)) ≠ u := (Fin.castSucc_lt_last i).ne
      have hj : (j.castSucc : Fin (k + 2)) ≠ u := (Fin.castSucc_lt_last j).ne
      have hcb : cutBond A u v i.castSucc j.castSucc = A i.castSucc j.castSucc := by
        simp [cutBond, hi, hj]
      have he : ∀ m : Fin (k + 1), ((eDropLast k m : {i : Fin (k + 2) // i ≠ Fin.last (k + 1)}) :
          Fin (k + 2)) = m.castSucc := fun _ => rfl
      simp only [submatrix_apply, he, charmatrix_apply, diagonal_apply,
        Fin.castSucc_inj, hcb]
    haveI : Unique {i : Fin (k + 2) // ¬ i ≠ u} :=
      ⟨⟨⟨u, by simp⟩⟩, fun j => Subtype.ext (by simpa using j.2)⟩
    have hB : ((charmatrix (cutBond A u v)).submatrix
        (Subtype.val : {i // ¬ i ≠ u} → Fin (k + 2)) Subtype.val).det = X := by
      rw [det_unique]
      have hdu : ((default : {i : Fin (k + 2) // ¬ i ≠ u}) : Fin (k + 2)) = u := by
        simpa using (default : {i : Fin (k + 2) // ¬ i ≠ u}).2
      simp only [submatrix_apply, hdu, charmatrix_apply_eq, cutBond]
      simp [hd]
    rw [hA', hB, mul_comm]
  have hrem : (removeBond A u v).charpoly = (A.submatrix (fun i : Fin k => i.castSucc.castSucc)
      (fun i : Fin k => i.castSucc.castSucc)).charpoly := by
    rw [← charpoly_reindex (eDropTwo k).symm]
    congr 1
  rw [hcut, hrem]

/-! ## 带端点权的链 -/

/-- n 个碳的直链：第一根键权为 c，最后一根键权为 d，其余为 1。 -/
def chainW (n : ℕ) (c d : R) : Matrix (Fin n) (Fin n) R := fun i j =>
  if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then
    (if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then c else if (i : ℕ) + 1 = n ∨ (j : ℕ) + 1 = n then d else 1)
  else 0

theorem chainW_isSymm (n : ℕ) (c d : R) : (chainW n c d).IsSymm :=
  IsSymm.ext fun i j => by
    simp only [chainW]
    split_ifs <;> first | rfl | (exfalso; omega) | tauto

theorem chainW_restrict (k : ℕ) (c d : R) :
    (chainW (k + 2) c d).submatrix Fin.castSucc Fin.castSucc = chainW (k + 1) c 1 := by
  ext i j
  have := i.isLt
  have := j.isLt
  simp only [submatrix_apply, chainW, Fin.coe_castSucc]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem chainW_restrict2 (k : ℕ) (c d : R) :
    (chainW (k + 2) c d).submatrix (fun i : Fin k => i.castSucc.castSucc)
      (fun i : Fin k => i.castSucc.castSucc) = chainW k c 1 := by
  ext i j
  have := i.isLt
  have := j.isLt
  simp only [submatrix_apply, chainW, Fin.coe_castSucc]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem chainW_pendant (k : ℕ) (c d : R) :
    (chainW (k + 2) c d).charpoly = X * (chainW (k + 1) c 1).charpoly
      - C (if k = 0 then c else d) ^ 2 * (chainW k c 1).charpoly := by
  have hw : chainW (k + 2) c d (Fin.last (k + 1)) (Fin.last k).castSucc = if k = 0 then c else d := by
    by_cases hk : k = 0
    · subst hk
      simp [chainW]
    · simp [chainW, hk]
  rw [charpoly_pendant k _ (chainW_isSymm _ c d), chainW_restrict, chainW_restrict2, hw]
  · simp [chainW]
  · intro i hi
    simp only [chainW, Fin.val_last]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem charpoly_chainW_zero (c d : R) : (chainW 0 c d).charpoly = 1 := by
  simp [Matrix.charpoly, det_isEmpty]

theorem charpoly_chainW_one (c d : R) : (chainW 1 c d).charpoly = X := by
  rw [Matrix.charpoly, det_unique]
  simp [charmatrix_apply_eq, chainW]

/-- 一端带权的链：P = X·g_{k+1} − c²·g_k（k+2 个碳，第一根键权 c）。 -/
theorem charpoly_chainW_c1 (c : R) : ∀ k : ℕ,
    (chainW (k + 2) c 1).charpoly = X * g R (k + 1) - C c ^ 2 * g R k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [chainW_pendant, charpoly_chainW_one, charpoly_chainW_zero]
      simp
    · rw [chainW_pendant, if_neg (by omega), charpoly_chainW_one,
        show (0 + 1 + 1 : ℕ) = 0 + 2 by rfl, ih 0 (by omega)]
      simp only [g_zero, g_one, g_two, _root_.map_one, one_pow, one_mul,
        show (0 + 1 + 1 : ℕ) = 2 by rfl, show (0 + 1 : ℕ) = 1 by rfl]
      ring
    · rw [chainW_pendant, if_neg (by omega),
        show k + 1 + 1 + 1 = (k + 1) + 2 by omega, ih (k + 1) (by omega),
        show k + 1 + 1 = k + 2 by omega, ih k (by omega),
        show k + 1 + 1 + 1 = (k + 1) + 2 by omega, g_succ_succ (k + 1),
        show k + 1 + 1 = k + 2 by omega, g_succ_succ k]
      simp only [_root_.map_one, one_pow, one_mul]
      ring

/-- 两端带权的链（m+4 个碳，首尾两根键权均为 c）：
P = X² g_{m+2} − 2c² X g_{m+1} + c⁴ g_m。 -/
theorem charpoly_chainW_cc (m : ℕ) (c : R) :
    (chainW (m + 4) c c).charpoly =
      X ^ 2 * g R (m + 2) - 2 * C c ^ 2 * X * g R (m + 1) + C c ^ 4 * g R m := by
  rw [show m + 4 = (m + 2) + 2 by omega, chainW_pendant, if_neg (by omega),
    show m + 2 + 1 = (m + 1) + 2 by omega, charpoly_chainW_c1 c (m + 1), charpoly_chainW_c1 c m,
    show m + 1 + 1 = m + 2 by omega]
  ring

/-! ## 路径和沿链的计算 -/

/-- 前 j+1 个原子 {0, …, j}。 -/
def initSeg (n j : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) ≤ j

theorem phiOn_empty (A : Matrix (Fin n) (Fin n) R) : phiOn A ∅ = 1 := by
  have : pad (∅ : Finset (Fin n)) (charmatrix A) = 1 := by
    ext i j
    simp [pad, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [phiOn, this, det_one]

/-- 沿链走一步：若 A 只在相邻原子之间非零，则从 j 出发、终点为 0 的路径第一步只能走到 j−1。 -/
theorem pathSum_initSeg_step {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hadj : ∀ i j : Fin n, ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → A i j = 0)
    (j : ℕ) (hj : j + 1 < n) :
    pathSum A (initSeg n (j + 1)) ⟨j + 1, hj⟩ ⟨0, by omega⟩ =
      C (A ⟨j + 1, hj⟩ ⟨j, by omega⟩) *
        (if j = 0 then 1 else pathSum A (initSeg n j) ⟨j, by omega⟩ ⟨0, by omega⟩) := by
  have hmem : (⟨j + 1, hj⟩ : Fin n) ∈ initSeg n (j + 1) := by simp [initSeg]
  have herase : (initSeg n (j + 1)).erase ⟨j + 1, hj⟩ = initSeg n j := by
    ext i
    simp only [initSeg, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    omega
  rw [pathSum_of_mem _ _ _ _ hmem, herase]
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin n)]
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [if_true]
      have : (initSeg n 0).erase ⟨0, by omega⟩ = ∅ := by
        ext i
        simp only [initSeg, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff, Finset.notMem_empty, iff_false]
        omega
      rw [this, phiOn_empty]
    · have hne : (⟨j, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        simp [Fin.ext_iff, hj0]
      rw [if_neg hne, if_neg hj0]
  · intro b hb hbj
    have hb' : (b : ℕ) ≤ j := by simpa [initSeg] using hb
    have hbj' : (b : ℕ) ≠ j := fun h => hbj (Fin.ext h)
    rw [hadj _ _ (by simp only; omega), map_zero, zero_mul]
  · intro h
    exfalso
    exact h (by simp [initSeg])

theorem chainW_adj (n : ℕ) (c d : R) :
    ∀ i j : Fin n, ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → chainW n c d i j = 0 := by
  intro i j h
  simp [chainW, h]

/-- 两端带权的链中，从最后一个原子走到第 0 个原子的唯一简单路径：路径和 = c·c（剩余为空图）。 -/
theorem pathSum_chainW_cc (m : ℕ) (c : R) :
    pathSum (chainW (m + 4) c c) Finset.univ (Fin.last (m + 3)) 0 = C c * C c := by
  have hmid : ∀ (j : ℕ) (_hj : j ≤ m + 2), 1 ≤ j →
      pathSum (chainW (m + 4) c c) (initSeg (m + 4) j) ⟨j, by omega⟩ ⟨0, by omega⟩ = C c := by
    intro j
    induction j with
    | zero => intro _ h; omega
    | succ j ih =>
      intro hj _
      rw [pathSum_initSeg_step _ (chainW_adj _ c c) j (by omega)]
      by_cases hj0 : j = 0
      · subst hj0
        simp [chainW]
      · rw [if_neg hj0, ih (by omega) (by omega)]
        have : chainW (m + 4) c c ⟨j + 1, by omega⟩ ⟨j, by omega⟩ = 1 := by
          simp only [chainW, Fin.val_mk]
          rw [if_pos (by simp), if_neg (by omega), if_neg (by omega)]
        rw [this, _root_.map_one, one_mul]
  have huniv : (Finset.univ : Finset (Fin (m + 4))) = initSeg (m + 4) (m + 2 + 1) := by
    ext i
    have := i.isLt
    simp [initSeg]
    omega
  rw [huniv, show (Fin.last (m + 3)) = (⟨m + 2 + 1, by omega⟩ : Fin (m + 4)) from rfl,
    show (0 : Fin (m + 4)) = ⟨0, by omega⟩ from rfl,
    pathSum_initSeg_step _ (chainW_adj _ c c) (m + 2) (by omega), if_neg (by omega),
    hmid (m + 2) le_rfl (by omega)]
  congr 2
  simp only [chainW, Fin.val_mk]
  rw [if_pos (by simp), if_neg (by omega), if_pos (by simp)]

/-! ## 成环：电环化体系 -/

/-- 电环化体系的 Hückel 矩阵（以 β 为单位）：两端带权 c 的链，再加上首尾原子之间的作用 t。 -/
def cycMat (n : ℕ) (c t : R) : Matrix (Fin n) (Fin n) R := fun i j =>
  if ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = n) then t
  else chainW n c c i j

theorem cycMat_isSymm (n : ℕ) (c t : R) : (cycMat n c t).IsSymm :=
  IsSymm.ext fun i j => by
    simp only [cycMat]
    rw [(chainW_isSymm n c c).apply i j]
    split_ifs <;> first | rfl | (exfalso; tauto) | tauto

theorem cutBond_cycMat (m : ℕ) (c t : R) :
    cutBond (cycMat (m + 4) c t) 0 (Fin.last (m + 3)) = chainW (m + 4) c c := by
  ext i j
  have := i.isLt
  have := j.isLt
  simp only [cutBond, cycMat, chainW, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- 中间 m+2 个原子（去掉首尾两个原子）。 -/
def eMid (m : ℕ) : Fin (m + 2) ≃ Rest (0 : Fin (m + 4)) (Fin.last (m + 3)) where
  toFun i := ⟨⟨i.val + 1, by omega⟩, by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega⟩
  invFun j := ⟨j.1.val - 1, by
    have h1 := j.1.isLt
    have h2 := j.2
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h2
    omega⟩
  left_inv i := by ext; simp
  right_inv j := by
    have h2 := j.2
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h2
    ext
    simp only
    omega

theorem removeBond_cycMat (m : ℕ) (c t : R) :
    (removeBond (cycMat (m + 4) c t) 0 (Fin.last (m + 3))).charpoly = g R (m + 2) := by
  rw [← charpoly_reindex (eMid m).symm, ← charpoly_pathMat]
  congr 1
  ext i j
  simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, removeBond, eMid, Equiv.coe_fn_mk,
    cycMat, chainW, pathMat, Fin.val_mk]
  have := i.isLt
  have := j.isLt
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all)

/-- **唐敖庆 1975 (5) 式（一般形式）**：对任意 c、t，
P = X² g_{n−2} − t² g_{n−2} − 2c² X g_{n−3} + c⁴ g_{n−4} − 2t c²（n = m + 4）。 -/
theorem charpoly_cycMat (m : ℕ) (c t : R) :
    (cycMat (m + 4) c t).charpoly =
      X ^ 2 * g R (m + 2) - C t ^ 2 * g R (m + 2) - 2 * C c ^ 2 * X * g R (m + 1)
        + C c ^ 4 * g R m - 2 * C t * C c ^ 2 := by
  have h0l : (0 : Fin (m + 4)) ≠ Fin.last (m + 3) := by
    simp [Fin.ext_iff]
  rw [charpoly_bond_symm _ (cycMat_isSymm _ c t) h0l, cutBond_cycMat, charpoly_chainW_cc,
    removeBond_cycMat, pathSum_chainW_cc]
  have : cycMat (m + 4) c t 0 (Fin.last (m + 3)) = t := by
    simp [cycMat]
  rw [this]
  ring

/-- **唐敖庆 1975 (5) 式（原文形式）**：c = cos φ，t = s·ζ(1 − cos φ)，
s = +1 为对旋、s = −1 为顺旋；原文的 "∓2ζcos²φ(1 − cos φ)" 即 −2 s ζ c²(1 − c)。 -/
theorem tang1975_eq5 (m : ℕ) (c ζ s : R) (hs : s = 1 ∨ s = -1) :
    (cycMat (m + 4) c (s * ζ * (1 - c))).charpoly =
      X ^ 2 * g R (m + 2) - C ζ ^ 2 * C (1 - c) ^ 2 * g R (m + 2)
        - 2 * C c ^ 2 * X * g R (m + 1) + C c ^ 4 * g R m
        - 2 * C s * C ζ * C c ^ 2 * C (1 - c) := by
  rw [charpoly_cycMat]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  have : C (s * ζ * (1 - c)) ^ 2 = C ζ ^ 2 * C (1 - c) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← _root_.map_mul]
    congr 1
    linear_combination (ζ * (1 - c)) ^ 2 * hs2
  rw [this]
  simp only [_root_.map_mul]
  ring

end TangKiang
