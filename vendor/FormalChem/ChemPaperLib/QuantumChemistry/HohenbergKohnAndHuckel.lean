import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Hohenberg–Kohn theory and Hückel orbitals

## ModelAssumptions

The lattice is finite. States have real amplitudes and unit squared norm.
The one-particle Hamiltonian has a real symmetric kinetic matrix and a diagonal
external potential. The first density theorem assumes variational ground states
and a one-dimensional ground eigenspace for the first potential. Recovery of the
potential difference uses a shared eigenstate with full support. The constrained
search uses representable densities of total mass one.

The two-site model uses a real hopping amplitude, positive for the explicit
ground-state construction. The Hückel ring (at least three sites) and open chain
use orthonormal site orbitals, a common site energy and nearest-neighbor hopping
for independent π electrons.
-/

noncomputable section
open scoped BigOperators

namespace ChemPaperLib.QuantumChemistry.HohenbergKohnAndHuckel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 外势 v 下的离散哈密顿量 -/
def hamiltonian (T : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  T + Matrix.diagonal v

/-- 密度（振幅平方） -/
def density (ψ : ι → ℝ) : ι → ℝ := fun i => ψ i ^ 2

/-- 能量期望泛函 -/
def energy (T : Matrix ι ι ℝ) (v : ι → ℝ) (ψ : ι → ℝ) : ℝ :=
  ∑ i, ψ i * ((hamiltonian T v).mulVec ψ) i

/-- Levy–Lieb 约束搜索泛函：固定密度的动能期望下确界 -/
def levyLieb (T : Matrix ι ι ℝ) (ρ : ι → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : ι → ℝ, (∀ i, ψ i ^ 2 = ρ i) ∧ e = ∑ i, ψ i * (T.mulVec ψ) i}

/-- 双格点紧束缚模型 -/
def twoSiteH (t v1 v2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v1, t; t, v2]

/-- 双格点基态密度分量闭式 -/
def twoSiteN1 (t Δ : ℝ) : ℝ :=
  (1 - Δ / Real.sqrt (Δ ^ 2 + 4 * t ^ 2)) / 2

private theorem energy_split (T : Matrix ι ι ℝ) (v x : ι → ℝ) :
    energy T v x = (∑ i, x i * (T.mulVec x) i) + ∑ i, v i * x i ^ 2 := by
  rw [← Finset.sum_add_distrib]
  unfold energy hamiltonian
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  ring

private theorem eigen_energy (T : Matrix ι ι ℝ) (v x : ι → ℝ) (E : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (he : (hamiltonian T v).mulVec x = E • x) :
    energy T v x = E := by
  unfold energy
  rw [he]
  calc ∑ i, x i * (E • x) i = ∑ i, E * x i ^ 2 := by
         apply Finset.sum_congr rfl
         intro i _
         change x i * (E * x i) = _
         ring
       _ = E := by rw [← Finset.mul_sum, hx, mul_one]

open Matrix in
private theorem ground_kernel (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (E : ℝ)
    (hg : ∀ x : ι → ℝ, x ⬝ᵥ x = 1 → E ≤ x ⬝ᵥ H *ᵥ x)
    (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) (he : x ⬝ᵥ H *ᵥ x = E) :
    H *ᵥ x = E • x := by
  let A := H - diagonal (fun _ => E)
  have action (y : ι → ℝ) : A *ᵥ y = H *ᵥ y - E • y := by
    ext i
    simp [A, sub_mulVec]
  have psd : A.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (hH.sub (isHermitian_diagonal _))
    intro y
    rw [action]
    simp only [star_trivial, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    by_cases hy : y = 0
    · simp [hy]
    let r := Real.sqrt (y ⬝ᵥ y)
    have hp : 0 < y ⬝ᵥ y := by simpa using (dotProduct_star_self_pos_iff.mpr hy)
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hr2 : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hp.le
    have hn : (r⁻¹ • y) ⬝ᵥ (r⁻¹ • y) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, ← hr2]
      simp only [smul_eq_mul]
      field_simp
    have hy' := hg _ hn
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at hy'
    simp only [smul_eq_mul] at hy'
    rw [← hr2]
    field_simp [hr.ne'] at hy'
    nlinarith
  have hz := psd.dotProduct_mulVec_zero_iff (x := x)
  rw [action, star_trivial, dotProduct_sub, dotProduct_smul, hx, smul_eq_mul, mul_one,
    he, sub_self] at hz
  exact sub_eq_zero.mp (hz.mp rfl)

theorem hk_first (T : Matrix ι ι ℝ) (v v' : ι → ℝ) (ψ ψ' : ι → ℝ) (E E' : ℝ)
    (hT : Matrix.transpose T = T) (hψ : ∑ i, ψ i ^ 2 = 1) (hρ : ∀ i, ψ i ^ 2 = ψ' i ^ 2)
    (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (heig' : (hamiltonian T v').mulVec ψ' = E' • ψ')
    (hgnd : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E ≤ energy T v φ)
    (hgnd' : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E' ≤ energy T v' φ)
    (hnd : ∀ φ : ι → ℝ, (hamiltonian T v).mulVec φ = E • φ → ∃ c : ℝ, φ = c • ψ) :
    (hamiltonian T v).mulVec ψ' = E • ψ' ∧ (ψ' = ψ ∨ ψ' = -ψ) := by
  have hn : ∑ i, ψ' i ^ 2 = 1 := by simpa only [← hρ] using hψ
  have e := eigen_energy T v ψ E hψ heig
  have e' := eigen_energy T v' ψ' E' hn heig'
  have g := hgnd ψ' hn
  have g' := hgnd' ψ hψ
  have eq : energy T v ψ' = E := by
    rw [energy_split] at e e' g g' ⊢
    simp only [← hρ] at e' g ⊢
    linarith
  have shared : (hamiltonian T v).mulVec ψ' = E • ψ' := by
    apply ground_kernel _ _ E _ ψ' _ eq
    · exact (show T.IsHermitian by simpa [Matrix.IsHermitian] using hT).add
        (Matrix.isHermitian_diagonal v)
    · intro x hx
      exact hgnd x (by simpa only [dotProduct, ← sq] using hx)
    · simpa only [dotProduct, ← sq] using hn
  obtain ⟨c, hc⟩ := hnd _ shared
  refine ⟨shared, ?_⟩
  rw [hc] at hn
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hψ, mul_one] at hn
  have hc' : c = 1 ∨ c = -1 := by simpa using hn
  rcases hc' with h | h <;> simp [hc, h]

theorem hk_first_const (T : Matrix ι ι ℝ) (v v' : ι → ℝ) (ψ : ι → ℝ) (E E' : ℝ)
    (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (heig' : (hamiltonian T v').mulVec ψ = E' • ψ)
    (hsupp : ∀ i, ψ i ≠ 0) : ∀ i, v i - v' i = E - E' := by
  intro i
  have a := congrFun heig i
  have b := congrFun heig' i
  simp only [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul] at a b
  apply mul_right_cancel₀ (hsupp i)
  linarith only [a, b]

/-- 反例矩阵 T = diag(0, 1) -/
def diag01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![0, 1] : Fin 2 → ℝ)

/-- A site with zero amplitude can carry different potentials for the same eigenstate. -/
theorem hk_counterexample :
    Matrix.transpose diag01 = diag01 ∧
      (hamiltonian diag01 (fun _ => 0)).mulVec (![1, 0] : Fin 2 → ℝ) =
        (0 : ℝ) • (![1, 0] : Fin 2 → ℝ) ∧
      (hamiltonian diag01 (![0, 5] : Fin 2 → ℝ)).mulVec (![1, 0] : Fin 2 → ℝ) =
        (0 : ℝ) • (![1, 0] : Fin 2 → ℝ) ∧
      ¬∃ c : ℝ, ∀ i, (fun _ => 0 : Fin 2 → ℝ) i - (![0, 5] : Fin 2 → ℝ) i = c := by
  refine ⟨by simp [diag01], ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [hamiltonian, diag01, Matrix.add_mulVec, Matrix.mulVec_diagonal]
  · ext i
    fin_cases i <;> norm_num [hamiltonian, diag01, Matrix.add_mulVec, Matrix.mulVec_diagonal]
  · rintro ⟨c, hc⟩
    have h := hc 0
    have h' := hc 1
    norm_num at h h'
    linarith

theorem hk_second (T : Matrix ι ι ℝ) (v : ι → ℝ) (ψ : ι → ℝ) (E : ℝ)
    (hT : Matrix.transpose T = T) (hψ : ∑ i, ψ i ^ 2 = 1)
    (heig : (hamiltonian T v).mulVec ψ = E • ψ)
    (hgnd : ∀ φ : ι → ℝ, ∑ i, φ i ^ 2 = 1 → E ≤ energy T v φ)
    (ρ : ι → ℝ) (hρsum : ∑ i, ρ i = 1) (hρne : ∃ φ : ι → ℝ, ∀ i, φ i ^ 2 = ρ i) :
    E ≤ levyLieb T ρ + ∑ i, v i * ρ i ∧
      levyLieb T (fun i => ψ i ^ 2) + ∑ i, v i * ψ i ^ 2 = E := by
  -- The constrained search only needs the supplied variational bound.
  have _ := hT
  have lower (r : ι → ℝ) (hr : ∑ i, r i = 1) :
      ∀ e ∈ {e : ℝ | ∃ x : ι → ℝ, (∀ i, x i ^ 2 = r i) ∧ e = ∑ i, x i * (T.mulVec x) i},
        E - ∑ i, v i * r i ≤ e := by
    rintro _ ⟨x, hx, rfl⟩
    have g := hgnd x (by simpa only [hx] using hr)
    rw [energy_split] at g
    simpa only [hx, sub_le_iff_le_add] using (show E - ∑ i, v i * x i ^ 2 ≤ _ by linarith)
  have bound (r : ι → ℝ) (hr : ∑ i, r i = 1) (x : ι → ℝ) (hx : ∀ i, x i ^ 2 = r i) :
      E ≤ levyLieb T r + ∑ i, v i * r i := by
    apply sub_le_iff_le_add.mp
    exact le_csInf ⟨_, x, hx, rfl⟩ (lower r hr)
  obtain ⟨φ, hφ⟩ := hρne
  refine ⟨bound ρ hρsum φ hφ, le_antisymm ?_ (bound _ hψ ψ (fun _ => rfl))⟩
  have mem : levyLieb T (fun i => ψ i ^ 2) ≤ ∑ i, ψ i * (T.mulVec ψ) i :=
    csInf_le ⟨_, lower _ hψ⟩ ⟨ψ, fun _ => rfl, rfl⟩
  have he := eigen_energy T v ψ E hψ heig
  rw [energy_split] at he
  linarith

theorem twoSiteN1_strictAnti (t : ℝ) (ht : t ≠ 0) : StrictAntiOn (twoSiteN1 t) Set.univ := by
  apply StrictAnti.strictAntiOn
  apply strictAnti_of_deriv_neg
  intro x
  have hp : 0 < x ^ 2 + 4 * t ^ 2 := by positivity
  have hr := Real.sqrt_pos.2 hp
  have hs := Real.sq_sqrt hp.le
  have hd := ((((hasDerivAt_id x).pow 2).add_const (4 * t ^ 2)).sqrt hp.ne')
  have hq := ((hasDerivAt_id x).div hd hr.ne').const_sub 1
  rw [(hq.div_const 2).deriv (f := twoSiteN1 t)]
  norm_num only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply neg_neg_of_pos
  apply div_pos _ (sq_pos_of_pos hr)
  apply sub_pos.mpr
  field_simp
  nlinarith [sq_pos_of_ne_zero ht]

theorem twoSite_density_injective (t : ℝ) (ht : t ≠ 0) (Δ Δ' : ℝ)
    (h : twoSiteN1 t Δ = twoSiteN1 t Δ') : Δ = Δ' := by
  exact (twoSiteN1_strictAnti t ht).injOn (Set.mem_univ Δ) (Set.mem_univ Δ') h

theorem twoSite_degenerate : ¬ Function.Injective (twoSiteN1 0) := by
  intro hinj
  have h : twoSiteN1 0 1 = twoSiteN1 0 2 := by
    have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [twoSiteN1, h4]
  exact (by norm_num : (1 : ℝ) ≠ 2) (hinj h)

theorem twoSiteN1_ground_density (t Δ : ℝ) (ht : 0 < t) :
    ∃ ψ : Fin 2 → ℝ, (∀ i, ψ i * ψ i = if i = 0 then twoSiteN1 t Δ else 1 - twoSiteN1 t Δ) ∧
      ∑ i, ψ i ^ 2 = 1 ∧
      (twoSiteH t (Δ / 2) (-(Δ / 2))).mulVec ψ = (-(Real.sqrt (Δ ^ 2 + 4 * t ^ 2) / 2)) • ψ ∧
      ∀ φ : Fin 2 → ℝ, ∑ i, φ i ^ 2 = 1 →
        -(Real.sqrt (Δ ^ 2 + 4 * t ^ 2) / 2) ≤
          ∑ i, φ i * ((twoSiteH t (Δ / 2) (-(Δ / 2))).mulVec φ) i := by
  let r := Real.sqrt (Δ ^ 2 + 4 * t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = Δ ^ 2 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |Δ| < r := by
    rw [← abs_of_pos hr]
    exact sq_lt_sq.mp (by nlinarith [sq_pos_of_pos ht])
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hplus : 0 < r + Δ := by linarith
  have hminus : 0 < r - Δ := by linarith
  have hprod : (r + Δ) * (r - Δ) = 4 * t ^ 2 := by nlinarith
  let x := Real.sqrt ((r - Δ) / (2 * r))
  let y := -(r + Δ) * x / (2 * t)
  have hx : x ^ 2 = (r - Δ) / (2 * r) := Real.sq_sqrt (by positivity)
  have hy : y ^ 2 = (r + Δ) / (2 * r) := by
    dsimp only [y]
    rw [div_pow, mul_pow, hx]
    field_simp
    nlinarith only [hprod]
  have hd : twoSiteN1 t Δ = (r - Δ) / (2 * r) := by
    change (1 - Δ / r) / 2 = _
    field_simp
  refine ⟨![x, y], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hd, ← sq, hx, hy]
    field_simp
    ring
  · simp [Fin.sum_univ_two, hx, hy]
    field_simp
    ring
  · ext i
    change (twoSiteH t (Δ / 2) (-(Δ / 2))).mulVec ![x, y] i = -(r / 2) * (![x, y] i)
    fin_cases i <;> simp [twoSiteH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y] <;> field_simp
    · ring
    · linear_combination -x * hr2
  · intro φ hn
    simp only [Fin.sum_univ_two] at hn
    change -(r / 2) ≤ _
    simp [twoSiteH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    apply (le_of_mul_le_mul_left _ hplus)
    nlinarith only [sq_nonneg ((r + Δ) * φ 0 + 2 * t * φ 1),
      show (r + Δ) * (r - Δ) * φ 1 ^ 2 = 4 * t ^ 2 * φ 1 ^ 2 by rw [hprod],
      show (r + Δ) * r * (φ 0 ^ 2 + φ 1 ^ 2) = (r + Δ) * r by rw [hn, mul_one]]

/-- N 元环的"相邻"关系 -/
def cycAdj (N : ℕ) (i j : Fin N) : Prop :=
  (i.val + 1) % N = j.val ∨ (j.val + 1) % N = i.val

/-- Hückel 环状哈密顿量 -/
def hueckelRing (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun i j => if i = j then α else if cycAdj N i j then β else 0

/-- 第 k 个 Hückel 轨道能量 -/
def hueckelEnergy (N : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * k / N)

/-- 第 k 个 Hückel 实轨道系数 -/
def hueckelCoeff (N k : ℕ) (i : Fin N) : ℝ :=
  Real.cos (2 * Real.pi * k * i.val / N)

private def nextSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨if i.val + 1 < N then i.val + 1 else 0, by split <;> omega⟩

private def prevSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨if i.val = 0 then N - 1 else i.val - 1, by split <;> omega⟩

private theorem nextSite_val {N : ℕ} (i : Fin N) :
    (i.val + 1) % N = (nextSite i).val := by
  unfold nextSite
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · change (i.val + 1) % N = 0
    rw [show i.val + 1 = N by omega, Nat.mod_self]

private theorem cycle_neighbors {N : ℕ} (i j : Fin N) :
    cycAdj N i j ↔ nextSite i = j ∨ prevSite i = j := by
  simp only [cycAdj, nextSite_val, Fin.ext_iff, nextSite, prevSite]
  split_ifs <;> omega

private theorem ring_action {N : ℕ} (hN : 3 ≤ N) (α β : ℝ) (i : Fin N) (u : Fin N → ℝ) :
    (hueckelRing N α β).mulVec u i =
      α * u i + β * u (nextSite i) + β * u (prevSite i) := by
  classical
  have dist : i ≠ nextSite i ∧ i ≠ prevSite i ∧ nextSite i ≠ prevSite i := by
    simp only [ne_eq, Fin.ext_iff, nextSite, prevSite]
    split_ifs <;> omega
  have row (j : Fin N) : hueckelRing N α β i j * u j =
      ((if i = j then α * u j else 0) + (if nextSite i = j then β * u j else 0) +
        (if prevSite i = j then β * u j else 0)) := by
    simp only [hueckelRing, Matrix.of_apply, cycle_neighbors]
    split_ifs <;> simp_all
  simp [Matrix.mulVec, dotProduct, row, Finset.sum_add_distrib]

theorem hueckel_eigen (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) (k : ℕ) (hk : k ≤ N) :
    (hueckelRing N α β).mulVec (fun i => hueckelCoeff N k i) =
      fun i => hueckelEnergy N α β k * hueckelCoeff N k i := by
  -- The cyclic recurrence holds for every integer mode.
  have _ := hk
  funext i
  let θ := 2 * Real.pi * k / N
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have period : θ * N = k * (2 * Real.pi) := by dsimp [θ]; field_simp
  have coeff (j : Fin N) : hueckelCoeff N k j = Real.cos (θ * j.val) := by
    unfold hueckelCoeff θ
    congr 1
    ring
  have right : hueckelCoeff N k (nextSite i) = Real.cos (θ * i.val + θ) := by
    rw [coeff]
    change Real.cos (θ * ((if i.val + 1 < N then i.val + 1 else 0 : ℕ) : ℝ)) = _
    split_ifs with hi
    · push_cast
      ring_nf
    · have hend : (i.val : ℝ) + 1 = N := by exact_mod_cast (show i.val + 1 = N by omega)
      rw [← mul_add_one, hend, period, Real.cos_nat_mul_two_pi]
      simp
  have left : hueckelCoeff N k (prevSite i) = Real.cos (θ * i.val - θ) := by
    rw [coeff]
    change Real.cos (θ * ((if i.val = 0 then N - 1 else i.val - 1 : ℕ) : ℝ)) = _
    split_ifs with hi
    · rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, period, mul_one,
        Real.cos_nat_mul_two_pi_sub, hi]
      simp
    · rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, mul_one]
  rw [ring_action hN, right, left, coeff]
  change _ = (α + 2 * β * Real.cos θ) * Real.cos (θ * i.val)
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem hueckelCoeff_zero (N k : ℕ) (hN : 0 < N) : hueckelCoeff N k ⟨0, hN⟩ = 1 := by
  simp [hueckelCoeff]

theorem hueckel_pairing (N : ℕ) (hN : 1 ≤ N) (α β : ℝ) (k : ℕ) (hk : k ≤ N) :
    hueckelEnergy N α β k = hueckelEnergy N α β (N - k) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold hueckelEnergy
  rw [Nat.cast_sub hk, show 2 * Real.pi * ((N : ℝ) - k) / N =
    2 * Real.pi - 2 * Real.pi * k / N by field_simp, Real.cos_two_pi_sub]

theorem hueckel_cos_sum_zero (N : ℕ) (hN : 2 ≤ N) :
    ∑ k : Fin N, Real.cos (2 * Real.pi * k.val / N) = 0 := by
  have h := (Complex.isPrimitiveRoot_exp N (by omega)).geom_sum_eq_zero hN
  have hre := congrArg Complex.re h
  rw [Complex.re_sum] at hre
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (2 * Real.pi * j / N))]
  convert hre using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem hueckel_trace (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) :
    ∑ k : Fin N, hueckelEnergy N α β k.val = N * α := by
  simp [hueckelEnergy, Finset.sum_add_distrib, ← Finset.mul_sum,
    hueckel_cos_sum_zero N (by omega)]

theorem hueckelEnergy_not_const (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : β ≠ 0) :
    ∃ k l : ℕ, hueckelEnergy N 0 β k ≠ hueckelEnergy N 0 β l := by
  refine ⟨0, 1, ?_⟩
  have hp : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 2 * Real.pi / N := by positivity
  have hlt : 2 * Real.pi / N < 2 * Real.pi := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < N)).2
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp)]
  have hcos : Real.cos (2 * Real.pi / N) ≠ 1 := fun h =>
    hpos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp h)
  intro he
  simp only [hueckelEnergy, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Real.cos_zero,
    mul_one, zero_add] at he
  apply hcos
  apply mul_left_cancel₀ (show 2 * β ≠ 0 by positivity)
  linarith

theorem hueckel_totalPiEnergy (N : ℕ) (α β : ℝ) (S : Finset (Fin N)) :
    ∑ k ∈ S, 2 * hueckelEnergy N α β k.val =
      2 * (S.card : ℝ) * α + 4 * β * ∑ k ∈ S, Real.cos (2 * Real.pi * k.val / N) := by
  simp only [hueckelEnergy, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- 开链共轭多烯的三对角 Hückel 矩阵 -/
def openChainH (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then α else if i.val + 1 = j.val ∨ j.val + 1 = i.val then β else 0

/-- 开链正弦系数（碳索引 i = 0..N−1，模式 k = 1..N） -/
def openCoeff (N k : ℕ) (i : Fin N) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * ((i.val : ℝ) + 1) / ((N : ℝ) + 1))

/-- 开链本征值 -/
def openEnergy (N : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  α + 2 * β * Real.cos (Real.pi * k / ((N : ℝ) + 1))

theorem openChain_eigen (N : ℕ) (hN : 1 ≤ N) (α β : ℝ) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (openChainH N α β).mulVec (fun i => openCoeff N k i) =
      fun i => openEnergy N α β k * openCoeff N k i := by
  classical
  -- The zero boundary values also hold outside the physical mode range.
  have _ := And.intro hN (And.intro hk hkN)
  funext i
  let θ := Real.pi * k / ((N : ℝ) + 1)
  let u (j : ℕ) := Real.sin (θ * (j + 1))
  have coeff (j : Fin N) : openCoeff N k j = u j.val := by
    unfold openCoeff u θ
    congr 1
    ring
  have rightEnd : u N = 0 := by
    unfold u θ
    rw [div_mul_cancel₀ _ (by positivity), mul_comm, Real.sin_nat_mul_pi]
  let left := Real.sin (θ * i.val)
  have row (j : Fin N) : openChainH N α β i j * u j.val =
      (if i.val = j.val then α * u i.val else 0) +
      (if i.val + 1 = j.val then β * u (i.val + 1) else 0) +
      (if i.val ≠ 0 ∧ i.val - 1 = j.val then β * left else 0) := by
    simp only [openChainH, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
    have hj : (j.val : ℝ) + 1 = i.val := by exact_mod_cast (show j.val + 1 = i.val by omega)
    simp [u, left, hj]
  have action : (openChainH N α β).mulVec (fun j => openCoeff N k j) i =
      α * u i.val + β * u (i.val + 1) + β * left := by
    simp only [Matrix.mulVec, dotProduct, coeff, row, Finset.sum_add_distrib]
    have pick (m : ℕ) (b : ℝ) : (∑ j : Fin N, if m = j.val then b else 0) =
        if m < N then b else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if m = j then b else 0)]
      simp
    rw [pick, pick, ite_eq_left i.isLt]
    have rightTerm : (if i.val + 1 < N then β * u (i.val + 1) else 0) =
        β * u (i.val + 1) := by
      split_ifs with h
      · rfl
      · simp [show i.val + 1 = N by omega, rightEnd]
    rw [rightTerm]
    by_cases hi : i.val = 0
    · simp [hi, left]
    · simp [hi, pick, show i.val - 1 < N by omega]
  rw [action, coeff]
  let a := θ * ((i.val : ℝ) + 1)
  have hl : left = Real.sin (a - θ) := by unfold left a; congr 1; ring
  have hr : u (i.val + 1) = Real.sin (a + θ) := by unfold u a; push_cast; congr 1; ring
  rw [hl, hr, Real.sin_add, Real.sin_sub]
  change _ = (α + 2 * β * Real.cos θ) * Real.sin a
  change α * Real.sin a + _ + _ = _
  ring

end ChemPaperLib.QuantumChemistry.HohenbergKohnAndHuckel
