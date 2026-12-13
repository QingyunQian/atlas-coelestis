import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# OR-02 · Periodic and antiperiodic annulenes

The model has one orbital at each of `n+1 ≥ 3` sites, real uniform on-site energy `α`,
and uniform real nearest-neighbor hopping `β` up to a sign on the closing bond.
`twisted = false` gives the periodic Hückel ring and `twisted = true` gives a single
opposite-sign closing bond in the Möbius ring. This is a fixed, independent-electron
model with equal hopping magnitudes. Complex Fourier modes diagonalize the linear map:
the boundary sign selects the phase, and the two shifts contribute inverse phases.
For half filling, there are as many electrons as sites, the hopping is negative,
and two electrons occupy each spatial orbital in increasing energy order. Counting
levels below and at `α` distinguishes a filled shell from partial occupation of two
degenerate levels. The model does not address geometric relaxation or experimental
aromaticity.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Organic

open Module Module.End

/-- Sign on the bond closing the ring. -/
def closureSign (twisted : Bool) : ℂ := if twisted then -1 else 1

/-- The forward shift, with the boundary sign applied only at the last site. -/
def forwardShift (n : ℕ) (twisted : Bool) : End ℂ (Fin (n + 1) → ℂ) where
  toFun v := Fin.lastCases (closureSign twisted * v 0) (fun i => v i.succ)
  map_add' v w := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [mul_add]
  map_smul' c v := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [mul_left_comm]

/-- The backward shift, with the same boundary sign applied at site zero. -/
def backwardShift (n : ℕ) (twisted : Bool) : End ℂ (Fin (n + 1) → ℂ) where
  toFun v := Fin.cases (closureSign twisted * v (Fin.last n)) (fun i => v i.castSucc)
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
  map_smul' c v := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]

/-- One-electron Hamiltonian of the signed cycle. -/
def ringHamiltonian (n : ℕ) (twisted : Bool) (α β : ℝ) :
    End ℂ (Fin (n + 1) → ℂ) :=
  (α : ℂ) • LinearMap.id + (β : ℂ) • (forwardShift n twisted + backwardShift n twisted)

/-- Allowed angles start at zero in the Hückel ring and at half a step in the Möbius ring. -/
def ringAngle (n : ℕ) (twisted : Bool) (k : Fin (n + 1)) : ℝ :=
  (2 * (k.val : ℝ) + (if twisted then 1 else 0)) * Real.pi / ((n : ℝ) + 1)

/-- Orbital energy of a Fourier mode. -/
def ringEnergy (n : ℕ) (twisted : Bool) (α β : ℝ) (k : Fin (n + 1)) : ℝ :=
  α + 2 * β * Real.cos (ringAngle n twisted k)

private def phase (n : ℕ) (twisted : Bool) (k : Fin (n + 1)) : ℂ :=
  Complex.exp ((ringAngle n twisted k : ℂ) * Complex.I)

private theorem phase_pow (n : ℕ) (twisted : Bool) (k : Fin (n + 1)) :
    phase n twisted k ^ (n + 1) = closureSign twisted := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  unfold phase
  rw [← Complex.exp_natCast_mul]
  have h :
      (↑(n + 1) : ℂ) * ((ringAngle n twisted k : ℂ) * Complex.I) =
      (k.val : ℂ) * (2 * Real.pi * Complex.I) +
        (if twisted then Real.pi * Complex.I else 0) := by
    simp only [ringAngle, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_add,
      Nat.cast_one]
    cases twisted <;> simp <;> field_simp
  rw [h, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]
  cases twisted <;> simp [closureSign, Complex.exp_pi_mul_I]

private theorem phase_injective (n : ℕ) (twisted : Bool) :
    Function.Injective (phase n twisted) := by
  intro j k h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hreal := congrArg Complex.im hm
  have hangle : ringAngle n twisted j = ringAngle n twisted k + (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using hreal
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hd : (j.val : ℝ) - (k.val : ℝ) = m * ((n : ℝ) + 1) := by
    unfold ringAngle at hangle
    field_simp at hangle
    nlinarith only [hangle]
  have hj : (j.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast j.isLt
  have hk : (k.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast k.isLt
  have h0j : (0 : ℝ) ≤ j.val := by positivity
  have h0k : (0 : ℝ) ≤ k.val := by positivity
  have hmlo : (-1 : ℝ) < m := by
    apply (mul_lt_mul_iff_of_pos_right hn).mp
    rw [← hd]
    linarith
  have hmhi : (m : ℝ) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right hn).mp
    rw [← hd]
    linarith
  have hmlo' : (-1 : ℤ) < m := by exact_mod_cast hmlo
  have hmhi' : m < (1 : ℤ) := by exact_mod_cast hmhi
  have hmzero : m = 0 := by omega
  apply Fin.ext
  have heq : (j.val : ℝ) = k.val := sub_eq_zero.mp (by simpa [hmzero] using hd)
  exact_mod_cast heq

private def mode (n : ℕ) (z : ℂ) (i : Fin (n + 1)) : ℂ := z ^ i.val

private theorem mode_ne_zero (n : ℕ) (z : ℂ) : mode n z ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [mode] at this

private theorem forward_mode (n : ℕ) (twisted : Bool) (z : ℂ)
    (hclose : z ^ (n + 1) = closureSign twisted) :
    forwardShift n twisted (mode n z) = z • mode n z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [forwardShift, mode, pow_succ'] using hclose.symm
  · simp [forwardShift, mode, pow_succ']

private theorem backward_mode (n : ℕ) (twisted : Bool) (z : ℂ) (hz : z ≠ 0)
    (hclose : z ^ (n + 1) = closureSign twisted) :
    backwardShift n twisted (mode n z) = z⁻¹ • mode n z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hsign : closureSign twisted * closureSign twisted = 1 := by
      cases twisted <;> norm_num [closureSign]
    simp only [backwardShift, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero, mode,
      Fin.val_last, Pi.smul_apply, Fin.val_zero, pow_zero, smul_eq_mul, mul_one]
    apply (mul_left_cancel₀ hz)
    rw [mul_left_comm, ← pow_succ', hclose, hsign, mul_inv_cancel₀ hz]
  · simp [backwardShift, mode, pow_succ', ← mul_assoc, inv_mul_cancel₀ hz]

/-- OR-02.1. The orbital energies, including multiplicity, in either boundary condition. -/
theorem ring_eigenbasis (n : ℕ) (twisted : Bool) (α β : ℝ) (_hsize : 2 ≤ n) :
    ∃ b : Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ),
      ∀ k, (ringHamiltonian n twisted α β).HasEigenvector (ringEnergy n twisted α β k : ℂ)
        (b k) := by
  let z := phase n twisted
  let v := fun k => mode n (z k)
  have hf (k : Fin (n + 1)) : forwardShift n twisted (v k) = z k • v k :=
    forward_mode n twisted _ (phase_pow n twisted k)
  have hv : LinearIndependent ℂ v :=
    (forwardShift n twisted).eigenvectors_linearIndependent' z (phase_injective n twisted) v
      (fun k => ⟨mem_eigenspace_iff.mpr (hf k), mode_ne_zero n (z k)⟩)
  let b := basisOfLinearIndependentOfCardEqFinrank hv (finrank_fintype_fun_eq_card ℂ).symm
  refine ⟨b, fun k => ?_⟩
  have hb : b k = v k := by simp [b]
  rw [hb]
  refine ⟨mem_eigenspace_iff.mpr ?_, mode_ne_zero n (z k)⟩
  have hback := backward_mode n twisted _ (Complex.exp_ne_zero _) (phase_pow n twisted k)
  have hcos : z k + (z k)⁻¹ = 2 * (Real.cos (ringAngle n twisted k) : ℂ) := by
    simp only [z, phase, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    rw [show -(↑(ringAngle n twisted k) * Complex.I) =
      (-(ringAngle n twisted k : ℂ)) * Complex.I by ring]
    ring
  change backwardShift n twisted (v k) = (z k)⁻¹ • v k at hback
  simp only [ringHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hf k]
  rw [hback, ← add_smul, smul_smul, ← add_smul, hcos]
  congr 1
  rw [ringEnergy]
  push_cast
  ring

/-- Mode indices whose orbital energies are strictly below the on-site energy. -/
def bondingIndices (n : ℕ) (twisted : Bool) (α β : ℝ) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun k => ringEnergy n twisted α β k < α)).map Fin.valEmbedding

/-- Mode indices whose orbital energies equal the on-site energy. -/
def nonbondingIndices (n : ℕ) (twisted : Bool) (α β : ℝ) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun k => ringEnergy n twisted α β k = α)).map Fin.valEmbedding

-- The angular index is measured in quarter turns, with denominator the number of sites.
private def quarterIndex (twisted : Bool) (k : ℕ) : ℕ :=
  4 * k + if twisted then 2 else 0

private theorem angle_eq_scaled (n : ℕ) (twisted : Bool) (k : Fin (n + 1)) :
    ringAngle n twisted k = (quarterIndex twisted k : ℝ) * (Real.pi / (2 * (n + 1))) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  cases twisted <;> simp [ringAngle, quarterIndex, Nat.cast_add] <;> field_simp <;> ring

private theorem quarter_eq_scaled (n q : ℕ) :
    (q : ℝ) * Real.pi / 2 = ((q * (n + 1) : ℕ) : ℝ) * (Real.pi / (2 * (n + 1))) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private theorem angle_bounds (n : ℕ) (twisted : Bool) (k : Fin (n + 1)) :
    0 ≤ ringAngle n twisted k ∧ ringAngle n twisted k < 2 * Real.pi := by
  have hs : 0 < Real.pi / (2 * (↑n + 1)) := by positivity
  have hk := k.isLt
  have h : quarterIndex twisted k < 4 * (n + 1) := by
    cases twisted <;> simp [quarterIndex] <;> omega
  have h' : (quarterIndex twisted k : ℝ) < ((4 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast h
  refine ⟨by rw [angle_eq_scaled]; positivity, ?_⟩
  have hq := quarter_eq_scaled n 4
  norm_num only [Nat.cast_ofNat] at hq
  rw [angle_eq_scaled, show 2 * Real.pi = (4 : ℝ) * Real.pi / 2 by ring, hq]
  exact mul_lt_mul_of_pos_right h' hs

private theorem cos_pos_one_turn {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi) :
    0 < Real.cos θ ↔ θ < Real.pi / 2 ∨ 3 * Real.pi / 2 < θ := by
  constructor
  · intro hcos
    by_contra! hmiddle
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le hmiddle.1 (by linarith [hmiddle.2])).not_gt hcos
  · rintro (h | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    · rw [← Real.cos_two_pi_sub θ]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

private theorem cos_zero_one_turn {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi) :
    Real.cos θ = 0 ↔ θ = Real.pi / 2 ∨ θ = 3 * Real.pi / 2 := by
  have hthree : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [← Real.cos_two_pi_sub, show 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 by ring,
      Real.cos_pi_div_two]
  constructor
  · intro h
    have hmiddle : Real.pi / 2 ≤ θ ∧ θ ≤ 3 * Real.pi / 2 := by
      have houtside : ¬ (θ < Real.pi / 2 ∨ 3 * Real.pi / 2 < θ) :=
        fun hlt => ((cos_pos_one_turn h0 h2).mpr hlt).ne' h
      push Not at houtside
      exact houtside
    by_contra! hstrict
    exact (Real.cos_neg_of_pi_div_two_lt_of_lt
      (lt_of_le_of_ne hmiddle.1 (Ne.symm hstrict.1))
      (by linarith [lt_of_le_of_ne hmiddle.2 hstrict.2])).ne h
  · rintro (rfl | rfl)
    · exact Real.cos_pi_div_two
    · exact hthree

private theorem mem_bondingIndices (n : ℕ) (twisted : Bool) (α β : ℝ) (hβ : β < 0)
    (k : ℕ) :
    k ∈ bondingIndices n twisted α β ↔
      k < n + 1 ∧ (quarterIndex twisted k < n + 1 ∨ 3 * (n + 1) < quarterIndex twisted k) := by
  have hsector (i : Fin (n + 1)) :
      ringEnergy n twisted α β i < α ↔
      quarterIndex twisted i < n + 1 ∨ 3 * (n + 1) < quarterIndex twisted i := by
    have hs : 0 < Real.pi / (2 * (↑n + 1)) := by positivity
    have htwo : 2 * β < 0 := by linarith
    have hangle := angle_bounds n twisted i
    rw [ringEnergy, add_lt_iff_neg_left, mul_neg_iff]
    simp only [htwo, not_lt_of_gt htwo, false_and, true_and, false_or]
    have hq1 := quarter_eq_scaled n 1
    have hq3 := quarter_eq_scaled n 3
    norm_num only [Nat.cast_one, one_mul] at hq1
    norm_num only [Nat.cast_ofNat] at hq3
    rw [cos_pos_one_turn hangle.1 hangle.2, angle_eq_scaled, hq1, hq3,
      mul_lt_mul_iff_of_pos_right hs, mul_lt_mul_iff_of_pos_right hs]
    norm_cast
  simp only [bondingIndices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, (hsector i).mp hi⟩
  · rintro ⟨hk, hi⟩
    exact ⟨⟨k, hk⟩, (hsector ⟨k, hk⟩).mpr hi, rfl⟩

private theorem mem_nonbondingIndices (n : ℕ) (twisted : Bool) (α β : ℝ) (hβ : β < 0)
    (k : ℕ) :
    k ∈ nonbondingIndices n twisted α β ↔
      k < n + 1 ∧ (quarterIndex twisted k = n + 1 ∨ quarterIndex twisted k = 3 * (n + 1)) := by
  have hsector (i : Fin (n + 1)) :
      ringEnergy n twisted α β i = α ↔
      quarterIndex twisted i = n + 1 ∨ quarterIndex twisted i = 3 * (n + 1) := by
    have hs : Real.pi / (2 * (↑n + 1)) ≠ 0 := by positivity
    have htwo : 2 * β ≠ 0 := by linarith
    have hangle := angle_bounds n twisted i
    simp only [ringEnergy, add_eq_left, mul_eq_zero, htwo, false_or]
    have hq1 := quarter_eq_scaled n 1
    have hq3 := quarter_eq_scaled n 3
    norm_num only [Nat.cast_one, one_mul] at hq1
    norm_num only [Nat.cast_ofNat] at hq3
    rw [cos_zero_one_turn hangle.1 hangle.2, angle_eq_scaled, hq1, hq3,
      mul_left_inj' hs, mul_left_inj' hs]
    norm_cast
  simp only [nonbondingIndices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, (hsector i).mp hi⟩
  · rintro ⟨hk, hi⟩
    exact ⟨⟨k, hk⟩, (hsector ⟨k, hk⟩).mpr hi, rfl⟩

private theorem card_range_union_Ico (a b c : ℕ) (hab : a ≤ b) :
    (Finset.range a ∪ Finset.Ico b c).card = a + (c - b) := by
  rw [Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

/-- OR-02.2. A half-filled `4m` ring closes its shell in the Möbius model. The
periodic model has two orbitals at the on-site energy and one fewer below it. -/
theorem halfFilled_four_mul (n m : ℕ) (twisted : Bool) (α β : ℝ)
    (hsize : 2 ≤ n) (hcount : n + 1 = 4 * m) (hβ : β < 0) :
    (bondingIndices n twisted α β).card = (if twisted then 2 * m else 2 * m - 1) ∧
      (nonbondingIndices n twisted α β).card = (if twisted then 0 else 2) := by
  have hm : 0 < m := by omega
  have hlow : bondingIndices n twisted α β =
      Finset.range m ∪ Finset.Ico (if twisted then 3 * m else 3 * m + 1) (4 * m) := by
    ext k
    rw [mem_bondingIndices n twisted α β hβ]
    cases twisted <;> simp [quarterIndex, hcount] <;> omega
  have hmid : nonbondingIndices n twisted α β =
      if twisted then ∅ else {m, 3 * m} := by
    ext k
    rw [mem_nonbondingIndices n twisted α β hβ]
    cases twisted <;> simp [quarterIndex, hcount] <;> omega
  have hne : m ≠ 3 * m := by omega
  constructor
  · rw [hlow, card_range_union_Ico]
    · cases twisted <;> simp <;> omega
    · cases twisted <;> simp <;> omega
  · rw [hmid]
    cases twisted <;> simp [hne]

/-- OR-02.3. A half-filled `4m+2` ring closes its shell in the Hückel model. The
antiperiodic model has two orbitals at the on-site energy and one fewer below it. -/
theorem halfFilled_four_mul_add_two (n m : ℕ) (twisted : Bool) (α β : ℝ)
    (hsize : 2 ≤ n) (hcount : n + 1 = 4 * m + 2) (hβ : β < 0) :
    (bondingIndices n twisted α β).card = (if twisted then 2 * m else 2 * m + 1) ∧
      (nonbondingIndices n twisted α β).card = (if twisted then 2 else 0) := by
  have hm : 0 < m := by omega
  have hlow : bondingIndices n twisted α β =
      Finset.range (if twisted then m else m + 1) ∪ Finset.Ico (3 * m + 2) (4 * m + 2) := by
    ext k
    rw [mem_bondingIndices n twisted α β hβ]
    cases twisted <;> simp [quarterIndex, hcount] <;> omega
  have hmid : nonbondingIndices n twisted α β =
      if twisted then {m, 3 * m + 1} else ∅ := by
    ext k
    rw [mem_nonbondingIndices n twisted α β hβ]
    cases twisted <;> simp [quarterIndex, hcount] <;> omega
  have hne : m ≠ 3 * m + 1 := by omega
  constructor
  · rw [hlow, card_range_union_Ico]
    · cases twisted <;> simp <;> omega
    · cases twisted <;> simp <;> omega
  · rw [hmid]
    cases twisted <;> simp [hne]

end Coelestis.Organic
