import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marcus electron transfer

The reactant and product diabatic free energies have the same positive force constant.
In the zero-coupling approximation the transition state is their crossing. The driving
force is the negative of the standard reaction free energy. The cross relation assumes
an arithmetic mean for the reorganization energy and a geometric mean for the prefactor.

Reference: R. A. Marcus, Rev. Mod. Phys. 65 (1993), 599–610, Eqs. (5a,b), (9), (10).
-/

namespace ChemPaperLib.Electrochemistry.Marcus

noncomputable section

def G_R (k qR q : ℝ) : ℝ := (1 / 2) * k * (q - qR) ^ 2

def G_P (k qP dG0 q : ℝ) : ℝ := (1 / 2) * k * (q - qP) ^ 2 + dG0

def reorgEnergy (k qR qP : ℝ) : ℝ := (1 / 2) * k * (qP - qR) ^ 2

def qTS (k qR qP dG0 : ℝ) : ℝ := (qR + qP) / 2 + dG0 / (k * (qP - qR))

def marcusBarrier (lam dG0 : ℝ) : ℝ := (lam + dG0) ^ 2 / (4 * lam)

def transferCoeff (lam dG0 : ℝ) : ℝ := (1 / 2) * (1 + dG0 / lam)

def marcusRate (A lam kBT dG0 : ℝ) : ℝ := A * Real.exp (-marcusBarrier lam dG0 / kBT)

def marcusRateOfDrivingForce (A lam kBT F : ℝ) : ℝ := marcusRate A lam kBT (-F)

def crossReorg (lam11 lam22 : ℝ) : ℝ := (lam11 + lam22) / 2

def eqConst (kBT dG12 : ℝ) : ℝ := Real.exp (-dG12 / kBT)

def crossFactor (lam12 kBT dG12 : ℝ) : ℝ := Real.exp (-dG12 ^ 2 / (2 * lam12 * kBT))

section Parabolas

variable {k qR qP : ℝ}

theorem reorgEnergy_pos (hk : 0 < k) (hq : qR ≠ qP) : 0 < reorgEnergy k qR qP :=
  mul_pos (mul_pos (by norm_num) hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq.symm))

theorem G_R_at_qP_sub_qR (_hk : 0 < k) (_hq : qR ≠ qP) :
    G_R k qR qP - G_R k qR qR = reorgEnergy k qR qP := by
  simp [G_R, reorgEnergy]

theorem G_P_at_qR_sub_qP (_hk : 0 < k) (_hq : qR ≠ qP) (dG0 : ℝ) :
    G_P k qP dG0 qR - G_P k qP dG0 qP = reorgEnergy k qR qP := by
  unfold G_P reorgEnergy
  ring

theorem crossing_iff_eq_qTS (hk : 0 < k) (hq : qR ≠ qP) (dG0 q : ℝ) :
    G_R k qR q = G_P k qP dG0 q ↔ q = qTS k qR qP dG0 := by
  unfold G_R G_P qTS
  have hden := mul_ne_zero hk.ne' (sub_ne_zero.mpr hq.symm)
  conv_rhs => rw [add_comm, ← sub_eq_iff_eq_add, eq_div_iff hden]
  constructor <;> intro h <;> linarith only [h]

theorem marcusBarrier_from_parabolas (hk : 0 < k) (hq : qR ≠ qP) (dG0 : ℝ) :
    G_R k qR (qTS k qR qP dG0) - G_R k qR qR = marcusBarrier (reorgEnergy k qR qP) dG0 := by
  unfold G_R qTS marcusBarrier reorgEnergy
  field_simp [hk.ne', sub_ne_zero.mpr hq.symm]
  ring

end Parabolas

section Barrier

variable {lam : ℝ}

theorem marcusBarrier_nonneg («hλ» : 0 < lam) (dG0 : ℝ) : 0 ≤ marcusBarrier lam dG0 :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem marcusBarrier_eq_zero_iff («hλ» : 0 < lam) (dG0 : ℝ) :
    marcusBarrier lam dG0 = 0 ↔ dG0 = -lam := by
  simp [marcusBarrier, «hλ».ne', add_eq_zero_iff_neg_eq, eq_comm (a := -lam)]

private theorem transferCoeff_eq_div («hλ» : 0 < lam) (dG0 : ℝ) :
    transferCoeff lam dG0 = (lam + dG0) / (2 * lam) := by
  unfold transferCoeff
  field_simp

theorem hasDerivAt_marcusBarrier («hλ» : 0 < lam) (dG0 : ℝ) :
    HasDerivAt (marcusBarrier lam) (transferCoeff lam dG0) dG0 := by
  have h := (((hasDerivAt_id dG0).const_add lam).fun_pow 2).div_const (4 * lam)
  convert h using 1 <;> try rfl
  rw [transferCoeff_eq_div «hλ»]
  simp only [id_eq]
  ring

theorem transferCoeff_mem_Ioo_iff («hλ» : 0 < lam) (dG0 : ℝ) :
    |dG0| < lam ↔ 0 < transferCoeff lam dG0 ∧ transferCoeff lam dG0 < 1 := by
  have hden : 0 < 2 * lam := by positivity
  rw [abs_lt, transferCoeff_eq_div «hλ», lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem transferCoeff_selfExchange («hλ» : 0 < lam) : transferCoeff lam 0 = 1 / 2 := by
  rw [transferCoeff_eq_div «hλ», add_zero]
  field_simp

theorem transferCoeff_activationless («hλ» : 0 < lam) : transferCoeff lam (-lam) = 0 := by
  simp [transferCoeff_eq_div «hλ»]

theorem transferCoeff_neg_iff («hλ» : 0 < lam) (dG0 : ℝ) :
    dG0 < -lam ↔ transferCoeff lam dG0 < 0 := by
  rw [transferCoeff_eq_div «hλ», div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Barrier

section Rate

variable {A lam kBT : ℝ}

private theorem marcusRate_mem_Ioc (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT) (dG0 : ℝ) :
    marcusRate A lam kBT dG0 ∈ Set.Ioc 0 A := by
  refine ⟨mul_pos hA (Real.exp_pos _), mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr ?_)⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (marcusBarrier_nonneg «hλ» dG0)) hT.le

theorem marcusRate_pos (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT) (dG0 : ℝ) :
    0 < marcusRate A lam kBT dG0 :=
  (marcusRate_mem_Ioc hA «hλ» hT dG0).1

theorem marcusRate_le_A (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT) (dG0 : ℝ) :
    marcusRate A lam kBT dG0 ≤ A :=
  (marcusRate_mem_Ioc hA «hλ» hT dG0).2

theorem marcusRate_eq_A_iff (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT) (dG0 : ℝ) :
    marcusRate A lam kBT dG0 = A ↔ dG0 = -lam := by
  simp [marcusRate, hA.ne', Real.exp_eq_one_iff, hT.ne', marcusBarrier_eq_zero_iff «hλ»]

private theorem rate_lt_of_sq_lt (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT)
    {F₁ F₂ : ℝ} (h : (lam - F₂) ^ 2 < (lam - F₁) ^ 2) :
    marcusRateOfDrivingForce A lam kBT F₁ < marcusRateOfDrivingForce A lam kBT F₂ := by
  apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) hA
  apply div_lt_div_of_pos_right (neg_lt_neg _) hT
  exact div_lt_div_of_pos_right h (by positivity : 0 < 4 * lam)

theorem marcusRate_normal_strictMono (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT) :
    StrictMonoOn (marcusRateOfDrivingForce A lam kBT) (Set.Iic lam) := by
  intro x hx y hy hxy
  apply rate_lt_of_sq_lt hA «hλ» hT
  exact (sq_lt_sq₀ (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)).mpr (sub_lt_sub_left hxy lam)

theorem marcusRate_inverted_strictAnti (hA : 0 < A) («hλ» : 0 < lam) (hT : 0 < kBT) :
    StrictAntiOn (marcusRateOfDrivingForce A lam kBT) (Set.Ici lam) := by
  intro x hx y hy hxy
  apply rate_lt_of_sq_lt hA «hλ» hT
  rw [sub_sq_comm lam x, sub_sq_comm lam y]
  exact (sq_lt_sq₀ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)).mpr (sub_lt_sub_right hxy lam)

end Rate

section CrossRelation

variable {lam11 lam22 lam12 A11 A22 A12 kBT : ℝ}

private theorem crossReorg_pos (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) : 0 < lam12 := by
  rw [hMix, crossReorg]
  positivity

private theorem selfBarrier («hλ» : 0 < lam11) : marcusBarrier lam11 0 = lam11 / 4 := by
  simp only [marcusBarrier, add_zero]
  field_simp

theorem marcus_cross_barrier (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) (dG12 : ℝ) :
    marcusBarrier lam12 dG12 = (marcusBarrier lam11 0 + marcusBarrier lam22 0) / 2 +
      dG12 / 2 + dG12 ^ 2 / (4 * lam12) := by
  rw [selfBarrier h11, selfBarrier h22, marcusBarrier]
  have h12 := crossReorg_pos h11 h22 hMix
  field_simp
  rw [hMix, crossReorg]
  ring

theorem marcus_cross_relation (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) (hT : 0 < kBT) (hA11 : 0 < A11) (hA22 : 0 < A22)
    (hA : A12 = Real.sqrt (A11 * A22)) (dG12 : ℝ) :
    marcusRate A12 lam12 kBT dG12 = Real.sqrt
      (marcusRate A11 lam11 kBT 0 * marcusRate A22 lam22 kBT 0 *
        eqConst kBT dG12 * crossFactor lam12 kBT dG12) := by
  have h12 := crossReorg_pos h11 h22 hMix
  have hA12 : 0 < A12 := hA ▸ Real.sqrt_pos.2 (mul_pos hA11 hA22)
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (marcusRate_pos hA12 h12 hT dG12)).mpr
  unfold marcusRate eqConst crossFactor
  rw [hA, mul_mul_mul_comm, Real.mul_self_sqrt (mul_pos hA11 hA22).le]
  calc
    _ = (A11 * A22) * Real.exp (-marcusBarrier lam11 0 / kBT - marcusBarrier lam22 0 / kBT +
          -dG12 / kBT + -dG12 ^ 2 / (2 * lam12 * kBT)) := by
      rw [← Real.exp_add, marcus_cross_barrier h11 h22 hMix]
      congr 2
      ring
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, sub_eq_add_neg, ← neg_div, Real.exp_add]
      ring

/-- The denominator in the logarithmic cross-factor formula, including its strict sign. -/
theorem log_crossFactor_denominator (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) (hT : 0 < kBT) (hA11 : 0 < A11) (hA22 : 0 < A22) :
    let D := 4 * Real.log (marcusRate A11 lam11 kBT 0 * marcusRate A22 lam22 kBT 0 / (A11 * A22))
    D = -2 * lam12 / kBT ∧ D < 0 := by
  dsimp only
  unfold marcusRate
  rw [mul_mul_mul_comm, mul_div_cancel_left₀ _ (mul_pos hA11 hA22).ne', ← Real.exp_add,
    Real.log_exp, selfBarrier h11, selfBarrier h22]
  have h : 4 * (-(lam11 / 4) / kBT + -(lam22 / 4) / kBT) = -2 * lam12 / kBT := by
    rw [hMix, crossReorg]
    ring
  exact ⟨h, h.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (crossReorg_pos h11 h22 hMix)) hT)⟩

theorem log_crossFactor_eq (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) (hT : 0 < kBT) (hA11 : 0 < A11) (hA22 : 0 < A22)
    (dG12 : ℝ) :
    Real.log (crossFactor lam12 kBT dG12) = (Real.log (eqConst kBT dG12)) ^ 2 /
      (4 * Real.log (marcusRate A11 lam11 kBT 0 * marcusRate A22 lam22 kBT 0 / (A11 * A22))) := by
  rw [(log_crossFactor_denominator h11 h22 hMix hT hA11 hA22).1]
  simp only [crossFactor, eqConst, Real.log_exp]
  have h12 := crossReorg_pos h11 h22 hMix
  field_simp

theorem crossFactor_pos_le_one («hλ» : 0 < lam12) (hT : 0 < kBT) (dG12 : ℝ) :
    0 < crossFactor lam12 kBT dG12 ∧ crossFactor lam12 kBT dG12 ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))⟩

theorem crossFactor_eq_one_iff («hλ» : 0 < lam12) (hT : 0 < kBT) (dG12 : ℝ) :
    crossFactor lam12 kBT dG12 = 1 ↔ dG12 = 0 := by
  simp [crossFactor, Real.exp_eq_one_iff, «hλ».ne', hT.ne']

theorem marcus_cross_le_sqrt (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) (hT : 0 < kBT) (hA11 : 0 < A11) (hA22 : 0 < A22)
    (hA : A12 = Real.sqrt (A11 * A22)) (dG12 : ℝ) :
    marcusRate A12 lam12 kBT dG12 ≤ Real.sqrt
      (marcusRate A11 lam11 kBT 0 * marcusRate A22 lam22 kBT 0 * eqConst kBT dG12) := by
  rw [marcus_cross_relation h11 h22 hMix hT hA11 hA22 hA]
  apply Real.sqrt_le_sqrt
  exact mul_le_of_le_one_right (mul_pos (mul_pos (marcusRate_pos hA11 h11 hT 0)
    (marcusRate_pos hA22 h22 hT 0)) (Real.exp_pos _)).le
    (crossFactor_pos_le_one (crossReorg_pos h11 h22 hMix) hT dG12).2

theorem marcus_cross_eq_sqrt_iff (h11 : 0 < lam11) (h22 : 0 < lam22)
    (hMix : lam12 = crossReorg lam11 lam22) (hT : 0 < kBT) (hA11 : 0 < A11) (hA22 : 0 < A22)
    (hA : A12 = Real.sqrt (A11 * A22)) (dG12 : ℝ) :
    marcusRate A12 lam12 kBT dG12 = Real.sqrt
      (marcusRate A11 lam11 kBT 0 * marcusRate A22 lam22 kBT 0 * eqConst kBT dG12) ↔ dG12 = 0 := by
  have hp : 0 < marcusRate A11 lam11 kBT 0 * marcusRate A22 lam22 kBT 0 * eqConst kBT dG12 :=
    mul_pos (mul_pos (marcusRate_pos hA11 h11 hT 0) (marcusRate_pos hA22 h22 hT 0)) (Real.exp_pos _)
  have h12 := crossReorg_pos h11 h22 hMix
  rw [marcus_cross_relation h11 h22 hMix hT hA11 hA22 hA,
    Real.sqrt_inj (mul_pos hp (crossFactor_pos_le_one h12 hT dG12).1).le hp.le]
  simp [hp.ne', crossFactor_eq_one_iff h12 hT]

end CrossRelation

end
end ChemPaperLib.Electrochemistry.Marcus
