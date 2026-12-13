import Conjectures.CatalysisHopfERK.ERK.Gershgorin

namespace CatalysisHopfERK.ERK
open Matrix
noncomputable section

abbrev MatrixCoeffs := Fin 8 → Mat9 ℤ
def realMatrix (A : Mat9 ℤ) : Mat9 ℝ := (Int.castRingHom ℝ).mapMatrix A
def matrixEval (a : MatrixCoeffs) (u : ℝ) := ∑ l, u^l.val • realMatrix (a l)

theorem matrixEval_apply (a : MatrixCoeffs) (u : ℝ) (i j : Fin 9) :
    matrixEval a u i j = ∑ l, u^l.val*(a l i j : ℝ) := by
  simp [matrixEval,Matrix.sum_apply,realMatrix]

def simCoeffs (a : MatrixCoeffs) (B T : Mat9 ℤ) : MatrixCoeffs := fun l => B*a l*T

private theorem transform_eval (a : MatrixCoeffs) (B T : Mat9 ℤ) (u : ℝ) :
    realMatrix B * matrixEval a u * realMatrix T = matrixEval (simCoeffs a B T) u := by
  simp only [matrixEval,simCoeffs,realMatrix,map_mul,Matrix.mul_sum,Matrix.sum_mul,
    Algebra.mul_smul_comm,smul_mul_assoc]

/-- Termwise integer bounds on q^7 times a polynomial on [l/q,h/q]. -/
def bounds (a : MatrixCoeffs) (q l h : ℤ) (i j : Fin 9) : ℤ × ℤ :=
  let v := fun (p : ℤ) (k : Fin 8) => (a k i j)*p^k.val*q^(7-k.val)
  (∑ k, min (v l k) (v h k), ∑ k, max (v l k) (v h k))

private theorem bounds_sound (a : MatrixCoeffs) {q l h : ℤ} {u : ℝ}
    (hq : 0 < q) (hl : 0 ≤ l) (hu : (l : ℝ) ≤ q*u) (hv : (q:ℝ)*u ≤ h) (i j : Fin 9) :
    ((bounds a q l h i j).1 : ℝ) ≤ q^7*matrixEval a u i j ∧
    (q:ℝ)^7*matrixEval a u i j ≤ (bounds a q l h i j).2 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
  have eq (k : Fin 8) : (q:ℝ)^7*(u^k.val*(a k i j:ℝ)) =
      (a k i j:ℝ)*(q*u)^k.val*q^(7-k.val) := by
    rw [mul_pow]
    conv_lhs => rw [show 7 = k.val+(7-k.val) by omega,pow_add]
    ring
  rw [matrixEval_apply,Finset.mul_sum]
  simp only [bounds,Int.cast_sum,Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_pow,eq]
  have term (k : Fin 8) :
      let v := fun z : ℝ => (a k i j:ℝ)*z^k.val*q^(7-k.val)
      min (v l) (v h) ≤ v (q*u) ∧ v (q*u) ≤ max (v l) (v h) := by
    dsimp only
    have lo := pow_le_pow_left₀ hl' hu k.val
    have hi := pow_le_pow_left₀ (hl'.trans hu) hv k.val
    have hpow := pow_nonneg hq'.le (7-k.val)
    rcases le_total (0:ℝ) (a k i j) with hpos | hneg
    · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo hpos) hpow),
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hpos) hpow).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hi hneg) hpow),
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left lo hneg) hpow).trans (le_max_left ..)⟩
  exact ⟨Finset.sum_le_sum fun k _ => (term k).1, Finset.sum_le_sum fun k _ => (term k).2⟩

def rowBound (a : MatrixCoeffs) (q l h : ℤ) (i : Fin 9) : ℤ :=
  (bounds a q l h i i).2 + ∑ j ∈ Finset.univ.erase i,
    max (-(bounds a q l h i j).1) (bounds a q l h i j).2

theorem interval_stable {A : Mat9 ℝ} {a : MatrixCoeffs} {k u : ℝ} (hk : 0 < k)
    (ha : k • A = matrixEval a u) (B T : Mat9 ℤ) {d q l h : ℤ}
    (hd : 0 < d) (hTB : T*B = d • (1 : Mat9 ℤ)) (hq : 0 < q) (hl : 0 ≤ l)
    (hu : (l:ℝ) ≤ q*u) (hv : (q:ℝ)*u ≤ h)
    (hrow : ∀ i, rowBound (simCoeffs a B T) q l h i < 0) :
    ∀ ev : ℂ, ∀ v : Fin 9 → ℂ, v ≠ 0 → (complexify A).mulVec v = ev • v → ev.re < 0 := by
  intro ev v hne he
  apply scaled_similarity_stable (B:=realMatrix B) (T:=realMatrix T)
    (show 0 < (d:ℝ) by exact_mod_cast hd) hk _ _ hne he
  · change (Int.castRingHom ℝ).mapMatrix T * (Int.castRingHom ℝ).mapMatrix B = _
    rw [← map_mul,hTB]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.intCast_apply,hij]
  · rw [ha,transform_eval]
    intro i
    let b := simCoeffs a B T
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hb (j) := bounds_sound b hq hl hu hv i j
    have hsum : ∑ j ∈ Finset.univ.erase i, (q:ℝ)^7*|matrixEval b u i j| ≤
        ∑ j ∈ Finset.univ.erase i, ((max (-(bounds b q l h i j).1) (bounds b q l h i j).2 : ℤ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← abs_of_nonneg (pow_nonneg hq'.le 7),← abs_mul]
      push_cast
      exact abs_le.mpr ⟨by have := (hb j).1; grind, (hb j).2.trans (le_max_right ..)⟩
    have hrow' : ((rowBound b q l h i:ℤ):ℝ) < 0 := by exact_mod_cast hrow i
    simp only [rowBound,Int.cast_add,Int.cast_sum] at hrow'
    change matrixEval b u i i + ∑ j ∈ Finset.univ.erase i, |matrixEval b u i j| < 0
    apply neg_of_mul_neg_right (a := (q:ℝ)^7) _ (pow_nonneg hq'.le 7)
    rw [mul_add,Finset.mul_sum]
    linarith [(hb i).2]

end
end CatalysisHopfERK.ERK
