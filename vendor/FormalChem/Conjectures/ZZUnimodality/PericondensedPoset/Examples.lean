import Conjectures.ZZUnimodality.PericondensedPoset.Spine

open Finset Polynomial
namespace ZZPericondensedPoset
noncomputable section

abbrev posetC2305A9 := Spine 2305 9 (fun _ => 2305)

def combCut (j : Fin 9) : ℕ := 3074 + min j.val 7
abbrev posetCombTree3073 := Spine (3073 + 8) 9 combCut

def WeaklyUnimodal (p : ℕ[X]) : Prop := ∃ m : ℕ,
  (∀ k < m, p.coeff k ≤ p.coeff (k+1)) ∧ (∀ k ≥ m, p.coeff (k+1) ≤ p.coeff k)

private theorem valley {p : ℕ[X]} (hl : p.coeff 2 < p.coeff 1) (hr : p.coeff 2 < p.coeff 3) :
    ¬ WeaklyUnimodal p := by
  rintro ⟨m,hm,hn⟩
  by_cases h : 1 < m
  · exact hl.not_ge (hm 1 h)
  · exact hr.not_ge (hn 2 (by omega))

theorem antichainPoly_C2305A9 : antichainPoly posetC2305A9 = (1+X)^9 + 2305*X := by
  rw [Spine.antichainPoly_spine]
  have he (i : Fin 2305) : Spine.freeLeaves (w:=9) (fun _ => 2305) i = ∅ := by
    ext j; simp [Spine.freeLeaves, i.isLt.not_ge]
  simp [he, nsmul_eq_mul]

theorem antichainPoly_combTree3073 : antichainPoly posetCombTree3073 = (1+X)^9 + 3073*X +
    ∑ j : Fin 8, X * (1+X)^j.val := by
  rw [Spine.antichainPoly_spine, Fin.sum_univ_add]
  have h0 (i : Fin 3073) : Spine.freeLeaves combCut (i.castAdd 8) = ∅ := by
    ext j
    simp only [Spine.freeLeaves, mem_filter, mem_univ, true_and, notMem_empty, iff_false, Fin.val_castAdd]
    unfold combCut; omega
  have h8 : ∀ i : Fin 8, (Spine.freeLeaves combCut (Fin.natAdd 3073 i)).card = i.val := by decide +kernel
  simp [h0,h8,nsmul_eq_mul,add_assoc]

theorem cubePoly_C2305A9_coeffs : (cubePoly posetC2305A9).coeff 1 = 4609 ∧
    (cubePoly posetC2305A9).coeff 2 = 4608 ∧ (cubePoly posetC2305A9).coeff 3 = 5376 := by
  rw [cubePoly_eq_antichainPoly_shift, antichainPoly_C2305A9]
  simp only [add_comp,pow_comp,mul_comp,X_comp,one_comp,ofNat_comp]
  have he : (1+(X+1) : ℕ[X]) = X + C 2 := by rw [C_ofNat]; ring
  rw [he]
  rw [← C_eq_natCast (R := ℕ) 2305]
  simp only [coeff_add, coeff_X_add_C_pow, coeff_C_mul, coeff_X, coeff_one]
  decide

theorem not_weaklyUnimodal_cubePoly_C2305A9 : ¬ WeaklyUnimodal (cubePoly posetC2305A9) := by
  obtain ⟨h1,h2,h3⟩ := cubePoly_C2305A9_coeffs
  apply valley <;> omega

theorem cubePoly_combTree3073_coeffs : (cubePoly posetCombTree3073).coeff 1 = 6401 ∧
    (cubePoly posetCombTree3073).coeff 2 = 6400 ∧ (cubePoly posetCombTree3073).coeff 3 = 7168 := by
  have he : cubePoly posetCombTree3073 + 1 =
      (X + C 2)^9 + (X+C 2)^8 + C 3073*(X+1) := by
    rw [cubePoly_eq_antichainPoly_shift, antichainPoly_combTree3073]
    simp only [add_comp,pow_comp,mul_comp,X_comp,one_comp,ofNat_comp, zero_comp,
      Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,Finset.sum_empty]
    rw [C_ofNat, C_ofNat]
    ring
  have coeff (k : ℕ) := congrArg (fun p : ℕ[X] => p.coeff k) he
  constructor
  · have h := coeff 1
    simp only [coeff_add,coeff_X_add_C_pow,coeff_C_mul,coeff_X,coeff_one] at h
    norm_num [Nat.choose] at h
    exact h
  constructor
  · have h := coeff 2
    simp only [coeff_add,coeff_X_add_C_pow,coeff_C_mul,coeff_X,coeff_one] at h
    norm_num [Nat.choose] at h
    exact h
  · have h := coeff 3
    simp only [coeff_add,coeff_X_add_C_pow,coeff_C_mul,coeff_X,coeff_one] at h
    norm_num [Nat.choose] at h
    exact h

theorem not_weaklyUnimodal_cubePoly_combTree3073 : ¬ WeaklyUnimodal (cubePoly posetCombTree3073) := by
  obtain ⟨h1,h2,h3⟩ := cubePoly_combTree3073_coeffs
  apply valley <;> omega

end
end ZZPericondensedPoset
