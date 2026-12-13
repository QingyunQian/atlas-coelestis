import Conjectures.ZZUnimodality.Catacondensed.Moments
import Conjectures.ZZUnimodality.BlockGraph.BlockGraphIdentity

namespace ZZCatacondensedUnimod
open Polynomial ZZBlockGraph ZZUnimodalityProof
noncomputable section

def total (s : BranchShape) := (s.profile X).1+(s.profile X).2
def vacant (s : BranchShape) := (s.profile X).1
def occupancy (t : ℝ) (s : BranchShape) := 1-Z t (vacant s)/Z t (total s)
def excess (t : ℝ) (s : BranchShape) := mean t (total s)-mean t (vacant s)

theorem total_graph (s : BranchShape) : total s = ZZUnimodality.indepPoly s.graph := by
  simpa [total] using (s.graph_profile X).2.symm.trans (avoiding_eq_indepPoly_comp _ _)

theorem exposed_positive (s : BranchShape) {t : ℝ} (ht : 0 < t) :
    0 < Z t (vacant s) ∧ 0 < Z t (total s) := by
  have nn (P : ℕ[X]) : 0 ≤ Z t P := by
    rw [partition_sum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg ht.le _)
  have vu : 0 < Z t (vacant s) := by
    induction s with
    | leaf => simp [vacant, BranchShape.profile]
    | angular s ih =>
      change 0 < Z t ((s.profile X).1+(s.profile X).2)
      rw [map_add]; exact add_pos_of_pos_of_nonneg ih (nn _)
    | straight s ih => exact ih
    | fork s r ih jh =>
      change 0 < Z t (((s.profile X).1+(s.profile X).2)*((r.profile X).1+(r.profile X).2))
      rw [map_mul,map_add,map_add]
      exact mul_pos (add_pos_of_pos_of_nonneg ih (nn _)) (add_pos_of_pos_of_nonneg jh (nn _))
  exact ⟨vu, by unfold total; rw [map_add]; exact add_pos_of_pos_of_nonneg vu (nn _)⟩

theorem straight_polynomials (s : BranchShape) (L : ℕ) :
    vacant (BranchShape.straight^[L] s) = vacant s ∧
    total (BranchShape.straight^[L] s) = total s + (L:ℕ[X])*X*vacant s := by
  simp only [total,vacant,BranchShape.straight_iterate, add_assoc,and_self]

private theorem step_raw (P U : ℕ[X]) (L : ℕ) (t : ℝ) :
    let N := P+(L:ℕ[X])*X*U
    let l := (L:ℝ)*t
    Z t N = Z t P + l*Z t U ∧
    first t N = first t P+l*(first t U+Z t U) ∧
    second t N = second t P+l*(second t U+2*first t U+Z t U) := by
  dsimp only
  simp [first,second,derivative_mul,Z]
  constructor <;> ring

private theorem step_mix (P U : ℕ[X]) (L : ℕ) {t : ℝ} (ht : 0 < t)
    (hP : 0 < Z t P) (hU : 0 < Z t U) :
    let N := P+(L:ℕ[X])*X*U
    let u := L*t*Z t U/Z t N
    mean t N = (1-u)*mean t P+u*(1+mean t U) ∧
    variance t N = (1-u)*variance t P+u*variance t U+u*(1-u)*(1+mean t U-mean t P)^2 := by
  obtain ⟨z,one,two⟩ := step_raw P U L t
  dsimp only
  have hn : 0 < Z t P+L*t*Z t U := add_pos_of_pos_of_nonneg hP (by positivity)
  simp only [variance,mean,z,one,two]
  constructor <;> field_simp [hP.ne',hU.ne',hn.ne'] <;> ring

theorem straight_state (s : BranchShape) (L : ℕ) {t : ℝ} (ht : 0 < t) (A : ℝ) :
    let n := BranchShape.straight^[L] s
    let p := occupancy t s
    let χ := excess t s
    let u := L*t*(1-p)/(1+L*t*(1-p))
    occupancy t n = p+(1-p)*u ∧ excess t n = χ+(1-χ)*u ∧
    mean t (total n) = mean t (total s)+u*(1-χ) ∧
    variance t (total n) = (1-u)*variance t (total s)+u*variance t (vacant s)+u*(1-u)*(1-χ)^2 ∧
    reserve t A (vacant n) = reserve t A (vacant s) ∧
    reserve t A (total n) = (1-u)*reserve t A (total s)+u*(A+reserve t A (vacant s))-u*(1-u)*(1-χ)^2 := by
  obtain ⟨vpos,tpos⟩ := exposed_positive s ht
  obtain ⟨same,upd⟩ := straight_polynomials s L
  let N := total s+(L:ℕ[X])*X*vacant s
  let u := L*t*Z t (vacant s)/Z t N
  obtain ⟨mix,var⟩ := step_mix (total s) (vacant s) L ht tpos vpos
  have z := (step_raw (total s) (vacant s) L t).1
  have denom : 0 < Z t (total s) + L*t*Z t (vacant s) := add_pos_of_pos_of_nonneg tpos (by positivity)
  have ueq : L*t*(1-occupancy t s)/(1+L*t*(1-occupancy t s)) = u := by
    unfold occupancy u N
    rw [sub_sub_cancel,z]
    field_simp [tpos.ne',denom.ne']
  have ratio : 1-Z t (vacant s)/Z t N = occupancy t s+(1-occupancy t s)*u := by
    unfold u N occupancy
    rw [z]; field_simp [tpos.ne',denom.ne']; ring
  dsimp only
  rw [ueq]
  unfold occupancy excess reserve
  rw [same,upd]
  change mean t N = (1-u)*mean t (total s)+u*(1+mean t (vacant s)) at mix
  change variance t N = (1-u)*_+u*_+u*(1-u)*_ at var
  rw [show total s+(L:ℕ[X])*X*vacant s = N from rfl]
  refine ⟨ratio,?_,?_,?_,rfl,?_⟩
  · linear_combination mix
  · linear_combination mix
  · rw [var]; ring
  · rw [mix,var]; ring

def AngularProfile (s : BranchShape) (cs : List BranchShape) : Prop :=
  vacant s = (cs.map total).prod ∧ total s = (cs.map total).prod+X*(cs.map vacant).prod

theorem angular_profiles :
    AngularProfile .leaf [] ∧ (∀ s, AngularProfile (.angular s) [s]) ∧
    ∀ s r, AngularProfile (.fork s r) [s,r] := by
  simp [AngularProfile,total,vacant,BranchShape.profile]

private theorem prod_moments (cs : List BranchShape) (f : BranchShape → ℕ[X]) (t : ℝ)
    (positive : ∀ s, 0 < Z t (f s)) :
    let p := (cs.map f).prod
    0 < Z t p ∧ mean t p = (cs.map (fun s => mean t (f s))).sum ∧
      variance t p = (cs.map (fun s => variance t (f s))).sum := by
  induction cs with
  | nil => simp [mean,first,variance,second]
  | cons s cs ih => exact ⟨by simpa using mul_pos (positive s) ih.1, by
      simpa [ih.2.1] using mean_mul (positive s).ne' ih.1.ne', by
      simpa [ih.2.2] using variance_mul (positive s).ne' ih.1.ne'⟩

theorem angular_state (s : BranchShape) (cs : List BranchShape) (node : AngularProfile s cs)
    {t : ℝ} (ht : 0 < t) (A : ℝ) :
    let odds := t*(cs.map (fun c => 1-occupancy t c)).prod
    let p := odds/(1+odds)
    let δ := 1-(cs.map (excess t)).sum
    let H := (cs.map (fun c => reserve t A (total c))).sum
    let J := (cs.map (fun c => reserve t A (vacant c))).sum
    occupancy t s = p ∧ excess t s = p*δ ∧
      mean t (total s) = (cs.map (fun c => mean t (total c))).sum + p*δ ∧
      variance t (total s) = (1-p)*(cs.map (fun c => variance t (total c))).sum +
        p*(cs.map (fun c => variance t (vacant c))).sum + p*(1-p)*δ^2 ∧
      reserve t A (vacant s) = H ∧ reserve t A (total s) = (1-p)*H+p*(A+J)-p*(1-p)*δ^2 := by
  let P := (cs.map total).prod
  let U := (cs.map vacant).prod
  obtain ⟨hP,mP,vP⟩ := prod_moments cs total t (fun c => (exposed_positive c ht).2)
  obtain ⟨hU,mU,vU⟩ := prod_moments cs vacant t (fun c => (exposed_positive c ht).1)
  have divide : (cs.map (fun c => 1-occupancy t c)).prod = Z t U/Z t P := by
    dsimp [P,U,occupancy]
    simp only [sub_sub_cancel]
    generalize cs = ys
    induction ys with
    | nil => simp
    | cons c ys ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,ih]; rw [div_mul_div_comm]
  have sumχ : (cs.map (excess t)).sum = mean t P-mean t U := by
    rw [mP,mU]; generalize cs = ys; induction ys with
    | nil => simp
    | cons c cs ih => simp [excess] at ih ⊢; linarith
  have sumR (f : BranchShape → ℕ[X]) :
      (cs.map (fun c => reserve t A (f c))).sum =
      A*(cs.map (fun c => mean t (f c))).sum-(cs.map (fun c => variance t (f c))).sum := by
    generalize cs = ys
    induction ys with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons,List.sum_cons]; rw [ih]; unfold reserve; ring
  have zn : Z t (total s) = Z t P+t*Z t U := by rw [node.2,map_add,map_mul]; simp [Z,P,U]
  have den : 0 < Z t P+t*Z t U := add_pos hP (mul_pos ht hU)
  let p := t*Z t U/Z t (total s)
  have pe : t*(cs.map (fun c => 1-occupancy t c)).prod/
      (1+t*(cs.map (fun c => 1-occupancy t c)).prod) = p := by
    unfold p; rw [divide,zn]
    have zp : Z t P ≠ 0 := hP.ne'
    rw [← mul_div_assoc, one_add_div zp, div_div_div_cancel_right₀ zp]
  have occ : occupancy t s = p := by
    unfold occupancy p; rw [zn,node.1]; change 1-Z t P/_=_; field_simp [den.ne']; ring
  have N : P+X*U = total s := node.2.symm
  obtain ⟨mix,var⟩ := step_mix P U 1 ht hP hU
  simp only [Nat.cast_one,one_mul,N] at mix var
  change mean t (total s) = (1-p)*mean t P+p*(1+mean t U) at mix
  change variance t (total s) = (1-p)*_+p*_+p*(1-p)*_ at var
  dsimp only
  rw [pe,sumχ,sumR,sumR,← mP,← mU,← vP,← vU]
  unfold excess reserve; rw [node.1]
  refine ⟨occ,?_,?_,?_,rfl,?_⟩
  · linear_combination mix
  · linear_combination mix
  · rw [var]; ring
  · rw [mix,var]; ring


end
end ZZCatacondensedUnimod
