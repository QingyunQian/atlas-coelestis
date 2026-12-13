import Conjectures.PhaseEqThermo.Defs
import Conjectures.PhaseEqThermo.Wilson
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PhaseEqThermo
open scoped BigOperators
open scoped Topology
open Set Filter ContinuousLinearMap
noncomputable section

variable {n : ℕ} {τ G : Matrix (Fin n) (Fin n) ℝ} {x v : Fin n → ℝ}

def nrtlGMatrix (α τ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  Real.exp (-α i j * τ i j)

def nrtlDenom (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, G k i * x k

def nrtlNum (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, τ k i * G k i * x k

def nrtlExcess (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * (nrtlNum τ G x i / nrtlDenom G x i)

def nrtlGmix (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i * Real.log (x i / ∑ j, x j)) + nrtlExcess τ G x

def nrtlChemPot (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (x i / ∑ j, x j) + nrtlNum τ G x i / nrtlDenom G x i +
    ∑ j, x j * G i j / nrtlDenom G x j * (τ i j - nrtlNum τ G x j / nrtlDenom G x j)

theorem nrtlGmix_simplex (hx : x ∈ OpenSimplex n) :
    nrtlGmix τ G x = (∑ i, x i * Real.log (x i)) + nrtlExcess τ G x := by
  simp [nrtlGmix, hx.2]

theorem nrtlGmix_homogeneous {c : ℝ} (hc : 0 < c) :
    nrtlGmix τ G (c • x) = c * nrtlGmix τ G x := by
  have hd i : nrtlDenom G (c • x) i = c * nrtlDenom G x i := by
    simp only [nrtlDenom, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have hn i : nrtlNum τ G (c • x) i = c * nrtlNum τ G x i := by
    simp only [nrtlNum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have hs : ∑ i, (c • x) i = c * ∑ i, x i := by simp [Finset.mul_sum]
  unfold nrtlGmix nrtlExcess
  rw [hs]
  simp only [hd, hn, Pi.smul_apply, smul_eq_mul,mul_div_mul_left _ _ hc.ne']
  simp only [mul_add, Finset.mul_sum, mul_assoc]

private theorem den_pos (hG : ∀ i j, 0 < G i j) (hx : x ∈ PosOrthant n) (i : Fin n) :
    0 < nrtlDenom G x i :=
  Finset.sum_pos' (fun j _ => (mul_pos (hG j i) (hx j)).le)
    ⟨i, Finset.mem_univ _, mul_pos (hG i i) (hx i)⟩

private theorem pot_pair (τ G : Matrix (Fin n) (Fin n) ℝ) (x w : Fin n → ℝ) :
    ∑ i, nrtlChemPot τ G x i * w i =
      (∑ i, Real.log (x i / ∑ j, x j) * w i) +
      ∑ i, (nrtlNum τ G x i / nrtlDenom G x i * w i + x i / nrtlDenom G x i *
        (nrtlNum τ G w i - (nrtlNum τ G x i / nrtlDenom G x i) * nrtlDenom G w i)) := by
  simp only [nrtlChemPot, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_assoc, Finset.sum_comm (f := fun i j =>
    x j * G i j / nrtlDenom G x j * (τ i j - nrtlNum τ G x j / nrtlDenom G x j) * w i)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [show nrtlNum τ G w i = ∑ j, τ j i * G j i * w j from rfl,
    show nrtlDenom G w i = ∑ j, G j i * w j from rfl, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem nrtl_euler (hG : ∀ i j, 0 < G i j) (hx : x ∈ PosOrthant n) :
    ∑ i, x i * nrtlChemPot τ G x i = nrtlGmix τ G x := by
  simp_rw [mul_comm (x _) (nrtlChemPot τ G x _)]
  rw [pot_pair]
  simp only [div_mul_cancel₀ _ (den_pos hG hx _).ne', sub_self, zero_mul, add_zero,
    nrtlGmix, nrtlExcess, mul_comm]

theorem nrtl_hasFDerivAt (hG : ∀ i j, 0 < G i j) (hx : x ∈ PosOrthant n) :
    HasFDerivAt (nrtlGmix τ G) (coordFunctional (nrtlChemPot τ G x)) x := by
  let D (i : Fin n) := coordFunctional (fun j => G j i)
  let N (i : Fin n) := coordFunctional (fun j => τ j i * G j i)
  let P (i : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hD i : HasFDerivAt (fun w => nrtlDenom G w i) (D i) x := by
    rw [show (fun w => nrtlDenom G w i) = ⇑(D i) from funext fun _ => (coordFunctional_apply ..).symm]
    exact (D i).hasFDerivAt
  have hN i : HasFDerivAt (fun w => nrtlNum τ G w i) (N i) x := by
    rw [show (fun w => nrtlNum τ G w i) = ⇑(N i) from funext fun _ => (coordFunctional_apply ..).symm]
    exact (N i).hasFDerivAt
  have hP i : HasFDerivAt (fun w : Fin n → ℝ => w i) (P i) x := hasFDerivAt_apply i x
  let E := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hP i).mul ((hN i).mul ((hasDerivAt_inv (den_pos hG hx i).ne').comp_hasFDerivAt x (hD i))))
  let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1
  have hj (w : Fin n → ℝ) (i : Fin n) : wilsonDenom J w i = ∑ j, w j := by simp [wilsonDenom,J]
  have hs (i : Fin n) : 0 < ∑ j, x j := Finset.sum_pos' (fun j _ => (hx j).le)
    ⟨i, Finset.mem_univ _, hx i⟩
  have hjμ i : wilsonChemPot J x i = Real.log (x i / ∑ j, x j) := by
    simp [wilsonChemPot, hj, J, ← Finset.sum_div, (hs i).ne']
  have H := (wilson_hasFDerivAt (Λ := J) hx (fun i => by rw [hj]; exact hs i)).add E
  convert H using 1
  · ext w
    simp [nrtlGmix, nrtlExcess, wilsonGmix, hj,div_eq_mul_inv, Function.comp_def]
  · ext w
    rw [coordFunctional_apply, pot_pair]
    simp only [add_apply, coordFunctional_apply, hjμ, sum_apply, smul_apply, Pi.mul_apply, Function.comp_apply,
      smul_eq_mul, P, proj_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [D,N, coordFunctional_apply]
    unfold nrtlNum nrtlDenom
    have hd := (den_pos hG hx i).ne'
    unfold nrtlDenom at hd
    field_simp [hd]; ring

def nrtlExcessSecondDeriv (τ G : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) : ℝ :=
  2 * ∑ i, (v i - x i * (nrtlDenom G v i / nrtlDenom G x i)) *
    ((nrtlNum τ G v i - (nrtlNum τ G x i / nrtlDenom G x i) * nrtlDenom G v i) /
      nrtlDenom G x i)

theorem nrtl_ideal_curvature_lower (hx : x ∈ OpenSimplex n) (v : Fin n → ℝ) :
    (∑ i, |v i|)^2 ≤ ∑ i, (v i)^2 / x i := by
  let L := ∑ i, |v i|
  have h i : 2*L*|v i| - L^2*x i ≤ (v i)^2/x i := by
    apply (le_div_iff₀ (hx.1 i)).mpr
    nlinarith [sq_nonneg (|v i| - L*x i), sq_abs (v i)]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2] at H
  change L^2 ≤ _
  change 2*L*L-L^2*1 ≤ _ at H
  linarith

def nrtlLine (τ G : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) : ℝ :=
  nrtlGmix τ G (x + t • v)

theorem nrtl_line_hasDerivAt (hG : ∀ i j, 0 < G i j) {t : ℝ} (hx : x+t • v ∈ PosOrthant n) :
    HasDerivAt (nrtlLine τ G x v) (∑ i, nrtlChemPot τ G (x+t • v) i * v i) t := by
  have hp : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  unfold nrtlLine
  simpa only [Function.comp_def,coordFunctional_apply] using
    (nrtl_hasFDerivAt (τ := τ) hG hx).comp_hasDerivAt t hp

theorem nrtl_ideal_curvature_sharp :
    ∃ (x v : Fin 3 → ℝ), x ∈ OpenSimplex 3 ∧ ∑ i, v i = 0 ∧ v ≠ 0 ∧
      (∑ i, |v i|)^2 = ∑ i, (v i)^2/x i := by
  refine ⟨![1/2,1/4,1/4],![1/2,-1/4,-1/4],⟨?_,?_⟩,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · intro e; have := congrFun e 0; norm_num at this
  · norm_num [Fin.sum_univ_three]

private def aff (a b t : ℝ) := a + t*b

private theorem aff_deriv (a b t : ℝ) : HasDerivAt (aff a b) b t := by
  convert ((hasDerivAt_id t).mul_const b).const_add a using 1 <;> first | rfl | simp

private def lineSlope (a b N U D V t : ℝ) :=
  b*(Real.log (aff a b t)+1) + b*(aff N U t / aff D V t) +
    aff a b t*((U*D-N*V)/(aff D V t)^2)

private theorem slope_first (a b N U D V t : ℝ) (ha : aff a b t ≠ 0) (hd : aff D V t ≠ 0) :
    HasDerivAt (fun s => aff a b s * Real.log (aff a b s) +
      aff a b s*(aff N U s/aff D V s)) (lineSlope a b N U D V t) t := by
  have A := aff_deriv a b t
  have B := aff_deriv N U t
  have C := aff_deriv D V t
  convert (((Real.hasDerivAt_mul_log ha).comp t A).add (A.mul (B.div C hd))) using 1 <;> try rfl
  simp only [Pi.div_apply,lineSlope]
  unfold aff at *
  field_simp [ha,hd]; ring

private theorem slope_second (a b N U D V t : ℝ) (ha : aff a b t ≠ 0) (hd : aff D V t ≠ 0) :
    HasDerivAt (lineSlope a b N U D V)
      (b^2/aff a b t + 2*(b-aff a b t*(V/aff D V t))*
        ((U-aff N U t/aff D V t*V)/aff D V t)) t := by
  have A := aff_deriv a b t
  have B := aff_deriv N U t
  have C := aff_deriv D V t
  convert ((((A.log ha).add_const 1).const_mul b).add ((B.div C hd).const_mul b)).add
    (A.mul ((hasDerivAt_const t (U*D-N*V)).div (C.pow 2) (pow_ne_zero _ hd))) using 1
  · rfl
  · simp only [Pi.div_apply,Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat,zero_mul,zero_sub]
    unfold aff at *
    field_simp [ha,hd]; ring

private theorem den_line (i : Fin n) (t : ℝ) :
    nrtlDenom G (x+t • v) i = aff (nrtlDenom G x i) (nrtlDenom G v i) t := by
  simp only [aff,nrtlDenom, Pi.add_apply, Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem num_line (i : Fin n) (t : ℝ) :
    nrtlNum τ G (x+t • v) i = aff (nrtlNum τ G x i) (nrtlNum τ G v i) t := by
  simp only [aff,nrtlNum, Pi.add_apply, Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private def slopeSum (τ G : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :=
  ∑ i, lineSlope (x i) (v i) (nrtlNum τ G x i) (nrtlNum τ G v i)
    (nrtlDenom G x i) (nrtlDenom G v i) t

private theorem line_first (hG : ∀ i j, 0 < G i j) (hs : ∑ i, x i = 1) (hv : ∑ i, v i = 0)
    {t : ℝ} (hp : x+t • v ∈ PosOrthant n) :
    HasDerivAt (nrtlLine τ G x v) (slopeSum τ G x v t) t := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    slope_first (x i) (v i) (nrtlNum τ G x i) (nrtlNum τ G v i)
      (nrtlDenom G x i) (nrtlDenom G v i) t (hp i).ne'
      (den_line i t ▸ (den_pos hG hp i).ne'))
  convert H using 1 <;> try rfl
  funext s
  have ht : ∑ i, (x+s • v) i = 1 := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs,hv]
  unfold nrtlLine nrtlGmix
  rw [ht]
  simp only [nrtlExcess,div_one,num_line,den_line,Finset.sum_add_distrib,
    aff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem nrtl_line_hasDerivAt_deriv (hG : ∀ i j, 0 < G i j) (hs : ∑ i, x i = 1)
    (hv : ∑ i, v i = 0) {t : ℝ} (hp : x+t • v ∈ PosOrthant n) :
    HasDerivAt (deriv (nrtlLine τ G x v))
      ((∑ i, (v i)^2/(x+t • v) i) + nrtlExcessSecondDeriv τ G (x+t • v) v) t := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    slope_second (x i) (v i) (nrtlNum τ G x i) (nrtlNum τ G v i)
      (nrtlDenom G x i) (nrtlDenom G v i) t (hp i).ne'
      (den_line i t ▸ (den_pos hG hp i).ne'))
  have hp' : ∀ᶠ s in 𝓝 t, x+s • v ∈ PosOrthant n := by
    change ∀ᶠ s in 𝓝 t, ∀ i, 0 < (x+s • v) i
    rw [Filter.eventually_all]
    intro i
    exact (aff_deriv (x i) (v i) t).continuousAt (Ioi_mem_nhds (hp i))
  have he : deriv (nrtlLine τ G x v) =ᶠ[𝓝 t] slopeSum τ G x v :=
    hp'.mono fun s h => (line_first hG hs hv h).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert H using 1 <;> try rfl
  simp only [nrtlExcessSecondDeriv,num_line,den_line,Finset.sum_add_distrib,Finset.mul_sum,
    mul_assoc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,aff]

theorem nrtl_second_deriv (hG : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n)
    (hv : ∑ i, v i = 0) :
    deriv (deriv (nrtlLine τ G x v)) 0 =
      (∑ i, (v i)^2/x i) + nrtlExcessSecondDeriv τ G x v := by
  simpa using (nrtl_line_hasDerivAt_deriv (τ := τ) hG hx.2 hv (t := 0)
    (by simpa using (show x ∈ PosOrthant n from hx.1))).deriv

/-- Pairwise form of the column oscillation bounds. Testing every tabulated interaction
value includes the two endpoints; affine interpolation covers all intermediate ratios. -/
def NRTLConvexityBound (τ G : Matrix (Fin n) (Fin n) ℝ) (d b : ℝ) : Prop :=
  0 ≤ d ∧ 0 ≤ b ∧
  (∀ i j k m, G j i - G k i ≤ 2*d*G m i) ∧
  ∀ i j k l m, G j i*(τ j i-τ l i) - G k i*(τ k i-τ l i) ≤ 2*b*G m i

private theorem tangent_dot {c : Fin n → ℝ} {B : ℝ} (i : Fin n)
    (hc : ∀ j k, c j-c k ≤ 2*B) (hv : ∑ j, v j = 0) :
    |∑ j, c j*v j| ≤ B * ∑ j, |v j| := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ c ⟨i, Finset.mem_univ i⟩
  have he : ∑ j, (c j-(c k+B))*v j = ∑ j, c j*v j := by
    simp [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hv]
  rw [← he, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hk j (Finset.mem_univ j)], by linarith [hc j k]⟩

private theorem pair_bounds {d b : ℝ} (H : NRTLConvexityBound τ G d b)
    (hG : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n) (i j k : Fin n) :
    G j i - G k i ≤ 2*(d*nrtlDenom G x i) ∧
    G j i*(τ j i-nrtlNum τ G x i/nrtlDenom G x i) -
      G k i*(τ k i-nrtlNum τ G x i/nrtlDenom G x i) ≤ 2*(b*nrtlDenom G x i) := by
  have avg (a u : ℝ) (h : ∀ m, a ≤ 2*u*G m i) : a ≤ 2*(u*nrtlDenom G x i) := by
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun m _ =>
      mul_le_mul_of_nonneg_right (h m) (hx.1 m).le)
    simpa only [mul_assoc, ← Finset.mul_sum,hx.2,mul_one,nrtlDenom] using h'
  refine ⟨avg _ _ (H.2.2.1 i j k), ?_⟩
  have hr (l : Fin n) := avg _ _ (H.2.2.2 i j k l)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
    mul_le_mul_of_nonneg_right (hr l) (mul_pos (hG l i) (hx.1 l)).le)
  let D := nrtlDenom G x i
  let N := nrtlNum τ G x i
  have he : ∑ l, (G j i*(τ j i-τ l i)-G k i*(τ k i-τ l i))*(G l i*x l) =
      (G j i*τ j i-G k i*τ k i)*D - (G j i-G k i)*N := by
    simp only [D,N,nrtlDenom,nrtlNum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [he, ← Finset.mul_sum] at hi
  have hd : 0 < D := den_pos hG hx.1 i
  change _ ≤ 2*(b*D)
  change G j i*(τ j i-N/D)-G k i*(τ k i-N/D) ≤ _
  apply (mul_le_mul_iff_of_pos_right hd).mp
  calc
    _ = (G j i*τ j i-G k i*τ k i)*D - (G j i-G k i)*N := by field_simp; ring
    _ ≤ _ := hi

theorem nrtl_excess_curvature_bound {d b : ℝ} (H : NRTLConvexityBound τ G d b)
    (hG : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n) (hv : ∑ i, v i = 0) :
    |nrtlExcessSecondDeriv τ G x v| ≤ 2*(1+d)*b*(∑ i, |v i|)^2 := by
  let L := ∑ i, |v i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => abs_nonneg _
  let D := nrtlDenom G x
  let R (i : Fin n) := nrtlNum τ G x i / D i
  have hd i : 0 < D i := den_pos hG hx.1 i
  have A i : |nrtlDenom G v i / D i| ≤ d*L := by
    rw [abs_div,abs_of_pos (hd i), div_le_iff₀ (hd i)]
    exact (tangent_dot i (fun j k => (pair_bounds H hG hx i j k).1) hv).trans_eq (by ring)
  have B i : |(nrtlNum τ G v i-R i*nrtlDenom G v i)/D i| ≤ b*L := by
    have he : nrtlNum τ G v i-R i*nrtlDenom G v i =
        ∑ j, (G j i*(τ j i-R i))*v j := by
      simp only [nrtlNum,nrtlDenom,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [abs_div,abs_of_pos (hd i), div_le_iff₀ (hd i),he]
    exact (tangent_dot i (fun j k => (pair_bounds H hG hx i j k).2) hv).trans_eq (by ring)
  unfold nrtlExcessSecondDeriv
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2 * ∑ i, (|v i| + x i * (d*L)) * (b*L) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul _ (B i) (abs_nonneg _) (by positivity [hx.1 i,H.1])
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos (hx.1 i)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (A i) (hx.1 i).le) _
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,hx.2]
      change 2*((L+1*(d*L))*(b*L)) = 2*(1+d)*b*L^2
      ring

theorem nrtl_curvature_pos_of_bound {d b : ℝ} (H : NRTLConvexityBound τ G d b)
    (hG : ∀ i j, 0 < G i j) (h : 2*(1+d)*b < 1) (hx : x ∈ OpenSimplex n)
    (hv : ∑ i, v i = 0) (hne : v ≠ 0) :
    0 < (∑ i, (v i)^2/x i) + nrtlExcessSecondDeriv τ G x v := by
  have hi : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hne
  obtain ⟨i,hi⟩ := hi
  have hl := Finset.sum_pos' (fun j (_ : j ∈ Finset.univ) => abs_nonneg (v j))
    ⟨i,Finset.mem_univ _,abs_pos.mpr hi⟩
  have H₁ := (abs_le.mp (nrtl_excess_curvature_bound H hG hx hv)).1
  have H₂ := nrtl_ideal_curvature_lower hx v
  linarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos hl)]

theorem nrtlGmix_strictConvexOn_of_bound {d b : ℝ} (H : NRTLConvexityBound τ G d b)
    (hG : ∀ i j, 0 < G i j) (h : 2*(1+d)*b < 1) :
    StrictConvexOn ℝ (OpenSimplex n) (nrtlGmix τ G) := by
  refine ⟨convex_openSimplex n, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  let v := y-x
  have hv : ∑ i, v i = 0 := by simp [v, Finset.sum_sub_distrib,hx.2,hy.2]
  have hn : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  have he (t : ℝ) : x+t • v = (1-t) • x + t • y := by
    ext i; change x i + t*(y i-x i) = (1-t)*x i+t*y i; ring
  have hs {t : ℝ} (ht : t ∈ Icc 0 1) : x+t • v ∈ OpenSimplex n := by
    rw [he]; exact convex_openSimplex n hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have H' : StrictConvexOn ℝ (Icc 0 1) (nrtlLine τ G x v) := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc ..)
    · exact fun t ht => (line_first hG hx.2 hv (hs ht).1).continuousAt.continuousWithinAt
    · intro t ht
      change 0 < deriv (deriv _) t
      rw [(nrtl_line_hasDerivAt_deriv hG hx.2 hv (hs ht).1).deriv]
      exact nrtl_curvature_pos_of_bound H hG h (hs ht) hv hn
  have hh := H'.2 (x := 0) (y := 1) (by constructor <;> norm_num) (by constructor <;> norm_num)
    zero_ne_one hp hq hpq
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,nrtlLine,he,sub_zero,one_smul,zero_smul,
    add_zero,sub_self,show x+v=y by dsimp [v]; abel,show 1-q=p by linarith] using hh

theorem nrtl_no_phase_split_of_bound {d b : ℝ} (H : NRTLConvexityBound τ G d b)
    (hG : ∀ i j, 0 < G i j) (h : 2*(1+d)*b < 1) {k : ℕ} {α : Fin k → ℝ}
    {phases : Fin k → Fin n → ℝ} {z : Fin n → ℝ} :
    ¬ IsPhaseSplit (nrtlGmix τ G) k α phases z :=
  StrictConvexOn_no_phase_split (nrtlGmix_strictConvexOn_of_bound H hG h)

theorem nrtl_no_common_tangent_of_bound {d b : ℝ} (H : NRTLConvexityBound τ G d b)
    (hG : ∀ i j, 0 < G i j) (h : 2*(1+d)*b < 1) {y : Fin n → ℝ} :
    ¬ IsCommonTangentEquilibrium (nrtlChemPot τ G) x y := by
  rintro ⟨hx,hy,hne,he,hglob⟩
  let m := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hm : m ∈ OpenSimplex n := convex_openSimplex n hx hy (by norm_num) (by norm_num) (by norm_num)
  have hs := (nrtlGmix_strictConvexOn_of_bound H hG h).2 hx hy hne
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have ht := hglob m hm
  unfold tpdFromChemPot at ht
  simp only [mul_sub,Finset.sum_sub_distrib,nrtl_euler hG hm.1] at ht
  have hl : ∑ i, m i*nrtlChemPot τ G x i =
      (1/2)*nrtlGmix τ G x + (1/2)*nrtlGmix τ G y := by
    simp only [m, Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,← Finset.mul_sum]
    rw [nrtl_euler hG hx.1]
    simp_rw [he]
    rw [nrtl_euler hG hy.1]
  rw [hl] at ht
  change nrtlGmix τ G m < (1/2)*nrtlGmix τ G x+(1/2)*nrtlGmix τ G y at hs
  linarith

def nrtlSymTau (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if i=j then 0 else t

def nrtlSymG (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if i=j then 1 else q

theorem nrtl_symmetric_matrix (n : ℕ) (a t : ℝ) :
    nrtlGMatrix (nrtlSymTau n a) (nrtlSymTau n t) = nrtlSymG n (Real.exp (-a*t)) := by
  ext i j; by_cases he : i=j <;> simp [nrtlGMatrix,nrtlSymTau,nrtlSymG,he]

theorem nrtl_symmetric_curvature_parameters {q t : ℝ} (hq : 0 < q) (hu : q ≤ 1) (ht : 0 ≤ t) :
    NRTLConvexityBound (nrtlSymTau n t) (nrtlSymG n q) ((1-q)/(2*q)) (t/(2*q)) := by
  have hn : 0 ≤ 1-q := sub_nonneg.mpr hu
  have hrs : 2*((1-q)/(2*q))*q = 1-q := by field_simp
  have hrt : 2*(t/(2*q))*q = t := by field_simp
  have hs (m i : Fin n) : q ≤ nrtlSymG n q m i := by simp [nrtlSymG]; split_ifs <;> linarith
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro i j k m
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs m i) (show 0 ≤ 2*((1-q)/(2*q)) by positivity))
    rw [hrs]; unfold nrtlSymG; split_ifs <;> linarith
  · intro i j k l m
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs m i) (show 0 ≤ 2*(t/(2*q)) by positivity))
    rw [hrt]; unfold nrtlSymTau nrtlSymG; split_ifs <;> nlinarith [mul_nonneg ht hn,mul_nonneg ht hq.le]

theorem nrtl_ternary_three_quarters_bound :
    let τ := nrtlSymTau 3 (3/4)
    let q := Real.exp (-(3/20))
    let G := nrtlGMatrix (nrtlSymTau 3 (1/5)) τ
    NRTLConvexityBound τ G ((1-q)/(2*q)) ((3/4)/(2*q)) ∧
      2*(1+(1-q)/(2*q))*((3/4)/(2*q)) < 1 := by
  dsimp only
  rw [nrtl_symmetric_matrix]
  norm_num [show -(1/5:ℝ)*(3/4) = -(3/20) by norm_num]
  let q := Real.exp (-(3/20))
  have hq : 0 < q := Real.exp_pos _
  have hu : q ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hl : 17/20 ≤ q := by linarith [Real.add_one_le_exp (-(3/20:ℝ))]
  refine ⟨nrtl_symmetric_curvature_parameters hq hu (by norm_num),?_⟩
  change 2*(1+(1-q)/(2*q))*((3/4)/(2*q)) < 1
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ q+17/20 by positivity)]

theorem nrtl_ternary_three_quarters_strictConvex :
    let τ := nrtlSymTau 3 (3/4)
    StrictConvexOn ℝ (OpenSimplex 3) (nrtlGmix τ (nrtlGMatrix (nrtlSymTau 3 (1/5)) τ)) :=
  nrtlGmix_strictConvexOn_of_bound nrtl_ternary_three_quarters_bound.1
    (fun _ _ => Real.exp_pos _) nrtl_ternary_three_quarters_bound.2

theorem nrtl_ternary_three_quarters_no_phase_split {k : ℕ} {α : Fin k → ℝ}
    {phases : Fin k → Fin 3 → ℝ} {z : Fin 3 → ℝ} :
    let τ := nrtlSymTau 3 (3/4)
    ¬ IsPhaseSplit (nrtlGmix τ (nrtlGMatrix (nrtlSymTau 3 (1/5)) τ)) k α phases z :=
  StrictConvexOn_no_phase_split nrtl_ternary_three_quarters_strictConvex

theorem nrtl_ternary_three_quarters_no_common_tangent (x y : Fin 3 → ℝ) :
    let τ := nrtlSymTau 3 (3/4)
    ¬ IsCommonTangentEquilibrium (nrtlChemPot τ (nrtlGMatrix (nrtlSymTau 3 (1/5)) τ)) x y :=
  nrtl_no_common_tangent_of_bound nrtl_ternary_three_quarters_bound.1
    (fun _ _ => Real.exp_pos _) nrtl_ternary_three_quarters_bound.2

def nrtlLLLETau := nrtlSymTau 3 (5*Real.log 2)
def nrtlLLLEG : Matrix (Fin 3) (Fin 3) ℝ := nrtlGMatrix (nrtlSymTau 3 (1/5)) nrtlLLLETau

theorem nrtl_LLLE_matrix (i j : Fin 3) : nrtlLLLEG i j = if i=j then 1 else 1/2 := by
  unfold nrtlLLLEG nrtlLLLETau
  rw [nrtl_symmetric_matrix,show -(1/5:ℝ)*(5*Real.log 2) = -Real.log 2 by ring,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  simp [nrtlSymG,one_div]

private def excessTerm (u : ℝ) := (5*Real.log 2)*(u*(1-u)/(1+u))
private def singleTerm (u : ℝ) := u*Real.log u + excessTerm u
private def sepEnergy (x : Fin 3 → ℝ) := ∑ i, singleTerm (x i)

private def closedTernary : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private theorem compact_closedTernary : IsCompact closedTernary := by
  have hc := isCompact_range (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ
    (Fin 3)).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at hc
  convert hc using 1
  ext x; simp [closedTernary]

private theorem vertex_mem : Pi.single (0 : Fin 3) (1:ℝ) ∈ closedTernary := by
  refine ⟨fun i => ?_,by simp⟩
  simp [Pi.single_apply]; split_ifs <;> norm_num

private theorem witness_energy {x : Fin 3 → ℝ} (hx : x ∈ closedTernary) :
    nrtlGmix nrtlLLLETau nrtlLLLEG x = sepEnergy x := by
  have D (i : Fin 3) : nrtlDenom nrtlLLLEG x i = (1+x i)/2 := by
    have he (k : Fin 3) : nrtlLLLEG k i*x k = x k/2 + (if k=i then x k/2 else 0) := by
      rw [nrtl_LLLE_matrix]; split_ifs <;> ring
    simp only [nrtlDenom,he,Finset.sum_add_distrib,← Finset.sum_div, hx.2,Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have N (i : Fin 3) : nrtlNum nrtlLLLETau nrtlLLLEG x i = (5*Real.log 2)/2*(1-x i) := by
    have he (k : Fin 3) : nrtlLLLETau k i*nrtlLLLEG k i*x k =
        (5*Real.log 2)/2*(x k-(if k=i then x k else 0)) := by
      rw [nrtl_LLLE_matrix]; unfold nrtlLLLETau nrtlSymTau; split_ifs <;> ring
    simp [nrtlNum,he,← Finset.mul_sum,Finset.sum_sub_distrib,hx.2]
  simp only [nrtlGmix, nrtlExcess, hx.2,div_one,sepEnergy,singleTerm,Finset.sum_add_distrib,D,N]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hd : 0 < 1+x i := by linarith [hx.1 i]
  unfold excessTerm
  field_simp

theorem nrtl_LLLE_simplex_formula {x : Fin 3 → ℝ} (hx : x ∈ OpenSimplex 3) :
    nrtlGmix nrtlLLLETau nrtlLLLEG x = ∑ i, (x i*Real.log (x i) +
      (5*Real.log 2)*(x i*(1-x i)/(1+x i))) :=
  witness_energy ⟨fun i => (hx.1 i).le,hx.2⟩

private theorem sep_cont : ContinuousOn sepEnergy closedTernary := by
  apply continuousOn_finsetSum
  intro i _
  apply (Real.continuous_mul_log.comp (continuous_apply i)).continuousOn.add
  unfold excessTerm
  exact continuousOn_const.mul (((continuous_apply i).continuousOn.mul
    (continuousOn_const.sub (continuous_apply i).continuousOn)).div
    (continuousOn_const.add (continuous_apply i).continuousOn) (fun x hx => by
      exact (add_pos_of_pos_of_nonneg zero_lt_one (hx.1 i)).ne'))

private theorem edge_descent {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) δ, t * Real.log t + g t < g 0 := by
  let d := deriv g 0
  have hs := (hg.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (Iio_mem_nhds (show d < d + 1 by linarith))
  have hl := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(d+1)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht', hlog, hsl⟩ := (hpos.and (hsmall.and (hl.and hs))).exists
  change slope g 0 t < d+1 at hsl
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht] at hsl
  exact ⟨t,⟨ht,ht'⟩,by nlinarith [mul_lt_mul_of_pos_left hlog ht]⟩

private def transfer (x : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) (k : Fin 3) :=
  if k=i then x i+t else if k=j then x j-t else x k

private theorem transfer_sum (f : ℝ → ℝ) (x : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    ∑ k, f (transfer x i j t k) = (∑ k, f (x k)) + (f (x i+t)-f (x i)) +
      (f (x j-t)-f (x j)) := by
  have he (k : Fin 3) : f (transfer x i j t k) = f (x k) +
      (if k=i then f (x i+t)-f (x i) else 0) + (if k=j then f (x j-t)-f (x j) else 0) := by
    by_cases hi : k=i
    · subst k; simp [transfer,hij]
    by_cases hj : k=j
    · subst k; simp [transfer,hi]
    simp [transfer,hi,hj]
  simp [he,Finset.sum_add_distrib]

private theorem min_interior {x : Fin 3 → ℝ} (hx : x ∈ closedTernary)
    (hm : IsMinOn sepEnergy closedTernary x) : x ∈ OpenSimplex 3 := by
  refine ⟨fun i => ?_,hx.2⟩
  by_contra! h
  have hi : x i=0 := le_antisymm h (hx.1 i)
  have hp : ∃ j, 0 < x j := by
    by_contra! hn
    have he (j : Fin 3) : x j = 0 := le_antisymm (hn j) (hx.1 j)
    simpa [he] using hx.2
  obtain ⟨j,hj⟩ := hp
  have hij : i ≠ j := by rintro rfl; linarith
  let g := fun t => excessTerm t + singleTerm (x j-t)
  have hg : DifferentiableAt ℝ g 0 := by
    dsimp [g,singleTerm,excessTerm]
    fun_prop (disch := (norm_num <;> first | exact hj.ne' | positivity | linarith))
  obtain ⟨t,ht,hd⟩ := edge_descent hg hj
  have hs : transfer x i j t ∈ closedTernary := by
    refine ⟨fun k => ?_,?_⟩
    · unfold transfer; split_ifs <;> first | exact hx.1 _ | linarith [ht.1,ht.2]
    · have := transfer_sum id x hij t
      simpa [hx.2] using this
  have H := hm hs
  change sepEnergy x ≤ sepEnergy (transfer x i j t) at H
  unfold sepEnergy at H
  rw [transfer_sum _ _ hij,hi] at H
  simp [g,singleTerm,excessTerm] at hd H
  linarith

private theorem nonconstant_min {x : Fin 3 → ℝ} (hx : x ∈ OpenSimplex 3)
    (hm : IsMinOn sepEnergy closedTernary x) :
    ¬ (x 0=x 1 ∧ x 1=x 2) := by
  rintro ⟨h₀,h₁⟩
  have hs := hx.2
  rw [Fin.sum_univ_three] at hs
  have he (i : Fin 3) : x i=1/3 := by fin_cases i <;> dsimp <;> linarith
  have H := hm (vertex_mem)
  change sepEnergy x ≤ sepEnergy (Pi.single (0:Fin 3) 1) at H
  norm_num [sepEnergy,Fin.sum_univ_three,he,singleTerm,excessTerm,Pi.single_apply,
    Real.log_div] at H
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

private abbrev witnessEnergy := nrtlGmix nrtlLLLETau nrtlLLLEG
private abbrev witnessPot := nrtlChemPot nrtlLLLETau nrtlLLLEG

private theorem contact_at_min {x : Fin 3 → ℝ} (hx : x ∈ OpenSimplex 3)
    (hm : IsMinOn sepEnergy closedTernary x) :
    ∀ i, witnessPot x i = sepEnergy x := by
  let T := coordFunctional (fun _ : Fin 3 => (1:ℝ))
  let m := sepEnergy x
  have ht (w : Fin 3 → ℝ) : T w = ∑ i, w i := by simp [T]
  have hx' : x ∈ closedTernary := ⟨fun i => (hx.1 i).le,hx.2⟩
  have hlocal : IsLocalMin (fun w => witnessEnergy w - (m • T) w) x := by
    have hp : ∀ᶠ w in 𝓝 x, ∀ i, 0 < w i := Filter.eventually_all.mpr
      (fun i => Filter.Tendsto.eventually_const_lt (hx.1 i) (continuous_apply i).continuousAt)
    filter_upwards [hp] with w hw
    let s := ∑ i, w i
    have hs : 0 < s := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
    let y := s⁻¹ • w
    have hy : y ∈ closedTernary := by
      refine ⟨fun i => (mul_pos (inv_pos.mpr hs) (hw i)).le, ?_⟩
      simp only [y,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    have hm' := hm hy
    change m ≤ sepEnergy y at hm'
    rw [← witness_energy hy] at hm'
    change m ≤ nrtlGmix nrtlLLLETau nrtlLLLEG (s⁻¹ • w) at hm'
    rw [nrtlGmix_homogeneous (τ := nrtlLLLETau) (G := nrtlLLLEG) (x := w) (inv_pos.mpr hs),← div_eq_inv_mul,le_div_iff₀ hs] at hm'
    change witnessEnergy x - (m • T) x ≤ witnessEnergy w - (m • T) w
    simp only [smul_apply,smul_eq_mul,ht,hx.2,mul_one,witness_energy hx']
    change m-m ≤ witnessEnergy w-m*s
    linarith
  have H := hlocal.hasFDerivAt_eq_zero ((nrtl_hasFDerivAt (τ := nrtlLLLETau)
    (G := nrtlLLLEG) (fun _ _ => Real.exp_pos _) hx.1).sub (m • T).hasFDerivAt)
  intro i
  have H' := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) H
  simpa [sub_apply,coordFunctional_apply,smul_apply,ht,Pi.single_apply,mul_ite,sub_eq_zero,m]
    using H'

def IsThreePhaseEquilibriumNRTL (τ G : Matrix (Fin 3) (Fin 3) ℝ) (x y z : Fin 3 → ℝ) : Prop :=
  x ∈ OpenSimplex 3 ∧ y ∈ OpenSimplex 3 ∧ z ∈ OpenSimplex 3 ∧
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
  (∀ i, nrtlChemPot τ G x i = nrtlChemPot τ G y i) ∧
  (∀ i, nrtlChemPot τ G x i = nrtlChemPot τ G z i) ∧
  ∀ w ∈ OpenSimplex 3, 0 ≤ tpdFromChemPot (nrtlChemPot τ G) w x

theorem nrtl_symmetric_strict_LLLE :
    ∃ x y z, IsThreePhaseEquilibriumNRTL nrtlLLLETau nrtlLLLEG x y z := by
  obtain ⟨x,hx,hm⟩ := compact_closedTernary.exists_isMinOn
    ⟨_,vertex_mem⟩ sep_cont
  have ho := min_interior hx hm
  have hn := nonconstant_min ho hm
  let y : Fin 3 → ℝ := ![x 1,x 2,x 0]
  let z : Fin 3 → ℝ := ![x 2,x 0,x 1]
  have hy : y ∈ OpenSimplex 3 := by
    constructor
    · intro i; fin_cases i <;> apply ho.1
    · simpa [y, Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using ho.2
  have hz : z ∈ OpenSimplex 3 := by
    constructor
    · intro i; fin_cases i <;> apply ho.1
    · simpa [z, Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using ho.2
  have ey : sepEnergy y = sepEnergy x := by simp [y,sepEnergy,Fin.sum_univ_three]; ring
  have ez : sepEnergy z = sepEnergy x := by simp [z,sepEnergy,Fin.sum_univ_three]; ring
  have hmy : IsMinOn sepEnergy closedTernary y := fun _ hw => ey.trans_le (hm hw)
  have hmz : IsMinOn sepEnergy closedTernary z := fun _ hw => ez.trans_le (hm hw)
  have hμ := contact_at_min ho hm
  refine ⟨x,y,z,ho,hy,hz,?_,?_,?_,?_,?_,?_⟩
  · intro e
    exact hn ⟨congrFun e 0,congrFun e 1⟩
  · intro e
    exact hn ⟨congrFun e 2,congrFun e 0⟩
  · intro e
    exact hn ⟨congrFun e 1,congrFun e 2⟩
  · intro i; exact (hμ i).trans ((contact_at_min hy hmy i).trans ey).symm
  · intro i; exact (hμ i).trans ((contact_at_min hz hmz i).trans ez).symm
  · intro w hw
    have hw' : w ∈ closedTernary := ⟨fun i => (hw.1 i).le,hw.2⟩
    unfold tpdFromChemPot
    simp only [mul_sub,Finset.sum_sub_distrib,nrtl_euler (G := nrtlLLLEG)
      (fun _ _ => Real.exp_pos _) hw.1,hμ,← Finset.sum_mul,hw.2,one_mul,witness_energy hw']
    exact sub_nonneg.mpr (hm hw')

def nrtlCenter : Fin 3 → ℝ := fun _ => 1/3
def nrtlInteriorWitness (k i : Fin 3) : ℝ := if i=k then 1/2 else 1/4

private theorem center_mem : nrtlCenter ∈ OpenSimplex 3 := by
  constructor <;> norm_num [nrtlCenter,Fin.sum_univ_three]

private theorem interior_witness_mem (k : Fin 3) : nrtlInteriorWitness k ∈ OpenSimplex 3 := by
  constructor
  · intro i; unfold nrtlInteriorWitness; split_ifs <;> norm_num
  · fin_cases k <;> norm_num [Fin.sum_univ_three,nrtlInteriorWitness]

private theorem interior_energy_lt (k : Fin 3) :
    witnessEnergy (nrtlInteriorWitness k) < witnessEnergy nrtlCenter := by
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3<2^5)
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  unfold witnessEnergy
  rw [nrtl_LLLE_simplex_formula (interior_witness_mem k), nrtl_LLLE_simplex_formula center_mem]
  fin_cases k <;> norm_num [Fin.sum_univ_three,nrtlInteriorWitness,nrtlCenter,Real.log_div,h4] <;> linarith

theorem nrtl_LLLE_negative_tpd (k : Fin 3) :
    tpdFromChemPot (nrtlChemPot nrtlLLLETau nrtlLLLEG) (nrtlInteriorWitness k) nrtlCenter < 0 := by
  have hμ (i : Fin 3) : witnessPot nrtlCenter i = witnessPot nrtlCenter 0 := by
    fin_cases i <;> norm_num [witnessPot,nrtlChemPot,nrtlNum,nrtlDenom,nrtl_LLLE_matrix,
      nrtlCenter,nrtlLLLETau,nrtlSymTau,Fin.sum_univ_three] <;> ring
  have E := nrtl_euler (τ := nrtlLLLETau) (G := nrtlLLLEG) (fun _ _ => Real.exp_pos _) center_mem.1
  have hl (w : Fin 3 → ℝ) (hw : w ∈ OpenSimplex 3) :
      ∑ i, w i*witnessPot nrtlCenter i = witnessPot nrtlCenter 0 := by
    calc
      _ = ∑ i, w i*witnessPot nrtlCenter 0 := Finset.sum_congr rfl fun i _ => by rw [hμ i]
      _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]
  rw [hl nrtlCenter center_mem] at E
  unfold tpdFromChemPot
  simp only [mul_sub,Finset.sum_sub_distrib, nrtl_euler (G := nrtlLLLEG)
    (fun _ _ => Real.exp_pos _) (interior_witness_mem k).1,hl _ (interior_witness_mem k),E]
  exact sub_neg.mpr (interior_energy_lt k)

theorem nrtl_LLLE_not_convex : ¬ ConvexOn ℝ (OpenSimplex 3) (nrtlGmix nrtlLLLETau nrtlLLLEG) := by
  intro H
  let w := fun _ : Fin 3 => (1/3:ℝ)
  have hw : ∑ i, w i=1 := by norm_num [w,Fin.sum_univ_three]
  have hb : ∑ i, w i • nrtlInteriorWitness i = nrtlCenter := by
    ext j; fin_cases j <;> norm_num [w,Fin.sum_univ_three,nrtlInteriorWitness,nrtlCenter]
  have hh := H.map_sum_le (t := Finset.univ) (w := w) (fun i _ => by dsimp [w]; norm_num)
    hw (fun i _ => interior_witness_mem i)
  rw [hb] at hh
  simp only [Fin.sum_univ_three,w,smul_eq_mul] at hh
  linarith [interior_energy_lt 0,interior_energy_lt 1,interior_energy_lt 2]

end
end PhaseEqThermo
