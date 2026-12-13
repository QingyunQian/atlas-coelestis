import Papers.ComplexBalancedGAC.Defs
import Mathlib

/-!
Wiuf, arXiv:2609.24553, Sections 4–5: Chetaev energy and frozen dissipation.
The square-root entropy estimate below supplies the class propagation argument.
It replaces the inverse-function estimate; the final perturbation bound uses
class coercivity directly and does not require the paper's sharp constant 8/9.
-/

namespace Papers.ComplexBalancedGAC.WiufChetaevInequalities

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open scoped BigOperators Topology
noncomputable section

/-- The nonnegative scalar summand in Wiuf's frozen dissipation. -/
def phi (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

theorem phi_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ phi x y := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hid : x * (y / x) = y := by field_simp
  rw [phi, Real.log_div hx.ne' hy.ne']
  nlinarith

@[simp] theorem phi_self (x : ℝ) : phi x x = 0 := by
  by_cases hx : x = 0
  · simp [hx, phi]
  · simp [phi, hx]

theorem phi_scale {x y a : ℝ} (_hx : 0 < x) (_hy : 0 < y) (ha : 0 < a) :
    phi (a * x) (a * y) = a * phi x y := by
  rw [phi, mul_div_mul_left _ _ ha.ne', phi]
  ring

/-- A square-root lower bound, with no assumptions on the ordering of the arguments. -/
theorem sqrt_sub_sq_le_phi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ phi x y := by
  have hsx := Real.sqrt_pos.2 hx
  have hsy := Real.sqrt_pos.2 hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [Real.log_div hsy.ne' hsx.ne', Real.log_sqrt hy.le, Real.log_sqrt hx.le] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * x)
  have hid : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  rw [phi, Real.log_div hx.ne' hy.ne']
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

/-- This non-sharp constant suffices for the perturbation estimate. -/
theorem sub_sq_le_two_phi_mul_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) ^ 2 ≤ 2 * phi x y * (x + y) := by
  have h := sqrt_sub_sq_le_phi hx hy
  have hsx := Real.sq_sqrt hx.le
  have hsy := Real.sq_sqrt hy.le
  have hp := phi_nonneg hx hy
  have hsum : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 2 * (x + y) := by
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have hprod := mul_le_mul h hsum (sq_nonneg _) hp
  have hid : (Real.sqrt x - Real.sqrt y)^2 * (Real.sqrt x + Real.sqrt y)^2 =
      (x-y)^2 := by
    calc
      _ = ((Real.sqrt x)^2 - (Real.sqrt y)^2)^2 := by ring
      _ = _ := by rw [hsx, hsy]
  rw [hid] at hprod
  nlinarith

/-- The extension to zero is expressed without a logarithm of a quotient. -/
def chetaev {S : Type*} [Fintype S] (c z : S → ℝ) : ℝ :=
  ∑ i, (z i * (1 + Real.log (c i)) - z i * Real.log (z i))

theorem chetaev_eq {S : Type*} [Fintype S] {c z : S → ℝ}
    (hc : IsPos c) (hz : IsPos z) :
    chetaev c z = ∑ i, z i * (1 - Real.log (z i / c i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hz i).ne' (hc i).ne']
  ring

@[simp] theorem chetaev_zero {S : Type*} [Fintype S] (c : S → ℝ) :
    chetaev c 0 = 0 := by simp [chetaev]

theorem continuous_chetaev {S : Type*} [Fintype S] (c : S → ℝ) :
    Continuous (chetaev c) := by
  unfold chetaev
  fun_prop

theorem chetaev_pos {S : Type*} [Fintype S] [Nonempty S] {c z : S → ℝ}
    (hc : IsPos c) (hz : IsPos z) (hzc : ∀ i, z i ≤ c i) :
    0 < chetaev c z := by
  rw [chetaev_eq hc hz]
  apply Finset.sum_pos
  · intro i _
    have hl : Real.log (z i / c i) ≤ 0 :=
      Real.log_nonpos (div_nonneg (hz i).le (hc i).le) ((div_le_one (hc i)).2 (hzc i))
    exact mul_pos (hz i) (by linarith)
  · exact Finset.univ_nonempty

theorem hasDerivAt_chetaev {S : Type*} [Fintype S] {c : S → ℝ}
    {z : ℝ → S → ℝ} {z' : S → ℝ} {t : ℝ}
    (hc : IsPos c) (hz : IsPos (z t)) (hd : HasDerivAt z z' t) :
    HasDerivAt (fun s => chetaev c (z s))
      (-∑ i, Real.log (z t i / c i) * z' i) t := by
  have hi (i : S) := (hasDerivAt_pi.mp hd) i
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    ((hi i).mul_const (1 + Real.log (c i))).sub
      ((Real.hasDerivAt_mul_log (hz i).ne').comp t (hi i)))
  convert hsum using 1
  · funext s
    simp [chetaev, Finset.sum_apply]
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_div (hz i).ne' (hc i).ne']
    ring

theorem chetaev_ge_norm {S : Type*} [Fintype S] {c z : S → ℝ}
    (_hc : IsPos c) (hz : ∀ i, 0 ≤ z i) (hzc : ∀ i, z i ≤ c i) :
    ‖z‖ ≤ chetaev c z := by
  have hterm (i : S) : z i ≤ z i * (1 + Real.log (c i)) - z i * Real.log (z i) := by
    rcases (hz i).eq_or_lt with h | h
    · simp [← h]
    · have hl := Real.log_le_log h (hzc i)
      nlinarith [mul_nonneg (hz i) (sub_nonneg.2 hl)]
  calc
    ‖z‖ ≤ ∑ i, z i := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hz i))).2
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hz i)]
      exact Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ i)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm i)

section Flux
variable {C R : Type*} [Fintype R]
  (src dst : R → C) (q : R → ℝ)

def dissipation (A : C → ℝ) : ℝ := ∑ r, q r * phi (A (src r)) (A (dst r))

def perturbation (A : C → ℝ) (rho : R → ℝ) : ℝ :=
  ∑ r, q r * (rho r - 1) * A (src r) * Real.log (A (src r) / A (dst r))

theorem dissipation_nonneg {A : C → ℝ} (hq : ∀ r, 0 ≤ q r) (hA : ∀ a, 0 < A a) :
    0 ≤ dissipation src dst q A :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (hq r) (phi_nonneg (hA _) (hA _)))

theorem dissipation_eq_log_sum (A : C → ℝ)
    (hbal : ∑ r, q r * A (src r) = ∑ r, q r * A (dst r)) :
    dissipation src dst q A =
      ∑ r, q r * A (src r) * Real.log (A (src r) / A (dst r)) := by
  unfold dissipation phi
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc]
  linarith

theorem perturbed_log_sum_eq (A : C → ℝ) (rho : R → ℝ)
    (hbal : ∑ r, q r * A (src r) = ∑ r, q r * A (dst r)) :
    (∑ r, q r * rho r * A (src r) * Real.log (A (src r) / A (dst r))) =
      dissipation src dst q A + perturbation src dst q A rho := by
  rw [dissipation_eq_log_sum src dst q A hbal, perturbation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem perturbation_bound {A : C → ℝ} (rho : R → ℝ) {eta : ℝ}
    (hq : ∀ r, 0 ≤ q r) (hA : ∀ a, 0 < A a)
    (heta : ∀ r, |rho r - 1| ≤ eta) :
    |perturbation src dst q A rho| ≤
      eta * (dissipation src dst q A + ∑ r, q r * |A (src r) - A (dst r)|) := by
  calc
    _ ≤ ∑ r, |q r * (rho r - 1) * A (src r) *
        Real.log (A (src r) / A (dst r))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, eta * (q r * phi (A (src r)) (A (dst r)) +
        q r * |A (src r) - A (dst r)|) := by
      apply Finset.sum_le_sum
      intro r _
      have hid : q r * (rho r - 1) * A (src r) * Real.log (A (src r) / A (dst r)) =
          q r * (rho r - 1) * (phi (A (src r)) (A (dst r)) +
          (A (src r) - A (dst r))) := by unfold phi; ring
      rw [hid, abs_mul, abs_mul, abs_of_nonneg (hq r)]
      calc
        _ ≤ q r * eta * |phi (A (src r)) (A (dst r)) +
            (A (src r) - A (dst r))| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (heta r) (hq r)) (abs_nonneg _)
        _ ≤ q r * eta * (phi (A (src r)) (A (dst r)) + |A (src r) - A (dst r)|) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hq r) ((abs_nonneg _).trans (heta r)))
          simpa only [abs_of_nonneg (phi_nonneg (hA _) (hA _))] using
            abs_add_le (phi (A (src r)) (A (dst r))) (A (src r) - A (dst r))
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
end Flux

section Network
variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R)

def activity (c z : S → ℝ) (a : C) : ℝ :=
  monomial (N.complexVec a) z / monomial (N.complexVec a) c

def equilibriumFlux (k : Rates R) (c : S → ℝ) (r : R) : ℝ :=
  k r * monomial (N.complexVec (N.source r)) c

omit [DecidableEq S] in
theorem monomial_pos (a : S → ℕ) {z : S → ℝ} (hz : IsPos z) :
    0 < monomial a z := Finset.prod_pos (fun i _ => pow_pos (hz i) _)

theorem activity_pos {c z : S → ℝ} (hc : IsPos c) (hz : IsPos z) (a : C) :
    0 < activity N c z a := div_pos (monomial_pos _ hz) (monomial_pos _ hc)

omit [DecidableEq S] in
theorem log_monomial (a : S → ℕ) {z : S → ℝ} (hz : IsPos z) :
    Real.log (monomial a z) = ∑ i, (a i : ℝ) * Real.log (z i) := by
  rw [monomial, Real.log_prod (fun i _ => (pow_pos (hz i) _).ne')]
  simp only [Real.log_pow]

theorem log_activity {c z : S → ℝ} (hc : IsPos c) (hz : IsPos z) (a : C) :
    Real.log (activity N c z a) =
      ∑ i, (N.complexVec a i : ℝ) * Real.log (z i / c i) := by
  rw [activity, Real.log_div (monomial_pos _ hz).ne' (monomial_pos _ hc).ne',
    log_monomial _ hz, log_monomial _ hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hz i).ne' (hc i).ne']
  ring

theorem log_activity_ratio {c z : S → ℝ} (hc : IsPos c) (hz : IsPos z) (r : R) :
    Real.log (activity N c z (N.target r) / activity N c z (N.source r)) =
      ∑ i, N.rxnVec r i * Real.log (z i / c i) := by
  rw [Real.log_div (activity_pos N hc hz _).ne' (activity_pos N hc hz _).ne',
    log_activity N hc hz, log_activity N hc hz, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ReactionNetwork.rxnVec]
  ring

theorem flux_times_activity (k : Rates R) {c z : S → ℝ} (hc : IsPos c) (r : R) :
    equilibriumFlux N k c r * activity N c z (N.source r) =
      k r * monomial (N.complexVec (N.source r)) z := by
  unfold equilibriumFlux activity
  field_simp [(monomial_pos _ hc).ne']

theorem sum_weight_incidence (A : C → ℝ) (r : R) :
    (∑ a, A a * N.incidenceColumn r a) = A (N.target r) - A (N.source r) := by
  simp [ReactionNetwork.incidenceColumn, Pi.single_apply, mul_sub,
    Finset.sum_sub_distrib, mul_ite]

theorem complex_balance_weighted (k : Rates R) {c : S → ℝ}
    (hcb : N.IsComplexBalanced k c) (A : C → ℝ) :
    (∑ r, equilibriumFlux N k c r * A (N.source r)) =
      ∑ r, equilibriumFlux N k c r * A (N.target r) := by
  have hz : (∑ a, A a * N.laplacian k (fun a => monomial (N.complexVec a) c) a) = 0 := by
    rw [hcb.2]
    simp
  change (∑ a, A a * (∑ r, equilibriumFlux N k c r • N.incidenceColumn r) a) = 0 at hz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hz
  rw [Finset.sum_comm] at hz
  have heq : (∑ r, ∑ a, A a * (equilibriumFlux N k c r * N.incidenceColumn r a)) =
      ∑ r, equilibriumFlux N k c r * (A (N.target r) - A (N.source r)) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← sum_weight_incidence N A r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [heq] at hz
  simp only [mul_sub, Finset.sum_sub_distrib] at hz
  linarith

theorem chetaev_derivative_massAction (k : Rates R) {c : S → ℝ}
    {z : ℝ → S → ℝ} {t : ℝ} (hcb : N.IsComplexBalanced k c)
    (hz : IsPos (z t)) (hd : HasDerivAt z (N.massActionVF k (z t)) t) :
    HasDerivAt (fun s => chetaev c (z s))
      (dissipation N.source N.target (equilibriumFlux N k c) (activity N c (z t))) t := by
  convert hasDerivAt_chetaev hcb.1 hz hd using 1
  rw [dissipation_eq_log_sum _ _ _ _ (complex_balance_weighted N k hcb _)]
  simp_rw [ReactionNetwork.massActionVF_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [flux_times_activity N k hcb.1]
  have hlog := log_activity_ratio N hcb.1 hz r
  rw [Real.log_div (activity_pos N hcb.1 hz _).ne'
    (activity_pos N hcb.1 hz _).ne'] at hlog ⊢
  calc
    _ = k r * monomial (N.complexVec (N.source r)) (z t) *
        (-(∑ i, N.rxnVec r i * Real.log (z t i / c i))) := by rw [← hlog]; ring
    _ = _ := by
      rw [mul_neg, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring

theorem chetaev_derivative_perturbed (k rho : Rates R) {c : S → ℝ}
    {z : ℝ → S → ℝ} {t : ℝ} (hcb : N.IsComplexBalanced k c)
    (hz : IsPos (z t)) (hd : HasDerivAt z (N.massActionVF (fun r => k r * rho r) (z t)) t) :
    HasDerivAt (fun s => chetaev c (z s))
      (dissipation N.source N.target (equilibriumFlux N k c) (activity N c (z t)) +
        perturbation N.source N.target (equilibriumFlux N k c) (activity N c (z t)) rho) t := by
  rw [← perturbed_log_sum_eq _ _ _ _ _ (complex_balance_weighted N k hcb _)]
  convert hasDerivAt_chetaev hcb.1 hz hd using 1
  simp_rw [ReactionNetwork.massActionVF_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hf : equilibriumFlux N k c r * rho r * activity N c (z t) (N.source r) =
      (k r * rho r) * monomial (N.complexVec (N.source r)) (z t) := by
    calc
      _ = (equilibriumFlux N k c r * activity N c (z t) (N.source r)) * rho r := by ring
      _ = _ := by rw [flux_times_activity N k hcb.1]; ring
  rw [hf]
  have hlog := log_activity_ratio N hcb.1 hz r
  rw [Real.log_div (activity_pos N hcb.1 hz _).ne'
    (activity_pos N hcb.1 hz _).ne'] at hlog ⊢
  calc
    _ = (k r * rho r) * monomial (N.complexVec (N.source r)) (z t) *
        (-(∑ i, N.rxnVec r i * Real.log (z t i / c i))) := by rw [← hlog]; ring
    _ = _ := by
      rw [mul_neg, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring

theorem monomial_split (sigma : Finset S) (a : S → ℕ) (x : S → ℝ) :
    monomial a x = monomial (fun i : sigma => a i.val) (fun i : sigma => x i.val) *
      ∏ i : {i : S // i ∉ sigma}, x i.val ^ a i.val := by
  unfold monomial
  convert! (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ sigma) (fun i => x i ^ a i)).symm

theorem massAction_project (sigma : Finset S) (k : Rates R) (x : S → ℝ) (i : sigma) :
    N.massActionVF k x i.val =
      (N.embeddedNetwork sigma).massActionVF
        (N.embeddedRates sigma k (fun j => x j.val)) (fun j => x j.val) i := by
  rw [ReactionNetwork.massActionVF_apply, ReactionNetwork.massActionVF_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [monomial_split sigma]
  simp only [ReactionNetwork.embeddedRates, ReactionNetwork.rxnVec,
    ReactionNetwork.embeddedNetwork, ReactionNetwork.embeddedVertex, ReactionNetwork.projectedComplex]
  unfold monomial
  simp only [ReactionNetwork.projectedComplex]
  ring

end Network

end
end Papers.ComplexBalancedGAC.WiufChetaevInequalities
