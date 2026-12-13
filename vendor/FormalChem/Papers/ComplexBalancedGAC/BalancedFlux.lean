import Mathlib
import ChemPaperLib.Kinetics.MassAction

namespace Papers.ComplexBalancedGAC.Core

open ChemPaperLib.Kinetics
open scoped BigOperators
noncomputable section

namespace BalancedFlux

variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C]
variable (s t : R → C) (q : R → ℝ)

def div (j : C) : ℝ :=
  (∑ r with t r = j, q r) - ∑ r with s r = j, q r

private theorem fibers (f : R → C) (a : C → ℝ) :
    ∑ j, a j * (∑ r with f r = j, q r) = ∑ r, q r * a (f r) := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun r => q r * a (f r))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2, mul_comm]

theorem weighted (a : C → ℝ) :
    ∑ j, a j * div s t q j = ∑ r, q r * (a (t r) - a (s r)) := by
  simp only [div, mul_sub, Finset.sum_sub_distrib, fibers]

theorem returnPath (hq : ∀ r, 0 < q r) (hb : ∀ j, div s t q j = 0) (e : R) :
    Relation.ReflTransGen
      (fun u v => ∃ r, s r = u ∧ t r = v ∧ 0 < q r) (t e) (s e) := by
  classical
  let A := Relation.ReflTransGen
    (fun u v => ∃ r, s r = u ∧ t r = v ∧ 0 < q r) (t e)
  let a : C → ℝ := fun j => if A j then 1 else 0
  have ht : A (t e) := .refl
  have closed (r : R) (h : A (s r)) : A (t r) :=
    h.tail ⟨r, rfl, rfl, hq r⟩
  have hn (r : R) : 0 ≤ q r * (a (t r) - a (s r)) := by
    by_cases h : A (s r)
    · simp [a, h, closed r h]
    · by_cases h' : A (t r) <;> simp [a, h, h', (hq r).le]
  have hz := (weighted s t q a).symm
  simp only [hb, mul_zero, Finset.sum_const_zero] at hz
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hn r)).mp hz e
    (Finset.mem_univ e)
  change A (s e)
  by_contra h
  simp [a, ht, h, (hq e).ne'] at he

end BalancedFlux

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

def flux (k : Rates R) (x : S → ℝ) (r : R) : ℝ :=
  k r * monomial (N.complexVec (N.source r)) x

omit [DecidableEq S] in
theorem monomial_pos (y : S → ℕ) {x : S → ℝ} (hx : IsPos x) :
    0 < monomial y x :=
  Finset.prod_pos (fun i _ => pow_pos (hx i) _)

theorem flux_pos {k : Rates R} {x : S → ℝ} (hk : PosRates k) (hx : IsPos x) (r : R) :
    0 < flux N k x r := mul_pos (hk r) (monomial_pos _ hx)

theorem laplacian_apply (k : Rates R) (x : S → ℝ) (j : C) :
    N.laplacian k (fun u => monomial (N.complexVec u) x) j =
      BalancedFlux.div N.source N.target (flux N k x) j := by
  change (∑ r, flux N k x r • N.incidenceColumn r) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ReactionNetwork.incidenceColumn, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, BalancedFlux.div, Finset.sum_filter]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro r _
  · by_cases h : N.target r = j <;> simp [h]
  · by_cases h : N.source r = j <;> simp [h]

theorem balance_div {k : Rates R} {c : S → ℝ} (hc : N.IsComplexBalanced k c) (j : C) :
    BalancedFlux.div N.source N.target (flux N k c) j = 0 := by
  rw [← laplacian_apply]
  exact congrFun hc.2 j

theorem weaklyReversible {k : Rates R} {c : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) : N.IsWeaklyReversible := by
  intro r
  have p := BalancedFlux.returnPath N.source N.target (flux N k c)
    (flux_pos N hk hc.1) (balance_div N hc) r
  exact Relation.ReflTransGen.mono (p := N.HasEdge)
    (fun _ _ ⟨e, hs, ht, _⟩ => ⟨e, hs, ht⟩) _ _ p

end
end Papers.ComplexBalancedGAC.Core
