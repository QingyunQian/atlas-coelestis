import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases

/-!
# P-matrix injectivity of mass-action vector fields on the positive orthant

Statement. Consider a mass-action reaction network on `d` species with strictly positive rate
constants, and suppose that the Jacobian of the mass-action velocity field is a P-matrix (every
principal minor of every order is positive) at every point of the strictly positive orthant. Then
the velocity field is injective on the positive orthant: two positive compositions that produce
the same velocity must coincide.

Scope of the claim. The domain is the whole positive orthant and the conclusion is injectivity of
the field on it, in the full-dimensional form of the Gale–Nikaido criterion. The P-matrix
hypothesis is not compatible with a conservation law: if the network has a nontrivial conserved
quantity, that is a nonzero vector `theta` with `theta · (target r - source r) = 0` for every
reaction `r`, then `theta` lies in the left null space of the Jacobian at every composition, so the
full Jacobian is singular at every positive composition and never satisfies `IsPMatrix`. The
hypothesis therefore presupposes that the stoichiometric subspace is all of `R^d`; a network with
conserved quantities is outside the scope of this statement and calls for the stoichiometric-class
form of the criterion, stated separately.
-/

namespace ComparatorChallenges.GaleNikaidoInjectivity

open Matrix
open scoped BigOperators

noncomputable section

/-- A mass-action reaction network with independently labelled reactions. -/
structure Network (d n : ℕ) where
  /-- Source (reactant) complex of each reaction, as an exponent vector. -/
  source : Fin n → Fin d → ℕ
  /-- Target (product) complex of each reaction, as an exponent vector. -/
  target : Fin n → Fin d → ℕ

/-- Complex monomial. -/
def mono {d : ℕ} (e : Fin d → ℕ) (x : Fin d → ℝ) : ℝ := ∏ i, x i ^ e i

/-- Coordinate derivative of a complex monomial. -/
def dmono {d : ℕ} (e : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  ((e j : ℝ) * x j ^ (e j - 1)) * ∏ i ∈ Finset.univ.erase j, x i ^ e i

/-- Mass-action velocity field. -/
def field {d n : ℕ} (N : Network d n) (k : Fin n → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ r, k r * ((N.target r i : ℝ) - (N.source r i : ℝ)) * mono (N.source r) x

/-- Jacobian of the mass-action velocity field. -/
def jacobian {d n : ℕ} (N : Network d n) (k : Fin n → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ r, k r * ((N.target r i : ℝ) - (N.source r i : ℝ)) * dmono (N.source r) x j

/-- `A` is a P-matrix: every principal minor is positive. -/
def IsPMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (m : ℕ) (e : Fin m → Fin d), Function.Injective e →
    0 < (Matrix.of (fun a b : Fin m => A (e a) (e b))).det

/-- Strict positivity of a composition vector: a point of the positive orthant. -/
def Positive {d : ℕ} (x : Fin d → ℝ) : Prop := ∀ i, 0 < x i

/-- Model assumptions of the Gale–Nikaido injectivity criterion: strictly positive rate
constants and a P-matrix Jacobian at every point of the positive orthant. -/
structure ModelAssumptions {d n : ℕ} (N : Network d n) (k : Fin n → ℝ) : Prop where
  /-- Rate constants are strictly positive. -/
  rate_pos : ∀ r, 0 < k r
  /-- The Jacobian is a P-matrix at every positive composition. -/
  jacobian_pMatrix : ∀ x : Fin d → ℝ, Positive x → IsPMatrix (jacobian N k x)

/-- **Gale–Nikaido injectivity criterion.** A mass-action velocity field with strictly positive
rates and a P-matrix Jacobian on the full positive orthant is injective there. -/
def InjectivityCriterion : Prop :=
  ∀ (d n : ℕ) (N : Network d n) (k : Fin n → ℝ), ModelAssumptions N k →
    ∀ x y : Fin d → ℝ, Positive x → Positive y → field N k x = field N k y → x = y

/-! ## Non-vacuity witness: the autocatalytic step `X → 2 X` -/

/-- The autocatalytic step `X → 2 X`: one unit of species `0` is converted into two units. -/
def autocatalysis : Network 1 1 := ⟨fun _ => ![1], fun _ => ![2]⟩

/-- Unit rate constant. -/
def unitRate : Fin 1 → ℝ := fun _ => 1

/-- **Non-vacuity witness.** The autocatalytic step at unit rate has velocity field `x ↦ x` on a
single species, whose Jacobian `1` is a P-matrix, and that field is injective on the positive
orthant; both the model assumptions and the conclusion of the criterion are realised. -/
theorem injectivityCriterion_witness :
    ModelAssumptions autocatalysis unitRate ∧
      (∀ x y : Fin 1 → ℝ, Positive x → Positive y →
        field autocatalysis unitRate x = field autocatalysis unitRate y → x = y) := by
  refine ⟨⟨fun _ => zero_lt_one, ?_⟩, ?_⟩
  · intro x _ m e he
    have hcard : m ≤ 1 := by
      have := Fintype.card_le_of_injective e he
      simpa using this
    interval_cases m
    · simp
    · rw [Matrix.det_fin_one]
      have hfun : (fun a b : Fin 1 => jacobian autocatalysis unitRate x (e a) (e b))
          = fun _ _ => jacobian autocatalysis unitRate x 0 0 := by
        funext a b
        rw [Subsingleton.elim (e a) 0, Subsingleton.elim (e b) 0]
      rw [hfun]
      norm_num [jacobian, dmono, autocatalysis, unitRate]
  · intro x y _ _ h
    funext i
    have hi := congrFun h i
    have hx : field autocatalysis unitRate x i = x i := by
      fin_cases i
      simp [field, mono, autocatalysis, unitRate]
      norm_num
    have hy : field autocatalysis unitRate y i = y i := by
      fin_cases i
      simp [field, mono, autocatalysis, unitRate]
      norm_num
    rw [hx, hy] at hi
    exact hi

end

end ComparatorChallenges.GaleNikaidoInjectivity
