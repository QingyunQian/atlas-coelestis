import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Ring

namespace ChemPaperLib.SurfaceAndCatalysis

open scoped BigOperators
noncomputable section

def ClosedSimplex (ι : Type*) [Fintype ι] (θ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1

def OpenSimplex (ι : Type*) [Fintype ι] (θ : ι → ℝ) : Prop :=
  (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1

variable {ι : Type*} [Fintype ι]

def vacancy (θ : ι → ℝ) : ℝ := 1 - ∑ i, θ i

def ReducedClosedSimplex (θ : ι → ℝ) : Prop := (∀ i, 0 ≤ θ i) ∧ 0 ≤ vacancy θ

def ReducedOpenSimplex (θ : ι → ℝ) : Prop := (∀ i, 0 < θ i) ∧ 0 < vacancy θ

def withVacancy (θ : ι → ℝ) : Option ι → ℝ := fun i => i.elim (vacancy θ) θ

def dropVacancy (θ : Option ι → ℝ) : ι → ℝ := fun i => θ (some i)

@[simp] theorem dropVacancy_withVacancy (θ : ι → ℝ) : dropVacancy (withVacancy θ) = θ := rfl

theorem withVacancy_dropVacancy {θ : Option ι → ℝ} (h : ∑ i, θ i = 1) :
    withVacancy (dropVacancy θ) = θ := by
  rw [Fintype.sum_option] at h
  funext i
  cases i with
  | none => change 1 - ∑ i, θ (some i) = θ none; linarith
  | some => rfl

@[simp] theorem sum_withVacancy (θ : ι → ℝ) : ∑ i, withVacancy θ i = 1 := by
  rw [Fintype.sum_option]
  change (1 - ∑ i, θ i) + ∑ i, θ i = 1
  ring

theorem withVacancy_closed_iff (θ : ι → ℝ) :
    ClosedSimplex _ (withVacancy θ) ↔ ReducedClosedSimplex θ := by
  simp [ClosedSimplex, ReducedClosedSimplex, Option.forall, withVacancy, Fintype.sum_option,
    vacancy, and_comm]

theorem withVacancy_open_iff (θ : ι → ℝ) :
    OpenSimplex _ (withVacancy θ) ↔ ReducedOpenSimplex θ := by
  simp [OpenSimplex, ReducedOpenSimplex, Option.forall, withVacancy, Fintype.sum_option,
    vacancy, and_comm]

def closedSimplexEquiv : {θ : ι → ℝ // ReducedClosedSimplex θ} ≃
    {θ : Option ι → ℝ // ClosedSimplex _ θ} where
  toFun θ := ⟨_, (withVacancy_closed_iff _).2 θ.property⟩
  invFun θ := ⟨_, (withVacancy_closed_iff _).1 ((withVacancy_dropVacancy θ.property.2).symm ▸ θ.property)⟩
  left_inv _ := rfl
  right_inv θ := Subtype.ext (withVacancy_dropVacancy θ.property.2)

def openSimplexEquiv : {θ : ι → ℝ // ReducedOpenSimplex θ} ≃
    {θ : Option ι → ℝ // OpenSimplex _ θ} where
  toFun θ := ⟨_, (withVacancy_open_iff _).2 θ.property⟩
  invFun θ := ⟨_, (withVacancy_open_iff _).1 ((withVacancy_dropVacancy θ.property.2).symm ▸ θ.property)⟩
  left_inv _ := rfl
  right_inv θ := Subtype.ext (withVacancy_dropVacancy θ.property.2)

end
end ChemPaperLib.SurfaceAndCatalysis
