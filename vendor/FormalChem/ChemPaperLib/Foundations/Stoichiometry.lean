import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ChemPaperLib.Foundations.Stoichiometry

open Matrix
open scoped BigOperators

noncomputable section

abbrev StoichMatrix (S R : Type*) := Matrix S R ℤ
abbrev ElementMatrix (E S : Type*) := Matrix E S ℤ

variable {ι κ ε : Type*}

def castRat (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map (↑)
def castReal (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (↑)
def ratCastReal (A : Matrix ι κ ℚ) : Matrix ι κ ℝ := A.map (↑)

@[simp] theorem castRat_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) :
    castRat A i j = (A i j : ℚ) := rfl

@[simp] theorem castReal_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) :
    castReal A i j = (A i j : ℝ) := rfl

@[simp] theorem ratCastReal_castRat (A : Matrix ι κ ℤ) : ratCastReal (castRat A) = castReal A := by
  ext i j
  exact Rat.cast_intCast _

variable {K : Type*} [Field K]

abbrev stoichLinMap [Fintype κ] (S : Matrix ι κ K) := S.mulVecLin

def stoichSubspace [Fintype κ] (S : Matrix ι κ K) := LinearMap.range (stoichLinMap S)

def conservationSubspace [Fintype ι] (S : Matrix ι κ K) := LinearMap.ker Sᵀ.mulVecLin

theorem stoichSubspace_eq_span_cols [Fintype κ] (S : Matrix ι κ K) :
    stoichSubspace S = Submodule.span K (Set.range S.col) := Matrix.range_mulVecLin S

theorem mem_conservationSubspace_iff [Fintype ι] {S : Matrix ι κ K} {y : ι → K} :
    y ∈ conservationSubspace S ↔ ∀ r, dotProduct y (S.col r) = 0 := by
  change Sᵀ *ᵥ y = 0 ↔ _
  rw [Matrix.mulVec_transpose]
  exact funext_iff

theorem dotProduct_eq_zero_of_mem_conservationSubspace [Fintype ι] [Fintype κ]
    {S : Matrix ι κ K} {y d : ι → K} (hy : y ∈ conservationSubspace S)
    (hd : d ∈ stoichSubspace S) : dotProduct y d = 0 := by
  obtain ⟨v, rfl⟩ := hd
  change dotProduct y (S *ᵥ v) = 0
  change Sᵀ *ᵥ y = 0 at hy
  rw [← Matrix.dotProduct_transpose_mulVec, hy, dotProduct_zero]

/-- Each row records an element count or a signed charge for every species. -/
def ElementBalanced [Fintype ι] (E : ElementMatrix ε ι) (S : StoichMatrix ι κ) : Prop :=
  ∀ e r, ∑ i, E e i * S i r = 0

theorem elementBalanced_iff_mul_eq_zero [Fintype ι] (E : ElementMatrix ε ι) (S : StoichMatrix ι κ) :
    ElementBalanced E S ↔ E * S = 0 := Matrix.ext_iff

theorem mul_eq_zero_iff_range_le_ker [Fintype ι] [Fintype κ] (E : Matrix ε ι K) (S : Matrix ι κ K) :
    E * S = 0 ↔ LinearMap.range S.mulVecLin ≤ LinearMap.ker E.mulVecLin := by
  rw [Matrix.ext_iff_mulVec]
  simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact h v
  · intro h v
    exact h ⟨v, rfl⟩

theorem elementBalanced_iff_range_le_ker [Fintype ι] [Fintype κ]
    (E : ElementMatrix ε ι) (S : StoichMatrix ι κ) :
    ElementBalanced E S ↔ stoichSubspace (castReal S) ≤ LinearMap.ker (castReal E).mulVecLin := by
  rw [stoichSubspace, stoichLinMap, ← mul_eq_zero_iff_range_le_ker, ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, castReal_apply, Matrix.zero_apply]
  constructor <;> intro h e r <;> exact_mod_cast h e r

theorem finrank_conservationSubspace_add_rank [Fintype ι] [Fintype κ] (S : Matrix ι κ K) :
    Module.finrank K (conservationSubspace S) + Matrix.rank S = Fintype.card ι := by
  rw [← Matrix.rank_transpose S, Nat.add_comm]
  rw [← Matrix.finrank_range_mulVecLin, conservationSubspace, ← Module.finrank_pi K (ι := ι)]
  exact Sᵀ.mulVecLin.finrank_range_add_finrank_ker

theorem conservation_on_compatClass [Fintype ι] [Fintype κ] {S : Matrix ι κ K} {x c y : ι → K}
    (hx : x - c ∈ stoichSubspace S) (hy : y ∈ conservationSubspace S) :
    dotProduct y x = dotProduct y c := by
  apply sub_eq_zero.mp
  rw [← dotProduct_sub]
  exact dotProduct_eq_zero_of_mem_conservationSubspace hy hx

theorem element_conservation_on_compatClass [Fintype ι] [Fintype κ]
    {E : ElementMatrix ε ι} {S : StoichMatrix ι κ} {x c : ι → ℝ}
    (h : ElementBalanced E S) (hx : x - c ∈ stoichSubspace (castReal S)) :
    castReal E *ᵥ x = castReal E *ᵥ c := by
  have hz := (elementBalanced_iff_range_le_ker E S).mp h hx
  change castReal E *ᵥ (x - c) = 0 at hz
  rwa [Matrix.mulVec_sub, sub_eq_zero] at hz

section OpenSystem

variable {X Y R : Type*}

/-- Assemble internal species, reservoir species and one electron row in that order. -/
def fullStoichMatrix (SX : StoichMatrix X R) (SY : StoichMatrix Y R) (sElectron : R → ℤ) :
    StoichMatrix (X ⊕ Y ⊕ Unit) R :=
  fromRows SX (fromRows SY (of fun (_ : Unit) => sElectron))

@[simp] theorem fullStoichMatrix_internal_flux [Fintype R]
    (SX : StoichMatrix X R) (SY : StoichMatrix Y R) (sElectron : R → ℤ) (v : R → ℝ) (i : X) :
    (castReal (fullStoichMatrix SX SY sElectron) *ᵥ v) (.inl i) = (castReal SX *ᵥ v) i := rfl

/-- The three contributions to the element and charge balance of each reaction. -/
theorem fullStoichMatrix_balance_blocks [Fintype X] [Fintype Y]
    (EX : ElementMatrix ε X) (EY : ElementMatrix ε Y) (Ee : ElementMatrix ε Unit)
    (SX : StoichMatrix X R) (SY : StoichMatrix Y R) (sElectron : R → ℤ) :
    fromCols EX (fromCols EY Ee) * fullStoichMatrix SX SY sElectron =
      EX * SX + (EY * SY + Ee * (of fun (_ : Unit) => sElectron)) := by
  rw [fullStoichMatrix, fromCols_mul_fromRows, fromCols_mul_fromRows]

/-- The full balance equation includes all three blocks, allowing exchange between them. -/
theorem openSystem_full_conservation [Fintype X] [Fintype Y] [Fintype R]
    (E : ElementMatrix ε (X ⊕ Y ⊕ Unit)) {SX : StoichMatrix X R} {SY : StoichMatrix Y R}
    {sElectron : R → ℤ} {x c : X ⊕ Y ⊕ Unit → ℝ}
    (h : E * fullStoichMatrix SX SY sElectron = 0)
    (hx : x - c ∈ stoichSubspace (castReal (fullStoichMatrix SX SY sElectron))) :
    castReal E *ᵥ x = castReal E *ᵥ c :=
  element_conservation_on_compatClass ((elementBalanced_iff_mul_eq_zero E _).mpr h) hx

end OpenSystem
end
end ChemPaperLib.Foundations.Stoichiometry
