import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nienhuis' scaling conjecture for square-lattice self-avoiding walks

Domain: polymer physics / statistical mechanics (`PolymerAndSoftMatter`).

This file records a classical open problem of two-dimensional statistical mechanics: the
conjectured strong asymptotics for the number `sawCount n` of self-avoiding walks of length `n`
on the square lattice, starting at the origin and counted as step sequences,

  `sawCount n = A * mu ^ n * n ^ (11 / 32) * (1 + o(1))`  as `n` tends to infinity,

with an amplitude `A > 0` and a connective constant `mu > 1`.

## Status of the claim

The statement `NienhuisSquareLatticeScaling` below is open. What is known and what is not has
to be kept apart carefully:

* Duminil-Copin and Smirnov (2012) proved that the connective constant of the *honeycomb*
  lattice equals `sqrt (2 + sqrt 2)`. That result concerns a different lattice and does not
  determine the connective constant of the square lattice.
* For the ordinary discrete self-avoiding walk on the square lattice, the analytic value of the
  connective constant, the critical exponents `gamma = 43 / 32` (hence `gamma - 1 = 11 / 32`) and
  `nu = 3 / 4`, and the strong asymptotic above with a positive amplitude are all still open.
  In particular no scaling limit of the discrete walk has been constructed; its conjectured
  description by `SLE(8/3)` remains conjectural.
* Some results in four dimensions concern logarithmic corrections for a specific weakly
  self-avoiding or continuous-time model. They are not statements about the ordinary discrete
  self-avoiding walk and are not to be conflated with the two-dimensional claim here.
* For dimension at least five the power correction disappears, and the corresponding asymptotic
  without an `n ^ (11 / 32)` factor is a theorem.

## Encoding note

The exponent has to be the *real* number `11 / 32`. Written as `(11 / 32 : Nat)` it would
silently truncate to `0`: with a natural-number exponent, the formula would instead assert
`sawCount n ~ A * mu ^ n` for the square lattice. Purely exponential asymptotics are proved for
the corresponding counts on `Z^d` when `d >= 5`, not in two dimensions. The definition below
therefore annotates the exponent as `(11 : Real) / 32`, so that the power is `Real.rpow` on real
exponents.

`Filter.atTop` expresses convergence as `n` tends to infinity. Changing finitely many initial
terms leaves this limit unchanged.
-/

namespace Conjectures.SquareLatticeSAW

/-- The four unit step vectors of the square lattice. -/
def sqStep : Fin 4 → ℤ × ℤ
  | 0 => (-1, 0) | 1 => (1, 0) | 2 => (0, -1) | 3 => (0, 1)

/-- The step that exactly undoes `d`. -/
def flipStep : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

/-- No lattice step is the zero vector. -/
theorem sqStep_ne_zero (d : Fin 4) : sqStep d ≠ 0 := by
  fin_cases d <;> decide

/-- Two unit steps sum to zero exactly when they are mutually opposite. -/
theorem sqStep_add_eq_zero_iff (d e : Fin 4) : sqStep d + sqStep e = 0 ↔ e = flipStep d := by
  fin_cases d <;> fin_cases e <;> decide

/-- The lattice point reached after `i` steps of the walk `σ`. -/
noncomputable def sawPoint {n : ℕ} (σ : Fin n → Fin 4) (i : Fin (n + 1)) : ℤ × ℤ :=
  Finset.sum (Finset.range i.val).attach (fun j =>
    sqStep (σ ⟨j.1, Nat.lt_of_lt_of_le (Finset.mem_range.1 j.2) (Nat.le_of_lt_succ i.isLt)⟩))

/-- The walk starts at the origin. -/
theorem sawPoint_zero {n : ℕ} (σ : Fin n → Fin 4) :
    sawPoint σ ⟨0, Nat.succ_pos n⟩ = 0 := by
  rw [sawPoint]
  simp

/-- The first vertex of the walk. -/
theorem sawPoint_one {n : ℕ} (σ : Fin n → Fin 4) (h : 1 ≤ n) :
    sawPoint σ ⟨1, Nat.lt_succ_of_le h⟩ = sqStep (σ ⟨0, h⟩) := by
  rw [sawPoint]
  simp only [Finset.range_one, Fin.val_mk]
  have hs : (Finset.attach {0} : Finset {x // x ∈ ({0} : Finset ℕ)}) = {⟨0, by simp⟩} := by
    refine Finset.ext (fun x => ?_)
    constructor
    · intro _
      exact Finset.mem_singleton.2 (Subtype.ext (Finset.mem_singleton.1 x.2))
    · intro _
      exact Finset.mem_attach _ x
  rw [hs, Finset.sum_singleton]

/-- The second vertex of the walk. -/
theorem sawPoint_two {n : ℕ} (σ : Fin n → Fin 4) (h₁ : 1 ≤ n) (h₂ : 2 ≤ n) :
    sawPoint σ ⟨2, Nat.lt_succ_of_le h₂⟩ = sqStep (σ ⟨0, h₁⟩) + sqStep (σ ⟨1, h₂⟩) := by
  rw [sawPoint]
  simp only [Fin.val_mk]
  have hs : (Finset.attach (Finset.range 2)) =
      {⟨0, by simp⟩, ⟨1, by simp⟩} := by
    refine Finset.ext (fun x => ?_)
    have hx : (x : ℕ) < 2 := Finset.mem_range.1 x.2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_attach]
    constructor
    · intro _
      have hx2 : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
      rcases hx2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · intro _; trivial
  rw [hs]
  have hne : (⟨0, by simp⟩ : {x // x ∈ (Finset.range 2)}) ∉
      ({⟨1, by simp⟩} : Finset {x // x ∈ (Finset.range 2)}) := by simp
  rw [Finset.sum_insert hne, Finset.sum_singleton]

/-- A walk is self-avoiding when all of its vertices are distinct. -/
def IsSAW {n : ℕ} (σ : Fin n → Fin 4) : Prop := Function.Injective (sawPoint σ)

/-- The number of self-avoiding walks of length `n` on the square lattice. -/
noncomputable def sawCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Fin n → Fin 4 => IsSAW σ)).card

/-- Nienhuis' conjecture: the number of self-avoiding walks of length `n` on the square lattice
grows like `A * mu ^ n * n ^ (11 / 32)`, for some amplitude `A > 0` and connective constant
`mu > 1`. -/
def NienhuisSquareLatticeScaling : Prop :=
  ∃ (A μ : ℝ), 0 < A ∧ 1 < μ ∧
    Filter.Tendsto
      (fun n : ℕ => (sawCount n : ℝ) / (μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
      Filter.atTop (nhds A)

/-- Every length-zero walk is self-avoiding. -/
theorem isSAW_zero (σ : Fin 0 → Fin 4) : IsSAW σ := by
  intro a b _
  exact Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- There is exactly one self-avoiding walk of length zero. -/
theorem sawCount_zero : sawCount 0 = 1 := by
  classical
  unfold sawCount
  rw [Finset.filter_true_of_mem (fun σ _ => isSAW_zero σ), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Every length-one walk is self-avoiding. -/
theorem isSAW_one (σ : Fin 1 → Fin 4) : IsSAW σ := by
  intro a b hab
  have h0 : sawPoint σ ⟨0, Nat.succ_pos 1⟩ = 0 := sawPoint_zero σ
  have h1 : sawPoint σ ⟨1, Nat.lt_succ_of_le (le_refl 1)⟩ = sqStep (σ ⟨0, le_refl 1⟩) :=
    sawPoint_one σ (le_refl 1)
  have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by have := a.isLt; omega
  have hb : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by have := b.isLt; omega
  obtain ha | ha := ha <;> obtain hb | hb := hb
  · exact Fin.ext (by omega)
  · exfalso
    have hA : a = ⟨0, Nat.succ_pos 1⟩ := Fin.ext ha
    have hB : b = ⟨1, Nat.lt_succ_of_le (le_refl 1)⟩ := Fin.ext hb
    rw [hA, hB, h0, h1] at hab
    exact sqStep_ne_zero _ hab.symm
  · exfalso
    have hA : a = ⟨1, Nat.lt_succ_of_le (le_refl 1)⟩ := Fin.ext ha
    have hB : b = ⟨0, Nat.succ_pos 1⟩ := Fin.ext hb
    rw [hA, hB, h0, h1] at hab
    exact sqStep_ne_zero _ hab
  · exact Fin.ext (by omega)

/-- There are exactly four self-avoiding walks of length one. -/
theorem sawCount_one : sawCount 1 = 4 := by
  classical
  unfold sawCount
  rw [Finset.filter_true_of_mem (fun σ _ => isSAW_one σ), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Injectivity of a map on `Fin 3` is equivalent to pairwise distinct values at `0`, `1`, `2`. -/
theorem injective_fin_three_iff {α : Type*} (f : Fin 3 → α) :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  constructor
  · intro h
    exact ⟨fun h01 => absurd (h h01) (by decide),
      fun h02 => absurd (h h02) (by decide),
      fun h12 => absurd (h h12) (by decide)⟩
  · rintro ⟨h01, h02, h12⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- A length-two walk is self-avoiding exactly when its second step does not undo its first. -/
theorem isSAW_two_iff (σ : Fin 2 → Fin 4) : IsSAW σ ↔ σ 1 ≠ flipStep (σ 0) := by
  unfold IsSAW
  rw [injective_fin_three_iff]
  have h0 : sawPoint σ (0 : Fin 3) = 0 := sawPoint_zero σ
  have h1 : sawPoint σ (1 : Fin 3) = sqStep (σ 0) := sawPoint_one σ (by decide)
  have h2 : sawPoint σ (2 : Fin 3) = sqStep (σ 0) + sqStep (σ 1) :=
    sawPoint_two σ (by decide) (le_refl 2)
  rw [h0, h1, h2]
  constructor
  · rintro ⟨_, h02, _⟩ he
    exact h02 ((sqStep_add_eq_zero_iff (σ 0) (σ 1)).mpr he).symm
  · intro hne
    refine ⟨fun he => sqStep_ne_zero _ he.symm, fun he => hne ?_, fun he => ?_⟩
    · exact (sqStep_add_eq_zero_iff (σ 0) (σ 1)).mp he.symm
    · have h' : sqStep (σ 0) + (0 : ℤ × ℤ) = sqStep (σ 0) + sqStep (σ 1) := by
        rw [add_zero]; exact he
      exact sqStep_ne_zero _ (add_left_cancel h').symm

/-- The length-two walk with first step `a` and second step `b`. -/
def mkWalk (a b : Fin 4) : Fin 2 → Fin 4 := fun i => if i = 0 then a else b

/-- The first step of `mkWalk a b`. -/
theorem mkWalk_zero (a b : Fin 4) : mkWalk a b 0 = a := by simp [mkWalk]

/-- The second step of `mkWalk a b`. -/
theorem mkWalk_one (a b : Fin 4) : mkWalk a b 1 = b := by
  simp [mkWalk]

/-- Length-two walks correspond to ordered pairs of steps. -/
def twoWalkEquiv : (Fin 2 → Fin 4) ≃ (Fin 4 × Fin 4) where
  toFun σ := (σ 0, σ 1)
  invFun p := mkWalk p.1 p.2
  left_inv σ := by
    funext i
    fin_cases i
    · simp [mkWalk]
    · simp [mkWalk]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp [mkWalk]

/-- In `Fin 4` exactly three values differ from a prescribed value. -/
theorem card_fin_four_ne (c : Fin 4) : (Finset.univ.filter (fun b : Fin 4 => b ≠ c)).card = 3 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
    Fintype.card_fin]

/-- There are exactly twelve self-avoiding walks of length two. -/
theorem sawCount_two : sawCount 2 = 12 := by
  classical
  have hcard : sawCount 2 = ∑ σ : Fin 2 → Fin 4, (if IsSAW σ then (1 : ℕ) else 0) := by
    unfold sawCount
    rw [Finset.card_filter]
  rw [hcard]
  have hiff : ∀ σ : Fin 2 → Fin 4,
      (if IsSAW σ then (1 : ℕ) else 0) = (if σ 1 ≠ flipStep (σ 0) then 1 else 0) := by
    intro σ
    simp only [isSAW_two_iff]
  rw [Finset.sum_congr rfl (fun σ _ => hiff σ)]
  rw [← Equiv.sum_comp twoWalkEquiv.symm (fun σ : Fin 2 → Fin 4 =>
    if σ 1 ≠ flipStep (σ 0) then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 4,
      (∑ b : Fin 4, (if (mkWalk a b) 1 ≠ flipStep ((mkWalk a b) 0) then (1 : ℕ) else 0)) = 3 := by
    intro a
    rw [show (fun b : Fin 4 =>
          (if (mkWalk a b) 1 ≠ flipStep ((mkWalk a b) 0) then (1 : ℕ) else 0))
        = (fun b : Fin 4 => if b ≠ flipStep a then (1 : ℕ) else 0) from by
      funext b; rw [mkWalk_zero, mkWalk_one]]
    rw [← Finset.card_filter (fun b : Fin 4 => b ≠ flipStep a) Finset.univ]
    exact card_fin_four_ne (flipStep a)
  rw [show (∑ x, ∑ y, (if twoWalkEquiv.symm (x, y) 1 ≠ flipStep (twoWalkEquiv.symm (x, y) 0)
        then (1 : ℕ) else 0))
      = ∑ x, ∑ y, (if mkWalk x y 1 ≠ flipStep (mkWalk x y 0) then (1 : ℕ) else 0) from rfl]
  simp only [hinner]
  norm_num

end Conjectures.SquareLatticeSAW
