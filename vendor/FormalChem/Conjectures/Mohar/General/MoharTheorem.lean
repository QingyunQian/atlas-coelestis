import Conjectures.Mohar.General.SmallDegreesAll
import Conjectures.Mohar.General.LargeD

namespace MoharGeneral

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Fewer than half of the adjacency eigenvalues lie strictly below the lower bound. -/
theorem mohar_neg_tail_lt {d : ℕ} (hd : 3 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    2 * Fintype.card {v : V // (adjHermitian G).eigenvalues v < -Real.sqrt (d - 1)} <
      Fintype.card V := by
  by_cases h40 : d < 40
  · exact mohar_small_d_neg_tail_lt hd h40 G hdeg
  · exact mohar_large_d_neg_tail_lt (Nat.le_of_not_gt h40) G hdeg

/-- The lower median adjacency eigenvalue is at least `-√(d - 1)`. -/
theorem mohar_lower_bound {d : ℕ} (hd : 3 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    -Real.sqrt (d - 1) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
  lower_median_of_neg_tail_lt G _ (mohar_neg_tail_lt hd G hdeg)

/-- The lower and upper median adjacency eigenvalues satisfy the respective one-sided bounds. -/
theorem mohar_median_bounds {d : ℕ} (hd : 3 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    -Real.sqrt (d - 1) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ ∧
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ ≤
      Real.sqrt (d - 1) :=
  ⟨mohar_lower_bound hd G hdeg, mohar_upper_bound G hd hdeg⟩

/-- Both median adjacency eigenvalues have absolute value at most `√(d - 1)`. -/
theorem mohar_median_abs_bounds {d : ℕ} (hd : 3 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    |(adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩| ≤
      Real.sqrt (d - 1) ∧
    |(adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩| ≤
      Real.sqrt (d - 1) := by
  obtain ⟨hlower, hupper⟩ := mohar_median_bounds hd G hdeg
  have horder : (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ ≤
      (adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ := by
    apply (adjHermitian G).eigenvalues₀_antitone
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  exact ⟨abs_le.mpr ⟨hlower.trans horder, hupper⟩,
    abs_le.mpr ⟨hlower, horder.trans hupper⟩⟩

/-- The median adjacency eigenvalue bound for a graph on `Fin n`. -/
theorem mohar_median_abs_bounds_fin {n d : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d) :
    |(adjHermitian G).eigenvalues₀ ⟨(n - 1) / 2, by rw [Fintype.card_fin]; omega⟩| ≤
      Real.sqrt (d - 1) ∧
    |(adjHermitian G).eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; omega⟩| ≤
      Real.sqrt (d - 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hupper : (⟨(n - 1) / 2, by rw [Fintype.card_fin]; omega⟩ :
      Fin (Fintype.card (Fin n))) =
      ⟨(Fintype.card (Fin n) - 1) / 2, by have := Fintype.card_pos (α := Fin n); omega⟩ :=
    Fin.ext (by simp only [Fintype.card_fin])
  have hlower : (⟨n / 2, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) =
      ⟨Fintype.card (Fin n) / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
    Fin.ext (by simp only [Fintype.card_fin])
  rw [hupper, hlower]
  exact mohar_median_abs_bounds hd G hdeg

end MoharGeneral
