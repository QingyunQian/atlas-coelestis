import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace CatalysisHopfERK.ERK

/-- Strict changes of sign give an indexed, ordered family of roots. -/
theorem roots_in_intervals {n : ℕ} (p : ℝ → ℝ) (hp : Continuous p) (a b : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i) (hs : ∀ i, p (a i) < 0 ∧ 0 < p (b i) ∨ p (b i) < 0 ∧ 0 < p (a i))
    (hsep : ∀ i j, i < j → b i ≤ a j) :
    ∃ u : Fin n → ℝ, StrictMono u ∧ ∀ i, u i ∈ Set.Ioo (a i) (b i) ∧ p (u i) = 0 := by
  have roots (i) : ∃ v ∈ Set.Ioo (a i) (b i), p v = 0 := by
    rcases hs i with h | h
    · exact intermediate_value_Ioo (hab i) hp.continuousOn h
    · exact intermediate_value_Ioo' (hab i) hp.continuousOn h
  choose u hu hz using roots
  exact ⟨u,fun i j hij => (hu i).2.trans_le ((hsep i j hij).trans (hu j).1.le),
    fun i => ⟨hu i,hz i⟩⟩

end CatalysisHopfERK.ERK
