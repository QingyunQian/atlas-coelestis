import ChemPaperLib.Kinetics.MassAction
import GAC.Persistence.Model.Network

namespace Papers.ComplexBalancedGAC.Normalization

open ChemPaperLib.Kinetics
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R) {d : ℕ} (e : Fin d ≃ S)

def vertex (a : C) : Fin d → ℕ := N.complexVec a ∘ e

def edge (r : R) := (vertex N e (N.source r), vertex N e (N.target r))

/-- Identify complexes by their vectors and retain only non-loop ordered pairs. -/
def network : GAC.Persistence.ReactionNetwork d where
  complexes := Finset.univ.image (vertex N e)
  reactions := (Finset.univ.image (edge N e)).filter (fun p => p.1 ≠ p.2)
  source_mem := by
    rintro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (N.source r))
  target_mem := by
    rintro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (N.target r))
  source_ne_target := fun _ hp => (Finset.mem_filter.mp hp).2

/-- Parallel labelled channels contribute additively to the rate of the normalized pair. -/
def rate (k : Rates R) (p : GAC.Persistence.Reaction (network N e)) : ℝ :=
  ∑ r with edge N e r = p.val, k r

theorem rate_pos {k : Rates R} (hk : PosRates k) (p : GAC.Persistence.Reaction (network N e)) :
    0 < rate N e k p := by
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp p.property).1
  exact Finset.sum_pos' (fun a _ => (hk a).le)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hk r⟩

private theorem map_path {a b : C} (h : N.Reaches a b) :
    Relation.ReflTransGen (GAC.Persistence.HasReaction (network N e))
      (vertex N e a) (vertex N e b) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨r, rfl, rfl⟩ := hstep
    by_cases he : vertex N e (N.source r) = vertex N e (N.target r)
    · rwa [← he]
    · exact ih.tail (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem (edge N e) (Finset.mem_univ r), he⟩)

theorem weaklyReversible (hw : N.IsWeaklyReversible) :
    GAC.Persistence.WeaklyReversible (network N e) := by
  rintro ⟨p, hp⟩
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
  exact (Relation.reflTransGen_iff_eq_or_transGen.mp (map_path N e (hw r))).resolve_left
    ((network N e).source_ne_target _ hp)

theorem massAction (k : Rates R) (x : S → ℝ) :
    GAC.Persistence.massAction (network N e) (rate N e k) (x ∘ e) = N.massActionVF k x ∘ e := by
  classical
  funext i
  let term (p : (Fin d → ℕ) × (Fin d → ℕ)) :=
    GAC.Persistence.monomial (x ∘ e) p.1 * ((p.2 i : ℝ) - (p.1 i : ℝ))
  have mono (a : C) : GAC.Persistence.monomial (x ∘ e) (vertex N e a) =
      monomial (N.complexVec a) x := e.prod_comp (fun j => x j ^ N.complexVec a j)
  have hf (p : GAC.Persistence.Reaction (network N e)) :
      rate N e k p * GAC.Persistence.monomial (x ∘ e) p.val.1 *
        ((p.val.2 i : ℝ) - (p.val.1 i : ℝ)) =
      ∑ r with edge N e r = p.val, k r * term (edge N e r) := by
    rw [mul_assoc]
    unfold rate
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2])
  change (∑ p : GAC.Persistence.Reaction (network N e), _) = N.massActionVF k x (e i)
  simp_rw [hf]
  rw [Finset.sum_coe_sort (network N e).reactions
    (fun p => ∑ r with edge N e r = p, k r * term (edge N e r)),
    Finset.sum_fiberwise_eq_sum_filter, N.massActionVF_apply]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : (edge N e r).1 = (edge N e r).2
  · have hi := congrFun h i
    simp only [edge, vertex, Function.comp_apply] at hi
    simp [network, h, ReactionNetwork.rxnVec, hi]
  · have hm : edge N e r ∈ (network N e).reactions :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩
    simp only [hm, ↓reduceIte]
    change k r * (GAC.Persistence.monomial (x ∘ e) (vertex N e (N.source r)) * _) = _
    rw [mono, mul_assoc]
    rfl

end
end Papers.ComplexBalancedGAC.Normalization
