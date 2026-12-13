import Papers.ElectrocatalysisHER_OER.Defs

noncomputable section

open scoped BigOperators

namespace Papers.ElectrocatalysisHER_OER.OERKingAltman

open ChemPaperLib.SurfaceAndCatalysis

abbrev I := Fin 4
abbrev V := I → ℝ

abbrev IsProb := ClosedSimplex (Fin 4)

def Positive (p : V) : Prop := ∀ i, 0 < p i

theorem prob_le_one {p : V} (hp : IsProb p) (i : I) : p i ≤ 1 := by
  calc
    p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

theorem rhs_mass (u v p : V) : (∑ i, oerVF u v p i) = 0 := by
  simp only [Fin.sum_univ_four, oerVF]
  ring!

theorem tree_flux (u v : V) (i : I) :
    u i * oerTreeWeight u v i - v i * oerTreeWeight u v (i + 1) =
      (∏ j, u j) - (∏ j, v j) := by
  fin_cases i <;> simp only [oerTreeWeight, Fin.prod_univ_four] <;> ring!

theorem treeWeight_pos {u v : V} (hu : Positive u) (hv : Positive v)
    (i : I) : 0 < oerTreeWeight u v i := by
  unfold oerTreeWeight
  have h₁ := hu (i + 1)
  have h₂ := hu (i + 2)
  have h₃ := hu (i + 3)
  have g₀ := hv i
  have g₁ := hv (i + 1)
  have g₂ := hv (i + 2)
  positivity

theorem denom_pos {u v : V} (hu : Positive u) (hv : Positive v) :
    0 < oerDenom u v :=
  Finset.sum_pos (fun i _ => treeWeight_pos hu hv i) Finset.univ_nonempty

theorem treeπ_pos {u v : V} (hu : Positive u) (hv : Positive v) :
    Positive (oerSteady u v) :=
  fun i => div_pos (treeWeight_pos hu hv i) (denom_pos hu hv)

theorem treeπ_isProb {u v : V} (hu : Positive u) (hv : Positive v) :
    IsProb (oerSteady u v) := by
  refine ⟨fun i => (treeπ_pos hu hv i).le, ?_⟩
  simp only [oerSteady, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (denom_pos hu hv).ne'

theorem stationary_flux {u v : V} (hu : Positive u) (hv : Positive v)
    (i : I) : oerEdgeFlux u v (oerSteady u v) i = oerNetFlux u v := by
  unfold oerEdgeFlux oerSteady oerNetFlux
  field_simp [(denom_pos hu hv).ne']
  linear_combination tree_flux u v i

theorem rhs_treeπ_eq_zero {u v : V} (hu : Positive u) (hv : Positive v) :
    oerVF u v (oerSteady u v) = 0 := by
  funext i
  simp [oerVF, stationary_flux hu hv]

end Papers.ElectrocatalysisHER_OER.OERKingAltman
