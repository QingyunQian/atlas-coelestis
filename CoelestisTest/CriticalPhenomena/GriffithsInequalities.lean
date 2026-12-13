import Coelestis.CriticalPhenomena.GriffithsInequalities

/-!
# Tests for CP-12 · Griffiths (GKS) inequalities

Ferromagnetic couplings that are nonzero on every set of sites, and a ferromagnetic two-site
graph model in a positive field, witness that the hypotheses can hold together. Known answers:
one spin in a field `h` has `⟨σ₁⟩ = tanh h`, and two spins coupled by `J` in zero field have
`⟨σ₁σ₂⟩ = tanh J` and `⟨σ₁⟩ = 0` (GKS-I holds with equality).
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena.Test

open CondensedMatter

/-- Couplings `J_A = 1` on every set of three sites satisfy the GKS hypotheses. -/
example (B C : Finset (Fin 3)) :
    0 ≤ gksExpect (fun _ => 1) (spinProduct B) ∧
      gksExpect (fun _ => 1) (spinProduct B) * gksExpect (fun _ => 1) (spinProduct C) ≤
        gksExpect (fun _ => 1) (fun σ => spinProduct B σ * spinProduct C σ) :=
  ⟨gks_first _ (fun _ => zero_le_one) B, gks_second _ (fun _ => zero_le_one) B C⟩

private def twoSites : IsingModel (⊤ : SimpleGraph (Fin 2)) := ⟨2, 1⟩

/-- A two-site graph with `J = 2`, `h = 1` at `β = 1` satisfies the CP-02 corollaries. -/
example :
    (0 ≤ ∑ σ, isingGibbs twoSites 1 σ * IsingModel.spin (σ 0) ∧
      0 ≤ ∑ σ, isingGibbs twoSites 1 σ * (IsingModel.spin (σ 0) * IsingModel.spin (σ 1))) ∧
    (∑ σ, isingGibbs twoSites 1 σ * spinProduct {0} σ) *
        (∑ σ, isingGibbs twoSites 1 σ * spinProduct {1} σ) ≤
      ∑ σ, isingGibbs twoSites 1 σ * (spinProduct {0} σ * spinProduct {1} σ) :=
  ⟨ising_spin_correlations_nonneg twoSites 1 zero_le_one (by norm_num [twoSites])
      (by norm_num [twoSites]) 0 1,
    ising_gks_second twoSites 1 zero_le_one (by norm_num [twoSites]) (by norm_num [twoSites])
      {0} {1}⟩

/-- A single coupling on the set of all sites. -/
private noncomputable def onAll {N : ℕ} (K : ℝ) : Finset (Fin N) → ℝ :=
  fun A => if A = Finset.univ then K else 0

private theorem gksWeight_onAll {N : ℕ} (K : ℝ) (σ : Fin N → Bool) :
    gksWeight (onAll K) σ = Real.exp (K * spinProduct Finset.univ σ) := by
  simp [gksWeight, onAll, ite_mul, zero_mul]

/-- One spin in a field `h` (the coupling on `{1}`): `⟨σ₁⟩ = tanh h`. -/
example (h : ℝ) : gksExpect (onAll (N := 1) h) (spinProduct Finset.univ) = Real.tanh h := by
  unfold gksExpect gksPartition
  simp only [gksWeight_onAll]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [spinProduct, IsingModel.spin, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  have hPos : 0 < Real.exp h + Real.exp (-h) := by positivity
  field_simp
  ring

/-- Two spins coupled by `J` in zero field (the coupling on `{1, 2}`): `⟨σ₁σ₂⟩ = tanh J`. -/
example (J : ℝ) : gksExpect (onAll (N := 2) J) (spinProduct Finset.univ) = Real.tanh J := by
  unfold gksExpect gksPartition
  simp only [gksWeight_onAll]
  rw [← finTwoArrowEquiv Bool |>.symm.sum_comp, ← finTwoArrowEquiv Bool |>.symm.sum_comp]
  simp [Fintype.sum_prod_type, spinProduct, Fin.prod_univ_two,
    IsingModel.spin, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hPos : 0 < Real.exp J + Real.exp (-J) := by positivity
  field_simp
  ring

/-- In zero field, a single spin of the coupled pair has `⟨σ₁⟩ = 0`. -/
example (J : ℝ) : gksExpect (onAll (N := 2) J) (spinProduct {0}) = 0 := by
  unfold gksExpect
  simp only [gksWeight_onAll]
  rw [← finTwoArrowEquiv Bool |>.symm.sum_comp]
  simp [Fintype.sum_prod_type, spinProduct, Fin.prod_univ_two,
    IsingModel.spin]

end Coelestis.CriticalPhenomena.Test
