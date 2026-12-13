import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Defs
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Exclusions

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Filter Matrix Polynomial
open scoped Topology
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

theorem root_isStoich {k : Rates R} {x : S → ℝ} (hx : IsPos x) {z : ℂ} (hz : z ≠ 0)
    (h : ((massActionJac N k x).map Complex.ofReal).charpoly.IsRoot z) :
    IsStoichEigenvalue N k x z := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  obtain ⟨he, hne⟩ := Module.End.hasEigenvector_iff.mp hv
  have he' : (massActionJac N k x).map Complex.ofReal *ᵥ v = z • v :=
    Module.End.mem_eigenspace_iff.mp he
  refine ⟨v, ?_, hne, he'⟩
  have hh : z • v ∈ complexStoich N := by
    rw [← he']
    let weight := fun r j => ((flux N k x r * N.complexVec (N.source r) j / x j : ℝ) : ℂ) * v j
    have H : (massActionJac N k x).map Complex.ofReal *ᵥ v =
        ∑ r, (∑ j, weight r j) • (fun i => (N.rxnVec r i : ℂ)) := by
      ext i
      simp only [mulVec, dotProduct, Matrix.map_apply, jac_flux N hx, Complex.ofReal_sum,
        Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weight]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [H]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  simpa [smul_smul, hz] using (complexStoich N).smul_mem z⁻¹ hh

def HasSimpleHopfCrossing : Prop :=
  ∃ (k : ℝ → Rates R) (x : ℝ → S → ℝ) (u w : ℝ) (l : ℝ → ℂ),
    0 < w ∧ DifferentiableAt ℝ k u ∧ DifferentiableAt ℝ x u ∧
    DifferentiableAt ℝ l u ∧ l u = w * Complex.I ∧
    (∀ᶠ m in 𝓝 u, PosRates (k m) ∧ N.IsPosEquilibrium (k m) (x m) ∧
      N.PosCompatClass (x u) (x m) ∧ IsStoichEigenvalue N (k m) (x m) (l m)) ∧
    (((massActionJac N (k u) (x u)).map Complex.ofReal).charpoly.derivative.eval (l u) ≠ 0) ∧
    (∀ z, IsStoichEigenvalue N (k u) (x u) z → z ≠ l u → z ≠ star (l u) → z.re ≠ 0) ∧
    deriv (fun m => (l m).re) u ≠ 0

theorem no_crossing_of_no_pair
    (h : ∀ k x, PosRates k → N.IsPosEquilibrium k x → ¬ HasPurelyImaginaryStoichEigenvalue N k x) :
    ¬ HasSimpleHopfCrossing N := by
  rintro ⟨k,x,u,w,l,hw,_,_,_,hl,he,_⟩
  obtain ⟨hk,hx,_,hs⟩ := he.self_of_nhds
  exact h _ _ hk hx ⟨w,hw,hl ▸ hs⟩

def surviving {n : ℕ} (i : Fin n) : {j : Fin (n+1) // j ≠ Fin.last n} :=
  finSuccAboveEquiv (Fin.last n) i

theorem sum_surviving {n : ℕ} (f : {j : Fin (n+1) // j ≠ Fin.last n} → ℝ) :
    ∑ j, f j = ∑ i, f (surviving i) := ((finSuccAboveEquiv (Fin.last n)).sum_comp f).symm

end
end CatalysisHopfERK.FeliuKaihnsa
