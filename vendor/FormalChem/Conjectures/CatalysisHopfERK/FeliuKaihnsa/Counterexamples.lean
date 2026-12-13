import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net4Hopf
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net5Hopf
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.NetLVReverseBimolecular
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Minimality
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.PlanarNetworks

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

def AdmitsImaginaryPair : Prop :=
  ∃ k x, PosRates k ∧ N.IsPosEquilibrium k x ∧ HasPurelyImaginaryStoichEigenvalue N k x

/-- Reduced characteristic polynomial in (3) of Feliu–Kaihnsa. -/
def RealizesReduced (p : ℝ[X]) : Prop :=
  ∃ k x, PosRates k ∧ N.IsPosEquilibrium k x ∧ (massActionJac N k x).charpoly =
    X^(Fintype.card S - Module.finrank ℝ N.stoichSubspace)*p

private theorem full_rank {C R} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]
    (M : ReactionNetwork (Fin 3) C R) (h : ∀ v, v ∈ M.stoichSubspace) :
    Module.finrank ℝ M.stoichSubspace = 3 := by
  rw [show M.stoichSubspace = ⊤ from eq_top_iff.mpr fun v _ => h v]
  simp

theorem five_reaction_counterexamples :
    (HasSimpleHopfCrossing net5 ∧ ¬ HasSimpleHopfCrossing net5') ∧
    (AdmitsImaginaryPair net5 ∧ ¬ AdmitsImaginaryPair net5') ∧
    (RealizesReduced net5 ((X+10)*(X^2+1)) ∧ ¬ RealizesReduced net5' ((X+10)*(X^2+1))) := by
  have h := full_rank net5 net5_stoich
  have h' : Module.finrank ℝ net5'.stoichSubspace = 3 := (removal_preserves_stoich net5_motif) ▸ h
  refine ⟨⟨net5_crossing,net5Deleted_no_crossing⟩,
    ⟨⟨_,_,net5_positive,net5_equilibrium,net5_pair⟩,?_⟩,
    ⟨⟨_,_,net5_positive,net5_equilibrium,?_⟩,?_⟩⟩
  · rintro ⟨_,_,hk,he,hh⟩
    exact net5Deleted_no_pair hk he hh
  · simpa [h] using net5_charpoly
  · rintro ⟨_,_,hk,he,hp⟩
    exact net5Deleted_distinct hk he (by simpa [h'] using hp)

theorem four_reaction_counterexamples :
    (HasSimpleHopfCrossing net4 ∧ ¬ HasSimpleHopfCrossing net4') ∧
    (AdmitsImaginaryPair net4 ∧ ¬ AdmitsImaginaryPair net4') ∧
    (RealizesReduced net4 (X^2+1) ∧ ¬ RealizesReduced net4' (X^2+1)) := by
  have h' : Module.finrank ℝ net4'.stoichSubspace = 2 := (removal_preserves_stoich net4_motif) ▸ net4_rank
  refine ⟨⟨net4_crossing,net4Deleted_no_crossing⟩,
    ⟨⟨_,_,net4_positive,net4_equilibrium,net4_pair⟩,?_⟩,
    ⟨⟨_,_,net4_positive,net4_equilibrium,?_⟩,?_⟩⟩
  · rintro ⟨_,_,hk,he,hh⟩
    exact net4Deleted_no_pair hk he hh
  · simpa [net4_rank] using net4_charpoly
  · rintro ⟨_,_,hk,he,hp⟩
    exact net4Deleted_distinct hk he (by simpa [h'] using hp)

theorem bimolecular_counterexamples :
    (AdmitsImaginaryPair netLV' ∧ ¬ AdmitsImaginaryPair netLV) ∧
    RealizesReduced netLV (X^3+3*X^2+X+2) ∧ ¬ RealizesReduced netLV' (X^3+3*X^2+X+2) := by
  have h := full_rank netLV netLV_stoich
  have h' : Module.finrank ℝ netLV'.stoichSubspace = 3 := (removal_preserves_stoich netLV_motif) ▸ h
  refine ⟨⟨⟨_,_,lvUnit_positive,lvUnit_equilibrium,lvUnit_pair⟩,?_⟩,
    ⟨_,_,netLV_positive,netLV_equilibrium,?_⟩,?_⟩
  · rintro ⟨_,_,hk,he,hh⟩
    exact netLVFull_no_pair hk he hh
  · simpa [h] using netLV_charpoly
  · rintro ⟨_,_,_,he,hp⟩
    exact netLVDeleted_distinct he (by simpa [h'] using hp)

theorem planar_reduced_containment {M : ReactionNetwork (Fin 2) C R}
    {f r o : R} (H : IsIsolatedIntermediateMotif M 1 f r o)
    (channels : OnlyIntermediateChannels M f r o) {p : ℝ[X]} :
    RealizesReduced M p → RealizesReduced (removeReaction M r) p := by
  rintro ⟨k,x,hk,he,hp⟩
  obtain ⟨k',x',hk',he',hh⟩ := two_species_containment H channels hk he
  exact ⟨k',x',hk',he',by rw [hh,removal_preserves_stoich H,hp]⟩

theorem net5_third_eigenvalue :
    IsStoichEigenvalue net5 net5Rates net5State (-10) ∧ (-10 : ℝ) < 0 := by
  refine ⟨root_isStoich _ net5_equilibrium.1 (by norm_num) ?_,by norm_num⟩
  change (((massActionJac net5 net5Rates net5State).map Complex.ofRealHom).charpoly).IsRoot _
  rw [Matrix.charpoly_map,net5_charpoly]
  norm_num [Polynomial.IsRoot]

theorem net4_conservation (k : Rates (Fin 4)) (x : Fin 3 → ℝ) :
    net4.massActionVF k x 0-net4.massActionVF k x 1-net4.massActionVF k x 2=0 := by
  apply (net4_stoich _).mp
  rw [ReactionNetwork.massActionVF_eq_sum]
  exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,rfl⟩))

theorem net4_reduced_jacobian :
    onLeaf (massActionJac net4 net4Rates net4State) =
      !![131/203,449/203; -130/203,-131/203] := by
  rw [net4_jacobian]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [onLeaf]

theorem net5_witness_on_branch : rates5 1 = net5Rates ∧ state5 1 = net5State := by
  exact ⟨rfl,by norm_num [state5, net5State]⟩

theorem net4_witness_rate : rates4 1 = net4Rates := rfl

end
end CatalysisHopfERK.FeliuKaihnsa
