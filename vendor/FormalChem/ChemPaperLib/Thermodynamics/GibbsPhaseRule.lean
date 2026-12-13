import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Thermodynamics.GibbsDuhem
import Mathlib.Analysis.Calculus.Implicit

namespace ChemPaperLib.Thermodynamics.GibbsPhaseRule

open GibbsDuhem Matrix Set Filter
open ChemPaperLib.Foundations.Stoichiometry
open scoped Topology

noncomputable section

variable {ι Phase R : Type*} [Fintype ι]

theorem finrank_state (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (State ι) = Fintype.card ι + 2 := by
  simp [State, Module.finrank_prod]
  omega

/-- The attainable affinities, including when reactions are linearly dependent. -/
abbrev AffinitySpace (S : Matrix ι R ℝ) := LinearMap.range Sᵀ.mulVecLin

/-- Reaction affinities depend only on the chemical potentials. -/
def affinityResidual (S : Matrix ι R ℝ) : State ι →L[ℝ] AffinitySpace S :=
  Sᵀ.mulVecLin.rangeRestrict.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))

@[simp] theorem affinityResidual_apply (S : Matrix ι R ℝ) (z : State ι) :
    (affinityResidual S z : R → ℝ) = Sᵀ *ᵥ z.2.2 := rfl

def jointResidual (Φ : State ι → (Phase → ℝ)) (S : Matrix ι R ℝ)
    (z : State ι) : (Phase → ℝ) × AffinitySpace S :=
  (Φ z, affinityResidual S z)

theorem jointResidual_eq_zero_iff (Φ : State ι → (Phase → ℝ)) (S : Matrix ι R ℝ)
    (z : State ι) : jointResidual Φ S z = 0 ↔ Φ z = 0 ∧ Sᵀ *ᵥ z.2.2 = 0 := by
  change (Φ z, affinityResidual S z) = (0, 0) ↔ _
  rw [Prod.mk.injEq, Subtype.ext_iff]
  rfl

/-- Each extensive phase state supplies one Gibbs–Duhem row on intensive increments. -/
def gibbsDuhemPhaseDeriv (x : Phase → State ι) : State ι →L[ℝ] (Phase → ℝ) :=
  ContinuousLinearMap.pi fun α => intensiveResidual (x α)

@[simp] theorem gibbsDuhemPhaseDeriv_apply (x : Phase → State ι) (z : State ι) (α : Phase) :
    gibbsDuhemPhaseDeriv x z α = intensiveResidual (x α) z := rfl

variable [Fintype Phase] [Fintype R]

theorem finrank_affinitySpace (S : Matrix ι R ℝ) :
    Module.finrank ℝ (AffinitySpace S) = S.rank :=
  Sᵀ.finrank_range_mulVecLin.trans S.rank_transpose

def jointDeriv (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ) :
    State ι →L[ℝ] (Phase → ℝ) × AffinitySpace S :=
  DΦ.prod (affinityResidual S)

variable {Φ : State ι → (Phase → ℝ)} {DΦ : State ι →L[ℝ] (Phase → ℝ)} {z₀ : State ι}

theorem jointResidual_hasStrictFDerivAt (S : Matrix ι R ℝ) (hΦ : HasStrictFDerivAt Φ DΦ z₀) :
    HasStrictFDerivAt (jointResidual Φ S) (jointDeriv DΦ S) z₀ :=
  hΦ.prodMk (affinityResidual S).hasStrictFDerivAt

theorem finrank_jointResidual_codomain (Phase : Type*) [Fintype Phase] (S : Matrix ι R ℝ) :
    Module.finrank ℝ ((Phase → ℝ) × AffinitySpace S) = Fintype.card Phase + S.rank := by
  rw [Module.finrank_prod, Module.finrank_pi, finrank_affinitySpace]

/-- At a regular coexistence point, the implicit function parametrizes the whole nearby
zero set bijectively. Its derivative at zero is the inclusion of the tangent kernel. -/
theorem exists_local_coexistence_parametrization (S : Matrix ι R ℝ)
    (hΦ : HasStrictFDerivAt Φ DΦ z₀) (hzero : jointResidual Φ S z₀ = 0)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) :
    ∃ (g : (jointDeriv DΦ S).ker → State ι) (U : Set (jointDeriv DΦ S).ker) (V : Set (State ι)),
      IsOpen U ∧ (0 : (jointDeriv DΦ S).ker) ∈ U ∧ IsOpen V ∧ z₀ ∈ V ∧ g 0 = z₀ ∧
      HasStrictFDerivAt g (jointDeriv DΦ S).ker.subtypeL 0 ∧
      BijOn g U (V ∩ {z | jointResidual Φ S z = 0}) := by
  let f := jointResidual Φ S
  let A := jointDeriv DΦ S
  have hf := jointResidual_hasStrictFDerivAt S hΦ
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let e := hf.implicitToOpenPartialHomeomorph f A hr
  let g := hf.implicitFunction f A hr 0
  let U := (fun u : A.ker => ((0 : (Phase → ℝ) × AffinitySpace S), u)) ⁻¹' e.target
  have he₀ : e z₀ = (0, 0) := (hf.implicitToOpenPartialHomeomorph_self hr).trans (by rw [hzero])
  have hzV : z₀ ∈ e.source := hf.mem_implicitToOpenPartialHomeomorph_source hr
  refine ⟨g, U, e.source, e.open_target.preimage (continuous_const.prodMk continuous_id),
    show (0, 0) ∈ e.target by rw [← he₀]; exact e.map_source hzV, e.open_source, hzV, ?_, ?_, ?_⟩
  · simpa only [g, f, hzero] using hf.implicitFunction_apply_image hr
  · simpa only [g, f, hzero] using hf.to_implicitFunction hr
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      exact ⟨e.map_target hu, congrArg Prod.fst (e.right_inv hu)⟩
    · intro u hu v hv huv
      have h : e.symm (0, u) = e.symm (0, v) := huv
      exact congrArg Prod.snd ((e.right_inv hu).symm.trans ((congrArg e h).trans (e.right_inv hv)))
    · rintro z ⟨hz, hzero'⟩
      have he : e z = (0, (e z).2) := Prod.ext hzero' rfl
      refine ⟨(e z).2, ?_, ?_⟩
      · change (0, (e z).2) ∈ e.target
        rw [← he]
        exact e.map_source hz
      · change e.symm (0, (e z).2) = z
        rw [← he, e.left_inv hz]

def degreesOfFreedom (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ) : ℕ :=
  Module.finrank ℝ (jointDeriv DΦ S).ker

def independentComponents (S : Matrix ι R ℝ) : ℕ :=
  Fintype.card ι - S.rank

/-- Rank–nullity for the joint phase and reaction constraints at a regular point. -/
theorem gibbs_phase_rule_add (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) :
    degreesOfFreedom DΦ S + Fintype.card Phase + S.rank = Fintype.card ι + 2 := by
  have h := (jointDeriv DΦ S).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_jointResidual_codomain,
    finrank_state] at h
  unfold degreesOfFreedom
  omega

theorem gibbs_phase_rule_components (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) :
    degreesOfFreedom DΦ S = (independentComponents S + 2) - Fintype.card Phase := by
  have h := gibbs_phase_rule_add DΦ S hsurj
  have hS := S.rank_le_card_height
  unfold independentComponents
  omega

theorem gibbs_phase_rule_nonreactive (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) (hS : S.rank = 0) :
    degreesOfFreedom DΦ S + Fintype.card Phase = Fintype.card ι + 2 := by
  simpa [hS] using gibbs_phase_rule_add DΦ S hsurj

theorem gibbs_phase_rule_triple_point (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S))
    (hC : independentComponents S = 1) (hP : Fintype.card Phase = 3) :
    degreesOfFreedom DΦ S = 0 := by
  rw [gibbs_phase_rule_components DΦ S hsurj, hC, hP]

section IntegerStoichiometry

variable (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : StoichMatrix ι R)

theorem gibbs_phase_rule_add_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S))) :
    degreesOfFreedom DΦ (castReal S) + Fintype.card Phase + (castReal S).rank =
      Fintype.card ι + 2 :=
  gibbs_phase_rule_add DΦ (castReal S) hsurj

theorem gibbs_phase_rule_components_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S))) :
    degreesOfFreedom DΦ (castReal S) = (independentComponents (castReal S) + 2) - Fintype.card Phase :=
  gibbs_phase_rule_components DΦ (castReal S) hsurj

theorem gibbs_phase_rule_nonreactive_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S)))
    (hS : (castReal S).rank = 0) :
    degreesOfFreedom DΦ (castReal S) + Fintype.card Phase = Fintype.card ι + 2 :=
  gibbs_phase_rule_nonreactive DΦ (castReal S) hsurj hS

theorem gibbs_phase_rule_triple_point_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S)))
    (hC : independentComponents (castReal S) = 1) (hP : Fintype.card Phase = 3) :
    degreesOfFreedom DΦ (castReal S) = 0 :=
  gibbs_phase_rule_triple_point DΦ (castReal S) hsurj hC hP

/-- Component form with Gibbs–Duhem rows and integer stoichiometric coefficients. -/
theorem gibbs_phase_rule_gibbsDuhem_int (x : Phase → State ι)
    (hsurj : Function.Surjective (jointDeriv (gibbsDuhemPhaseDeriv x) (castReal S))) :
    degreesOfFreedom (gibbsDuhemPhaseDeriv x) (castReal S) =
      (independentComponents (castReal S) + 2) - Fintype.card Phase :=
  gibbs_phase_rule_components_int (gibbsDuhemPhaseDeriv x) S hsurj

end IntegerStoichiometry
end
end ChemPaperLib.Thermodynamics.GibbsPhaseRule
