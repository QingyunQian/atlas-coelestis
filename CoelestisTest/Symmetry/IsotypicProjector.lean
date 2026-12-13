import Coelestis.Symmetry.IsotypicProjector
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for SY-03 (projection operators onto irreducible representations)

* The group `S₂ = Equiv.Perm (Fin 2)` (that is, `ℤ/2`) acting on `ℂ²` by swapping the two
  coordinates. Its two irreducibles are the trivial and the sign representation on `ℂ`.
* Known answers: `P_+ v = ((v₀ + v₁)/2, (v₀ + v₁)/2)` and `P_- v = ((v₀ - v₁)/2, (v₁ - v₀)/2)`,
  i.e. `P_± = (1 ± swap)/2`, and `P_+ + P_- = 1`.
* Non-vacuity: both one-dimensional representations are irreducible and not isomorphic, so the
  hypotheses of SY-03.2–SY-03.4 and SY-03.8 hold together; the sign representation on `ℂ` is
  unitary (SY-03.7); `Fintype.card S₂` is invertible in `ℂ` (SY-03.6); and for the trivial group
  the trivial representation is a complete set of irreducibles (SY-03.5).
-/

namespace Coelestis.Symmetry.Test

open Module Representation

/-- `S₂` acting on `ℂ²` by permuting coordinates: `(ρ π v) i = v (π⁻¹ i)`. -/
noncomputable def swapRep : Representation ℂ (Equiv.Perm (Fin 2)) (Fin 2 → ℂ) where
  toFun π := LinearMap.funLeft ℂ ℂ π.symm
  map_one' := rfl
  map_mul' _ _ := by ext v i; rfl

/-- The sign representation of `S₂` on `ℂ`: `π ↦ sign(π)`. -/
noncomputable def signRep : Representation ℂ (Equiv.Perm (Fin 2)) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    (((Units.coeHom ℂ).comp (Units.map (Int.castRingHom ℂ).toMonoidHom)).comp Equiv.Perm.sign)

/-- The trivial representation of `S₂` on `ℂ`. -/
noncomputable abbrev trivRep : Representation ℂ (Equiv.Perm (Fin 2)) ℂ :=
  Representation.trivial ℂ (Equiv.Perm (Fin 2)) ℂ

theorem univ_perm_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

theorem card_perm_two : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  decide

theorem one_symm_two : (1 : Equiv.Perm (Fin 2)).symm = 1 := rfl

theorem signRep_apply (π : Equiv.Perm (Fin 2)) (z : ℂ) :
    signRep π z = (Equiv.Perm.sign π : ℂ) * z := by
  simp [signRep]

theorem signRep_character (π : Equiv.Perm (Fin 2)) :
    signRep.character π = Equiv.Perm.sign π := by
  unfold Representation.character signRep
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.trace_one]
  simp

theorem trivRep_character (π : Equiv.Perm (Fin 2)) : trivRep.character π = 1 := by
  have : trivRep π = 1 := LinearMap.ext fun v => Representation.trivial_apply (k := ℂ) (V := ℂ) π v
  simp [Representation.character, this]

/-- Every representation on the one-dimensional space `ℂ` is irreducible. -/
theorem isIrreducible_of_complex {G : Type*} [Monoid G] (τ : Representation ℂ G ℂ) :
    τ.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun T => ?_ }
  · have : (1 : ℂ) ∈ (⊤ : Subrepresentation τ) := trivial
    rw [← h] at this
    exact one_ne_zero (this : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ))
  · rcases eq_bot_or_eq_top T.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

instance : signRep.IsIrreducible := isIrreducible_of_complex _
instance : trivRep.IsIrreducible := isIrreducible_of_complex _
instance : (Representation.trivial ℂ Unit ℂ).IsIrreducible := isIrreducible_of_complex _

/-- The trivial and sign representations of `S₂` are not isomorphic. -/
theorem isEmpty_equiv_triv_sign : IsEmpty (trivRep.Equiv signRep) := by
  refine ⟨fun e => ?_⟩
  have h := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (Equiv.swap 0 1)) 1
  simp only [LinearMap.comp_apply, Representation.trivial_apply, signRep_apply,
    Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)] at h
  have h0 : e.toIntertwiningMap 1 = 0 := by
    have : (2 : ℂ) * e.toIntertwiningMap 1 = 0 := by
      push_cast at h; linear_combination h
    simp at this
  have : (1 : ℂ) = 0 := e.injective (by simp at h0)
  exact one_ne_zero this

/-! ### Known answers: `P_± = (1 ± swap)/2` on `ℂ²` -/

theorem P_triv_apply (v : Fin 2 → ℂ) (i : Fin 2) :
    isotypicProjector trivRep swapRep v i = (v 0 + v 1) / 2 := by
  simp only [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply, univ_perm_two,
    trivRep_character]
  rw [Finset.sum_pair (by decide)]
  fin_cases i <;> simp [swapRep, LinearMap.funLeft, card_perm_two, one_symm_two] <;> ring

theorem P_sign_apply (v : Fin 2 → ℂ) :
    isotypicProjector signRep swapRep v 0 = (v 0 - v 1) / 2 ∧
      isotypicProjector signRep swapRep v 1 = (v 1 - v 0) / 2 := by
  simp only [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply, univ_perm_two,
    signRep_character]
  rw [Finset.sum_pair (by decide)]
  simp [swapRep, LinearMap.funLeft, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
    card_perm_two, one_symm_two]
  constructor <;> ring

/-- Completeness checked by hand for `S₂` on `ℂ²`: `P_+ + P_- = 1`. -/
theorem P_triv_add_P_sign :
    isotypicProjector trivRep swapRep + isotypicProjector signRep swapRep = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  obtain ⟨h0, h1⟩ := P_sign_apply v
  fin_cases i
  · simp only [LinearMap.add_apply, Pi.add_apply, P_triv_apply, LinearMap.id_apply]
    simp [h0]; ring
  · simp only [LinearMap.add_apply, Pi.add_apply, P_triv_apply, LinearMap.id_apply]
    simp [h1]; ring

/-! ### The theorems apply (non-vacuity) -/

/-- SY-03.4 on the example: `P_+ P_- = 0`. -/
example : isotypicProjector trivRep swapRep ∘ₗ isotypicProjector signRep swapRep = 0 :=
  isotypicProjector_comp_of_isEmpty_equiv trivRep signRep isEmpty_equiv_triv_sign swapRep

/-- SY-03.3 on the example. -/
example : isotypicProjector signRep swapRep ∘ₗ isotypicProjector signRep swapRep =
    isotypicProjector signRep swapRep :=
  isotypicProjector_comp_self signRep swapRep

/-- SY-03.2 on the example: `P_-` kills the trivial representation. -/
example : isotypicProjector signRep trivRep = 0 := by
  classical
  have : ¬ Nonempty (signRep.Equiv trivRep) := fun ⟨e⟩ => isEmpty_equiv_triv_sign.false e.symm
  rw [isotypicProjector_of_isIrreducible]
  simp [this]

/-- SY-03.6 applies: the order of `S₂` is invertible in `ℂ`. -/
noncomputable example : Invertible (Fintype.card (Equiv.Perm (Fin 2)) : ℂ) :=
  invertibleOfNonzero (by simp)

example [Invertible (Fintype.card (Equiv.Perm (Fin 2)) : ℂ)] :
    isotypicProjector trivRep swapRep = swapRep.averageMap :=
  isotypicProjector_trivial swapRep

/-- The sign representation on `ℂ` is unitary. -/
theorem signRep_unitary (π : Equiv.Perm (Fin 2)) (x y : ℂ) :
    inner ℂ (signRep π x) (signRep π y) = inner ℂ x y := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
    simp [signRep_apply, h]

example : (isotypicProjector signRep signRep).IsSymmetricProjection :=
  isotypicProjector_isSymmetricProjection signRep signRep signRep_unitary

/-- The character projector of the sign representation is nonzero (it acts as the identity). -/
theorem signProjector_nonzero : isotypicProjector signRep signRep (1 : ℂ) ≠ 0 := by
  rw [isotypicProjector_of_isIrreducible]
  simp [show Nonempty (signRep.Equiv signRep) from ⟨.refl signRep⟩]

/-- SY-03.5 hypotheses hold together: for the trivial group, the trivial representation is a
complete set of irreducibles, so `P_triv = 1`. -/
example : ∑ _i : Unit, isotypicProjector (Representation.trivial ℂ Unit ℂ)
    (Representation.trivial ℂ Unit ℂ) = LinearMap.id := by
  refine sum_isotypicProjector (Wι := fun _ => ℂ) (fun _ => Representation.trivial ℂ Unit ℂ)
    (fun _ _ _ => rfl) (fun U _ _ _ τ hτ => ⟨(), ?_⟩) _
  have hU : finrank ℂ U = finrank ℂ ℂ := by
    rw [IsIrreducible.finrank_eq_one_of_isMulCommutative τ, finrank_self]
  let e : U ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq U ℂ hU
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  ext u
  obtain rfl : g = 1 := rfl
  simp only [LinearMap.comp_apply, map_one, one_apply_eq_self]

end Coelestis.Symmetry.Test
