import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# SY-03 · Projection operators onto irreducible representations

**Theory (Wigner 1931).** For a finite group `G` acting linearly on a finite-dimensional complex
space `V` and the character `χ` of an irreducible representation `W` of dimension `d_χ`,
`P_χ = (d_χ/|G|) ∑_g conj(χ(g)) ρ(g)` is a `G`-equivariant idempotent, the projectors of
non-isomorphic irreducibles annihilate each other, those of a complete set sum to the identity,
`P_triv` is the group average, `P_χ` is an orthogonal projection when `ρ` is unitary, and its range
is the `χ`-isotypic component. Setting, assumptions and what is not covered: see the statement file
`CoelestisStatements/Symmetry/IsotypicProjector.lean`.

**Proof sketch.**
* `conj χ(g) = χ(g⁻¹)`: average `A(h)ᴴ A(h)` over the group to get a positive-definite `H` with
  `A(g)ᴴ H A(g) = H`; then `A(g⁻¹) = H⁻¹ A(g)ᴴ H` and traces give the claim.
* Equivariance: reindex the sum by conjugation; `χ` is a class function (`char_conj`).
* On an irreducible `τ`, `P_χ` is an intertwiner, hence a scalar `c` (Schur, `ℂ` algebraically
  closed); taking traces and using Mathlib's `char_orthonormal` gives `c = 1` if `τ ≅ W`, else `0`.
* Maschke: a finite-dimensional representation is completely reducible, so a subrepresentation
  containing every irreducible subrepresentation is everything. Two intertwiners agreeing on every
  irreducible subrepresentation therefore agree; this gives idempotency, orthogonality, completeness
  and the range statement from the previous point.
* Unitarity: `ρ(g)† = ρ(g⁻¹)`, and reindexing `g ↦ g⁻¹` with `conj χ(g) = χ(g⁻¹)` shows
  `⟪P x, y⟫ = ⟪x, P y⟫`.
* Convolution identity: `P_χ = 1` on `W` itself; compose with `σ(h⁻¹)` and take traces.

Catalogue: SY-03 (propositions SY-03.1–SY-03.9).
-/
namespace Coelestis.Symmetry

open Module Representation
open scoped Matrix ComplexOrder

universe u v w

variable {G : Type*} [Group G] [Fintype G]

/-- The projection operator `P_χ = (d_χ/|G|) ∑_g conj(χ(g)) ρ(g)` on `V`, where `χ` is the
character of the representation `σ` on `W` and `d_χ = dim W`. -/
noncomputable def isotypicProjector {W : Type v} {V : Type u} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G W) (ρ : Representation ℂ G V) :
    V →ₗ[ℂ] V :=
  ((finrank ℂ W : ℂ) / Fintype.card G) • ∑ g : G, starRingEnd ℂ (σ.character g) • ρ g

/-- The `χ`-isotypic component of `V`: the sum of all subrepresentations of `ρ` isomorphic to
`σ`. -/
def isotypicComponent {W : Type v} {V : Type u} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G W) (ρ : Representation ℂ G V) :
    Submodule ℂ V :=
  ⨆ (S : Subrepresentation ρ) (_ : Nonempty (S.toRepresentation.Equiv σ)), S.toSubmodule

section

variable {W : Type v} {V : Type u} {U : Type w} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- **SY-03.1 (equivariance).** `P_χ` commutes with every symmetry operation:
`P_χ ∘ ρ(h) = ρ(h) ∘ P_χ` for all `h ∈ G`. Only uses that `χ` is a class function, so it holds for
any representation `σ` (not necessarily irreducible). -/
theorem isotypicProjector_comp_rho (σ : Representation ℂ G W) (ρ : Representation ℂ G V) (h : G) :
    isotypicProjector σ ρ ∘ₗ ρ h = ρ h ∘ₗ isotypicProjector σ ρ := by
  ext v
  simp only [isotypicProjector, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ fun g => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv]
  have hc : σ.character (h⁻¹ * g * h) = σ.character g := by
    simpa using σ.char_conj g h⁻¹
  rw [hc, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 3
  group

/-- Conjugate of a character: `conj χ(g) = χ(g⁻¹)` for a finite group. -/
theorem char_inv_eq_star [FiniteDimensional ℂ W] (σ : Representation ℂ G W) (g : G) :
    σ.character g⁻¹ = starRingEnd ℂ (σ.character g) := by
  classical
  let b := Module.finBasis ℂ W
  let A : G → Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ W)) ℂ :=
    fun g => LinearMap.toMatrix b b (σ g)
  have hA : ∀ x y, A (x * y) = A x * A y := fun x y => by
    simp [A, map_mul, LinearMap.toMatrix_mul]
  have hA1 : A 1 = 1 := by simp [A]
  have htr : ∀ x, σ.character x = (A x).trace := fun x => by
    simp [Representation.character, A, LinearMap.trace_eq_matrix_trace ℂ b]
  let H := ∑ h : G, (A h)ᴴ * A h
  have hH : H.PosDef := by
    have : H = (A 1)ᴴ * A 1 + ∑ h ∈ Finset.univ.erase 1, (A h)ᴴ * A h := by
      simp only [H]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [this, hA1, Matrix.conjTranspose_one, Matrix.one_mul]
    exact (Matrix.PosDef.one).add_posSemidef
      (Matrix.posSemidef_sum _ fun h _ => Matrix.posSemidef_conjTranspose_mul_self (A h))
  have hInv : (A g)ᴴ * H * A g = H := by
    simp only [H, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp [hA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hgg : A g * A g⁻¹ = 1 := by rw [← hA, mul_inv_cancel, hA1]
  have key : (A g)ᴴ * H = H * A g⁻¹ := by
    calc (A g)ᴴ * H = (A g)ᴴ * H * (A g * A g⁻¹) := by rw [hgg, Matrix.mul_one]
      _ = ((A g)ᴴ * H * A g) * A g⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H * A g⁻¹ := by rw [hInv]
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [htr, htr, starRingEnd_apply, ← Matrix.trace_conjTranspose]
  have : A g⁻¹ = H⁻¹ * ((A g)ᴴ * H) := by
    rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]

omit [Fintype G] in
/-- The underlying space of an irreducible representation is nonzero. -/
theorem nontrivial_of_isIrreducible (τ : Representation ℂ G U) [τ.IsIrreducible] : Nontrivial U := by
  by_contra hU
  rw [not_nontrivial_iff_subsingleton] at hU
  apply (bot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤)
  ext x
  simp [Subsingleton.elim x 0]

/-- Restriction of `P_χ` to a subrepresentation. -/
theorem isotypicProjector_subrep (σ : Representation ℂ G W) {ρ : Representation ℂ G V}
    (S : Subrepresentation ρ) (v : S.toSubmodule) :
    isotypicProjector σ ρ v = (isotypicProjector σ S.toRepresentation v : V) := by
  simp only [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
    Submodule.coe_sum]
  rfl

/-- `P_χ` commutes with an equivalence of representations. -/
theorem isotypicProjector_equiv (σ : Representation ℂ G W) {ρ : Representation ℂ G V}
    {τ : Representation ℂ G U} (e : ρ.Equiv τ) (v : V) :
    isotypicProjector σ τ (e v) = e (isotypicProjector σ ρ v) := by
  simp only [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  exact (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v).symm

open scoped Classical in
/-- **SY-03.2 (action on irreducibles).** On an irreducible finite-dimensional
representation `τ`, the projector built from the character of the irreducible `σ` is the identity
when `τ ≅ σ` and zero otherwise (Schur's lemma plus character orthogonality). -/
theorem isotypicProjector_of_isIrreducible [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
    (σ : Representation ℂ G W) (τ : Representation ℂ G U) [σ.IsIrreducible] [τ.IsIrreducible] :
    isotypicProjector σ τ = if Nonempty (σ.Equiv τ) then LinearMap.id else 0 := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have := nontrivial_of_isIrreducible τ
  have hdU : (finrank ℂ U : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := U)).ne'
  let f : IntertwiningMap τ τ := (isotypicProjector σ τ).intertwiningMap_of_isIntertwiningMap τ τ
    fun g v => by
      simpa using LinearMap.congr_fun (isotypicProjector_comp_rho σ τ g) v
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := τ)).2 f
  have hP : isotypicProjector σ τ = c • LinearMap.id := by
    ext v
    have := congrArg (fun φ : IntertwiningMap τ τ => φ v) hc
    simpa [f] using this.symm
  have htr : LinearMap.trace ℂ U (isotypicProjector σ τ) =
      finrank ℂ W * (if Nonempty (σ.Equiv τ) then 1 else 0) := by
    have horth := Representation.char_orthonormal τ σ
    simp only [isotypicProjector, map_smul, map_sum, smul_eq_mul]
    simp only [← char_inv_eq_star]
    rw [← horth]
    have : ∑ g : G, σ.character g⁻¹ * LinearMap.trace ℂ U (τ g) =
        ∑ g : G, τ.character g * σ.character g⁻¹ := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_comm]; rfl
    rw [this, Nat.card_eq_fintype_card]
    field_simp
  rw [hP, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
  split_ifs with hE
  · obtain ⟨e⟩ := hE
    have hd : finrank ℂ W = finrank ℂ U := e.toLinearEquiv.finrank_eq
    simp only [show Nonempty (σ.Equiv τ) from ⟨e⟩, ↓reduceIte] at htr
    rw [hd, mul_one] at htr
    have : c = 1 := by
      have := mul_right_cancel₀ hdU (htr.trans (one_mul _).symm)
      exact this
    rw [hP, this, one_smul]
  · simp only [hE, ↓reduceIte] at htr
    rw [mul_zero] at htr
    have : c = 0 := (mul_eq_zero.mp htr).resolve_right hdU
    rw [hP, this, zero_smul]

omit [Fintype G] in
theorem subrep_le_iff {ρ : Representation ℂ G V} {A B : Subrepresentation ρ} :
    A ≤ B ↔ A.toSubmodule ≤ B.toSubmodule := Iff.rfl

omit [Fintype G] in
theorem subrep_eq_bot_iff {ρ : Representation ℂ G V} {A : Subrepresentation ρ} :
    A = ⊥ ↔ A.toSubmodule = ⊥ := by
  rw [← Subrepresentation.toSubmodule_inj]; rfl

omit [Fintype G] in
/-- Every nonzero subrepresentation of a finite-dimensional representation contains a minimal
nonzero one. -/
theorem exists_minimal_le [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} :
    ∀ (n : ℕ) (C : Subrepresentation ρ), finrank ℂ C.toSubmodule = n → C ≠ ⊥ →
      ∃ A ≤ C, A ≠ ⊥ ∧ ∀ B : Subrepresentation ρ, B ≤ A → B = ⊥ ∨ B = A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn hC
    by_cases hmin : ∀ B : Subrepresentation ρ, B ≤ C → B = ⊥ ∨ B = C
    · exact ⟨C, le_rfl, hC, hmin⟩
    · push Not at hmin
      obtain ⟨B, hBC, hB0, hBne⟩ := hmin
      have hlt : B.toSubmodule < C.toSubmodule := by
        refine lt_of_le_of_ne hBC fun h => hBne ?_
        exact Subrepresentation.toSubmodule_injective h
      obtain ⟨A, hAB, hA⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) B rfl hB0
      exact ⟨A, le_trans hAB hBC, hA⟩

omit [Fintype G] in
/-- A minimal nonzero subrepresentation is irreducible. -/
theorem isIrreducible_of_minimal {ρ : Representation ℂ G V} (A : Subrepresentation ρ)
    (hA : A ≠ ⊥) (hmin : ∀ B : Subrepresentation ρ, B ≤ A → B = ⊥ ∨ B = A) :
    A.toRepresentation.IsIrreducible := by
  obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt subrep_eq_bot_iff.mpr hA)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => hx0 ?_⟩
      eq_bot_or_eq_top := fun T => ?_ }
  · have : (⟨x, hxA⟩ : A.toSubmodule) ∈ (⊤ : Subrepresentation A.toRepresentation) := trivial
    rw [← h] at this
    exact congrArg Subtype.val (this : (⟨x, hxA⟩ : A.toSubmodule) ∈ (⊥ : Submodule ℂ _))
  · let B : Subrepresentation ρ :=
      ⟨T.toSubmodule.map A.toSubmodule.subtype, by
        rintro g _ ⟨y, hy, rfl⟩
        exact ⟨A.toRepresentation g y, T.apply_mem_toSubmodule g hy, rfl⟩⟩
    have hBA : B ≤ A := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    rcases hmin B hBA with h | h
    · left
      rw [subrep_eq_bot_iff, Submodule.eq_bot_iff]
      intro y hy
      have : (y : V) ∈ B := ⟨y, hy, rfl⟩
      rw [h] at this
      exact Subtype.ext (this : (y : V) ∈ (⊥ : Submodule ℂ V))
    · right
      rw [← Subrepresentation.toSubmodule_inj]
      change T.toSubmodule = ⊤
      rw [eq_top_iff]
      intro y _
      have : (y : V) ∈ B := by rw [h]; exact y.2
      obtain ⟨z, hz, hzy⟩ := this
      rwa [← Subtype.ext hzy]

/-- In a finite-dimensional representation, a subrepresentation containing every irreducible
subrepresentation is everything (complete reducibility, from Maschke). -/
theorem eq_top_of_forall_irreducible_le [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (K : Subrepresentation ρ)
    (h : ∀ A : Subrepresentation ρ, A.toRepresentation.IsIrreducible → A ≤ K) : K = ⊤ := by
  have : NeZero (Nat.card G : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  by_contra hK
  obtain ⟨C, hC⟩ := exists_isCompl K
  have hC0 : C ≠ ⊥ := by
    rintro rfl
    exact hK (eq_top_of_isCompl_bot hC)
  obtain ⟨A, hAC, hA0, hmin⟩ := exists_minimal_le _ C rfl hC0
  have hAK := h A (isIrreducible_of_minimal A hA0 hmin)
  exact hA0 (le_bot_iff.mp (hC.inf_eq_bot ▸ le_inf hAK hAC))

open scoped Classical in
/-- On an irreducible subrepresentation `S`, `P_χ` acts as the identity if `S ≅ W`, as zero
otherwise. -/
theorem isotypicProjector_apply_of_mem [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] {ρ : Representation ℂ G V}
    (S : Subrepresentation ρ) [S.toRepresentation.IsIrreducible] {v : V} (hv : v ∈ S) :
    isotypicProjector σ ρ v = if Nonempty (σ.Equiv S.toRepresentation) then v else 0 := by
  rw [isotypicProjector_subrep σ S ⟨v, hv⟩, isotypicProjector_of_isIrreducible]
  split_ifs <;> rfl

/-- Two intertwiners that agree on every irreducible subrepresentation are equal. -/
theorem ext_of_irreducible [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (f₁ f₂ : V →ₗ[ℂ] V) (h₁ : ∀ g, f₁ ∘ₗ ρ g = ρ g ∘ₗ f₁) (h₂ : ∀ g, f₂ ∘ₗ ρ g = ρ g ∘ₗ f₂)
    (h : ∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible → ∀ v ∈ S, f₁ v = f₂ v) :
    f₁ = f₂ := by
  let K : Subrepresentation ρ := ⟨LinearMap.ker (f₁ - f₂), fun g v hv => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply] at hv ⊢
    rw [← LinearMap.comp_apply f₁, ← LinearMap.comp_apply f₂, h₁, h₂, LinearMap.comp_apply,
      LinearMap.comp_apply, ← map_sub, hv, map_zero]⟩
  have hK := eq_top_of_forall_irreducible_le K fun A hA v hv => by
    change v ∈ LinearMap.ker (f₁ - f₂)
    simp [h A hA v hv]
  ext v
  have : v ∈ LinearMap.ker (f₁ - f₂) := (hK ▸ trivial : v ∈ K)
  simpa [sub_eq_zero] using this

/-- **SY-03.3 (idempotency).** `P_χ ∘ P_χ = P_χ` on every finite-dimensional
representation `ρ`, for the character `χ` of an irreducible `σ`. -/
theorem isotypicProjector_comp_self [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V) :
    isotypicProjector σ ρ ∘ₗ isotypicProjector σ ρ = isotypicProjector σ ρ := by
  classical
  refine ext_of_irreducible (ρ := ρ) _ _ (fun g => ?_) (isotypicProjector_comp_rho σ ρ) ?_
  · rw [LinearMap.comp_assoc, isotypicProjector_comp_rho, ← LinearMap.comp_assoc,
      isotypicProjector_comp_rho, LinearMap.comp_assoc]
  · intro S hS v hv
    rw [LinearMap.comp_apply, isotypicProjector_apply_of_mem σ S hv]
    split_ifs with hE
    · rw [isotypicProjector_apply_of_mem σ S hv]; simp [hE]
    · simp

/-- **SY-03.4 (mutual orthogonality).** For non-isomorphic irreducibles `σ₁ ≇ σ₂`,
`P_{χ₁} ∘ P_{χ₂} = 0`. -/
theorem isotypicProjector_comp_of_isEmpty_equiv {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    [FiniteDimensional ℂ V] (σ₁ : Representation ℂ G W₁) (σ₂ : Representation ℂ G W₂)
    [σ₁.IsIrreducible] [σ₂.IsIrreducible] (hNE : IsEmpty (σ₁.Equiv σ₂))
    (ρ : Representation ℂ G V) :
    isotypicProjector σ₁ ρ ∘ₗ isotypicProjector σ₂ ρ = 0 := by
  classical
  refine ext_of_irreducible (ρ := ρ) _ _ (fun g => ?_) (fun g => by simp) ?_
  · rw [LinearMap.comp_assoc, isotypicProjector_comp_rho, ← LinearMap.comp_assoc,
      isotypicProjector_comp_rho, LinearMap.comp_assoc]
  · intro S hS v hv
    rw [LinearMap.comp_apply, isotypicProjector_apply_of_mem σ₂ S hv]
    split_ifs with hE₂
    · rw [isotypicProjector_apply_of_mem σ₁ S hv]
      split_ifs with hE₁
      · obtain ⟨e₁⟩ := hE₁
        obtain ⟨e₂⟩ := hE₂
        exact (hNE.false (e₁.trans e₂.symm)).elim
      · rfl
    · simp

/-- **SY-03.5 (completeness / resolution of the identity).** Let `σ i` (`i ∈ ι`, finite) be
pairwise non-isomorphic irreducible finite-dimensional representations forming a complete set: every
irreducible finite-dimensional representation (on a space in the universe of `V`) is isomorphic to
some `σ i`. Then `∑ i, P_{χ_i} = 1` on every finite-dimensional representation `V`. -/
theorem sum_isotypicProjector [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (ρ : Representation ℂ G V) :
    ∑ i, isotypicProjector (σ i) ρ = LinearMap.id := by
  classical
  refine ext_of_irreducible (ρ := ρ) _ _ (fun g => ?_) (fun g => by simp) ?_
  · ext v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact LinearMap.congr_fun (isotypicProjector_comp_rho (σ i) ρ g) v
  · intro S hS v hv
    obtain ⟨j, ⟨e⟩⟩ := hComplete S.toSubmodule S.toRepresentation hS
    have hiff : ∀ i, Nonempty ((σ i).Equiv S.toRepresentation) ↔ i = j := fun i =>
      ⟨fun ⟨e'⟩ => hDistinct i j ⟨e'.trans e⟩, fun h => h ▸ ⟨e.symm⟩⟩
    rw [LinearMap.sum_apply]
    simp only [isotypicProjector_apply_of_mem _ S hv, hiff, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, LinearMap.id_apply]

/-- **SY-03.6 (trivial representation).** For the one-dimensional trivial representation,
`P_triv = (1/|G|) ∑_g ρ(g)` is Mathlib's group-average map `Representation.averageMap`, the
projection onto the `G`-invariant vectors. -/
theorem isotypicProjector_trivial [Invertible (Fintype.card G : ℂ)] (ρ : Representation ℂ G V) :
    isotypicProjector (Representation.trivial ℂ G ℂ) ρ = ρ.averageMap := by
  have h1 : ∀ g, Representation.trivial ℂ G ℂ g = 1 := fun g =>
    LinearMap.ext fun v => Representation.trivial_apply (k := ℂ) (V := ℂ) g v
  ext v
  simp [isotypicProjector, Representation.averageMap, GroupAlgebra.average,
    Representation.character, LinearMap.sum_apply, h1]

/-- **SY-03.7 (orthogonal projection).** If `ρ` is unitary for the inner product of `E`
(`⟪ρ g x, ρ g y⟫ = ⟪x, y⟫`), then `P_χ` is a symmetric idempotent, i.e. an orthogonal projection. -/
theorem isotypicProjector_isSymmetricProjection {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G E)
    (hUnitary : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    (isotypicProjector σ ρ).IsSymmetricProjection := by
  refine ⟨isotypicProjector_comp_self σ ρ, fun x y => ?_⟩
  have hc : starRingEnd ℂ ((finrank ℂ W : ℂ) / Fintype.card G) =
      (finrank ℂ W : ℂ) / Fintype.card G := by simp
  simp only [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, hc, Complex.conj_conj]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  have h1 : inner ℂ (ρ g x) y = inner ℂ x (ρ g⁻¹ y) := by
    rw [← hUnitary g x (ρ g⁻¹ y), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  simp only [Equiv.inv_apply, h1, char_inv_eq_star, Complex.conj_conj]

/-- **SY-03.8 (range = isotypic component).** The range of `P_χ` is the `χ`-isotypic
component of `V`: the sum of all subrepresentations of `V` isomorphic to `σ`. -/
theorem range_isotypicProjector [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V) :
    LinearMap.range (isotypicProjector σ ρ) = isotypicComponent σ ρ := by
  classical
  have hσσ : isotypicProjector σ σ = LinearMap.id := by
    rw [isotypicProjector_of_isIrreducible]; simp [show Nonempty (σ.Equiv σ) from ⟨.refl σ⟩]
  have hmem : ∀ (S : Subrepresentation ρ), Nonempty (S.toRepresentation.Equiv σ) →
      S.toSubmodule ≤ isotypicComponent σ ρ := fun S hS =>
    le_iSup₂ (f := fun (S : Subrepresentation ρ) (_ : Nonempty (S.toRepresentation.Equiv σ)) =>
      S.toSubmodule) S hS
  apply le_antisymm
  · have hstab : ∀ g, isotypicComponent σ ρ ≤ (isotypicComponent σ ρ).comap (ρ g) := fun g =>
      iSup₂_le fun S hS v hv => hmem S hS (S.apply_mem_toSubmodule g hv)
    let K : Subrepresentation ρ := ⟨(isotypicComponent σ ρ).comap (isotypicProjector σ ρ),
      fun g v hv => by
        simp only [Submodule.mem_comap] at hv ⊢
        rw [← LinearMap.comp_apply, isotypicProjector_comp_rho, LinearMap.comp_apply]
        exact hstab g hv⟩
    have hK := eq_top_of_forall_irreducible_le K fun A hA v hv => by
      change isotypicProjector σ ρ v ∈ isotypicComponent σ ρ
      rw [isotypicProjector_apply_of_mem σ A hv]
      split_ifs with hE
      · obtain ⟨e⟩ := hE
        exact hmem A ⟨e.symm⟩ hv
      · exact zero_mem _
    rintro _ ⟨v, rfl⟩
    exact (hK ▸ trivial : v ∈ K)
  · refine iSup₂_le fun S ⟨e⟩ v hv => ⟨v, ?_⟩
    rw [isotypicProjector_subrep σ S ⟨v, hv⟩]
    have := isotypicProjector_equiv σ e.symm (e ⟨v, hv⟩)
    rw [hσσ, LinearMap.id_apply, Representation.Equiv.symm_apply_apply] at this
    rw [this]

/-- **SY-03.9 (convolution identity).** For the character `χ` of an irreducible `σ` of
dimension `d_χ`: `∑_g conj χ(g) · conj χ(g⁻¹ h) = (|G| / d_χ) · conj χ(h)`. -/
theorem sum_star_char_mul_star_char [FiniteDimensional ℂ W] (σ : Representation ℂ G W)
    [σ.IsIrreducible] (h : G) :
    ∑ g : G, starRingEnd ℂ (σ.character g) * starRingEnd ℂ (σ.character (g⁻¹ * h)) =
      (Fintype.card G / finrank ℂ W : ℂ) * starRingEnd ℂ (σ.character h) := by
  classical
  have := nontrivial_of_isIrreducible σ
  have hd : (finrank ℂ W : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := W)).ne'
  have hG : (Fintype.card G : ℂ) ≠ 0 := by simp
  have hσσ : isotypicProjector σ σ = LinearMap.id := by
    rw [isotypicProjector_of_isIrreducible]; simp [show Nonempty (σ.Equiv σ) from ⟨.refl σ⟩]
  have htr := congrArg (fun T => LinearMap.trace ℂ W (T * σ h⁻¹)) hσσ
  simp only [isotypicProjector, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, ← map_mul,
    map_sum, map_smul, smul_eq_mul] at htr
  have hterm : ∀ g, starRingEnd ℂ (σ.character (g⁻¹ * h)) = LinearMap.trace ℂ W (σ (g * h⁻¹)) := by
    intro g
    rw [← char_inv_eq_star, mul_inv_rev, inv_inv, σ.char_mul_comm]; rfl
  simp only [hterm]
  rw [← char_inv_eq_star]
  rw [← Finset.mul_sum] at htr
  have h2 : LinearMap.trace ℂ W (LinearMap.id * σ h⁻¹) = σ.character h⁻¹ := by
    change LinearMap.trace ℂ W (1 * σ h⁻¹) = _
    rw [one_mul]; rfl
  rw [h2] at htr
  rw [← htr]
  field_simp

end

end Coelestis.Symmetry
