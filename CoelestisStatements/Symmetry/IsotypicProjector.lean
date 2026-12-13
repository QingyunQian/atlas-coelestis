import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# SY-03 · Projection operators onto irreducible representations (statement)

**Theory (Wigner 1931).** Let a finite symmetry group `G` act linearly on a finite-dimensional
complex vector space `V` (for instance a space of molecular orbitals or vibrational coordinates),
`ρ(g)` the operator of the symmetry element `g`. For an irreducible representation `W` of `G` with
character `χ` and dimension `d_χ`, the *projection operator*

  `P_χ = (d_χ / |G|) ∑_{g ∈ G} conj(χ(g)) ρ(g)`

extracts from any vector its component of symmetry species `χ`: it commutes with the symmetry
operations, is idempotent, different species are mutually orthogonal, the projectors of a complete
set of irreducibles add up to the identity, and the range of `P_χ` is the `χ`-isotypic component
(all copies of `W` inside `V`). For a unitary `ρ` it is an orthogonal projection. This is the
"projection-operator method" used to build symmetry-adapted linear combinations (SALCs).

**Setting and assumptions.**
* `G` is a finite group (`[Group G] [Fintype G]`); scalars are complex numbers.
* A representation is Mathlib's `Representation ℂ G V` (a monoid hom `G →* (V →ₗ[ℂ] V)`); the
  character is `Representation.character` (`χ(g) = tr ρ(g)`); irreducibility is
  `Representation.IsIrreducible` (no proper nonzero subrepresentation); an isomorphism of
  representations is `Representation.Equiv`.
* `W` is finite-dimensional and irreducible wherever the theory needs it. `V` is finite-dimensional
  in SY-03.3–SY-03.5, SY-03.7 and SY-03.8 (complete reducibility is used there); SY-03.1 and
  SY-03.6 need neither assumption.
* Unitarity is assumed only in SY-03.7: `V` carries a complex inner product with
  `⟪ρ g x, ρ g y⟫ = ⟪x, y⟫`. No other result assumes an inner product.
* The isotypic component is defined as the sum (`⨆`) of all subrepresentations of `V` isomorphic
  to `W`.
* Completeness (SY-03.5) is stated for a finite family of pairwise non-isomorphic irreducibles such
  that every irreducible finite-dimensional representation on a space in the universe of `V` is
  isomorphic to one of them.

**Reused definitions.** Mathlib: `Representation`, `Representation.character`,
`Representation.IsIrreducible`, `Subrepresentation`, `Representation.Equiv`,
`Representation.averageMap`, `Representation.char_orthonormal` (character orthogonality, entry
SY-02 in Mathlib's form), Schur's lemma for `IntertwiningMap`, Maschke's theorem
(`IsSemisimpleRepresentation`), `LinearMap.IsSymmetricProjection`.

**Not covered here.** Infinite or compact continuous groups (e.g. `SO(3)`), real representations,
the finer projection operators `P^{(χ)}_{ij}` built from matrix elements (which pick out a single
row of a multidimensional irreducible), an explicit list of irreducibles of a given point group, and
the existence of a complete set of irreducibles (assumed as a hypothesis in SY-03.5). Symmetry
block-diagonalization of a Hamiltonian is SY-04.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Symmetry/IsotypicProjector.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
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
  sorry

open scoped Classical in
/-- **SY-03.2 (action on irreducibles).** On an irreducible finite-dimensional
representation `τ`, the projector built from the character of the irreducible `σ` is the identity
when `τ ≅ σ` and zero otherwise (Schur's lemma plus character orthogonality). -/
theorem isotypicProjector_of_isIrreducible [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
    (σ : Representation ℂ G W) (τ : Representation ℂ G U) [σ.IsIrreducible] [τ.IsIrreducible] :
    isotypicProjector σ τ = if Nonempty (σ.Equiv τ) then LinearMap.id else 0 := by
  sorry

/-- **SY-03.3 (idempotency).** `P_χ ∘ P_χ = P_χ` on every finite-dimensional
representation `ρ`, for the character `χ` of an irreducible `σ`. -/
theorem isotypicProjector_comp_self [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V) :
    isotypicProjector σ ρ ∘ₗ isotypicProjector σ ρ = isotypicProjector σ ρ := by
  sorry

/-- **SY-03.4 (mutual orthogonality).** For non-isomorphic irreducibles `σ₁ ≇ σ₂`,
`P_{χ₁} ∘ P_{χ₂} = 0`. -/
theorem isotypicProjector_comp_of_isEmpty_equiv {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    [FiniteDimensional ℂ V] (σ₁ : Representation ℂ G W₁) (σ₂ : Representation ℂ G W₂)
    [σ₁.IsIrreducible] [σ₂.IsIrreducible] (hNE : IsEmpty (σ₁.Equiv σ₂))
    (ρ : Representation ℂ G V) :
    isotypicProjector σ₁ ρ ∘ₗ isotypicProjector σ₂ ρ = 0 := by
  sorry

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
  sorry

/-- **SY-03.6 (trivial representation).** For the one-dimensional trivial representation,
`P_triv = (1/|G|) ∑_g ρ(g)` is Mathlib's group-average map `Representation.averageMap`, the
projection onto the `G`-invariant vectors. -/
theorem isotypicProjector_trivial [Invertible (Fintype.card G : ℂ)] (ρ : Representation ℂ G V) :
    isotypicProjector (Representation.trivial ℂ G ℂ) ρ = ρ.averageMap := by
  sorry

/-- **SY-03.7 (orthogonal projection).** If `ρ` is unitary for the inner product of `E`
(`⟪ρ g x, ρ g y⟫ = ⟪x, y⟫`), then `P_χ` is a symmetric idempotent, i.e. an orthogonal projection. -/
theorem isotypicProjector_isSymmetricProjection {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G E)
    (hUnitary : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    (isotypicProjector σ ρ).IsSymmetricProjection := by
  sorry

/-- **SY-03.8 (range = isotypic component).** The range of `P_χ` is the `χ`-isotypic
component of `V`: the sum of all subrepresentations of `V` isomorphic to `σ`. -/
theorem range_isotypicProjector [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V) :
    LinearMap.range (isotypicProjector σ ρ) = isotypicComponent σ ρ := by
  sorry

/-- **SY-03.9 (convolution identity).** For the character `χ` of an irreducible `σ` of
dimension `d_χ`: `∑_g conj χ(g) · conj χ(g⁻¹ h) = (|G| / d_χ) · conj χ(h)`. -/
theorem sum_star_char_mul_star_char [FiniteDimensional ℂ W] (σ : Representation ℂ G W)
    [σ.IsIrreducible] (h : G) :
    ∑ g : G, starRingEnd ℂ (σ.character g) * starRingEnd ℂ (σ.character (g⁻¹ * h)) =
      (Fintype.card G / finrank ℂ W : ℂ) * starRingEnd ℂ (σ.character h) := by
  sorry

end

end Coelestis.Symmetry
