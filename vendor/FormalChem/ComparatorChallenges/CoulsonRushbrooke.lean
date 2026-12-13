import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

/-!
# Coulson–Rushbrooke pairing for alternant (bipartite) Hückel graphs

For a bipartite molecular graph the Hückel adjacency matrix, written in the starred/unstarred
block ordering, has vanishing diagonal blocks. Its characteristic polynomial therefore satisfies
the exact reflection identity `P(-lambda) = (-1)^(p + q) * P(lambda)` in the number `p + q` of
atoms, and every eigenvalue `lambda` is mirrored by `-lambda` (Coulson–Rushbrooke pairing).

The statement is deliberately stated in this reflection form rather than as plain evenness of
`P`: for a bipartite graph with `p + q` odd the polynomial is odd, not even. The three-vertex open
chain (`p = 1`, `q = 2`, unit bond orders) is such an example: its characteristic polynomial is
`X ^ 3 - 2 * X`.
-/

namespace ComparatorChallenges.CoulsonRushbrooke

open Matrix

noncomputable section

/-- Model assumptions of the Hückel alternant-hydrocarbon model: the molecular graph is bipartite
with labelled starred (`Sum.inl`) and unstarred (`Sum.inr`) atoms, on-site Coulomb energies are
set to the zero of energy, resonance integrals are the entries of `B`, and those entries are
nonnegative in the bonding sign convention. -/
structure ModelAssumptions {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) : Prop where
  /-- Bond orders (resonance integrals between starred and unstarred atoms) are nonnegative. -/
  bondOrder_nonneg : ∀ a b, 0 ≤ B a b

/-- Adjacency matrix of an alternant (bipartite) molecular graph: starred atoms form the
`Sum.inl` block and unstarred atoms the `Sum.inr` block, so both diagonal blocks vanish. -/
def adjacency {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Sum (Fin p) (Fin q)) (Sum (Fin p) (Fin q)) ℝ :=
  fun i j => match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl a, Sum.inr b => B a b
    | Sum.inr b, Sum.inl a => B a b
    | Sum.inr _, Sum.inr _ => 0

/-- **Coulson–Rushbrooke pairing theorem.** For an alternant hydrocarbon the Hückel
characteristic polynomial satisfies `P(-lambda) = (-1)^(p + q) * P(lambda)`, and every orbital
energy `lambda` is mirrored by `-lambda`. -/
def AlternantPairing : Prop :=
  ∀ (p q : ℕ) (B : Matrix (Fin p) (Fin q) ℝ), ModelAssumptions B →
    (∀ lam : ℝ,
        (adjacency B).charpoly.eval (-lam) = (-1 : ℝ) ^ (p + q) * (adjacency B).charpoly.eval lam) ∧
      (∀ lam : ℝ,
        (∃ v : Sum (Fin p) (Fin q) → ℝ, v ≠ 0 ∧ adjacency B *ᵥ v = lam • v) ↔
        (∃ w : Sum (Fin p) (Fin q) → ℝ, w ≠ 0 ∧ adjacency B *ᵥ w = (-lam) • w))

/-! ## Non-vacuity witness: ethylene -/

/-- Ethylene in the Hückel model: one starred and one unstarred carbon, unit bond order. -/
def ethylene : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- `Fin 1 ⊕ Fin 1` identified with `Fin 2`, used to read off the two-orbital determinant. -/
def twoOrbitalIndex : Sum (Fin 1) (Fin 1) ≃ Fin 2 where
  toFun i := match i with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun k := if h : (k : ℕ) = 0 then Sum.inl ⟨0, by omega⟩ else Sum.inr ⟨0, by omega⟩
  left_inv := by
    intro i
    cases i with
    | inl a => fin_cases a; simp
    | inr b => fin_cases b; simp
  right_inv := by
    intro k
    fin_cases k <;> simp

/-- The ethylene bond order is admissible. -/
theorem ethylene_modelAssumptions : ModelAssumptions ethylene :=
  ⟨fun a b => by fin_cases a; fin_cases b; simp [ethylene]⟩

/-- The Hückel characteristic polynomial of ethylene is `X ^ 2 - 1`. -/
theorem ethylene_charpoly :
    (adjacency ethylene).charpoly = Polynomial.X ^ 2 - Polynomial.C 1 := by
  have hcard : Fintype.card (Sum (Fin 1) (Fin 1)) = 2 := by simp
  rw [Matrix.charpoly_of_card_eq_two (M := adjacency ethylene) hcard]
  have htrace : (adjacency ethylene).trace = 0 := by
    simp [Matrix.trace, adjacency]
  have hdet : (adjacency ethylene).det = -1 := by
    have h := Matrix.det_submatrix_equiv_self twoOrbitalIndex.symm (adjacency ethylene)
    rw [Matrix.det_fin_two] at h
    simp [adjacency, ethylene, twoOrbitalIndex] at h ⊢
    exact h.symm
  rw [htrace, hdet]
  simp
  ring

/-- The Coulson–Rushbrooke reflection identity holds at ethylene: its characteristic polynomial
is even in the energy (`p + q = 2`), so orbital energies occur in `±` pairs. -/
theorem ethylene_charpoly_paired :
    ∀ lam : ℝ, (adjacency ethylene).charpoly.eval (-lam) =
      (-1 : ℝ) ^ (1 + 1) * (adjacency ethylene).charpoly.eval lam := by
  intro lam
  rw [ethylene_charpoly]
  simp

/-- Bonding orbital of ethylene: the in-phase combination, of orbital energy `+1`. -/
def bondingOrbital : Sum (Fin 1) (Fin 1) → ℝ := fun _ => 1

/-- Antibonding orbital of ethylene: the out-of-phase combination, of orbital energy `-1`. -/
def antibondingOrbital : Sum (Fin 1) (Fin 1) → ℝ := fun i => match i with
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- Both ethylene orbitals are genuine eigenvectors, so the pairing asserted in
`AlternantPairing` is realised by a non-trivial molecule with nonzero orbital energies. -/
theorem ethylene_eigenvectors :
    (∃ v : Sum (Fin 1) (Fin 1) → ℝ, v ≠ 0 ∧ adjacency ethylene *ᵥ v = (1 : ℝ) • v) ∧
      (∃ w : Sum (Fin 1) (Fin 1) → ℝ, w ≠ 0 ∧ adjacency ethylene *ᵥ w = (-1 : ℝ) • w) := by
  refine ⟨⟨bondingOrbital, ?_, ?_⟩, ⟨antibondingOrbital, ?_, ?_⟩⟩
  · intro h
    have h0 := congrFun h (Sum.inl 0)
    simp [bondingOrbital] at h0
  · ext i
    cases i with
    | inl a => fin_cases a; simp [Matrix.mulVec, dotProduct, adjacency, ethylene, bondingOrbital]
    | inr b => fin_cases b; simp [Matrix.mulVec, dotProduct, adjacency, ethylene, bondingOrbital]
  · intro h
    have h0 := congrFun h (Sum.inl 0)
    simp [antibondingOrbital] at h0
  · ext i
    cases i with
    | inl a => fin_cases a; simp [Matrix.mulVec, dotProduct, adjacency, ethylene, antibondingOrbital]
    | inr b => fin_cases b; simp [Matrix.mulVec, dotProduct, adjacency, ethylene, antibondingOrbital]

/-- **Non-vacuity witness.** Ethylene satisfies the model assumptions, its characteristic
polynomial obeys the reflection identity with `p + q = 2`, and its two orbital energies are
realised by explicit eigenvectors. -/
theorem alternantPairing_witness :
    ModelAssumptions ethylene ∧
      (∀ lam : ℝ, (adjacency ethylene).charpoly.eval (-lam) =
        (-1 : ℝ) ^ (1 + 1) * (adjacency ethylene).charpoly.eval lam) ∧
      (∃ v : Sum (Fin 1) (Fin 1) → ℝ, v ≠ 0 ∧ adjacency ethylene *ᵥ v = (1 : ℝ) • v) ∧
      (∃ w : Sum (Fin 1) (Fin 1) → ℝ, w ≠ 0 ∧ adjacency ethylene *ᵥ w = (-1 : ℝ) • w) :=
  ⟨ethylene_modelAssumptions, ethylene_charpoly_paired,
    ethylene_eigenvectors.1, ethylene_eigenvectors.2⟩

end

end ComparatorChallenges.CoulsonRushbrooke
