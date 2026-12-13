import ChemPaperLib.OrganicAndInorganic.CoordinationChemistry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# IC-04 · Angular overlap model, σ-only

**Theory.** In the angular overlap model (AOM) of Schäffer and Jørgensen, each ligand `L`
contributes a signed energy shift to a metal d orbital `i`, proportional to the square of the
angular overlap between that orbital and the ligand's σ orbital. With one σ parameter `e_σ`
shared by all ligands, the energy shift of d orbital `i` is

  `E_i = e_σ · Σ_L F_i(L)²`.

**The model's definition of `F`.** For a ligand on the unit direction `(x, y, z)` from the metal,
the σ overlap factors of the five real d orbitals are the standard angular functions

* `d_z²`    : `(3z² − 1)/2`
* `d_x²−y²` : `(√3/2)(x² − y²)`
* `d_xy`    : `√3 · x y`
* `d_xz`    : `√3 · x z`
* `d_yz`    : `√3 · y z`

These are taken as the definition (`sigmaFactor`); they are not derived here from overlaps of
spherical harmonics.

**Setting.** Finite-dimensional. The identities hold for any real `e_σ`; interpreting the shift as
an energy increase assumes the additional sign condition `e_σ ≥ 0`. A ligand direction is a vector
`v : Fin 3 → ℝ`, with components
`v 0 = x`, `v 1 = y`, `v 2 = z`; the general results assume it is a unit vector
(`x² + y² + z² = 1`). A complex is a finite family of ligand directions `L : ι → Fin 3 → ℝ`
(a ligand may be repeated). The three geometries used:

* octahedral: six ligands `±x̂, ±ŷ, ±ẑ`;
* tetrahedral: four ligands at `(1,1,1)/√3, (1,−1,−1)/√3, (−1,1,−1)/√3, (−1,−1,1)/√3`, the
  cube vertices `(±1,±1,±1)/√3` with an even number of minus signs (the other tetrahedron, with an
  odd number, gives the same energies);
* square planar: four ligands `±x̂, ±ŷ`.

**Results.** (1) Octahedral: `e_g` (`d_z²`, `d_x²−y²`) at `3e_σ`, `t₂g` at `0`, so `Δ_o = 3e_σ`.
(2) Tetrahedral: `e` at `0`, `t₂` at `(4/3)e_σ`, so `Δ_t = (4/3)e_σ = (4/9)Δ_o`.
(3) Sum rule: for a unit direction `Σ_i F_i² = 1`, so the five AOM energies of `N` ligands add up
to `N e_σ` (their barycentre is `N e_σ / 5`). (4) Square planar: `d_x²−y²` at `3e_σ`, `d_z²` at
`e_σ`, the others at `0`. (5) Measured from the barycentre, the octahedral and tetrahedral AOM
energies reproduce FormalChem's crystal-field stabilization energies `cfseO (3e_σ)` and
`cfseT ((4/3)e_σ)` (IC-03).

**Not covered here.** π bonding (`e_π`) and anisotropic ligands; d–s mixing; ligand-field
(Racah) parameters and interelectronic repulsion; the derivation of `F` from spherical-harmonic
overlaps; the radial (distance) dependence of `e_σ`; off-diagonal AOM matrix elements for
low-symmetry geometries (only the diagonal orbital energies are computed, which are the
eigenvalues for the three geometries above).

**Proof sketch.** Each energy is a finite sum over the listed ligands, evaluated with
`√3² = 3` and `(1/√3)² = 1/3`. The sum rule follows by substituting `z² = 1 − x² − y²`; the total
energy then swaps the two finite sums. The CFSE link subtracts the barycentre `N e_σ / 5` and
compares with FormalChem's `cfseO` and `cfseT`.

The statements are in `CoelestisStatements/Inorganic/AngularOverlap.lean` under the same names.
Catalogue id IC-04 (propositions IC-04.1–IC-04.8).
-/

noncomputable section

namespace Coelestis.Inorganic

open ChemPaperLib.OrganicAndInorganic.CoordinationChemistry

/-- The five real d orbitals. -/
inductive DOrbital
  | z2
  | x2y2
  | xy
  | xz
  | yz
  deriving DecidableEq, Fintype

/-- AOM σ overlap factor `F_i(v)` of d orbital `i` with a ligand on direction `v = (x, y, z)`. -/
def sigmaFactor : DOrbital → (Fin 3 → ℝ) → ℝ
  | .z2, v => (3 * v 2 ^ 2 - 1) / 2
  | .x2y2, v => Real.sqrt 3 / 2 * (v 0 ^ 2 - v 1 ^ 2)
  | .xy, v => Real.sqrt 3 * (v 0 * v 1)
  | .xz, v => Real.sqrt 3 * (v 0 * v 2)
  | .yz, v => Real.sqrt 3 * (v 1 * v 2)

/-- σ-only AOM energy of d orbital `i` for ligands on directions `L`: `E_i = e_σ Σ_L F_i(L)²`. -/
def aomEnergy {ι : Type*} [Fintype ι] (eσ : ℝ) (L : ι → Fin 3 → ℝ) (i : DOrbital) : ℝ :=
  eσ * ∑ l, sigmaFactor i (L l) ^ 2

/-- Octahedral ligand directions `+x̂, −x̂, +ŷ, −ŷ, +ẑ, −ẑ`. -/
def octahedral : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- Tetrahedral ligand directions: the cube vertices `(±1, ±1, ±1)/√3` with an even number of
minus signs. -/
def tetrahedral : Fin 4 → Fin 3 → ℝ :=
  fun l => (1 / Real.sqrt 3) • ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] l

/-- Square-planar ligand directions `+x̂, −x̂, +ŷ, −ŷ`. -/
def squarePlanar : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]

private theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem sum_dOrbital (f : DOrbital → ℝ) :
    ∑ i, f i = f .z2 + f .x2y2 + f .xy + f .xz + f .yz := by
  rw [show (Finset.univ : Finset DOrbital) = {.z2, .x2y2, .xy, .xz, .yz} from rfl]
  simp [Finset.sum_insert, add_assoc]

/-- **Sum rule.** For a ligand on any unit direction, the squared σ overlap factors of the five d
orbitals add up to one. -/
theorem sigmaFactor_sum_sq (v : Fin 3 → ℝ) (hUnit : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ∑ i, sigmaFactor i v ^ 2 = 1 := by
  rw [sum_dOrbital]
  simp only [sigmaFactor, mul_pow, div_pow, sqrt3_sq]
  have hz : v 2 ^ 2 = 1 - v 0 ^ 2 - v 1 ^ 2 := by linarith
  rw [hz]; ring

/-- **Total AOM energy (barycentre form).** For `N` ligands on unit directions, the five σ-only
AOM d-orbital energies add up to `N e_σ`. -/
theorem aomEnergy_sum {ι : Type*} [Fintype ι] (eσ : ℝ) (L : ι → Fin 3 → ℝ)
    (hUnit : ∀ l, L l 0 ^ 2 + L l 1 ^ 2 + L l 2 ^ 2 = 1) :
    ∑ i, aomEnergy eσ L i = Fintype.card ι * eσ := by
  simp only [aomEnergy, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [sigmaFactor_sum_sq _ (hUnit _), mul_comm]

/-- **Octahedral AOM energies.** `e_g` (`d_z²`, `d_x²−y²`) at `3e_σ`; `t₂g` (`d_xy`, `d_xz`,
`d_yz`) at `0`. -/
theorem aom_octahedral (eσ : ℝ) :
    aomEnergy eσ octahedral .z2 = 3 * eσ ∧ aomEnergy eσ octahedral .x2y2 = 3 * eσ ∧
      aomEnergy eσ octahedral .xy = 0 ∧ aomEnergy eσ octahedral .xz = 0 ∧
      aomEnergy eσ octahedral .yz = 0 := by
  simp only [aomEnergy, Fin.sum_univ_six, octahedral, sigmaFactor]
  simp [div_pow]
  norm_num [mul_comm]

/-- **Octahedral splitting.** `Δ_o = E(e_g) − E(t₂g) = 3e_σ`. -/
theorem aom_octahedral_splitting (eσ : ℝ) :
    aomEnergy eσ octahedral .z2 - aomEnergy eσ octahedral .xy = 3 * eσ := by
  obtain ⟨hz2, -, hxy, -, -⟩ := aom_octahedral eσ
  rw [hz2, hxy]; ring

/-- **Tetrahedral AOM energies.** `e` (`d_z²`, `d_x²−y²`) at `0`; `t₂` (`d_xy`, `d_xz`, `d_yz`) at
`(4/3)e_σ`. -/
theorem aom_tetrahedral (eσ : ℝ) :
    aomEnergy eσ tetrahedral .z2 = 0 ∧ aomEnergy eσ tetrahedral .x2y2 = 0 ∧
      aomEnergy eσ tetrahedral .xy = 4 / 3 * eσ ∧ aomEnergy eσ tetrahedral .xz = 4 / 3 * eσ ∧
      aomEnergy eσ tetrahedral .yz = 4 / 3 * eσ := by
  have h3 : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, sqrt3_sq]; norm_num
  simp only [aomEnergy, Fin.sum_univ_four, tetrahedral, sigmaFactor]
  simp [h3]
  norm_num [mul_comm]

/-- **Tetrahedral splitting.** `Δ_t = E(t₂) − E(e) = (4/3)e_σ`, and `Δ_t = (4/9)Δ_o` for the same
ligand and metal–ligand distance. -/
theorem aom_tetrahedral_splitting (eσ : ℝ) :
    aomEnergy eσ tetrahedral .xy - aomEnergy eσ tetrahedral .z2 = 4 / 3 * eσ ∧
      aomEnergy eσ tetrahedral .xy - aomEnergy eσ tetrahedral .z2 =
        4 / 9 * (aomEnergy eσ octahedral .z2 - aomEnergy eσ octahedral .xy) := by
  obtain ⟨hz2, -, hxy, -, -⟩ := aom_tetrahedral eσ
  rw [aom_octahedral_splitting, hz2, hxy]
  constructor <;> ring

/-- **Square-planar AOM energies.** `d_x²−y²` at `3e_σ`, `d_z²` at `e_σ`, `d_xy`, `d_xz`, `d_yz`
at `0`. -/
theorem aom_squarePlanar (eσ : ℝ) :
    aomEnergy eσ squarePlanar .x2y2 = 3 * eσ ∧ aomEnergy eσ squarePlanar .z2 = eσ ∧
      aomEnergy eσ squarePlanar .xy = 0 ∧ aomEnergy eσ squarePlanar .xz = 0 ∧
      aomEnergy eσ squarePlanar .yz = 0 := by
  simp only [aomEnergy, Fin.sum_univ_four, squarePlanar, sigmaFactor]
  simp [div_pow]
  norm_num [mul_comm]

/-- **Link to crystal-field stabilization energy.** Measured from the barycentre (the mean of the
five AOM energies), `n_t2g` electrons in `t₂g` and `n_eg` in `e_g` of the octahedral AOM have
FormalChem's octahedral CFSE with `Δ_o = 3e_σ`; likewise `n_t2` in `t₂` and `n_e` in `e` of the
tetrahedral AOM have the tetrahedral CFSE with `Δ_t = (4/3)e_σ`. -/
theorem aom_cfse (eσ : ℝ) (nT2g nEg nT2 nE : ℕ) :
    (nT2g : ℝ) * (aomEnergy eσ octahedral .xy - (∑ i, aomEnergy eσ octahedral i) / 5) +
        (nEg : ℝ) * (aomEnergy eσ octahedral .z2 - (∑ i, aomEnergy eσ octahedral i) / 5) =
      cfseO (3 * eσ) nT2g nEg ∧
    (nT2 : ℝ) * (aomEnergy eσ tetrahedral .xy - (∑ i, aomEnergy eσ tetrahedral i) / 5) +
        (nE : ℝ) * (aomEnergy eσ tetrahedral .z2 - (∑ i, aomEnergy eσ tetrahedral i) / 5) =
      cfseT (4 / 3 * eσ) nT2 nE := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := aom_octahedral eσ
  obtain ⟨t1, t2, t3, t4, t5⟩ := aom_tetrahedral eσ
  rw [sum_dOrbital, sum_dOrbital, o1, o2, o3, o4, o5, t1, t2, t3, t4, t5, cfseO, cfseT]
  constructor <;> ring

end Coelestis.Inorganic
