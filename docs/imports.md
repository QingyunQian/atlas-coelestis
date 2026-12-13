# Imported work

This library is pinned to Lean v4.37.0-rc2 / Mathlib 0c200c9b. FormalChem, lean_dft and Physlib
(which lean_dft requires) are on v4.36.0 and have no rc2 release, so they cannot be required directly:
their source is vendored under `vendor/<name>/` with its licence and ported to rc2.

| Library | Status |
|---|---|
| FormalChem | vendored in `vendor/FormalChem/`, ported (6 files changed, see its `PORTING.md`); all 720 files build, no `sorry` |
| lean_dft (+ Physlib) | vendored in `vendor/lean_dft/` (1078 files, 35 changed) and `vendor/physlib/` (Physlib, PhyslibAlpha, QuantumInfo; 1650 files, 15 changed); `lake build` compiles the lean_dft libraries and only the Physlib modules they or `CoelestisImports.lean` (the catalogue's Physlib sources) import, no `sorry` |
| wallpaper-groups | vendored in `vendor/wallpaper-groups/` (1 file changed); 51 of 55 modules build (4 `Prototype/` files are outside the library root, as upstream) |
| stoodfast-lean | vendored in `vendor/stoodfast-lean/` (0 files changed); 162 modules |
| fqchem | vendored in `vendor/fqchem/` (11 files changed; `Complexity/AaronsonAmbainis` and `integrations/` left out, they need packages we do not import); 208 modules |
| Englib | vendored in `vendor/Englib/` (1 file changed); 636 modules. Its one Physlib import is served by `vendor/physlib/` |
| LeanCondensedMatter | vendored in `vendor/LeanCondensedMatter/` (3 files changed); 733 of 738 modules (5 are outside the library root, as upstream) |
| Lean-QECert | vendored in `vendor/Lean-QECert/`: the 9-module closure of the Knill–Laflamme recovery theorem (QI-15), 5 files changed (proof repairs only, see its `PORTING.md`); Mathlib only, no `sorry` |

The table includes the first import batch (2026-12-12) and subsequent imports. Each `PORTING.md` gives the upstream commit,
every change and the build result; none has `sorry`, `axiom` or `native_decide`. lean-ito (8 upstream `sorry`),
QICLean and TNLean are not imported yet.

A census of all Lean work found in the physical sciences, organized by the 55 directions, is in
[`census.md`](census.md) (generated from `census/raw/` by `scripts/build_census.py`). This file covers only
the sources the catalogue already imports.

A proof of ours may be built on an imported result: the catalogue entry is then `proved` and keeps
`from` (QM-02 uses FormalChem's variational principle this way).

A catalogue entry's `from` names where a theory is already formalized. `imported` means the source
covers the theory, `imported-partial` covers part of it, and `imported-statement` means the source
has only a statement with no proof. Before a theorem of ours depends on an imported result, read
that result's hypotheses.

RQ-01 imports the explicit chiral gamma matrices from Physlib and the matrix Clifford relation
and minimum positive dimension from PhyslibAlpha. The signature is `(+, −, −, −)` over complex
matrices, and the lower bound does not assume Hermiticity.

## lean_dft

- Repository: https://github.com/hyllios/lean_dft, Apache-2.0. Pinned commit
  `407549a12ba3e35ee5228f88227db08cdcec80d0` (2026-12-10). It contains no `sorry` (checked by grep).
- Vendored in `vendor/lean_dft/` with the Physlib it pins in `vendor/physlib/` (commit `7d983883`), both
  ported to v4.37.0-rc2: 35 + 15 files changed, each listed in the two `PORTING.md` files.
- Research-level many-body theory and DFT, in three layers (ForMathlib ← QM ← DFT):
  - Fock space, Slater states, 1- and 2-RDMs, natural orbitals, Coleman N-representability,
    Klyachko constraints, Hartree–Fock, Koopmans, Bach–Lieb–Loss–Solovej (no unfilled shells);
  - lattice Hohenberg–Kohn, Kohn–Sham, Lieb duality, Janak, fractional particle number, RDMFT,
    TDDFT, continuum DFT on the line and the torus;
  - Lieb's theorem for the Hubbard model, the Marshall sign rule, HVZ, Kato, angular momentum
    (Clebsch–Gordan, 3j/6j/9j), Schmidt decomposition, Gibbs variational principle.
- `from = ["lean_dft:<Module.Path>"]` names a module or a directory; the checker verifies it under
  `vendor/lean_dft/`.

## AxQMLib

- The Apache-2.0 [detuned two-level block](https://github.com/Axiomatic-AI/AxQMLib/blob/1bc3602193961227cad4f5fd3ae794fb584c05b6/AxQM/Concrete/DetunedRabiAbsorption.lean) and its two helper modules come from the same pinned commit as the AxQMLib postulate and majorization subset. All three files build unchanged with Lean v4.37.0-rc2. See [PORTING.md](../vendor/AxQMLib/PORTING.md).
- AM-09.1 gives the transition probability as one minus the survival probability of a fixed two-level block. AM-09.2 gives the survival amplitude. Both require nonzero generalized Rabi frequency and start from a constant Hamiltonian with real coupling.

## Candidates not yet imported

Every other library found by the census is listed once in [`libraries.md`](libraries.md), with its licence,
pin, directions, priority tier and import plan (generated from `census/libraries.toml`). Several aggregators
(DeepMind formal-papers, LeanPool) contain AI-written "megatheorem" axioms, and some repositories claim very
large results without independent review: audit axioms and statements before depending on any of them.

## FormalChem

- Repository: https://github.com/FormalChem/FormalChem, Apache-2.0.
- Upstream commit `6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d` (2026-12-12), vendored in `vendor/FormalChem/`
  under upstream library names (`ChemPaperLib`, `Papers`, `Conjectures`, `ComparatorChallenges`,
  `GACPersistence`), so `import ChemPaperLib.Kinetics.MassAction` works as upstream.
- `from = ["FormalChem:<id>"]` names an entry of its registry (`vendor/FormalChem/formalization.yaml`,
  which the checker reads by default). Its "proved" entries now build here with no `sorry`; several
  conjecture entries are conditional, so read their hypotheses before depending on them.

All 102 registry entries except `CORE-META-01` (its own metadata) are mapped to catalogued directions;
`python3 scripts/check_catalog.py --formalchem <path>/formalization.yaml` checks this. The areas below
were first outside the theoretical-chemistry directions; they now sit in phases 2 and 4:

| Area | FormalChem entries |
|---|---|
| Electrochemistry | M1-A1, M1-ButlerVolmer, M4-A4, M4-W3-TafelKinetics, Electrochemistry-TafelIdentifiability, CMP-NernstPlanckEquilibrium |
| Surfaces and adsorption | M1-A2, M1-Simplex, M4-W1-LangmuirIsotherm, M4-W3-CompetitiveLangmuir |
| Polymers and soft matter | M3-StepGrowth, M3-FloryHuggins, CMP-FloryHugginsSpinodal, CONJ-SquareLatticeSAW, M4-W1-StokesEinstein, M4-W2-SedimentationEquilibrium |
| Solid state | M3-Crystallography, M3-BandTheory, M4-W2-CrystalPacking |
| Photophysics | M3-Photophysics |
| Biochemistry / metabolic networks | M2-FluxCone, M2-FBA, M4-W3-TwoStateProteinFolding |
| Analytical chemistry | M3-AcidBase, M3-BeerLambert, M3-Chromatography, M4-W1-SolubilityProductPrecipitation, M4-W3-UncertaintyPropagation |
| Chemical engineering | M3-Reactors, M3-Transport, M3-Separations, M4-W1-HeatExchangerLMTD, M4-W3-HagenPoiseuille |
| Environmental, nuclear | M3-AquaticAndPourbaix, M3-AtmosphericAndBoxModels, M3-IsotopeAndStability, M4-W2-RadiocarbonDating, M4-W2-IsotopeMixing |
| Infrastructure / general math | CORE-META-01, CORE-FOUND-01, M2-Farkas, M1-Flow, M1-GAC-Comparator, M4-W2-LogisticGrowth |
