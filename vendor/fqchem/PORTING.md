# fqchem, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/the-matter-lab/fqchem, commit `fb138c2ac50ad538f02fb5150f73e5e2bf7adf75`
  (2026-11-26), Lean v4.36.0-rc2 / Mathlib v4.36.0-rc2 (9d581dff). Apache-2.0 (`LICENSE`).
- Copied: `FQChem/`, `FQChem.lean`, `LICENSE` (208 .lean files after the removal below).
  Not copied: `integrations/` (ForShor and AaronsonAmbainis bridges, which need two extra upstream packages),
  `test/`, `scripts/`, `docs/` and build files. Dropping the AaronsonAmbainis bridge was approved by the user (2026-12-12).
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. All 208 files build with no `sorry` and no `axiom`.
- Built as workspace library `FQChem` (`lakefile.toml`), with globs for `FQChem`, `Complexity`, `StatePrep`,
  `Dynamics`, `Properties`, `Multiscale` and `Unproven`. `FQChem.Unproven.*` only defines open conjectures as `Prop`s
  (no `sorry`), but `Properties.AtomicTrialStates` and `StatePrep.PerturbationTheory.IndependentOrbitals` import it,
  so leaving that glob out breaks those two modules (it did once, 2026-12-12).

## Changes against upstream (11 files)

| File | Cause | Change |
|---|---|---|
| `FQChem/Complexity/AaronsonAmbainis.lean` | imports `AaronsonAmbainisPort.Main` from an external package not approved for download | file removed |
| `FQChem/Complexity.lean` | aggregator imported the removed file | deleted `public import FQChem.Complexity.AaronsonAmbainis` |
| `FQChem/Complexity/FactoringReduction.lean` | `Nat.strong_induction_on`'s case is now named `ind` | `\| h r ih =>` → `\| ind r ih =>` |
| `FQChem/Complexity/FactoringRecursion.lean` | same | same (2 sites) |
| `FQChem/Complexity/FactoringBitCost.lean` | unfolding the equation lemmas now leaves `have` bindings in the goal, so `rw`/`split` miss the pattern | inserted `dsimp only` after `rw [exactPower, ih …]` and after `rw [rootBits, pow_succ]` |
| `FQChem/Complexity/FixedBasisSelfEnergy.lean` | `Polynomial.continuous` (`fun_prop`) no longer reached through the existing imports | added `import Mathlib.Topology.Algebra.Polynomial` |
| `FQChem/StatePrep/ImaginaryTimeProjection/FerromagneticReadout.lean` | `Finset.sum_powerset_insert` no longer reached through the existing imports | added `import Mathlib.Algebra.BigOperators.Group.Finset.Powerset` |
| `FQChem/StatePrep/CircuitPreparation/ControlledRotations.lean` | `simp only [Circuit.state]` no longer unfolds `(layer prior gate).state (i, b)` | replaced by `change (preparePair _ _).apply (prior.state i) 0 b = _` before the `simpa` (2 sites) |
| `FQChem/StatePrep/VariationalOptimization/TensorNetworks/MatrixProductStates.lean` | `Matrix.rank` is now `A.cRank.toNat`, so unfolding it no longer gives `finrank (range mulVecLin)` | `simpa only [Matrix.rank, …]` → `simpa only [← Matrix.finrank_range_mulVecLin, …]` |
| `FQChem/StatePrep/VariationalOptimization/TensorNetworks/MinimalBonds.lean` | same | `change M.rank + _ = _ at h` → `rw [Matrix.finrank_range_mulVecLin] at h` |
| `FQChem/StatePrep/VariationalOptimization/TensorNetworks/SchmidtSimulation.lean` | same | `exact d` → `exact (Matrix.finrank_range_mulVecLin M).symm.trans d` |

The build still prints 29 deprecation warnings (e.g. `Module.End.mul_apply`); they are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
