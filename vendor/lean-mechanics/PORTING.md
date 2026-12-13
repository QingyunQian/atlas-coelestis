# lean-mechanics, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/raphos-com/lean-mechanics, commit `7e41dfe34f43b0095be77a8ab85a2ae9def7adf2`
  (2026-10-17), Lean v4.34.1 / Mathlib v4.34.1 (`d13f23b723b8a846827a245b89c10fc7d3f11612`).
  Apache-2.0 (`LICENSE`; the files have no per-file headers, see upstream `lakefile.toml`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". Modules that
  supply an exact or partial entry: `ClassicalMechanics.LiouvilleFlow` (MD-01), `ClassicalMechanics.DimensionalAnalysis`
  (FD-05), `ClassicalMechanics.Virial` (MD-08), `ClassicalMechanics.NormalModes` and
  `ClassicalMechanics.SmallOscillations` (VR-01), `ContinuumMechanics.Fluids.Viscous` (CE-05).
- Copied: the import closure of those six modules (15 files), and `LICENSE`:
  `ClassicalMechanics/{DimensionalAnalysis,Hamiltonian,LiouvilleFlow,Noether,NormalModes,Particles,SmallOscillations,Vector,Virial}.lean`,
  `ContinuumMechanics/Elastostatics/{Korn,NavierLame,Torsion,Variational}.lean`,
  `ContinuumMechanics/Fluids/{Ideal,Viscous}.lean`.
  Not copied: the other 146 of the 161 library modules, the umbrella files `ClassicalMechanics.lean`,
  `ContinuumMechanics.lean`, `DiscreteMechanics.lean`, `docs/`, `docbuild/`, `papers/`, `scripts/`, `README.md`,
  `CITATION.cff` and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. `autoImplicit = false`, `relaxedAutoImplicit = false`.
- Workspace target `LeanMechanics`: explicit `roots`, the 15 modules above.
- Build result: 15/15 modules built, 0 failures, 0 `declaration uses 'sorry'`, no `axiom` declarations.
  Remaining warnings are deprecations and style linters, left as upstream wrote them.
- Before the scope rule, the whole library (161 modules) was being ported: 22 files were edited and all but
  `DiscreteMechanics.BeamElement` (kernel deterministic timeout at 1,000,000 heartbeats in
  `beamStiffness_mulVec_nodalValues_cubic`) built. That copy is kept outside the vendor tree at
  `batch2/stash/lean-mechanics-full` and is not part of this port.

Mathlib/Lean changes behind the edits:
(A) `Matrix.rank` is now defined as `cRank.toNat`, so unfolding it with `rw [Matrix.rank]` no longer gives
`finrank (range mulVecLin)`. The lemma `Matrix.finrank_range_mulVecLin` is used instead.
(B) After `apply`/`refine` with a higher-order pattern, the unifier unfolds the dot product into its `Finset.sum`
form, so the following `simp only [dotProduct]` makes no progress. A `show` with the intended statement is
inserted first.

## Changes against upstream (2 files)

| File | Cause | Change |
|---|---|---|
| `ClassicalMechanics/DimensionalAnalysis.lean` | (A) | lines 185, 353, 422: `rw [Matrix.rank, …]` → `rw [← Matrix.finrank_range_mulVecLin, …]` |
| `ClassicalMechanics/Virial.lean` | (B) | new line 72: `show Continuous fun t => S.v t i ⬝ᵥ S.v t i + S.x t i ⬝ᵥ S.a t i` before `simp only [dotProduct]` |

Regenerate the diff (upstream checkout at the commit above in `src/lean-mechanics`):

    for f in $(cd vendor/lean-mechanics && find . -name '*.lean'); do
      diff -u src/lean-mechanics/$f vendor/lean-mechanics/$f; done
