# LeanCondensedMatter, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/naoki-cpp/LeanCondensedMatter, commit `9d7183be68f5fed8e0ceeffa65358ca00e460358`
  (2026-12-11), Lean v4.36.0 / Mathlib v4.36.0 (fc4f59e5). Apache-2.0 (`LICENSE`).
- Copied: `LeanCondensedMatter/`, `LeanCondensedMatter.lean`, `LICENSE` (738 .lean files).
  Not copied: `scripts/` (contain IO code), `docs/`, `docs-site/`, project notes and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (library option `maxSynthPendingDepth = 3` kept from upstream).
  `lake build LeanCondensedMatter` succeeds: 733 modules, no `sorry`, no `axiom`. Five files are not imported by the
  library root, so neither upstream's build nor ours compiles them: `QuantumMechanics/SingleParticle/Continuum/Continuity/Schwartz{,Spin}Current1D`,
  `QuantumMechanics/SingleParticle/Continuum/SchwartzTwoLevelSchrodinger1D`, `SecondQuantization/Bosonic/Algebra/ParticleNumberCharge`,
  `Transport/Analysis`. They are not used.

## Changes against upstream (3 files)

| File | Cause | Change |
|---|---|---|
| `LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/L2/Probability1D.lean` | `SchwartzMap.coeFn_toLp` now takes `p` implicitly plus `hp : p ≠ 0` | `coeFn_toLp ψ 2 volume` → `coeFn_toLp ψ (p := 2) two_ne_zero volume` |
| `LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/Hamiltonian/LaplacianSelfAdjoint1D.lean` | same | same |
| `LeanCondensedMatter/SecondQuantization/Fermionic/CompletedSpace/Generator.lean` | `ContinuousLinearMap.bilinearRestrictScalars` now takes both restricted fields explicitly | `bilinearRestrictScalars ℝ` → `bilinearRestrictScalars ℝ ℝ` |

The build still prints 26 deprecation warnings; they are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
