# axiomatic-qft (PCT and spin–statistics subset), vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/P3r0o0/axiomatic-qft-lean, commit `6e248d9ca3e9c1b9fb6336fe1197e5fa68c18c07`
  (default branch `main`, last push 2026-12-04), Lean v4.36.0 / Mathlib v4.36.0. Apache-2.0 (`LICENSE`; no
  `NOTICE` upstream).
- Copied: the import closure of `QFT/Wightman/BHW/SpinStatistics.lean`, 54 of the 201 upstream files
  (`Math.Lorentz`: 20, `Math.SCV`: 23, `QFT.Wightman`: 11), with upstream paths under `src/` moved up one level (so `vendor/axiomatic-qft/QFT/...`), and `LICENSE`.
  Not copied: the other 147 modules (`QFT.OS`, `QFT.FreeField`, `QFT.Scattering`, `QFT.Envelope`, the rest of
  `Math`), the umbrella files `Math.lean` and `QFT.lean`, `README.md`, `CITATION.cff` and the build files.
- Catalogue use (both imported-partial): QF-06 (CPT theorem) ← `QFT.wightman_pct_of_spectrumCondition` (Jost's
  PCT under the spectrum condition; non-vacuity of the hypotheses not checked in the ported closure) and QA-06
  (spin–statistics) ← `QFT.spin_statistics_of_spectrumCondition` (two-point form only; non-vacuity not checked),
  both in `QFT/Wightman/BHW/SpinStatistics.lean`. The `QFT.FreeField` witnesses are deliberately not ported. The
  hypotheses are the Wightman-distribution axioms written as `Prop`s in `QFT/Wightman/Framework/Axioms.lean`
  (`SpectrumCondition`, `PoincareCovariant`, `WeakLocality`, `Positivity`); spin–statistics also assumes a
  nonzero two-point function.
- Built as workspace libraries `AQFTMath` (globs `Math.+`) and `AQFT` (root `QFT.Wightman.BHW.SpinStatistics`)
  with upstream's options `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`, on Lean v4.37.0-rc2 /
  Mathlib `0c200c9b`: 54 modules, exit 0, no `declaration uses sorry`. No `sorry`, `axiom`, `native_decide`,
  `maxHeartbeats` or `implemented_by` was added, and no statement was changed. `#print axioms` on
  `wightman_pct_of_spectrumCondition`, `spin_statistics_of_spectrumCondition` and
  `wrong_statistics_wightman_two_eq_zero`: `[propext, Classical.choice, Quot.sound]`.

## Changes against upstream (2 files)

The workspace needed the package option `allowNonModules = true` (upstream's lakefile sets it too).

### axiomatic-qft @ `6e248d9c` (this directory): 2 files

| File | Cause | Change |
|---|---|---|
| `Math/SCV/Analysis/Basic.lean` | `ContinuousLinearMap.smulRightL` now takes five explicit type arguments `𝕜 𝕜₂ S E F` (was `𝕜 E F`) | `smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)` → `smulRightL ℂ ℂ ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)` (4 sites) |
| `Math/SCV/Analysis/MalgrangeZernerBounds.lean` | same | `smulRightL ℂ ℂ ℂ (1 : …)` → `smulRightL ℂ ℂ ℂ ℂ ℂ (1 : …)`; `smulRightL ℂ (Fin N → ℂ) ℂ` → `smulRightL ℂ ℂ ℂ (Fin N → ℂ) ℂ` |

## Notes

- Upstream module paths start with the generic top-level names `Math.` and `QFT.`. They are kept so that
  imports are unchanged; the Lake library names were changed to `AQFTMath`/`AQFT` to avoid clashes.
- The build prints deprecation and linter warnings left as upstream wrote them (e.g.
  `continuous_subtype_val` → `continuous_subtype_Val`).
- The library's non-vacuity witnesses (free Klein–Gordon/Dirac fields satisfying the hypotheses,
  `QFT.FreeField`) are outside the copied closure and were not built.

To regenerate the diff: fetch axiomatic-qft at the commit above and run `diff -ru` of the 54 files against
upstream `src/`.
