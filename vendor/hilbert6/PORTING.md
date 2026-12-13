# hilbert6 (Stone's theorem and Reeh–Schlieder subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/hilbert6/hilbert6, branch `main`, commit `55a95a5601becacd418cd8d382593e004fbf8a29`
  (2026-12-07). Apache-2.0 (`LICENSE`; upstream has no NOTICE file).
- Upstream toolchain: `leanprover/lean4:v4.36.0`, Mathlib v4.36.0. Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Copied: the import closure of `Hilbert6/Spectral/Stone/Theorem.lean` and of
  `Hilbert6/AQFT/HaagKastler/ReehSchlieder/Additivity.lean`, 74 files: the 21 Stone files under
  `Hilbert6/Spectral/` (spectral theorem, Borel functional calculus, unbounded self-adjoint operators,
  Stone) and 53 more (Haag–Kastler nets and quasilocal algebra under `Hilbert6/AQFT/HaagKastler/`
  including `ReehSchlieder/`, `Hilbert6/AQFT/PositiveEnergy*`, `Hilbert6/GNS/`, `Hilbert6/Spacetime/`,
  `Hilbert6/Geometry/PseudoRiemannian/`, `Hilbert6/Analysis/`, `Hilbert6/Operators/` (4 files) and
  `Hilbert6/Spectral/Stone/Bounded.lean`). Supplies catalogue entries QA-04
  (`Hilbert6.Spectral.Stone.stone`) and QF-10 (`Hilbert6.AQFT.HaagKastler.reeh_schlieder_cyclic_of_vacuum`,
  `reeh_schlieder_separating`). Not copied: the rest of AQFT (CovariantVacuum, Bisognano–Wichmann,
  curved-spacetime nets), Tomita–Takesaki, the rest of GNS, `web/` (Verso pages with 49 `sorry`),
  blueprint, docs.
- Build: 74/74 modules (6827 jobs with Mathlib), 0 errors, 0 `sorry` warnings. 0 `sorry`, 0 `axiom`,
  0 `native_decide`, 0 `implemented_by`, no `maxHeartbeats` option upstream and after the port.
  `#print axioms` on `Hilbert6.Spectral.Stone.stone` and on `reeh_schlieder`, `reeh_schlieder_cyclic`,
  `reeh_schlieder_cyclic_of_vonNeumann`, `reeh_schlieder_cyclic_of_weaklyAdditive`,
  `reeh_schlieder_cyclic_of_vacuum`, `reeh_schlieder_separating` (namespace
  `Hilbert6.AQFT.HaagKastler`): `[propext, Classical.choice, Quot.sound]`.

## Changes against upstream (6 files)

| File | Cause | Change |
|---|---|---|
| `Hilbert6/Spectral/Spectrum.lean` | `spectrum.isCompact` now takes the field explicitly; `spectrum.isOpen_resolventSet` is a deprecated alias of `_root_.isOpen_resolventSet` with the field explicit | `spectrum.isCompact A` → `spectrum.isCompact ℂ A`; `spectrum.isOpen_resolventSet A` → `_root_.isOpen_resolventSet ℂ A` |
| `Hilbert6/Spectral/ContinuousCalculus.lean` | a `C(X, ℝ)` is no longer coerced to `C_c(X, ℝ)` through the local `CompactlySupportedContinuousMapClass` instance | `integral_assocMeasure`: `let g : CompactlySupportedContinuousMap (spectrum ℝ A) ℝ := f` → `… := CompactlySupportedContinuousMap.continuousMapEquiv f` |
| `Hilbert6/Spectral/Unbounded/Integral.lean` | `MemLp f p μ` is now `inhmgELpNorm f p μ < ∞` (`memLp_iff` is that `Iff.rfl`), so a `MemLp` hypothesis is no longer an `eLpNorm` bound | `memLp_iff` → `memLp_iff_eLpNorm_of_ne_zero two_ne_zero` (2 `rw`s); `hφ`, `hψ` → `hφ.eLpNorm_lt_top`, `hψ.eLpNorm_lt_top` (`integralDomain.add_mem'`) |
| `Hilbert6/Spectral/Unbounded/Normal.lean` | `spectralRadius_le_nnNorm` (deprecated alias of `spectralRadius_le_eNorm`) now takes the field explicitly | `spectralRadius_le_nnNorm C` → `spectralRadius_le_nnNorm ℂ C` |
| `Hilbert6/Spectral/Unbounded/Cayley.lean` | same two causes as `Integral.lean` and `Spectrum.lean` (`MemLp` no longer unfolds to an `eLpNorm` bound; `spectrum.isClosed` takes the field explicitly) | line 679 `memLp_iff` → `memLp_iff_eLpNorm_of_ne_zero two_ne_zero`; line 1076 `spectrum.isClosed U` → `spectrum.isClosed ℂ U` |
| `Hilbert6/AQFT/HaagKastler/LocalVonNeumann.lean` | `ContinuousLinearMap.zero_apply` is now a deprecated alias of the generic `_root_.zero_apply` (class `IsZeroApply`), whose function type `F` cannot be inferred from `x : H` in `(zero_apply x).symm` | `eq_zero_of_commute_of_cyclic`, line 113: `(zero_apply x).symm` → `(zero_apply (F := H →L[ℂ] H) x).symm` |

No theorem statement was changed. Deprecation warnings are left.
