# lean_dft, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/hyllios/lean_dft, commit `407549a12ba3e35ee5228f88227db08cdcec80d0`
  (2026-12-10), Lean v4.36.0 / Mathlib v4.36.0. Apache-2.0 (`LICENSE`).
- Copied: `ForMathlib/`, `QM/`, `DFT/`, their root files, `LICENSE` and `README.md`. Not copied: `blueprint/`,
  `docs/`, `numerics/`, `tests/`, `scripts/`, `home_page/`, `memory/` and the upstream build files. The upstream
  `checkdecls` dependency (blueprint tooling) is dropped.
- Its dependency Physlib (with QuantumInfo) is vendored in `../physlib/`; see `../physlib/PORTING.md`.
- Built as workspace libraries `ForMathlib`, `QM` and `DFT` (repository `lakefile.toml`), on Lean v4.37.0-rc2 /
  Mathlib `0c200c9b`. The port was first built on its own (`lake build ForMathlib QM DFT`: 20763 jobs, exit 0,
  no `declaration uses sorry`). No `sorry`, `axiom`, `native_decide` or `maxHeartbeats` was added, and no
  module is excluded.

## Changes against upstream (35 files)

The `lakefile.toml` row records the setting the trial workspace needed; in this repository the same
`allowNonModules = true` is set in the root `lakefile.toml`.

### lean_dft @ `407549a1` (this directory): 35 files

| File | Cause | Change |
|---|---|---|
| `lakefile.toml` | Lake rc2 warns on every import of Mathlib (now `requiresModuleSystem`) from a non-`module` file and replays these warnings transitively into each dependent's log; the last full build wrote a 50 GB log and Lake aborted (stack overflow in `Std.Format.pretty` while writing a 134 MB `.trace`) | add package option `allowNonModules = true` |
| `ForMathlib/MeasureTheory/Young.lean` | `MemLp f p μ` is now `inhmgELpNorm f p μ < ∞`, no longer definitionally `eLpNorm f p μ < ∞` | wrap the proof in `(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hr)).2 <\|` |
| `ForMathlib/Algebra/MvPolynomial/DividedDifferenceExpr.lean` | `simp` no longer closes `(f i).denote = (bind₁ _) (X i)` (`bind₁_X_right` not used by default) | add `bind₁_X_right` to the `simp` set in `denote_subst` |
| `ForMathlib/MeasureTheory/Function/WeightedDensity.lean` | `MemLp.norm_rpow_div` takes `q` implicitly plus `p ≠ 0 ∨ q ≠ 0` and `q ≠ ∞` | `hf.norm_rpow_div (1 / 2)` → `hf.norm_rpow_div (q := 1 / 2) (Or.inr (by norm_num)) (by norm_num)` |
| `ForMathlib/Analysis/Sobolev/DenseCore.lean` | `MemLp` no longer definitionally `eLpNorm … < ∞` (see `Young.lean`) | wrap final `exact` in `(memLp_iff_eLpNorm_of_pos (by norm_num)).2` |
| `ForMathlib/Analysis/Fourier/TorusCoordinateTranslation.lean` | `fourier`, `fourier_coe_apply` moved to namespace `AddCircle` (root names are deprecated aliases), so with `open AddCircle` they are ambiguous | `fourier` → `AddCircle.fourier` (2), `fourier_coe_apply` → `AddCircle.fourier_coe_apply` |
| `ForMathlib/Analysis/Sobolev/WeakRn.lean` | `SchwartzMap.memLp` takes `hp : p ≠ 0` | `g.memLp 2` → `g.memLp 2 two_ne_zero` |
| `QM/ManyBody/Torus/Ring/Flux.lean` | `fourier`, `fourierLp`, `coeFn_fourierLp`, `fourierCoeff`, `fourierCoeff_congr_ae`, `fourierCoeff_fourier`, `orthonormal_fourier`, `fourierBasis`, `fourierBasis_repr`, `fourier_apply`, `hasDerivAt_fourier` moved to namespace `AddCircle` (root names are deprecated aliases); with `open AddCircle` every use is ambiguous (also the cause of the heartbeat timeout at line 65) | prefix these names with `AddCircle.` (16 lines) |
| `DFT/Continuum/HEG/KineticResponse.lean` | same move; the file uses the root alias `fourier`, which `simp` lemmas about `AddCircle.fourier` no longer match | `fourier` → `AddCircle.fourier` (4), `fourier_coe_apply` → `AddCircle.fourier_coe_apply`; one `change` line rewrapped |
| `QM/Green/GroundEdge/ResidueRange.lean` | `Matrix.rank` is now `A.cRank.toNat`, so `rank_self_mul_conjTranspose` no longer states a `finrank` of ranges | `exact A.rank_self_mul_conjTranspose` → `exact (Matrix.finrank_range_mulVecLin _).trans (A.rank_self_mul_conjTranspose.trans (Matrix.finrank_range_mulVecLin _).symm)` |
| `DFT/Lattice/KohnSham/ShamSchluter.lean` | `rw [shamSchluterCorrection]` now leaves the body's `let V := …` as a `have`, so `← hsplit` finds no `h + diagonal …` | `rw [shamSchluterCorrection, ← hsplit, …]` → `dsimp only [shamSchluterCorrection]` then `rw [← hsplit, …]` |
| `QM/ManyBody/Klyachko/Criterion.lean` | `simp` no longer rewrites `(bind₁ fun k ↦ X k) (X 0)` (see `DividedDifferenceExpr.lean`) | add `bind₁_X_right` to the `simp` set |
| `QM/Green/OneMode.lean` | `simp` no longer decides `∅ = {0}` for `Finset (Fin 1)` | add `Finset.empty_ne_singleton` to the `simp` set in the `inl.inr` case |
| `QM/ManyBody/Klyachko/ParticleHoleTests.lean` | `simp` no longer rewrites `(bind₁ _) (X i)` (see `DividedDifferenceExpr.lean`) | add `bind₁_X_right` to the `simp` set |
| `QM/ManyBody/Torus/Ring/Thermal.lean` | Fourier names moved to `AddCircle` (see `Flux.lean`), ambiguous under `open AddCircle` | prefix with `AddCircle.` (1 line) |
| `QM/ManyBody/Torus/Ring/OrbitalProducts.lean` | same | prefix with `AddCircle.` (8 lines) |
| `QM/Schrodinger/Kinetic.lean` | `SchwartzMap.coeFn_toLp` takes `hp : p ≠ 0` | `coeFn_toLp g 2 volume` → `coeFn_toLp g two_ne_zero volume` |
| `QM/Green/TwoMode/Spectrum.lean` | `simp` no longer decides `∅ = {0}` for `Finset (Fin 2)` | add `Finset.empty_ne_singleton` to the first `simp` set in `eq_oneState_two_mode` |
| `QM/ManyBody/Klyachko/FlagLimits.lean` | `Matrix.rank` is now `A.cRank.toNat`, not `finrank` of the range | `rw [← Module.finrank_eq_rank]` → `rw [← Module.finrank_eq_rank, Matrix.finrank_range_mulVecLin]` |
| `QM/Schrodinger/CoulombForm.lean` | `MemLp` is now `inhmgELpNorm … < ∞`, so `Lp.eLpNorm_le_of_ae_tendsto` no longer applies directly | insert `rw [MeasureTheory.inhmgELpNorm_eq_eLpNorm one_le_two]` before the `apply` |
| `QM/Schrodinger/Kato/GaugeGradient.lean` | `SchwartzMap.memLp` takes `hp : p ≠ 0` | `memLp 2` → `memLp 2 two_ne_zero` (4 sites) |
| `QM/Schrodinger/HVZ/Form.lean` | same | `g.memLp 2` → `g.memLp 2 two_ne_zero` (2 sites) |
| `QM/Schrodinger/Kato/Gauge.lean` | `SchwartzMap.memLp` takes `hp : p ≠ 0` | `memLp 2` / `memLp (μ := volume) 2` → `… 2 two_ne_zero` (8 sites) |
| `DFT/Continuum/Coulomb/PhysicalPotential.lean` | `SchwartzMap.memLp` takes `hp : p ≠ 0`; `SchwartzMap.toLp` is now `if p = 0 then 0 else (memLp …).toLp`, so `Lp.eNorm_toLp` no longer matches `schwartzIncl` by `rfl`; `MemLp.norm_rpow_div` takes `q` implicitly plus side conditions; `MemLp` is no longer `eLpNorm … < ∞` | line 113: `(Lp.eNorm_toLp ((dB (idx i a) f).memLp 2 volume)).symm` → `((congrArg (‖·‖ₑ) (SchwartzMap.toLp_of_ne_zero (dB (idx i a) f) two_ne_zero (μ := volume))).trans (Lp.eNorm_toLp (….memLp 2 two_ne_zero volume))).symm`; `norm_rpow_div (1 / 2)` → `norm_rpow_div (q := 1 / 2) (Or.inr (by norm_num)) (by norm_num)`; wrap the `hmem` proof in `(memLp_iff_eLpNorm_of_pos (by norm_num)).2` |
| `QM/Schrodinger/HVZ/FormRellich.lean` | `MemLp` is now `inhmgELpNorm … < ∞` | insert `rw [MeasureTheory.memLp_iff, MeasureTheory.inhmgELpNorm_eq_eLpNorm one_le_two]` before the `refine` |
| `DFT/Continuum/Torus/GroundState/OrbitalFourier.lean` | Fourier names moved to `AddCircle` (see `Flux.lean`), ambiguous under `open AddCircle` | prefix with `AddCircle.` (9 lines) |
| `DFT/Continuum/Torus/GroundState/HarrimanOrbitals.lean` | same | prefix with `AddCircle.` (6 lines) |
| `DFT/Continuum/Torus/GroundState/HarrimanFamily.lean` | same | prefix with `AddCircle.` (2 lines) |
| `DFT/Continuum/Torus/GroundState/SpinlessSlater.lean` | same | prefix with `AddCircle.` (2 lines) |
| `DFT/Continuum/Torus/GroundState/FermionicTrial.lean` | same | prefix with `AddCircle.` (1 line) |
| `QM/Schrodinger/HVZ/Ess.lean` | `SchwartzMap.memLp` takes `hp : p ≠ 0` | `(f k).memLp 2` → `(f k).memLp 2 two_ne_zero` |
| `QM/Schrodinger/HVZ/FermionicCore.lean` | `SchwartzMap.injective_toLp` takes `hp : p ≠ 0` | `injective_toLp 2 volume` → `injective_toLp two_ne_zero volume` |
| `QM/Schrodinger/HVZ/FermionicCompact.lean` | same | same |
| `QM/Schrodinger/HVZ/FermionicFiber.lean` | same | same |
| `QM/Finite/States.lean` | `Matrix.toLpLin_toLp` now rewrites directly to `toLp (M *ᵥ v)`, leaving no `toLin' M v` for `Matrix.toLin'_apply` | `rw [Matrix.toLpLin_toLp, Matrix.toLin'_apply, h]` → `rw [Matrix.toLpLin_toLp, h]` |

## Notes

- **The exit-134 abort.** The first full build wrote a 50 GB `build.log` and Lake died at
  `[20031/20763]` with SIGABRT (macOS crash report `lake-2026-12-12-080739.ips`). The cause was a stack
  overflow, not memory or disk: Lean's segfault handler fired on the stack guard page inside
  `Std.Format.pretty`, called from `Lake.BuildMetadata.writeFile`, while Lake serialized a module trace. The
  traces were huge (e.g. `DFT/Lattice/Bridge/Square.trace` at 134 MB) because of the `allowNonModules` issue
  in the first lean_dft row: rc2 Lake replays each import's "module system" warning into every dependent's
  log, multiplied once per import path. The fix is that `lakefile.toml` row. The `.trace` files left by that
  run still held about 48.6 million copies of these warnings, so the warnings were stripped from the
  existing traces (scratch build cache only; outputs and hashes untouched) so that up-to-date modules would
  not replay them.
- The build still prints deprecation warnings (about 200 distinct ones, e.g. `Matrix.toLin'_apply` →
  `Matrix.mulVecLin_apply`, `continuous_subtype_val` → `continuous_subtype_Val`, root `fourier` →
  `AddCircle.fourier` where the file does not open `AddCircle`). They are left as upstream wrote them, and so
  are linter warnings, including long lines produced by the `AddCircle.` prefixes.
- The "Fourier names moved to `AddCircle`" rows only qualify names Mathlib deprecated on 2026-11-03 (root
  alias → `AddCircle.*`). Local definitions with the same names (e.g. `fourierCoeff` in
  `KineticResponse.lean`) are not touched.

To regenerate the diff: clone lean_dft and physlib at the commits above and run `diff -ru` of their trees
against `port_dft/` and `port_physlib/` (excluding `.lake/`).
