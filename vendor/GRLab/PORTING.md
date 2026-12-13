# GRLab (Birkhoff subset), vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/BrandonMYates/grlab, commit `88aa2e75dc1bb7fb06e33c51c2447acb456edd4a`
  (default branch `main`, last push 2026-08-27), Lean v4.32.0 / Mathlib v4.32.0. Apache-2.0 (`LICENSE`).
- Copied: `GRLab/Birkhoff.lean` and the import closure of `GRLab/SSRicci.lean` (`Curvature`, `Pderiv`,
  `StaticSpherical`, `SSRicci`), 5 of the 18 upstream files, and `LICENSE`. Not copied: the other 13 modules
  (Schwarzschild, Reissner–Nordström, de Sitter, Kiselev, Vaidya, FLRW, Flat, Lapse, SSEinstein, Portable,
  the root `GRLab.lean`), `README.md` and the build files. They supply catalogue GR-07 and AC-05, which the
  Lightlike port (batch 3) already supplies on manifolds; no catalogue entry needs the rest.
- Catalogue use: GR-10 (Birkhoff), partial: `GRLab.exists_mass_of_areal_vacuum` proves that in the static,
  areal-radius spherically symmetric chart `−f dt² + f⁻¹ dr² + r² dΩ²` the vacuum equation `R_θθ = 0` forces
  `f = 1 − 2M/r`; `GRLab.ricciFlatAt_ss_iff` proves that this chart is Ricci-flat iff the two brackets
  `f″/2 + f′/r` and `1 − f − r f′` vanish. Staticity and the chart form are assumed, not derived (upstream's
  own scope note in `Birkhoff.lean`).
- Built as workspace library `GRLab` (roots `GRLab.Birkhoff`, `GRLab.SSRicci`) on Lean v4.37.0-rc2 / Mathlib
  `0c200c9b`: 5 modules, exit 0, no `declaration uses sorry`. No `sorry`, `axiom`, `native_decide`,
  `maxHeartbeats` or `implemented_by` was added, and no statement was changed. `#print axioms` on
  `exists_mass_of_areal_vacuum`, `areal_vacuum_of_mass`, `areal_invariant_const`, `ricciFlatAt_ss_iff` and
  `ricci_ss`: `[propext, Classical.choice, Quot.sound]`.

## Changes against upstream (1 file)

The workspace needed the package option `allowNonModules = true` (see `../lean_dft/PORTING.md`); the atlas
root `lakefile.toml` already sets it.

### GRLab @ `88aa2e75` (this directory): 1 file

| File | Cause | Change |
|---|---|---|
| `GRLab/SSRicci.lean` | `pderiv_ssGamma_r` and `pderiv_ssGamma_th` hit the default 200000-heartbeat limit (`whnf` timeout): each tries up to 8 `exact` alternatives on 64 goals, and on rc2 the failing alternatives' default-transparency unification of real-number expressions is much slower (the proof needs about 2× the limit) | wrap each of the 16 alternatives as `(with_reducible exact …)`, so a mismatch fails at reducible transparency; continuation lines joined onto one line. Same lemmas, same order |

## Notes

- The build prints deprecation warnings left as upstream wrote them: `if_false` → `ite_false` (128, in
  `StaticSpherical.lean`), `if_neg` → `ite_eq_right` (3), `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` (1).
- The 16 joined lines in `SSRicci.lean` exceed 100 characters (style linter only).

To regenerate the diff: fetch GRLab at the commit above and run `diff -ru` of the 5 files against this
directory.
