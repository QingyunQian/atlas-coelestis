# AxQMLib (postulates, Nielsen majorization and detuned Rabi), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/Axiomatic-AI/AxQMLib, branch `main`, commit `1bc3602193961227cad4f5fd3ae794fb584c05b6`
  (2026-11-24). Apache-2.0 (`LICENSE`, `NOTICE` copied unchanged).
- Upstream toolchain: `leanprover/lean4:v4.36.0`, Mathlib v4.36.0. Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Initially copied: the import closure of `AxQM.Postulates.API.StateMajorization` and `AxQM.Postulates.API.ProjectiveMeasurement`,
  107 of 1,692 `.lean` files (25 under `AxQM/`, 82 under `ToMathlib/`), built as two libraries `AxQMToMathlib` and `AxQM`
  with upstream's options (`autoImplicit=false`, `maxSynthPendingDepth=3`; the weak style linters are dropped).
  Supplies catalogue entries QM-01 (postulate structures `QSystem`/`State`/measurement/evolution; definitional) and
  QI-16 (Nielsen's theorem, `AxQM.State.LOCCConvertible.majorize` and `AxQM.State.LOCCConvertible_of_majorize`;
  LOCC is modelled as the one-way measurement-plus-unitary form, so this is a partial match).
- Not copied: the CHSH/Tsirelson modules (`AxQM.Postulates.API.CHSH` and its 13 exclusive dependencies, e.g.
  `ToMathlib.Algebra.Star.CHSH`, `AxQM.Concrete.Pauli*`, `AxQM.Postulates.API.Qubit`) because Lean-QIT supplies QI-11
  more cleanly; Holevo (`Problem12_1`, 170-file closure), Uhlmann, docs, scripts.
- Initial build: 107/107 modules, 0 errors. 0 `sorry`, 0 `axiom`, 0 `native_decide` upstream and after the port
  (the word "axiom" appears only in docstrings: "N&C axiom A1"). `#print axioms` of both QI-16 theorems:
  `[propext, Classical.choice, Quot.sound]`.

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `AxQM/Postulates/API/ProjectiveMeasurement.lean` | `IsStarProjection.le_iff_mul_eq_left` now lives in `Mathlib.Algebra.Order.Star.Projection`, which `Mathlib.Analysis.CStarAlgebra.Projection` no longer imports | added `import Mathlib.Algebra.Order.Star.Projection` |

No theorem statement was changed. Deprecation and linter warnings are left.

## Detuned Rabi import (AM-09)

- Added `AxQM.Concrete.DetunedRabiAbsorption`, `ToMathlib.Analysis.Normed.Algebra.ExponentialInvolution`,
  and `ToMathlib.Analysis.Normed.Algebra.MatrixExponential` verbatim from the pinned upstream commit.
  Registered all three modules in the existing Lake libraries.
- `lake build +AxQM.Concrete.DetunedRabiAbsorption` builds the three modules with Lean v4.37.0-rc2.
  The two catalogued theorems, `detunedBlock_absorptionProb` and
  `detunedBlock_exp_apply_zero_zero`, use only `propext`, `Classical.choice` and `Quot.sound`.
