# Lean-QIT (Bell/CHSH/PPT subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/QuAIR/Lean-QIT, branch `main`, commit `8a931d4bda61ba503cfc0728704cfef5dedf2cff`
  (2026-10-22). Apache-2.0 (`LICENSE`; upstream has no NOTICE file).
- Upstream toolchain: `leanprover/lean4:v4.34.0`. Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Copied: the import closure of `QIT.Nonlocality.Tsirelson` and `QIT.Entanglement.PPT`, 24 of 415 `.lean` files
  (`QIT/Core`, `QIT/States`, `QIT/Entanglement`, `QIT/Nonlocality`, `QIT/Util/Matrix*`, `QIT/Classical/Ensemble`,
  `QIT/Init`), built as library `QIT` with upstream's `autoImplicit=false`.
  Supplies catalogue entries QI-04 (CHSH/Bell inequality for local hidden-variable models,
  `QIT.Bell.CHSH.value_le_two_of_isLocal`), QI-11 (Tsirelson bound,
  `QIT.Bell.QuantumRealization.chshValue_le_two_mul_sqrt_two`) and QI-14 partially (Peres criterion, one direction:
  `QIT.isPPT_of_isSeparable`). Not copied: everything else (entropy, channels capacity, docs, CHANGELOG, references).
- Build: 24/24 modules, 0 errors, no source changes needed. 0 `sorry`, 0 `axiom`, 0 `native_decide` upstream and after
  the port. `#print axioms` of the three theorems: `[propext, Classical.choice, Quot.sound]`.

## Changes against upstream (0 files)

| File | Cause | Change |
|---|---|---|

No file was changed. Deprecation and linter warnings are left.
