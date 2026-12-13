# biocore-lean (core subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/BogdanDidenko/biocore-lean, branch `main`, commit
  `ac0c389c44e28e9354b333cae6011275fa4ae71b` (2026-11-23). Apache-2.0 (`LICENSE`); data notice `NOTICE.md` (ChEBI,
  Rhea, NCBI terms; none of those data files is copied here).
- Upstream toolchain: `leanprover/lean4:v4.36.0` (core Lean only, no Mathlib). Target: Lean `v4.37.0-rc2`.
- Copied: `BioCore/Core.lean` only (178 lines, no imports): formulas, net element/charge amounts, balanced reactions,
  reachability, `BioCore.reach_conserves`, `BioCore.not_reach_of_net_ne`. Supplies FD-03 partially (conservation of
  elements and charge along any sequence of balanced reactions; the law of definite proportions is not stated).
  Not copied: the Rhea/ChEBI reaction library (18,595 reactions), genetic-code and gene records, audits, tools.
- Build: 1/1 module, 0 errors, no change needed. 0 `sorry`, 0 `axiom`, 0 `native_decide`.

## Changes against upstream (0 files)

None.

`#print axioms` of `BioCore.reach_conserves` and `BioCore.not_reach_of_net_ne`: `[propext]`.
