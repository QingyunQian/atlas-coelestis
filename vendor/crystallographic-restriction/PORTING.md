# crystallographic-restriction, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/JD-Jones-ASES/crystallographic-restriction-lean, commit
  `fc03fa9a8f942031e0c3c59539705c18af5f4409` (2026-10-12), Lean v4.35.0-rc2 / Mathlib v4.35.0-rc2 (065356127b).
  MIT (`LICENSE`, plus `LICENSES/PalomarSubmission-MIT.txt`).
- Copied: `Crystallographic/` (14 files), `Crystallographic.lean`, `Solution.lean` (does not import `Challenge.lean`),
  `LICENSE`, `LICENSES/`.
  Not copied: `Challenge.lean` (comparator statement file, 56 `sorry` by design), `Test/` and `Test.lean`
  (`run_cmd` axiom audit), `scripts/` (includes `core_notation_audit.lean` with `debug.skipKernelTC`), docs
  (`README.md`, `PROOF.md`, `VERIFICATION.md`, `DISCLOSURE.md`), `comparator.json`, `formalization.yaml` and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. Workspace target `CrystallographicRestriction`
  (roots `Crystallographic`, `Solution`).
- Build result: 16/16 modules built, 0 failures, 0 `declaration uses 'sorry'`, 0 warnings, no `axiom` declarations.
  Full build about 48 min under `nice -n 10` on a shared machine; `Crystallographic.Tables` (2043 s) and
  `Crystallographic.DetNegOne` (1772 s) dominate (kernel `decide`).

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `Crystallographic/Extensions.lean` | the case of `Nat.strong_induction_on` is now named `ind` (was `h`): `Invalid alternative name 'h': Expected 'ind'` | `\| h n ih =>` → `\| ind n ih =>` (line 41) |

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
