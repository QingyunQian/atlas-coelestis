# BosonicLean, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/etjoa002/BosonicLean, commit `fa21a51cf5dc66d1385979a9411e7ebdcb9be242`
  (2026-11-09), Lean v4.36.0-rc1 / Mathlib v4.36.0-rc1 (625d8914). Apache-2.0 (`LICENSE`, `NOTICE`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". The only
  catalogue entry with an exact or partial match is VR-03 (partial: the CCR ladder algebra
  `[a_i, a_j†] = δ_ij`, `[a_i, a_j] = [a_i†, a_j†] = 0` on the formal Fock space, without the oscillator
  spectrum). `verify/Solution.lean` states it as `ccr_ladder` and proves it from the library lemmas
  `lie_annihilate_create`, `lie_annihilate_annihilate` and `lie_create_create` in `BosonicLean/Fock/Ladder.lean`.
  The port therefore contains the import closure of `BosonicLean.Fock.Ladder`, not `verify/` (`Solution.lean`
  imports the whole umbrella; `Challenge.lean` has 115 `sorry` by design).
- Copied: `BosonicLean/Fock/Formal.lean`, `BosonicLean/Fock/Ladder.lean`, `LICENSE`, `NOTICE`.
  Not copied: the other 73 library modules, the umbrella `BosonicLean.lean`, `verify/`, `docs/`, `tools/`,
  `CITATION.cff`, `CONTRIBUTING.md`, `CONVENTIONS.md`, `README.md` and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b, with upstream's `relaxedAutoImplicit = false` and
  `maxSynthPendingDepth = 3`.
- Workspace target `BosonicLean`: explicit `roots`, `BosonicLean.Fock.Formal` and `BosonicLean.Fock.Ladder`.
- Build result: 2/2 modules built, 0 failures, 0 `declaration uses 'sorry'`, no `axiom` declarations.
- Before the scope rule, the umbrella closure was ported (63 of 73 modules built, 8 files edited, one of them with
  a raised heartbeat limit). That copy is kept outside the vendor tree at `batch2/stash/BosonicLean-full` and is
  not part of this port.

## Changes against upstream (0 files)

| File | Cause | Change |
|---|---|---|
| (none) | | Both files build unchanged on rc2. |

Regenerate the diff (upstream checkout at the commit above in `src/BosonicLean`):

    for f in BosonicLean/Fock/Formal.lean BosonicLean/Fock/Ladder.lean; do
      diff -u src/BosonicLean/$f vendor/BosonicLean/$f; done
