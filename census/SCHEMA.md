# Census format

`census/raw/<area>.json` holds one survey area each (`chemistry`, `quantum`, `classical`, and
`materials_sweep` for materials plus a cross-cutting sweep). `scripts/build_census.py` merges them into `census/sources.json` and
`docs/census.md`; never edit those two by hand.

Each raw file:

```json
{
  "area": "...", "searched": "date, queries and sources used",
  "entries": [{
    "name": "repo or project", "url": "https://...",
    "kind": "library | paper-artifact | benchmark | mathlib-area | lean3",
    "license": "Apache-2.0 | MIT | none | unknown", "lean_version": "from lean-toolchain or unknown",
    "last_push": "YYYY-MM-DD or unknown", "size": "files / lines or unknown", "sorry": "0 | N | unchecked",
    "directions": [{"n": 43, "items": ["Bloch theorem (proved)", "..."]}],
    "paper": "verified DOI or arXiv id, or null",
    "evidence": ["URLs or paths actually read"],
    "notes": "importability, caveats, README claims vs source"
  }],
  "gaps": [{"n": 35, "note": "what was looked for and not found"}]
}
```

Rules used by the surveys: theory libraries come first and problem sets are `kind = "benchmark"`; nothing
is cloned or built, so depth comes from source files, docstrings and READMEs and says which; every
paper is verified through an API or marked `[UNVERIFIED]`; licence `none` means the code cannot be
imported without permission. Every direction of an area appears in an entry or in `gaps`.

The first census (2026-12-12) was run as four parallel surveys with the shared brief kept in this format.

## Import list

`census/libraries.toml` is the hand-curated import list: one `[[library]]` per repository with `id`
(the prefix used in a catalogue `from`), `name`, `repo`, `license`, `pin` (upstream Lean version),
`directions`, `covers`, `tier` (0 in use, 1 import next, 2 later, 3 selective or reference), `plan`
(`require | vendored | porting | port | dependency | reference | blocked`), `census` (the URL of the
`sources.json` entry the facts come from), optional `note`, and `commit`: the full upstream commit
copied into `vendor/`, required for `vendored` and `porting` and recorded nowhere else (a `require`d
library's commit is in `lake-manifest.json`). `scripts/build_census.py` checks it and
renders `docs/libraries.md`.
