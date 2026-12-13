# Contributing to Atlas Coelestis

[中文](docs/guides/CONTRIBUTING.zh-CN.md) · [Documentation index](docs/README.md)

An atlas grows as people read, question, and trace connections together. You do not need to write Lean to make a lasting contribution here: spotting an unstated physical assumption, checking a theorem against its original paper, sharpening a bilingual explanation, or refining accessibility on the star chart all make the record clearer and easier to verify.

In natural philosophy, boundaries matter as much as proofs. Finding a missing hypothesis—or showing that a formal statement says slightly less (or more) than the physical theory intends—is a first-class contribution.

## Four doorways in

- **Science and education** — Examine whether a formal statement faithfully captures its physical setting, audit a citation against the original paper, refine a bilingual explanation in `catalog/explain/`, or supply an illuminating example or counterexample. Keep three layers distinct: a general textbook narrative, a specific finite or conditional model, and an open scientific question.
- **Formalization** — Before writing new Lean code, check the [catalogue](catalog/), [library survey](docs/census.md), [import notes](docs/imports.md), and `vendor/`. Where a result already exists under a compatible licence, credit and reuse it rather than proving it anew. To find theories whose prerequisites are already in place, run `python3 scripts/graph.py ready`.
- **Knowledge graph** — Verify a declaration path or propose a well-documented relation (`depends`, `generalizes`, `approximates`, `equivalent`) between theories or numbered propositions. Shared subject matter alone does not establish a formal proof dependency.
- **Web, design, and documentation** — Improve navigation, keyboard and screen-reader accessibility, visual fidelity, translations, or reader onboarding. Start with the [visual design system](docs/design/visual-design-system.md) and the [site guide](site/README.md).

For substantial work, open an issue or discussion first so contributors can coordinate scope. Small fixes are welcome directly as a pull request—and draft pull requests are encouraged whenever early feedback would help. In every pull request, state the problem, what changed, which checks you ran (and which remain pending), and link the relevant catalogue ID or source paper.

## Scientific and Lean standards

1. **Name the exact version.** Spell out the mathematical setting, definitions, explicit physical hypotheses, conclusion, and what remains outside the scope. Every citation in `ref` must point to a verified record in `catalog/refs/` (checked via DOI, arXiv, or ISBN); never cite from memory.
2. **Separate statement, test, and proof.**
   - Place the formal statement in `CoelestisStatements/`, where `sorry` is permitted solely as a placeholder awaiting proof.
   - Add at least one non-vacuity witness (showing the hypotheses can hold simultaneously) and one known-answer check in `CoelestisTest/`.
   - Place the complete proof in the matching `Coelestis/` module and wire imports through the root `.lean` files. No new `axiom` declarations are permitted anywhere.
3. **Preserve provenance and permanent IDs.** Record `by`, `contribution`, and external `from` references accurately. When AI tools assisted with a statement or proof, disclose the model honestly if known, and never guess one. Catalogue and proposition IDs (such as `QM-02.1`) are permanent: never renumber or reuse an ID. Retire obsolete IDs with an explicit tombstone, and record a proposition-level `depends` link only when the proof genuinely relies on it.
4. **Keep machine verification and human review distinct.** Lean’s kernel certifies that a proof establishes the written formal statement; whether that statement faithfully represents the physical theory requires independent human review against the literature, recorded separately in `reviewed`. Never infer scientific approval from `status = "proved"`, a passing local build, or an AI working note. State conditional or restricted scope explicitly.

Full admission rules—including provisional indexing notes—are described in this guide. When porting third-party Lean libraries into `vendor/`, preserve upstream licences and attribution notices intact, and log every porting adjustment in that library’s `PORTING.md` (see [imports](docs/imports.md) and [provenance](docs/provenance.md)).

## Verify what you changed

Use Python 3.11+ and the pinned Lean toolchain described in [setup](docs/setup.md). Run the checks that match your change from the repository root, and report honestly both what passed locally and what still awaits CI or Linux sandboxing:

```bash
python3 scripts/check_catalog.py
python3 scripts/check_proposition_history.py --base HEAD
bash scripts/check.sh
```

| Change | Required checks and notes |
|---|---|
| Catalogue, explanations, or bibliography | `python3 scripts/check_catalog.py` and `python3 scripts/check_proposition_history.py --base HEAD`. `bash scripts/check.sh` also refreshes generated site data and docs—inspect the resulting `git diff`. |
| Lean statements, tests, or proofs | Build the affected `CoelestisStatements/`, `CoelestisTest/`, and `Coelestis/` modules, then run `python3 scripts/comparator.py --run <ID>` in a Linux environment with `bubblewrap`. On macOS, `--no-sandbox` is helpful during development, but does not count as final sandboxed admission. `bash scripts/check.sh --lean` runs the full Lean build and comparator suite (read [setup](docs/setup.md) first). |
| Star-map front end (`site/`) | Run `python3 scripts/export_sky.py` and `python3 scripts/check_site_data.py`, then open the page locally to verify layout, keyboard/touch interaction, and zero browser console errors. |

**Housekeeping rules:**
- Never hand-edit generated files (`site/*.json`, `site/*.gz`, `docs/census.md`, `docs/libraries.md`, `comparator/*.json`); edit their source inputs and rerun the generator.
- Proof-interior snapshot generation can be heavy—coordinate with parallel ongoing work rather than overwriting someone else’s snapshot.
- Never commit local working notes, secrets, `.lake/`, or build logs.
- Check with a maintainer before altering the 55-direction taxonomy (`ROADMAP.md`) or bumping a vendored library’s upstream revision.

## Working together

Review with precision and generosity: question the hypothesis, the model, or the proof step—never the person. Respect work in progress, surface uncertainties early, and label unverified drafts clearly so others can build on them safely. Above all, we welcome the reader who pauses at a familiar derivation and leaves a note in the margin: *one more assumption is needed here.*
