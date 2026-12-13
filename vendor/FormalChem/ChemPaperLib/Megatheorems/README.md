# Megatheorems Registry and Policy

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

`ChemPaperLib/Megatheorems/` is the only place in the repository where an `axiom` may appear. It isolates well-established upstream theorems that are missing from the pinned Mathlib, so that chemistry formalization can proceed while every temporary dependency stays visible and tracked for discharge.

> **Current status:** zero registered axioms (`registry.yaml` has `megatheorems: []`). Every theorem the catalog registers depends only on `propext`, `Classical.choice` and `Quot.sound`. The kernel audit covers the declarations named in `formalization.yaml`, not every lemma in the tree.

This page is the authoritative statement of megatheorem policy. Other documents link here rather than restating it.

## Admission criteria

An `axiom` may be admitted **only** if it satisfies every condition:

1. **Established upstream result.** A widely accepted theorem from standard mathematics or mathematical physics—classical ODE theory, convex analysis, spectral theory, functional analysis—whose proof is independent of the target chemistry.
2. **Missing from the pinned Mathlib.** Demonstrably absent from `v4.36.0`, including straightforward corollaries.
3. **No paper-specific or novel lemmas.** Novel lemmas, main results and domain-specific intermediate claims of a target paper are strictly forbidden as axioms.
4. **No physical modelling assumptions.** Empirical approximations—ideal-solution behaviour, QSSA, Born–Oppenheimer separation, mean-field lateral interactions—must never be axiomatized; they are hypotheses on theorems.
5. **Strict module placement.** Every `axiom` in the repository lives under `ChemPaperLib/Megatheorems/`, in a module prefixed `ChemPaperLib.Megatheorems.`.
6. **No global automation attributes.** Registered axioms are never tagged `@[simp]`, `@[grind]`, `@[aesop]` or as typeclass `instance`. Every downstream proof must cite a megatheorem explicitly, so an axiom cannot leak into unrelated results through tactic search.

## Registry schema

```yaml
schema_version: 1
allowed_standard_axioms:
  - propext
  - Classical.choice
  - Quot.sound
megatheorems: []
```

Each future entry under `megatheorems` must provide all six fields:

| Field | Requirement |
|---|---|
| `axiom_name` | Fully qualified Lean name, e.g. `ChemPaperLib.Megatheorems.ODE.laSalleInvariance` |
| `module` | Defining module; must begin with `ChemPaperLib.Megatheorems.` |
| `reference` | Authoritative textbook, monograph or peer-reviewed citation with exact theorem or section |
| `justification` | Why downstream chemistry needs it, and why the pinned Mathlib lacks it |
| `discharge_status` | `open`, `in_progress` or `discharged` |
| `review_record` | PR number, commit SHA or review-log identifier for the independent mathematical and semantic approval |

## Enforcement

CI enforces the policy at two levels.

**Source level (`scripts/check_repo.py`).**

- `registry.yaml` must declare `allowed_standard_axioms` as exactly the three standard axioms.
- Any `axiom` declaration outside `ChemPaperLib/Megatheorems/` is rejected, alongside `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]` and `@[extern]`. `sorry` and `admit` are rejected in core sources, vendored sources and every file backing a `proved` entry; the rule is applied per file, so a Lean file outside those sets is not covered by it.
- Global automation attributes on axioms in the megatheorem namespace are rejected, whether applied inline with `@[...]` or through a standalone `attribute [...]` command. The scan resolves declaration names and kinds; it does not build an alias graph, so an alias pointing at an axiom is an audit gap to watch for in review.

**Kernel level (`scripts/verify_axioms.sh`).**

- `standard_only` entries may depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `megatheorems` entries may additionally depend on active registry entries whose `axiom_name` **and** defining module both match the registry.
- `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` are rejected under every profile.
- The profile is an allowed set, not an exact requirement: a `standard_only` theorem may use fewer than all three axioms.
- In `--check-statement` mode, used for statement-only targets, only existence and defining-module ownership are checked; the theorem-kind and axiom queries above run in proof mode.

Discharge status is respected: an axiom marked `discharged` no longer counts as permitted, so retiring the proof and updating the registry are two steps that must agree.

## Discharge workflow

Megatheorems are temporary dependencies, meant to be retired:

1. **Prove or upstream.** Replace the `axiom` with a zero-`sorry` theorem in `ChemPaperLib/`, or import the equivalent after a Mathlib upgrade, then delete the axiom.
2. **Verify the reduction.** Run `bash scripts/build_all.sh` and `python3 -B scripts/check_repo.py` and confirm in the Lean kernel that the former axiom no longer appears in the transitive axiom set.
3. **Update the record.** Mark `discharge_status: discharged` in [`registry.yaml`](registry.yaml), or retire the entry entirely once nothing depends on it, and downgrade affected catalog entries in [`formalization.yaml`](../../formalization.yaml) from `megatheorems` to `standard_only` once no dependency remains.

The audit verifies that an entry's dependencies stay inside its declared allowed set, not that the footprint is exactly that set. Widening a profile therefore does not fail the check, so a discharge is only complete once the registry entry and the affected catalog profiles are both updated.

## Relationship to the rest of the repository

- Layer boundaries and the catalog schema: [`docs/architecture.md`](../../docs/architecture.md)
- What the kernel audit establishes: [`docs/verification.md`](../../docs/verification.md)
- Integrity requirements for any contributor: [`AI-POLICY.md`](../../AI-POLICY.md)
