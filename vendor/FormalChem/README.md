# FormalChem & ChemPaperLib

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

**FormalChem** formalizes the mathematical foundations of chemistry in **Lean 4** on top of Mathlib. Its scope is the full breadth of the chemical sciences—physical, organic, inorganic, analytical, polymer, nuclear, computational, environmental and engineering chemistry. What is verified so far is narrower, and is stated exactly below.

The reusable core library is **`ChemPaperLib`**.

> **Status:** **921 kernel-verified theorems** across **66 proved entries**, on **Lean 4.36.0 / Mathlib `v4.36.0`**. Every proved entry uses the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. A further eight entries are `statement_audited`: 18 audited declarations, made up of eight unproved general targets and ten witnesses and sanity lemmas, all hash-locked, so the registry tracks **74 entries** in all. Coverage spans **all 19 scientific domains** plus the `Meta` infrastructure namespace; `Megatheorems` holds no registered axiom. The figures are taken from [`formalization.yaml`](formalization.yaml). `scripts/check_repo.py` checks [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md) against it on ID, domain, path, status, axiom profile and the declared theorem set; this table and the domain catalogue are maintained by hand and reviewed.

---

## What this repository is for

Chemistry has an active informal mathematical tradition—thermodynamic identities, reaction-network theory, microkinetic models, spectral selection rules—but almost none of it is machine-checked. FormalChem provides a shared, reusable Lean 4 base so that chemical results can be stated precisely, proved once, and reused across subfields instead of being re-derived in isolation.

The library is built on four commitments:

- **Full coverage, one taxonomy.** 19 scientific domains aligned with IUPAC divisions and ACS technical disciplines, plus `Megatheorems` and `Meta` infrastructure namespaces—21 domains registered in [`formalization.yaml`](formalization.yaml) and mirrored in [`ChemPaperLib/Meta/Status.lean`](ChemPaperLib/Meta/Status.lean). Domain, entry kind, status and axiom profile are typed Lean enums, not free-text labels.
- **Hypotheses are explicit.** Empirical content—ideal-solution behaviour, quasi-steady state, mean-field lateral interactions, Born–Oppenheimer separation, constant relative volatility—enters as data: either a typed structure such as `ModelAssumptions` passed as a hypothesis, or a parameter record whose fields carry the regime restrictions. Where a module carries a module docstring or a `## ModelAssumptions` section, it restates them in words; the domain catalogue collects them per domain.
- **Axioms are controlled.** The only permitted axioms are the three Lean/Mathlib foundations. Any additional axiom must be registered, justified and tracked in [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.md); CI rejects listed global automation attributes on axioms it identifies in files under `ChemPaperLib/Megatheorems/`.
- **Statements are separable from proofs.** Paper suites and comparator challenges ([`ComparatorChallenges/`](ComparatorChallenges/README.md)) provide dedicated statement files, kept apart from the proof engineering so an external reviewer can read exactly what is claimed and re-prove it; a challenge file may also carry a proved witness alongside its general target. The conjecture track ([`Conjectures/`](Conjectures/README.md)) holds statements and formalizations, including suites that state and prove their results in the same module.

Interoperability with sibling Lean 4 projects is welcome but never assumed: see the [upstream evaluation and independent reproduction policy](ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy). The current dependencies are pinned Mathlib and the vendored persistence modules compiled as `GACPersistence` ([`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md)). Every other project named in the roadmap is tracked for evaluation and is **not** endorsed as verified by FormalChem.

## Two ways to take part

The work splits into **foundation** and **problem**, and the distinction is kept explicit in the catalog:

- **Foundation** — a theorem that is already known but not yet formalized here. This covers core modules still to be built (`kind: core_library`, typically `planned`) and classical theorems stated in minimal form for independent re-proof (`ComparatorChallenges/`, `kind: comparator`, `statement_audited`).
- **Problem** — a question that is genuinely open in the literature, verified against primary sources before entry (`Conjectures/`, `kind: conjecture`, `statement_audited`).

A known theorem is never filed as a conjecture, and an open problem is never described as awaiting formalization or axiomatized to make a build pass. Details and the contribution workflow are in [`CONTRIBUTING.md`](CONTRIBUTING.md#two-participation-paths-foundation-and-problem).

## Where the project is going

Domain coverage is complete at the level of taxonomy, so the next work is depth rather than breadth. The [foundation catalog](catalog/README.md) is where that depth is enumerated: **448 foundation module targets** with **1,344 key theorem statements** across 20 domains, each graded `Starter`, `Intermediate` or `Hard`. Nothing in it is claimed to be proved. The three tiers below are the long-term target, not a description of current content:

| Tier | Modules | Key theorem targets (3 per module) | Projected kernel-verified declarations |
|---|---|---|---|
| **1 — classical textbook core** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **2 — research-grade formalizable chemistry** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **3 — genuinely open problems** | 50–150 audited conjectures | one statement per entry | tracked in `Conjectures/` |

The two theorem counts measure different things. `key_theorems` is what the catalog itself enumerates—exactly three target statements per module, so the current 448 modules give 1,344 targets. The larger figure projects what a finished library registers as `verified_declarations`, because each module also carries supporting lemmas and helper constructions. The catalog today sits below the Tier 1 band: 448 modules against a 600-module floor.

The catalog and the registry are stored apart on purpose. [`formalization.yaml`](formalization.yaml) holds the registry—56 of its 64 current entries are `proved` and 8 are `statement_audited`, and the validator accepts all four documented statuses; policy keeps bulk foundation roadmaps in `catalog/` instead—and it stays small and checkable; [`catalog/domains/<Domain>.yaml`](catalog/domains/) holds the foundation module targets, one file per domain, and records intent rather than evidence. No module may appear in both. Both stay distinct from [`ComparatorChallenges/`](ComparatorChallenges/README.md) (classical hard theorems stated for independent re-proof) and [`Conjectures/`](Conjectures/README.md) (conjecture-track statements and formalizations). See the two participation paths in [CONTRIBUTING.md](CONTRIBUTING.md#two-participation-paths-foundation-and-problem).

## Quick start

```bash
# 1. Install elan (selects the pinned toolchain from lean-toolchain)
#    https://github.com/leanprover/elan

# 2. Fetch precompiled Mathlib v4.36.0 oleans
lake exe cache get

# 3. Build every library target
bash scripts/build_all.sh

# 4. Verify catalog sync, public hygiene, source policy and kernel axioms
python3 -B scripts/check_repo.py
```

`check_repo.py` requires Python 3 with `PyYAML` and takes several minutes, because it re-checks every declared theorem in the Lean kernel. Use `--skip-axioms` for a fast static-only pass while iterating. The full walkthrough, including what each guard rejects and how to diagnose failures, is in [`docs/verification.md`](docs/verification.md).

## Coverage at a glance

The 21 registered namespaces are presented in four layers; the taxonomy itself is unchanged. `Dynamics` sits with the systems foundation because what it provides—forward-trajectory vocabulary, invariance and Lyapunov tools—is reused across domains rather than belonging to one.

**Layer 1 — Mathematical & Systems Foundations** (6 entries, 53 theorems)

| Domain | Entries | Proved theorems | Audited statements |
|---|---|---|---|
| `Foundations` | 4 | 49 | 0 |
| `Dynamics` | 1 | 2 | 0 |
| `Meta` | 1 | 2 | 0 |
| `Megatheorems` | 0 | 0 | 0 |

**Layer 2 — Core Physical & Theoretical Chemistry** (32 entries, 373 theorems, 10 audited statements)

| Domain | Entries | Proved theorems | Audited statements |
|---|---|---|---|
| `Structure` | 4 | 87 | 2 |
| `Thermodynamics` | 8 | 81 | 2 |
| `Kinetics` | 10 | 72 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 51 | 0 |
| `StatisticalMechanics` | 4 | 43 | 2 |
| `QuantumChemistry` | 4 | 39 | 2 |

**Layer 3 — Chemical Subdisciplines & Computation** (14 entries, 207 theorems)

| Domain | Entries | Proved theorems | Audited statements |
|---|---|---|---|
| `AnalyticalChemistry` | 4 | 63 | 0 |
| `Biochemistry` | 4 | 59 | 0 |
| `NuclearAndRadiochemistry` | 2 | 41 | 0 |
| `OrganicAndInorganic` | 2 | 24 | 0 |
| `ComputationalChemistry` | 2 | 20 | 0 |

**Layer 4 — Materials, Interfaces & Applied Chemistry** (22 entries, 288 theorems, 8 audited statements)

| Domain | Entries | Proved theorems | Audited statements |
|---|---|---|---|
| `Electrochemistry` | 6 | 73 | 2 |
| `ChemicalEngineering` | 4 | 62 | 0 |
| `PolymerAndSoftMatter` | 5 | 53 | 6 |
| `EnvironmentalAndGeochemistry` | 2 | 44 | 0 |
| `SurfaceAndCatalysis` | 3 | 31 | 0 |
| `MaterialsAndSolidState` | 2 | 25 | 0 |
By entry kind: 57 core `ChemPaperLib` modules (779 theorems), 6 paper suites (76), 3 conjectures (65 proved: two proved entries and one statement-audited), 8 comparator challenges (1 proved + 7 statement-audited). Per-module scope, assumptions and remaining gaps are in [`docs/domains.md`](docs/domains.md); the authoritative theorem-level list is [`PROOFS.md`](PROOFS.md).

## Documentation

| Document | Contents |
|---|---|
| [`docs/README.md`](docs/README.md) | Documentation index and reading paths by role |
| [`docs/architecture.md`](docs/architecture.md) | Layer boundaries, catalog schema, status vocabulary, CI checks |
| [`docs/verification.md`](docs/verification.md) | Reproducing the build and every kernel check locally |
| [`docs/domains.md`](docs/domains.md) | The 21-domain matrix: verified modules, assumptions, open gaps |
| [`catalog/README.md`](catalog/README.md) | Foundation catalog: 448 module targets with statements, prerequisites and difficulty |
| [`docs/glossary.md`](docs/glossary.md) | Chemistry and Lean terminology used across the repository |
| [`docs/faq.md`](docs/faq.md) | Common questions about scope, rigour and contribution |
| [`ROADMAP.md`](ROADMAP.md) | Phased plan, upstream policy, ecosystem and future directions |
| [`STATEMENTS.md`](STATEMENTS.md) | Indexed statement targets for papers, conjectures and comparators |
| [`PROOFS.md`](PROOFS.md) | Indexed kernel-verified theorems |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | Contribution workflow and PR checklist |
| [`AI-POLICY.md`](AI-POLICY.md) | Requirements for AI-assisted formalization |

Chinese readers can start from [`README.zh-CN.md`](README.zh-CN.md); the English documents are canonical.

## Repository layout

```text
FormalChem/
├── README.md                  # This file
├── README.zh-CN.md            # Chinese front door
├── ROADMAP.md                 # Phases, upstream policy, ecosystem
├── CONTRIBUTING.md            # How to contribute
├── AI-POLICY.md               # AI-assisted formalization policy
├── STATEMENTS.md              # Statement index (checked against the registry)
├── PROOFS.md                  # Proof index (checked against the registry)
├── formalization.yaml         # Authoritative catalog of entries and declarations
├── lean-toolchain             # Pinned Lean 4 toolchain
├── lakefile.toml              # Lake build configuration
├── catalog/                   # Foundation catalog: module targets, one file per domain
├── docs/                      # Architecture, verification, domains, glossary, FAQ
├── ChemPaperLib/              # Core reusable library, one directory per domain
│   ├── Meta/                  # Typed domain, kind, status and axiom-profile enums
│   ├── Megatheorems/          # Registered upstream axioms and their audit registry
│   └── <Domain>/              # Verified modules, grouped by scientific domain
├── Papers/                    # Per-paper zero-sorry formalizations with alignment notes
├── Conjectures/               # Conjecture-track statements and formalizations
├── ComparatorChallenges/      # Minimal-import self-contained verification targets
├── vendor/                    # Vendored, independently compiled Apache-2.0 modules
└── scripts/                   # Build, catalog audit and kernel verification
```

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)), compatible with Mathlib and the wider Lean 4 scientific ecosystem.
