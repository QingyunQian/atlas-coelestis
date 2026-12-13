# Formalized Open Conjectures in Chemistry

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

> **Current Status (`v0.2`, `Lean 4.36.0` / `Mathlib v4.36.0`):** **2 verified formalizations and 1 audited open statement** —
> 1. [`Conjectures/ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean) (`M1-GAC-Conjecture`, `Kinetics`, `proved` via [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean), `standard_only`, building on vendored Apache-2.0 persistence modules from [`openai/math`](https://github.com/openai/math) Family 149 / [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) compiled in FormalChem and respectfully acknowledging independent prior-art work reported in [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) [MIT]); and
> 2. [`Conjectures/Mohar/`](Mohar/README.md) (`Conjecture-Mohar-MedianEigenvalues`, `Structure`, `proved`, `standard_only`, a suite of 52 Lean 4 modules, with 64 verified declarations registered from eight of them, covering Mohar's median eigenvalue conjecture for all integer $d \ge 2$, disconnected and connected disproofs of Acharya–Jiang–Zhang Conjecture 6.4, quantitative non-projective-plane and $d = 4$ spectral gaps, and structural bounds and moment obstructions toward Conjecture 6.2).
>
> 3. [`Conjectures/SquareLatticeSAW.lean`](SquareLatticeSAW.lean) (`CONJ-SquareLatticeSAW`, `PolymerAndSoftMatter`, `statement_audited`, `pending_proof`, hash-locked): the Nienhuis scaling conjecture for self-avoiding walks on the square lattice, stated with real exponents and a strong asymptotic form, with sanity lemmas on the walk counts at $n = 0, 1, 2$ and an independent review confirming the problem is still open.
>
> All remaining multi-domain backlog items below remain `candidate` targets ready for drafting and semantic audit.

---

## Statement standards

### File and naming

- A standalone statement typically lives in `Conjectures/<ProblemSlug>.lean`, or in `Conjectures/<ProblemSlug>/Statement.lean` when it needs domain-specific helper definitions. A suite may state and prove its results in its own modules, as `Conjectures/Mohar/` does.
- Statements may import Mathlib and stable `ChemPaperLib` definitions, and should keep dependencies light so an outsider can read the claim directly.
- Open conjectures are **never** declared as `axiom`s in `ChemPaperLib/Megatheorems/`.

### Status vocabulary

The canonical catalog statuses are `planned`, `in_progress`, `statement_audited` and `proved`. This document additionally uses **`candidate`**, a backlog-only label for ideas that are not yet drafted in Lean or registered anywhere. A candidate becomes real only when it has a clean Lean 4 statement with explicit `ModelAssumptions` and a literature check confirming the problem is actually open.

### Before a conjecture reaches `statement_audited`

1. **Explicit hypotheses.** Every physical approximation and regularity condition—mass-action kinetics, boundedness, smoothness, non-degeneracy—appears as a typed hypothesis.
2. **Non-vacuity.** Where feasible, include a sanity check that a canonical chemical system satisfies the hypotheses, or that known low-dimensional cases are consistent.
3. **Independent semantic audit.** A reviewer checks that the Lean statement matches the canonical problem in the literature.
4. **Catalog registration.** Add the entry to [`formalization.yaml`](../formalization.yaml) with `kind: conjecture`, `status: statement_audited`, `audited_declarations` and a `semantic_audit_record`, and index it in [`STATEMENTS.md`](../STATEMENTS.md).
5. **External claims.** Apply the [upstream policy](../ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy), which is the authoritative statement of the conditions under which an external library, proof or preprint may be treated as verified or used to promote an entry to `proved`.

A complete zero-`sorry` proof or disproof promotes the entry to `proved` and lists it in [`PROOFS.md`](../PROOFS.md).

---

## Backlog (`candidate`)

### `Kinetics` — chemical reaction network theory

The complex-balanced global attractor conjecture is **not** listed here: FormalChem has kernel-verified statements for the hypothesis sets recorded in `M1-B2`, `M1-GAC-Conjecture` and `M1-GAC-Comparator`. `marpaia/crnt-lean` (MIT) separately reports a Lean 4 formalization of the conjecture, stating a general result alongside documentation that lists proof routes still to be completed; it has not been reproduced or audited here, so its coverage is left as reported. The open targets are the regimes beyond what is verified:

- **Persistence beyond weakly reversible mass-action networks** (`candidate`): general persistence criteria for non-weakly-reversible, non-complex-balanced or non-mass-action networks, including open inflow/outflow systems where the persistence arguments used here do not apply.
- **Global stability of non-mass-action and lateral-interaction kinetics** (`candidate`): global asymptotic stability beyond complex-balanced mass action, covering coverage-dependent, Michaelis–Menten/Hill and power-law networks.
- **Multistationarity and oscillation thresholds** (`candidate`): sharp structural and parametric criteria separating monostationarity, multistationarity and sustained oscillation.

### `Structure` — molecular graphs and mathematical chemistry

- **Gutman molecular graph energy extremals** (`candidate`): extremal results for $E(G) = \sum_i |\lambda_i|$ and related spectral descriptors over molecular trees, benzenoid hydrocarbons and fullerene/cubic graphs.
- **Clar number versus Fries number** (`candidate`): sharp inequalities and extremal characterizations relating maximum disjoint resonant sextets to alternating Kekulé rings in benzenoid systems.
- **Isomer enumeration and chirality invariants** (`candidate`): asymptotic and extremal bounds on stereoisomer counts under valence and ring-strain constraints.

### `QuantumChemistry` — electronic structure and representability

- **Lieb–Oxford optimal exchange–correlation bounds** (`candidate`): tightening the universal constant $C_{\mathrm{LO}}$ for indirect Coulomb interaction energy.
- **Generalized Pauli constraints for pure-state $N$-representability** (`candidate`): characterization and pinning/quasipinning boundaries of the natural-orbital occupation inequalities.
- **$N$-representability bounds for 2-RDMs** (`candidate`): tractable algebraic and semidefinite characterizations beyond $P$, $Q$, $G$ positivity.
- **Density-functional representability and universal functional properties** (`candidate`): $v$-representable densities and derivative discontinuities of the exact Levy–Lieb functional.

### `Thermodynamics` and `StatisticalMechanics`

- **Sharp stability and dissipation bounds** (`candidate`): tight thermodynamic stability inequalities, non-equilibrium entropy-production bounds, and thermodynamic/kinetic uncertainty relations beyond linear response.
- **Phase-transition and uniqueness thresholds in lattice gases** (`candidate`): sharp critical-activity bounds separating uniqueness from coexistence of Gibbs measures on adsorption and crystal lattices.

### `MaterialsAndSolidState`

- **Phase-diagram hull complexity** (`candidate`): combinatorial bounds on convex-hull facets, coexistence simplices and energy-above-hull margins in multi-component systems.

### `SurfaceAndCatalysis` and `Electrochemistry`

- **Beyond-mean-field lateral-interaction bifurcations** (`candidate`): conditions for multistationarity, hysteresis and oscillation with spatially correlated interactions.
- **Multi-intermediate overpotential bounds** (`candidate`): structural lower bounds under constrained adsorption-energy scaling relations.

### `Biochemistry` — metabolic and regulatory networks

- **Multistationarity and oscillation in biochemical networks** (`candidate`): bounds on the number of positive steady states in multi-site phosphorylation cascades, and network-motif conditions for oscillation in Michaelis–Menten and allosteric networks.
