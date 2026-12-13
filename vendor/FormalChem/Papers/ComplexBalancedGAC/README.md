# Complex-Balanced Global Attractor Conjecture

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

Formalization of the global attractor conjecture for complex-balanced mass-action reaction networks, together with the intermediate results the proof needs—persistence, boundary exclusion, and a self-contained comparator interface.

**References.**
- D. F. Anderson, *A proof of the Global Attractor Conjecture in the single linkage class case*, SIAM Journal on Applied Mathematics **71** (2011), 1487–1508 — single-linkage-class case.
- Wiuf (2026), Theorem 7.2 (`thm:GAC`) and Theorem 1.2 (`thm:boundary`) — the weakly reversible case with the siphon conditions stated as hypotheses. The formalization records the author, year and theorem labels as they appear in the source; the bibliographic record lives there, not in this repository.

**Catalog entry.** `M1-B2` — `proved`, `standard_only`, 4 theorems. The companion targets `M1-GAC-Conjecture` and `M1-GAC-Comparator` each contribute one theorem through the adapter.

## Theorem mapping

| Source result | Lean declaration |
|---|---|
| Anderson (2011): GAC for a single linkage class | `single_linkage_complex_balanced_gac` |
| Wiuf (2026) Thm 7.2: GAC under the siphon and diamond hypotheses | `wiuf_2026_complex_balanced_gac` |
| Wiuf (2026) Thm 1.2: eventual positive lower bound on the norm of the vector of siphon coordinates | `wiuf_2026_local_boundary_exclusion` |
| Complex-balanced GAC in the general case as stated | `general_complex_balanced_gac` |

All declarations live in `Papers.ComplexBalancedGAC.Statement`.

Two adapters expose the same claim to the statement indexes:

| Target | File | Declaration |
|---|---|---|
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | `Conjectures.ComplexBalancedGAC` proved via `ComparatorAdapter.conjectures_complexBalancedGAC` |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | `ComparatorAdapter.comparator_globalAttractor` against a minimal-import statement |

## Assumptions

The three theorems have different hypothesis sets and should not be read as one result at increasing strength.

- **`general_complex_balanced_gac`** assumes only positive rates, the existence of a positive complex-balanced witness, and a positive initial state. Weak reversibility and persistence are not hypotheses: they are derived inside the proof from complex balance. This is the strongest of the three as stated.
- **`single_linkage_complex_balanced_gac`** (Anderson 2011) additionally assumes a single linkage class. The witness `c` may lie in a different stoichiometric compatibility class from `x₀`; `ComplexBalancedGACAt` is stated so that this is explicit.
- **`wiuf_2026_complex_balanced_gac`** assumes weak reversibility plus, for every realisable siphon, `S0Subspace σ = SblindSubspace σ` and the diamond condition `WiufDiamondCondition N σ`. `RealisableSiphon σ` bundles nonemptiness, the siphon property and an exact zero-set witness in the closure of the positive compatibility class.
- **`wiuf_2026_local_boundary_exclusion`** is a separate statement about one siphon. It assumes positive rates, weak reversibility, a nonempty siphon, a global forward solution with positive states, a limit `b` on the complement of `σ` that is itself strictly positive—positivity along the trajectory does not supply that—complex balance of the embedded network at the frozen values, and the diamond condition. It concludes a positive lower bound on the **norm of the vector of `σ`-coordinates** for all sufficiently large times, not that each coordinate stays positive.

## File layout

| File | Role |
|---|---|
| `Defs.lean` | Embedded class stoichiometry, diamond condition, GAC predicate re-export |
| `MassActionODE.lean` | Existence of a global positive solution from complex balance |
| `BalancedFlux.lean` | Flux identities at a complex-balanced state |
| `PositiveEquilibria.lean`, `StoichiometricClass.lean` | Positive equilibrium and compatibility-class structure |
| `EntropyDissipation.lean` | Horn–Jackson free energy and dissipation |
| `BoundedSpeedDescent.lean` | Bounded-speed descent and confinement |
| `PersistenceTransport.lean`, `NetworkNormalization.lean` | Persistence transport and normalization |
| `SingleLinkageGAC.lean` | Anderson (2011) single-linkage argument |
| `WiufBoundaryFiniteness.lean`, `WiufClassCoercivity.lean`, `WiufChetaevInequalities.lean`, `WiufFrozenBalance.lean`, `WiufExclusion.lean`, `WiufMainTheorem.lean` | Wiuf (2026) boundary-exclusion and main theorem |
| `GeneralGAC.lean` | General complex-balanced case |
| `TopTier.lean` | Assembly of the top-level statements |
| `ComparatorAdapter.lean` | Bridges to the conjecture and comparator targets |
| `Statement.lean` | Public theorem statements |

## External provenance

The persistence machinery is built on vendored Apache-2.0 modules adapted from `openai/math` and `BitMiracle-AI/detailed-balance-gac`, pinned by commit SHA, compiled as `GACPersistence` and scanned by CI. The kernel audit covers the four declarations this entry registers, whose transitive axiom sets include anything they use from that tree; it does not audit every theorem in the vendored files. See [`vendor/openai-math-persistence/ATTRIBUTION.md`](../../vendor/openai-math-persistence/ATTRIBUTION.md).

`marpaia/crnt-lean` (MIT) reports an independent Lean 4 formalization of the same conjecture, stating a general result alongside documentation that lists proof routes still to be completed. FormalChem acknowledges it as prior art, has **not** reproduced or audited it here, and nothing in this suite depends on it.

## Verification

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.Statement \
  Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac \
  Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac \
  Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion \
  Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

## Scope

`general_complex_balanced_gac` proves the registered conjecture for finite mass-action networks under the hypotheses recorded above. Regimes outside those hypotheses are separate generalization problems, not unproved cases of the same statement; [`ROADMAP.md`](../../ROADMAP.md) lists them as candidates.
