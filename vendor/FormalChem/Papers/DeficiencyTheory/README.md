# Deficiency Zero and Deficiency One Theorems

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

Formalization of Feinberg's deficiency zero and deficiency one theorems for mass-action reaction networks, in Lean 4 on Mathlib, using the `ChemPaperLib.Kinetics` and `ChemPaperLib.Dynamics` interfaces.

**Reference.** M. Feinberg, *Chemical reaction network structure and the stability of complex isothermal reactors—I. The deficiency zero and deficiency one theorems*, Chemical Engineering Science **42** (1987), 2229–2268.

**Catalog entry.** `M1-B1` — `proved`, `standard_only`, 8 theorems.

## Theorem mapping

| Source result | Lean declaration |
|---|---|
| Deficiency zero, not weakly reversible ⇒ no positive equilibrium | `dzt_not_weaklyReversible_no_posEquilibrium` |
| Deficiency zero, not weakly reversible ⇒ no positive periodic orbit | `dzt_not_weaklyReversible_no_posPeriodic` |
| Deficiency zero, weakly reversible ⇒ exactly one positive equilibrium per positive compatibility class, all complex balanced | `dzt_weaklyReversible_existsUnique_complexBalanced` |
| Deficiency zero, weakly reversible ⇒ local asymptotic stability within the compatibility class | `dzt_weaklyReversible_locallyAsymptoticallyStable` |
| Deficiency zero, weakly reversible ⇒ no non-constant positive periodic orbit | `dzt_weaklyReversible_no_nonconstant_posPeriodic` |
| Under `DeficiencyOneHypotheses`: one positive equilibrium anywhere in the network implies a unique positive equilibrium in every positive compatibility class, for the same rates | `d1t_existsUnique_of_exists_posEquilibrium` |
| Under `DeficiencyOneHypotheses`: at most one positive equilibrium per positive compatibility class | `d1t_atMostOne_posEquilibrium` |
| Under `DeficiencyOneHypotheses`, weak reversibility ⇒ exactly one positive equilibrium per positive compatibility class | `d1t_weaklyReversible_existsUnique` |

All declarations live in `Papers.DeficiencyTheory.Statement`.

## Assumptions

- **Finite network with distinct complexes.** The classical reaction graph has one vertex per distinct complex vector. The core library permits different vertex labels carrying the same vector, so the theorems assume `N.HasDistinctComplexes`.
- **Positive rates.** `PosRates k`: every reaction rate constant is strictly positive.
- **Deficiency.** $\delta = n - \ell - s$ computed by the core library from complexes, linkage classes and stoichiometric rank. The deficiency-one theorems assume `DeficiencyOneHypotheses`: every linkage class has deficiency at most one, the linkage-class deficiencies sum to the network deficiency, and each linkage class contains exactly one terminal strong linkage class. The last condition constrains the terminal structure of the reaction digraph; it is compatible with linkage deficiencies equal to one.
- **Parallel reactions.** Parallel reaction channels may carry independent positive rates.

For fixed positive rates, the first deficiency-one result starts from one positive equilibrium and concludes uniqueness in each positive compatibility class. Under weak reversibility, the last result guarantees existence and uniqueness in every positive compatibility class.

No thermodynamic assumption is made: the results are about the combinatorial structure of the network and positivity of the rate constants.

## File layout

| File | Role |
|---|---|
| `Defs.lean` | Periodic-orbit predicates and deficiency-one hypotheses |
| `Birch.lean` | Birch-type lemma for the deficiency-zero assembly |
| `DZTNoPosEq.lean` | Absence of positive equilibria and periodic orbits without weak reversibility |
| `DZTStability.lean` | Local asymptotic stability and non-constant periodic exclusion |
| `DZTAssembly.lean` | Uniqueness and complex balance per compatibility class |
| `D1TSingleLinkage.lean`, `D1TGluing.lean`, `D1TSignCompatibility.lean`, `D1TAssembly.lean` | Deficiency-one case, assembled from single-linkage components |
| `DirectedLaplacian.lean` | Directed Laplacian machinery used by the gluing argument |
| `Statement.lean` | Public theorem statements, one per source result |

## Verification

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.DeficiencyTheory.Statement \
  Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium \
  Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic \
  Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced \
  Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable \
  Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic \
  Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium \
  Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium \
  Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

## Not formalized

This suite covers the isothermal mass-action results of the source paper: existence, uniqueness, complex balance, local stability and periodic-orbit exclusion under the deficiency-zero and deficiency-one hypotheses. Non-isothermal reactors are discussed in the source as background and are not formalized here. The global convergence results FormalChem does provide live in `Papers/ComplexBalancedGAC` and concern the complex-balanced regime.
