# openmaterials-ai (lean/bridge, Mathlib-only modules), vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/openmaterials-ai/openmaterials-ai, commit `2719d7533c38f2c88ba031e9ad2b7dbda4b381cb`
  (2026-12-11), package `lean/bridge`: Lean v4.35.0 / Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`),
  Physlib `9b583cb6ef6e9cc537c4d4b786b508de1abbcf42` (not needed here). Apache-2.0 (`LICENSE`, `NOTICE`,
  `THIRD_PARTY_NOTICES`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". Re-screened
  2026-12-12; the earlier note here that only `OMAICalphad` qualified among the Mathlib-only modules was wrong.
  Modules that supply entries:

  | Module | Declaration | Catalogue |
  |---|---|---|
  | `OMAICalphad` | `leverFractions_unique_and_bounds` | TH-09 lever rule (exact) |
  | `OMAISommerfeldTransport` | `wiedemannFranz_constantTransport` | MR-08 Wiedemann-Franz with the Sommerfeld Lorenz number (exact, energy-independent transport distribution) |
  | `OMAIStaticDielectric` | `lyddaneSachsTeller` | MR-11 Lyddane-Sachs-Teller (exact, generalized multi-mode form) |
  | `OMAIMDCorrelations` | `catalogMSD_eq_vacf` | NE-11 Green-Kubo = Einstein MSD (partial: sampled identity, no diffusion limit) |
  | `OMAIElectronicStatistics` | `exists_unique_fermiLevel` | MR-13 unique Fermi level (partial; adds the Fermi level the Englib source lacks) |
  | `OMAICellElasticity` | `elasticConstants_symmetries` | EA-01 elastic-constant symmetries (partial: major and minor symmetries, not the count 21) |

  `OMAICellElasticity` imports `OMAIAtomisticDerivatives` and `OMAIElasticity`, which are ported as its closure
  (their own results duplicate MD-03 or are related only). Every other module imports Mathlib only.
  The 26 Physlib-dependent modules are not ported: none gives more than a related, duplicate (SM-07, QM-04) or
  model-specific match (TH-06 via `OMAIPhyslibQHA`, judged related).
- Copied: `lean/bridge/OMAICalphad.lean`, `OMAISommerfeldTransport.lean`, `OMAIStaticDielectric.lean`,
  `OMAIMDCorrelations.lean`, `OMAIElectronicStatistics.lean`, `OMAICellElasticity.lean`,
  `OMAIAtomisticDerivatives.lean`, `OMAIElasticity.lean`, `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES`. Not copied: the
  other 78 files of `lean/bridge/` (including every Physlib-dependent module), the rest of the repository, and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. The files use the module system (`module`, `public import`).
- Workspace target `OMAIBridge`: `roots = ["OMAICalphad", "OMAISommerfeldTransport", "OMAIStaticDielectric",
  "OMAIMDCorrelations", "OMAIElectronicStatistics", "OMAICellElasticity", "OMAIAtomisticDerivatives", "OMAIElasticity"]`.
- Build result (scratch workspace, 2026-12-12): `lake build` 7693 jobs, 0 failures, 0 `declaration uses 'sorry'`, no
  `axiom` declarations, no `native_decide` or `implemented_by`, no `maxHeartbeats` settings. `#print axioms` on the six
  declarations in the table above: `propext`, `Classical.choice`, `Quot.sound` only. Remaining warnings are
  deprecations and unused `simp` arguments, left as upstream wrote them.

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `OMAIStaticDielectric.lean` | in `row_mul_col`, `simp only [mul_apply, …]` no longer unfolds the entry of `replicateRow Unit a * M * replicateCol Unit b` (the term is not type-correct at the transparency `simp` now uses, so `mul_apply` does not fire), leaving the `Finset.sum_congr … ring` step on a different goal | the 4-line proof `simp only [mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring` → `rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]`; the statement is unchanged |

The other 7 Lean files build unchanged on rc2.

Regenerate the diff (upstream checkout at the commit above in `src/openmaterials-ai`):

    for f in vendor/openmaterials-ai/OMAI*.lean; do diff -u src/openmaterials-ai/lean/bridge/$(basename $f) $f; done
