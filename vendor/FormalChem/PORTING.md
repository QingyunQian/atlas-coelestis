# FormalChem, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/FormalChem/FormalChem, commit `6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d`
  (2026-12-12), Lean v4.36.0 / Mathlib v4.36.0. Apache-2.0 (`LICENSE`); the nested
  `vendor/openai-math-persistence/` keeps its own `LICENSE`, `NOTICE` and `ATTRIBUTION.md`.
- Copied: `ChemPaperLib/`, `ChemPaperLib.lean`, `Papers/`, `Conjectures/`, `ComparatorChallenges/`,
  `vendor/`, plus `LICENSE`, `CITATION.cff`, `formalization.yaml` and `README.md` for reference.
  Not copied: upstream scripts, docs, catalog and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. All 720 files build with no `sorry`.

## Changes against upstream (6 files)

| File | Cause | Change |
|---|---|---|
| `ChemPaperLib/Foundations/Stoichiometry.lean` | `Matrix.rank` is now `A.cRank.toNat`, so unfolding it no longer gives `finrank (range mulVecLin)` | `rw [Matrix.rank, …]` → `rw [← Matrix.finrank_range_mulVecLin, …]` |
| `ChemPaperLib/AnalyticalChemistry/BeerLambert.lean` | same | same |
| `ChemPaperLib/Kinetics/StoichiometryBridge.lean` | same; `rfl` no longer closes the goal | `rfl` → `exact (Matrix.finrank_range_mulVecLin _).symm` |
| `ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean` | same | `S.rank_transpose` → `Sᵀ.finrank_range_mulVecLin.trans S.rank_transpose` |
| `Conjectures/PerdewSunFx/N2/LogMoments.lean` | `MemLp.norm_rpow_div` takes `q` implicitly plus `p ≠ 0 ∨ q ≠ 0` and `q ≠ ∞` | pass `(q := …) (Or.inl one_ne_zero) ENNReal.ofReal_ne_top` (2 call sites) |
| `Conjectures/ZZUnimodality/PericondensedPoset/Spine.lean` | `simp_all` leaves `∅ = {i}` open in one branch | split the `inl`/`inr` case; close it with `Finset.singleton_ne_empty` |

The build still prints 83 deprecation warnings (e.g. `Real.exp_nat_mul` → `Real.exp_natCast_mul`); they are
left as upstream wrote them.

To regenerate the diff: clone upstream at the commit above and `diff -ru` its directories against these.
