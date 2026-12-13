# Lean-QECert (Knill-Laflamme subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/QudeLeap/Lean-QECert, branch `main`, commit `c0ff74952c65b48e2ba5430fc4dfa4459d120440`
  (2026-11-05). Apache-2.0 (`LICENSE`; upstream has no NOTICE file).
- Upstream toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`. Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Copied: the import closure of `QEC.Semantics.ErrorCorrection.KLRecovery`, 9 files (4716 lines):
  `QEC/Semantics/Core/Definitions`, `QEC/Semantics/Channels/{Core,Kraus,Choi,ChoiKraus,KrausKnillLaflamme}`,
  `QEC/Semantics/ErrorCorrection/{CodeSupport,KnillLaflamme,KLRecovery}`. Built as library `QEC` with upstream's
  `autoImplicit=false`. The closure imports Mathlib only.
  Supplies catalogue entry QI-15 (Knill-Laflamme conditions):
  `QEC.Semantics.FiniteKrausFamily.matrixElementKnillLaflamme_iff_exists_correctingQuantumChannel`, which states that
  for a complete finite Kraus family `E` on a finite-dimensional complex Hilbert space and a code subspace `C`,
  `⟨E_i x, E_j y⟩ = c_ij ⟨x, y⟩` for all `x, y ∈ C` holds for some scalar matrix `c` iff some quantum channel
  (completely positive, trace preserving) recovers every density operator supported on `C`.
  Not copied: everything else (stabilizer and CSS codes, magic-state distillation, examples with `native_decide`).
- Build: 9/9 modules, 0 errors after the changes below. 0 `sorry`, 0 `axiom`, 0 `native_decide` in the copied files,
  upstream and after the port. `#print axioms` of
  `matrixElementKnillLaflamme_iff_exists_correctingQuantumChannel` and
  `sameSpaceKnillLaflammeCriterion_iff_exists_finiteKrausCorrectable`: `[propext, Classical.choice, Quot.sound]`.

## Changes against upstream (5 files)

All changes are proof repairs for the newer Mathlib; no statement or definition was changed.

| File | Cause | Change |
|---|---|---|
| `QEC/Semantics/Core/Definitions.lean` (`scalarMatrix_quadratic_eq_block`) | `simp` no longer distributes `inner` over sums and scalars and reorders the quadruple sum | Replaced the closing `simp [...]` with `simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ...]`, two `Finset.sum_congr`, `Finset.mul_sum` and `ring` |
| `QEC/Semantics/Core/Definitions.lean` (`partialTraceRightRaw_trace_preserving`, `partialTraceRightRaw_split_eq_compression_split`) | `dualTensorHomEquiv` is now `LinearEquiv.ofBijective` and is not unfolded by `simp`; the new simp lemma `toLinearMap_dualDistribEquiv` rewrites the hypothesis but not the goal | Added `have hE : ∀ y, eC y = dualTensorHom Complex _ _ y := fun _ => rfl` to the `simpa` set and removed `TensorProduct.toLinearMap_dualDistribEquiv` from it |
| `QEC/Semantics/Core/Definitions.lean` (`partialTraceRightRaw_completely_positive`) | `sum_inner` is no longer a `simp` lemma | Added `sum_inner` to the `simp` set |
| `QEC/Semantics/Channels/Choi.lean` | `inner_smul_left` is no longer applied by `simp` | Added `inner_smul_left, mul_comm` to the `simp` set |
| `QEC/Semantics/ErrorCorrection/KnillLaflamme.lean` (two proofs) | `inner_smul_right` is no longer applied by `simp` | Added `inner_smul_right` to two `simp` sets |
| `QEC/Semantics/Channels/KrausKnillLaflamme.lean` (three proofs) | as above | Added `inner_smul_left`/`inner_smul_right` to three `simp` sets |
| `QEC/Semantics/ErrorCorrection/KLRecovery.lean` (three proofs) | `sum_inner`, `inner_smul_left`, `inner_smul_right` are no longer applied by `simp` | Added them to three `simp`/`simpa` sets |

Deprecation and linter warnings (`if_pos`, `if_neg`, unused simp arguments) are left.
