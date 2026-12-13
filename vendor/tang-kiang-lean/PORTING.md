# tang-kiang-lean, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/libinchen-research/tang-kiang-lean, commit `442b8ff4cf710d4d11b888bc5b9611f95e4d8aa8`
  (2026-12-06), Lean v4.15.0 / Mathlib v4.15.0 (`9837ca9d65d9de6fad1ef4381750ca688774e608`). Apache-2.0 (`LICENSE`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". Entry modules
  (exact or partial matches): `TangKiang.Polyene` and `TangKiang.PolyeneLevels` (CG-02, exact for chains:
  `charpoly_pathMat`, `g_eq_prod`), `TangKiang.Electrocyclic` (CG-02 partial: `charpoly_cycMat`, `tang1975_eq5`),
  `TangKiang.Polycondensation`, `TangKiang.Curing1989`, `TangKiang.Polyaddition` (PS-01 partial: `flory_solves`,
  `Mn_eq`, `Mw_eq`, `eq23`, `gel_range`).
- Copied: the import closure of those modules (8 files: `TangKiang/{Curing1989,Electrocyclic,Polyaddition,
  Polycondensation,Polyene,PolyeneLevels,Theorem1,Theorem2}.lean`), and `LICENSE`. Not copied: the other 3 modules
  (`Theorem3` (CG-05 related only), `Curing1989Scaling`, `Audit`), the umbrella `TangKiang.lean`, `papers/`,
  `scripts/`, `README*.md`, `CITATION.cff` and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (a jump from v4.15.0). Default options, as upstream.
- Workspace target `TangKiang`: explicit `roots`, the 8 modules above.
- Build result: 8/8 modules built, 0 failures, 0 `declaration uses 'sorry'`, no `axiom` declarations, no
  `native_decide`, no `maxHeartbeats` settings. Remaining warnings are deprecations, unused simp arguments and
  style linters, left as upstream wrote them. Porting loop: 5 builds plus standalone `lake env lean` checks,
  17:03–17:17.

Mathlib/Lean changes behind the edits:
(A) Mathlib modules moved: `Mathlib.Data.Real.Sqrt` → `Mathlib.Analysis.Real.Sqrt`,
`Mathlib.MeasureTheory.Integral.FundThmCalculus` → `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`;
`HasDerivAt.sinh/cosh` and `Real.sinh_nonneg_iff` now live in `Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp`;
`linear_combination` is no longer imported transitively.
(B) Renamed or removed names: `∑ x in s, f` syntax → `∑ x ∈ s, f`; `intervalIntegral.integral_finset_sum` →
`intervalIntegral.integral_finsetSum`; `Finset.not_mem_empty` → `Finset.notMem_empty`; `HasDerivAt.sum` now
yields a derivative of a `Finset` sum of functions (`HasDerivAt.fun_sum` gives the pointwise form);
`Matrix.one_apply` is `protected`.
(C) `field_simp` was rewritten: it now closes goals that upstream finished with `ring` (the `ring` is removed),
normalises to a different form (so `linear_combination h` needs a different coefficient, or the result needs
`ring_nf`/`linarith` instead of upstream's case split), and does not cancel a denominator unless a hypothesis
`d ≠ 0` for that exact normal form is in context.
(D) `HasDerivAt.pow/neg/add/sub` now state the derivative of the Pi-valued function (`(f ^ n) x`, `(-f) x`,
`(f + g) x`), so `Pi.pow_apply`, `Pi.neg_apply`, `Pi.add_apply`, `Pi.sub_apply` must be simplified first.
(E) `simp` changes: `simp only at h` with no lemmas no longer beta-reduces (it made no progress; the following
`tauto` works alone); `simp` now rewrites `N.submatrix Subtype.val Subtype.val` to `toBlock`; `Equiv.coe_fn_mk`
no longer fires on an unfolded `where`-defined `Equiv` (a local `rfl` lemma for the coercion is used instead);
a `set` variable is not unfolded by `simp [hu]` inside a hypothesis used as a simp lemma.

## Changes against upstream (8 files)

| File | Cause | Change |
|---|---|---|
| `TangKiang/Theorem1.lean` | (E) | line 115: `simp at hperm` → `simp at hperm ⊢` (both sides get the new `toBlock` form); line 221: `(by simp only at hi hj; tauto)` → `(by tauto)` |
| `TangKiang/Theorem2.lean` | (B) | line 61: `one_apply` → `Matrix.one_apply` in the `simp` list |
| `TangKiang/Polyene.lean` | (E) | line 91: `(by simp only at hi hj; tauto)` → `(by tauto)`; before the `simp only` at line 98: `have he : ∀ k, ((eDropLast n k : …) : Fin (n + 2)) = k.castSucc := fun _ => rfl`, and `eDropLast, Equiv.coe_fn_mk` → `he` in that `simp only` |
| `TangKiang/PolyeneLevels.lean` | (C) | `root_injOn`: after `field_simp at this`, the case split `rcases this with h \| h; exact_mod_cast h; exact absurd h pi_ne_zero` → `linarith` (`field_simp` now cancels `π` itself) |
| `TangKiang/Electrocyclic.lean` | (A), (B), (E) | new `import Mathlib.Tactic.LinearCombination`; `(by simp only at hi hj; tauto)` → `(by tauto)`; the same `he` lemma for `eDropLast k` replacing `eDropLast, Equiv.coe_fn_mk`; `simp [hu, hd]` → `simp [hd]`; `one_apply` → `Matrix.one_apply`; `Finset.not_mem_empty` → `Finset.notMem_empty` |
| `TangKiang/Curing1989.lean` | (C), (D) | `eq9_10_11`: `linear_combination h4` → `linear_combination Y ^ (b + 1) * h4`, `linear_combination h6` → `linear_combination X ^ (a + 1) * h6`; line 171: add `Pi.pow_apply` to `simp only … at hu hv`; `eq23`: `rw [h22]; field_simp` → `rw [h22]; exact div_mul_cancel₀ _ hden`; `D_deriv_ba`: add `Pi.sub_apply, Pi.pow_apply` to the final `simp only`; `recursion_closure`: drop `ring` after `field_simp` in the zero case, add `Pi.pow_apply` to `simp only [Nat.add_sub_cancel]` in the succ case |
| `TangKiang/Polycondensation.lean` | (A), (B), (C), (D) | new `import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp`; `hasSum_sq_mul_geom`/`hasSum_cube_mul_geom`: `linear_combination hq` → `linear_combination (1 - p) * hq` / `(1 - p) ^ 3 * hq`; `∑ j in` → `∑ j ∈` (2×); `flory_solves`: add `Pi.pow_apply` to `simp only`; `ring` after a goal-closing `field_simp` removed in `hasSum_flory`, `hasSum_flory_tail`, `Mn_eq`, `Mw_eq`, `Mz_eq`, `rhs_form`, `sol30`, `sol18` (upstream lines 103, 115, 231, 238, 245, 321, 407, 485), and `field_simp; ring` → `field_simp` in `sol35` and `sol30` (upstream lines 349, 354, 392, 397); `equilibrium_ratios`: `have hb0 : b ≠ 0 := hb.ne'`, and `ring` → `ring_nf; field_simp` in both parts; `hasDerivAt_ratio`: `simp only [Pi.add_apply]` before `ring`; `sol35_init`: add `zero_add, mul_one` to the `simp only` |
| `TangKiang/Polyaddition.lean` | (A), (B), (C), (D) | imports `Mathlib.Data.Real.Sqrt` → `Mathlib.Analysis.Real.Sqrt`, `Mathlib.MeasureTheory.Integral.FundThmCalculus` → `…IntervalIntegral.FundThmCalculus`; `∑ … in` → `∑ … ∈` (9×); `eq5` and the `Fsum_deriv_succ` step: `ring` after `field_simp` removed; `intervalIntegral.integral_finset_sum` → `integral_finsetSum`; `HasDerivAt.sum hterm` → `HasDerivAt.fun_sum hterm`; `eq15`, `eq16`, `eq34`: `simp only [Pi.neg_apply]` before the closing step; `eq30`: `simp only [Pi.neg_apply, Pi.pow_apply]` after `congr_deriv`; `eq48_50`: `hD'` moved before `hw`, and in the last two parts the denominator is rewritten to the `hD'` form and generalized (`generalize hDg : … = D at hD' ⊢`, then `field_simp`, `rw [← hDg]`, `ring`) |

Regenerate the diff (upstream checkout at the commit above in `src/tang-kiang-lean`):

    for f in $(cd vendor/tang-kiang-lean && find TangKiang -name '*.lean'); do
      diff -u src/tang-kiang-lean/$f vendor/tang-kiang-lean/$f; done
