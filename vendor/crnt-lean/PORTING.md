# crnt-lean, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/marpaia/crnt-lean, commit `7386777488a41efd92e6abc2bccf889fb611660e`
  (2026-11-03), Lean v4.34.0 / Mathlib v4.34.0 (`5ed2965256430c3649e86755f9576b54eca72435`). MIT (`LICENSE`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". Entry modules
  (exact or partial matches):
  - KN-06: `CRNT.Theorems.DeficiencyZero.Existence` (`deficiencyZeroTheorem`), `CRNT.Theorems.DeficiencyOne.Uniqueness`
    (`deficiencyOneUniqueness`), `CRNT.Theorems.DeficiencyOne.Existence`, `CRNT.Theorems.DeficiencyOne.ExistenceDynamical`
  - KN-05: `CRNT.Theorems.DeficiencyZero.HornCharacterization`, `CRNT.Equilibria.QuasiThermostatic`
  - KN-04: `CRNT.Equilibria.WegscheiderConverse`
  - KN-10: `CRNT.Multistationarity.GaleNikaidoUniv`
  - KN-07 (partial): `CRNT.Dynamics.GACNoCriticalSiphon`, `CRNT.Dynamics.SingleLinkageGAC`, `CRNT.Dynamics.GACLowRank`,
    `CRNT.Dynamics.FirstOrderGAC`
  - KN-13: `CRNT.Stochastic.DeficiencyZeroStochastic`, `CRNT.Stochastic.ProductFormGeometric`
  - FD-02 (partial): `CRNT.Decision.IsCriticalSiphonDecidable`, `CRNT.Dynamics.GordanAlternative`
  - KN-08 (partial): `CRNT.Dynamics.MichaelisMenten`, `CRNT.Dynamics.TikhonovLocal`, `CRNT.Dynamics.FenichelReductionPrinciple`
- Copied: the import closure of those 19 modules (316 files under `CRNT/`, all inside the upstream `CRNT` umbrella's
  closure), and `LICENSE`. Not copied: the other 902 files of `CRNT/`, `CRNT.lean`, `CRNTFrontier.lean`,
  `Analyze.lean`, `Scaffold/`, `test/`, `tools/`, `scripts/`, `research/`, `tasks/`, `docs/`, the Markdown notes,
  `CITATION.cff` and build files.
- `CRNT/Decision/DeficiencyZeroTactic.lean` was read before building: its `unsafe` `evalExpr` evaluates only pure
  `Nat` / `Option (List Nat × List Nat)` expressions; no file in the copied closure does IO.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. Upstream `maxHeartbeats` settings
  (`IsCriticalSiphonDecidable.lean:52`, `ComplexBalanceLinearStability.lean:960`, both 1000000) are kept unchanged;
  no limit was raised.
- Workspace target `CRNT`: explicit `roots`, the 316 modules of the closure.
- Build result: 316/316 modules built, 0 failures, 0 `declaration uses 'sorry'`, no `axiom` declarations,
  no `native_decide`. Remaining warnings are deprecations and style linters, left as upstream wrote them.
  Porting loop: 7 builds, 16:46–17:01 (on top of earlier umbrella compilation that was reused from cache).
- `#print axioms` (scratch file, not vendored): `Network.deficiencyZeroTheorem`, `Network.forall_complexBalanced_iff`,
  `Network.deficiencyOneUniqueness`, `Network.satisfiesWegscheider_iff_exists_positive_reactionwiseDetailedBalanced`,
  `Network.exists_productPoisson_invariant_of_deficiencyZero`, `injOn_of_pmatrix_fderiv` each depend only on
  `[propext, Classical.choice, Quot.sound]`.

Mathlib/Lean changes behind the edits:
(A) `Matrix.rank` is now `cRank.toNat`, so `Matrix.rank A` is no longer definitionally
`finrank (range A.mulVecLin)` by `rfl`/`show`. The lemma `Matrix.finrank_range_mulVecLin` is used instead.
(B) `Nat.strong_induction_on`'s case is now named `ind` (was `h`).
(C) `contDiff_apply 𝕜 F i` now takes a family `F : ι → Type`; `ℝ` becomes `fun _ => ℝ`.
(D) The code generator rejects a computable `def` that uses a noncomputable definition; `noncomputable` added.
(E) `continuous_finset_sum` / `continuousOn_finset_sum` were renamed `continuous_finsetSum` / `continuousOn_finsetSum`
(the deprecated aliases are gone).
(F) After `apply`/`refine`/`exact` with a higher-order pattern, the unifier now unfolds `Finset.sum`, real
arithmetic or a definition into `Quot.lift`/`Real.ofCauchy` forms, or times out in `whnf`. Fixes give the
function explicitly (`(f := …)`, `(g := …)`), restate the goal with `show`, or elaborate the term in a `have`
first (`rw [Function.comp_def] at h` for compositions).
(G) Other elaboration changes: a binder type is no longer inferred in `isClosed_biInter (fun f _ => …)` over a
`List` membership; `simp` with `and_comm`/`and_left_comm` times out in AC ordering; `Neg (Set E)` needs the
`Pointwise` scope.

## Changes against upstream (18 files)

| File | Cause | Change |
|---|---|---|
| `CRNT/Deficiency/KernelDimension.lean` | (A) | line 175: `rfl` → `exact Matrix.finrank_range_mulVecLin _`; line 346: `:= rfl` → `:= Matrix.finrank_range_mulVecLin _` |
| `CRNT/Dynamics/FenichelPersistenceContracting.lean` | (F) | `contractOp_apply`: add `Pi.smul_apply` to the `simp only` list |
| `CRNT/Dynamics/MassActionField.lean` | (C) | line 46: `contDiff_apply ℝ ℝ s'` → `contDiff_apply ℝ (fun _ => ℝ) s'` |
| `CRNT/Equilibria/ComplexBalanceLinearStability.lean` | (E), (F) | `continuous_finset_sum` → `continuous_finsetSum` (lines 651, 660, 691); `continuous_stoichDissipation`: `refine Continuous.mul (g := fun h => (massActionJacobian κ x).mulVec h s) …` |
| `CRNT/Equilibria/DetailedBalanceToric.lean` | (F) | after `apply Real.log_injOn_pos …`: `show Real.log (N.massActionRate κ r x) = Real.log (N.massActionRate κ (ρ.rev r) x)` |
| `CRNT/Equilibria/TreeConstants.lean` | (B) | line 1137: `\| h n ih` → `\| ind n ih` |
| `CRNT/Equilibria/Wegscheider.lean` | (F) | same `show` as in `DetailedBalanceToric` after `apply Real.log_injOn_pos …` |
| `CRNT/Geometry/FanRefinement.lean` | (B), (D), (G) | line 750: `\| h n ih` → `\| ind n ih`; `noncomputable def` for `oneBitFanFaceTaskPatch`, `euclideanHyperplaneArrangementBaseTile`, `euclideanProperConeBaseTile`, `euclideanProperConeSmallTilePairBaseTile`, `euclideanProperConeMixedTileBaseTile`; `open scoped Pointwise in` before `negatedProperCone_hasDualFG` |
| `CRNT/Geometry/LogProjectiveSmoothSection.lean` | (F) | `contDiff_sectionEquation` and `contDiffAt_positiveSectionPoint`: final `exact X.comp Y` → `have h := X.comp Y; rw [Function.comp_def] at h; exact h` (whnf timeout) |
| `CRNT/Geometry/SmoothBarrierGluing.lean` | (F) | `smoothWallList_eq_of_perm`: `exact list_perm_sum_eq (hperm.map …)` → `have h := hperm.map …; exact list_perm_sum_eq h` (whnf timeout) |
| `CRNT/Geometry/ToricFan.lean` | (D) | `noncomputable def toricGenerators` |
| `CRNT/Geometry/ZeroSeparatingCurve2D.lean` | (G) | `isClosed_polyRegion`: `isClosed_biInter (fun f _ => …)` → `isClosed_iInter fun f => isClosed_iInter fun _ => …` |
| `CRNT/Geometry/ZeroSeparatingInduction.lean` | (G) | `projectionFiberSubdivisionTiles_intersection_eq_over_base_intersection`: `simp [tile, mem_inter_iff, and_assoc, and_left_comm, and_comm]` → `simp only [projectionFiberSubdivisionTile, Set.mem_inter_iff, Set.mem_setOf_eq]` then `tauto` |
| `CRNT/LinearAlgebra/OrientedMatroid.lean` | (D) | `noncomputable def RealizableSignVector` |
| `CRNT/Persistence/ZeroSeparatingRegion.lean` | (E), (F) | `pathD_continuousOn`: `simp only [colD]` → `show ContinuousOn (fun s => -∑ i' ∈ range i, (β (i' + 1) - β i') * s ^ (hi i')) (Set.Ioi 0)`; `refine ContinuousOn.neg (f := fun s => ∑ …) (continuousOn_finsetSum …)` |
| `CRNT/Stochastic/MinimalSemigroup.lean` | (E), (F) | `continuous_finset_sum` → `continuous_finsetSum` (2×); `continuous_P`: `show Continuous fun t => Real.exp (-(J.q a * t)) * (if a = b then (1 : ℝ) else 0)` before `fun_prop` in the zero case, and `refine Continuous.add (f := that function) (by fun_prop) ?_` in the succ case |
| `CRNT/Stoich/Transpose.lean` | (A) | line 64: `:= rfl` → `:= by rw [← Matrix.finrank_range_mulVecLin]; rfl`; line 66: `:= rfl` → `:= (Matrix.finrank_range_mulVecLin _).symm` |
| `CRNT/Theorems/DeficiencyZero/Existence.lean` | (A) | line 78: `show Module.finrank ℝ (LinearMap.range N.stoichMatrix.mulVecLin) = _` → `rw [← Matrix.finrank_range_mulVecLin]`; lines 81, 89: `:= rfl` → `:= Matrix.finrank_range_mulVecLin _` |

Regenerate the diff (upstream checkout at the commit above in `src/crnt-lean`):

    for f in $(cd vendor/crnt-lean && find CRNT -name '*.lean'); do
      diff -u src/crnt-lean/$f vendor/crnt-lean/$f; done
