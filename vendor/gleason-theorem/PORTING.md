# gleason-theorem-lean, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/markkasaurus/gleason-theorem-lean, commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`
  (2026-07-10), Lean v4.26.0 / Mathlib `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. Apache-2.0 (`LICENSE`, `NOTICE`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". Entry modules:
  `Gleason.Finite.Theorem` (QA-10, exact: `ClassicalGleason.finite_gleason_statement_from_oscillation`) and
  `GleasonVerification` / `Gleason.Separable.Theorem` (the separable, countably additive generalisation
  `ClassicalGleason.Separable.gleason_theorem_separable`, real and complex).
- Copied: the import closure of `GleasonVerification` and `Gleason.Finite.Theorem`: 291 modules
  (`GleasonStatement.lean`, `GleasonVerification.lean`, `Gleason/**` and `SphericalHarmonics/**`; the finite theorem
  alone needs 273 of them), plus `LICENSE` and `NOTICE`. Not copied: the umbrella modules `Gleason.lean` and
  `SphericalHarmonics.lean`, `Verification/` (incl. `Verification/Axioms.lean`), `docs/`, `scripts/`, `README*`,
  `CONTRIBUTING*`, `CITATION.cff` and the build files (`lakefile.lean`, `lake-manifest.json`, `lean-toolchain`).
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (a jump from v4.26.0). Upstream's options kept: its seven
  `-Dlinter.…=false` flags (`unnecessarySimpa`, `unusedSectionVars`, `unusedVariables`, `unusedSimpArgs`,
  `unusedTactic`, `unreachableTactic`, `unnecessarySeqFocus`) go in `moreLeanArgs`.
- Workspace target `Gleason`: `srcDir = "vendor/gleason-theorem"`, `roots = ["GleasonVerification",
  "Gleason.Finite.Theorem"]`, `globs = ["GleasonStatement", "GleasonVerification", "Gleason.+",
  "SphericalHarmonics.+"]` (the globs are needed so that Lake resolves the local imports).
- Build result: 291/291 modules built (`lake build`: "Build completed successfully (18937 jobs)", Mathlib
  included), 0 failures, 0 `declaration uses 'sorry'`. No `sorry`, `admit`, `axiom`, `native_decide` or
  `implemented_by` in the sources (none upstream either); the 28 `maxHeartbeats` settings are upstream's, unchanged
  in place and value. `#print axioms` for both `ClassicalGleason.finite_gleason_statement_from_oscillation` and
  `ClassicalGleason.Separable.gleason_theorem_separable`: `[propext, Classical.choice, Quot.sound]`.
  Statement files `Gleason/Finite/Statement.lean`, `Gleason/Finite/Theorem.lean`, `Gleason/Separable/Theorem.lean`
  and `GleasonVerification.lean` are byte-identical to upstream; `GleasonStatement.lean` changes only by an explicit
  coercion (row below). Remaining warnings are deprecations, unused simp arguments and style linters, left as
  upstream wrote them. Porting loop: 79 `lake build` rounds plus standalone `lake env lean` checks, 2026-12-12
  21:54–23:57. 124 of the 291 files changed.

Mathlib/Lean changes behind the edits:
(A) Mathlib modules moved or no longer imported transitively: `Mathlib.Topology.Algebra.Module.LinearMap` →
`Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic`; `Complex.finrank_real_complex` needs
`Mathlib.LinearAlgebra.Complex.FiniteDimensional`.
(B) Renamed or removed names: `Finset.sum_eq_add_sum_diff_singleton` → `Finset.sum_eq_add_sum_sdiff_singleton_of_mem`;
`EuclideanSpace.norm_single` → `PiLp.norm_single`; `Polynomial.finset_sum_coeff` → `finsetSum_coeff`,
`Polynomial.eval_finset_sum` → `eval_finsetSum`, `intervalIntegral.integral_finset_sum` → `integral_finsetSum`;
`Set.restrict` is deprecated for `Set.domRestrict`, and the `simp` lemmas (and `continuousOn_iff_continuous_…`)
now produce `domRestrict`.
(C) `simpa … using h` now closes the final goal only up to reducible transparency ("Type mismatch: After
simplification"). `using! h` restores the old default-transparency check; this is the bulk of the edits and
changes no statement.
(D) `simp` no longer expands `inner` over `+`, `-` and scalar multiples in these goals. Files whose `simp` calls
relied on it get a local attribute right after the imports:
`attribute [local simp] inner_add_left inner_add_right inner_sub_left inner_sub_right inner_smul_left
inner_smul_right inner_smul_left_eq_smul inner_smul_right_eq_smul`; a few single sites use `rw`/an explicit lemma.
(E) Coercions from `→L`, `→ₗᵢ`, `subtypeL` and `≃ₜ` to `→ₗ`/`C(_, _)` are no longer inserted inside
`LinearMap.range/ker`, `Submodule.map/comap` and `ContinuousMap.comp` (the semilinear `σ` stays a metavariable).
The coercion is written explicitly, e.g. `LinearMap.range (P.1 : H →ₗ[𝕜] H)`; this elaborates to the term upstream
got implicitly.
(F) The Laplacian notation `Δ` is now scoped: `open … Laplacian`.
(G) `MvPolynomial` is now built on `AddMonoidAlgebra`: `MvPolynomial.coeff m p` → `p.coeff m` (argument order),
`basisMonomials.repr` is `coeffLinearEquiv`, `restrictSupport`/`AddMonoidAlgebra.supported` replace
`Finsupp.supported`, `bind₁` is deprecated for `aeval` and `simp` keeps the two apart.
(H) `Continuous.smul/add/mul` now state continuity of the Pi-valued function (`f • g`); `.fun_smul/.fun_add/.fun_mul`
give the pointwise form upstream relied on.
(I) Tactic behaviour: `convert … using 1` no longer closes `rfl` goals such as `bind₁ f p = aeval f p` or
`X ⟨0, _⟩ = X 0` (a `rfl` is added); `ring_nf` or `simp` now close some goals outright, so a trailing tactic that
then fails with "No goals" is removed.
(J) Instance unification on subtypes of `C(X, ℝ)` (e.g. `sector n`, `evenBounded…Submodule N`): the compact-open/
subtype instances no longer unify with the normed ones when the scalar field or the space is still a metavariable,
so instance search and elaboration fail or time out. Fixes give the implicit arguments explicitly
(`(𝕜 := ℝ)`, `(E := …)`, `(f := …)`), state an intermediate `have` before `refine`, or add a local
`CompleteSpace` from `FiniteDimensional.completeSpace` (no longer an instance). One file adds an `instance` equal to
`ContinuousLinearMap.hasOpNorm` with explicit arguments, plus a `0 ≤ ‖·‖` helper lemma; no heartbeat limit is raised.
(K) Other `simp`-set changes: `ContinuousMap.coeFnLinearMap_apply` is deprecated and no longer `@[simp]`;
`ContinuousMap.coe_mk` and the `LinearEquiv.ofBijective` cancellation lemmas no longer fire on some unfolded
definitions; `OrthonormalBasis.prod_apply` no longer fires on `complexRealBasis` (`Unique.fintype` vs
`Fin.fintype 1`). Fixed with local `rfl` lemmas for the applications, explicit lemma arguments, or by hand.
(L) Signature changes: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` takes `(s := …)` and `s ∈ 𝓝 x₀` instead of
`ε`; `taylor_mean_remainder_lagrange_iteratedDeriv` takes `x₀ ≠ x` and uses `uIcc`/`uIoo`;
`ContDiffAt.differentiableAt` takes `n ≠ 0`; `iteratedDeriv_const_mul` takes the constant first; the
`Nat.strong_induction_on` case is named `ind`.
(M) Elaboration: `dsimp [K]` leaves `K.addCommMonoid` in `Module.finrank`, so `rw` hits a motive error (`show` the
unfolded goal instead); unification no longer unfolds a `let` set to `∩` (rewrite with `Set.setOf_and` first); a
tactic block at the same column as an indented `lemma` keyword is rejected; a `def` built from noncomputable data
needs `noncomputable`.

## Changes against upstream (124 files)

| File | Cause | Change |
|---|---|---|
| `Gleason/Continuity/AlgebraicFoundation.lean` | (C), (D) | `simpa … using` → `using!` (3×); local `simp` attribute block for the basic `inner` lemmas after the imports; one `simp` list trimmed to `[hbav, hauav, hv, huv, mul_comm]` (line 130) to keep the old normal form under the local attributes |
| `Gleason/Continuity/Auxiliary/ClosedQuadratic.lean` | (C), (I), (J) | `simpa … using` → `using!` (1×); `rfl` after the `simp` that no longer unfolds `ContinuousMap.coeFnLinearMap`; `LinearMap.finiteDimensional_range (K := ℝ) (V := …) (V₂ := C(spherePoint3, ℝ))` |
| `Gleason/Continuity/Auxiliary/ContinuousEndpoint.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Continuity/Auxiliary/ContinuousWithoutIndependence.lean` | (C) | `simpa … using` → `using!` (5×) |
| `Gleason/Continuity/Auxiliary/GreatCircleContinuity.lean` | (H) | `.smul/.add` → `.fun_smul/.fun_add` |
| `Gleason/Continuity/Defect/Basic.lean` | (D) | local `simp` attribute block for the basic `inner` lemmas after the imports |
| `Gleason/Continuity/Defect/HadamardTransform.lean` | (D) | local `simp` attribute block for the basic `inner` lemmas after the imports |
| `Gleason/Continuity/Defect/NormalizedGap.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Continuity/GlobalOscillation.lean` | (B), (C), (D) | `simpa … using` → `using!` (2×); local `simp` attribute block for the basic `inner` lemmas after the imports; `s.restrict seed` → `s.domRestrict seed` (2×) |
| `Gleason/Continuity/NearInfimumOscillation.lean` | (C), (D), (H), (J), (L) | `simpa … using` → `using!` (8×); local `simp` attribute block for the basic `inner` lemmas after the imports; `by continuity` (timed out) → `by fun_prop` at one site; `.smul/.add` → `.fun_smul/.fun_add` (3 sites); `isOpen_preimage _` → `isOpen_preimage (Set.Ioi 0)` (2×); `horizontalRadius_ne_zero_of_gleasonPsiSwap_neg (x := x0)` (2×, whnf timeout otherwise) |
| `Gleason/Continuity/Theorem.lean` | (B), (C), (D), (H), (I), (K), (M) | `simpa … using` → `using!` (23×); local `simp` attribute block for the basic `inner` lemmas after the imports; `Finset.sum_eq_add_sum_diff_singleton` → `…_sdiff_singleton_of_mem` (2×); `rfl` after `simp +decide` (leftover `1 x = x`); `dsimp [sfun]` (no progress) removed; `.mul` → `.fun_mul` and `using!` → `using` in `hconst2`; `dsimp [K]`/`dsimp [S, …]` → `show Module.finrank ℂ (Submodule.span …) = 3` (rw motive error); `simp` + `ContinuousMap.coeFnLinearMap_apply`; `isOpen_preimage (Set.Ioi 0)` |
| `Gleason/Finite/Polarization/Continuity.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Finite/Polarization/LeftScalar.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Finite/ProjectionDecomposition.lean` | (B), (D) | line 232 Finset rename; line 301 `simp [inner_add_right]` → `rw [inner_add_right]` |
| `Gleason/Finite/ProjectionFrame.lean` | (C), (D) | `simpa … using` → `using!` (4×); line 65 `simp` → `rw [inner_sub_right]` |
| `Gleason/Finite/Quadratic/Bound.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Finite/Quadratic/LocalLipschitz.lean` | (D) | line 90 `simpa [this] using hcs` → `simpa [this, inner_sub_right] using hcs` |
| `Gleason/Finite/Quadratic/OrthogonalParallelogram.lean` | (D) | line 52 adds `inner_smul_left, inner_smul_right` to the `simp` list |
| `Gleason/Finite/RegularityBridge.lean` | (C), (K) | `simpa … using` → `using!` (2×); `simp [GleasonRankOne.projectionOntoSpan, hspan3]` (drop `projectionOntoSubmodule`) |
| `Gleason/Finite/TraceNormalization.lean` | (B) | Finset rename |
| `Gleason/Harmonic/Auxiliary/EquatorAverage.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Auxiliary/Exclusion.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Harmonic/Auxiliary/GlobalLowProjection.lean` | (A), (C) | `simpa … using` → `using!` (1×); import `Mathlib.Topology.Algebra.Module.LinearMap` → `…ContinuousLinearMap.Basic` |
| `Gleason/Harmonic/Auxiliary/GlobalOscillationBridge.lean` | (C), (M) | `simpa … using` → `using!` (4×); `dsimp [K]`/`dsimp [S, …]` → `show Module.finrank ℂ (Submodule.span …) = 3` (rw motive error) |
| `Gleason/Harmonic/Auxiliary/PoleAverage.lean` | (K) | `simp` + `ContinuousMap.coeFnLinearMap_apply` (deprecated, no longer `@[simp]`) |
| `Gleason/Harmonic/Auxiliary/SectorGlue.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Harmonic/Auxiliary/SingleWitness.lean` | (C), (I) | `simpa … using` → `using!` (1×); `rfl` after `convert hframe using 1` |
| `Gleason/Harmonic/Fischer/FischerAmbient.lean` | (G) | `MvPolynomial.coeff d p` → `p.coeff d` (5 sites) |
| `Gleason/Harmonic/Fischer/FischerEndomorphism.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Fischer/FischerHarmonicBridge.lean` | (C), (F), (K) | `simpa … using` → `using!` (7×); `open … Laplacian` (for `Δ`); the three `complexRealBasis_*` lemmas (from `HarmonicBWitness`) added to 4 `simp` lists; `rw [h1', h2', h0']` → `rw [h0, h1, h2]` |
| `Gleason/Harmonic/Fischer/FischerHarmonicInverse.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Fischer/FischerIterates.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Harmonic/Fischer/FischerLaplacian.lean` | (C) | `simpa … using` → `using!` (3×) |
| `Gleason/Harmonic/Fischer/FischerNorthRotation.lean` | (C), (F) | `simpa … using` → `using!` (5×); `open … Laplacian` (for `Δ`) |
| `Gleason/Harmonic/Fischer/FischerRotationGeneral.lean` | (C), (F) | `simpa … using` → `using!` (1×); `open … Laplacian` (for `Δ`) |
| `Gleason/Harmonic/GreatCircle/GreatCircleBasisGeneral.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/HighDegree/EvenBoundedLowDegree.lean` | (B) | `Polynomial.eval_finset_sum` → `eval_finsetSum` |
| `Gleason/Harmonic/HighDegree/EvenBoundedPolyDegree.lean` | (I) | `· rfl` after `convert … using 1` (`bind₁ f p = aeval f p`) |
| `Gleason/Harmonic/HighDegree/EvenBoundedProjection.lean` | (C), (J), (K) | `simpa … using` → `using!` (4×); new `instance …CLM_hasOpNorm` (= `ContinuousLinearMap.hasOpNorm` with explicit arguments; instance search no longer finds it for maps out of this submodule of `C(spherePoint3, ℝ)`); new helper `norm_…CLM_nonneg`; `le_opNorm` with explicit `𝕜 𝕜₂ E F` and `using!`; four `simpa [def] using! linearProjOfIsCompl_…` → `exact …` (the deprecated lemma now `simp`s to `True`) |
| `Gleason/Harmonic/HighDegree/EvenCoordPoly.lean` | (C), (G) | `simpa … using` → `using!` (1×); line 98: `using!` → `using` with `← MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_X_left_apply` added |
| `Gleason/Harmonic/HighDegree/EvenDensity.lean` | (C) | `simpa … using` → `using!` (3×) |
| `Gleason/Harmonic/HighDegree/EvenLowConcrete.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/HighDegree/HighEvenBoundedSquaredQuotientDegree.lean` | (B) | `finset_sum_coeff` → `finsetSum_coeff` |
| `Gleason/Harmonic/HighDegree/HighEvenClosedFinal.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/HighDegree/HighEvenInduction.lean` | (L) | `Nat.strong_induction_on` alternative `| h N ih` → `| ind N ih` |
| `Gleason/Harmonic/HighDegree/HighEvenUnionCenteredProfileGeneric.lean` | (C), (I) | `simpa … using` → `using!` (2×); trailing `simp` after a goal-closing `ring_nf` removed |
| `Gleason/Harmonic/HighDegree/HighEvenUnionClosed.lean` | (C) | `simpa … using` → `using!` (5×) |
| `Gleason/Harmonic/HighDegree/HighEvenUnionClosedPole.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Harmonic/HighDegree/HighEvenUnionNorthProfileAlmostFixed.lean` | (C), (I) | `simpa … using` → `using!` (3×); trailing `simp` after a goal-closing `ring_nf` removed |
| `Gleason/Harmonic/HighDegree/HighEvenUnionNorthZonalApprox.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/HighDegree/HighEvenUnionNorthZonalLowSquaredProfileExact.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Harmonic/HighDegree/HighEvenUnionProfilePolyApprox.lean` | (B) | `Polynomial.eval_finset_sum` → `eval_finsetSum` |
| `Gleason/Harmonic/HighDegree/HighEvenUnionReduction.lean` | (I) | `rfl` after `convert hclosedPreimage using 1` |
| `Gleason/Harmonic/HighDegree/HighEvenUnionSquaredQuotientExtension.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/HighDegree/HighEvenUnionSquaredQuotientOnPos.lean` | (C), (M) | `simpa … using` → `using!` (9×); `simp only [s, Set.setOf_and]` before 7 `refine (isClosed_le …).inter ?_` (the `let` set is no longer unfolded to `∩` by unification) |
| `Gleason/Harmonic/PoleAverage/PoleAverageL2Bound.lean` | (C), (J), (K) | `simpa … using` → `using!` (1×); `hpre`: `simp [e]` → manual cancellation (`rw [LinearEquiv.apply_symm_apply]`, `conv_lhs`, `Subtype.ext (continuousToLp_compContinuous_symm …)`); `hsmul`: `have h1 := e.symm_apply_apply ⟨f, hf⟩`, `simpa [B, Bₗ, h1] using hBu` (the `ofBijective` simp lemmas no longer fire) |
| `Gleason/Harmonic/PoleAverage/PoleAverageLift.lean` | (B), (C), (H), (J) | `simpa … using` → `using!` (7×); `Continuous.subtype_mk (f := …)` explicit (whnf timeout otherwise); `.smul/.add` → `.fun_smul/.fun_add`; `s.restrict` → `s.domRestrict` |
| `Gleason/Harmonic/Profile/LowProfileDerivatives.lean` | (C), (F), (K), (L), (M) | `simpa … using` → `using!` (5×); `open … Laplacian` (for `Δ`); `complexRealBasis_*` lemmas added to one `simp` list; `iteratedDeriv_const_mul h c` → `iteratedDeriv_const_mul c h` (6×); `  lemma iteratedDeriv_two_sq_mul_one_add_sq_pow` dedented to column 0 (its tactic block was rejected) |
| `Gleason/Harmonic/Profile/LowProfileVanishing.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Profile/SquaredProfileLowmodeAmbient.lean` | (C), (J) | `simpa … using` → `using!` (1×); `positivity` → `add_pos_of_pos_of_nonneg one_pos (norm_…CLM_nonneg hN)` (2×) |
| `Gleason/Harmonic/Profile/SquaredProfileOperator.lean` | (C), (I), (K) | `simpa … using` → `using!` (1×); `sqMulCosSelfContinuous` → `sqMulCosSelfContinuous_apply` in 3 `simp` lists; trailing `simp` after `ring_nf` removed |
| `Gleason/Harmonic/Profile/SquaredProfilePoleAverage.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Profile/SquaredProfileScaling.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Profile/SquaredQuotientScaling.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/ProjectionStability.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Rotation/RotatedHarmonic.lean` | (C), (F), (K) | `simpa … using` → `using!` (1×); `open … Laplacian` (for `Δ`); `complexRealBasis_*` lemmas added to one `simp` list |
| `Gleason/Harmonic/Rotation/RotatedSector.lean` | (C), (F) | `simpa … using` → `using!` (9×); `open … Laplacian` (for `Δ`) |
| `Gleason/Harmonic/Rotation/RotationHarmonic.lean` | (F) | `open … Laplacian` (for `Δ`) |
| `Gleason/Harmonic/Sectors/HarmonicB.lean` | (C), (F) | `simpa … using` → `using!` (13×); `open … Laplacian` (for `Δ`) |
| `Gleason/Harmonic/Sectors/HarmonicBWitness.lean` | (C), (F), (K) | `simpa … using` → `using!` (11×); `open … Laplacian` (for `Δ`); new lemmas `complexRealBasis_inl_zero/inl_one/inr_zero` (`OrthonormalBasis.prod_apply` no longer fires on `complexRealBasis`: `Unique.fintype` vs `Fin.fintype 1`), added to 3 `simp` lists |
| `Gleason/Harmonic/Sphere/S2DistinguishedSquaredQuotientNonfixed.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Sphere/S2ExceptionalSectorReduction.lean` | (E) | `comap ((sector n).subtypeL : sector n →ₗ[ℝ] C(S2, ℝ))` |
| `Gleason/Harmonic/Sphere/S2FinalWitnessReduction.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Harmonic/Sphere/S2L2Frame.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Sphere/S2L2Odd.lean` | (C), (E) | `simpa … using` → `using!` (2×); `LinearMap.ker T` → `LinearMap.ker (T : L2S2Geom →ₗ[ℝ] L2S2Geom)` (4×) |
| `Gleason/Harmonic/Sphere/S2PoleAverageExceptionalDegree.lean` | (K) | `simp` + `ContinuousMap.coeFnLinearMap_apply` |
| `Gleason/Harmonic/Sphere/S2WitnessMeridian.lean` | (C) | `simpa … using` → `using!` (3×) |
| `Gleason/Harmonic/Sphere/SphereFrame.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Sphere/SphereFrameQ02.lean` | (A), (F) | `open … Laplacian` (for `Δ`); new `import Mathlib.LinearAlgebra.Complex.FiniteDimensional` (`Complex.finrank_real_complex`) |
| `Gleason/Harmonic/Sphere/SphereSectors.lean` | (C) | `simpa … using` → `using!` (3×) |
| `Gleason/Harmonic/Sphere/SphericalBridge.lean` | (C), (E) | `simpa … using` → `using!` (2×); `f.comp spherePoint3EquivS2` → `f.comp spherePoint3EquivS2.toContinuousMap` (and `.symm`) |
| `Gleason/Harmonic/Sphere/SphericalSectorProjection.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Zonal/NorthRotation.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Zonal/NorthZonalConstraint.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Zonal/NorthZonalPolynomialOperator.lean` | (B) | `finset_sum_coeff` → `finsetSum_coeff`, `Polynomial.eval_finset_sum` → `eval_finsetSum` |
| `Gleason/Harmonic/Zonal/NorthZonalProfilePoly.lean` | (B) | `intervalIntegral.integral_finset_sum` → `integral_finsetSum` |
| `Gleason/Harmonic/Zonal/NorthZonalQuadraticRepresentation.lean` | (C) | `simpa … using` → `using!` (3×) |
| `Gleason/Harmonic/Zonal/NorthZonalReduction.lean` | (B), (J) | `s.restrict` → `s.domRestrict`; `exact Submodule.mem_comap.mp (…invariant_under_spherePrecomp e hf_mem)` (whnf timeout otherwise) |
| `Gleason/Harmonic/Zonal/NorthZonalSectorStruct.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Harmonic/Zonal/NorthZonalSquaredFactor.lean` | (C), (L) | `simpa … using` → `using!` (2×); `ContDiffAt.differentiableAt` now takes `n ≠ 0`: `(by norm_num : (1 : WithTop ℕ∞) ≤ 2)` → `(by norm_num)` |
| `Gleason/Harmonic/Zonal/NorthZonalSquaredFactorBridge.lean` | (B), (C), (L), (M) | `simpa … using` → `using!` (5×); `(by norm_num [halfRadius])` → `(show (0 : ℝ) < halfRadius by unfold halfRadius; norm_num)`; `taylor_mean_remainder_lagrange_iteratedDeriv` now uses `x₀ ≠ x` and `uIcc`/`uIoo`: pass `hzpos.ne`, `(by rwa [Set.uIcc_of_le hzpos.le])`, then rewrite `hx'`, `hrem` with `uIoo_of_le`/`uIcc_of_le`; `unitIcc.restrict` → `unitIcc.domRestrict` |
| `Gleason/Harmonic/Zonal/NorthZonalSquaredProfileDynamics.lean` | (J) | `ContinuousMap.norm_le_of_nonempty (α := Set.Icc (0 : ℝ) 1) (E := ℝ) …` stated as `have key` first, then `refine key.2 ?_` (whnf timeout inside `refine`; no heartbeat change) |
| `Gleason/Harmonic/Zonal/NorthZonalSquaredProfileFixedPolynomial.lean` | (B) | `finset_sum_coeff`, `eval_finset_sum`, `integral_finset_sum` → `finsetSum` forms |
| `Gleason/Harmonic/Zonal/NorthZonalSquaredQuotientFixedContinuous.lean` | (B) | Finset rename |
| `Gleason/Harmonic/Zonal/NorthZonalSquaredQuotientOperator.lean` | (B), (C), (K) | `simpa … using` → `using!` (1×); new `rfl` lemma `sqMulCosSelfContinuous_apply` used in 3 `simp` lists in place of the definition (`ContinuousMap.coe_mk` no longer fires); `finsetSum` renames |
| `Gleason/Separable/BasisDecomposition.lean` | (E) | `LinearMap.range P.1` → `LinearMap.range (P.1 : H →ₗ[𝕜] H)` |
| `Gleason/Separable/ComplexOperator.lean` | (C) | `simpa … using` → `using!` (1×) |
| `Gleason/Separable/ComplexTrace.lean` | (C), (E) | `simpa … using` → `using!` (2×); `LinearMap.range P.1` → `LinearMap.range (P.1 : H →ₗ[ℂ] H)` |
| `Gleason/Separable/FiniteRestriction.lean` | (E) | `range_extendOperator`: both `LinearMap.range` arguments ascribed to `→ₗ[ℂ]` |
| `Gleason/Separable/ProjectionMeasure.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Separable/RankOneTrace.lean` | (E) | `LinearMap.range P.1` → `LinearMap.range (P.1 : H →ₗ[𝕜] H)` |
| `Gleason/Separable/RealLocalQuadratic.lean` | (I) | trailing `exact LinearIsometry.equivRange_apply_coe e _` after a goal-closing `simp` removed |
| `Gleason/Separable/RealOperator.lean` | (C) | `simpa … using` → `using!` (2×) |
| `Gleason/Separable/RealTrace.lean` | (C), (E) | `simpa … using` → `using!` (1×); `LinearMap.range P.1` → `LinearMap.range (P.1 : H →ₗ[ℝ] H)` |
| `GleasonStatement.lean` | (E) | `HasProjectionTrace`: `LinearMap.range P.1` → `LinearMap.range (P.1 : H →ₗ[𝕜] H)` (3×); the same term as upstream elaborated, written with the coercion explicit |
| `SphericalHarmonics/CyclicIrreducibility.lean` | (E) | `comap ((sectorL2 n).subtypeL : sectorL2 n →ₗ[ℝ] L2S2Geom)` |
| `SphericalHarmonics/CyclicLineCriterion.lean` | (C), (K) | `simpa … using` → `using!` (1×); `simp [Rotation.toSphereEquiv, Rotation.toSphere]` → `rfl`; `simpa [sectorCompL2Rotation] using …` → `exact compL2Rotation_mul_apply …` |
| `SphericalHarmonics/CyclicSchur.lean` | (C) | `simpa … using` → `using!` (1×) |
| `SphericalHarmonics/EquivariantKernel.lean` | (E), (M) | `noncomputable def closedKer`; `LinearMap.ker (T : L2S2Geom →ₗ[ℝ] L2S2Geom)` |
| `SphericalHarmonics/Fischer.lean` | (C), (G) | `simpa … using` → `using!` (2×); `MvPolynomial.coeff a p` → `p.coeff a` (24 sites); `fischer_eq_sum`: `rw [Module.Basis.constr_apply, MvPolynomial.basisMonomials, Finsupp.sum]`; `Module.Finite` instance: `e` targets `MvPolynomial.restrictSupport ℝ s` |
| `SphericalHarmonics/GeometricInvariant.lean` | (C), (E) | `simpa … using` → `using!` (1×); `hmap`: `Submodule.map (Rotation.compL2Rotation (𝕜 := ℝ) ρ : L2S2Geom →ₗ[ℝ] L2S2Geom)` |
| `SphericalHarmonics/Geometry.lean` | (B) | `EuclideanSpace.norm_single` → `PiLp.norm_single` |
| `SphericalHarmonics/LowDegree.lean` | (G) | `MvPolynomial.coeff a p` → `p.coeff a` (8 sites) |
| `SphericalHarmonics/NorthAxisAverageSector.lean` | (J) | `haveI : CompleteSpace (sector n)`; `intervalIntegral_comp_comm (𝕜 := ℝ)`; `rw … ; rfl` → `rw [map_smul]; exact congrArg _ (….symm)` |
| `SphericalHarmonics/NorthFixedDimension.lean` | (C), (G) | `simpa … using` → `using!` (2×); `MvPolynomial.coeff a p` → `p.coeff a` (61 sites) |
| `SphericalHarmonics/Orthogonality.lean` | (I) | `ring_nf` after a goal-closing `simp` in `laplacian_angularDeriv` removed |
| `SphericalHarmonics/Polynomial.lean` | (C) | `simpa … using` → `using!` (4×) |
| `SphericalHarmonics/RotationInvariant.lean` | (C), (E) | `simpa … using` → `using!` (1×); `hmap`: `Submodule.map (Rotation.compL2Rotation (𝕜 := ℝ) ρ : Lp … →ₗ[ℝ] Lp …)` |
| `SphericalHarmonics/SectorDimension.lean` | (C), (G) | `simpa … using` → `using!` (1×); `Finsupp.supported`/`supportedEquivFinsupp` → `AddMonoidAlgebra.supported`/`supportedEquivFinsupp` |
| `SphericalHarmonics/SectorOrthogonality.lean` | (C), (I), (L) | `simpa … using` → `using!` (15×); `hasDerivAt_integral_of_dominated_loc_of_deriv_le`: `(ε := 1) (by norm_num)` → `(s := Metric.ball 0 1) (Metric.ball_mem_nhds _ (by norm_num))` (3×); `· rfl` after 3 `convert … using 1` |
| `SphericalHarmonics/SectorProjectionInvariant.lean` | (C), (L) | `simpa … using` → `using!` (23×); `(ε := 1)` → `(s := Metric.ball t₀ 1) (Metric.ball_mem_nhds _ (by norm_num))` (3×) |
| `SphericalHarmonics/Zonal.lean` | (C) | `simpa … using` → `using!` (2×) |
| `SphericalHarmonics/ZonalFixed.lean` | (B), (C), (J) | `simpa … using` → `using!` (2×); `s.restrict` → `s.domRestrict`; `haveI : CompleteSpace W` and `CompleteSpace (sector n)` (no longer instances); `Convex.set_average_mem (E := sector n) (μ := volume) (s := …) (t := …) (f := G)` (timeout otherwise); `intervalIntegral_comp_comm (𝕜 := ℝ)` closed by `exact congrArg _ (….symm)` |
| `SphericalHarmonics/ZonalHit.lean` | (C), (E) | `simpa … using` → `using!` (1×); `comap ((sector n).subtypeL : sector n →ₗ[ℝ] C(S2, ℝ))` |


Regenerate the diff (upstream checkout at the commit above in `src/gleason-theorem-lean`):

    for f in $(cd vendor/gleason-theorem && find . -name '*.lean'); do
      diff -u src/gleason-theorem-lean/$f vendor/gleason-theorem/$f; done
