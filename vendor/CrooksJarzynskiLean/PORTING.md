# CrooksJarzynskiLean, vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/kiyo-e/CrooksJarzynskiLean, commit `b415db75eb8189544a90adb55009441d35ab5c04`
  (2026-08-30), Lean v4.32.0 / Mathlib v4.32.0 (81a5d257), Physlib `dd43e9e65791468c067d8e47222fde69951020ae`.
  Apache-2.0 (`LICENSE`).
- Copied: `CrooksJarzynski/` (87 files, i.e. all except `PhyslibBridge.lean`), `CrooksJarzynski.lean`, `LICENSE`.
  Not copied: `CrooksJarzynski/PhyslibBridge.lean` (the only file importing Physlib,
  `Physlib.StatisticalMechanics.CanonicalEnsemble.Finite`; only the umbrella imported it), `paper/`, the Markdown
  documents (`README.md`, `ARTIFACT.md`, `FORMALIZATION.md`, `PAPER.md`, ...), `CITATION.cff` and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. `autoImplicit = false`, `relaxedAutoImplicit = false` as upstream.
- Workspace target `CrooksJarzynski`: explicit `roots`, the 82 modules of the upstream umbrella's import closure
  that build. Upstream's target is the umbrella `CrooksJarzynski` (closure of 86 modules here without
  `PhyslibBridge`; `AxiomAudit.lean` and `AxiomAuditDriven.lean` are outside it).
- Excluded (copied unchanged, not built):
  - `ContinuousTimeJumpFiniteDimensional.lean` and `ContinuousTimeJumpDrivenEndpointExp.lean`: on rc2,
    `Continuation Ω 0` no longer reduces to `PUnit` during instance synthesis and `rw`, so
    `IsSFiniteKernel (Kernel.deterministic (fun _ => PUnit.unit) _)`, `MeasurableSpace (Continuation Ω 0)` and
    several `rw`/`simp` steps fail (2 + 4 errors). Not fixed within reasonable effort.
  - their dependents `ContinuousTimeJumpTwoStateInteriorTime.lean`, the umbrella `CrooksJarzynski.lean`, and the
    audit files `AxiomAudit.lean`, `AxiomAuditDriven.lean` (`#print axioms` lists, outside the umbrella).
- Build result: 82/82 target modules built (of 86 in the upstream umbrella closure), 0 failures,
  0 `declaration uses 'sorry'`, no `axiom` declarations. Remaining warnings are deprecations and style linters,
  left as upstream wrote them. Build of the 82 modules: about 15 min of compile time under `nice -n 10`; the whole
  porting loop (9 builds) took 10:28–11:21.

Mathlib/Lean changes behind most edits:
(A) `Measure.map` is redefined (a non-AE-measurable map now gives a Dirac measure), so
`IsProbabilityMeasure (μ.map f)` is an unconditional instance and the lemma `Measure.isProbabilityMeasure_map`
(which took `AEMeasurable f μ`) no longer exists. Each use is replaced by `inferInstance`, dropping its
measurability argument.
(B) `Measure.map_smul` now takes `(hf : AEMeasurable f μ)`, so `rw`/`simp` with it leaves a side goal or no
longer fires. The measurability proof is passed explicitly.
(C) The recursive type `Continuation Ω n` (and `MarkedContinuation`) no longer unfolds at instance/reducible
transparency (`Continuation Ω 0` vs `PUnit`, `Continuation Ω (n+1)` vs `Ω × Continuation Ω n`), so some `rw`,
`infer_instance` and `rfl` steps fail.
(D) For sets, `s =ᵐ[μ] t` now unfolds to `∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t` (was `=` of propositions), so
`apply propext` after `filter_upwards` fails and `change … = …` must be `change … ↔ …`.
(E) The code generator now rejects a computable `def` that uses a noncomputable definition.

## Changes against upstream (32 files)

| File | Cause | Change |
|---|---|---|
| `CrooksJarzynski.lean` | Physlib not available | removed `import CrooksJarzynski.PhyslibBridge` (line 78); the umbrella is not built (see above) |
| `CrooksJarzynski/Probability.lean` | (C) `rw [Fintype.sum_prod_type]` finds no match | `rw` → `erw` (line 143) |
| `CrooksJarzynski/MeasureProtocol.lean` | (A); (B) | `Measure.isProbabilityMeasure_map (by fun_prop)` → `inferInstance`; `Measure.map_smul` → `Measure.map_smul _ hObservable.aemeasurable` |
| `CrooksJarzynski/MeasureProtocolFinite.lean` | (A) at 2 sites; (C) `infer_instance` fails for `IsMarkovKernel (Kernel.deterministic (fun _ => PUnit.unit) _)` | the 2 lemma uses → `inferInstance`; `infer_instance` → `exact ProbabilityTheory.Kernel.isMarkovKernel_deterministic _` (line 106) |
| `CrooksJarzynski/MeasureProtocolFiniteBridge.lean` | (C) `simp` no longer applies `Kernel.deterministic_apply`, and the closing `rfl` fails | `rfl` → `erw [ProbabilityTheory.Kernel.deterministic_apply]` + `exact Measure.dirac_apply_of_mem (Set.mem_singleton _)` (in `reverseContinuationKernel_zero_singleton`) |
| `CrooksJarzynski/MeasureProtocolFiniteCrooks.lean` | (B) | `Measure.map_smul, Measure.map_smul` → each `Measure.map_smul _ (MeasurableEquiv.measurable _).aemeasurable` |
| `CrooksJarzynski/MeasureProtocolMarginals.lean` | (A) at 2 sites; (C) `rw [Measure.compProd_deterministic]` finds no match | 2 × `apply Measure.isProbabilityMeasure_map` + `exact <measurability>` → `exact inferInstance`; `rw` → `erw` (line 205) |
| `CrooksJarzynski/MeasureProtocolMarked.lean` | (A); (C) as in `MeasureProtocolFinite` | `apply Measure.isProbabilityMeasure_map` + `exact <measurability>` → `exact inferInstance`; `infer_instance` → `exact ProbabilityTheory.Kernel.isMarkovKernel_deterministic _` (line 118) |
| `CrooksJarzynski/MeasureProtocolMarkedCrooks.lean` | (A); (B) | 2 lemma uses → `inferInstance`; `Measure.map_smul` → `Measure.map_smul _ prepend.measurable.aemeasurable` |
| `CrooksJarzynski/MeasureProtocolMarkedEndpoints.lean` | (C) `rw [Measure.compProd_deterministic measurable_const]` finds no match | `rw` → `erw` (line 200) |
| `CrooksJarzynski/MeasureProtocolPaths.lean` | (A) | 2 lemma uses → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJump.lean` | (A) | 1 lemma use → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpConcatLaw.lean` | (B) at 2 sites; (E) `cutOrderedSimplexSet` uses noncomputable `joinTimesEquiv`; `rw [if_pos hmatch]` / `rw [if_neg hseam']` find no match | `Measure.map_smul` → `Measure.map_smul _ (by fun_prop : Measurable (fun x : ℝ => (H : ℝ) * x)).aemeasurable` (line 1480) and `Measure.map_smul _ (measurePreserving_coePi_restrict n).measurable.aemeasurable` (line 1585); `def` → `noncomputable def` (line 1050); the two `rw` → `simp only [hmatch, ↓reduceIte]` / `simp only [hseam', ↓reduceIte]` (lines 2442, 2456) |
| `CrooksJarzynski/ContinuousTimeJumpConcatPathLaw.lean` | (D) | removed `apply propext` (line 511) |
| `CrooksJarzynski/ContinuousTimeJumpConcatPathLawBridge.lean` | (D) | removed `apply propext` (line 66) |
| `CrooksJarzynski/ContinuousTimeJumpDriven.lean` | (A) | 2 lemma uses → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpDrivenBalance.lean` | (B) | `Measure.map_smul` → `Measure.map_smul _ JumpPath.measurable_reverse.aemeasurable` |
| `CrooksJarzynski/ContinuousTimeJumpDrivenGlobalLaw.lean` | (A) | 2 lemma uses → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpDrivenThreeStateTwoWindow.lean` | (E) `twoWindowEvent` uses noncomputable `Marked.prependEquiv`; `ENNReal.le_tsum x` no longer infers its function (it is now the general `le_tsum` for canonically ordered monoids) | `private def` → `private noncomputable def` (line 227); `ENNReal.le_tsum x` → `ENNReal.le_tsum (f := fun i : Fin 3 => …) x` with the summand written out |
| `CrooksJarzynski/ContinuousTimeJumpDrivenTwoStateComparison.lean` | (A) | 2 lemma uses → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpDrivenWindowBalance.lean` | (D) | `change (…) = (…)` → `change (…) ↔ (…)` (lines 235, 270) |
| `CrooksJarzynski/ContinuousTimeJumpFiniteGeneratorBridge.lean` | (A) | 1 lemma use → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpFiniteGeneratorPathLaw.lean` | (B); `Finset.prod_le_one` is now the ordered-monoid version without the nonnegativity argument | `← Measure.map_smul` → `← Measure.map_smul _ (Simplex.measurable_assemblePath T).aemeasurable`; `Finset.prod_le_one (fun _ _ => zero_le) fun i _ => ?_` → `Finset.prod_le_one fun i _ => ?_` (line 538) |
| `CrooksJarzynski/ContinuousTimeJumpFull.lean` | (B): the simp argument no longer fires | `simp [liftMeasure, Measure.map_smul]` → `simp [liftMeasure, Measure.map_smul _ (measurable_mk n).aemeasurable]` |
| `CrooksJarzynski/ContinuousTimeJumpHorizon.lean` | `simp` no longer reduces the coercion of the `MeasurableEquiv` literal `reverseEquiv` to `reverse` | in `map_horizonMeasure_reverse`, added `have he : (e : JumpPath Ω n → JumpPath Ω n) = reverse := rfl` and replaced `reverseEquiv`/`e` by `he` in the three `simp`/`simpa` calls |
| `CrooksJarzynski/ContinuousTimeJumpSimplex.lean` | (A) at 2 sites; (B) in a `simp` call | 2 lemma uses → `inferInstance`; `simp [reference, map_pathProbability_reverse]` → `simp [reference, Measure.map_smul _ JumpPath.measurable_reverse.aemeasurable, map_pathProbability_reverse]` (line 535) |
| `CrooksJarzynski/ContinuousTimeJumpTwoState.lean` | (A) | 1 lemma use → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpTwoStateAsymmetricFixedInitial.lean` | (D) | removed `apply propext` (lines 183, 192) |
| `CrooksJarzynski/ContinuousTimeJumpTwoStateAsymmetricJarzynski.lean` | (B) at 2 sites; `ENNReal.le_tsum 0` no longer infers its function | `← Measure.map_smul` → `← Measure.map_smul _ (Simplex.measurable_assemblePath T).aemeasurable` (line 370); `Measure.map_smul` → `Measure.map_smul _ JumpPath.measurable_reverse.aemeasurable` (line 510); `ENNReal.le_tsum 0` → `ENNReal.le_tsum (f := fun n => FullPath.liftMeasure n (forwardSectorLaw T n) {γ : FullPath State \| fullWorkWeight γ = v}) 0` |
| `CrooksJarzynski/ContinuousTimeJumpTwoStateFixedInitial.lean` | (A) | 1 lemma use → `inferInstance` |
| `CrooksJarzynski/ContinuousTimeJumpTwoStateGenerator.lean` | (A); `Matrix` is no longer unfolded to a function type by `simp`, so `(t • (show Matrix … from fun x y => generator x y)) x y` is stuck | 1 lemma use → `inferInstance`; in `smul_generator_diagonalization`, inserted `rw [show (show Matrix State State ℝ from fun x y => generator x y) = Matrix.of generator from rfl]` before `ext x y` |
| `CrooksJarzynski/ContinuousTimeJumpTwoStateSemigroup.lean` | (A) | 1 lemma use → `inferInstance` |

Deprecation and linter warnings are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
