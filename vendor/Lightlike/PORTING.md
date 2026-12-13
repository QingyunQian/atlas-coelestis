# Lightlike (catalogue subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/LightLikeProject/lightlike, branch `main`, commit
  `d1b22247ce335cbf54c73394fb6c0d606ee89295` (2026-12-10). Apache-2.0 (`LICENSE`; upstream has no NOTICE file).
- Upstream toolchain: `leanprover/lean4:v4.35.0`, Mathlib v4.35.0 (`56a00585`), Physlib `cdfa6094`.
- Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Copied: only the import closure of the modules that supply atlas catalogue entries (GR-01, GR-02, GR-05, GR-07,
  GR-11, GR-12, AC-03, AC-05, AC-09, AC-14): 77 files under `Lightlike/` (18,016 lines), listed in the workspace
  lakefile. The closure imports only Mathlib: no Physlib module is needed, so the atlas `vendor/physlib` pin does
  not matter for this subset. Not copied: the other ~3,600 upstream files, `Tasks/`, `docs/`, scripts, CI.
- Build: 77/77 modules, 0 errors. Upstream subset and port: 0 `sorry`, 0 `axiom`, 0 `native_decide`, no new
  `set_option`; the upstream ones (`maxSynthPendingDepth 3`, `synthInstance.maxHeartbeats 400000` ×2,
  `backward.isDefEq.respectTransparency false` ×6) are unchanged.

## Changes against upstream (13 files)

| File | Cause | Change |
|---|---|---|
| `Lightlike/GR/Kerr.lean` | `isOpen_kerrU`: the set `kerrU M a` is no longer unfolded to the intersection that `refine (… ).inter …` expects | insert `show IsOpen ({y \| 0 < y 1} ∩ ({y \| kerrD M a y ≠ 0} ∩ ({y \| 0 < y 2} ∩ {y \| y 2 < π})))` before the unchanged `refine` |
| `Lightlike/ODE/FlowDeriv.lean` | `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` changed argument order; the set is no longer inferred | add `(s := s ∩ ball (γ t) δ)` to the call |
| `Lightlike/Cosmology/BigBangSingularity.lean` | `Set.mem_Ioi` no longer unfolds definitionally at `isOpen_Ioi.mem_nhds ht` and at `deriv_onePlusSqrt hs` | `ht` → `Set.mem_Ioi.2 ht`; `hs` → `Set.mem_Ioi.1 hs` |
| `Lightlike/Spacetime/LieDerivation.lean` | `fderiv_apply_lieBracket` now takes the differentiability hypotheses in the order `hV hW` | `… hYd hXd` → `… hXd hYd` |
| `Lightlike/Spacetime/VariationDet.lean` | `Differentiable.fun_finset_prod` renamed | → `Differentiable.fun_finsetProd` |
| `Lightlike/Spacetime/VariationIntegral.lean` | `continuous_finset_sum` renamed (no alias) | → `continuous_finsetSum` |
| `Lightlike/Spacetime/OpenCoordMetric.lean` | `ContMDiffAt.smul` is now the generic `ContMDiffSMul` lemma; instance search for it times out (`SMul` synthesis) | `(hd i j).smul contMDiffAt_const` → `ContMDiffAt.smul (G := ℝ) (M := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hd i j) contMDiffAt_const` |
| `Lightlike/Spacetime/ChartConnection.lean` | `minSmoothness` no longer reduces by `simp [minSmoothness]` over `ℝ`; Mathlib now provides `minSmoothness_of_isRCLikeNormedField` | `simp [minSmoothness]` → `simp [minSmoothness_of_isRCLikeNormedField]` (1 place) |
| `Lightlike/Spacetime/VariationExchange.lean` | same | same (1 place) |
| `Lightlike/Spacetime/CurvatureSymmetries.lean` | same | same (5 places: lines 67, 72, 117, 121, 122) |
| `Lightlike/Spacetime/SpaceFormKilling.lean` | `hasFDerivAt_metric`: elaborating `(hasDerivAt_inv …).comp_hasFDerivAt x (hψ.pow 2)` in one step hits the 200000-heartbeat `whnf` limit (unifying `?f x` with `ψ k x ^ 2`) | split into `have hp := hψ.pow 2`, `have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-((ψ k x ^ 2) ^ 2)⁻¹) (ψ k x ^ 2) := hasDerivAt_inv (pow_ne_zero 2 hx)`, `have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := fun y : ℝ => y⁻¹) (f := fun y => ψ k y ^ 2) x hinv hp`; rest of the proof unchanged |
| `Lightlike/Spacetime/KillingOrbitChart.lean` | `isometric_spaceForm`: the term proof of `hb₂` (`psi_ne_zero_of_mem_ball k (ball_subset_ball (min_le_right _ _) (mem_ball_snd hq))`) hits the `whnf` heartbeat limit when unifying the ball centre `((0, 0) : _ × _).2` with `0` | prove `hb₂` by tactics: `intro q hq; have h1 := mem_ball_snd hq; have h2 : q.2 ∈ ball (0 : Fin 3 → ℝ) (1 / (\|k\| + 1)) := ball_subset_ball (min_le_right _ _) h1; exact psi_ne_zero_of_mem_ball k h2` |
| `Lightlike/Spacetime/KillingOrbitFLRW.lean` | same as `KillingOrbitChart.lean` (`flrw_of_killing_algebra`) | same |

No theorem statement was changed.

## Notes

- Deprecation warnings left as they are (e.g. `Mathlib.Data.Real.Basic` import, unused simp arguments).
- Upstream `docs/results.yaml` ids for the supplied results (statement and declarations as upstream lists them):
  LL-0005, LL-0150 (Schwarzschild), LL-0190/0192/0193/0212/0364 (Raychaudhuri and focusing), LL-0365 (Hawking-type
  bound), LL-0232 (divergence-free Einstein tensor), LL-0229 (Levi-Civita), LL-0176/0177 (Einstein-Hilbert first
  variation), LL-0450 (Kerr vacuum), LL-0133/0228/0330 (FLRW, de Sitter, Einstein static), LL-0221/0223/0225
  (homogeneous and isotropic implies FLRW), LL-0222/0226/0227 (Big Bang), LL-0191, LL-0360, LL-0444.

`#print axioms` (checked after the final build, multi5): all 25 headline declarations listed in the report (Schwarzschild, Kerr, Raychaudhuri, Levi-Civita, Einstein divergence, EH variation, FLRW/Friedmann, de Sitter, Big Bang, Killing-FLRW, Hawking-type bound) depend only on `[propext, Classical.choice, Quot.sound]`.
