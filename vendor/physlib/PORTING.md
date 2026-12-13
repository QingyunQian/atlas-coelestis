# Physlib (Physlib, PhyslibAlpha, QuantumInfo), vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/leanprover-community/physlib, tag `v4.36.0`, commit
  `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2` (2026-11-20), Lean v4.36.0. Apache-2.0 (`LICENSE`). This is the
  commit lean_dft pins in its `lake-manifest.json`.
- Copied: `Physlib/`, `PhyslibAlpha/`, `QuantumInfo/`, their root files, `LICENSE` and `README.md`. Not copied:
  `docs/`, `scripts/` (lint and CI executables) and the build files. PhyslibAlpha is upstream's lower-review tier;
  lean_dft imports it (`PhyslibAlpha.ProbabilisticTheory`, `PhyslibAlpha.Mathematics`).
- Built as workspace libraries `Physlib`, `PhyslibAlpha` and `QuantumInfo`, which are not default targets: `lake
  build` compiles only the modules that lean_dft, Englib and the repository's `CoelestisImports.lean` import. That
  file imports every module a catalogue entry names in `from` (2026-12-12: 37 modules); `scripts/check_catalog.py`
  fails when one is missing. The 4 files fixed for those modules are marked "(catalogue imports)" below. Englib's `Physlib.Units` import is served
  from here (it was `vendor/physlib-units/` before; those 3 files are identical to this copy).
- Ported together with lean_dft; see `../lean_dft/PORTING.md` for the build result and the notes.

## Changes against upstream (16 files)

### Physlib @ `7d983883` (physlib v4.36.0, `Physlib/`): 5 files

| File | Cause | Change |
|---|---|---|
| `Physlib/QuantumMechanics/Operators/StateObservables/IsEigenvector.lean` | the notation `→ₗ.[ℂ]` (`LinearPMap`) is no longer reached through the existing imports (parse error "expected token") | add `public import Mathlib.LinearAlgebra.LinearPMap` |
| `Physlib/QuantumMechanics/HilbertSpaces/SpaceD/SchwartzSubmodule.lean` | `SchwartzMap.injective_toLp` and `SchwartzMap.coeFn_toLp` take `hp : p ≠ 0` instead of `p` explicitly | `injective_toLp 2 μ` → `injective_toLp two_ne_zero μ`; `coeFn_toLp f 2 μ` → `coeFn_toLp f two_ne_zero μ` |
| `Physlib/Mathematics/Distribution/TemperedDistribution.lean` | same (`SchwartzMap.coeFn_toLp`) | `coeFn_toLp η (1 : ℝ≥0∞) ρ` → `coeFn_toLp η (p := (1 : ℝ≥0∞)) one_ne_zero ρ` |
| `Physlib/QuantumMechanics/HilbertSpaces/SpaceD/PolyBddSchwartzSubmodule.lean` | `MemLp` is now `inhmgELpNorm f p μ < ∞`, so the bound must be on `inhmgELpNorm` | `eLpNorm_mono_eNorm` → `inhmgELpNorm_mono_eNorm` |
| `Physlib/Relativity/LorentzGroup/Boosts/Generalized.lean` (catalogue imports) | a `Path` is no longer coerced to `C(I, X)` in `ContinuousMap.comp` (application type mismatch) | `id_joined_generalizedBoost`: `.comp f` → `.comp f.toContinuousMap` |

### QuantumInfo @ `7d983883` (physlib v4.36.0, `QuantumInfo/`): 8 files

| File | Cause | Change |
|---|---|---|
| `QuantumInfo/ForMathlib/LinearEquiv.lean` | after `ext; simp […]` the goal is left as a sum reindexed by the equivalence (`∑ i, M a (f.symm i) * v i = ∑ x, M a x * v (f x)`) | add `exact Fintype.sum_equiv f.symm _ _ (fun _ => by simp)` (3 lemmas; `e.symm` in `reindex_right_toEuclideanLin`) |
| `QuantumInfo/ForMathlib/Matrix.lean` | `Matrix.rank` is now `A.cRank.toNat`; range elements no longer split by `Subtype.mk.injEq` | `zero_rank_eq_zero`: `rw [rank, …]` → `rw [← finrank_range_mulVecLin, …]`; `simpa only [Subtype.mk.injEq] using this` → `exact congrArg Subtype.val this` |
| `QuantumInfo/ForMathlib/Matrix.lean` | `cfc_diagonal`: `StarAlgHom` has a new `map_smul'` goal after `commutes'`; `simp` refuses the `mul`/`add` subgoals (`diagonal` unfolded in the spectrum type is not type-correct) | add a bullet `intro r a; ext i j; simp [diagonal_apply]` for `map_smul'`; `subst h; simp` → `subst h; exact RCLike.ofReal_mul _ _`, and the `add` case → `subst h; exact RCLike.ofReal_add _ _` |
| `QuantumInfo/ForMathlib/HayataGroup/TraceInequality/HilbertSchmidtOperatorSpace.lean` | `AlgEquiv` field `commutes'` replaced by `map_smul'` | `opStarHSAlgEquiv`: `commutes' r := …` (3 lines) → `map_smul' r A := by simp [star_smul]` |
| `QuantumInfo/ForMathlib/HermitianMat/Basic.lean` | `simp` no longer rewrites the adjoint of a symmetric continuous linear map to itself | `ker_orthogonal_eq_support`, `support_orthogonal_eq_range`: `simp` → `simp [A.isSymmetric.clm_adjoint_eq]` |
| `QuantumInfo/ForMathlib/HermitianMat/CFC.lean` | `simp` no longer expands `⟪v i, ∑ j, c j • v j⟫` for an orthonormal basis (`inner_sum` is not `simp`; real scalars need `inner_smul_right_eq_smul`), breaking the `simp_all`/`convert` chains in `mulVec_eq_zero_iff_inner_eigenvector_zero` and `ker_cfc_le_ker_on_set`; in `ker_le_ker_cfc_on_set`, `simp_all` now turns `h` into `0 ∈ s → f 0 = 0` | `mulVec_eq_zero_iff_inner_eigenvector_zero`: the 4-line `convert …/refine'` block → `rw [A.H.eigenvectorBasis.orthonormal.inner_right_fintype]; simpa [inner_sum, inner_smul_right, inner_smul_right_eq_smul, hi, orthonormal_iff_ite.mp …] using h_inner`, and `rw [Finset.sum_eq_single i] at h <;> simp_all […]; aesop` → `rwa [A.H.eigenvectorBasis.orthonormal.inner_right_fintype] at h`; `ker_cfc_le_ker_on_set`: add `inner_sum, inner_smul_right, inner_smul_right_eq_smul` to a `simp` set; `ker_le_ker_cfc_on_set`: `h _ (hs …) hj` → `h (by simpa [hj] using hs …)` |
| `QuantumInfo/States/Mixed/MState.lean` | `Matrix.rank` is now `A.cRank.toNat`; unfolding it no longer gives `finrank` of the range (with `simp_all [← finrank_range_mulVecLin]` the equality case of one `cases` now closes by itself) | `Matrix.rank` → `← Matrix.finrank_range_mulVecLin` in two `simp_all` sets and one `rw`; insert `rw [← Matrix.finrank_range_mulVecLin]` before two `exact le_trans (Submodule.finrank_mono …) …`; delete the now-unneeded 3-line `convert! …` bullet for the closed case |
| `QuantumInfo/Entropy/Relative.lean` | `simp` no longer expands `⟪v i, ∑ j, …⟫` for the eigenbasis (see `HermitianMat/CFC.lean`) | add `inner_sum, inner_smul_right, inner_smul_right_eq_smul` to one `simp` set |
| `QuantumInfo/Entropy/SSA.lean` (catalogue imports) | in `Matrix.opNorm_reindex_proven`, `aesop` no longer closes the reindexed `mulVec` sum, and `simp [Matrix.mulVec, dotProduct]` leaves the inner sum reindexed by `f.symm` | `aesop` → `simp [Matrix.submatrix_mulVec_equiv, Function.comp_def]`; after that `simp` add `congr 1; refine Finset.sum_congr rfl fun x _ => ?_` and `exact congrArg (‖·‖ ^ 2) (Equiv.sum_comp f.symm fun j => A (e.symm x) j * a.ofLp j).symm` |

### PhyslibAlpha @ `7d983883` (physlib v4.36.0, `PhyslibAlpha/`): 2 files

| File | Cause | Change |
|---|---|---|
| `PhyslibAlpha/ProbabilisticTheory/JordanOrderUnit/JB/GeneratedByOne/Uniform.lean` (catalogue imports) | `spectralRadius_le_nnNorm` (now an alias of `spectralRadius_le_eNorm`) takes the scalar field explicitly | `spectralRadius_le_nnNorm x` → `spectralRadius_le_nnNorm ℝ x` |
| `PhyslibAlpha/ProbabilisticTheory/JordanOrderUnit/JB/GeneratedByOne/Spectrum.lean` (catalogue imports) | `spectrum.isCompact` takes the scalar field explicitly; `spectralRadius` is now a supremum of `‖·‖ₑ`, not of `↑‖·‖₊` | `spectrum.isCompact (closedGenerator a)` → `spectrum.isCompact ℝ (closedGenerator a)`; `nnnorm_aeval_closedGenerator`: add `simp only [enorm_eq_nnnorm]` after the last `rw` |
| `PhyslibAlpha/ProbabilisticTheory/CStarAlgebra/Stinespring/Dilation.lean` (catalogue imports, QI-03) | `simp` no longer rewrites `inner` over sums and scalars without being told, leaving goals such as `inner h (x + y) = inner h x + inner h y` | add `inner_add_right`, `inner_add_left` or `inner_smul_right`/`inner_smul_left` to the six `simp` calls in `baseFunctional` and `sesquiBilinear`; drop the trailing `ring` that `simp` now makes redundant |
