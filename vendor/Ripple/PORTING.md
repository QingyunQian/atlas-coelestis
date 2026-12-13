# Ripple (CTMC subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/zinan-huang/Ripple, branch `main`, commit `f344d588c690fd68f4ca80751e4ad3265610c530`
  (2026-11-27). Apache-2.0 (`LICENSE`, `NOTICE`; the NOTICE concerns `Ripple/Number/Milla/`, not copied here).
- Upstream toolchain: `leanprover/lean4:v4.33.0`, Mathlib v4.33.0. Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Copied: `Ripple/CTMC/CTMC.lean` and its only local import `Ripple/CTMC/DTMC.lean` (2 of 2,418 files). They supply
  catalogue entry NE-08 (Kolmogorov forward and backward equations for finite-state Markov jump processes):
  `QMatrix.kolmogorov_forward`, `QMatrix.kolmogorov_backward` (and the primed all-`t` versions), with
  `QMatrix.transitionProb t = exp (t • Q)`. Not copied: everything else (Kurtz limits, CRN computability, `Tri`,
  scripts, experiments, paper).
- Build: 2/2 modules, 0 errors. 0 `sorry`, 0 `axiom`, 0 `native_decide` upstream and after the port.

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `Ripple/CTMC/DTMC.lean` | `ENNReal.le_tsum` is now a deprecated alias of the generic `le_tsum (f) (a)` with `f` explicit; unification of `?f u` with the product fails | `ENNReal.le_tsum u` → `le_tsum (fun v => (mc.stepN m s) v * (mc.stepN n v) t) u` (`DTMC.reachable_trans`) |

No theorem statement was changed. Deprecation warnings (e.g. `Mathlib.Data.ENNReal.Operations`) are left.

`#print axioms` of `kolmogorov_forward`, `kolmogorov_backward`, `reversible_iff_detailedBalance`: `[propext, Classical.choice, Quot.sound]`.
