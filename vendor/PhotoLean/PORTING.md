# PhotoLean (Förster and Sabatier subset), ported to Lean v4.37.0-rc2

- Upstream: https://github.com/JGong-CatenaryGong/photolean, branch `main`, commit
  `7594fc2b40f0c0c8b3b60c7ca92487841a41f6b7` (2026-09-28). MIT (`LICENSE`; `LICENSE-DOCS` covers docs, not copied).
- Upstream toolchain: `leanprover/lean4:v4.17.0`, Mathlib v4.17.0. Target: Lean `v4.37.0-rc2`, Mathlib `0c200c9b`.
- Copied: `PhotoLean/Forster/{Basic,Criterion}.lean` (SP-07, partial: orientation factor `0 ≤ κ² ≤ 4`, FRET
  efficiency identities; the `R⁻⁶` rate law and `R₀⁶ ∝ κ²ΦJ/n⁴` are definitions) and
  `PhotoLean/Sabatier/{Basic,Criterion,Sharp}.lean` (SF-07, partial: volcano as the maximum of two linear BEP
  branches, unique apex). 5 files; their only external import is `Mathlib`. Not copied: the other 15 theories,
  `theories/` (893 `sorry` in statement skeletons), RatModel/Instances files, tools.
- Build: 5/5 modules, 0 errors. 0 `sorry`, 0 `axiom`, 0 `native_decide` upstream and after the port.

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `PhotoLean/Forster/Criterion.lean` | `fretEff_via_lifetime`: after `field_simp; ring_nf` the goal is now closed, so the following tactic fails with "no goals" | delete the last line `exact Or.inl trivial` |

No theorem statement was changed.

`#print axioms` of `kappaSq_le_four`, `kappaSq_nonneg`, `fretEff_self`, `apex_unique_crossing`, `volcano_descriptor_iff`: `[propext, Classical.choice, Quot.sound]`.
