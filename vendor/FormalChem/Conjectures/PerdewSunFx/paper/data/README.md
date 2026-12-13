# Figure data for the companion manuscript

Two plain-text JSON files supply Figure 3 (`figures/search.pdf`) of
`../main.tex`. Both are direct exports of the original study archive and are
checked in so that `python3 -B make_figures.py` reproduces every figure from this
repository alone.

| File | Content | Exported from |
|---|---|---|
| `search_gaussian_states.json` | 86 archived normalized single-determinant states of the Gaussian-basis campaign, one record per state (`key`, `N`, `M`, `geometry`, `field`, `R`, `gap = C1 - R`, `error`, `status`) | `search_gaussian/results.json` |
| `search_spectral_droplets.json` | 59 overlap spacings of the double Lane–Emden scan (`epsilon`, `gap = C1 - R`, `tail`, `gram_residual`, `nit`, refinement record and its convergence flag) | `search_spectral/droplets.log` (the `lens` and `lens_refined` lines) |

No value was altered on export; the four-digit precision of every number is the
precision recorded by the campaigns.

## How samples are selected

Validity is decided only by the markers the campaigns already recorded, never by
the value or the sign of `gap`:

* Gaussian states: `status` is `refined` (two refined quadratures plus a 50-digit
  exchange recomputation), `screened` (valid state below the screening threshold
  1.090) or `rejected_precision` (double-precision pseudo-peak, discarded by the
  campaign's own 50-digit recomputation). The first two are plotted; the third is
  counted and reported as invalid.
* Overlap spacings: `refined_converged` is `true`, `false`, or `null` when no
  refinement run was archived. Only `false` is excluded.

A valid record with `C1 - R <= 0` is never dropped: `make_figures.py` counts it,
prints it, draws it at the panel floor with a distinct marker and states the count
in the axis label and the legend.

## Regenerating the exports

The exports were produced from a read-only copy of the study archive with a small
script that reads `search_gaussian/results.json` and the `lens` / `lens_refined`
lines of `search_spectral/droplets.log`, keeps the fields listed above, and writes
the two files in this directory. `make_figures.py --search-archive DIR` performs
the equivalent parsing in memory from an unpacked archive and does not need these
files.
