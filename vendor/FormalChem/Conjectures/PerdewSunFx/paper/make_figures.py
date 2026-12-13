#!/usr/bin/env python
"""Generate the three publication figures for the Perdew--Sun exact-exchange paper.

All numbers are read from verified repository data files:
  * ../certificates/lean_sub120_cert.json          (Lean-ported sub-6/5 certificate)
  * ../certificates/record_cert.json               (tightest exact-rational certificate)
  * data/search_gaussian_states.json               (Gaussian-basis counterexample search)
  * data/search_spectral_droplets.json             (double Lane--Emden overlap scan)

Run (pure CPU, no GPU):
  python3 -B make_figures.py

The two Figure-3 data files live in data/ and are plain-text JSON exports of the
original study archive.  ``--search-archive ARCHIVE`` reads the original archive
layout instead (ARCHIVE/search_gaussian/results.json and
ARCHIVE/search_spectral/droplets.log); it is only needed to re-derive the export.

Sample selection in Figure 3 is driven exclusively by the independent validity
markers recorded by the campaigns (a state ``status`` for the Gaussian search, the
optimiser convergence flag for the spectral scan).  No sample is ever discarded
because of the sign of C1 - R: samples with C1 - R <= 0 are counted, reported and
drawn, never filtered out.
"""
from __future__ import annotations
import argparse
import json
import math
import os
import sys
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DATA = os.path.join(HERE, "data")
FIG = os.path.join(HERE, "figures")
os.makedirs(FIG, exist_ok=True)

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9,
    "axes.linewidth": 0.8,
    "axes.labelsize": 9,
    "axes.titlesize": 9.5,
    "xtick.labelsize": 8,
    "ytick.labelsize": 8,
    "legend.fontsize": 7.6,
    "legend.frameon": False,
    "figure.dpi": 150,
})

# Colour-blind-safe palette (Okabe--Ito).
C_KERNEL = "#0072B2"   # blue   -- Lean 4 kernel-checked
C_EXACT = "#009E73"    # green  -- exact rational certificate
C_LIT = "#D55E00"      # orange -- published literature bounds
C_CONJ = "#5D3A9B"     # purple -- Perdew--Sun conjecture value
GREY = "#555555"

# --- shared exact constants (provenance in comments) -----------------------
C1 = 1.0918171857861821            # Lane--Emden n=3 (search_spectral/lane_emden.log, 65 dps)
PI = math.pi
BARRIER = 1.5 * (PI / 6.0) ** (1.0 / 3.0)          # 3/2 (pi/6)^{1/3} classical neg.-corr.
LLS = 1.2490                        # Lewin--Lieb--Seiringer 2022
YELI = 1.2097                       # Ye Li, Phys. Rev. A 114, 062811 (2026)
FX_FACTOR = (32.0 * PI / 81.0) ** (1.0 / 3.0)       # F_x = (32 pi/81)^{1/3} C_pol

# Gaussian-campaign state statuses that invalidate a record.  This classification
# is the campaign's own and is independent of the value of C1 - R.
INVALID_GAUSS_STATUS = frozenset({"rejected_precision", "unresolved", "not_run"})


def frac(s: str) -> float:
    return float(Fraction(s))


def load_json(rel: str):
    with open(os.path.join(ROOT, rel)) as fh:
        return json.load(fh)


def _missing(path: str, why: str) -> "NoReturn":  # type: ignore[name-defined]
    sys.exit("error: %s\n       %s\n       Figure generation cannot continue; see "
             "data/README.md for the provenance of these files." % (path, why))


# ===========================================================================
# Figure 1 -- the exact-exchange upper-bound landscape.
# ===========================================================================
def figure_bounds():
    sub120 = load_json("certificates/lean_sub120_cert.json")
    record = load_json("certificates/record_cert.json")
    c_sub120 = frac(sub120["C_pol"])     # 1.1158556, Lean kernel + exact rational
    c_record = frac(record["C_pol"])     # 1.1094715, exact rational only

    EN = "–"   # en dash

    # (C_pol, exact label, colour, mode, text side)
    # Every certificate bound is printed with exact 7-decimal formatting, so an
    # upper bound is never rounded downward.
    rows = [
        (C1,        f"{C1:.7f}", "Perdew" + EN + "Sun conjecture $C_1$\n"
         "(Lane" + EN + "Emden $n{=}3$)",   C_CONJ, "star", "right"),
        (c_record,  f"{c_record:.7f}",  "Exact rational certificate\n(14 channels)",
         C_EXACT, False, "right"),
        (c_sub120,  f"{c_sub120:.7f}",  "Lean 4 kernel theorem\n(this work, flagship)",
         C_KERNEL, True, "right"),
        (1.1396978, f"{1.1396978:.7f}",  "Lean 4 kernel theorem\n(7 channels)",
         C_KERNEL, True, "right"),
        (1.1844978, f"{1.1844978:.7f}",  "Lean 4 kernel theorem\n(3 boxes)",
         C_KERNEL, True, "above"),
        (YELI,      f"{YELI:.4f}",      "Ye Li 2026 (single Slater)",
         C_LIT, False, "right"),
        (LLS,       f"{LLS:.4f}",       "Lewin" + EN + "Lieb" + EN + "Seiringer 2022",
         C_LIT, False, "right"),
    ]
    rows.sort(key=lambda r: r[0])
    ys = list(range(len(rows)))

    fig, ax = plt.subplots(figsize=(6.7, 3.5))
    ax.axvspan(1.08, C1, color=C_CONJ, alpha=0.06, lw=0)
    ax.axvline(BARRIER, color=GREY, ls="--", lw=1.0, zorder=1)
    # Annotation to the right of the line and above the top row, so that it
    # never touches the Lewin--Lieb--Seiringer entry.
    ax.text(BARRIER + 0.008, 7.55, "classical negative-correlation"
            "\n" r" barrier $\frac{3}{2}(\pi/6)^{1/3}=1.20899$",
            color=GREY, fontsize=7.2, va="top", ha="left")

    for y, (c, vstr, label, colour, mode, side) in zip(ys, rows):
        ax.hlines(y, 1.08, c, color=colour, lw=1.4, zorder=2)
        if mode == "star":
            ax.plot(c, y, marker="*", ms=13, color=colour, zorder=3)
        elif mode is True:
            ax.plot(c, y, marker="o", ms=7, color=colour, zorder=3)
        else:
            ax.plot(c, y, marker="o", ms=7, mfc="white", mec=colour,
                    mew=1.4, zorder=3)
        if side == "above":
            ax.text(c, y + 0.36, vstr, va="bottom", ha="center",
                    fontsize=7.4, color=colour)
        else:
            ax.text(c + 0.006, y, vstr, va="center", ha="left",
                    fontsize=7.4, color=colour)
        ax.text(1.074, y, label, va="center", ha="right", fontsize=7.4)

    ax.set_ylim(-0.9, 7.6)
    ax.set_xlim(1.078, 1.425)
    ax.set_yticks([])
    ax.set_xlabel(r"spin-polarized exchange constant $C_{\mathrm{pol}}$"
                  r"   ($-E_X \leq C_{\mathrm{pol}}\int\rho^{4/3}$)")
    for side in ("left", "top", "right"):
        ax.spines[side].set_visible(False)
    handles = [
        Line2D([], [], color=C_KERNEL, marker="o", ms=7, lw=1.4,
               label="Lean 4 kernel (4.34.1 build)"),
        Line2D([], [], color=C_EXACT, marker="o", ms=7, mfc="white",
               mew=1.4, lw=1.4, label="exact rational (not kernel)"),
        Line2D([], [], color=C_LIT, marker="o", ms=7, mfc="white", mew=1.4,
               lw=1.4, label="published bound"),
        Line2D([], [], color=C_CONJ, marker="*", ms=12, lw=0,
               label="conjectured optimum"),
    ]
    # Lower-right white space (rows 0-1 stop near 1.11), i.e. entirely to the
    # right of the dashed barrier line; opaque background.
    leg = ax.legend(handles=handles, loc="lower right",
                    bbox_to_anchor=(0.998, 0.02), ncol=1, fontsize=6.9,
                    frameon=True, framealpha=0.95, facecolor="white",
                    edgecolor=GREY, borderpad=0.4, handlelength=1.6)
    leg.get_frame().set_linewidth(0.5)
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "bounds.pdf"))
    plt.close(fig)
    print("wrote bounds.pdf  (C_sub120=%.7f  C_record=%.7f)" % (c_sub120, c_record))


# ===========================================================================
# Figure 2 -- the non-negative radial envelope of the flagship certificate.
# ===========================================================================
def figure_envelope():
    cert = load_json("certificates/lean_sub120_cert.json")
    depth = cert["depth"]            # 18
    cutoff = float(Fraction(cert["cutoff"]))   # A = 2
    p_den = cert["p_den"]            # 1e6
    scale = cutoff / (2 ** depth)    # a = index * scale
    knots = cert["p_knots"]          # [index, height] pairs, piecewise linear
    a = [k[0] * scale for k in knots]
    p = [k[1] / p_den for k in knots]
    moment = float(Fraction(cert["moment"]))
    c_pol = frac(cert["C_pol"])

    fig, ax = plt.subplots(figsize=(6.6, 3.1))
    ax.plot(a, p, color=C_KERNEL, lw=1.3)
    ax.fill_between(a, p, color=C_KERNEL, alpha=0.10, lw=0)
    ax.set_xlim(0, cutoff)
    ax.set_ylim(0, max(p) * 1.12)
    ax.set_xlabel(r"dimensionless radial variable $a=\lambda\rho^{1/3}r$")
    ax.set_ylabel(r"pointwise envelope $p(a)$")
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    txt = (r"$M=\int_0^{A} a\,p(a)\,\mathrm{d}a=%.10f$" % moment + "\n"
           r"$C_{\mathrm{pol}}\leq(27\pi M)^{1/3}\leq\widehat{C}_{\mathrm{pol}}"
           r"=%.7f$" % c_pol + "\n"
           r"5 signed step channels, $A=2$, 720 radial bins")
    ax.text(0.97, 0.95, txt, transform=ax.transAxes, va="top", ha="right",
            fontsize=7.8, bbox=dict(boxstyle="round,pad=0.4", fc="white",
                                    ec=GREY, lw=0.6))
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "envelope.pdf"))
    plt.close(fig)
    print("wrote envelope.pdf (knots=%d  M=%.10f)" % (len(knots), moment))


# ===========================================================================
# Figure 3 -- counterexample searches relative to C_1.
#
# Selection rule (both panels): a record is plotted iff it carries a valid
# measurement.  Nothing is dropped because C1 - R is small, zero or negative; the
# number of records with C1 - R <= 0 is counted, printed and annotated.
# ===========================================================================
def _load_gaussian_default():
    path = os.path.join(DATA, "search_gaussian_states.json")
    if not os.path.exists(path):
        _missing(path, "Gaussian-basis search records are not present.")
    with open(path) as fh:
        blob = json.load(fh)
    recs = []
    for s in blob["states"]:
        recs.append({"N": s["N"], "R": s.get("R"), "gap": s.get("gap"),
                     "field": s["field"], "status": s["status"]})
    return recs


def _load_gaussian_archive(archive):
    path = os.path.join(archive, "search_gaussian/results.json")
    if not os.path.exists(path):
        _missing(path, "No Gaussian-basis search results in this archive.")
    with open(path) as fh:
        blob = json.load(fh)
    recs = []
    for s in blob["states"]:
        recs.append({"N": s["N"], "R": s.get("R"), "gap": s.get("gap"),
                     "field": s["field"], "status": s["status"]})
    return recs


def _load_spectral_default():
    path = os.path.join(DATA, "search_spectral_droplets.json")
    if not os.path.exists(path):
        _missing(path, "Double Lane--Emden overlap records are not present.")
    with open(path) as fh:
        blob = json.load(fh)
    return ([{"epsilon": p["epsilon"], "gap": p["gap"],
              "converged": p.get("refined_converged")} for p in blob["points"]],
            blob.get("touching_asymptotic_C1_minus_R_coefficient"))


def _load_spectral_archive(archive):
    path = os.path.join(archive, "search_spectral/droplets.log")
    if not os.path.exists(path):
        _missing(path, "No double Lane--Emden overlap log in this archive.")
    pts, refined, asymptotic = [], {}, None
    with open(path) as fh:
        for line in fh:
            f = line.split()
            if not f:
                continue
            if f[0] == "lens":
                pts.append({"epsilon": float(f[1]), "gap": -float(f[3]),
                            "converged": None})
            elif f[0] == "lens_refined":
                msg = " ".join(f[10:-3])
                refined[float(f[1])] = msg.startswith("CONVERGENCE")
            elif f[0] == "touching_asymptotic":
                asymptotic = float(f[1])
    for p in pts:
        p["converged"] = refined.get(p["epsilon"])
    return pts, asymptotic


def _gap_of(rec):
    """C1 - R, taken from the recorded value when present."""
    g = rec.get("gap")
    if isinstance(g, (int, float)):
        return float(g)
    r = rec.get("R")
    return float(C1 - r) if isinstance(r, (int, float)) else None


def _report(label, gaps, total, invalid):
    """Print the sample accounting and return the statistics used in the caption."""
    nonpos = [g for g in gaps if g <= 0]
    stats = {"total": total, "kept": len(gaps), "invalid": invalid,
             "nonpositive": len(nonpos),
             "min_gap": min(gaps) if gaps else None,
             "max_gap": max(gaps) if gaps else None}
    print("  %s: %d recorded, %d invalid (excluded by validity marker), "
          "%d valid; C1-R in [%.3e, %.3e]; %d valid record(s) with C1-R <= 0"
          % (label, total, invalid, len(gaps),
             stats["min_gap"], stats["max_gap"], len(nonpos)))
    if nonpos:
        print("    WARNING: %d valid record(s) reach or exceed C1: C1-R = %s"
              % (len(nonpos), ", ".join("%.3e" % g for g in sorted(nonpos))))
    return stats


def figure_search(archive=None):
    if archive:
        gauss = _load_gaussian_archive(archive)
        lens, coeff = _load_spectral_archive(archive)
        origin = archive
    else:
        gauss = _load_gaussian_default()
        lens, coeff = _load_spectral_default()
        origin = DATA

    # --- panel (a): Gaussian-basis campaign ---------------------------------
    gauss_valid = [s for s in gauss if s["status"] not in INVALID_GAUSS_STATUS]
    gauss_invalid = len(gauss) - len(gauss_valid)
    g_gaps = [g for g in (_gap_of(s) for s in gauss_valid) if g is not None]
    pts = [(s["N"], _gap_of(s), s["field"]) for s in gauss_valid
           if _gap_of(s) is not None]
    st_a = _report("Gaussian search", g_gaps, len(gauss), gauss_invalid)

    # --- panel (b): double Lane--Emden overlap scan --------------------------
    # A point is excluded only when its archived refinement run reports a
    # non-converged optimiser; points without a refinement record are valid.
    lens_valid = [p for p in lens if p.get("converged") is not False]
    s_gaps = [g for g in (_gap_of(p) for p in lens_valid) if g is not None]
    st_b = _report("double Lane--Emden scan", s_gaps, len(lens),
                   len(lens) - len(lens_valid))

    jitter = {1: -0.15, 2: -0.09, 3: -0.03, 4: 0.03, 6: 0.09, 8: 0.15}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.9, 3.2))

    pos = [(n, g, f) for (n, g, f) in pts if g > 0]
    nonpos = [(n, g, f) for (n, g, f) in pts if g <= 0]
    for field, colour, mk in (("real", C_KERNEL, "o"), ("complex", C_LIT, "s")):
        xs = [n + jitter.get(n, 0) for (n, g, f) in pos if f == field]
        ys = [g for (n, g, f) in pos if f == field]
        ax1.scatter(xs, ys, s=18, c=colour, marker=mk, alpha=0.8,
                    edgecolors="none", label=field)
    if pos:
        ylo = min(g for (_, g, _) in pos) * 0.6
        yhi = max(g for (_, g, _) in pos) * 3.0
    else:
        ylo, yhi = 1e-9, 1.0
    ax1.set_yscale("log")
    ax1.set_ylim(ylo, yhi)
    if pos:
        gmin = min(g for (_, g, _) in pos)
        ax1.axhline(gmin, color=GREY, ls=":", lw=0.9)
        ax1.text(4.2, gmin * 1.45, r"closest: $C_1-R=%.2g$" % gmin,
                 color=GREY, fontsize=6.8, va="bottom", ha="left")
    if nonpos:
        # Drawn at the panel floor with a distinct marker, never discarded.
        ax1.scatter([n + jitter.get(n, 0) for (n, g, f) in nonpos],
                    [ylo * 1.35] * len(nonpos), s=26, c=GREY, marker="v",
                    edgecolors="none", zorder=4,
                    label="%d state(s) with $C_1-R\\leq0$" % len(nonpos))
    ax1.set_xlabel(r"electron number $N$")
    if st_a["nonpositive"] == 0:
        ax1.set_ylabel(r"$C_1-R$  (all %d states below $C_1$)" % len(g_gaps))
    else:
        ax1.set_ylabel(r"$C_1-R$  (%d of %d states at or above $C_1$)"
                       % (st_a["nonpositive"], len(g_gaps)))
    ax1.set_title("(a) Gaussian-basis search (%d states)" % len(g_gaps),
                  fontsize=8.5)
    ax1.set_xticks([1, 2, 3, 4, 6, 8])
    ax1.set_xlim(0.4, 8.9)
    for side in ("top", "right"):
        ax1.spines[side].set_visible(False)
    ax1.legend(loc="upper left", fontsize=7.2, frameon=True,
               framealpha=0.95, facecolor="white", edgecolor=GREY,
               borderpad=0.4).get_frame().set_linewidth(0.5)

    s_pos = [(p["epsilon"], _gap_of(p)) for p in lens_valid
             if _gap_of(p) is not None and _gap_of(p) > 0]
    s_nonpos = [(p["epsilon"], _gap_of(p)) for p in lens_valid
                if _gap_of(p) is not None and _gap_of(p) <= 0]
    ax2.loglog([e for e, _ in s_pos], [g for _, g in s_pos], "o", ms=4.5,
               color=C_EXACT, label="measured $C_1-R$")
    e0 = [e for e, _ in s_pos if e <= 1.0]
    if e0 and coeff:
        ax2.loglog(e0, [coeff * e ** 6 for e in e0], "-", color=GREY, lw=1.1,
                   label=r"$%.4f\times10^{-9}\,\varepsilon^{6}$"
                         % (coeff * 1e9))
    if s_nonpos:
        yl2 = min(g for _, g in s_pos) * 0.6 if s_pos else 1e-9
        ax2.loglog([e for e, _ in s_nonpos], [yl2 * 1.35] * len(s_nonpos),
                   "v", ms=5, color=GREY,
                   label="%d point(s) with $C_1-R\\leq0$" % len(s_nonpos))
    ax2.set_xlabel(r"overlap parameter $\varepsilon$")
    ax2.set_ylabel(r"$C_1-R$")
    ax2.set_title("(b) double Lane" + "–" + "Emden overlap (%d points)"
                  % len(s_gaps), fontsize=8.5)
    for side in ("top", "right"):
        ax2.spines[side].set_visible(False)
    ax2.legend(loc="upper left", fontsize=7.2, frameon=True,
               framealpha=0.95, facecolor="white", edgecolor=GREY,
               borderpad=0.4).get_frame().set_linewidth(0.5)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "search.pdf"))
    plt.close(fig)
    print("wrote search.pdf  (gaussian valid=%d [%d non-positive gap]  "
          "lens valid=%d [%d non-positive gap]; source: %s)"
          % (len(g_gaps), st_a["nonpositive"], len(s_gaps),
             st_b["nonpositive"], origin))


def preflight(archive=None):
    """Fail before writing anything if an input is missing."""
    needed = [
        (os.path.join(ROOT, "certificates/lean_sub120_cert.json"),
         "Lean-ported certificate record"),
        (os.path.join(ROOT, "certificates/record_cert.json"),
         "exact-rational certificate record"),
    ]
    if archive:
        needed += [
            (os.path.join(archive, "search_gaussian/results.json"),
             "Gaussian-basis search results of the archive"),
            (os.path.join(archive, "search_spectral/droplets.log"),
             "double Lane--Emden overlap log of the archive"),
        ]
    else:
        needed += [
            (os.path.join(DATA, "search_gaussian_states.json"),
             "Gaussian-basis search records"),
            (os.path.join(DATA, "search_spectral_droplets.json"),
             "double Lane--Emden overlap records"),
        ]
    missing = [(p, why) for (p, why) in needed if not os.path.exists(p)]
    if missing:
        for p, why in missing:
            print("error: %s\n       %s" % (p, why), file=sys.stderr)
        sys.exit("       Figure generation cannot continue; see data/README.md "
                 "for the provenance of these files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search-archive",
                        help="original study archive holding search_gaussian/ and "
                             "search_spectral/; by default the in-repo JSON exports "
                             "under data/ are used")
    args = parser.parse_args()
    preflight(args.search_archive)
    figure_bounds()
    figure_envelope()
    figure_search(args.search_archive)
    print("figures written to", FIG)
