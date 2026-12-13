# Mohar's Median Eigenvalue Conjecture and Spectral Extensions

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

This directory contains a complete, kernel-verified Lean 4 formalization suite (`Conjecture-Mohar-MedianEigenvalues`, domain `Structure`, status `proved`) resolving Mohar's (2015) median eigenvalue conjecture in full generality together with disproofs, quantitative spectral-gap theorems, and structural bounds for its main follow-up problems in spectral graph theory and Hückel molecular orbital theory.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **52 Lean 4 modules**, with **64 kernel-verified declarations** registered from **8 of them** in [`formalization.yaml`](../../formalization.yaml), compiling with **zero `sorry`**, **zero `native_decide`**, and **`standard_only` axioms** (`{propext, Classical.choice, Quot.sound}`).

---

## Formally Proved Results

For a nonempty finite simple graph $G = (V, E)$ on $n = |V| \ge 1$ vertices with adjacency eigenvalues $\lambda_1(G) \ge \lambda_2(G) \ge \cdots \ge \lambda_n(G)$, let $\lambda_h(G)$ and $\lambda_\ell(G)$ denote the upper and lower median eigenvalues at $1$-based indices $h = \lfloor (n+1)/2 \rfloor$ and $\ell = \lceil (n+1)/2 \rceil$ (corresponding to $0$-based indices $\lfloor (n-1)/2 \rfloor$ and $\lfloor n/2 \rfloor$ in Mathlib's `Matrix.IsHermitian.eigenvalues₀`).

1. **Complete Resolution of Mohar's (2015) Conjecture for All $d \ge 2$** (`D4/` and `General/` — 47 modules)
   - For every integer $d \ge 2$ and every nonempty finite simple graph $G$ with maximum degree $\Delta(G) \le d$, both median eigenvalues satisfy
     $$-\sqrt{d-1} \le \lambda_\ell(G) \le \lambda_h(G) \le \sqrt{d-1}, \qquad |\lambda_h(G)|, |\lambda_\ell(G)| \le \sqrt{d-1}.$$
   - Selected proof modules: [`General/MoharAllD.lean`](General/MoharAllD.lean), [`General/MoharTheorem.lean`](General/MoharTheorem.lean), [`General/LargeD.lean`](General/LargeD.lean), and [`D4/Main.lean`](D4/Main.lean) (standalone $d = 4$ lower-median certificate).
   - Combines a uniform five-interval analytic proof for all $d \ge 40$, the perfect-square case $d = k^2 + 1$, an odd-degree neighborhood-wedge moment inequality for $d \in \{3, 7\}$, pure-kernel reflective Sylvester-resultant integrality certificates for the finite non-square degrees below $40$, and a dedicated quartic proof for $d = 2$.

2. **Disproof of Acharya–Jiang–Zhang (`arXiv:2603.27434`) Conjecture 6.4** (`Extensions/Conjecture64Disproof.lean`, `Extensions/Conjecture64Connected.lean`)
   - Refutes the average-degree relaxation $\bar{d}(G) \le d \implies |\lambda_h(G)|, |\lambda_\ell(G)| \le \sqrt{d-1}$ for both disconnected and connected graphs:
     - **Disconnected counterexample:** $\mathrm{Petersen} \sqcup (K_4 \square K_4)$ ($26$ vertices, $63$ edges, $\bar{d} = 63/13$, with $\lambda_\ell \le -2$ shown in Lean), refuting Conjecture 6.4 on $d \in [63/13, 5)$ (`MoharExtensions.conjecture64_disproved`, `not_conjecture64`).
     - **Connected counterexample:** an explicit $16$-vertex, $39$-edge connected $E_8$-root graph ($\bar{d} = 39/8$, with $\lambda_\ell = -2$ shown in Lean), refuting the connected version on $d \in [39/8, 5)$ (`MoharExtensions.conjecture64_connected_disproved`, `not_conjecture64_connected`).

3. **Quantitative Strict Gaps Below $\sqrt{d-1}$ for Non-Projective-Plane Degrees and $d = 4$** (`Extensions/NonProjectivePlaneGaps.lean`)
   - **Unconditional $d = 7$ gap:** via a self-contained rational Bruck–Ryser proof for order $6$ (`MoharGeneral.bruck_ryser_order_six`, `not_hasProjectivePlane_six`), every graph with $\Delta(G) \le 7$ satisfies
     $$\lambda_h(G) < \sqrt{6} - \frac{1}{47{,}752{,}317{,}312},$$
     and if $\operatorname{tr}(A_G^3) = 0$ then $\lambda_\ell(G) > -\sqrt{6} + 1/47{,}752{,}317{,}312$.
   - **Conditional $d = 11$ gap:** under the explicit hypothesis `¬ HasProjectivePlane 10` (Lam–Thiel–Swiercz, 1989), every graph with $\Delta(G) \le 11$ satisfies
     $$\lambda_h(G) < \sqrt{10} - \frac{1}{4{,}572{,}158{,}008{,}704},$$
     with the matching lower-median gap for triangle-free graphs (`mohar_d11_upper_gap`, `mohar_d11_triangle_free_lower_gap`).
   - **Unconditional connected non-bipartite $d = 4$ upper gap:** every connected non-bipartite graph with $\Delta(G) \le 4$ satisfies
     $$\lambda_h(G) < \sqrt{3} - \frac{1}{166{,}723{,}584}$$
     (`mohar_d4_connected_nonbipartite_upper_gap`).

4. **Structural Theorems and Moment Obstructions Toward Conjecture 6.2 ($d = 4$, $\pm\sqrt{2}$)** (`Extensions/Conjecture62Girth.lean`, `Extensions/Conjecture62Extensions.lean`)
   Both bounds below assume $\Delta(G) \le 4$.
   - **Girth $\ge 7$:** $|\lambda_h(G)|, |\lambda_\ell(G)| \le 5/4 < \sqrt{2}$ (`mohar_d4_girth7_median_abs_le_five_fourths`, `mohar_d4_girth7_median_abs_le_sqrt_two`).
   - **Triangle-free graphs satisfying the fifth- and sixth-trace budget `hbudget`:** $|\lambda_h(G)|, |\lambda_\ell(G)| \le 7/5 < \sqrt{2}$ (`mohar_d4_tf_sparse_cycles_le_seven_fifths`).
   - **Cubic line graphs:** for every $3$-regular graph $H$ with $\operatorname{tr}(A_H^4) \le \frac{63}{4}|V(H)|$ (covering all $C_4$-free cubic roots), the line graph $L(H)$ satisfies $|\lambda_h(L(H))|, |\lambda_\ell(L(H))| \le 7/5$ (`lineGraph_median_abs_le_seven_fifths`, `lineGraph_squareFree_cubic_median_abs_le_seven_fifths`).
   - **Strict-majority $\{K_1, K_2, P_3\}$ and subspace criteria:** quadratic-form tail bounds, induced-subgraph $\{K_1, K_2, P_3\}$ path/clique criteria, and cross-neighbor balanced-partition criteria (`median_abs_le_sqrt_two_of_induced_paths`, `median_abs_le_sqrt_two_of_cross_neighbor_difference`).
   - **Degree-$\le 8$ moment no-go theorem at girth $6$:** on a stored moment tuple that the companion manuscript reports for a $78$-vertex graph of girth six, each strict tail beyond $\pm\sqrt{2}$ admits a positive rational matching measure with mass above $1/2$, and every real polynomial of degree at most eight that majorizes that tail's indicator on the rational points of $(-4,4]$ has moment-weighted value above $1/2$ (`degreeEight_moment_matching_tail_obstruction`, `no_degreeEight_tail_majorant`). The majorant proof uses the matching measure, and both statements concern this example's moments rather than a general obstruction at girth $6$.

---

## Directory Layout

The suite contains **52 Lean 4 modules** (with **8 entry modules** exporting **64 verified declarations** registered in [`formalization.yaml`](../../formalization.yaml)) plus the companion LaTeX manuscript:

| Path | Contents | Lean Modules | Registered Entry Modules / Declarations |
|---|---|---:|---|
| [`D4/`](D4/) | Standalone $d = 4$ lower-median certificate (polynomial bounds, moments, algebraic integrality, main theorem) | 6 | `D4.Main` (4) |
| [`General/`](General/) | Complete proof of Mohar's conjecture for all $d \ge 2$: `LargeD.lean`, `UpperAndSquare.lean`, `SmallDegreesAll.lean`, 29 finite-degree certificates under `SmallDegrees/`, `MoharTheorem.lean`, `MoharAllD.lean` | 41 | `General.MoharTheorem` (5), `General.MoharAllD` (2) |
| [`Extensions/`](Extensions/) | Conjecture 6.4 disproofs (disconnected and connected), quantitative non-projective-plane and $d = 4$ spectral gaps, Conjecture 6.2 structural bounds and degree-$\le 8$ moment no-go theorem | 5 | `Extensions.Conjecture64Disproof` (9), `Extensions.Conjecture64Connected` (8), `Extensions.Conjecture62Girth` (5), `Extensions.Conjecture62Extensions` (21), `Extensions.NonProjectivePlaneGaps` (10) |
| [`paper/`](paper/) | Companion manuscript ([`main.tex`](paper/main.tex)) and bibliography ([`references.bib`](paper/references.bib)) | — | — |
| **Total** | | **52** | **8 entry modules / 64 verified declarations** |

---

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) and [`paper/references.bib`](paper/references.bib) contain the companion manuscript detailing the proofs, constructions, and exact rational certificates. The Lean namespaces `MoharD4`, `MoharGeneral`, and `MoharExtensions` cited in the manuscript correspond directly to the FormalChem module paths:

| Manuscript Prefix / Namespace | FormalChem Module Path |
|---|---|
| `MoharD4.*` | `Conjectures/Mohar/D4/` (`Conjectures.Mohar.D4.*`) |
| `MoharGeneral.*` | `Conjectures/Mohar/General/` and `Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean` |
| `MoharExtensions.*` | `Conjectures/Mohar/Extensions/` (`Conjectures.Mohar.Extensions.*`) |

---

## Reproduction & Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build all Conjectures modules (including Conjectures/Mohar)
lake build Conjectures

# Build the entire FormalChem repository
bash scripts/build_all.sh

# Run full catalog synchronization, static hygiene, and Lean 4 kernel axiom verification
python3 -B scripts/check_repo.py
```

---

## References

- B. Mohar, *Median eigenvalues and the HOMO–LUMO index of graphs*, J. Combin. Theory Ser. B **112** (2015), 78–92 ([arXiv:1401.1865](https://arxiv.org/abs/1401.1865)).
- B. Mohar and B. Tayfeh-Rezaie, *Median eigenvalues of bipartite graphs*, J. Algebraic Combin. **41** (2015), 899–909 ([arXiv:1312.2613](https://arxiv.org/abs/1312.2613)).
- P. W. Fowler and T. Pisanski, *HOMO–LUMO maps for chemical graphs*, MATCH Commun. Math. Comput. Chem. **64** (2010), 373–390.
- C. W. H. Lam, L. Thiel, and S. Swiercz, *The non-existence of finite projective planes of order 10*, Canad. J. Math. **41** (1989), 1117–1123.
- H. Acharya, Z. Jiang, and S. Zhang, *Bounds on median eigenvalues of graphs of bounded degree*, [arXiv:2603.27434](https://arxiv.org/abs/2603.27434) (2026).

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
