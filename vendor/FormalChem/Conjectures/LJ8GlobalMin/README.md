# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard-Jones Cluster

This directory contains a Lean 4.36.0 formalization suite (entry `Conjecture-LJ8-GlobalOptimality`, domain `Structure`, status `proved`) for the ground state of eight particles interacting through the three-dimensional Lennard-Jones potential, together with the LaTeX sources of its companion manuscript.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **4 Lean 4 modules** exporting **78 kernel-verified theorem declarations** (`28 + 14 + 8 + 28`), all registered in [`formalization.yaml`](../../formalization.yaml) and audited under the `standard_only` axiom profile (`{propext, Classical.choice, Quot.sound}`), with **zero `sorry`**, **zero `native_decide`** and no axiom declarations.

---

## The Problem and the Result

For $N$ identical particles at positions $X = (x_1, \dots, x_N) \in (\mathbb{R}^3)^N$, the Lennard-Jones energy is

$$E_N(X) = \sum_{i<j} \Bigl(|x_i - x_j|^{-12} - 2\,|x_i - x_j|^{-6}\Bigr),$$

the standard neutral non-polar pair potential, repulsive at short range and attractive at long range, with pair minimum $-1$ at unit separation. The ground-state problem is to minimise $E_N$ over collision-free configurations.

**Main theorem.** Let $X \in (\mathbb{R}^3)^8$ be collision-free and globally minimal for $E_8$. Then:

1. **Existence.** A collision-free global minimiser exists (the potential diverges at collisions and the configuration space is not compact, so this is not automatic).
2. **Uniqueness.** Every collision-free global minimiser is congruent to the $C_s$-symmetric capped pentagonal bipyramid $Y_{C_s}$ under the full Euclidean group (orientation-reversing isometries included) composed with a relabelling of the eight particles.
3. **Value.** The ground-state energy lies in the interval

   $$[-19.821489192154760636229140601244399040831505629415,\;-19.821489192154760636229140601244399040831505628484],$$

   of width $9.31 \times 10^{-46}$.

The global minimum $(-19.821489\ldots)$ has been the accepted putative value for decades, obtained by basin-hopping search; the contribution here is a proof, not a better value.

The threshold used throughout is the exact rational

$$U_8 = -\frac{396429783843}{20000000000} = -\frac{1982148919215}{100000000000} = -19.82148919215,$$

a strict upper bound for $E_8(Y_{C_s})$. The stored witness record reports the margin in two forms: `margin_below_U_display` $= 4.760636229140602 \times 10^{-12}$, the float rendering of $U_8 - E_8(Y_{C_s})$ at the rational witness point, and `margin_below_U_exact`, the exact rational fraction that the replay compares against zero. This witness margin is a separate quantity from the width of the energy interval in the main theorem: the interval of width $9.31 \times 10^{-46}$ comes from the stationary-point energy estimate, not from the witness point.

---

## Formalized Content

The formalization is organised as four modules. Each count below is the number of public theorem declarations in that module, and each is registered in [`formalization.yaml`](../../formalization.yaml) and passed to the axiom audit.

| Module | Contents | Theorems |
|---|---|---:|
| [`LJ8SoundnessKernel.lean`](LJ8SoundnessKernel.lean) | Pair-potential algebra and the exact pair lower bounds ($-1$, and $-1/4$ for weak pairs); dilation formula, virial identity and energy shift; collision-freeness as pair positivity; traceless-tensor Gram PSD and the lifted tensor cut; centred Gram PSD, trace and moment identities; the rank-three distance moment inequality (also at $N = 7, 8$); abstract soundness of LP duality and of vertex deletion; the zero-long-pair stationary exclusion | 28 |
| [`LJ8UpperAndSeparation.lean`](LJ8UpperAndSeparation.lean) | The explicit rational $C_s$ and $D_{2d}$ witnesses and their upper bounds; the strong/weak dichotomy for squared distances; short-pair elimination given $r_{\min} > 9013/10000$; the energy-only sublevel bounds $r_{\min} > 0.83647$, $0.8364$ and $5/6$; single-particle translation derivative and the axial force balance at a stationary point | 14 |
| [`LJ8SparseGraphExclusion.lean`](LJ8SparseGraphExclusion.lean) | Soundness of the traceless-tensor, centred-Gram and RLT cut families and of rational dual and Farkas lower-bound certificates; exact exclusion of the zero-weak-edge and one-weak-edge configurations by rational trapezoid/slab certificates | 8 |
| [`LJ8RigidityUniqueness.lean`](LJ8RigidityUniqueness.lean) | Weak-edge energy counting and the at-most-ten-weak-edges bound; Frobenius and Procrustes estimates (projector contraction, cross-Gram and midpoint bounds, displacement and rigid-motion orthogonality); Taylor's theorem with integral remainder and its coercivity form; Gershgorin positivity; the sliced-Hessian strict-minimum theorem; the certificate constant checks; distance-error reduction and the existence of an orthogonal Procrustes alignment; the global assembly theorem | 28 |
| **Total** | | **78** |

The assembly theorem is `LJ8RigidityUniqueness.lj8_global_uniqueness_assembly`: it takes global minimality of $X$, the reference configuration and its local certificate data, separation, the incident-edge filters, the exclusion of non-$C_s$ weak graphs, and the leaf conclusion as hypotheses, and returns congruence to $Y_{C_s}$ together with equality of energies. Its proof never inspects a certificate; it uses each hypothesis as a universally quantified statement over all global minimisers.

---

## Trust Boundary

The result is computer-assisted and its verification has three genuinely different parts. They are kept separate in the module design and in the manuscript, and the claim of this directory is their conjunction.

**(A) Verified unconditionally by the Lean 4 kernel.** All 78 declarations listed above are checked by the kernel and depend only on `propext`, `Classical.choice` and `Quot.sound`. Concretely, the kernel establishes the following, and nothing beyond it: the pair-bound and virial algebra; the traceless-tensor, centred-Gram and moment inequalities and the rank-three distance moment inequality; the soundness lemmas for the certificate forms this pipeline actually emits — rational dual lower-bound certificates, Farkas infeasibility certificates, traceless-tensor, centred-Gram and RLT cuts, and vertex deletion; the collision-free rational $C_s$ upper-bound witness (`csConfig`, proving strict energy inequality below $U_8 = -19.82148919215$ with its own rational gap $\approx 2.73\times 10^{-13}$, distinct from the higher-precision replay witness margin `margin_below_U_display` $\approx 4.76\times 10^{-12}$ reported in part (B)) together with the collision-free rational $D_{2d}$ upper-bound witness (`d2dConfig`, proving $E \le -19.76529785$, above $U_8$); the strong/weak dichotomy, the short-pair elimination, the sublevel bounds and the axial force balance, as stated in the modules; the exclusion of the zero-weak-edge and one-weak-edge graphs; the Procrustes, Taylor-integrated Hessian and certificate-constant estimates; and the assembly implication. What the kernel does **not** contain is the enumeration of the $1\,055$ non-$C_s$ graphs and the certificate data those graphs carry: that is the replay and the manifest, parts (B) below.

What the kernel establishes is an implication: the abstract hypotheses imply the conclusion. The numeric hypotheses of the assembly theorem — that the reference point is collision-free, centred, has a certified Gram eigenvalue lower bound and a certified reference error, that every minimiser is separated, that the incident filters and the exclusion of the $1\,055$ non-$C_s$ graphs hold, and that the rigidity ball carries the sliced Hessian certificate — are *not* produced inside Lean.

**(B) Verified by a separate exact-rational replay, outside Lean.** The Python drivers [`scripts/verify_all_non_cs.py`](scripts/verify_all_non_cs.py) and [`scripts/verify_cs_v5.py`](scripts/verify_cs_v5.py) replay the combinatorial census, the 36-case separation interval cover, the subcluster tables, the ten exclusion stages over the $1\,055$ non-$C_s$ graphs, and the $C_s$ localisation tree. The replay uses rational arithmetic and does not import a semidefinite solver, so no floating-point tolerance enters the exclusions; the tightest non-$C_s$ certificate still clears $U_8$ by $1.375 \times 10^{-5}$, and the stored report records $\texttt{clarabel\_imported} = \textrm{false}$. The localisation tree has $5\,927$ nodes and $2\,964$ terminal leaves, exhausted by $2\,685$ exclusions and $279$ uniqueness glues, with no open leaf.

The certificate data themselves are **not** in this repository, and they are **not yet publicly distributed**: the archival package is to be deposited at Zenodo and the companion manuscript still carries a placeholder DOI (`10.5281/zenodo.PENDING`), so the replay command below cannot currently be run end-to-end from public sources. What *is* committed here is the binding. [`manifest/master_non_cs_manifest.json`](manifest/master_non_cs_manifest.json) holds $1\,056$ per-graph records ($1\,060$ file references) indexing **$459$ distinct files** by path and **SHA-256 digest**: precisely the $458$ non-$C_s$ exclusion-stage files (the combinatorial census with its per-graph records, and the ten exclusion stages with their dual and Farkas certificates) together with `benchmarks.json`. The compressed certificate bodies (`.json.gz`, some hundreds of megabytes in total) are not committed to git. Outside those $459$ distinct files lie the $C_s$ localisation certificate trees (`localization_tree*.json.gz`), the upstream local and rigidity certificates, and the Stage 3–5 subcluster table snapshots; the manifest carries no digest for them, and the manuscript's archival-package list enumerates them separately as additional contents.

**(C) Imported from prior work.** Four constants — the subcluster bounds $L_5, L_6, L_7$ and the diameter bound $D_8 < 24827/10000$ — are published results for the six- and seven-particle problems (arXiv:2611.37098), not recomputed here. The replay checks that its recomputed subcluster tables agree exactly with the stored Stage 3–5 snapshots *given* those constants; it does not re-run the published proofs. It does, however, re-derive the consequence drawn from the diameter bound: the driver [`scripts/verify_all_non_cs.py`](scripts/verify_all_non_cs.py) partitions the distance interval into $1\,024$ subintervals $[a, b]$, computes the interval lower bound $v(a) + v(D_8 - b)$ using opposite endpoints on each subinterval, takes the minimum over all $1\,024$ subintervals, combines it with $L_6$ (six leftover particles) and $L_7$ (three twofold pairs), and checks that the resulting diameter margin exceeds $U_8$ strictly (stored margin $\approx 1.311 \times 10^{-4}$). This is the quantitative form of the imported bound used in the manuscript, and it is reproduced rather than assumed. This is the irreducible external dependence of the result.

Neither half alone is a proof of the main theorem: the replay does not run inside Lean, and Lean does not consume the replay receipts. What is claimed here is the conjunction, and the manuscript states it in the same terms.

---

## Directory Layout

| Path | Contents |
|---|---|
| `LJ8SoundnessKernel.lean`, `LJ8UpperAndSeparation.lean`, `LJ8SparseGraphExclusion.lean`, `LJ8RigidityUniqueness.lean` | The four modules (78 public theorems) |
| `Main.lean` | Import entry point for the suite |
| `manifest/master_non_cs_manifest.json` | Per-graph exclusion records for the $1\,055$ non-$C_s$ graphs, with certificate paths and SHA-256 digests |
| `manifest/master_cs_localization_receipt.json` | Receipt of the $C_s$ localisation tree replay |
| `manifest/master_full_lj8_report.json` | Full replay report: stage table, separation check, subcluster tables, combinatorial census, termination status |
| `scripts/verify_all_non_cs.py` | Exact-rational replay of the census, separation, subcluster tables and the ten non-$C_s$ exclusion stages |
| `scripts/verify_cs_v5.py` | Replay of the $C_s$ localisation tree |
| `paper/main.tex`, `paper/references.bib`, `paper/main.bbl` | Companion arXiv manuscript |

---

## Reproduction and Verification

The Lean side compiles and audits on its own; the exact-rational replay is a separate command that needs the unpacked archival package.

```bash
# Compile the four modules
LEAN_NUM_THREADS=4 lake build Conjectures.LJ8GlobalMin.Main

# Axiom audit of the assembly theorem and of the certificate constant checks
bash scripts/verify_axioms.sh --profile standard_only \
     Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness \
     LJ8RigidityUniqueness.lj8_global_uniqueness_assembly \
     LJ8RigidityUniqueness.certificate_gram_error_margin

# The first two declarations of the soundness kernel, same call shape, executable as written
bash scripts/verify_axioms.sh --profile standard_only \
     Conjectures.LJ8GlobalMin.LJ8SoundnessKernel \
     LJ8SoundnessKernel.ljPair_eq_square LJ8SoundnessKernel.ljPair_ge_neg_one

# Whole-repository catalog audit, including the 78 declarations registered here
python3 -B scripts/check_repo.py
```

`scripts/verify_axioms.sh` takes a module name followed by one or more fully qualified declaration names and has no wildcard form, so the full 78-declaration audit is four calls of this shape, one per module, each passing verbatim that module's list from the `verified_declarations` block of the `Conjecture-LJ8-GlobalOptimality` entry in [`formalization.yaml`](../../formalization.yaml).

The exact-rational replay needs Python $\ge 3.11$ with NumPy and SciPy, without Clarabel, and an unpacked copy of the certificate archive, which is not publicly available yet (see part (B) above). Run both commands from the repository root:

```bash
export LJ8_ARCHIVE_ROOT=/path/to/unpacked/archive
```

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
nice -n 10 python3 -B Conjectures/LJ8GlobalMin/scripts/verify_all_non_cs.py \
  --workers 8 --include-cs "$LJ8_ARCHIVE_ROOT/lj8_cs_localize_v5"
```

Both commands were run to completion by the authors against the full archive before this registration; the Lean audit reports `[propext, Classical.choice, Quot.sound]` for every declaration, and the replay reports `status = verified`, `total_failures = 0`.

---

## Prior Work and Context

- J. E. Lennard-Jones (1924), the pair potential itself.
- D. J. Wales and J. P. K. Doye (1997), basin-hopping putative global minima for Lennard-Jones clusters up to $110$ atoms; the $N = 8$ value has been stable since.
- C. D. Maranas and C. A. Floudas (1994), deterministic global optimisation for small molecules; deterministic certificates were previously available only up to $N \le 6$ and only to floating-point tolerance.
- X. Li (2026, arXiv:2611.37098), exact global optimality and uniqueness for the six- and seven-particle problems by distance-graph reduction, rational Bernstein supports, centred Gram relaxations and interval Newton contraction; the source of the four imported constants above.
- L. Shen (2026, arXiv:2611.09925), an independent graph-geometric proof for seven particles.

Methods used here: Burnside counting of weak distance graphs, exact rational linear and semidefinite dual certificates with Farkas alternatives (after Sherali–Adams RLT cuts and Lasserre-type relaxations), Krawczyk-operator certification of the stationary point, interval separation covers, and a Taylor-integrated Procrustes–Hessian rigidity ball for the unique $C_s$ case.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
