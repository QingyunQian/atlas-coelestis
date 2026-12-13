# Planar Lennard–Jones Global Optimality and Morse Cluster Structure

This directory contains the Lean 4 formalization suite registered in [`formalization.yaml`](../../formalization.yaml) as `Conjecture-2DLJ5to7-GlobalOptimality` (domain `Structure`, kind `conjecture`, status `proved`). It targets the global energy landscape of two classical cluster models in the *untruncated, unregularized* setting:

- the **Lennard–Jones pair potential** $V(r) = r^{-12} - 2r^{-6}$ (well depth $1$ at unit separation) for planar configurations of $N$ particles, $N \in \{3, \dots, 8\}$, with the headline claims at $N = 5, 6, 7$;
- the **Morse pair potential** $V_\rho(r) = (e^{\rho(1-r)} - 1)^2 - 1$ for three-dimensional clusters, where the headline results are the exact global minimizer at $N = 4$ and the D$_{2d}$/C$_s$ competition at $N = 8$ as a function of the range parameter $\rho$.

> **Verification status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **106 kernel-verified declarations** across **4 Lean modules** (all registered as entry modules in [`formalization.yaml`](../../formalization.yaml)), compiling with **zero `sorry`**, **zero `native_decide`**, and the **`standard_only`** axiom profile $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$. None of the 106 theorems depend on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any locally approved axiom.

---

## Honest Scope, Novelty and Trust Boundary

This section is deliberately explicit about what the Lean kernel proves and what it does not, because the two layers of evidence are different in kind.

### Novelty claim

The first-of-its-kind claim of this suite is limited to the **planar ($d = 2$), untruncated, non-regularized Lennard–Jones problem with $N = 5, 6, 7$ particles**: global minimality of the certified configurations together with uniqueness of the global minimizer up to rigid motions and particle relabeling. That scope is the claim; nothing beyond it is asserted here.

The planar $N = 4$ case is **not** claimed as new. It was established by **Senping Luo, [_arXiv:2611.16990_](https://arxiv.org/abs/2611.16990)**, whose 2D $\mathrm{LJ}_4$ result this suite uses as a benchmark and as an independent consistency check; the certificate set in [`certificates/`](certificates/) still covers $N = 4$ so that the same harness can be replayed against it, but the priority claim for $N = 4$ belongs to that work.

The planar $N = 3$ case is proved here unconditionally and entirely inside Lean (`LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique`): every collision-free three-particle configuration satisfies $E \ge -3$, and equality holds exactly when all three pairwise squared distances equal $1$.

### Two-layer evidence, stated plainly

| Layer | What it is | Kernel-checked? |
|---|---|---|
| **Lean layer — 106 theorems** | The general soundness theory that turns a dual / interval-arithmetic certificate into a rigorous energy bound; the moment, positivity and rigidity lemmas those bounds rest on; the explicit witness configurations together with their verified energy upper bounds; and the assembly theorems that convert exclusion of all competing graphs plus a strict local minimum into global optimality and uniqueness. | **Yes.** Every one of the 106 declarations is a theorem of the Lean kernel under `standard_only`. |
| **Certificate layer — 198 bodies** | The concrete numerical instances for $N = 4, 5, 6, 7$: graph localization trees, exclusion of non-candidate graphs, the minimum-separation (star-budget) budgets, the rigidity radius, and the rational sum-of-squares / interval-arithmetic rows for every lifted constraint family. | **No.** Their arithmetic is produced and replayed by the external certifier; the kernel does not re-evaluate them. |

The split is worth naming layer by layer, because the two are checked by different machinery and neither one implies the other:

- **(a) In-repository Lean 4 kernel verification.** The 106 registered theorems are checked by the Lean kernel directly from the sources in this directory, under the `standard_only` axiom profile: the general soundness framework, the certificate-to-bound contract, the moment, positivity and rigidity lemmas, the conditional assembly theorems, the collision-free separation and non-congruence arguments, and the rational witness upper bounds for both the Lennard–Jones and the Morse configurations.
- **(b) Author-run interval-arithmetic replay.** The concrete numerical closure of the certificate leaves for $\mathrm{LJ}_5$, $\mathrm{LJ}_6$ and $\mathrm{LJ}_7$ — localization trees, exclusion of competing graphs, star budgets, rigidity radius, and the interval rows behind each certified energy window — is computed and replayed outside Lean. The in-repository trace of that run is the author's report [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json). The certifier sources and the 198 certificate bodies are not part of this repository; both are scheduled for external Zenodo deposit, and until that deposit is public layer (b) cannot be independently reproduced from this repository alone.

Consequences that follow from this split, and that are not papered over anywhere in this directory:

1. The global-optimality conclusions for $N = 5, 6, 7$ are **computer-assisted**: the logical scaffolding is kernel-verified, the numerical exclusion data is not. In Lean this shows up structurally — `GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly` and `..._of_stationary_gluing` take the sliced-Hessian certificate, stationarity and collision-freeness of the candidate, symmetry invariance, the sublevel cap, the sublevel-set partition, the exclusion of non-candidate graph classes and the gluing hypothesis as **explicit hypotheses**, and they are theorems *conditional* on those hypotheses. What the kernel certifies is the assembly step: whenever those inputs hold, global minimality and uniqueness up to congruence follow. The kernel does not certify that the numerical inputs are themselves satisfiable, and no statement in this directory asserts that a given hypothesis set cannot hold vacuously; supplying non-vacuous inputs is exactly the job of layer (b).
2. The 198 certificate bodies (approximately 39 MiB of compressed JSON) are **not stored in this git repository** and are **not yet publicly distributed** (scheduled for external Zenodo archival; pending public deposit). Only their digests are committed here, in [`certificates/manifest.json`](certificates/manifest.json): 198 entries keyed by archive path, each a SHA-256 digest (`N7`: 144, `N6`: 43, `N5`: 8, `N4`: 3). [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json) is the author-run replay summary: `status: verified`, `total_failures: 0`, `sha256_manifest_count: 198`, `open_leaves: 0` at every level, and `uniqueness_proved: true` at every level.
3. Any consumer who wants end-to-end numerical trust should do both: fetch the bodies from the external archive and check them against `manifest.json`, **and** audit the 106 Lean declarations with `scripts/verify_axioms.sh`. Either check alone is incomplete, and this README does not claim otherwise.

### Boundaries that make the statements precise

- The two potentials are functions of different variables and have different domains in the Lean sources. `ljPair` is a function of the **squared** distance $q = \lVert x_i - x_j \rVert^2$ and diverges as $q \to 0$, so every Lennard–Jones global-optimality statement carries the hypothesis `CollisionFree X`, meaning `∀ i j, i ≠ j → 0 < sqDist X i j`, or restricts to configurations that satisfy it. `morsePair ρ` is a function of the **distance** $r = \sqrt{q}$ and stays finite at coincidence: at $r = 0$ it takes the value $(e^{\rho} - 1)^2 - 1$. Consequently `MorseSeparationAndTransition.morse4_global_min_and_unique` is stated for every `X : Config 3 4` with no collision-freeness hypothesis at all.
- The Lennard–Jones separation lemma carries an explicit short-branch hypothesis. `LJ2DSeparationAndWitness.ljPair_eliminates_short_weak` takes `τ ≤ 1`, the hypothesis `ljShortSq τ < q`, and the weak-pair inequality `-τ ≤ ljPair q`, and concludes $q^{-3} \le 1 - \sqrt{1 - \tau}$. The weak inequality alone is not enough: it also holds on the compressed branch $q \le$ `ljShortSq τ`, where no such upper bound on $q^{-3}$ (equivalently, lower bound on $q$) is available. The short-branch exclusion is what turns the energy budget into a positive minimum separation.
- Neither potential is truncated, cut off, or smoothed: `ljPair` and `morsePair` are the literal expressions above, evaluated at the literal squared distance $q$ (for `ljPair`) and literal distance $\sqrt{q}$ (for `morsePair`). No `ite` guard, no "beyond the cutoff the energy is zero" convention.
- Equality statements are characterized exactly rather than estimated. For $N = 3$ in the plane the equality set is *all* unit equilateral triangles; for Morse $N = 4$ in space it is *all* unit regular tetrahedra. Both are stated as `↔ ∀ i j, i ≠ j → …`.
- The certified bounds are strict inequalities at explicit decimal constants, chosen on the safe side of the certified rational intervals. For example the planar minimizers satisfy, from the certificate report,

  $$-7.178023755 \le \min E_5 \le -7.1780237, \qquad -12.534866518 \le \min E_7 \le -12.5348665,$$

  where the left endpoints are the proved rational lower bounds $\texttt{L\_N\_proved}$ and the right endpoints are the kernel-verified upper bounds below.
- The $N = 8$ Morse phase transition is *conditional*: `morse8_structural_phase_transition` assumes that every global minimizer at $\rho = 3$ agrees with `Y_D2d_3` up to particle relabeling in all squared distances to within a tolerance $\varepsilon < 1/2$, that every global minimizer at $\rho = 6$ agrees with `Y_Cs_6` the same way, and concludes that no global minimizer at $\rho = 3$ is rigidly permutation-equivalent to a global minimizer at $\rho = 6$. The tolerance is essential and not cosmetic: the eight-decimal rational witnesses are high-precision approximations rather than exact critical configurations, and any hypothesis set that demands exact congruence with them is false. The unconditional parts are the certified energy windows, the crossover existence, and the non-congruence of the two explicit witness configurations.
- No claim is made about $N \ge 9$ in the plane, about three-dimensional Lennard–Jones, or about the Morse problem at $N \ne 4, 8$.

---

## Formally Proved Results

Throughout, a configuration is `Config d N := Fin N → Fin d → ℝ`, squared distance is `sqDist X i j = ∑ a, (X i a - X j a)^2`, and the energies are

$$E^{\mathrm{LJ}}_N(X) = \sum_{i<j} \big(\lVert x_i - x_j \rVert^{-12} - 2\lVert x_i - x_j \rVert^{-6}\big), \qquad E^{\mathrm{M}}_N(X) = \sum_{i<j} \big[\big(e^{\rho(1 - \lVert x_i - x_j\rVert)} - 1\big)^2 - 1\big].$$

### 1. Certified planar Lennard–Jones landscape (`LJ2DSeparationAndWitness.lean`, 19 theorems)

- **Pair-potential analysis.** `ljPair_ge_neg_one` ($V \ge -1$ everywhere), the strict anti-monotonicity on $(0,1]$ and strict monotonicity on $[1,\infty)$ (`ljPair_strictAntiOn`, `ljPair_strictMonoOn`), the equality case `ljPair_eq_neg_one_iff` ($V(q) = -1 \iff q = 1$ for $q > 0$), and the two-branch threshold description `ljPair_ge_neg_tau_iff_branches`.
- **Short-range exclusion.** `ljPair_eliminates_short_weak` converts the pair of hypotheses `ljShortSq τ < q` (exclusion of the compressed branch, where $V(q) \ge -\tau$ also holds) and $V(q) \ge -\tau$ into the quantitative separation $q^{-3} \le 1 - \sqrt{1 - \tau}$, with `ljShortSq` the corresponding squared threshold. Together with the star budget this is the mechanism by which a certified energy budget forces a positive minimum separation.
- **Exact planar three-particle minimum.** `lj2d_3_global_min_and_unique`: for every `CollisionFree X : Config 2 3`, $E^{\mathrm{LJ}}_3(X) \ge -3$, and $E^{\mathrm{LJ}}_3(X) = -3$ iff every pairwise squared distance is $1$. Attained by `equilateralConfig`, as certified in `lj2d_3_equilateral_witness`.
- **Kernel-verified witness upper bounds.** `lj2d_4_witness_upper_bound` ($E < -5.0734208$), `lj2d_5_witness_upper_bound` ($E < -7.1780237$), `lj2d_6_witness_upper_bound` ($E < -9.3582743$), `lj2d_7_witness_upper_bound` ($E < -12.5348665$), `lj2d_8_witness_upper_bound` ($E < -14.6839901$). Each is stated and proved as `CollisionFree config ∧ ljEnergy 2 N config < bound`, where the coordinates are rationals on the grid $1/10^5$ taken from the landscape survey — so the kernel checks both collision-freeness and the strict energy inequality exactly, in rational arithmetic, with no interval slack on the Lean side.
- **A second, geometric $N = 7$ witness.** `lj2d_7_centered_hexagon_upper_bound`: the center plus a regular hexagon of radius $0.996435$ (`centeredHexagonConfig`) is collision-free and also satisfies $E < -12.5348665$. Two structurally different configurations satisfy the same strict upper bound. Nothing about basin width, basin curvature, or the relative geometric frustration of the two potentials is asserted here, and these energy upper bounds do not support such a conclusion.
- **Sublevel star budget.** `lj2d_sublevel_star_budget_rmin`: if $E^{\mathrm{LJ}}_N(X) \le U$ and every $(N-1)$-particle deletion has energy at least $L_{\text{prev}}$, then for every $i \ne j$,
  $$V\big(\lVert x_i - x_j\rVert^2\big) \le U - L_{\text{prev}} + N - 2.$$
  Combined with `ljPair_eliminates_short_weak`, this turns an energy window into an explicit lower bound on the minimum pairwise distance; that is exactly the hypothesis the rigidity and gluing arguments need.
- **Stationary first-order conditions.** `ljEnergy_hasDerivAt_translateParticle_zero` (moving one particle has zero directional derivative at a stationary point), `lj2d_stationary_axial_force_balance` (per-pair force balance with the remaining particles), and `lj2d_stationary_virial_zero` (vanishing virial sum over unordered pairs).
- **Planar four-point separation.** `plane_four_points_max_sqDist_ge_two_rmin_sq`: four planar points at mutual squared distance $\ge a > 0$ always contain a pair at squared distance $\ge 2a$. This excludes the degenerate "all pairs equally short" geometry and is the combinatorial input for the small- $N$ localization.

### 2. Soundness kernel: certificates, moments and graph budgets (`GeneralSoundnessKernel.lean`, 31 theorems)

- **Edge/tensor algebra.** `edge_inner_eq_sqDist`, `traceless_tensor_gram_sum_squares`, `traceless_tensor_gram_psd` together with the dimension-specialized `..._dim2` and `..._dim3`, `lifted_tensor_entry_eq`, `traceless_tensor_lifted_cut_nonneg`. The traceless edge tensor is positive semidefinite in dimension $2$ and $3$, which is what makes the lifted SDP relaxation tight enough to be useful at exactly these dimensions.
- **Centred Gram calculus.** `centered_gram_psd`, `centered_gram_sqDist`, `centered_gram_eq_double_centered`, `double_centered_distance_psd`, `centered_gram_trace_sq_le`, `sum_sqDist`, `sum_sqDist_sq`.
- **Moment inequalities.** `rank_d_distance_moment_ineq` and `rank_d_centered_distance_moment_ineq` (with the `_dim2`/`_dim3` specializations): the rank-$d$ moment inequality relating $\sum q_e^2$ to $(\sum q_e)^2$ over the edge set, valid for configurations of rank at most $d$. This is the analytic engine behind `plane_four_points_max_sqDist_ge_two_rmin_sq`.
- **Lift positivity.** `shor_lift_psd`: the Shor lift of the squared-distance vector has a positive semidefinite block structure.
- **Certificate soundness.** `lp_sdp_dual_certificate_sound`, `farkas_infeasibility_sound`, and the zero-residual specializations `lp_sdp_dual_certificate_sound_of_zero_residual` and `farkas_infeasibility_sound_of_zero_residual`. The semantics are as strong as they should be: any dual-feasible combination of interval/lifted rows bounds the energy from below, and any Farkas combination proves infeasibility of a competing graph's feasible set. **These four theorems are the formal contract that the external certificate bodies are checked against**; they are the reason a certificate body can be trusted to imply an energy bound at all.
- **Combinatorial energy budgets.** `unordered_pairs_card`, `energy_ge_weak_edge_count`, `weak_edge_count_le` (if the energy is at most $U$ and every pair with $V \ge -\tau$ contributes at most that much, the number of weak pairs is bounded), `retained_pairs_card`, `incident_pairs_card`, and `vertex_deletion_energy_lower_bound`.

### 3. Rigidity, coercivity and the assembly of global optimality (`GeneralRigidityUniqueness.lean`, 33 theorems)

- **Distance–Gram identities.** `gram_from_squared_distances` (centred Gram matrix recovered from the squared-distance matrix), `gram_frob_le_half_dist_sq`, `gram_diff_eq_sym_product`.
- **Procrustes alignment.** `orthogonal_group_isCompact`, `exists_orthogonal_procrustes` (a maximizer of the Procrustes score exists), `procrustes_cross_posSemidef`, `procrustes_orthogonal_to_rigid_motions`, `procrustes_gram_bound`, `procrustes_displacement_le_gram_error`.
- **Quantitative rigidity.** `projector_frobenius_contraction`, `sym_product_frobenius_lower`, `procrustes_configuration_gram_lower`, `procrustes_cross_gram_square_lower`, `procrustes_cross_gram_lower`, `procrustes_midpoint_gram_lower`, `procrustes_displacement_bound`: a positive definiteness gap in the cross-Gram matrix forces a bounded displacement, which is what makes the next slice's slice radius $R$ meaningful.
- **Gluing.** `procrustes_glue_of_gram_bound`, `procrustes_glue_of_distance_bound`, `congruent_collisionFree`, `gram_center`, `centered_center`, `pairEnergy_symmetryInvariant`: any competitor within the rigidity radius of the candidate, with no larger energy, is congruent to it.
- **Second-order coercivity.** `taylor_second_order_integral_remainder`, `taylor_second_order_integral_coercivity` (an exact integral remainder along the rigid slice), `gershgorin_lower_bound`, `gershgorin_posDef`, `sliced_hessian_integral_coercivity`, and `sliced_hessian_strict_minimum`. The latter is the heart of strict local minimality: a `SlicedHessianCertificate` — symmetric integrated Hessian, positive Gershgorin margins, slice-basis spanning, and per-slice quadratic lower bounds along the path — plus stationarity gives $E(Y) < E(Y + D)$ for every nonzero rigid-slice displacement $D$ within radius $R$.
- **Assembly.** `isOpen_collisionFree`, `global_minimizer_stationary`, `congruent_globalMinimizer`, and the two capstones `global_optimality_and_uniqueness_assembly` and `global_optimality_and_uniqueness_of_stationary_gluing`. Given the certificate, stationarity, collision-freeness of the candidate, symmetry invariance, a sublevel cap $U$, a partition of the sublevel set by weak-graph class, exclusion of every non-candidate class, and the gluing property, both conclude
  $$\text{GlobalMinimizer } E\ Y \;\wedge\; \big(\forall X,\ \text{GlobalMinimizer } E\ X \leftrightarrow \text{congruent } X\ Y\big).$$

### 4. Morse clusters: the tetrahedron and the D$_{2d}$/C$_s$ transition (`MorseSeparationAndTransition.lean`, 23 theorems)

- **Pair-potential analysis at range $\rho$.** `morsePair_ge_neg_one`, `morsePair_eq_neg_one_iff`, `morsePair_strictAntiOn`, `morsePair_strictMonoOn`, `morseU_sq_hasDerivAt`, `morseU_sq_second_deriv`, `morseU_sq_second_deriv_pos` (strict convexity in the squared variable: for $\rho > 0$ the function $q \mapsto e^{\rho(1 - \sqrt{q})}$ has positive second derivative at every $q > 0$), `morseU_sq_strictConvexOn` (the same function is strictly convex on $(0, \infty)$). Note that the convex function is $q \mapsto e^{\rho(1-\sqrt{q})}$ itself, not its square $U_\rho^2$.
- **Certified exponential bounds.** `exp_taylor_lower_bound` and `exp_taylor_upper_bound`: rigorous rational sandwich bounds for $e^y$ on $[0, 1/2]$, used to certify the $N = 8$ witness energies exactly.
- **Exact three-dimensional four-particle minimum.** `morse4_global_min_and_unique`: for every $\rho > 0$ and every `X : Config 3 4`, $E^{\mathrm M}_4(X) \ge -6$, with equality iff every pairwise distance equals $1$; attained by `morse4Tetrahedron`, the regular tetrahedron with edge $1$ (`morse4_tetrahedron_attains`).
- **Sublevel and stationarity machinery.** `morse_sublevel_star_budget_rmin` (the Morse analogue of the star budget), `morse_stationary_virial_zero`, `morse_stationary_axial_force_balance`.
- **The $N = 8$ D$_{2d}$ versus C$_s$ competition.** `morse8_witnesses_collisionFree` (both eight-particle rational witnesses are collision-free), `morse8_rho3_D2d_upper_bound` ($E^{\mathrm M}_8(\mathrm{D}_{2d}) < -22.0428$ at $\rho = 3$), `morse8_rho6_Cs_upper_bound` ($E^{\mathrm M}_8(\mathrm{C}_s) < -19.3273$ at $\rho = 6$), `morse8_rho3_D2d_lt_Cs` and `morse8_rho6_Cs_lt_D2d` (the ordering reverses between the two range parameters), `exists_morse8_energy_crossover` (continuity in $\rho$ gives a crossing $\rho \in (3, 6)$), `morse8_D2d_not_equiv_Cs` (the two classes are genuinely non-congruent, via the diameter certificate $3.8 < \lVert x_2 - x_7\rVert^2$ versus an all-pairs bound of $2.8$), and `morse8_structural_phase_transition` (if every global minimizer at $\rho = 3$ lies within squared-distance tolerance $\varepsilon < 1/2$ of `Y_D2d_3` up to relabeling, and likewise at $\rho = 6$ for `Y_Cs_6`, then the two global-minimizer classes are disjoint).

---

## Directory Layout

| Path | Contents | Registered Declarations |
|---|---|---:|
| [`GeneralSoundnessKernel.lean`](GeneralSoundnessKernel.lean) | Distance/tensor algebra, centred Gram calculus, rank-$d$ moment inequalities, Shor lift positivity, LP/SDP dual and Farkas certificate soundness, energy and graph budgets | 31 |
| [`GeneralRigidityUniqueness.lean`](GeneralRigidityUniqueness.lean) | Procrustes alignment, quantitative rigidity and gluing, sliced-Hessian coercivity, global minimality and uniqueness assembly | 33 |
| [`LJ2DSeparationAndWitness.lean`](LJ2DSeparationAndWitness.lean) | Planar Lennard–Jones pair analysis, exact $N = 3$ minimum, certified witnesses for $N = 4, \dots, 8$, star budgets, stationary conditions | 19 |
| [`MorseSeparationAndTransition.lean`](MorseSeparationAndTransition.lean) | Morse pair analysis, exact $N = 4$ tetrahedron minimum, $N = 8$ D$_{2d}$/C$_s$ witnesses, crossover and phase transition | 23 |
| [`Main.lean`](Main.lean) | Entry module importing all four | — |
| [`certificates/manifest.json`](certificates/manifest.json) | SHA-256 digests of the 198 external certificate bodies (N4: 3, N5: 8, N6: 43, N7: 144) | — |
| [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json) | Replay summary for the certificate set: per-$N$ proved energy windows, gap/exclusion counts, rigidity radius, row-family audit | — |
| **Total** | | **106** |

---

## Reproduction & Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans available via `lake exe cache get`):

```bash
# Build the suite and every module it imports
lake build Conjectures.MorseAnd2DLJ.Main

# Audit every registered declaration of this entry against the standard axiom profile
python3 -B - <<'PY'
import subprocess, yaml
entries = yaml.safe_load(open("formalization.yaml"))["entries"]
entry = next(e for e in entries if e["id"] == "Conjecture-2DLJ5to7-GlobalOptimality")
for group in entry["verified_declarations"]:
    subprocess.run(["bash", "scripts/verify_axioms.sh", "--profile", "standard_only",
                    group["module"], *group["declarations"]], check=True)
PY
```

`scripts/verify_axioms.sh` also checks the defining module of every declaration, so a name that has been moved or an entry that points at the wrong module fails loudly rather than silently. For a single module the invocation is, for example,

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique \
  LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
```

Three checks are in scope, and only the first is self-contained in this repository.

1. **Kernel verification of the 106 theorems** — the `lake build` and `scripts/verify_axioms.sh` invocations above. Self-contained: everything needed is in the tree.
2. **File-integrity verification of the certificate bodies against the locked SHA-256 manifest** (requires downloading the 198 external bodies once the Zenodo deposit is public). This is exactly what the `sha256sum -c` block below does: it confirms that each of the 198 downloaded bodies is byte-identical to the digest pinned in [`certificates/manifest.json`](certificates/manifest.json). It does **not** replay interval arithmetic, it does not re-run the localization or exclusion trees, and a digest match says only that you hold the same bytes as the author — nothing about whether those bytes are correct.
3. **Numerical replay of the certificates themselves** — the interval arithmetic over every leaf, the localization and exclusion trees, the star budgets and the rigidity radius. This needs the full certificate bodies *and* the author's certifier with its replay entry point. Neither is in this git repository yet (the exact replay script name and CLI command are not publicly released yet; both are scheduled to ship and be documented with the pending external Zenodo deposit). Until that deposit is public, layer (b) rests on the author's recorded run in [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json) and cannot be independently reproduced from this repository alone.

The integrity check, for reference:

```bash
# 1. Fetch the 198 bodies from the associated Zenodo deposit.
# 2. Check every body against the pinned digests (file integrity only, see above).
sha256sum -c <(python3 -B - <<'PY'
import json
for path, digest in json.load(open("Conjectures/MorseAnd2DLJ/certificates/manifest.json"))["archives"].items():
    print(f"{digest}  {path}")
PY
)
```

The author's replay report [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json) records `status: verified`, `total_failures: 0`, `open_leaves: 0` at every $N \in \{4,5,6,7\}$ and `uniqueness_proved: true` at every $N$, with a minimum-separation radius of $2237/2500$ and a rigidity radius $R_{\max} = 1/32$. Those figures describe the external interval-arithmetic run of layer (b); they are not kernel-checked claims.

---

## References

- J. E. Lennard-Jones, *On the determination of molecular fields. II. From the equation of state of a gas*, Proc. Roy. Soc. Lond. A **106** (1924), 463–477.
- P. M. Morse, *Diatomic molecules according to the wave mechanics. II. Vibrational levels*, Phys. Rev. **34** (1929), 57–64.
- M. R. Hoare and P. Pal, *Physical cluster mechanics: statistical thermodynamics and configurational energy minimization of monatomic systems*, Adv. Phys. **20** (1971), 161–196.
- D. J. Wales and J. P. K. Doye, *Global optimization by basin-hopping and the lowest energy structures of Lennard-Jones clusters containing up to 110 atoms*, J. Phys. Chem. A **101** (1997), 5111–5116.
- S. Luo, *How to arrange four points in the plane*, [arXiv:2611.16990](https://arxiv.org/abs/2611.16990).

## Attribution

Contributors: `Gemini, Claude, GPT, Keqin Hu` (Oasis Era; human academic responsibility: `Keqin Hu`).

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
