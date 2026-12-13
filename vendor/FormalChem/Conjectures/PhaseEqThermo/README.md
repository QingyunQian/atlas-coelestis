# Phase-Equilibrium Thermodynamics: A Machine-Verified Strict Convexity Criterion for NRTL

This directory holds a Lean 4 (version 4.36.0) formalization suite registered in
[`formalization.yaml`](../../formalization.yaml) as `Conjecture-PhaseEq-NRTL-Wilson`
(domain `Thermodynamics`, status `proved`). It covers a closed-form *sufficient*
criterion for strict convexity of the general $n$-component NRTL Gibbs energy of
mixing with a fully asymmetric interaction matrix, together with machine-checked
companions for the Wilson equation, the Tsuboka–Katayama volume-corrected Wilson
equation, and the symmetric and asymmetric regular ternary solution. A companion
manuscript in ChemRxiv submission format is included under [`paper/`](paper/).

> **Verification status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **5 Lean modules**
> carrying **106 kernel-verified public theorems**, all with `standard_only`
> axioms (`{propext, Classical.choice, Quot.sound}`), with **zero `sorry`**,
> **zero `admit`**, **zero `axiom`** and **zero `native_decide`** anywhere in the
> five source files. Every one of the 106 declarations is individually registered
> in [`formalization.yaml`](../../formalization.yaml) and audited against its
> compiled `.olean` artefact by [`scripts/verify_axioms.sh`](../../scripts/verify_axioms.sh).

---

## The question the suite answers

A phase-equilibrium calculation reduces to one question: given a Gibbs energy of
mixing $g$ and a feed composition $z$, does the tangent-plane distance
$\mathrm{TPD}(w;z)=\sum_i w_i\bigl(\mu_i(w)-\mu_i(z)\bigr)$ stay nonnegative on the
composition simplex? If it does, the feed is stable as one phase; if not, it
splits. Michelsen's formulation [4] turned this into a global minimization over a
nonconvex landscape whose local-minimum count grows with the number of
components.

The NRTL model of Renon and Prausnitz [2] is the standard activity-coefficient
model for partially miscible liquid mixtures, and its excess Gibbs energy is a
ratio of linear forms,
$$
\frac{g^{E}}{RT}(x)=\sum_{i=1}^{n}x_i\frac{N_i(x)}{D_i(x)},\qquad
D_i(x)=\sum_{k=1}^{n}G_{ki}x_k,\quad
N_i(x)=\sum_{k=1}^{n}\tau_{ki}G_{ki}x_k,\quad
G_{ij}=\exp(-\alpha_{ij}\tau_{ij}).
$$
That rational structure is what makes the model flexible and what makes its
curvature hard to control: the denominators can become small in dilute regions,
so a parameter set that is stable at the equimolar composition may still demix
near a corner.

The suite's central result is that two scalars computed from the tabulated
matrices in $O(n^{2})$ arithmetic — a denominator oscillation measure $d$ and a
$\tau$-weighted oscillation measure $b$ — decide the question outright whenever
$2(1+d)b<1$ holds. No eigenvalue computation, no root finding, no iteration.

---

## Formally Proved Results

The suite is organized as five modules plus an aggregating `Main` module:
[`Defs.lean`](Defs.lean) (4 public theorems), [`Wilson.lean`](Wilson.lean) (23),
[`TsubokaKatayama.lean`](TsubokaKatayama.lean) (14),
[`RegularSolution.lean`](RegularSolution.lean) (40) and [`NRTL.lean`](NRTL.lean)
(25). All declarations live in the single flat namespace `PhaseEqThermo`.

### 1. Setting and the phase-split pivot (`Defs.lean`, 4 theorems)

The common vocabulary is the positive orthant and the open composition simplex
(`convex_posOrthant`, `convex_openSimplex`), two formulations of the tangent
plane distance whose equality under $g(w)=\sum_i w_i\mu_i(w)$ is proved
(`tpdFromGrad_eq_tpdFromChemPot`), and the phase-split predicate
`IsPhaseSplit` (positive masses summing to one, at least two compositionally
distinct phases in the open simplex, mass balance, and a mixture energy no larger
than the feed energy — the inequality is non-strict, so an equal-energy split
counts).

The pivot of the whole development is `StrictConvexOn_no_phase_split`: if $g$ is
strictly convex on the open simplex, no phase split of any composition into any
finite number $k$ of distinct phases exists. Every "no phase split" corollary
below is an instantiation of this single inequality.

### 2. Wilson: unconditional strict convexity (`Wilson.lean`, 23 theorems)

For the Wilson equation [1], $g_\Lambda(x)=\sum_i x_i\log\bigl(x_i/(\Lambda x)_i\bigr)$:

- **Convexity from nonnegativity.** For $\Lambda_{ij}\ge0$ with a positive entry
  in each row, $g_\Lambda$ is convex on the positive orthant
  (`wilsonGmix_convexOn_posOrthant_of_nonneg`), via a purely real perspective
  inequality `perspective_log_convex` whose equality case is `perspective_log_eq_iff`.
- **Equality characterization.** For $\Lambda_{ij}>0$ and $t\in(0,1)$, the
  Gibbs energy is affine along the segment $[(1-t)x+ty]$ exactly when $y$ and
  $x$ lie on a common positive ray (`wilsonGmix_eq_iff_ray`, with the
  multiplicative form `wilsonGmix_eq_iff_ratios`). A positive ray meets the
  simplex once, so the model is strictly convex on the open simplex
  (`wilsonGmix_strictConvexOn_openSimplex`).
- **Closed-form TPD.** With $r_i=x_i(\Lambda z)_i/\bigl(z_i(\Lambda x)_i\bigr)$,
  the tangent-plane distance has the exact form
  $\mathrm{TPD}(x;z)=\sum_i x_i\bigl(\log r_i+1/r_i-1\bigr)\ge0$, with equality
  exactly at $x=z$ (`wilson_tpd_closed`, `wilson_tpd_nonneg`,
  `wilson_tpd_zero_iff`).
- **Consequences.** No negative TPD (`wilson_no_negative_tpd`), injectivity of
  the chemical-potential map (`wilson_chemPot_injective`), no interior
  common-tangent equilibrium (`wilson_no_common_tangent`) and no finite phase
  split for any $k$ (`wilson_no_phase_split`). The Euler identity
  (`wilson_euler`) and differentiability (`wilson_hasFDerivAt`) supply the
  standard thermodynamic bookkeeping used by those results.

The convexity of Wilson under positive interaction parameters is classical
[1, 5]; what this suite adds is a kernel-checked statement for arbitrary $n\ge2$
and arbitrary positive $\Lambda$, and the closed-form TPD identity.

### 3. Tsuboka–Katayama: where convexity breaks (`TsubokaKatayama.lean`, 14 theorems)

The Tsuboka–Katayama volume correction [3] adds a logarithmic term,
$g^{\mathrm{TK}}_{\Lambda,v}(x)=g_\Lambda(x)+\sum_i x_i\log\bigl(\sum_jx_jv_j/(v_i\sum_jx_j)\bigr)$.
The suite proves that it is homogeneous of degree one
(`tkWilsonGmix_homogeneous`), that it reduces identically to Wilson for equal
volumes (`tkWilsonGmix_equal_volumes`), and that the equal-volume case therefore
inherits strict convexity and the no-split conclusions
(`tkWilsonGmix_strictConvexOn_equal_volumes`,
`tkWilson_no_phase_split_equal_volumes`, `tkWilson_no_common_tangent_equal_volumes`).

For unequal volumes the suite exhibits a machine-checked binary witness with
$\Lambda=\begin{pmatrix}1&1/64\\1/64&1\end{pmatrix}$ and $v=(1,8)$: the
midpoint inequality fails at $t=1/4$ (`tkWilson_binary_midpoint_violation`),
hence the energy is not convex (`tkWilson_binary_not_convex`); the TPD taken
with respect to the equimolar point is strictly negative
(`tkWilson_binary_negative_tpd`); and a genuine two-phase common-tangent
equilibrium exists with both phases in the *open* simplex
(`tkWilson_binary_common_tangent`). Interiority is a theorem, not a numerical
observation: the entropy derivative $1+\log t\to-\infty$ at the endpoint, so no
finite-slope supporting line can touch a corner.

### 4. Regular ternary solutions (`RegularSolution.lean`, 40 theorems)

For the regular ternary solution with pair parameters $\omega=(\omega_{12},\omega_{23},\omega_{31})$:

- **Spinodal identity.** `regHessDet_spinodal` proves
  $\det H_{\mathrm{red}}\cdot x_1x_2x_3=1-2\sum_{i<j}\omega_{ij}x_ix_j-\Delta(\omega)\,x_1x_2x_3$
  with $\Delta(\omega)=\sum_{i<j}\omega_{ij}^2-2\sum_{\mathrm{cyc}}\omega_{ij}\omega_{jk}$,
  turning the spinodal question into the sign of a cubic on the closed simplex.
- **Global positive definiteness.** `regGlobal_posDef_iff` reduces it to three
  one-variable quadratic forms $F_k(t)=2-\omega_{ij}t-\omega_{ik}(1-t)+\omega_{jk}t(1-t)$
  being positive on $(0,1)$ and nonnegative at the endpoints; the equivalent
  discriminant formulation is `regGlobal_posDef_discriminant_iff`, resting on
  `regHess_posDef_iff` and `regQuadFace_discriminant_iff`. Positive curvature
  yields the no-split and no-common-tangent consequences through
  `regConvex_curvature_nonneg`, `regStrictConvex_of_faces_nonneg`,
  `regNoPhaseSplit_of_faces_nonneg` and `regNoCommonTangent_of_faces_nonneg`.
- **Meijering's interior island.** With $\omega=(-4,1.9,1.9)$ all three binary
  edges are convex ($\omega_{ij}<2$), yet at $z=(1/4,1/4,1/2)$ the spinodal
  polynomial equals $-9/10$ (`regIsland_spinodal`, `regIsland_not_convex`,
  `regIsland_binary_edges`): interior nonconvexity in the exact form described
  by Meijering [6].
- **Symmetric thresholds.** For the symmetric solution: strict convexity for
  $\omega\le2$ (`regSym_strictConvex`); centre curvature $(3-\omega)\sum_iv_i^2$
  with positive definiteness exactly for $\omega<3$ (`regCenter_curvature`,
  `regCenter_posDef_iff`, `regCenter_spinodal`); and four-phase contact at
  $\omega=4\log2$, where the centre and the three ordered points $(2/3,1/6,1/6)$
  and its permutations share a chemical potential, the centre is the global
  minimum with value $-\log3+\frac43\log2$, and the ordered points form a strict
  three-liquid equilibrium (`regFourPhase_contacts`, `regFourPhase_global`,
  `regFourPhase_minimum_value`, `regFourPhase_support`, `regFourPhase_LLLE`).
- **Parameter-only criteria.** Three-phase coexistence is guaranteed by
  $\min_{i<j}\omega_{ij}>\tfrac92\log3$ (`regThreePhase_of_large_pairs`), and is
  excluded by $|\omega_{23}|+|\omega_{12}-\omega_{31}|\le\tfrac14$ together with
  its cyclic variants, however large the remaining parameter
  (`regStrip_no_LLLE`, `regStrip_no_LLLE_cyclic`).
- **Candidate tricritical locus.** On the isosceles section
  $\omega_{12}=\omega_{13}=\alpha$, $\omega_{23}=\beta$, after longitudinal
  relaxation at fixed field (`regIso_restriction`,
  `regIso_relaxed_path_derivatives`, `regIso_effective_quartic`) the conditions
  $C_2=C_4=0$ reduce to $\beta=2/s$ and $\alpha=1/(4s)+1/(2(1-s))$
  (`regIso_tcp_iff`, `regIso_tcp_axis_curvature`); their intersection with
  $\alpha=\beta$ is the single point $s=7/9$, $\alpha=\beta=18/7$
  (`regIso_tcp_symmetric_iff`). This is a *candidate* locus, not a stable
  tricritical one: stability additionally requires a positive effective
  sixth-order coefficient along the same relaxed path and the global
  supporting-plane condition, neither of which is proved here. At $s=1/10$ the
  candidate point $(\alpha,\beta)=(55/18,20)$ has sixth-order coefficient
  $-71/1312200<0$, so it is not a stable tricritical point. The
  suite also proves the tilted-support ordering $18/7<11/4<4\log2$
  (`regTilted_parameter_interval`) and that a supporting plane with unequal
  coefficients touching an interior point lies strictly below the energy at the
  centre (`regTilted_support_below_center`).
- **Supporting scalar estimates.** `regEntropy_lower` bounds the entropy term
  from below and `regCentralRegion_positive` establishes positivity of the energy
  on the central region used by the three-phase argument.

### 5. NRTL: the strict convexity criterion (`NRTL.lean`, 25 theorems)

- **Exact structure.** `nrtlGmix_simplex`, `nrtlGmix_homogeneous`, `nrtl_euler`
  and `nrtl_hasFDerivAt` establish the domain, the degree-one homogeneity, the
  Euler identity and differentiability of the model. The exact directional
  second derivative is `nrtl_second_deriv`: along a mass-conserving direction $v$,
  $g''(0)=\sum_i v_i^2/x_i+\mathcal{E}(x,v)$, with the excess part
  $\mathcal{E}$ the quantity bounded below.
- **Sharp ideal bound.** `nrtl_ideal_curvature_lower` proves the $L^1$ bound
  $\sum_i v_i^2/x_i\ge\|v\|_1^2$, and `nrtl_ideal_curvature_sharp` shows the
  bound is attained (the constant cannot be improved within its class).
- **Excess curvature bound.** Under the per-entry predicate
  `NRTLConvexityBound` (the formal form of $\mathrm{Bound}(\tau,G,d,b)$:
  $d\ge0$, $b\ge0$, and two universally quantified column inequalities),
  `nrtl_excess_curvature_bound` gives
  $|\mathcal{E}(x,v)|\le2(1+d)b\,\bigl(\sum_i|v_i|\bigr)^2$.
- **The criterion.** `nrtl_curvature_pos_of_bound` and
  `nrtlGmix_strictConvexOn_of_bound` prove: if $G_{ij}>0$, `NRTLConvexityBound`
  holds, and $2(1+d)b<1$, then $g^{\mathrm{NRTL}}$ is strictly convex on the open
  composition simplex. The conclusion is asserted on the *open* simplex, under a
  *strict* inequality, and the condition is *sufficient, not necessary* — no
  converse is claimed. The consequences are
  `nrtl_no_phase_split_of_bound` (no split into any number of phases) and
  `nrtl_no_common_tangent_of_bound` (no interior common tangent).
- **Kernel-instantiated parameters.** `nrtl_symmetric_matrix` and
  `nrtl_symmetric_curvature_parameters` instantiate the closed forms
  $d=(1-q)/(2q)$, $b=t/(2q)$ for the symmetric cross-section
  $G_{ij}=q$, $\tau_{ij}=t$ off the diagonal ($i\ne j$), with diagonal entries
  $G_{ii}=1$ and $\tau_{ii}=0$, under the hypotheses $0<q\le 1$, $t\ge 0$, and
  prove that they satisfy `NRTLConvexityBound`;
  `nrtl_ternary_three_quarters_bound` and
  `nrtl_ternary_three_quarters_strictConvex` discharge the concrete case
  $\tau=3/4$, $\alpha=1/5$ end to end inside the kernel, with
  `nrtl_ternary_three_quarters_no_phase_split` and
  `nrtl_ternary_three_quarters_no_common_tangent` as consequences.
- **Where the criterion fails, and why that is not a prediction.** For
  $\alpha=1/5$ and $\tau=5\log2$ (so $G_{ij}=1/2$ off the diagonal,
  `nrtl_LLLE_matrix`) the criterion fails by an order of magnitude
  ($2(1+d)b=15\log2\approx10.397$), and yet the model has a strict three-liquid
  equilibrium: `nrtl_symmetric_strict_LLLE` proves the existence of three
  distinct interior compositions with equal chemical potentials and nonnegative
  TPD, i.e. `IsThreePhaseEquilibriumNRTL`. The proof is purely analytic — an
  interior global minimizer of a separable exact reduction
  (`nrtl_LLLE_simplex_formula`), with edge descent and a comparison at the centre
  — and uses no numerical input. `nrtl_LLLE_negative_tpd` shows the tangent plane
  at the equimolar composition lies strictly above the energy at the interior
  witnesses, and `nrtl_LLLE_not_convex` shows nonconvexity globally. Together
  they certify that the model is genuinely outside the certified region rather
  than marginally so.

---

## Scope, honesty and the trust boundary

Three layers of evidence appear in this directory, and they are kept separate.

**Kernel-checked theorems (106).** These are true in the sense of a checked
derivation from the three standard axioms by the Lean kernel, with no numerical
input. Every one is registered in
[`formalization.yaml`](../../formalization.yaml) and audited individually.
Consequences that follow *by paper argument* rather than by a kernel lemma are
identified as such below and are not counted among the 106.

**Paper-level bridges (not kernel lemmas).** Two passages are deliberately not
formalized as general kernel statements:

1. The closed-form oscillation parameters
   $d=\max_i\delta_i$ and $b=\max_i\delta_i^{(b)}$ imply the per-entry predicate
   `NRTLConvexityBound`, by pointwise $G_{ki}\ge\min_m G_{mi}$ and endpoint
   convexity of the shift map. The kernel theorems take `NRTLConvexityBound`
   itself as the hypothesis. For the symmetric cross-section the closed forms
   *are* instantiated inside the kernel
   (`nrtl_symmetric_curvature_parameters`), and the concrete case
   $\tau=3/4$, $\alpha=1/5$ is discharged end to end
   (`nrtl_ternary_three_quarters_strictConvex`).
2. Reading a `proved` criterion as a decision procedure is the paper's workflow
   argument; the kernel proves the implication, not the cost accounting.

**Lightweight numerical certificates (not kernel objects).** Two JSON files in
[`certificates/`](certificates/) record independent high-precision verifications:

| File | Contents | Scope |
|---|---|---|
| [`certificates/nrtl_llle_cert.json`](certificates/nrtl_llle_cert.json) | Krawczyk existence/uniqueness for the six chemical-potential equality equations — three components, for each of the two phase pairs — together with phase widths, local convexity boxes, non-degeneracy, and global TPD by branch-and-bound, for **two** ternary NRTL three-liquid witnesses (one fully asymmetric, one symmetric) | corroborates the numerical witnesses quoted in the manuscript; independent of Lean |
| [`certificates/regular_llle_analysis.json`](certificates/regular_llle_analysis.json) | The same procedure for **four** regular-solution witnesses, plus interval re-evaluation of the spinodal polynomial identity at each root | exploratory/numerical analysis of the regular-solution landscape |

Both files use 60-decimal-digit arithmetic with relative width below
$2^{-160}$ and directed rounding. They record the root boxes, the Krawczyk images
and aggregate partition summaries (leaf counts, maximum depth, and region-wise
TPD lower bounds, without per-leaf records), so the recorded intervals, Krawczyk
inclusions, and summary counts/minima can be checked for internal consistency.
What they do not contain is the generator: the
branch-and-bound script (`nrtl_llle_certify.py`) is not included in this
repository, and the full branch-and-bound partition and leaf-level bounds can
only be replayed once that script is archived publicly. Their validity rests on
the interval implementation, not on
the kernel; conversely,
`nrtl_symmetric_strict_LLLE` proves existence without exhibiting coordinates.
The two establish different things about the same model, and neither replaces
the other. The certificates are not used as hypotheses anywhere in the Lean
development.

The manuscript's floating-point scans are diagnostic only; nothing here rests on
them.

---

## Directory Layout

| Path | Contents | Public theorems |
|---|---|---:|
| [`Defs.lean`](Defs.lean) | Positive orthant, open simplex, tangent plane distance, phase-split predicate, the strict-convexity/no-phase-split pivot | 4 |
| [`Wilson.lean`](Wilson.lean) | Wilson equation: perspective inequality, convexity and strict convexity, ray equality characterization, closed-form TPD, no-split and no-common-tangent corollaries | 23 |
| [`TsubokaKatayama.lean`](TsubokaKatayama.lean) | Volume-corrected Wilson equation: homogeneity, equal-volume degeneracy, binary witness where convexity fails, interior common tangent | 14 |
| [`RegularSolution.lean`](RegularSolution.lean) | Regular ternary solution: spinodal identity, global positive-definiteness criteria, Meijering island, symmetric threshold chain, parameter-only LLLE criteria, candidate tricritical locus | 40 |
| [`NRTL.lean`](NRTL.lean) | NRTL: exact directional second derivative, sharp ideal bound, excess curvature bound, the strict convexity criterion, kernel-instantiated parameters, ternary three-liquid equilibrium where the criterion fails | 25 |
| [`Main.lean`](Main.lean) | Aggregate import module | — |
| [`certificates/`](certificates/) | Two JSON numerical certificates (independent of the kernel) | — |
| [`paper/`](paper/) | Companion manuscript ([`main.tex`](paper/main.tex)) and bibliography ([`refs.bib`](paper/refs.bib)) | — |
| **Total** | | **106** |

---

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) is a complete ChemRxiv submission source
(standard `pdflatex` + `bibtex` pipeline, no XeTeX/LuaTeX-only packages) with
bibliography [`paper/refs.bib`](paper/refs.bib). It presents the criterion, its
derivation, the calibration on the symmetric cross-section, the ternary
three-liquid counterexample, the certificate methodology and the companion
models. The manuscript's Lean identifiers — `Defs`, `Wilson`,
`TsubokaKatayama`, `RegularSolution`, `NRTL` and their declarations — correspond
one-to-one to the modules and declaration names in this directory.

The author block is a placeholder in the source; substitute the manuscript
metadata macros before any submission.

---

## Reproduction & Verification

From the root of the `FormalChem` repository, with `elan` selecting
`leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans available
(`lake exe cache get`):

```bash
# Build the five modules through the aggregate import module
lake build Conjectures.PhaseEqThermo.Main

# Axiom audit for the central criterion, against the compiled artefacts
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.NRTL \
  PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound \
  PhaseEqThermo.nrtl_no_phase_split_of_bound \
  PhaseEqThermo.nrtl_no_common_tangent_of_bound \
  PhaseEqThermo.nrtl_symmetric_strict_LLLE

# Axiom audit for the Wilson companion
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Wilson \
  PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex \
  PhaseEqThermo.wilson_no_phase_split \
  PhaseEqThermo.wilson_tpd_nonneg

# Full repository audit: metadata synchronization, source policy, and the
# axiom audit of all 106 registered declarations
python3 -B scripts/check_repo.py
```

Each audit prints the axiom set of every named declaration; the expected output
is `{propext, Classical.choice, Quot.sound}` in every case, with no occurrence
of `sorryAx`.

---

## References

1. G. M. Wilson, *Vapor-liquid equilibrium. XI. A new expression for the excess free energy of mixing*, J. Am. Chem. Soc. **86** (1964), 127–130.
2. H. Renon and J. M. Prausnitz, *Local compositions in thermodynamic excess functions for liquid mixtures*, AIChE J. **14** (1968), 135–144.
3. T. Tsuboka and T. Katayama, *Modified Wilson equation for vapor-liquid and liquid-liquid equilibria*, J. Chem. Eng. Japan **8** (1975), 181–187.
4. M. L. Michelsen, *The isothermal flash problem. Part I. Stability*, Fluid Phase Equilib. **9** (1982), 1–19.
5. R. Privat, J.-N. Jaubert and G. M. Kontogeorgis, *The secret of the Wilson equation*, Fluid Phase Equilib. **579** (2024), 114018.
6. J. L. Meijering, *Segregation in regular ternary solutions*, Philips Res. Rep. (1950).
7. J. Z. Hua, J. F. Brennecke and M. A. Stadtherr, *Reliable computation of phase stability using interval analysis: Cubic equation of state models*, Comput. Chem. Eng. **22** (1998), 1207–1214.
8. S. R. Tessier, J. F. Brennecke and M. A. Stadtherr, *Reliable phase stability analysis for excess Gibbs energy models*, Chem. Eng. Sci. **55** (2000), 1785–1796.
9. G. Xu, W. D. Haynes and M. A. Stadtherr, *Reliable phase stability analysis for asymmetric models*, Fluid Phase Equilib. **235** (2005), 152–165.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
