# Müller's Lower-Bound Conjecture Fails at Physical Spin $q = 2$ (Conditional on Explicit Continuum Interfaces)

> Registered as `Conjecture-Muller-AtomicQ2-PowerThreshold`, domain `QuantumChemistry`, kind `conjecture`, status `proved`.

This directory contains a Lean 4 formalization suite together with the companion manuscript sources for a conditional counterexample to Müller's lower-bound conjecture in its physically relevant setting: real electrons (spin $q = 2$) in a single-nucleus atomic Coulomb potential ($M_{\mathrm{nuc}} = 1$), $N = 10$ closed-shell Neon-like occupation, in the continuum. The conjectured inequality is $E_{\mathrm{M}}(N,Z) \le E_{0}(N,Z)$ for the Müller functional
$$E_{\mathrm{M}}[\gamma] = \operatorname{Tr}(h^{(Z)}\gamma) + \tfrac12 D[\rho_\gamma] - \tfrac12 \mathcal{X}(\gamma^{1/2}),$$
where $h^{(Z)} = -\tfrac12\Delta - Z/|\mathbf r|$, $D$ is the Hartree term and $\mathcal{X}$ the exchange-type term evaluated on $\gamma^{1/2}$. The kernel-checked theorem takes as hypotheses the fields of an explicit continuum-model interface together with registered interval endpoints, and under those hypotheses concludes that the inequality is **false** for the Neon-like atom: the minimum of $E_{\mathrm{M}}$ lies strictly *above* the exact ground-state energy. Two companion results establish, under the same discipline, that the corrected Hartree–Fock (CHF) functional is neither an upper nor a lower bound at $q = 2$, and that for the two-electron He-like family the power functionals $E_{\mathrm{P}}[\gamma] = \operatorname{Tr}(h\gamma) + \tfrac12 D[\rho] - \tfrac12 \mathcal{X}(\gamma^{\alpha})$ have the sharp critical exponent $\alpha_c = 1/2$.

**What exactly is proved.** The 149 theorems below are kernel-checked Lean theorems of two different kinds. The physical continuum-energy results across items 1, 2, and 3 — including the Neon-like Müller disproof, the CHF continuum disproofs and interface lemmas (such as `hydrogen_ims_lower` and `chf_h2plus_continuum_upper_bound_disproof`), and the He-like power-functional threshold theorems — are *conditional corollaries*: each derives its conclusion from (i) the fields of an explicit continuum-model interface (`NeonContinuumModel`, `MullerSturmianData`, `HydrogenIMSData`, `HydrogenSTOData`, `HeLikeContinuumModel`, and the further structures listed under [Interface and Trust Boundary](#interface-and-trust-boundary)) encoding continuum operator facts as equalities and inequalities on supplied data, and (ii) where applicable, registered rational interval endpoints. Alongside these conditional results, the suite contains standalone lemmas — for example `pair_drop_exact`, the Young-minimization and threshold arithmetic, the exact Neon/Li coefficients, the real-valued operator-chain implications, and the two algebraic projection identities (stated over an arbitrary `[Ring A]`) — that assume no continuum-interface structure and no interval endpoint, depending only on the hypotheses written explicitly in their own signatures. The endpoints on the Sturmian side are produced by a 105-digit directed-interval certificate; **that certificate is not part of this source distribution**, exactly as stated in [`paper/sections/11_data_availability.tex`](paper/sections/11_data_availability.tex). Read in the other direction: nothing here is an unconditional statement about the physical Neon atom, and no numerical energy is asserted without the corresponding registered endpoint.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`, build flags `-DautoImplicit=false -DrelaxedAutoImplicit=false`):** **4 Lean 4 modules**, with **149 kernel-verified theorems** registered in [`formalization.yaml`](../../formalization.yaml), compiling with **zero `sorry`**, **zero `native_decide`**, no custom axioms, and the `standard_only` axiom profile (`{propext, Classical.choice, Quot.sound}`; the two purely algebraic projection identities use `propext` alone).

---

## Results Proved in the Kernel, Conditional on the Interfaces

### 1. Conditional: the Müller lower bound fails for the Neon-like atom (`MullerQ2NeonContinuum.lean`, `MullerQ2ShellMechanism.lean`)

Given a `NeonContinuumModel` instance at charge $Z$, for every real $Z \ge Z_0 = 933{,}035{,}176{,}847$,
$$E_{\mathrm{M}}(10,Z) - E_{0}(10,Z) \;\ge\; \frac{16210634797420223845659242421051492128862955704803961}{2500000000000000000000000000000000000000000000000000000} \;=\; 0.0064842539\ldots\ \mathrm{Ha} \;>\; 0 .$$

- Statement and arithmetic closure: `MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof`, its integer-charge form `muller_q2_neon_continuum_disproof_nat`, and the asymptotic form `muller_q2_neon_continuum_asymptotic`; the cutoff `finite_charge_cutoff` verifies that $Z_0$ is the exact ceiling of the rational charge required for half the certified coefficient gap.
- The two-sided envelope is `NeonContinuumModel.muller_lower` ($E_{\mathrm{M}}(10,Z) \ge \mathsf{common}(Z) + \ell_0 - c_{\mathrm M}/Z$ with $c_{\mathrm M} = 5{,}000 \cdot 1100^2 = 6{,}050{,}000{,}000$) and `NeonContinuumModel.exact_upper` ($E_{0}(10,Z) \le \mathsf{common}(Z) + u_0 + c_{\mathrm{exact}}/Z$ with $c_{\mathrm{exact}} = 37{,}002$). Every constant is an exact rational: $\mathsf{common}(Z) = -2Z^2 + \frac{2455271}{279936}Z$, while $\ell_0 = -158930174164427832766110690767692735475956005423983075203/10^{55}$ is the registered lower endpoint for the Müller offset and $u_0 = -159059859242807194556875964707061147412986909069621506891/10^{55}$ the registered upper endpoint for the exact trial offset, so that $\ell_0 - u_0 \ge 0.0129685078379361$ Ha.
- All 18 steps of the continuum operator chain are proved as implications: `spectral_gap`, `localization_norms`, `core_coulomb`, `prelocalization`, `prelocalization_quadratic`, `localized_quadratic_loss`, `localized_spectral_cut`, `rounding`, `rounding_angular_multiplicities`, `rounding_norms`, `exchange_monotonicity`, `virtual_projection`, `virtual_remainder`, `virtual_square_completion`, `singles_projection`, `singles_remainder`, `singles_square_completion`, `muller_lower_scaled`, together with `trace_sqrt_bound`, `shifted_kinetic_form` and the exact-energy side `exact_trial_interaction_bound`, `ten_electron_pair_bound`, `trial_rayleigh_identity`, `normalized_offset_upper`, `exact_trial_rayleigh_upper`. The two algebraic identities `virtual_projection_identity` and `singles_projection_identity` need only `propext`. The angular tail is handled by `angular_tail_constant`, `angular_tail_sum`, `muller_sturmian_offsets` and `muller_angular_tail`, with the `l > 100` tail value $10201/224450000$ recorded as `infiniteAngularUpper`.
- Non-vacuity: `neon_continuum_model_nonvacuous` exhibits a model instance, so the implications above are not vacuous.
- Mechanism (`MullerQ2ShellMechanism.lean`): within a degenerate shell of $K$ spatial orbitals, the pair-correlation channel count grows as $K(2K-1)$ while the convex-tangent response of $E_{\mathrm{M}}$ grows only as $K$; their ratio is $2K - 1$ (`monopole_mp2_ratio`), the deficit is $K(K-1)F_0^2/\Delta$ (`monopole_muller_minus_mp2`), it vanishes exactly at $K = 1$ (`monopole_gap_zero_at_K1`) and is strictly positive for every $K \ge 2$ (`monopole_gap_pos_of_two_le`, `mullerMonopole_minimum`). Supporting arithmetic includes the exact closed-shell coefficients `neon_first_order_energy_exact` ($2455271/279936$), `neon_zeroth_order_energy_exact`, the hydrogenic Slater–Condon table `hydrogenic_slater_condon_table`, the Sylvester and centrifugal comparison lemmas, and the Li FCI comparison `li_muller_strictly_below_fci`.

### 2. Conditional: the CHF functional is neither an upper nor a lower bound at $q = 2$ (`CHFContinuumDisproof.lean`)

- $\mathrm{H}_2^+$: the registered distance certificates cover the five internuclear distances $R \in \{20, 24, 32, 48, 64\}$, and at each of them the certified gap $E_{0} - E_{\mathrm{CHF}}$ is positive (`chf_h2plus_continuum_at_twenty`, `sto_ims_gap_20` … `sto_ims_gap_64`); at $R = 20$ it is $\ge 131708237/7884868320 = 0.01670392\ldots$ Ha. The general statement `chf_h2plus_continuum_upper_bound_disproof` is a conditional implication in $R$ and the localization half-width $L$: given a nonempty exact-state type, a CHF energy bounded below on its state space (`BddBelow (range chfEnergy)`), an `HydrogenIMSData R L 1 (exactEnergy ψ)` instance for every exact state, an `HydrogenSTOData R (chfEnergy trial)` instance for a single CHF trial, and the numeric separation `stoTrialEnergy R < imsLower R L`, Lean derives $\inf E_{\mathrm{CHF}} < \inf E_{0}$ at that $R$ (`hydrogen_ims_lower`, `ims_rational_lower`, `ims_integrated_quadratic_form`). The eight real-valued `HydrogenIMSData` fields are the squared localization masses `mass₁`, `mass₂`, the onsite values `site₁`, `site₂`, the remote nuclear-attraction magnitudes `far₁`, `far₂`, the gradient correction `correction` and the electron repulsion `interaction`; the accompanying fields assert the mass partition $\text{mass}_1 + \text{mass}_2 = 1$, the one-centre hydrogenic bounds $-\text{mass}_i/2 \le \text{site}_i$, the remote bounds $\text{far}_i \le \text{mass}_i/(R/2 - L)$, the localization error bound $\text{correction} \le 1 \cdot (\pi/(4L))^2/2 = \pi^{2}/(32 L^{2})$ at one electron, the non-negativity $0 \le \text{interaction}$, and the form identity $\text{energy} = \text{site}_1 + \text{site}_2 - \text{far}_1 - \text{far}_2 - \text{correction} + \text{interaction}$. The three real-valued `HydrogenSTOData` fields are `oneBody`, `sameDirect` and `crossDirect`; the accompanying four fields assert $\text{oneBody} = -1/2 - \text{stoAttraction}(R)$, give `sameDirect` via the explicit one-centre radial integral over $(0,\infty)$ (`same_center_integral`), equate `crossDirect` to the closed-form expression `stoDirect R` (`cross_center_integral`), and identify the passed energy with the opposite-spin two-determinant expression $\text{oneBody} + (\text{sameDirect} + \text{crossDirect})/4 - \text{sameDirect}/4 - \text{chfWeight}(1/2)^2 \cdot \text{sameDirect}$. The elementary bound $\pi < 22/7$ (`pi_lt_twenty_two_sevenths`) rationalizes the IMS endpoint at the certified radii; it supplements those data fields rather than replacing them. No claim is made for radii outside the five certified values.
- Neutral hydrogen: the cheapest counterexample needs no molecule at all, a trial value strictly below $-50004/100000$ Ha against the exact ground energy $-1/2$ (`neutral_hydrogen_trial_strict_upper`, `neutral_hydrogen_exact_ground`, `chf_neutral_hydrogen_upper_bound_disproof`).
- Strictly neutral $\mathrm{H}_2$ at $R = 200000$: $E_{0} - E_{\mathrm{CHF}} \ge 17749240953649020637/489681500000000000000000 = 3.624650\ldots \times 10^{-5}$ Ha (`chf_neutral_h2_continuum_upper_bound_disproof`, `neutral_h2_gap_positive`), assembled from the radial cutoff integrals, the tail and error bounds, the transition-integral bound $112/6561 > 1/64$ and the disjoint-support site ansatz.
- The opposite direction: for He-like atoms $E_{\mathrm{CHF}} = E_{\mathrm{HF}}$ for every $Z \ge 256$ (`chf_eq_hf`) and $E_{\mathrm{CHF}} - E_{0} \ge 392/43046721$ for every $Z \ge 57397$ (`chf_he_like_lower_bound_disproof`, `chf_he_like_gap_positive`). Together these make $E_{\mathrm{CHF}}$ and $E_{0}$ incomparable, so no one-sided error bar can be attached to CHF.

### 3. Conditional, two-electron He-like family: the sharp critical exponent is $\alpha_c = 1/2$ (`PowerFunctionalSharpThreshold.lean`)

All statements in this section are made inside `HeLikeContinuumModel`, the interface for a two-electron He-like atom at nuclear charge $Z$ (not for the Neon-like $N = 10$ system of item 1).

- For every $\alpha \in (1/2, 1)$ there is an explicit integer threshold beyond which $E_{\mathrm{P}} > E_{0}$ (`power_functional_sharp_threshold_general`), instantiated at $\alpha = 3/4$, $2/3$, $3/5$ (`power_functional_alpha_three_quarters`, `power_functional_alpha_two_thirds`, `power_functional_alpha_three_fifths`) with $Z_0(3/4) = 298243$, $Z_0(2/3) = 1561785796$, $Z_0(3/5) = 48010279012118003$; the endpoint $\alpha = 1$ is `power_functional_alpha_one` with $Z_0(1) = 57397$. The uniform gaps are $784/129140163$ (`power_gap_positive`) and $392/43046721$.
- The proof machinery is kernel-checked: natural-orbital rounding (`power_natural_orbital_rounding`, `chf_natural_orbital_rounding`, `tail_power_trace`, `leading_two_trace_bound`, `chf_correction_trace_weights`), the Young minimum in both unscaled and scaled form (`power_young_minimum`, `power_young_scaled`), the two-configuration upper bound with the exact constants $d = 112/6561$ and $g = d^2/24 = 1568/129140163$ (`pair_coupling_radial_formula`, `pair_drop_exact`, `rayleigh_quotient_drop`, `centered_rayleigh_quotient`, `two_determinant_reference_upper`), and the HF reference error (`hf_square_completion`, `radial_response_slope_upper`, `hf_reference_lower_scaled`).
- The input format for the $\alpha = 1/2$ boundary is the same as everywhere else in the suite: three properties of the exponent family $\alpha \mapsto \text{power}\,\alpha$ are fields of `HeLikeContinuumModel`. `power_projection` states that for **every** $\alpha \in [1/2,1]$ and every determinant $d$ the power functional at that exponent agrees on the embedded determinant with the Hartree–Fock value, $\text{power}\,\alpha\,(\text{embed}\,d) = \text{hf}\,d$ — an operator-level identity over the whole interval, not an endpoint statement alone. `power_bounded` asserts that $\text{power}\,\alpha$ is bounded below for every such $\alpha$, and `power_mono` asserts pointwise monotonicity $\text{power}\,\alpha_1\,\gamma \le \text{power}\,\alpha_2\,\gamma$ whenever $1/2 \le \alpha_1 \le \alpha_2 \le 1$, for every density $\gamma$. From those fields, and from the model's own rounding and reference inputs, Lean derives the order $E_{\mathrm{P}}(1/2) \le E_{\mathrm{P}}(\alpha) \le E_{\mathrm{HF}}$ on infima (`power_le_hf`, `power_inf_mono`, `muller_le_power_and_hf`, `power_one_eq_hf`), plus a non-vacuity witness for the interface (`heLikeContinuumModel_nonempty`). The three properties are hypotheses on supplied data; they are not reproved continuum facts.

---

## Interface and Trust Boundary

The four modules follow a two-tier architecture, and the two tiers carry different weight. This section states exactly which is which; nothing below is asserted more strongly than it is proved.

**What the kernel verifies unconditionally.** Every one of the 149 theorems is checked from source by the Lean kernel with no `sorry` and no axiom outside the standard three. The kernel check certifies each conditional statement in full; it does not discharge the interface fields, which are exactly the hypotheses. What is unconditionally checked covers: the monopole algebra and the $2K-1$ ratio; every algebraic and trace-inequality step of the 18-step chain as a *conditional* implication; the directed-interval arithmetic in which the certified constants meet ($\ell_0$, $u_0$, $c_{\mathrm M}$, $c_{\mathrm exact}$, $U_{15:100}$, the $l > 100$ tail); the exact rational coefficient gap and the ceiling that produces $Z_0$; the rational IMS/STO closure for $\mathrm{H}_2^+$, neutral H and neutral $\mathrm{H}_2$; the rounding, Young-minimization, rescaling and threshold arithmetic for the power functionals; and the non-vacuity witnesses.

**What is an explicit interface, not a formalized continuum theory.** The modules do not build a theory of Schrödinger operators in operator domains. Continuum inputs enter as hypothesis-carrying structures whose fields are stated as equalities and inequalities on supplied data: `MullerSturmianData` and `ExactSturmianData` (Sturmian interval endpoints for the $Z^0$-order separation), `CoreCoulombData`, `LocalizationData`, `RoundingData`, `VirtualData`, `SinglesData` and `LowEnergyForms` (operator norms, the spectral gap $5/72$, translated Hardy, Ky Fan rounding), `HydrogenIMSData`, `HydrogenSTOData`, `HydrogenCutoffData`, `HydrogenTransitionData`, `CutoffHydrogenSite` and `NeutralH2TrialData` (the hydrogenic continuum comparison), `FockReferenceData`, `NaturalOrbitalData`, `HardyExchangeData` and `HeLikeContinuumModel` (the power-functional registry). `NeonContinuumModel` is the top-level interface for the main theorem and is proved inhabited by `neon_continuum_model_nonvacuous`. The strength of each theorem is therefore "given these interfaces, the conclusion follows", and the interfaces are supported outside Lean by an interval certificate (rational endpoints computed in directed arithmetic with no numerical quadrature, every Sturmian matrix element rational) and by cited standard theorems (translated Hardy, Ky Fan's principle, Müller convexity, natural-orbital pair Coulomb positivity, spherical averaging).

**What is not reproved here.** The endpoint $\alpha = 1/2$ case of the power-functional theorem rests on $E_{\mathrm{M}}(2,Z) \le E_{0}(2,Z)$ for the two-electron atom, which is Proposition 12 of Frank–Lieb–Seiringer–Siedentop (2007). It is recorded in the docstring of `PowerFunctionalSharpThreshold` and used as an external literature input, not derived in Lean.

**What is illustrative only.** The manuscript's finite-basis material — molecular scans, partial-wave tables, finite-$Z$ Galerkin diagnostics, CHF and power scans — uses binary arithmetic, carries no interval enclosure, and enters no theorem in this directory. In particular no finite-basis scan is claimed to establish the sign of $E_{\mathrm{M}} - E_{0}$ at any $Z$.

The threshold $Z_0 = 9.33 \times 10^{11}$ is a property of the certified constants, not of the physics: it is dominated by the deliberately slack localisation coefficient $1100^2$ and by the conservative coefficient gap, and the theorem makes no claim about $Z = 10$, $26$ or $92$.

## Relation to Prior Work

- **Frank, Lieb, Seiringer and Siedentop (2007)**, *Müller's exchange-correlation energy in density-matrix-functional theory*, Phys. Rev. A **76**, 052517 ([arXiv:0705.1587](https://arxiv.org/abs/0705.1587)). Establishes the two-electron lower bound $E_{\mathrm{M}}(2,Z) \le E_{0}(2,Z)$ (their Proposition 12) together with the convexity and monotonicity theory on which the analysis here rests. This is the source of the $\alpha = 1/2$ endpoint and of the convex-tangent picture behind the shell-multiplicity mechanism. The present suite does not reprove it.
- **Seiringer (2007)**, *On the failure of subadditivity of the Wigner–Yanase entropy*, Lett. Math. Phys. **80**, 285–288 ([arXiv:0704.1435](https://arxiv.org/abs/0704.1435)). The same square-root exchange structure underlies the trace-norm estimates of the chain.
- **Siedentop**, *Two correlation scales in homogeneous density-matrix functionals: the Müller logarithm and the sharp Csányi–Arias asymptotics*, [arXiv:2611.18018](https://arxiv.org/abs/2611.18018) (preprint). Treats the translation-invariant three-dimensional electron gas, where the Müller functional carries the larger logarithmic coefficient at high density — quantitative evidence *for* the lower-bound property in that homogeneous setting. Its reverse-order statement at spin multiplicity $q \ge 5$ concerns the sign of the difference $e_{\mathrm{Q}}^{(q)} - e_{\mathrm{M}}^{\mathrm{hom},(q)}$ between the quantum high-density reference and the homogeneous Müller functional, read as an asymptotic comparison rather than as a bound on the physical energy at finite density: at $q \ge 5$ that difference changes sign. That is a different setting from the single-nucleus atomic Coulomb potential treated here; the two results are consistent and neither implies the other.
- **Xiuzhi Yang**, *A Unit-Nuclear-Charge Counterexample to the Müller Energy Lower-Bound Conjecture*, Zenodo, DOI [10.5281/zenodo.24884935](https://doi.org/10.5281/zenodo.24884935) (preprint). Its main theorem is a counterexample for three electrons at $q = 2$ in a finite configuration of $K > 3$ unit-charge nuclei: the paper exhibits a finite model with explicit constants — the finite-model gap exceeds $1/300$ — while the final physical nuclear coordinates and the corresponding physical gap are not listed. It is thus a multi-centre result at the same physical spin as here, differing in electron number, in the nuclear configuration, and in stopping at a finite-model rather than a physical coordinate gap. The construction in this directory is the complementary route: analytic and explicit, one nucleus ($M_{\mathrm{nuc}} = 1$), a high-multiplicity closed shell, a threshold $Z_0$ and a rational gap. The two are logically independent and should be cited together; the set of known mechanisms is not claimed to be exhausted by them.
- **Müller (1984)**, Phys. Lett. A **105**, 446–452, and **Buijse–Baerends (2002)**, Mol. Phys. **100**, 401–421, for the functional itself. See [`paper/references.bib`](paper/references.bib) for the full bibliography.

## Directory Layout

| Path | Contents | Public theorems |
|---|---|---:|
| [`MullerQ2ShellMechanism.lean`](MullerQ2ShellMechanism.lean) | Shell-multiplicity mechanism: monopole deficit and ratio $2K-1$, resolvent identities and residual bounds, Sylvester minimum and positive semidefiniteness, centrifugal comparison, hydrogenic Slater–Condon table, exact Neon/Li arithmetic | 28 |
| [`CHFContinuumDisproof.lean`](CHFContinuumDisproof.lean) | CHF at $q=2$: occupation algebra, IMS partition identity and rational lower bound, $\mathrm{H}_2^+$ / neutral H / neutral $\mathrm{H}_2$ disproofs, hydrogenic radial and cutoff integrals | 43 |
| [`PowerFunctionalSharpThreshold.lean`](PowerFunctionalSharpThreshold.lean) | Power functionals: natural-orbital rounding, Young minimum, exact constants $d$ and $g$, two-determinant upper bound, He-like continuum model, $\alpha = 1/2$ endpoint structure, four thresholds | 35 |
| [`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean) | Main theorem: all 18 chain implications, $c_{\mathrm M}$, $c_{\mathrm{exact}}$, $Z_{\min}$, $Z_0$, angular tail, exact-trial certificate, non-vacuity witness | 43 |
| [`Main.lean`](Main.lean) | Aggregation module importing the four modules above | — |
| [`paper/`](paper/) | Companion manuscript ([`main.tex`](paper/main.tex), [`sections/`](paper/sections/), [`references.bib`](paper/references.bib)) | — |
| **Total** | **4 theorem modules** | **149** |

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) with its eleven section files under [`paper/sections/`](paper/sections/) is a manuscript (ChemRxiv formatting, `pdflatex` + `bibtex` + two further `pdflatex` passes) documenting the constructions, the certified rational constants, the 18 operator steps, the four-tier evidence architecture and the trust boundary. Namespace names in the manuscript correspond directly to module paths:

| Manuscript namespace | Module path |
|---|---|
| `MullerQ2NeonContinuum.*` | [`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean) |
| `MullerQ2ShellMechanism.*` | [`MullerQ2ShellMechanism.lean`](MullerQ2ShellMechanism.lean) |
| `CHFContinuumDisproof.*` | [`CHFContinuumDisproof.lean`](CHFContinuumDisproof.lean) |
| `PowerFunctionalSharpThreshold.*` | [`PowerFunctionalSharpThreshold.lean`](PowerFunctionalSharpThreshold.lean) |

## Reproduction & Verification

From the root of the `FormalChem` repository, with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched once via `lake exe cache get`:

```bash
# Build the aggregation module and everything it imports
lake build Conjectures.MullerQ2Atomic.Main

# Alternatively, build the whole repository
LEAN_NUM_THREADS=2 bash scripts/build_all.sh
```

Kernel axiom audit of a single module (exit status 0 means every listed declaration is a theorem whose axiom set lies inside the `standard_only` profile and whose defining module is the one named):

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower \
  MullerQ2NeonContinuum.NeonContinuumModel.exact_upper \
  MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

Full repository check (registry, metadata, statement hashes, public hygiene, Lean source policy, and the kernel audit of every registered declaration, including all 149 theorems here):

```bash
python3 -B scripts/check_repo.py
```

The manuscript sources are compiled from [`paper/`](paper/) with `pdflatex`, `bibtex`, then `pdflatex` twice more.

## References

- A. M. K. Müller, *Explicit approximate relation between reduced two- and one-particle density matrices*, Phys. Lett. A **105** (1984), 446–452.
- R. L. Frank, E. H. Lieb, R. Seiringer, and H. Siedentop, *Müller's exchange-correlation energy in density-matrix-functional theory*, Phys. Rev. A **76** (2007), 052517 ([arXiv:0705.1587](https://arxiv.org/abs/0705.1587)).
- R. Seiringer, *On the failure of subadditivity of the Wigner–Yanase entropy*, Lett. Math. Phys. **80** (2007), 285–288.
- H. Siedentop, *Two correlation scales in homogeneous density-matrix functionals: the Müller logarithm and the sharp Csányi–Arias asymptotics*, [arXiv:2611.18018](https://arxiv.org/abs/2611.18018) (preprint).
- Xiuzhi Yang, *A Unit-Nuclear-Charge Counterexample to the Müller Energy Lower-Bound Conjecture*, Zenodo, DOI [10.5281/zenodo.24884935](https://doi.org/10.5281/zenodo.24884935) (preprint).
- H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, Springer, 1987 (IMS localisation).
- E. P. Wigner and M. M. Yanase, *Information contents of distributions*, Proc. Natl. Acad. Sci. USA **49** (1963), 910–918.

## Attribution

Repository contributors: **Gemini, Claude, GPT, Keqin Hu** (Oasis Era, `hkq@lvzhou.tech`; human academic responsibility: **Keqin Hu**). In accordance with preprint-server authorship policies, the companion LaTeX manuscript lists `Keqin Hu` in `\author` and prominently acknowledges `Gemini, Claude, and GPT` in the title footnote and AI disclosure.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
