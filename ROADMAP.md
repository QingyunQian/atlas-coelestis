# Atlas Coelestis · Research roadmap / 研究路线图

[项目愿景](docs/vision.md) · [Project aims](docs/vision.md#english) · [Shared foundations](#shared-foundations) · [Chemistry](#chemistry) · [Physics](#physics) · [Materials science](#materials-science) · [Star map](site/README.md)

How do microscopic interactions give rise to the macroscopic order of matter? Chemistry, physics, and materials science gaze at the same physical world from different scales—one through bonds and reactions, one through symmetries and fields, and one through lattices and phase transformations. On the star chart, the eight foundations shared by all three disciplines gather around the central compass rose, while two-field bridges scatter along the curved transition zones. Each of the 55 directions has one home in the tables below and can be reached from several shores.

化学、物理与材料科学从不同尺度凝视同一个物质世界：化学追问成键与反应，物理追问对称性与场，材料科学追问点阵结构与相变演化。在星图上，三门学科共用的八大基础环绕中央罗盘，双学科交汇的方向则沿弧形过渡带错落分布。下表为 55 个研究方向各安其位，亦可从多门学科的交界处抵达。

## Shared foundations

### Chemistry × Physics × Materials science · 三科交汇

| Shared direction | Chemistry · 化学 | Physics · 物理 | Materials science · 材料科学 |
|---|---|---|---|
| [05 Density functionals](catalog/05_DFT.toml) | Molecular bonding / 分子成键 | Interacting electrons / 相互作用电子 | Electronic structure of crystals / 晶体电子结构 |
| [13 Symmetry](catalog/13_Symmetry.toml) | Molecular point groups / 分子点群 | Hamiltonian symmetries / 哈密顿量的对称性 | Crystal classes / 晶类 |
| [15 Statistical mechanics](catalog/15_StatMech.toml) | Molecular ensembles / 分子系综 | Fluctuations and correlations / 涨落与关联 | Collective ordering / 集体有序 |
| [18 Thermodynamics](catalog/18_Thermodynamics.toml) | Chemical potentials / 化学势 | Equilibrium and stability / 平衡与稳定性 | Phase coexistence / 相共存 |
| [23 Surface science](catalog/23_Surface.toml) | Competitive adsorption / 竞争吸附 | Lateral interactions / 横向相互作用 | Surface site geometry / 表面位点几何 |
| 49 Electronic structure of solids | Chemical bonding / 化学成键 | Bloch states / 布洛赫态 | Band gaps / 能隙 |
| 51 Phase equilibria | Mixing free energy / 混合自由能 | Stability of fluctuations / 涨落稳定性 | Phase separation / 相分离 |
| [53 Polymers and soft matter](catalog/53_SoftMatter.toml) | Solvent affinity / 溶剂亲和性 | Chain statistics / 链统计 | Gelation / 凝胶化 |

**A first path through all three fields · 一条贯穿三科的研究路径**

从一个有限格点模型出发，如何由粒子间的微观相互作用推导出混合自由能，再判别均匀相何时失稳？沿着星图中央走一条试探性的航线：先在统计力学（15）中写明模型与系综，再于热力学（18）里考察自由能的凸性，最后走进高分子溶液模型（53），在相平衡（51）中捕捉旋节失稳的条件。从有限体系渡向宏观极限时，每一步近似与热力学极限都须单独写明。

Set sail from a finite lattice model (15): ask which hypotheses yield a free energy of mixing, trace convexity and stability in thermodynamics (18), and meet the spinodal criterion (51) inside a polymer solution (53). Every passage from a finite microscopic model to a macroscopic limit must record its approximations explicitly. This is a proposed research path.

### How to read the tables · 读表说明

A **yes** means a [catalogue](catalog/) exists. **Planned** marks an outline. Numbered subtopics give candidate questions for formalization. Check each catalogue for proof status and [import notes](docs/imports.md) for external coverage.

方向编号沿用原目录。子编号如 43.02 表示研究主题，具体命题与证明状态以理论清单为准。新增工作聚焦基础科学，研究结构、对称性、相互作用和动力学。

### Common theories · 三科共用基础

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 5 | Density-functional and RDM-functional theory | Hohenberg–Kohn, Kohn–Sham, Levy–Lieb, Lieb duality, exact conditions, RDMFT, TDDFT | yes |
| 13 | Symmetry and group theory | point groups, character theory, projection operators, Wigner–Eckart, Jahn–Teller | yes |
| 15 | Statistical mechanics | ensembles, Gibbs variational principle, fluctuation relations, Jarzynski, Crooks | yes |
| 18 | Thermodynamics and solutions | axiomatic entropy, potentials and stability, Gibbs–Duhem, phase rule, solution models | yes |
| 23 | Surface science and catalysis | adsorption isotherms, Langmuir–Hinshelwood, Sabatier principle, scaling relations | yes |
| 49 | Electronic structure of solids | band theory, Wannier functions, k·p theory, periodic DFT | yes |
| 51 | Phase equilibria and transformations | phase coexistence, order parameters, nucleation theory, spinodal decomposition (Cahn–Hilliard) | yes |
| 53 | Polymers and soft matter | Flory–Huggins, chain statistics, Rouse model, scaling, colloids | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 49.01 | Band theory / 能带理论 | Bloch states on periodic lattices |
| 49.02 | Wannier functions / 瓦尼尔函数 | Localization and gauge choice |
| 49.03 | Periodic density functional theory / 周期性密度泛函理论 | Periodic variational principle |
| 49.04 | Fermi surfaces / 费米面 | Fermi surface of a tight-binding band |
| 51.01 | Phase coexistence / 相共存 | Common tangent construction |
| 51.02 | Nucleation / 成核 | Critical droplet radius |
| 51.03 | Spinodal decomposition / 旋节分解 | Linear instability in the Cahn–Hilliard equation |
| 51.04 | Order parameters / 序参量 | Landau free-energy minima |
| 53.01 | Polymer statistics / 高分子链统计 | Mean-square end-to-end distance |
| 53.02 | Polymer solutions / 高分子溶液 | Flory–Huggins free energy |
| 53.03 | Chain dynamics / 链动力学 | Rouse relaxation modes |
| 53.04 | Colloidal interactions / 胶体相互作用 | Screened colloidal interactions |
| 53.05 | Gelation / 凝胶化 | Flory–Stockmayer gel point |

## Chemistry

**化学** · Begin with finite electronic structure and quantum embedding, where molecular orbitals and local correlation meet exact linear algebra. The bath dimension bound ([EM-02](catalog/06_Embedding.toml)) stands as the first embedding target—connecting each model’s physical assumptions directly to its mathematical consequences.

### Electronic structure and molecular interactions · 电子结构与分子相互作用

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 3 | Mean-field theory | Hartree–Fock, Roothaan–Hall, Brillouin, Koopmans, Thouless, HF stability | yes |
| 4 | Electron-correlation methods | CI, MP perturbation theory, coupled cluster, linked-cluster theorem, MCSCF | yes |
| 6 | Quantum embedding | Schmidt bath, DMET, bootstrap embedding, DMFT, projection embedding | yes |
| 7 | Relativistic quantum chemistry | Dirac equation, Breit interaction, spin–orbit coupling, Douglas–Kroll–Hess, X2C | yes |
| 8 | Response theory and molecular properties | linear response, sum-over-states, polarizabilities, magnetic properties, gauge origin | yes |
| 9 | Excited states and nonadiabatic dynamics | CIS, EOM, Born–Huang expansion, non-crossing rule, conical intersections, Berry phase, Landau–Zener | yes |
| 11 | Chemical bonding and conceptual theories | Heitler–London / valence bond, LCAO-MO, conceptual DFT (electronegativity, hardness, Fukui functions) | yes |
| 12 | Intermolecular forces and solvation | multipole expansion, London dispersion, Born solvation, Onsager reaction field, continuum solvation | yes |
| 14 | Chemical graph theory | Hückel theory, Coulson–Rushbrooke, Sachs, Kekulé counts, topological indices | yes |

### Reactions and chemical systems · 反应与化学体系

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 16 | Chemical kinetics and reaction networks | mass action, detailed balance, deficiency theory, complex balancing, chemical master equation | yes |
| 17 | Reaction-rate theory | Arrhenius, collision theory, TST, RRKM, Kramers, Marcus | yes |
| 21 | Chemical foundations | units and dimensions, stoichiometry, conservation laws, Buckingham π | yes |
| 25 | Analytical chemistry | acid–base equilibria, solubility, chromatography theory, error propagation | yes |
| 26 | Organic chemistry theory | linear free-energy relations, Woodward–Hoffmann, aromaticity, stereodescriptors, Curtin–Hammett | yes |
| 27 | Inorganic and coordination chemistry | crystal- and ligand-field theory, 18-electron rule, Wade's rules, Tanabe–Sugano | yes |
| 28 | Biochemical networks | flux balance, elementary modes, cooperativity, allostery, metabolic control analysis | yes |
| 29 | Nuclear and radiochemistry | decay chains, radioactive equilibria, dating, mass formula | yes |
| 30 | Environmental and geochemistry | Pourbaix diagrams, carbonate system, box models, isotope fractionation | yes |

### Chemistry × Physics · 化学与物理

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 1 | Quantum-mechanical foundations | postulates, variational principle, Hellmann–Feynman, virial, perturbation theory, angular momentum | yes |
| 2 | Second quantization and many-body foundations | Fock space, CAR, Wick, RDMs, N-representability, Schmidt decomposition | yes |
| 10 | Quantum dynamics | time-dependent Schrödinger equation, Dirac–Frenkel principle, MCTDH, path integrals, WKB | yes |
| 19 | Molecular vibration and rotation | normal modes, Eckart conditions, rotors, anharmonic models, Franck–Condon | yes |
| 20 | Molecular simulation and classical dynamics | Liouville, symplectic integrators, Monte Carlo, thermostats, free-energy methods | yes |
| 24 | Spectroscopy and photophysics | Beer–Lambert, Einstein coefficients, Fermi golden rule, sum rules, FRET | yes |
| 40 | Atomic, molecular and optical physics | atomic structure, quantum optics, light–matter interaction | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 40.01 | Atomic spectra / 原子光谱 | Hydrogenic energy levels |
| 40.02 | Molecular spectra / 分子光谱 | Rotational selection rules |
| 40.03 | Quantum optics / 量子光学 | Photon number statistics |
| 40.04 | Light–matter interactions / 光与物质相互作用 | Two-level Rabi oscillations |

## Physics

**物理** · Begin with finite systems and explicit symmetry assumptions, where conservation laws and spectral bounds remain transparent. The chemistry–physics shore spans atomic spectra and quantum optics, while condensed matter leads naturally into the materials programme below.

### Mechanics, fields and light · 力学、场与光

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 32 | Classical mechanics | Lagrangian and Hamiltonian mechanics, Noether's theorem, canonical transformations, integrability | yes |
| 33 | Electromagnetism and optics | Maxwell's equations, gauge invariance, radiation, wave and geometric optics | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 32.01 | Lagrangian mechanics / 拉格朗日力学 | Euler–Lagrange equations for finite systems |
| 32.02 | Hamiltonian mechanics / 哈密顿力学 | Legendre duality for regular quadratic Lagrangians |
| 32.03 | Symmetries and conservation laws / 对称性与守恒律 | Noether charges for continuous symmetries |
| 32.04 | Integrable systems / 可积系统 | Action–angle variables for the harmonic oscillator |
| 33.01 | Classical electrodynamics / 经典电动力学 | Maxwell equations and charge conservation |
| 33.02 | Electromagnetic radiation / 电磁辐射 | Radiated power of an oscillating dipole |
| 33.03 | Wave optics / 波动光学 | Interference of coherent waves |
| 33.04 | Geometrical optics / 几何光学 | Fermat principle and refraction |

### Relativity and the cosmos · 相对论与宇宙

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 34 | Special relativity | Lorentz group, relativistic kinematics and dynamics | yes |
| 35 | General relativity and gravitation | Einstein equations, Schwarzschild solution, geodesics, singularity theorems | yes |
| 47 | Astrophysics and cosmology | FLRW cosmology, stellar structure | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 34.01 | Lorentz symmetry / 洛伦兹对称性 | Invariance of the Minkowski interval |
| 34.02 | Relativistic kinematics / 相对论运动学 | Relativistic velocity addition |
| 34.03 | Relativistic dynamics / 相对论动力学 | Energy–momentum relation |
| 35.01 | Spacetime geometry / 时空几何 | Geodesic motion |
| 35.02 | Gravitational field equations / 引力场方程 | Contracted Bianchi identity and conservation |
| 35.03 | Black holes / 黑洞 | Schwarzschild exterior geometry |
| 35.04 | Gravitational waves / 引力波 | Polarizations in linearized gravity |
| 47.01 | Stellar structure / 恒星结构 | Hydrostatic equilibrium in stars |
| 47.02 | Relativistic astrophysics / 相对论天体物理 | Relativistic stellar equilibrium |
| 47.03 | Cosmology / 宇宙学 | Friedmann equations for homogeneous expansion |

### Quantum theory, particles and nuclei · 量子理论、粒子与原子核

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 36 | Quantum mechanics (advanced) | scattering theory, open quantum systems, measurement, spin–statistics | yes |
| 37 | Quantum field theory | free fields, Wick and Feynman rules, axiomatic QFT, renormalization | yes |
| 38 | Particle physics | Standard Model, anomaly cancellation, flavour physics | yes |
| 39 | Nuclear physics | nuclear models, isospin, decay theory | yes |
| 46 | Quantum information and computation | states and channels, entropy inequalities, entanglement, algorithms | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 36.01 | Quantum scattering / 量子散射 | Unitarity of the scattering matrix |
| 36.02 | Open quantum systems / 开放量子系统 | Trace preservation under Lindblad evolution |
| 36.03 | Quantum measurement / 量子测量 | Probabilities for projective measurements |
| 37.01 | Free quantum fields / 自由量子场 | Canonical commutators for free fields |
| 37.02 | Perturbative field theory / 微扰场论 | Wick expansion |
| 37.03 | Renormalization / 重整化 | Scale dependence of couplings |
| 37.04 | Axiomatic field theory / 公理化场论 | Locality of observables |
| 38.01 | Electroweak theory / 电弱理论 | Electroweak symmetry breaking |
| 38.02 | Quantum chromodynamics / 量子色动力学 | Colour-singlet states |
| 38.03 | Flavour physics / 味物理 | Mixing and oscillation probabilities |
| 39.01 | Nuclear structure / 原子核结构 | Shell structure and angular momentum |
| 39.02 | Nuclear reactions / 核反应 | Scattering thresholds |
| 39.03 | Radioactive decay / 放射性衰变 | Exponential survival in a constant-rate model |
| 46.01 | Entanglement / 量子纠缠 | Schmidt spectra of pure states |
| 46.02 | Quantum channels / 量子信道 | Kraus representations |
| 46.03 | Quantum information theory / 量子信息论 | Entropy inequalities |
| 46.04 | Quantum complexity / 量子复杂性 | Query complexity bounds |

### Collective phenomena and dynamics · 集体现象与动力学

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 41 | Statistical physics and critical phenomena | phase transitions, Ising and lattice models, Lee–Yang, Peierls argument, renormalization group | yes |
| 42 | Nonequilibrium and stochastic physics | Langevin and Fokker–Planck equations, linear response, fluctuation theorems | yes |
| 44 | Fluid dynamics and continuum mechanics | Euler and Navier–Stokes equations, conservation laws, elasticity | yes |
| 45 | Plasma physics | Vlasov equation, Debye screening, magnetohydrodynamics | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 41.01 | Lattice models / 格点模型 | Finite Ising partition function |
| 41.02 | Critical phenomena / 临界现象 | Spontaneous symmetry breaking in the thermodynamic limit |
| 41.03 | Scaling and universality / 标度与普适性 | Relations between critical exponents |
| 42.01 | Stochastic dynamics / 随机动力学 | Stationary distributions of diffusion processes |
| 42.02 | Linear response / 线性响应 | Kubo response formula |
| 42.03 | Fluctuation theorems / 涨落定理 | Jarzynski equality |
| 44.01 | Ideal fluids / 理想流体 | Kelvin circulation theorem |
| 44.02 | Viscous flow / 黏性流动 | Dissipation in incompressible flow |
| 44.03 | Hydrodynamic stability / 流体稳定性 | Linear stability of shear flow |
| 45.01 | Plasma kinetic theory / 等离子体动理学 | Vlasov evolution |
| 45.02 | Collective modes / 集体模式 | Plasma oscillations |
| 45.03 | Magnetohydrodynamics / 磁流体力学 | Alfvén waves |

## Materials science

For electronic structure (49), phase equilibria (51) and soft matter (53), see [shared foundations](#shared-foundations).

**材料科学** · Begin with crystal symmetry and lattice models, where geometry constrains what electrons and phonons can do. Set the microscopic assumptions of solids, mixtures, and soft matter beside the thermodynamic conditions for macroscopic stability.

### Physics × Materials science · 物理与材料科学

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 43 | Condensed matter physics | Bloch theory, BCS superconductivity, magnetism, topological phases | yes |
| 48 | Crystallography and solid-state structure | lattices, space groups, crystallographic restriction, diffraction | yes |
| 52 | Elasticity and defects in crystals | elasticity tensors, dislocations, fracture energetics | yes |
| 54 | Electronic and optical response of materials | semiconductors, magnetic ordering, dielectric response, optical excitations | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 43.01 | Strongly correlated electrons / 强关联电子 | Hubbard dimer spectrum |
| 43.02 | Superconductivity / 超导 | BCS gap equation |
| 43.03 | Quantum magnetism / 量子磁性 | Heisenberg spin correlations |
| 43.04 | Topological phases / 拓扑物态 | Berry phase in a two-band model |
| 48.01 | Crystal symmetry / 晶体对称性 | Crystallographic restriction theorem |
| 48.02 | Reciprocal lattices and diffraction / 倒格子与衍射 | Laue condition and Bragg law |
| 48.03 | Crystal packing / 晶体堆积 | Packing fractions of cubic lattices |
| 48.04 | Lattice sums / 晶格求和 | Convergence of electrostatic lattice sums |
| 52.01 | Crystal elasticity / 晶体弹性 | Elastic tensor symmetries |
| 52.02 | Dislocation theory / 位错理论 | Burgers vectors |
| 52.03 | Fracture energetics / 断裂能量学 | Energy balance at a crack tip |
| 54.01 | Semiconductor physics / 半导体物理 | Carrier statistics at equilibrium |
| 54.02 | Magnetic ordering / 磁有序 | Exchange interactions and ordering |
| 54.03 | Dielectric response / 介电响应 | Polarization and susceptibility |
| 54.04 | Optical excitations / 光学激发 | Exciton binding in an effective-mass model |

### Chemistry × Materials science · 化学与材料科学

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 22 | Electrochemistry | Butler–Volmer, Tafel, Nernst–Planck, double-layer theory, Marcus–Hush–Chidsey | yes |
| 50 | Defects and diffusion | point-defect thermodynamics, Fick's laws, diffusion mechanisms | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 50.01 | Point defects / 点缺陷 | Equilibrium vacancy concentrations |
| 50.02 | Vacancy diffusion / 空位扩散 | Vacancy-mediated hopping |
| 50.03 | Interstitial diffusion / 间隙扩散 | Interstitial hopping rates |
| 50.04 | Diffusion statistics / 扩散统计 | Mean-square displacement and diffusivity |

### Evolution of structure · 结构演化

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 55 | Kinetics of microstructure | Avrami (JMAK) kinetics, Ostwald ripening (LSW), grain growth, interface dynamics | yes |

| Topic | English / 中文 | Candidate question or result |
|---|---|---|
| 55.01 | Phase ordering kinetics / 相序化动力学 | Domain growth after a quench |
| 55.02 | Coarsening / 粗化 | Ostwald ripening |
| 55.03 | Interface dynamics / 界面动力学 | Curvature-driven motion |
| 55.04 | Grain boundary migration / 晶界迁移 | Grain boundary free energy and mobility |

## Map index and provenance

The map reads the following cross-listings. These are editorial choices. Formal dependencies require separate evidence from Lean.

| Fields | Shared directions |
|---|---|
| Chemistry + Physics | 01, 02, 10, 19, 20, 24, 40 |
| Chemistry + Materials | 22, 50 |
| Physics + Materials | 43, 48, 52, 54 |
| Chemistry + Physics + Materials | 05, 13, 15, 18, 23, 49, 51, 53 |

The four original phase codes remain in catalogue metadata for compatibility. Codes 1 and 2 cover chemistry (01–20 and 21–31), 3 covers physics (32–47), and 4 covers materials science (48–55). Shared work can proceed across these ranges.

### Historical catalogue · 历史清单

Direction 31 preserves existing records and their sources. The research programme excludes equipment design, manufacturing and process optimization.

### Archived scope · 既有范围

| # | Direction | Scope and key theories | Catalogue |
|---|---|---|---|
| 31 | Chemical engineering and transport | ideal reactors, effectiveness factors, separations, transport laws | yes |

## Maintaining the roadmap

Keep existing direction and theory IDs stable. Add a topic under its parent with a unique decimal suffix. When a proposal is ready, record the setting, assumptions and sources in the catalogue. Verify the original paper before filling in `ref`. Regenerate the map with `python3.11 scripts/export_sky.py`.
