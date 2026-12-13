// Direction illustrations share etched paths between the paper and the planisphere.
window.atlasPlates = (() => {
  const width = 200, height = 100;
  const round = v => Math.round(v * 100) / 100;
  const linePath = points => points.map(([x, y], i) => (i ? "L" : "M") + round(x) + " " + round(y)).join("");
  const ovalPath = (x, y, rx, ry) =>
    `M${x - rx} ${y}a${rx} ${ry} 0 1 0 ${rx * 2} 0a${rx} ${ry} 0 1 0 ${-rx * 2} 0Z`;

  function drawing() {
    const layers = { hair: [], ink: [], pits: [] };
    return {
      layers,
      ink(d) { layers.ink.push(d); },
      hair(d) { layers.hair.push(d); },
      keep(points, closed = false) { layers.ink.push(linePath(points) + (closed ? "Z" : "")); },
      dots(points, r = 1.3) { for (const [x, y] of points) layers.pits.push(ovalPath(x, y, r, r)); },
      oval(x, y, rx, ry = rx, fine = false) { layers[fine ? "hair" : "ink"].push(ovalPath(x, y, rx, ry)); },
      arrow(x1, y1, x2, y2) {
        const a = Math.atan2(y2 - y1, x2 - x1);
        const h = 5.4;
        layers.ink.push(linePath([[x1, y1], [x2, y2]]));
        layers.ink.push(linePath([[x2 - h * Math.cos(a - .43), y2 - h * Math.sin(a - .43)], [x2, y2],
          [x2 - h * Math.cos(a + .43), y2 - h * Math.sin(a + .43)]]));
      },
      hatch(x, y, count, step, dx = 5, dy = -5) {
        for (let i = 0; i < count; i++) layers.hair.push(linePath([[x + i * step, y], [x + i * step + dx, y + dy]]));
      },
      wave(x, y, span, cycles, depth, phase = 0, packet = false) {
        const points = Array.from({ length: 49 }, (_, i) => {
          const t = i / 48, envelope = packet ? Math.pow(Math.sin(Math.PI * t), 1.7) : 1;
          return [x + t * span, y - Math.sin(t * cycles * 2 * Math.PI + phase) * depth * envelope];
        });
        layers.ink.push(linePath(points));
      },
    };
  }

  const axes = (p, x = 23, y = 78, w = 153, h = 60) => p.hair(`M${x} ${y - h}V${y}h${w}m-3 2 3-2-3-2M${x - 2} ${y - h + 3}l2-3 2 3`);
  const beads = (p, points, radius = 4) => { for (const [x, y] of points) p.oval(x, y, radius); };
  function hex(p, x, y, r, fine = false) {
    const vertices = Array.from({ length: 6 }, (_, i) => {
      const a = i * Math.PI / 3;
      return [x + r * Math.cos(a), y + r * Math.sin(a)];
    });
    p[fine ? "hair" : "ink"](linePath(vertices) + "Z");
  }
  function grid(p, x, y, cols, rows, dx, dy) {
    for (let i = 0; i < cols; i++) p.hair(`M${x + dx * i} ${y}v${(rows - 1) * dy}`);
    for (let j = 0; j < rows; j++) p.hair(`M${x} ${y + dy * j}h${(cols - 1) * dx}`);
  }
  function levels(p, x, y, count, step, width) {
    for (let i = 0; i < count; i++) p.ink(`M${x} ${y - i * step}h${width}`);
  }
  function nodes(p, points, links, size = 4) {
    for (const [a, b] of links) p.hair(linePath([points[a], points[b]]));
    beads(p, points, size);
    p.dots(points, .9);
  }

  const engravings = {
    // 01 · Quantum-mechanical foundations · wavefunction inside its envelope
    1(p) {
      axes(p);
      p.hair("M33 51H174M33 51C65 51 71 22 101 22s36 29 72 29M33 51c33 0 42 29 68 29s36-29 72-29");
      p.wave(33, 51, 142, 5.2, 27, Math.PI / 2, true);
      p.hatch(77, 74, 8, 6, 6, -9);
      p.dots([[42, 51], [100, 51], [162, 51]], 1);
    },
    // 02 · Second quantization · fermion occupations and ladder operators
    2(p) {
      levels(p, 28, 74, 5, 13, 38); levels(p, 137, 74, 5, 13, 36);
      p.dots([[42, 70], [54, 70], [42, 57], [53, 44], [148, 70], [160, 70], [148, 57], [160, 57]], 2.7);
      p.arrow(77, 58, 125, 58); p.arrow(125, 38, 77, 38);
      p.hair("M24 16H71m61 0h46M24 81H71m61 0h46M97 25v20M97 51v7");
      p.oval(97, 25, 2.4); p.oval(97, 68, 2.4);
    },
    // 03 · Mean field · effective concentric potential around an orbital
    3(p) {
      for (const [rx, ry] of [[28, 15], [47, 23], [65, 33]]) p.oval(100, 50, rx, ry, true);
      p.ink("M38 52C70 21 127 24 160 44S143 86 96 73 49 65 38 52ZM80 50c8-18 31-18 40 0-9 18-32 18-40 0Z");
      p.dots([[100, 50], [59, 66], [138, 36]], 2.4);
      p.arrow(38, 28, 59, 37); p.arrow(160, 71, 142, 64);
    },
    // 04 · Electron correlation · paired fluctuations around the exchange hole
    4(p) {
      p.oval(62, 52, 36, 25, true); p.oval(139, 48, 36, 25, true);
      p.oval(62, 52, 27, 18); p.oval(139, 48, 27, 18);
      p.dots([[62, 52], [139, 48]], 4);
      p.ink("M63 39C84 21 117 69 138 58M62 65c23 14 51-33 78-30");
      p.arrow(49, 62, 45, 46); p.arrow(152, 38, 157, 53);
      p.hair("M29 75Q101 100 176 69M27 31Q101 7 174 29");
    },
    // 05 · Density functionals · real-space density contours and a functional profile
    5(p) {
      p.ink("M28 52C29 26 53 17 71 33c12 7 19-9 34 2 13 13 10 38-8 43-14 6-22-9-36-5-18 5-31-7-33-21Z");
      p.hair("M37 51c0-17 20-25 32-12 13 12 21-11 32 5 7 11 5 23-5 27-11 3-21-10-35-5-12 3-23-4-24-15Z");
      p.oval(56, 51, 11, 8); p.oval(93, 53, 6, 9, true);
      p.dots([[55, 51], [93, 53]], 1.5); p.arrow(113, 52, 133, 52); axes(p, 136, 76, 45, 54);
      p.ink("M136 71c9-2 10-35 16-38 5-4 7 32 13 34 4 1 5-17 10-18");
    },
    // 06 · Embedding · a selected fragment coupled to an environment
    6(p) {
      const bath = [[32, 27], [62, 20], [99, 15], [138, 20], [168, 35], [169, 67], [133, 79], [91, 83], [50, 77], [27, 58]];
      nodes(p, bath, bath.map((_, i) => [i, (i + 1) % bath.length]));
      p.ink("M64 36l40-10 34 20-10 21-41 5-25-17Z");
      p.hair("M62 20l13 18m63-18-12 18m42-3-30 11M50 77l28-17m55 19-12-13m48 1-36-11");
      nodes(p, [[79, 49], [103, 40], [122, 56], [95, 62]], [[0, 1], [1, 2], [2, 3], [3, 0]]);
    },
    // 07 · Relativistic chemistry · comparing contracted and diffuse radial distributions
    7(p) {
      axes(p, 30, 77, 144, 59);
      p.ink("M33 74c6-2 11-48 20-49 12-3 14 38 32 43s46 8 86 8");
      p.hair("M33 74c13 0 18-21 39-27 26-9 37 11 53 19s27 7 46 9M54 25v52M79 44v33");
      p.arrow(79, 36, 55, 36);
      p.oval(146, 32, 21, 8, true); p.oval(146, 32, 10, 6); p.dots([[146, 32]], 1.6);
      p.hatch(36, 76, 9, 5, 7, -10);
    },
    // 08 · Molecular response · driven dipole and phase lag
    8(p) {
      p.wave(23, 54, 52, 2, 14);
      p.arrow(76, 54, 89, 54); p.oval(101, 54, 10, 14); p.oval(126, 54, 10, 14);
      p.ink("M111 51h6m-6 6h6M98 54h6m-3-3v6m22 0h6");
      p.arrow(103, 31, 125, 31);
      p.hair("M140 35v39h38m-29-34v31m9-32v32");
      p.wave(141, 56, 37, 1.18, 9, 1.25);
    },
    // 09 · Excited states · avoided crossing with a nonadiabatic transition
    9(p) {
      axes(p, 24, 82, 151, 67);
      p.hair("M31 24c45 0 53 28 64 43s32 11 75 11M31 77c45 0 53-29 64-45s32-12 75-12");
      p.ink("M31 22c43-1 62 23 76 22 11 1 33-21 63-23M31 77c42 0 61-21 76-20s33 21 63 21");
      p.oval(107, 50, 27, 17, true);
      p.arrow(118, 60, 118, 42);
      p.dots([[69, 29], [137, 67]], 2);
    },
    // 10 · Quantum dynamics · a propagating wavepacket disperses
    10(p) {
      for (const [x, span, y] of [[22, 65, 28], [43, 97, 50], [61, 116, 74]]) {
        p.hair(`M${x - 6} ${y}h${span + 13}`);
        p.wave(x, y, span, 4.4, 14, 0, true);
      }
      p.arrow(28, 66, 46, 83); p.arrow(111, 22, 149, 58);
      p.hair("M48 33l29 30m-1-31 68 46M166 38v25m-4-22h8m-8 19h8");
    },
    // 11 · Bonding · internuclear overlap and the bond axis
    11(p) {
      p.hair("M24 50h151m-78-32v64m5-64v64");
      p.oval(72, 50, 31, 23); p.oval(126, 50, 31, 23);
      p.oval(72, 50, 40, 30, true); p.oval(126, 50, 40, 30, true);
      p.ink("M88 32q11 6 22 0m-22 36q11-6 22 0");
      p.dots([[72, 50], [126, 50]], 3);
      p.hatch(91, 61, 5, 3.6, 8, -19);
    },
    // 12 · Solvation · solvent molecules orient around a solute
    12(p) {
      p.oval(100, 50, 12); p.oval(100, 50, 31, 27, true);
      for (const [x, y] of [[41, 50], [68, 20], [132, 20], [159, 50], [133, 80], [67, 80]]) {
        const a = Math.atan2(y - 50, x - 100), dx = Math.cos(a), dy = Math.sin(a);
        p.oval(x, y, 4.5);
        p.keep([[x + 11 * dx - 5 * dy, y + 11 * dy + 5 * dx], [x, y], [x + 11 * dx + 5 * dy, y + 11 * dy - 5 * dx]]);
        p.hair(linePath([[x - 8 * dx, y - 8 * dy], [100 + 17 * dx, 50 + 17 * dy]]));
      }
      p.ink("M95 50h10m-5-5v10");
    },
    // 13 · Symmetry · dihedral mirrors and rotation
    13(p) {
      hex(p, 100, 50, 34); hex(p, 100, 50, 23, true); p.oval(100, 50, 43, 39, true);
      p.hair("M40 50H160M100 9v82M63 14l74 72m0-72L63 86M53 26l94 48m0-48-94 48");
      p.dots([[66, 50], [83, 20.56], [117, 20.56], [134, 50], [117, 79.44], [83, 79.44]], 1.9);
      p.ink("M49 34a53 43 0 0 1 48-25m-4-5 4 5-5 3M151 66a53 43 0 0 1-48 25m4 5-4-5 5-3");
    },
    // 14 · Chemical graph theory · bonded hexagonal graph and its adjacency
    14(p) {
      hex(p, 64, 50, 22); hex(p, 97, 31, 22); hex(p, 97, 69, 22);
      p.dots([[42, 50], [53, 31], [75, 31], [86, 50], [75, 69], [53, 69], [119, 31], [108, 12], [119, 69], [108, 88]], 1.65);
      p.hair("M126 29h10v42h-10m51-42h-8v42h8M133 31h34m-34 10h34m-34 10h34m-34 10h34m-34 10h34");
      p.dots([[143, 36], [153, 36], [137, 46], [160, 46], [137, 56], [161, 66], [149, 66]], 1.35);
    },
    // 15 · Statistical mechanics · microscopic states and their distribution
    15(p) {
      for (const [x, y] of [[24, 21], [64, 21], [24, 57], [64, 57]]) {
        p.ink(`M${x} ${y}h32v23h-32Z`);
        p.dots([[x + 6, y + 8 + (x + y) % 9], [x + 16, y + 5], [x + 24, y + 12]], 1.7);
      }
      axes(p, 120, 78, 58, 56);
      p.ink("M124 78v-9h8v-12h8V42h8v8h8v13h8v7h8v8M123 71q8-8 15-23t17 3q8 16 18 21");
      p.hatch(132, 76, 8, 4, 4, -10); p.arrow(100, 50, 115, 50);
    },
    // 16 · Kinetics · a directed reaction network with parallel routes
    16(p) {
      const points = [[29, 51], [67, 25], [68, 77], [108, 43], [137, 72], [167, 33]];
      beads(p, points, 6); p.dots(points, 1.5);
      for (const v of [[35, 47, 59, 30], [36, 55, 60, 71], [73, 28, 101, 39], [75, 74, 100, 48],
        [114, 44, 159, 34], [142, 66, 161, 41], [77, 78, 129, 73]]) p.arrow(...v);
      p.hair("M44 32q2-9 12-15m60 48 7 8m28-57 14 1 14 10");
    },
    // 17 · Rate theory · the transition state between two wells
    17(p) {
      axes(p, 23, 85, 156, 69);
      p.ink("M32 53c15 3 20 24 42 21s19-49 40-49c22 0 14 47 48 39l13-4");
      p.hair("M73 74h104M114 25v59M114 25h63m-11 1v47m-5-45 5-3 5 3m-10 42 5 3 5-3");
      p.dots([[73, 74], [114, 25], [158, 65]], 2.3);
      p.hatch(89, 79, 8, 3, 5, -6);
    },
    // 18 · Thermodynamics · piston, vapor and liquid in contact
    18(p) {
      p.ink("M32 26v51h87V26m-90 0h94M35 45h81v8H35ZM71 45V17m11 28V17m-18 0h25M35 64q10-3 19 0t18 0 18 0 25-1");
      p.hair("M34 79h83m-82-12 11 8m-4-10 14 10m-4-10 14 10m-4-10 14 10m-4-10 14 10m-4-10 14 10m-4-10 14 10");
      p.dots([[47, 58], [65, 58], [81, 60], [103, 56]], 1.5);
      axes(p, 137, 77, 43, 54); p.ink("M139 72q8-16 12-18t24-11m-36 23q14-26 36-26");
      p.arrow(141, 31, 166, 31);
    },
    // 19 · Vibration and rotation · a diatomic oscillator about its center
    19(p) {
      p.oval(68, 49, 13); p.oval(130, 49, 13);
      p.ink("M81 49h4l4-6 4 12 4-12 4 12 4-12 4 12 4-6h4");
      p.oval(99, 49, 70, 24, true); p.hair("M98 17v66m-9-10 19-47M35 50l13-9m-13 9 12 3m111 12 11-13m-11 13 2-9");
      p.arrow(50, 80, 76, 80); p.arrow(147, 80, 122, 80);
      p.hatch(91, 31, 4, 4, 3, -6);
    },
    // 20 · Molecular simulation · particle trajectories through a periodic cell
    20(p) {
      p.ink("M43 28h85v54H43Zm0 0 28-13h85v54l-28 13m0-54 28-13M71 15v54h85");
      p.hair("M43 82l28-13m28-41v54m-28-34h85");
      beads(p, [[57, 61], [87, 31], [103, 59], [125, 43], [143, 26]], 4);
      p.ink("M44 54C69 46 66 70 85 64s10-24 28-26 18 10 33 3");
      p.arrow(143, 42, 157, 37); p.arrow(171, 45, 184, 45);
    },
    // 21 · Chemical foundations · equivalent reactions on a stoichiometric balance
    21(p) {
      p.ink("M98 28v48m-26 4h54M91 76l7-12 7 12M33 37l65-11 69 11M51 35l-16 23h32Zm98 0-16 23h33Z");
      p.oval(98, 27, 4);
      beads(p, [[48, 49], [58, 49], [145, 48], [154, 48]], 3.2);
      p.ink("M32 58q19 20 39 0m61 0q19 20 37 0");
      p.hatch(77, 82, 10, 4, 5, -4);
    },
    // 22 · Electrochemistry · galvanic cell with a salt bridge
    22(p) {
      p.ink("M25 49v31h57V49m37 0v31h57V49M47 70V19h41m22 0h42v51M64 60V40q0-11 11-11h49q10 0 10 11v20M70 60V41q0-6 6-6h47q6 0 6 6v19");
      p.oval(99, 19, 11, 7); p.hair("M26 59h50m46 0h53m-146 13 11-8m23 12 9-8m58 8 9-9m19 9 10-8");
      p.arrow(53, 20, 76, 20); p.arrow(142, 71, 154, 71);
      p.dots([[35, 67], [65, 66], [144, 67], [165, 68]], 1.55);
    },
    // 23 · Surface catalysis · adsorption on a stepped metal lattice
    23(p) {
      const sites = [[32, 75], [49, 75], [66, 75], [83, 75], [101, 75], [119, 75], [137, 75], [155, 75],
        [47, 61], [64, 61], [81, 61], [99, 61], [119, 61], [137, 61], [81, 47], [99, 47], [119, 47]];
      beads(p, sites, 7);
      p.hair("M24 78h138l15-12H40m117 13 20-13m-14 0V53l-27-13H79");
      beads(p, [[86, 24], [110, 25]], 5); p.ink("M91 24h14");
      p.arrow(87, 31, 96, 40); p.arrow(109, 32, 109, 40);
      p.hatch(40, 87, 13, 8, 5, -4);
    },
    // 24 · Spectroscopy · transitions measured as a line spectrum
    24(p) {
      levels(p, 27, 76, 4, 16, 44);
      p.arrow(37, 73, 37, 31); p.arrow(50, 45, 50, 71); p.arrow(62, 30, 62, 58);
      p.wave(70, 43, 44, 3, 5);
      axes(p, 117, 78, 60, 58);
      p.ink("M124 77v-12m8 12V53m10 24V30m7 47V49m13 28V56m9 21V67");
      p.hatch(121, 85, 8, 7, 4, -4);
    },
    // 25 · Analytical chemistry · column separation and chromatographic peaks
    25(p) {
      p.ink("M36 21h39v7H36Zm4 7v42l10 7h12l9-7V28m-21 49v9h13v-9M40 40h31m-31 12h31m-31 13h31");
      p.hatch(40, 52, 6, 5, 6, -9); p.hatch(41, 65, 6, 5, 6, -9);
      p.dots([[51, 36], [62, 47], [53, 57], [60, 68]], 1.1);
      axes(p, 96, 76, 82, 59);
      p.ink("M98 73c10 0 11-1 14-10 4-16 5 3 10 7 5 5 10 4 13-9 4-12 3-30 8-33 6-4 7 38 14 43 3 3 7 2 12 2");
      p.hair("M116 54v22m28-50v50");
    },
    // 26 · Organic chemistry · bond shifts in conjugated rings
    26(p) {
      hex(p, 57, 49, 25); hex(p, 142, 49, 25);
      p.ink("M40 30h16m18 23-8 13m-21-1-9-12m94-24h17m12 12v15m-20 12h-16");
      p.arrow(84, 49, 113, 49); p.hair("M59 26c16-7 29 10 22 21m-2-6 2 6 5-3m58 23c-13 12-31 1-29-10m-3 5 3-5 4 5");
      p.ink("M46 71l-9 11m117-53 8-12");
    },
    // 27 · Coordination chemistry · octahedral coordination sphere
    27(p) {
      const c = [101, 50], shell = [[100, 18], [101, 82], [57, 44], [147, 55], [126, 29], [76, 68]];
      p.oval(101, 50, 60, 39, true);
      nodes(p, [c, ...shell], shell.map((_, i) => [0, i + 1]), 5.5);
      p.hair("M100 18l47 37-46 27-44-38Zm26 11 21 26-21 17-50-4-19-24 43-26");
      p.ink("M93 50h17m-9-8v16");
    },
    // 28 · Biochemical networks · conversion and feedback
    28(p) {
      p.ink("M76 29c10-8 34-7 42 2s3 16 13 24-9 24-21 23-19-8-26-12-17-23-8-37Z");
      p.hair("M81 35c8-7 21-7 30-2m12 28c-4 13-17 11-28 3m-4-13 14-9 9 7-10 11Z");
      beads(p, [[38, 49], [158, 48], [133, 17], [66, 80]], 6);
      p.arrow(45, 49, 68, 49); p.arrow(132, 51, 150, 49); p.arrow(127, 19, 119, 25);
      p.ink("M159 56c0 28-61 38-87 25m4-4-4 4 5 4");
    },
    // 29 · Radiochemistry · radioactive decay series
    29(p) {
      for (const [x, y] of [[27, 19], [66, 37], [105, 54], [144, 71]]) {
        p.ink(`M${x} ${y}h22v14h-22Z`);
        p.dots([[x + 6, y + 7], [x + 11, y + 7], [x + 16, y + 7]], 1.15);
      }
      p.arrow(50, 27, 65, 40); p.arrow(89, 45, 103, 57); p.arrow(128, 61, 142, 74);
      p.hair("M75 29l19-11m-7 0h7l-4 5m22 22 20-11m-7-1 7 1-5 5");
      p.wave(126, 23, 46, 2.3, 4.2);
    },
    // 30 · Geochemistry · weathering and aqueous transport through strata
    30(p) {
      p.ink("M24 45l21-10 18 1 25-19 20 16 13-3 17 12 20-4 17 7M21 53c35 0 59-10 96 1s41 8 60 5M21 66c35-4 64-8 96 6 20 8 35 3 60 3M21 82c46-8 64-6 94 6 11 4 37 2 62-2");
      p.hair("M73 29l12 4 13-7m-14 13 9 7m-72 15c30 0 66-7 94 5s43 6 62 5");
      p.arrow(72, 44, 79, 62); p.arrow(108, 53, 121, 68); p.arrow(137, 71, 159, 71);
      p.hatch(28, 76, 8, 7, 4, -4);
    },
    // 31 · Engineering transport · a laminar profile inside a working pipe
    31(p) {
      p.ink("M45 28h120m-120 44h120"); p.oval(45, 50, 15, 22); p.oval(165, 50, 15, 22);
      p.oval(45, 50, 11, 17, true); p.oval(165, 50, 11, 17, true);
      for (const [y, length] of [[34, 44], [42, 63], [50, 74], [58, 63], [66, 44]]) p.arrow(68, y, 68 + length, y);
      p.hair("M51 77h113m-80-50v-9h52v9");
      p.hatch(58, 27, 12, 8, 5, -5);
    },
    // 32 · Classical mechanics · pendulum trajectory and restoring force
    32(p) {
      p.ink("M56 18h87m-43 0v10m0 0 46 39m-46-39L63 70");
      p.oval(100, 28, 3.4); p.oval(146, 67, 6); p.oval(63, 70, 6, 6, true); p.oval(100, 84, 6, 6, true);
      p.hair("M100 33v43M63 70a58 58 0 0 0 83-3M85 41q15 14 31 2");
      p.arrow(147, 67, 147, 83); p.arrow(144, 69, 127, 74); p.hatch(61, 17, 12, 7);
    },
    // 33 · Electromagnetism and optics · prism reflection and dispersion
    33(p) {
      p.ink("M99 15l-39 64h82Zm0 6-35 56m32-62 43 62M24 53h54l34-7 66 28");
      p.hair("M76 34l14 13m16-15 7 31M111 46l67 22m-66-22 66 19m-66-19 65 13");
      p.arrow(28, 45, 55, 45);
      p.hatch(83, 74, 7, 6, 6, -8);
    },
    // 34 · Special relativity · light cone and simultaneity
    34(p) {
      p.hair("M100 12v76M38 50h125");
      p.ink("M65 15l70 70m0-70L65 85M69 65l64-35M82 83l37-67");
      p.hair("M55 67q38-23 85-25m-77 41c28-28 45-49 51-67M84 33q16-6 34 0m-35 34q17 7 35 0");
      p.dots([[100, 50], [113, 43], [110, 30]], 2.15);
      p.hatch(74, 77, 3, 5, 6, -9);
    },
    // 35 · General relativity · geodesics curve around gravitating matter
    35(p) {
      for (const y of [22, 35, 48, 61, 74]) p.hair(`M23 ${y}C65 ${y - 1} 83 ${y + 19} 101 ${y + 19}S138 ${y} 176 ${y}`);
      for (const x of [42, 64, 82, 100, 118, 136, 158]) p.hair(`M${x} 20c0 16 ${(100 - x) / 4} 24 ${(100 - x) / 4} 35s${(x - 100) / 4} 23 ${(x - 100) / 4} 30`);
      p.oval(101, 58, 9, 7); p.oval(101, 58, 16, 12, true);
      p.ink("M25 28C56 26 76 53 103 75c19 11 45 3 70-13m-6-2 6 2-3 5");
    },
    // 36 · Advanced quantum mechanics · Stern–Gerlach spin separation
    36(p) {
      p.ink("M24 43h25v15H24Zm39-18 20-7 31 9-18 9-33-7Zm0 49 24-6 27 6-18 9-33-5Zm70-46 38-12 3 51-39 14Z");
      p.hair("M43 48h7m1 4h35m-9-15q8 17 0 34m9-33q8 17 0 29m10-27q8 14 0 25");
      p.ink("M49 52c52 0 53-16 94-19m-94 19c51 0 54 14 96 13");
      p.dots([[143, 33], [145, 65]], 2.5);
    },
    // 37 · Quantum field theory · interaction vertices linked by a propagator
    37(p) {
      for (const ray of [[30, 22, 66, 46], [31, 77, 67, 53], [132, 46, 168, 23], [132, 53, 170, 77]]) p.arrow(...ray);
      p.wave(68, 50, 62, 6, 5.2);
      p.dots([[68, 50], [131, 50]], 2);
      p.hair("M87 50c-8-9-1-24 12-24s20 15 12 24m-26-12-2 6 5-2m-54 43h36m61 0h36");
    },
    // 38 · Particle physics · tracks in a magnetic detector
    38(p) {
      p.oval(101, 49, 71, 37); p.oval(101, 49, 65, 32, true); p.dots([[97, 48]], 2.7);
      p.ink("M38 57l59-9c17-1 24-23 45-23m-45 23c24-7 45 8 45 19 0 15-35 13-30-3 3-10 19-9 21 3m-36-19C70 25 54 33 53 20m44 28c-22 2-22 31-33 31");
      p.hair("M52 29l12-7m72 45h15m-40-37 14-12m31 21-9 3m9 10-8 1");
    },
    // 39 · Nuclear physics · shell occupancy around a common nucleus
    39(p) {
      p.oval(76, 51, 22, 18); p.oval(76, 51, 32, 26, true); p.oval(76, 51, 47, 35, true);
      beads(p, [[65, 46], [76, 41], [88, 47], [68, 57], [81, 57]], 4.5);
      p.dots([[76, 41], [88, 47], [68, 57]], 1.8);
      p.hair("M111 38h22m-22 22h22");
      levels(p, 136, 78, 5, 12, 36);
      p.dots([[143, 74], [151, 74], [159, 74], [143, 62], [151, 62], [143, 50]], 1.35);
    },
    // 40 · Atomic, molecular and optical physics · laser pumping and emission
    40(p) {
      p.ink("M23 37h31v24H23Zm31 4h6v16h-6M29 43h13m-13 5h16m-16 5h11");
      p.wave(61, 49, 44, 3.4, 5);
      levels(p, 107, 72, 3, 23, 29);
      p.arrow(113, 70, 113, 29); p.arrow(130, 51, 130, 69);
      p.wave(136, 56, 42, 2.5, 6, .45);
      p.hair("M106 79h31m12-38h24m-24 29h24");
    },
    // 41 · Critical phenomena · correlated clusters and a scaling curve
    41(p) {
      grid(p, 24, 19, 10, 8, 8, 8);
      p.ink("M24 35h16V19h8v24H32v16h16v16H32V59h-8ZM64 27h16v8h8v8h8v16H80v16H64V59h8V43h-8Z");
      p.dots([[28, 39], [44, 24], [36, 48], [40, 62], [68, 36], [76, 40], [83, 47], [85, 54], [75, 60], [70, 70]], 2.4);
      axes(p, 119, 76, 57, 55);
      p.ink("M121 72c23-6 32-34 34-47m1 0c1 10 3 23 18 34");
      p.hair("M156 23v54");
    },
    // 42 · Stochastic physics · realizations separate from their common origin
    42(p) {
      axes(p, 25, 81, 151, 62);
      p.hair("M30 52h141M36 52c76-29 116-28 136-29m-136 29c76 29 116 28 136 29");
      p.keep([[36, 52], [47, 44], [58, 50], [67, 38], [75, 43], [88, 33], [98, 40], [108, 24], [117, 27], [127, 21], [140, 30], [153, 24], [171, 26]]);
      p.keep([[36, 52], [47, 58], [58, 50], [67, 66], [76, 60], [85, 72], [101, 64], [111, 73], [121, 62], [133, 76], [145, 70], [171, 79]]);
      p.dots([[36, 52]], 2.3);
    },
    // 43 · Condensed matter · collective propagation across a periodic lattice
    43(p) {
      const sites = Array.from({ length: 15 }, (_, i) => [37 + (i % 5) * 31 + Math.floor(i / 5) * 5, 32 + Math.floor(i / 5) * 18]);
      p.hair("M37 32h124M42 50h124M47 68h124m-134-36 10 36m21-36 10 36m21-36 10 36m21-36 10 36m21-36 10 36");
      beads(p, sites, 3.9);
      p.wave(26, 51, 152, 2, 16); p.arrow(56, 80, 148, 80);
      p.hair("M54 22h96m-80-5 7 5-7 5m67-5-7 5v-10Z");
    },
    // 44 · Continuum mechanics · flow around a cylinder and a vortex wake
    44(p) {
      p.oval(74, 49, 14);
      p.ink("M20 24c33 0 36 8 53 3s33-5 50-5h56M20 38c24-3 38-2 47-9s26 5 36 9 32 3 45-2l31-3M20 62c24 3 38 2 47 9s26-5 36-9 32-3 45 2l31 3M20 77c33 0 36-8 53-3s33 5 50 5h56");
      p.hair("M19 49h40m30 0c17-5 20 22 35 9 10-8 2-19-12-15 29 1 31 23 47 13s4-22-8-12");
      p.arrow(150, 23, 171, 23); p.arrow(148, 79, 168, 79); p.hatch(66, 56, 4, 4, 5, -11);
    },
    // 45 · Plasma physics · charged trajectories along magnetic field lines
    45(p) {
      p.hair("M25 29h152m-152 22h152M25 73h152");
      p.arrow(137, 29, 173, 29); p.arrow(137, 73, 173, 73);
      p.ink("M28 51c6-26 21-26 20 0s14 26 25 0 25-26 24 0 14 26 25 0 25-26 24 0 14 26 27 0");
      p.hair("M52 51c12-13 13-13 26 0s12 13 26 0 12-13 25 0 12 13 26 0");
      p.dots([[49, 51], [97, 51], [145, 51]], 2.05);
    },
    // 46 · Quantum information · two-qubit circuit and a measurement
    46(p) {
      p.hair("M22 26h154M22 51h154M22 75h154");
      p.ink("M43 18h16v16H43Zm-1 28h18v11H42Zm36 17h18v24H78Zm26-37v25m24 0v24m23-33h21v19h-21Zm0 25h21v17h-21Z");
      p.oval(104, 51, 5); p.oval(128, 75, 5);
      p.ink("M100 51h8m-4-4v8m20 20h8m-4-4v8m27-22q6-11 13 0m-7 0 5-6m-11 29q6-10 13 0m-7 0 5-6");
      p.dots([[104, 26], [128, 51]], 2.1);
    },
    // 47 · Astrophysics · spiral structure with distant points on the sky
    47(p) {
      p.oval(101, 50, 16, 9, true); p.oval(101, 50, 8, 5);
      p.ink("M104 51c23 9 47-18 26-28-22-11-68 3-73 27-6 28 44 37 77 18m-37-18c-24-6-47 18-27 27 27 13 77-3 79-23 6-31-49-37-80-18");
      p.hair("M106 53c26 8 55-25 29-37-34-14-78 8-83 32m46-2c-27-8-60 21-32 36 38 14 86-8 89-29");
      p.dots([[29, 24], [35, 74], [159, 14], [174, 51], [151, 82], [101, 50]], 1.7);
      p.ink("M37 43v9m-4-5h8m130-22v9m-4-4h8");
    },
    // 48 · Crystallography · an isometric unit cell
    48(p) {
      const cell = [[50, 33], [95, 47], [146, 29], [103, 15], [50, 72], [95, 87], [146, 69], [103, 55]];
      nodes(p, cell, [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]], 3.5);
      p.ink("M50 33l45 14 51-18M95 47v40m-45-15 45 15 51-18");
      p.hair("M73 40l51-18M73 79l51-19M73 40v39m48-41v41");
      p.oval(98, 51, 5.2); p.dots([[98, 51]], 1.5);
    },
    // 49 · Electronic structure · band edges and Fermi level
    49(p) {
      axes(p, 25, 85, 149, 68);
      p.ink("M31 20q39 39 75 19t65-19M31 26q38 36 75 18t65-19M31 76q39-34 75-14t65 15M31 81q38-32 75-14t65 14");
      p.hair("M29 52h142M61 20v65m43-65v65m41-65v65");
      p.dots([[61, 37], [105, 39], [145, 34], [104, 61]], 1.5);
      p.arrow(104, 59, 104, 41);
    },
    // 50 · Point defects and diffusion · nearest-neighbor vacancy hop
    50(p) {
      grid(p, 40, 23, 6, 4, 24, 18);
      const points = Array.from({ length: 24 }, (_, i) => [40 + (i % 6) * 24, 23 + Math.floor(i / 6) * 18]);
      beads(p, points.filter((_, i) => i !== 9), 4.35); p.dots(points.filter((_, i) => i !== 9 && i !== 8), 1);
      for (let i = 0; i < 6; i++) {
        const a = i * Math.PI / 3;
        p.hair(linePath([[112 + 5 * Math.cos(a), 41 + 5 * Math.sin(a)], [112 + 8 * Math.cos(a + .2), 41 + 8 * Math.sin(a + .2)]]));
      }
      p.ink("M89 38q10-21 22-2m-6-1 6 1 1-6");
    },
    // 51 · Phase equilibria · coexistence curves and a tie line
    51(p) {
      axes(p, 25, 83, 157, 61);
      p.ink("M35 83c7-25 23-47 42-50 17-4 33 15 39 50M116 83c6-23 26-44 54-55");
      p.hair("M35 83q39-42 81 0m-70-26h113m-45 26V56m-38-24v51m64-34v34");
      p.dots([[48, 57], [103, 57], [144, 57], [76, 33]], 1.7);
      p.hatch(49, 79, 10, 5, 6, -9);
    },
    // 52 · Crystal elasticity · edge dislocation terminates an extra half-plane
    52(p) {
      for (const x of [33, 56, 78, 120, 143, 167]) p.hair(`M${x} 18q${(101 - x) * .15} 30 0 64`);
      p.ink("M101 18v33M26 24h151M26 39c31 0 48 2 75 12 19-9 38-12 75-12M26 58c36 0 58 2 76 3 20-2 44-3 74-3M26 75h151");
      p.dots([[33, 24], [56, 24], [78, 24], [101, 24], [120, 24], [143, 24], [167, 24],
        [33, 75], [56, 75], [78, 75], [120, 75], [143, 75], [167, 75]], 1.4);
      p.oval(101, 53, 11, 10, true); p.arrow(82, 83, 118, 83);
    },
    // 53 · Polymers · entangled chains and crosslinks
    53(p) {
      p.ink("M28 39C42 16 69 20 83 37s-4 44 21 44 12-23 36-21 23 14 37 0M29 70c17 9 39-10 34-24S84 21 102 29s13 39 34 41 18-26 42-31");
      p.hair("M42 68c-8-13 11-17 25-15s5 20 26 15m23-19c-14-25 14-42 30-27s2 28 15 24");
      p.keep([[53, 23], [56, 53], [74, 64]]); p.keep([[117, 63], [141, 42], [154, 37]]);
      beads(p, [[53, 23], [56, 53], [74, 64], [117, 63], [141, 42], [154, 37]], 2.7);
    },
    // 54 · Materials response · refraction and aligned dielectric dipoles
    54(p) {
      p.ink("M93 16v68m5-68v68");
      p.hair("M24 50h153");
      p.arrow(29, 25, 93, 50); p.arrow(93, 50, 49, 74); p.arrow(99, 50, 170, 69);
      for (const [x, y] of [[119, 27], [146, 31], [168, 37], [120, 71], [145, 78]]) {
        p.oval(x, y, 9, 4.7, true);
        p.ink(`M${x - 6} ${y}h4m4 0h4m-2-2v4`);
      }
      p.hatch(100, 82, 11, 6, 4, -5);
    },
    // 55 · Microstructure kinetics · grain coarsening between two snapshots
    55(p) {
      p.ink("M22 24h62v53H22Zm94 0h62v53h-62ZM22 44l15-6 11 3 8-17m-8 17-1 15 12 9-5 12M84 38l-14 9-11 18M22 65l13-7 12-2m23-9 14 8M34 24l3 14m-2 20 2 19m32-53 1 11");
      p.ink("M116 42l24 5 14-12 5-11m-5 11 24 16m-38-4-4 16 7 14m-7-14-20 1");
      p.hair("M116 38q18 3 24 9l-4 16 3 14m15-42 7 3 17 9M22 69l17-5 8-8");
      p.dots([[48, 41], [59, 65], [70, 47], [140, 47], [136, 63], [154, 35]], 1.4);
      p.arrow(87, 50, 112, 50);
    },
  };

  const sheets = new Map();
  const strokes = [
    { layer: "hair", width: .6, opacity: .59 },
    { layer: "ink", width: 1.15, opacity: 1 },
    { layer: "pits", width: 0, opacity: .9 },
  ];
  for (const [id, design] of Object.entries(engravings)) {
    const plate = drawing();
    design(plate);
    const items = strokes.map(style => ({ ...style, path: plate.layers[style.layer].join("") }));
    sheets.set(Number(id), items.filter(item => item.path));
  }

  function svg(n) {
    const plate = sheets.get(Number(n));
    if (!plate) return "";
    const body = plate.map(({ path, width, opacity }) => width
      ? `<path d="${path}" fill="none" stroke="currentColor" stroke-width="${width}" opacity="${opacity}"/>`
      : `<path d="${path}" fill="currentColor" opacity="${opacity}"/>`).join("");
    return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 100" class="atlas-plate" aria-hidden="true" focusable="false" stroke-linejoin="round" stroke-linecap="round">${body}</svg>`;
  }

  const traced = new Map();
  function draw(ctx, dirs, k, sx, sy, rotX, rotY, hoverDir, selectedDir, selected, fade=1) {
    const active = hoverDir || selectedDir || (selected && dirs.find(d => d.n === selected.dir));
    if (!active) return;
    const plate = sheets.get(active.n);
    if (!plate) return;
    if (!traced.has(active.n)) {
      traced.set(active.n, plate.map(item => ({ ...item, shape: new Path2D(item.path) })));
    }
    const x = sx(rotX(active.cx, active.cy));
    const y = sy(rotY(active.cx, active.cy));
    const size = Math.min(208, Math.max(82, 1.92 * active.rc * k));
    const scale = size / width;
    ctx.save();
    ctx.translate(x - size / 2, y - height * scale / 2);
    ctx.scale(scale, scale);
    ctx.lineJoin = ctx.lineCap = "round";
    ctx.strokeStyle = ctx.fillStyle = selectedDir || selected ? "#c9ae78" : "#a1c4ba";
    for (const { shape, width, opacity } of traced.get(active.n)) {
      ctx.globalAlpha = opacity * fade * (selectedDir || selected ? .27 : .46);
      if (width) {
        ctx.lineWidth = width;
        ctx.stroke(shape);
      } else ctx.fill(shape);
    }
    ctx.restore();
  }

  return { draw, svg };
})();
