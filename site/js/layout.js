// Deterministic, DOM-free placement for the Atlas sky.
const AtlasLayout = (() => {
  function hash(s) { let h = 2166136261; for (const ch of String(s)) { h ^= ch.charCodeAt(0); h = Math.imul(h, 16777619); } return h >>> 0; }
  function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6D2B79F5) >>> 0; let x = a; x = Math.imul(x ^ (x >>> 15), x | 1); x ^= x + Math.imul(x ^ (x >>> 7), x | 61); return ((x ^ (x >>> 14)) >>> 0) / 4294967296; }; }
  function mst(pts) { // Prim on positions: the constellation's stick figure
    if (pts.length < 2) return [];
    const inT = new Set([0]), edges = [];
    while (inT.size < pts.length) {
      let best = null;
      for (const i of inT) for (let j = 0; j < pts.length; j++) if (!inT.has(j)) {
        const d = Math.hypot(pts[i].x - pts[j].x, pts[i].y - pts[j].y);
        if (!best || d < best[2]) best = [i, j, d];
      }
      inT.add(best[1]); edges.push([pts[best[0]], pts[best[1]]]);
    }
    return edges;
  }
  function compute(data) {
    const dirs = data.directions, stars = [], {fields, plateRadius} = Atlas;
    const placedDirs = [];
    function place(d,x,y) { d.cx=x; d.cy=y; d.stars=[]; placedDirs.push(d); }
    // The central group follows the dust lane. Stable IDs preserve its landmarks.
    const corePositions={
      5:[-285,-205],13:[90,-355],15:[-240,160],18:[38,380],
      23:[-475,300],49:[365,-275],51:[415,56],53:[322,360]
    };
    const core=dirs.filter(d=>d.fields.length===fields.length);
    for(const d of core) if(corePositions[d.n]) place(d,...corePositions[d.n]);
    for(const d of core) {
      if(corePositions[d.n]) continue;
      const rand=rng(hash('core'+d.n));
      let best=-1,x=0,y=0;
      for(let i=0;i<160;i++){
        const r=Math.sqrt(rand())*plateRadius*.36, a=rand()*2*Math.PI;
        const u=r*Math.cos(a), v=r*Math.sin(a);
        const gap=Math.min(...placedDirs.map(o=>Math.hypot(o.cx-u,o.cy-v)));
        if(gap>best){best=gap;x=u;y=v;}
      }
      place(d,x,y);
    }
    // Sample the borders first. The sector angles anchor a broad overlap zone.
    for(const membership of [2,1]){
      for(const d of dirs.filter(d=>d.fields.length===membership)){
        const rand=rng(hash("sky"+d.n));
        const f=fields.find((f,i)=>d.fields.includes(f.key) &&
          (membership===1 || d.fields.includes(fields[(i+1)%fields.length].key)));
        let best=-1,x,y;
        for(let i=0;i<320;i++){
          const r=Math.sqrt(.12+.88*rand())*1370;
          const bend=12*Math.sin((r-450)/300);
          const radians=deg=>deg*Math.PI/180;
          const a=radians(membership===2 ? f.end+bend+rand()*25-12.5 :
            f.start+bend+9+rand()*(f.end-f.start-18));
          const u=r*Math.cos(a),v=r*Math.sin(a);
          const gap=Math.min(...placedDirs.map(o=>Math.hypot(o.cx-u,o.cy-v)));
          if(gap>best){best=gap;x=u;y=v;}
          if(gap>330)break;
        }
        place(d,x,y);
      }
    }
    const dirByN = new Map(dirs.map(d => [d.n, d]));
    for (const th of data.theories) { const d = dirByN.get(th.dir); d.stars.push(th); }
    for (const d of dirs) {
      const n = d.stars.length;
      d.rc = n ? 18 * Math.sqrt(n) + 18 : 70;
      const R = rng(hash("dir" + d.n)); const placed = [];
      const tilt=R()*Math.PI, stretch=1.12+R()*.44;
      for (const th of d.stars) {
        let best = null, bestD = -1;
        for (let k = 0; k < 40; k++) {
          const ang = R() * Math.PI * 2, rad = Math.sqrt(R()) * d.rc;
          const u=Math.cos(ang)*rad*stretch, v=Math.sin(ang)*rad*.86;
          const x=d.cx+u*Math.cos(tilt)-v*Math.sin(tilt);
          const y=d.cy+u*Math.sin(tilt)+v*Math.cos(tilt);
          const md = placed.reduce((m, p) => Math.min(m, Math.hypot(p.x - x, p.y - y)), 1e9);
          if (md > bestD) { bestD = md; best = { x, y }; }
          if (md > 26) break;
        }
        th.x = best.x; th.y = best.y; th.mag = Atlas.statuses[th.status]?.[2] ?? 3;
        th.driftX=(d.cx-th.x)*.30;th.driftY=(d.cy-th.y)*.30;
        th.tw = R() * Math.PI * 2; placed.push(th); stars.push(th);
      }
      d.figure = mst(d.stars);
      if (!n) {
        d.haze = Array.from({ length: 26 }, () => { const a = R() * 7, r = Math.sqrt(R()) * d.rc; return { x: d.cx + Math.cos(a) * r, y: d.cy + Math.sin(a) * r, a: 0.15 + R() * 0.25 }; });
      }
    }
    const graph=Atlas.graph(stars), byId=graph.byId;
    for (const th of stars) th.requiredBy=graph.neighbours.get(th.id).filter(link=>link.kind==='next').map(link=>link.id);
    const R = rng(7);
    const dust = Array.from({ length: 2600 }, () => { const a = R() * 7, r = Math.pow(R(), 0.7) * 1900; return { x: Math.cos(a) * r, y: Math.sin(a) * r, s: R() < 0.92 ? 0.5 + R() * 0.6 : 1.1 + R() * 0.7, a: 0.12 + R() * 0.4, tw: R() * 7 }; });
    return {dirs,stars,graph,byId,dust};
  }
  return {compute,hash,rng,mst};
})();
