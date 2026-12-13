// Shared by the map, its reading tools and the standalone source reader.
const Atlas = (() => {
  const plateRadius = 1580;
  // Clockwise from screen right. Only the map owns sector geometry.
  const fields = [
    {numeral:'I', key:'Chemistry', en:'Chemistry', zh:'化学', start:85, end:250},
    {numeral:'II', key:'Physics', en:'Physics', zh:'物理', start:250, end:380},
    {numeral:'III', key:'Materials', en:'Materials science', zh:'材料科学', start:20, end:85}
  ];
  const statuses = {
    proved: ['本库证明（含封装）','Local proofs incl. wrappers',0],
    imported: ['上游已形式化','Upstream proofs',1],
    'imported-partial': ['部分覆盖','Partial coverage',2],
    'imported-statement': ['上游仅有陈述','Upstream statements',2],
    stated: ['本库陈述','Local statements',2],
    todo: ['待形式化','To be formalized',3],
    disputed: ['存疑','Disputed',2]
  };
  const translator = language => (zh,en) => language()==='zh' ? zh : en;
  const statusLabel = (key,tr) => statuses[key] ? tr(...statuses[key]) : key;
  // Dependency edges: blue toward prerequisites, gold toward dependents; a chevron at (x,y) points along +x.
  const edgeColors = {prior:'#a4dfff', next:'#ffd48a'};
  const chevron = (ctx,x,y) => {
    ctx.beginPath(); ctx.moveTo(x-4,y-3.5); ctx.lineTo(x+2,y); ctx.lineTo(x-4,y+3.5); ctx.stroke();
  };
  // Fully covered: proved here or imported with an upstream proof.
  const covered = status => status === 'proved' || status === 'imported';
  const download = (name,text,type) => {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([text],{type}));
    a.download = name; a.click();
    setTimeout(() => URL.revokeObjectURL(a.href),1000);
  };
  const escape = value => String(value ?? '').replace(/[&<>"']/g,
    ch => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[ch]));

  function graph(stars) {
    const byId = new Map(stars.map(t=>[t.id,t]));
    const neighbours = new Map(stars.map(t=>[t.id,[]]));
    const kinds = {
      depends:['prior','next'], generalizes:['case','broader'],
      approximates:['target','model'], equivalent:['equal','equal']
    };
    for (const star of stars) {
      const from=star.id;
      for (const [type,[forward,reverse]] of Object.entries(kinds)) {
        for (const to of star[type] || []) {
          if (!byId.has(to) || from===to) continue;
          const edge={from,to,type};
          neighbours.get(from).push({edge,id:to,kind:forward});
          neighbours.get(to).push({edge,id:from,kind:reverse});
        }
      }
    }
    // Map iteration visits newly added keys in insertion order (breadth first).
    function walk(start, kind, end) {
      const seen=new Map([[start,{depth:0,via:null}]]);
      for (const [id,{depth}] of seen) {
        if (id===end) break;
        for (const link of neighbours.get(id)) {
          if ((kind && link.kind!==kind) || seen.has(link.id)) continue;
          seen.set(link.id,{depth:depth+1,via:id});
        }
      }
      return seen;
    }
    function shortest(a,b) {
      if (!byId.has(a) || !byId.has(b)) return null;
      const seen=walk(a,null,b);
      if (!seen.has(b)) return null;
      const path=[];
      for (let id=b;id!==null;id=seen.get(id).via) path.push(id);
      return path.reverse();
    }
    return {byId,neighbours,walk,shortest};
  }
  function hasProof(th, prop) {
    return ['proved','imported','imported-partial','imported-statement'].includes(th.status)
      && (prop ? prop.kind!=='statement' : th.propositions?.some(p=>p.kind!=='statement'));
  }
  return {hasProof,plateRadius,fields,statuses,translator,statusLabel,covered,download,edgeColors,chevron,escape,graph};
})();
