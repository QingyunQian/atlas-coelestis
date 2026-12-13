// A day's suggestions are stable across languages, URLs and catalogue ordering.
// Rotate directions first so a large direction does not crowd out a small one.
window.AtlasSelection=(()=>{
  let api;
  const init=bindings=>{api=bindings;};
  const resolve=value=>api.byId.get(value?.id||value);
  function daily(key, pool){
    if(!pool.length)return;
    const groups=new Map();
    for(const t of pool){
      if(!groups.has(t.dir))groups.set(t.dir,[]);
      groups.get(t.dir).push(t);
    }
    const date=new Date();
    const day=Date.UTC(date.getFullYear(),date.getMonth(),date.getDate())/86400000;
    const phase=[...key].reduce((a,c)=>(a*31+c.charCodeAt(0))>>>0,0);
    const dirs=[...groups.keys()].sort((a,b)=>a-b);
    const items=groups.get(dirs[(day+phase)%dirs.length]).sort((a,b)=>a.id.localeCompare(b.id));
    return items[Math.floor((day+phase)/dirs.length)%items.length];
  }
  function pick(key,pool=api.stars,preferred=api.selected()){
    const first=resolve(preferred);
    if(first&&pool.includes(first))return first;
    const dir=first?.dir??api.selectedDir()?.n;
    if(dir!=null){
      const local=pool.filter(t=>t.dir===dir);
      const sources=first?[first]:api.stars.filter(t=>t.dir===dir);
      const links=new Set(sources.flatMap(t=>api.neighbours.get(t.id).map(l=>l.id)));
      const related=(local.length?local:pool).filter(t=>links.has(t.id));
      if(related.length)return daily(key,related);
      if(local.length)return daily(key,local);
    }
    return daily(key,pool);
  }
  // All stars are usable in these views. Prefer a populated example only if
  // doing so preserves the star or direction the reader is already exploring.
  function suggest(key,featured){
    const dir=api.selectedDir()?.n;
    const available=api.stars.filter(featured);
    return api.selected()||pick(key,dir==null||available.some(t=>t.dir===dir)?available:api.stars)||pick(key);
  }
  function compare(first,pool=api.stars){
    const others=pool.filter(t=>t.id!==first.id);
    const linked=new Set(api.neighbours.get(first.id).map(l=>l.id));
    const shared=others.filter(t=>first.depends.some(id=>t.depends.includes(id)));
    const neighbours=others.filter(t=>linked.has(t.id));
    const candidates=shared.length?shared:neighbours;
    if(!candidates.length)return pick('comparison',others,first);
    const covered=t=>Atlas.covered(t.status);
    const proofs=covered(first)?candidates.filter(covered):[];
    return pick('comparison',proofs.length?proofs:candidates,first);
  }
  function notice(star,preferred=api.selected()){
    const first=resolve(preferred);
    if(first&&first.id!==star.id)return Atlas.escape(api.tr(
      first.id+' 暂无此项内容，当前展示 '+star.id+'。 ',
      'This view is unavailable for '+first.id+'. Showing '+star.id+'. '));
    if(!first&&api.selectedDir()&&api.selectedDir().n!==star.dir)return Atlas.escape(api.tr(
      '所选方向暂无此项内容，当前展示 '+star.id+'。 ',
      'No match in the selected direction. Showing '+star.id+'. '));
    return '';
  }
  return {init,pick,suggest,compare,notice};
})();
