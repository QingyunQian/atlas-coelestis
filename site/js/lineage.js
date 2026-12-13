// Keep catalogue ancestry separate from references found in compiled proof terms.
window.Lineage=(()=>{
  const esc=Atlas.escape;
  const names={gravitas:['理论引力','Gravitas'],gaps:['未明之地','Open ground']};
  let api,tr,dialog,body,mode,ranked,metric,query,area,visible,rows;
  const done=t=>Atlas.covered(t.status);
  const star=id=>api.byId.get(id);
  const btn=(key,text,val='')=>`<button data-lg="${key}" value="${esc(val)}">${text}</button>`;
  const label=t=>esc(t.id+' · '+t.name);
  const paper=id=>`<button data-lg="read" value="${esc(id)}" title="${esc(star(id).name)}" aria-label="${label(star(id))}">${esc(id)}</button>`;
  const options=(list,value)=>list.map(([key,title])=>`<option value="${esc(key)}"${key===value?' selected':''}>${esc(title)}</option>`).join('');
  function init(context){
    api=context;tr=api.tr;
    dialog=document.createElement('dialog');
    dialog.className='lineage';dialog.setAttribute('aria-labelledby','lg-title');
    document.body.append(dialog);
    dialog.onkeydown=e=>e.stopPropagation();
    dialog.onclick=e=>{
      const b=e.target.closest('button[data-lg]');
      if(!b)return;
      const key=b.dataset.lg;
      if(key==='metric'){metric=b.value;update();return;}
      if(key==='more'){append();return;}
      dialog.close();
      if(key==='read')api.select(star(b.value));
      if(key==='project'){
        const weights=new Map(rows.map(r=>[r.t.id,Math.sqrt(r.score/Math.max(1,rows[0].score))]));
        api.project(tr(...names[mode])+' · '+metrics()[metric][0],Array.from(weights.keys()),weights);
      }
    };
  }
  function open(key,first,second){
    mode=key;
    dialog.innerHTML=`<header><span aria-hidden="true">☙　✧　❧</span><h2 id="lg-title">${tr(...names[mode])}</h2>
      <button autofocus data-lg="close" aria-label="${tr('关闭','Close')}">×</button></header><div class="lg-body"></div>`;
    body=dialog.lastElementChild;
    Instruments.siblings(dialog,key);
    if(!dialog.open)dialog.showModal();
    ranking();
  }
  // Gemini owns the selection and the route. This panel traverses dependencies only.
  function genealogy(panel,pair){
    panel.innerHTML='<section class="lg-roots"></section><section class="lg-proof"></section>';
    panel.onclick=e=>{
      const b=e.target.closest('[data-lg]');
      if(!b)return;
      if(b.dataset.lg==='ancestor')return ancestry(panel,pair,b.value);
      panel.closest('dialog').close();
      if(b.dataset.lg==='read')api.select(star(b.value));
      if(b.dataset.lg==='proof')Metamorphosis.open('interior',star(b.value));
    };
    ancestry(panel,pair);
    sharedProofs(panel.querySelector('.lg-proof'),pair);
  }
  function ancestry(panel,pair,choice){
    const [a,b]=pair.map(id=>api.walk(id,'prior'));
    const total=id=>a.get(id).depth+b.get(id).depth;
    const shared=Array.from(a.keys()).filter(id=>!pair.includes(id)&&b.has(id)).sort((x,y)=>total(x)-total(y)||x.localeCompare(y));
    const el=panel.querySelector('.lg-roots');
    el.innerHTML=`<h3>${tr('共同前置','Shared prerequisites')} · ${shared.length}</h3><p>${tr('仅循依赖关系，按两侧最短步数之和排序，不含端点。','Only dependencies, ordered by the sum of both distances. Endpoints excluded.')}</p>`;
    if(!shared.length)return;
    const id=choice||shared[0];
    const branch=map=>{
      const out=[];
      for(let key=id;key;key=map.get(key).via)out.push(key);
      return out;
    };
    el.insertAdjacentHTML('beforeend',`<div class="lg-braid">
      <svg viewBox="0 0 600 90" preserveAspectRatio="none" fill="none" stroke="currentColor" aria-hidden="true">
        <path d="M60 66Q200 66 300 17Q400 66 540 66"/><path stroke-dasharray="2 4" d="M60 66Q210 76 300 17Q390 76 540 66"/>
        <ellipse cx="300" cy="49" rx="243" ry="34" stroke-width=".5" opacity=".45"/>
      </svg>
      ${paper(pair[0])}${paper(id)}${paper(pair[1])}</div>
      <div class="lg-branches">${[a,b].map(map=>'<div>'+branch(map).map(paper).join(' → ')+'</div>').join('')}</div>
      <div class="lg-ancestors">${shared.map(key=>btn('ancestor',esc(key)+' · '+a.get(key).depth+' + '+b.get(key).depth,key)).join('')}</div>`);
    for(const button of el.querySelectorAll('[data-lg=ancestor]'))button.setAttribute('aria-pressed',button.value===id);
    if(choice)el.querySelector('[aria-pressed=true]').focus({preventScroll:true});
  }
  // Two passes only. A theorem mentioned through several roots counts once.
  function references(proofs,id){
    const roots=proofs.roots[id];
    if(!roots?.length)return null;
    const seen=new Map(roots.map(name=>[name,0]));
    for(const [name,depth] of seen){
      if(depth===2)continue;
      for(const child of proofs.nodes[name]?.deps||[]){
        if(!seen.has(child)&&proofs.nodes[child]?.kind==='theorem')seen.set(child,depth+1);
      }
    }
    for(const root of roots)seen.delete(root);
    return seen;
  }
  async function sharedProofs(el,pair){
    let proofs;
    const loading=document.createElement('p');
    loading.textContent=tr('核对 Lean 引用…','Checking Lean references…');el.replaceChildren(loading);
    try{proofs=await api.interiorData();}
    catch(err){loading.textContent=tr('无法读取引用 · ','References unavailable · ')+err.message;return;}
    if(!loading.isConnected||!el.closest('dialog').open)return;
    const [a,b]=pair.map(id=>references(proofs,id));
    const common=a&&b?[...a.keys()].filter(name=>b.has(name)).sort((x,y)=>a.get(x)+b.get(x)-a.get(y)-b.get(y)||x.localeCompare(y)):null;
    el.innerHTML=`<h3>${tr('共享 Lean 定理','Shared Lean theorems')} · ${common?.length??'—'}</h3>
      <p>${tr('选读证明项的前两层引用，数字为左右两侧最短层数。省略公理，可能包含自动生成的定理。','First two layers of selected proof terms. Numbers give depths on each side. Includes generated theorems, excludes axioms.')}</p>
      ${pair.map((id,i)=>[a,b][i]?btn('proof',esc(id)+' ↗',id):esc(id)+tr(' 缺少证明快照',' has no proof snapshot')).join('　')}
      ${common?.length?`<div class="lg-lemmas">${common.map(name=>`<div><code>${esc(name)}</code><span>${a.get(name)} · ${b.get(name)}</span></div>`).join('')}</div>`:''}`;
  }
  function census(){
    const field=new Map(api.dirs.map(d=>[d.n,d.fields]));
    return api.stars.map(t=>{
      const next=Array.from(api.walk(t.id,'next')).filter(([,v])=>v.depth>0);
      const links=api.neighbours.get(t.id);
      const direct=next.filter(([,v])=>v.depth===1).length;
      const dirs=new Set(next.map(([id])=>star(id).dir));dirs.delete(t.dir);
      const cross=new Set(links.filter(l=>l.edge.type==='depends'&&field.get(star(l.id).dir).some(f=>!field.get(t.dir).includes(f))).map(l=>l.id));
      return {t,direct,indirect:next.length-direct,reach:dirs.size,cross:cross.size,
        ready:t.depends.length>0&&t.depends.every(id=>star(id)&&done(star(id))),
        isolated:!links.length};
    });
  }
  function metrics(){
    return mode==='gravitas'?{
      direct:[tr('直接后续','Direct dependents'),tr('直接以此为前提的条目数。','Entries that directly require this result.')],
      indirect:[tr('间接后续','Indirect dependents'),tr('最短依赖距离至少为两步的后续条目数，逐项去重。','Distinct descendants at a shortest dependency distance of two or more.')],
      reach:[tr('跨方向','Reach'),tr('全部后续条目涉及的其他方向数。','Other directions represented among all descendants.')],
      cross:[tr('跨学科','Across fields'),tr('直接前置或后续中，额外涉及至少一个学科的条目数。','Direct prerequisites or dependents covering at least one additional field.')]
    }:{
      ready:[tr('前置已覆盖','Prerequisites covered'),tr('至少有一项直接前置，且所有直接前置都已完整形式化。按后续方向数排序。','At least one recorded prerequisite and all direct ones fully formalized, ranked by reach.')],
      missing:[tr('跨方向缺口','Missing links'),tr('全部未完整形式化的条目，按后续涉及的其他方向数排序。','All incomplete entries ranked by the number of other directions among their descendants.')],
      isolated:[tr('孤立星点','Isolated stars'),tr('在四类目录关系中均无连线的条目，含已形式化项。可按方向筛选。','All entries without any of the four catalogue links, including formalized entries. Filter by direction.')]
    };
  }
  function ranking(){
    ranked??=census();
    metric=mode==='gravitas'?'direct':'ready';query=area='';
    const labels=metrics();
    const dirs=api.dirs.map(d=>[String(d.n),d[api.lang()]+(mode==='gaps'?' · '+ranked.filter(r=>r.isolated&&r.t.dir===d.n).length:'')]);
    body.innerHTML=`<nav>${Object.entries(labels).map(([key,[text]])=>btn('metric',text,key)).join('')}</nav>
      <p class="lg-key"></p><div class="lg-pair">
      <input type="search" aria-label="${tr('查找理论','Find theory')}" placeholder="${tr('编号或名称','ID or title')}">
      <select aria-label="${tr('方向','Direction')}">${options([['',tr('全部方向','All directions')],...dirs],'')}</select></div>
      <p>${tr('计数只反映本版目录，不衡量科学价值或证明难度。','Counts describe this catalogue, not scientific merit or proof difficulty.')}${mode==='gaps'?tr(' 方向名后为孤立项数。',' Counts beside directions show isolated entries.'):''}</p>
      <div class="lg-stat"><span role="status"></span>${btn('project',tr('映至星图','Project onto sky')+' ↗')}</div>
      <div class="lg-list"></div>${btn('more',tr('再看十二项','Show twelve more'))}`;
    body.querySelector('input').oninput=e=>{query=e.target.value.trim().toLowerCase();update();};
    body.querySelector('select').onchange=e=>{area=e.target.value;update();};
    update();
  }
  function update(){
    for(const b of body.querySelectorAll('nav button'))b.setAttribute('aria-pressed',b.value===metric);
    body.querySelector('.lg-key').textContent=metrics()[metric][1];
    rows=ranked.filter(r=>(!area||r.t.dir===+area)&&(!query||(r.t.id+' '+r.t.name).toLowerCase().includes(query))&&
      (mode==='gravitas'?r[metric]>0:metric==='isolated'?r.isolated:!done(r.t)&&(metric==='missing'||r.ready)))
      .map(r=>({...r,score:mode==='gravitas'?r[metric]:metric==='isolated'?0:r.reach}))
      .sort((a,b)=>b.score-a.score||a.t.id.localeCompare(b.t.id));
    body.querySelector('[role=status]').textContent=rows.length+tr(' 项',' entries')+' · '+(mode==='gravitas'?metrics()[metric][0]+tr(' 大于零',' > 0'):metric==='isolated'?tr('无连线','Unlinked'):tr('其他方向数','Other directions'));
    body.querySelector('[data-lg=project]').disabled=!rows.length;
    body.querySelector('.lg-list').replaceChildren(); visible=0;append();
  }
  function append(){
    const list=body.querySelector('.lg-list');
    const added=rows.slice(visible,visible+12);
    list.insertAdjacentHTML('beforeend',added.map(({t,score,direct,indirect})=>`<article style="--lg-width:${100*score/Math.max(1,rows[0].score)}%">
      <div>${btn('read',label(t),t.id)}<small>${Atlas.statusLabel(t.status,tr)} · ${tr('直接','Direct')} ${direct} · ${tr('间接','Indirect')} ${indirect}</small></div>
      <strong>${metric==='isolated'?'✧':score}</strong></article>`).join(''));
    if(visible)list.children[visible]?.querySelector('button').focus();
    visible+=added.length;
    body.querySelector('[data-lg=more]').hidden=visible>=rows.length;
  }
  return {init,open,genealogy};
})();
