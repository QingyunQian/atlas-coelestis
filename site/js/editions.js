// Archive snapshots contain catalogue states only. Reuse today's coordinates for comparison.
window.Editions=(()=>{
  const esc=Atlas.escape;
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let api, tr, dialog, archive, index, timer;
  const short=e=>e.commit.slice(0,7);
  const full=Atlas.covered;
  const label=s=>s?Atlas.statusLabel(s,tr):tr('未收录','Absent');
  const ink='#102a41', brass='#cfa869', paper='#f1ddb6', loss='#fc9c84';
  const star='M0-7 1.5-1.5 7 0 1.5 1.5 0 7-1.5 1.5-7 0-1.5-1.5Z';
  function changes(at) {
    const prev=archive[at-1]?.statuses||{}, curr=archive[at].statuses;
    return [...new Set([...Object.keys(curr),...Object.keys(prev)])].filter(id=>prev[id]!==curr[id]).map(id=>{
      const before=prev[id],after=curr[id];
      const kind=!at?'base':!after?'removed':!before?'added':full(before)&&!full(after)?'lost':full(after)&&!full(before)?'lit':'updated';
      return {id,before,after,kind};
    });
  }

  function plate(edition,rows) {
    const statuses=edition.statuses, all=Object.values(statuses);
    const delta=new Map(rows.filter(x=>x.kind!=='base').map(x=>[x.id,x.kind]));
    const scale=344/Math.max(Atlas.plateRadius,...api.stars.map(s=>Math.hypot(s.x,s.y)));
    const xy=s=>[s.x*scale,s.y*scale].map(n=>n.toFixed(2)).join(' ');
    const ring=(r,width=1)=>`<circle r="${r}" stroke-width="${width}"/>`;
    const repeat=(n,fn)=>Array.from({length:n},(_,i)=>fn(i*360/n,i)).join('');
    const text=(y,size,value,spacing=0)=>`<text y="${y}" font-size="${size}" letter-spacing="${spacing}">${esc(value)}</text>`;
    const year=edition.date.slice(0,4);
    const footer=tr('收录 '+all.length+' 项　·　完整覆盖 '+all.filter(full).length+' 项',all.length+' catalogued   ·   '+all.filter(full).length+' fully covered');
    const dots=api.stars.map(s=>{
      const status=statuses[s.id], change=delta.get(s.id);
      if(!status&&!change)return '';
      const retreat=change==='lost'||change==='removed';
      const glyph=status==='proved'?`<path d="${star}" fill="#fff5dc"/>`:
        status==='imported'?'<circle r="2.8" fill="#fff2c6"/>':
        status==='todo'?'<rect x="-1.4" y="-1.4" width="2.8" height="2.8" fill="none" stroke="#95b8cd"/>':
        status?'<circle r="2.6" stroke="#9cd6cb" stroke-dasharray="2 1" fill="none"/>':'';
      const halo=!change?'':`<g class="ed-pulse" stroke="${retreat?loss:brass}" fill="none">${ring(change==='added'?4.5:7,1.4)}${retreat?'<path d="M-5 5 5-5"/>':''}</g>`;
      return `<g transform="translate(${xy(s)})"><title>${esc(s.id+' · '+label(status))}</title>${halo}${glyph}</g>`;
    }).join('');
    const lines=api.dirs.flatMap(d=>d.figure.filter(([a,b])=>statuses[a.id]&&statuses[b.id])
      .map(([a,b])=>'M'+xy(a)+'L'+xy(b))).join('');
    const legend=tr('✦ 本库证明　 ● 上游证明　 ◌ 其他状态　 □ 待形式化','✦ Local   ·   ● Upstream   ·   ◌ Other states   ·   □ Open');
    return `<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="2000" viewBox="-400 -500 800 1000" role="img" aria-label="${esc('Atlas Coelestis '+year+' · '+short(edition))}" text-anchor="middle" font-family="Georgia,Songti SC,serif" fill="${ink}">
      <title>Atlas Coelestis · ${edition.date} · ${short(edition)}</title>
      <desc>${esc(edition.commit+' · '+footer)}</desc>
      <rect x="-400" y="-500" width="800" height="1000" fill="${paper}"/>
      <g fill="none" stroke="#835632"><rect x="-387" y="-487" width="774" height="974" stroke-width="2"/><rect x="-381" y="-481" width="762" height="962"/></g>
      ${text(-433,35,'ATLAS COELESTIS',6)}${text(-399,18,'ANNO  '+year+'    ✦    '+short(edition),3)}
      <g fill="none" stroke="#835632">${[1,-1].flatMap(x=>[1,-1].map(y=>`<g transform="scale(${x} ${y}) translate(342 432)"><path d="M-104 0Q0 0 0-101M-62-1Q-17-15-25-51Q-41-78-53-54Q-55-31-35-38M10 10Q-37 18-52 3Q-34 0 10 10M10 10Q18-29 5-50Q0-17 10 10"/><path d="${star}" fill="#8f4935" transform="translate(-41 -48) scale(1.6)"/></g>`)).join('')}</g>
      <circle r="378" fill="${ink}" stroke="#92592c" stroke-width="2"/>
      <g stroke="${brass}" fill="none">${ring(372,2)}${ring(367)}${ring(352)}
      ${repeat(180,(a,i)=>`<path transform="rotate(${a})" d="M0-367v${i%5?6:14}"/>`)}
      <g opacity=".26" stroke-width=".7">${[85,171,257,341].map(r=>ring(r)).join('')}${repeat(12,a=>`<path transform="rotate(${a})" d="M0-352V-16"/>`)}
      <ellipse rx="349" ry="103" transform="rotate(-31)"/><ellipse rx="349" ry="103" transform="rotate(-31 0 0) scale(1 .93)"/></g>
      <path d="${lines}" stroke-width=".85" stroke-opacity=".58"/></g>${dots}
      ${text(409,21,footer)}${text(438,16,legend)}
      <g fill="#773e28">${text(465,15,edition.date+'   ·   '+tr('目录快照　金环示变动，红斜环示撤回或移除','Snapshot   ·   gold ring: change   ·   slashed ring: loss or removal'))}</g>
    </svg>`;
  }

  function pause(){
    clearInterval(timer);timer=null;
    const btn=dialog.querySelector('[data-play]');
    if(btn)btn.textContent=tr('▷ 回放','▷ Play');
  }
  function render() {
    const entry=archive[index], rows=changes(index);
    const page=dialog.querySelector('.ed-record');
    dialog.querySelector('.ed-print').innerHTML=plate(entry,rows);
    dialog.querySelector('.ed-controls select').value=index;
    dialog.querySelector('[data-back]').disabled=!index;
    dialog.querySelector('[data-next]').disabled=index===archive.length-1;
    const groups=[
      ['base','基准收录','Initial snapshot'],['added','新收录','Added'],['lit','转为完整覆盖','Now fully covered'],
      ['lost','不再完整覆盖','No longer fully covered'],['updated','状态调整','Status change'],['removed','移出目录','Removed']
    ];
    const changed=rows.filter(r=>api.byId.has(r.id));
    page.innerHTML=`<h3>${tr('第 '+(index+1)+' 版','Plate '+(index+1))}　·　${short(entry)}</h3>
      <p>${tr('按目录提交顺序排列。坐标取自当前星图，时间仅指收录记录。','Commits in catalogue order, plotted at current coordinates. Dates describe catalogue records only.')}</p>
      <div class="ed-actions"><button data-export>↓ ${tr('珍藏版画','Save plate')} · SVG</button>
      <button data-map ${changed.length?'':'disabled'}>✧ ${tr('投影到星图','Show on map')}</button></div>
      ${groups.map(([kind,z,e])=>{
        const subset=rows.filter(r=>r.kind===kind);
        if(!subset.length)return '';
        return `<details ${subset.length<30?'open':''}><summary>${tr(z,e)} · ${subset.length}</summary>${subset.map(r=>{
          const s=api.byId.get(r.id);
          return `<button data-id="${esc(r.id)}" ${s?'':'disabled'}><b>${esc(r.id)}</b> ${esc(s?.name||'')}<small>${r.before?esc(label(r.before))+' → ':''}${esc(label(r.after))}</small></button>`;
        }).join('')}</details>`;
      }).join('')}`;
    page.scrollTop=0;
    page.querySelector('[data-export]').onclick=()=>{
      pause();
      Atlas.download('Atlas-Coelestis-'+entry.date+'-'+short(entry)+'.svg',plate(entry,rows),'image/svg+xml;charset=utf-8');
    };
    page.querySelector('[data-map]').onclick=()=>{
      dialog.close();api.project('Atlas · '+short(entry),changed.map(r=>r.id));
    };
  }
  function init(context){
    api=context;tr=api.tr;
    dialog=document.createElement('dialog');dialog.className='ed-book';dialog.setAttribute('aria-labelledby','ed-title');
    document.body.append(dialog);
    dialog.onclose=pause;
    reduced.addEventListener('change',()=>{
      pause();
      const button=dialog.querySelector('[data-play]');
      if(button)button.hidden=reduced.matches;
    });
    document.addEventListener('visibilitychange',()=>{if(document.hidden)pause();});
  }
  function clocks(body,preferred){
    const stars=api.stars.slice().sort((a,b)=>(a.referenceYear||Infinity)-(b.referenceYear||Infinity)||a.id.localeCompare(b.id));
    body.innerHTML=`<label>${tr('按最早所引文献年份排列','Ordered by earliest cited year')}<select></select></label>
      <section></section><p>${tr('按 Git 提交顺序列出首次收录和后续状态变化。收录时间不能确定上游最初完成证明的时间。','The archive lists first inclusion and later status changes in Git order. Inclusion dates cannot establish when an upstream proof was first written.')}</p>`;
    const list=body.querySelector('select');
    for(const s of stars)list.add(new Option((s.referenceYear||'—')+'　'+s.id+' · '+s.name,s.id));
    list.value=(preferred||AtlasSelection.suggest('clocks',t=>t.referenceYear)).id;
    function render(){
      const s=api.byId.get(list.value);
      const rows=archive.filter((h,i)=>h.statuses[s.id]!==archive[i-1]?.statuses[s.id]);
      const events=rows.map(h=>`<li><time>${esc(h.date)}</time>　<code>${esc(h.commit.slice(0,7))}</code><br>${h.statuses[s.id]?esc(Atlas.statusLabel(h.statuses[s.id],tr)):tr('撤下','Removed')}</li>`);
      body.querySelector('section').innerHTML=`<h3>${esc(s.name)}</h3><div class="double-time">
        <div><b>Ⅰ　${tr('文献纪年','References')}</b>
        <ol><li>${tr('目录所列年份（待核）','Catalogue year (provisional)')}　${esc(s.year||'—')}</li>
        <li>${tr('最早所引文献年份','Earliest cited year')}　${esc(s.referenceYear||'—')}<br>${esc(s.ref||'')}</li></ol></div>
        <div><b>Ⅱ　${tr('形式化与收录','Formalization and inclusion')}</b>
        <ol><li>${tr('首次形式化日期未核实','First formalization date unverified')}</li>
        ${events.join('')||'<li>'+tr('快照中尚未收录','Absent from snapshots')+'</li>'}</ol></div></div>
        <button data-star="${esc(s.id)}">${tr('读手稿','Read folio')} ↗</button>`;
    }
    list.onchange=render;render();
    Instruments.siblings(dialog,'clocks',()=>[api.byId.get(list.value)]);
    const links=dialog.querySelector('.desk-siblings');
    if(links)body.append(links);
    body.querySelector('section').onclick=e=>{
      const read=e.target.closest('[data-star]');
      if(read){dialog.close();api.select(api.byId.get(read.dataset.star));}
    };
  }
  async function open(preferred,mode='editions'){
    dialog.innerHTML=`<header><h2 id="ed-title">${tr('项目历史','Project history')}</h2><button autofocus aria-label="${tr('关闭','Close')}">×</button></header><div class="ed-loading">${tr('展卷中…','Opening…')}</div>`;
    dialog.querySelector('header button').onclick=()=>dialog.close();
    const loading=dialog.querySelector('.ed-loading');
    dialog.showModal();
    try{
      archive=await api.historyData();
      if(!archive.length)throw new Error(tr('暂无快照','No snapshots available'));
    }catch(e){loading.textContent=e.message;return;}
    if(!loading.isConnected||!dialog.open)return;
    index=archive.length-1;
    loading.outerHTML=`<nav class="atlas-tabs" aria-label="${tr('项目历史','Project history')}">
      <button data-history="clocks" aria-controls="ed-clocks">${tr('双重纪年','Two chronologies')}</button>
      <button data-history="editions" aria-controls="ed-plates">${tr('星图版次','Editions')}</button>
      </nav><div id="ed-clocks" hidden></div>
      <div class="ed-spread" id="ed-plates" hidden><div class="ed-print"></div><div class="ed-log">
      <div class="ed-controls">
       <button data-back aria-label="${tr('上一版','Previous edition')}">‹</button>
       <select aria-label="${tr('选择版次','Choose edition')}">${archive.map((e,i)=>`<option value="${i}">${e.date} · ${short(e)}</option>`).join('')}</select>
       <button data-next aria-label="${tr('下一版','Next edition')}">›</button>
       <button data-play ${reduced.matches||archive.length<2?'hidden':''}>${tr('▷ 回放','▷ Play')}</button>
      </div><section class="ed-record"></section></div></div>`;
    const controls=dialog.querySelector('.ed-controls');
    const timeline=dialog.querySelector('#ed-clocks'),plates=dialog.querySelector('#ed-plates');
    const tabs=dialog.querySelectorAll('[data-history]');
    for(const button of tabs){
      AtlasGuide.tag(button,button.dataset.history);
      button.onclick=()=>switchView(button.dataset.history);
    }
    function switchView(key){
      pause();
      for(const button of tabs)button.setAttribute('aria-pressed',String(button.dataset.history===key));
      timeline.hidden=key!=='clocks';
      plates.hidden=key!=='editions';
      if(!timeline.hidden&&!timeline.hasChildNodes())clocks(timeline,preferred);
      if(!plates.hidden&&!plates.querySelector('svg'))render();
      dialog.scrollTop=0;
    }
    controls.querySelector('select').onchange=e=>{pause();index=+e.target.value;render();};
    for(const [key,step] of [['back',-1],['next',1]])controls.querySelector('[data-'+key+']').onclick=()=>{pause();index+=step;render();};
    controls.querySelector('[data-play]').onclick=e=>{
      if(timer){pause();return;}
      if(index===archive.length-1){index=0;render();}
      e.target.textContent=tr('Ⅱ 暂停','Ⅱ Pause');
      timer=setInterval(()=>{index++;render();if(index===archive.length-1)pause();},2600);
    };
    dialog.querySelector('.ed-record').onclick=e=>{
      const button=e.target.closest('[data-id]');
      if(button){dialog.close();api.select(api.byId.get(button.dataset.id));}
    };
    switchView(mode);
  }
  return {init,open};
})();
