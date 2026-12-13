// The bookcase, bibliography and personal reading itinerary share a single desk.
window.Bibliotheca = (() => {
  'use strict';
  const esc = Atlas.escape;
  const key = 'atlas-itinerary-v1';
  const reasonLimit = 800;
  const relationNames = {
    depends:['依赖','requires'], generalizes:['推广','generalizes'],
    approximates:['近似于','approximates'], equivalent:['等价于','is equivalent to']
  };
  const tidy = s => String(s || '').replace(/[{}]/g, '');
  const fold = s => tidy(s).normalize('NFD').replace(/\p{M}/gu,'').toLowerCase().trim();
  const abbrev = n => String(n).padStart(2,'0');
  const label = t => esc(t.id+' · '+t.name);
  let api, tr, dialog, sheet, mode, data, epoch=0, draft, preview, guide, itinerary, stop;
  let storedRoute, saveProblem='', pendingSave=Promise.resolve(), pendingCount=0;
  const button = (act,text,extra='') => `<button type="button" data-bib="${act}" ${extra}>${esc(text)}</button>`;
  const field = (hint,id) => `<input type="search" data-${id} autocomplete="off" aria-label="${esc(hint)}" placeholder="${esc(hint)}">`;
  const urlLink = (url,text) => /^https?:\/\//.test(url)
    ? `<a target="_blank" rel="noopener noreferrer" href="${esc(url)}">${esc(text)} ↗</a>` : '';
  const linked = ids => ids.map(id=>api.byId.get(id)).filter(Boolean);
  const download=Atlas.download;
  function stars(ids) {
    return '<div class="bib-linked">'+linked(ids).map(t=>`<button data-star="${esc(t.id)}"><b>${esc(t.id)}</b> ${esc(t.name)}<small>${esc(Atlas.statusLabel(t.status,tr))}</small></button>`).join('')+'</div>';
  }
  function read(id) {
    const star=api.byId.get(id);
    if (star) {dialog.close();api.select(star);}
  }
  function init(bindings) {
    api=bindings;tr=api.tr;
    dialog=document.createElement('dialog');
    dialog.className='bib-desk';
    dialog.setAttribute('aria-labelledby','bib-title');
    dialog.innerHTML='<header><span></span><h2 id="bib-title"></h2><button autofocus>×</button></header><div class="bib-sheet"></div>';
    sheet=dialog.querySelector('.bib-sheet');
    dialog.querySelector('header button').onclick=()=>dialog.close();
    dialog.addEventListener('click',e=>{
      const b=e.target.closest('[data-star]');
      if (b) read(b.dataset.star);
    });
    guide=document.createElement('aside');guide.hidden=true;guide.className='bib-guide';
    document.body.append(dialog,guide);
    try {
      const state=AtlasAtomicStorage.read(key);
      if(state.error)throw new Error('Storage unavailable');
      draft=state.value===null?clean({}):readSavedRoute(state.value);
      storedRoute=state;
      if(state.legacyChanged)saveProblem='legacy-changed';
      else if(!navigator.locks?.request)saveProblem='unavailable';
    } catch {draft=clean({});saveProblem='unreadable';}
    addEventListener('storage',event=>{
      if(storedRoute!==undefined){
        const current=AtlasAtomicStorage.read(key);
        if(current.error)saveProblem='unavailable';
        else if(current.legacyChanged||current.legacy!==storedRoute.legacy)saveProblem='legacy-changed';
        else if(current.version!==storedRoute.version)saveProblem='changed';
        routeStatus();
      }
    });
    addEventListener('hashchange',sharedRoute);
    if (location.hash.startsWith('#itinerary=')) requestAnimationFrame(sharedRoute);
  }
  async function open(next,star=api.selected(),shared=null) {
    const request=++epoch;
    mode=next;
    const [latin,title]={
      shelves:['Bibliotheca',tr('Lean 藏书','Lean libraries')],
      papers:['Fontes',tr('文献星河','Bibliography')],
      routes:['Itinerarium',tr('私人星图','My atlas')]
    }[mode];
    dialog.dataset.section=mode;
    dialog.querySelector('header span').textContent=latin;
    dialog.querySelector('h2').textContent=title;
    dialog.querySelector('header button').ariaLabel=tr('关闭','Close');
    sheet.scrollTop=0;
    sheet.innerHTML='<p role="status">'+tr('正在开卷…','Opening the volume…')+'</p>';
    sheet.onclick=null;
    Instruments.siblings(dialog,mode);
    if(!dialog.open)dialog.showModal();
    if(mode==='routes'){preview=shared;compose(star);return;}
    try {
      data ??= await api.libraryData();
      if (request!==epoch || !dialog.open)return;
      if(mode==='shelves')shelves(star);else papers(star);
    } catch(error) {
      if(request===epoch)sheet.textContent=tr('无法打开目录 · ','Catalogue unavailable · ')+error.message;
    }
  }

  function shelves(star) {
    const plans={
      vendored:tr('已纳入仓库','Vendored'),require:tr('外部依赖','External dependency'),
      dependency:tr('项目依赖','Dependency'),port:tr('拟移植','Candidate for porting'),
      blocked:tr('许可受限','Licence restricted'),reference:tr('参考资料','Reference only')
    };
    const books=[...data.libraries].sort((a,b)=>b.ids.length-a.ids.length||a.id.localeCompare(b.id));
    const first=books.find(x=>x.ids.includes(star?.id))||books[0];
    sheet.innerHTML=`<div class="bib-tools">${field(tr('按书名、许可或内容查找','Search by library, licence or subject'),'book-search')}
      <select data-volumes aria-label="${tr('选择书卷','Choose a volume')}"></select></div>
      <div class="bib-shelf" role="group" aria-label="${tr('书架','Bookcase')}"></div>
      <div class="bib-entry"></div>`;
    const search=sheet.querySelector('input'), index=sheet.querySelector('select');
    const shelf=sheet.querySelector('.bib-shelf'), detail=sheet.querySelector('.bib-entry');
    let matches;
    function populate(){
      const q=fold(search.value);
      matches=books.filter(b=>fold([b.id,b.name,b.covers,b.license,...b.ids].join(' ')).includes(q));
      index.replaceChildren(...matches.map((b,i)=>new Option(b.name+' · '+b.ids.length,i)));
      index.disabled=!matches.length;
      shelf.innerHTML=matches.map((b,i)=>{
        const n=books.indexOf(b)+1;
        return `<button class="bib-spine" data-volume="${i}" style="--spine:${[206,354,153,25,233,177,329][n%7]};--rise:${[9,20,0,12,4][n%5]}px" title="${esc(b.name)}" aria-label="${esc(b.name)}">
          <small>${abbrev(n)}</small><span>${esc(b.id)}</span><em>✥</em></button>`;
      }).join('');
      show(q?0:Math.max(0,matches.indexOf(first)));
    }
    function show(i){
      const b=matches[i];
      if(!b){detail.textContent=tr('没有相符的书卷。','No matching volumes.');return;}
      index.value=String(i);
      shelf.querySelector('[aria-pressed="true"]')?.setAttribute('aria-pressed','false');
      const active=shelf.children[i];active.setAttribute('aria-pressed','true');
      shelf.scrollLeft+=active.getBoundingClientRect().left-shelf.getBoundingClientRect().left-(shelf.clientWidth-active.offsetWidth)/2;
      const edition=b.commit&&b.repo ? urlLink(b.repo.replace(/\/$/,'')+'/tree/'+b.commit,b.commit.slice(0,12)) : '';
      detail.innerHTML=`<section><small>EX LIBRIS · ${books.indexOf(b)+1} / ${books.length}</small><h3>${esc(b.name)}</h3>
        <p>${esc(b.covers)}</p>
        <dl><dt>${tr('收录状况','Status')}</dt><dd>${esc(plans[b.plan]||b.plan||'—')}</dd>
        <dt>${tr('许可','Licence')}</dt><dd>${esc(b.license||'—')}</dd>
        <dt>${tr('版本','Revision')}</dt><dd>${esc(b.pin)} ${edition||esc(b.commit||(!b.pin?'—':''))}</dd></dl>
        ${urlLink(b.repo,tr('上游仓库','Upstream repository'))}</section>
        <section><h4>${tr('关联条目','Linked entries')} · ${b.ids.length}</h4>
        ${b.ids.length ? button('project',tr('✧ 投影至星空','✧ Project onto the sky')) + stars(b.ids)
          : '<p>'+tr('书目已收录，当前星表未标注与本卷的直接关联。','This library is listed but has no direct links in this catalogue.')+'</p>'}</section>`;
      const project=detail.querySelector('[data-bib=project]');
      if(project)project.onclick=()=>{dialog.close();api.project(b.name,b.ids);};
    }
    shelf.onclick=e=>{const b=e.target.closest('button');if(b)show(+b.dataset.volume);};
    index.onchange=()=>show(+index.value);
    search.oninput=populate;
    populate();
  }

  // The small river is a histogram of cited editions, not a time line of discoveries.
  function river(list) {
    const counts=new Map();
    for(const p of list)if(/^\d{4}$/.test(p.year))counts.set(+p.year,(counts.get(+p.year)||0)+1);
    const years=[...counts.keys()].sort((a,b)=>a-b);
    if(!years.length)return '';
    const lo=years[0],hi=years.at(-1),peak=Math.max(...counts.values());
    const x=y=>lo===hi?360:30+660*(y-lo)/(hi-lo);
    const curve=t=>50+13*Math.sin(t/77)+6*Math.cos(t/38);
    const paths=[-5,0,5].map(delta=>'<polyline points="'+Array.from({length:133},(_,i)=>[30+i*5,curve(30+i*5)+delta].join(',')).join(' ')+'"/>').join('');
    return `<svg aria-hidden="true" viewBox="0 0 720 94"><g fill="none" stroke="#987346" stroke-width=".6">${paths}</g>
      ${years.map(y=>{
        const pos=x(y),base=curve(pos),top=base-24*Math.sqrt(counts.get(y)/peak);
        return `<g><title>${y} · ${counts.get(y)}</title><path stroke="#5a5c52" stroke-width=".7" d="M${pos} ${base}V${top}"/><circle cx="${pos}" cy="${top}" r="${1.4+2.2*Math.sqrt(counts.get(y)/peak)}" fill="#783f2c"/></g>`;
      }).join('')}
      <text x="25" y="88">${lo}</text><text x="695" text-anchor="end" y="88">${hi}</text></svg>`;
  }
  function papers(star) {
    const records=[...data.papers].sort((a,b)=>+a.year-+b.year||a.key.localeCompare(b.key));
    const years=[...new Set(records.map(r=>r.year).filter(Boolean))];
    sheet.innerHTML=`<div class="bib-tools">${field(tr('作者、篇名、DOI 或条目编号','Author, title, DOI or catalogue ID'),'paper-search')}
      <select aria-label="${tr('出版年','Publication year')}"><option value="">${tr('全部年份','All years')}</option>
      ${years.map(y=>`<option>${esc(y)}</option>`).join('')}</select>${button('reset',tr('重置','Reset'))}</div>
      <div class="bib-river"></div>
      <small>${tr('星点高度表示该年所引文献数。目录已收录来源，未标明逐篇全文复核。','Height counts cited works per publication year. A source record does not certify full-text review.')}</small>
      <div class="bib-tools"><output></output>${button('batch',tr('导出筛选结果 · BibTeX','Export results · BibTeX'))}</div>
      <div class="bib-papers"></div>${button('more',tr('再读十篇','Ten more'))}`;
    const search=sheet.querySelector('input'),year=sheet.querySelector('select'),list=sheet.querySelector('.bib-papers');
    if(star && records.some(r=>r.ids.includes(star.id)))search.value=star.id;
    const batch=sheet.querySelector('[data-bib=batch]'),more=sheet.querySelector('[data-bib=more]');
    let results;
    function update(){
      const q=fold(search.value);
      const filtered=records.filter(p=>!q || (api.byId.has(q.toUpperCase()) ? p.ids.includes(q.toUpperCase()) :
        fold([p.author,p.title,p.doi,p.isbn,p.eprint,p.key,p.year,...p.ids].join(' ')).includes(q)));
      sheet.querySelector('.bib-river').innerHTML=river(filtered);
      results=filtered.filter(p=>!year.value||year.value===p.year);
      sheet.querySelector('output').textContent=tr('所引文献','References')+' · '+results.length+' / '+records.length;
      batch.disabled=!results.length;
      list.replaceChildren();append();
    }
    function append(){
      const start=list.children.length;
      for(const p of results.slice(start,start+10)){
        const row=document.createElement('article');
        const doi=p.doi?urlLink('https://doi.org/'+p.doi,'DOI '+p.doi):'';
        const arxiv=p.eprint?urlLink('https://arxiv.org/abs/'+encodeURIComponent(p.eprint),'arXiv '+p.eprint):'';
        row.innerHTML=`<time>${esc(p.year||'—')}</time><section><h3>${esc(tidy(p.title))}</h3>
          <p>${tidy(p.author).split(' and ').map(name=>`<button data-author title="${tr('按作者查找','Find by author')}">${esc(name)}</button>`).join(' · ')}</p>
          <div class="bib-tools">${doi} ${arxiv} ${p.isbn?'ISBN '+esc(p.isbn):''} ${button('bibtex','BibTeX ↓')}</div>
          <div class="bib-short">${p.ids.map(id=>button('star',id,'data-star="'+esc(id)+'"')).join('')}</div></section>`;
        row.querySelector('[data-bib=bibtex]').onclick=()=>download(p.key+'.bib',p.bibtex,'application/x-bibtex;charset=utf-8');
        list.append(row);
      }
      more.hidden=results.length<=list.children.length;
      if(start)list.children[start]?.querySelector('button')?.focus();
    }
    list.onclick=e=>{
      const author=e.target.closest('[data-author]');
      if(!author)return;
      search.value=author.textContent;year.value='';update();sheet.scrollTop=0;search.focus();
    };
    sheet.querySelector('[data-bib=reset]').onclick=()=>{search.value='';year.value='';update();search.focus();};
    search.oninput=year.onchange=update;
    more.onclick=append;
    batch.onclick=()=>download('Atlas-Fontes.bib',results.map(p=>p.bibtex).join('\n\n'),'application/x-bibtex;charset=utf-8');
    update();
  }

  const pairKey=(from,to)=>from+'>'+to;
  function cleanReasons(source,ids) {
    const reasons=Object.create(null),present=new Set(ids);
    for(const [pair,value] of Object.entries(source||{})){
      const [from,to,extra]=pair.split('>');
      if(extra===undefined&&from!==to&&present.has(from)&&present.has(to)&&typeof value==='string'&&value.trim()){
        reasons[pair]=value.slice(0,reasonLimit);
      }
    }
    return reasons;
  }
  function clean(v) {
    const ids=[...new Set(Array.isArray(v?.ids)?v.ids.filter(id=>api.byId.has(id)):[])];
    return {title:String(v?.title||'').slice(0,90), preface:String(v?.preface||'').slice(0,500),
      ids,reasons:cleanReasons(v?.reasons,ids)};
  }
  function readSavedRoute(raw){
    const value=JSON.parse(raw);
    if(!value || typeof value!=='object' || Array.isArray(value) ||
      Object.keys(value).some(field=>!['ids','title','preface','reasons'].includes(field)) ||
      !Array.isArray(value.ids)||value.ids.some(id=>typeof id!=='string'||!api.byId.has(id))||
      new Set(value.ids).size!==value.ids.length ||
      ['title','preface'].some(field=>Object.hasOwn(value,field)&&typeof value[field]!=='string'))throw new Error('Invalid saved itinerary');
    if(Object.hasOwn(value,'reasons')&&(!value.reasons||typeof value.reasons!=='object'||Array.isArray(value.reasons)||
      Object.values(value.reasons).some(reason=>typeof reason!=='string')))throw new Error('Invalid saved itinerary reasons');
    return clean(value);
  }
  function activeReasons(r) {
    const reasons=Object.create(null);
    for(let i=1;i<r.ids.length;i++){
      const pair=pairKey(r.ids[i-1],r.ids[i]);
      if(r.reasons[pair])reasons[pair]=r.reasons[pair];
    }
    return reasons;
  }
  function sharedRoute() {
    if(!location.hash.startsWith('#itinerary='))return;
    const params=new URLSearchParams(location.hash.slice(1));
    const original=params.get('itinerary').split(',');
    let reasons;
    try{reasons=JSON.parse(params.get('reasons'));}catch{reasons=null;}
    const incoming=clean({ids:original,title:params.get('title'),preface:params.get('preface'),reasons});
    incoming.omitted=original.length-incoming.ids.length;
    open('routes',null,incoming);
  }
  function save(){
    if(storedRoute===undefined || ['changed','legacy-changed'].includes(saveProblem))return;
    pendingCount++;
    pendingSave=pendingSave.then(async()=>{
      if(['changed','legacy-changed'].includes(saveProblem))return;
      const result=await AtlasAtomicStorage.write(key,storedRoute,JSON.stringify(draft));
      if(result.status==='saved'){storedRoute=result.state;saveProblem='';}
      else saveProblem=result.status;
    }).catch(()=>{saveProblem='unavailable';}).finally(()=>{pendingCount--;routeStatus();});
  }
  function routeStatus(){
    const status=sheet.querySelector('[data-save]');
    if(!status)return;
    const message={
      unreadable:()=>tr('无法读取已保存的航线。请导出当前草稿的 JSON 以保留副本。','The saved itinerary could not be read. Export JSON to keep a copy of this draft.'),
      changed:()=>tr('浏览器中保存的航线已在别处更改。当前草稿仅保留在此页面，请导出 JSON。','The saved itinerary changed elsewhere. This draft is only on this page. Export JSON to keep a copy.'),
      'legacy-changed':()=>tr('旧版页面更新了原始航线。当前草稿未保存，请导出 JSON 并保留旧数据。','An older page changed the original itinerary. This draft is unsaved; export JSON and keep the older data.'),
      saving:()=>tr('正在保存…','Saving…'),
      unavailable:()=>tr('当前浏览器无法保存草稿。可导出 JSON 保留草稿。','This browser cannot save the draft. Export JSON to keep a copy.')
    }[saveProblem]?.()??(pendingCount ? tr('正在保存…','Saving…') : tr('草稿保存在当前浏览器，清除站点数据会删除草稿。','The draft is saved in this browser. Clearing site data deletes it.'));
    if(status.textContent!==message)status.textContent=message;
  }
  const routeTitle=r=>r.title.trim()||tr('我的星图','My atlas');
  const reasonLabel=(from,to)=>tr('连线理由','Connection reason')+' · '+from+' → '+to;
  function connection(r,from,to,expanded){
    const pair=pairKey(from,to),reason=r.reasons[pair];
    const relations=new Set(api.neighbours.get(from).filter(link=>link.id===to).map(({edge})=>
      edge.from+' '+tr(...relationNames[edge.type])+' '+edge.to));
    const compare=tr('对照目录中的直接关系','Compare with direct catalogue relations');
    return `<div class="bib-connection">
      ${preview ? (reason ? `<p class="bib-intro"><b>${esc(reasonLabel(from,to))}</b>\n${esc(reason)}</p>` : '') :
        `<label>${esc(reasonLabel(from,to))}<textarea data-reason="${esc(pair)}" rows="2" maxlength="${reasonLimit}">\n${esc(reason)}</textarea></label>`}
      <details data-pair="${esc(pair)}"${expanded?' open':''}>
        <summary aria-label="${esc(compare+' · '+from+' → '+to)}">${compare}</summary>
        ${relations.size ? `<ul>${[...relations].map(text=>`<li>${esc(text)}</li>`).join('')}</ul>` :
          `<p>${tr('目录尚未记录这两条理论之间的直接关系。','The catalogue records no direct relation between these two entries.')}</p>`}
      </details></div>`;
  }
  function compose(star){
    const r=preview||draft;
    sheet.innerHTML=`<div class="bib-route"><section>
      ${preview ? `<small>${r.imported ? tr('导入预览','Import preview') : tr('分享预览','Shared preview')}</small>
        <h3>${esc(routeTitle(r))}</h3><p class="bib-intro">${esc(r.preface)}</p>
        ${r.omitted?'<p>'+tr('已略去重复或无效编号','Duplicate or unknown IDs omitted')+' · '+r.omitted+'</p>':''}
        <div class="bib-tools">${button('draft',tr('回到我的草稿','My draft'))}
        ${r.imported ? button('adopt',tr('采用为草稿','Use as draft')) : ''}</div>`:
        `<label>${tr('航线名','Title')}<input data-title maxlength="90" value="${esc(r.title)}" placeholder="${tr('我的星图','My atlas')}"></label>
        <label>${tr('卷首语','Preface')}<textarea data-preface maxlength="500" rows="3">${esc(r.preface)}</textarea></label>
        <label>${tr('选择下一站','Choose a stop')}${field(tr('按编号或名称搜索','Find by ID or title'),'route-search')}</label>
        <select data-picker aria-label="${tr('选择一颗星','Select a star')}"></select>
        <div class="bib-tools">${button('add',tr('＋ 加入航线','＋ Add stop'))}${button('favorites',tr('加入收藏的星','Add favorites'))}</div>
        <small data-save role="status"></small>
        <div class="bib-tools">${button('import',tr('导入 JSON','Import JSON'))}
          <input data-import-file type="file" accept=".json,application/json" hidden></div>
        <small data-import-status role="status"></small>`}
      </section><section><h3>${tr('阅读顺序','Reading order')}</h3>
      <small>${tr('记录你连接相邻理论的理由，再按需查阅目录。证明依赖需查阅 Lean 声明。','Record why you connect adjacent theories and consult the catalogue when you choose. Check Lean declarations for proof dependencies.')}</small>
      <ol class="bib-stops" role="list"></ol><p data-no-stops>${tr('航线为空。','No stops yet.')}</p>
      <div class="bib-tools" data-exports>
        ${button('start',tr('✧ 启程','✧ Depart'))}${button('share',tr('复制链接','Copy link'))}
        ${button('svg','SVG ↓')}${button('print',tr('打印 / PDF','Print / PDF'))}${button('json',tr('导出 JSON','Export JSON'))}</div>
      <label class="bib-share-option"><input type="checkbox" data-share-reasons>${tr('在分享链接中包含连线理由','Include connection reasons in the shared link')}</label>
      <small>${tr('持有链接的人可以查看航线名、卷首语、所选编号，以及你选择加入的连线理由。','Anyone with the link can read its title, preface, selected IDs and any connection reasons you choose to include.')}</small>
      <output aria-live="polite"></output></section></div>`;
    const act=a=>sheet.querySelector('[data-bib="'+a+'"]');
    const output=sheet.querySelector('output'),stops=sheet.querySelector('.bib-stops');
    const search=sheet.querySelector('[data-route-search]'),picker=sheet.querySelector('[data-picker]');
    const shareReasons=sheet.querySelector('[data-share-reasons]');
    function shareOption(){
      shareReasons.disabled=!Object.keys(activeReasons(r)).length;
      if(shareReasons.disabled)shareReasons.checked=false;
    }
    function populate(){
      const q=fold(search.value);
      const candidates=api.stars.filter(s=>!r.ids.includes(s.id)&&fold(s.id+' '+s.name).includes(q));
      picker.replaceChildren(...candidates.map(s=>new Option(s.id+' · '+s.name,s.id,false,star===s)));
      picker.disabled=act('add').disabled=!candidates.length;
      if(!candidates.length)picker.add(new Option(tr('无匹配的新条目','No matching new entries'), ''));
    }
    function render(){
      const expanded=new Set([...stops.querySelectorAll('details[open]')].map(details=>details.dataset.pair));
      stops.innerHTML=r.ids.map((id,i)=>`<li>
        ${i ? connection(r,r.ids[i-1],id,expanded.has(pairKey(r.ids[i-1],id))) : ''}
        <div class="bib-stop">${button('jump',abbrev(i+1)+'　'+id+' · '+api.byId.get(id).name,'data-row="'+i+'"')}
        ${preview?'':[['up','↑',tr('上移','Move up'),i===0],['down','↓',tr('下移','Move down'),i===r.ids.length-1],['remove','×',tr('移除','Remove'),false]].map(([action,glyph,hint,disabled])=>
          button(action,glyph,`data-row="${i}" aria-label="${hint} ${esc(id)}" ${disabled?'disabled':''}`)).join('')}</div></li>`).join('');
      sheet.querySelector('[data-no-stops]').hidden=!!r.ids.length;
      for(const b of sheet.querySelectorAll('[data-exports] button'))b.disabled=b!==act('json')&&!r.ids.length;
      shareOption();
      if(!preview){populate();routeStatus();}
    }
    function change(){
      save();output.replaceChildren();routeStatus();
    }
    if(!preview){
      sheet.querySelector('[data-title]').oninput=e=>{r.title=e.target.value;change();};
      sheet.querySelector('[data-preface]').oninput=e=>{r.preface=e.target.value;change();};
      stops.oninput=e=>{
        const pair=e.target.dataset.reason;
        if(!pair)return;
        if(e.target.value.trim())r.reasons[pair]=e.target.value;
        else delete r.reasons[pair];
        change();shareOption();
      };
      const importFile=sheet.querySelector('[data-import-file]');
      act('import').onclick=()=>importFile.click();
      importFile.onchange=async()=>{
        const [file]=importFile.files;
        importFile.value='';
        if(!file)return;
        try{
          const raw=JSON.parse(await file.text());
          if(!Array.isArray(raw?.ids)||raw.ids.some(id=>typeof id!=='string'))throw new Error();
          const incoming=clean(raw);
          if(raw.ids.length&&!incoming.ids.length)throw new Error();
          if(importFile.isConnected&&dialog.open){
            incoming.imported=true;
            incoming.omitted=raw.ids.length-incoming.ids.length;
            open('routes',null,incoming);
            act('adopt').focus();
          }
        } catch{
          if(importFile.isConnected)sheet.querySelector('[data-import-status]').textContent=
            tr('无法导入。请选择包含有效星图编号的航线 JSON。','Import failed. Choose an itinerary JSON file with valid atlas IDs.');
        }
      };
      search.oninput=populate;
      act('favorites').disabled=!api.stars.some(s=>api.voyage.isFavorite(s));
    }
    sheet.onclick=async e=>{
      const b=e.target.closest('button');if(!b)return;
      const a=b.dataset.bib,i=Number(b.dataset.row);
      if(a==='draft'){open('routes');sheet.querySelector('[data-title]').focus();return;}
      if(a==='adopt'){
        if((draft.ids.length||draft.title||draft.preface)&&!confirm(tr('用导入的航线替换当前草稿？','Replace your current draft with this itinerary?')))return;
        draft=clean(r);save();open('routes');sheet.querySelector('[data-title]').focus();return;
      }
      if(a==='start'||a==='jump'){travel(r,a==='start'?0:i);return;}
      if(a==='svg'){download('Atlas-Itinerarium.svg',poster(r),'image/svg+xml;charset=utf-8');return;}
      if(a==='print'){printRoute(r);return;}
      if(a==='json'){download('Atlas-Itinerarium.json',JSON.stringify(clean(r),null,2),'application/json;charset=utf-8');return;}
      if(a==='share'){
        const url=new URL(location.href);
        const params=new URLSearchParams({itinerary:r.ids.join(','),title:r.title,preface:r.preface});
        if(shareReasons.checked)params.set('reasons',JSON.stringify(activeReasons(r)));
        url.hash=params;
        const fallback=document.createElement('input');fallback.value=url.href;fallback.readOnly=true;
        fallback.ariaLabel=tr('分享链接','Shared link');output.replaceChildren(fallback);
        try{await navigator.clipboard.writeText(url.href);output.prepend(tr('已复制','Copied'));}
        catch{fallback.select();output.prepend(tr('请复制下方链接','Copy the link below'));}
        return;
      }
      if(preview)return;
      if(!['add','favorites','remove','up','down'].includes(a))return;
      if(a==='add'){r.ids.push(picker.value);search.value='';}
      if(a==='favorites')for(const s of api.stars)if(api.voyage.isFavorite(s)&&!r.ids.includes(s.id))r.ids.push(s.id);
      if(a==='remove'){r.ids.splice(i,1);r.reasons=cleanReasons(r.reasons,r.ids);}
      const target=i+(a==='up'?-1:1);
      if(a==='up'||a==='down')[r.ids[i],r.ids[target]]=[r.ids[target],r.ids[i]];
      change();render();
      if(Number.isInteger(i)) {
        const row=stops.children[a==='remove'?Math.min(i,r.ids.length-1):target];
        (row?.querySelector('[data-bib="'+a+'"]:enabled')||row?.querySelector('button')||picker).focus();
      }
    };
    render();
  }

  function travel(r,i){
    if(!r.ids[i])return;
    Library.endTour();
    itinerary=r;stop=i;
    dialog.close();
    api.select(api.byId.get(r.ids[i]));
    refresh();
    guide.querySelector('[data-bib=edit]').focus({preventScroll:true});
  }
  function endRoute(){itinerary=null;guide.hidden=true;}
  function visit(th){if(itinerary&&itinerary.ids[stop]!==th.id)endRoute();}
  function refresh(){
    if(!itinerary)return;
    const r=itinerary;
    guide.hidden=false;
    guide.ariaLabel=tr('私人星图','My atlas');
    guide.innerHTML=button('prev','←','aria-label="'+tr('上一站','Previous stop')+'"'+(!stop?' disabled':''))+
      button('edit',routeTitle(r)+' · '+(stop+1)+'/'+r.ids.length)+
      button('next','→','aria-label="'+tr('下一站','Next stop')+'"'+(stop===r.ids.length-1?' disabled':''))+
      button('end','×','aria-label="'+tr('结束航行','End voyage')+'"');
    guide.onclick=e=>{
      const a=e.target.closest('button')?.dataset.bib;
      if(a==='prev'||a==='next')travel(r,stop+(a==='next'?1:-1));
      if(a==='edit')open('routes',api.selected(),r===draft?null:r);
      if(a==='end')endRoute();
    };
  }

  // The print document uses flowing text so an itinerary can span several sheets of paper.
  function printRoute(r){
    const frame=document.createElement('iframe');
    frame.title=tr('航线打印稿','Printable itinerary');
    frame.style.cssText='position:fixed;width:1px;height:1px;border:0;left:-3px';
    frame.onload=()=>{
      const page=frame.contentWindow;
      page.onafterprint=()=>frame.remove();
      page.print();
    };
    frame.srcdoc=`<!doctype html><meta charset="utf-8"><title>${esc(routeTitle(r))}</title>
      <style>@page{margin:21mm}body{color:#13263d;font:12pt/1.55 Georgia,serif;overflow-wrap:anywhere}header{text-align:center;color:#773b23;letter-spacing:.16em;border-bottom:1px solid #996737;padding:10px}h1{text-align:center;font-weight:400}p{white-space:pre-wrap}li{break-inside:avoid;padding:10px 0;border-bottom:1px solid #a89978}b{color:#773b23}</style>
      <header>✦　ATLAS COELESTIS　✦</header><h1>${esc(routeTitle(r))}</h1><p>${esc(r.preface)}</p>
      <ol>${linked(r.ids).map((s,i)=>{
        const to=r.ids[i+1],reason=r.reasons[pairKey(s.id,to)];
        return `<li><b>${esc(s.id)}</b>　${esc(s.name)}${reason ?
          `<p><b>${esc(reasonLabel(s.id,to))}</b>\n${esc(reason)}</p>` : ''}</li>`;
      }).join('')}</ol>`;
    document.body.append(frame);
  }
  function poster(r){
    const ctx=document.createElement('canvas').getContext('2d');
    let y=132;
    const ink='#172d46',red='#853a29';
    let content='';
    function lines(text,x,width,size,fill,center=false){
      ctx.font=size+'px Georgia,serif';
      const put=line=>{
        content+=`<text x="${x}" y="${y}" font-size="${size}" fill="${fill}" text-anchor="${center?'middle':'start'}">${esc(line)}</text>`;
        y+=size*1.5;
      };
      for(const paragraph of text.split('\n')){
        let row='';
        for(const part of paragraph.match(/[a-zA-Z0-9-]{1,18}|./gu)||[]){
          if(row&&ctx.measureText(row+part).width>width){put(row);row='';}
          row+=part;
        }
        put(row);
      }
    }
    lines(routeTitle(r),450,740,32,ink,true);
    if(r.preface){y+=15;lines(r.preface,90,710,19,ink);}
    y+=44;
    const points=[];
    for(const [i,s] of linked(r.ids).entries()){
      const x=100+22*Math.sin(i*1.9),cy=y-7;
      points.push([x,cy]);
      content+=`<path transform="translate(${x} ${cy})" d="M0-14 3-3 12 0 3 3 0 14 -3 3 -12 0 -3-3Z" fill="#a17132"/><text x="148" y="${y}" font-size="17" fill="${red}">${esc(s.id)}</text>`;
      lines(s.name,245,560,19,ink);
      const to=r.ids[i+1],reason=r.reasons[pairKey(s.id,to)];
      if(reason){
        lines(reasonLabel(s.id,to),148,647,16,red);
        lines(reason,148,647,17,ink);
      }
      y+=30;
    }
    const h=y+46;
    return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 ${h}" width="900" height="${h}" font-family="Georgia,serif">
      <rect width="900" height="${h}" fill="#f3e9d3"/>
      <rect x="20" y="20" width="860" height="${h-40}" fill="none" stroke="#a37a40" stroke-width="2"/>
      <rect x="26" y="26" width="848" height="${h-52}" fill="none" stroke="#a37a40"/>
      <text x="450" y="78" text-anchor="middle" font-size="16" letter-spacing="5" fill="${red}">✦　ATLAS COELESTIS　✦</text>
      <polyline points="${points.map(p=>p.join(',')).join(' ')}" fill="none" stroke="#98713b" stroke-dasharray="3 4"/>${content}</svg>`;
  }
  return {init,open,visit,endRoute,refresh};
})();
