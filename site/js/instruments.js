// Shared entrances for the sky, the engraved plates and the reading desk.
window.Instruments = (() => {
  const entry = document.getElementById('instruments');
  const desk = document.createElement('dialog');
  desk.id = 'instrument-desk';
  desk.setAttribute('aria-labelledby','desk-title');
  const tools = {
    cosmos:['宇宙尺度','Cosmic scales','从学科逐级走到定理和 Lean 引用，也可以切换星图布局。','Move from fields to theories and Lean references, or change the chart layout.','M10 24a14 10 0 1 0 28 0 14 10 0 1 0-28 0M8 33 40 15M21 24a3 3 0 1 0 6 0 3 3 0 1 0-6 0'],
    roam:['星夜漫游','Guided drift','让星图自动带你从一座星座移到下一座。','Visit one constellation after another automatically.','M32 31A14 14 0 0 1 18 10a15 15 0 1 0 14 21M31 11v12m-6-6h12'],
    symbols:['万象符号志','Symbols','从物理量走向不同理论','Follow a quantity across theories','M32 14H15l10 10-10 10h17M32 11v6m0 14v6'],
    hypotheses:['假设图谱','Hypotheses','循条件寻找结论','Explore the scope of a result','M13 11v26M35 11v26M13 24h22M20 17l7 7-7 7'],
    limitsLab:['理论极限','Limiting cases','两种描述在何处相遇','Compare predictions as a parameter varies','M10 10v27h29M14 15q4 19 24 19M14 28l24 6'],
    scholars:['群贤星座','Scholars','从人物、著作与合著关系寻星','Follow authors, works and coauthorship','M24 9a15 15 0 1 0 0 30 15 15 0 1 0 0-30M15 34q9-16 18 0M19 19a5 5 0 1 0 10 0 5 5 0 1 0-10 0'],
    genealogy:['知识血缘','Genealogy','选两条理论，分别查找共同的前置理论和 Lean 引理。','Compare two theories for shared prerequisites and Lean lemmas.',
      'M9 35l15-12 15 12M24 23V10M9 35h30M21 10h6v6h-6z'],
    gravitas:['理论引力','Gravitas','按后续条目数或跨学科联系，找出连接不同方向的理论。','Rank theories by their dependents or links across fields.',
      'M18 24a6 6 0 1 0 12 0 6 6 0 1 0-12 0M6 30C1 19 38 8 42 18S11 41 6 30Z'],
    gaps:['未明之地','Open ground','找出前置理论已形式化、自己仍待完成的条目。','Find unfinished entries whose prerequisites are already formalized.',
      'M10 35l6-15 8 6 7-14 8 23M8 35h32M20 11h8m-4-4v8'],
    study:['私人书房','The Study','点地球仪看年鉴，点羽毛笔写手记，或在案头编排私人航线。','Explore ten objects. Use the globe for the almanac or the quill for notes.',
      'M7 28h34M11 28v11m26-11v11M14 25h19M16 22h15M24 19V9m-6 9 6-9 6 9z'],
    letters:['星光来信','Epistolae','读今日的星空短笺','Read today’s letter',
      'M8 14h32v21H8zM8 14l16 13 16-13M8 35l12-11m20 11L28 24'],
    sands:['时间的尘埃','Sands of time','按年播放文献，每个有记录的年份停留同样久。','Play by year with equal time for each recorded publication year.',
      'M14 9h20M14 39h20M16 9C16 26 32 22 32 39M32 9C32 26 16 22 16 39M19 33h10'],
    foundations:['数学基石','Fundamenta','从引理反查物质科学定理','Trace a lemma back to theories',
      'M9 37h30M13 33h22M15 30V17m9 13V17m9 13V17M9 15l15-7 15 7z'],
    anatomia:['证明解剖','Anatomia','逐步回放 Lean 证明目标','Step through recorded Lean goals',
      'M14 9h20v30H14zM18 15h12M18 21h8M18 27h12M18 33h6'],
    almanac:['理论谱系','Theory families','按年代查看一条理论的前置和后续条目。','Follow a family of theories through time',
      'M8 13Q18 9 24 15Q30 9 40 13V35Q30 31 24 36Q18 31 8 35ZM24 15V36M13 19H19M29 19H35M13 24H19M29 24H35'],
    clocks:['双重纪年','Two chronologies','在项目历史中对照出版年与收录时间，或翻阅星图版次。','Compare citation and catalogue dates in Project history, or browse Editions.',
      'M8 24a10 10 0 1 0 20 0 10 10 0 1 0-20 0M20 24a10 10 0 1 0 20 0 10 10 0 1 0-20 0M18 18v6l-4 3M30 18v6l4 3'],
    art:['天文仪器','Armillary sphere','转动浑天仪，查看月相与昼夜','Rotate the rings, see lunar phases and switch palettes',
      'M10 23a14 14 0 1 0 28 0 14 14 0 1 0-28 0M10 23q14-12 28 0-14 12-28 0M14 10l20 26M16 13q17-3 17 20-17 3-17-20M17 39h14'],
    editions:['星图版次','Editions','回看收录变化，印制纪念星图','Replay catalogue changes and print a plate',
      'M12 11h24v26H12zM16 15h16v18H16zM24 17l2 5 5 2-5 2-2 5-2-5-5-2 5-2z'],
    music:['夜曲','Nocturne','在新标签页打开 YouTube，播放 Fly Me to the Moon。','Open Fly Me to the Moon on YouTube in a separate tab.',
      'M10 24a14 14 0 1 0 28 0 14 14 0 1 0-28 0M19 24a5 5 0 1 0 10 0 5 5 0 1 0-10 0M24 14a10 10 0 0 0-10 10M24 34a10 10 0 0 0 10-10'],
    lab:['数学实验室','Experimentum','改变模型参数，或在假设的边界先猜想、再查证。','Adjust model parameters or record a prediction and inspect the evidence in Quid Si.',
      'M18 9h12m-10 0v12L11 35q-1 3 3 3h20q4 0 3-3l-9-14V9M16 28q4-3 8 0t8 0M20 32h2m4 2h2M24 16h4'],
    limits:['假设的边界','Quid Si','撤去一个条件，猜想结论，再查看已核对的证据。','Predict what happens when a hypothesis is removed, then inspect the available evidence.',
      'M9 31h30M14 36V11m3 16q6-24 16-8m2 3 1 2m1 3 1 2M24 10v28'],
    relations:['理论变形','Metamorphosis','沿依赖、推广、近似与等价四类关系查找相关理论。','Trace dependencies, generalizations, approximations and equivalences.',
      'M11 32 24 13l13 19H11m13-19v19m-3-3 3 3 3-3M8 32a3 3 0 1 0 6 0 3 3 0 1 0-6 0M21 13a3 3 0 1 0 6 0 3 3 0 1 0-6 0'],
    interior:['证明的内部星空','Within a proof','查看编译后的 Lean 证明实际引用了哪些定理和公理。','See which theorems and axioms a compiled Lean proof uses.',
      'M10 24a14 14 0 1 0 28 0 14 14 0 1 0-28 0M17 24a7 7 0 1 0 14 0 7 7 0 1 0-14 0M24 7v34M7 24h34M13 13l22 22'],
    variants:['证明校勘','Variorum','校读多份来源与设定','Read multiple sources side by side',
      'M10 13h17v21H10zM14 18h9m-9 4h9m-9 4h5M27 17h10v21H19v-4m11-11h4m-4 4h4'],
    shelves:['Lean 藏书','Lean libraries','选一个 Lean 库，在星图上点亮使用它的条目。','Highlight the theories that use a chosen Lean library.',
      'M8 35h32M11 13h6v22h-6zM17 10h7v25h-7zM25 15l6-2 6 20-6 2zM11 17h6m0 13h7m2-11 6-2'],
    papers:['文献星河','Bibliography','按作者和年份找文献，导出 BibTeX。','Find papers by author and year, then export BibTeX.',
      'M14 10h22q-4 2-4 7v17H11q4-2 4-6V13q0-3-3-2t0 5h3M11 34q0 4 4 4h18q4 0 4-4h-5M19 17h9m-9 5h9m-9 5h6'],
    routes:['私人星图','My atlas','自己排定阅读顺序，保存、打印或分享这条路线。','Curate, print and share a route',
      'M11 32q4-12 12-6t12-9M11 29a3 3 0 1 0 0 6 3 3 0 1 0 0-6M35 11l1 4 4 1-4 1-1 4-1-4-4-1 4-1ZM12 16h12m-5-4 5 4-5 4'],
    ripple: ['理论涟漪','Ripples of thought','沿前置与后续逐层点亮星图','Trace prerequisites and consequences',
      'M10 24a14 6 0 1 0 28 0 14 6 0 1 0-28 0M6 26a18 10 0 0 0 36 0M24 10l2 7 6 2-6 2-2 7-2-7-6-2 6-2Z'],
    tours: ['星间旅程','Guided voyages','沿五条线索读物质科学','Five routes through the physical sciences',
      'M8 28Q13 9 26 24T40 17M12 34Q24 31 34 12M31 12h6m-3-3v6M9 34h6m-3-3v6M22 23h6m-3-3v6'],
    gemini: ['双星对读','Gemini','并排读两篇手稿，切换到知识血缘查共同前提和引理。','Read two folios side by side, then switch to Genealogy for shared prerequisites and lemmas.',
      'M24 18Q17 13 10 15v17q8-2 14 2 6-4 14-2V15q-7-2-14 3v16M13 20l7 1m-7 3 7 1m8-4 7-1m-7 5 7-1'],
    frontier: ['知识疆界','Terra Incognita','查看尚待形式化的理论','Survey open formalization work',
      'M8 29l11-12 9 11m-5-6 6-7 11 14M10 32h28M14 22l4 1 2-2 4 3M29 27a4 4 0 1 0 8 0'],
    formula: ['公式与 Lean','Formula & Lean','从数学符号读到形式化声明','Match symbols to formal declarations',
      'M24 13H12l8 11-8 11h12m2-17v12m0-6h11m-3-3 3 3-3 3'],
    plates: ['星座图鉴','Uranometria','翻阅各方向的铜版插图','Browse the engraved constellations',
      'M11 24a13 13 0 1 0 26 0 13 13 0 1 0-26 0M11 24h26M24 11c-11 8-11 18 0 26 11-8 11-18 0-26ZM10 33l28-18M24 11v26'],
    notes: ['研究手记','Research journal','记录猜想、反例与研究过程，备份或导入本机手记。','Record conjectures, counterexamples and research in progress. Back up or import your journal.',
      'M11 37 34 11Q20 11 16 26l-1 6Q31 31 34 11M23 24l6-1m-10 3 1-6M23 35h13']
  };
  const rooms=[
    ['sky','天穹星图','The Celestial Atlas','Uranometria'],
    ['annals','星河年鉴','The Celestial Almanac','Annales'],
    ['stacks','藏书阁','Bibliotheca','Bibliotheca'],
    ['desk','私人书房','The Study','Studium']
  ];
  // Keep earlier names as direct routes to their corresponding view.
  const aliases={study:['观星者的书房','The stargazer’s study'],sands:['按年播放','Play by year'],clocks:['项目历史','Project history'],
    frontier:['暗星探索','Dark stars']};
  function matches(term){
    const words=term.split(/\s+/);
    const ranked=[];
    for(const [key,row] of Object.entries(tools)){
      const labels=[...row.slice(0,2),...(aliases[key]||[])].map(s=>s.toLowerCase());
      const text=[...labels,...row.slice(2,4)].join(' ').toLowerCase();
      if(labels.includes(term))return [key];
      if(words.every(word=>text.includes(word)))ranked.push([key,labels.some(l=>l.includes(term))?0:1]);
    }
    return ranked.sort((a,b)=>a[1]-b[1]).map(([key])=>key);
  }
  const moon=document.querySelector('.masthead img');
  let api,room,cleanup;
  // Sibling views keep their current subject, even after a reader changes
  // the local selector without changing the star at the centre of the map.
  const families=[
    ['gemini','ripple'],['relations','gravitas'],['frontier','gaps'],
    ['formula','interior','anatomia','foundations'],['shelves','papers','routes'],
    ['almanac','sands','clocks']
  ];
  function siblings(dialog,key,subject=()=>[]){
    const family=families.find(keys=>keys.includes(key));
    if(!family)return;
    dialog.querySelector(':scope > .desk-siblings')?.remove();
    const strip=document.createElement('div');
    strip.className='desk-siblings';
    strip.setAttribute('role','group');
    strip.setAttribute('aria-label',api.tr('同卷切换','Related views'));
    for(const other of family){
      if(other===key)continue;
      const button=document.createElement('button');
      button.textContent=api.tr(...(aliases[other]||tools[other].slice(0,2)))+' ↗';
      button.onclick=e=>{
        e.stopPropagation();
        const context=subject();
        dialog.close();
        open(other,...context);
      };
      AtlasGuide.tag(button,other);
      strip.append(button);
    }
    (dialog.querySelector(':scope > h2')||dialog.querySelector(':scope > header')).after(strip);
  }
  function open(key,star,second) {
    // Dialog tools stack above a chamber. Map actions must expose the canvas.
    if(['ripple','roam','cosmos','art','tours','plates','gemini','relations','genealogy','gravitas'].includes(key))leave();
    star=star||undefined;
    if(key==='sky'){leave();return;}
    if(key==='study'){
      if(desk.open&&room==='desk'){
        const input=desk.querySelector('input');
        input.value='';input.oninput();desk.scrollTop=0;
      }else show('desk');
      return;
    }
    if (key==='ripple') { atlasBook.close(); Celestial.open(star); }
    else if (['gemini','frontier','formula','genealogy'].includes(key)) Research.open(key,star,second);
    else if (['lab','limits'].includes(key)) Experimentum.open(key,star);
    else if (['relations','interior','variants'].includes(key)) Metamorphosis.open(key,star);
    else if (['shelves','papers','routes'].includes(key)) Bibliotheca.open(key,star);
    else if(['gravitas','gaps'].includes(key))Lineage.open(key,star,second);
    else if(['recent','errata','letters','sands'].includes(key))Study.open(key,0,star);
    else if(key==='clocks')Editions.open(star,'clocks');
    else if(key==='foundations')Foundations.open(key,star);
    else if(key==='anatomia')Anatomia.open(star);
    else if(key==='almanac')api.openAlmanac(star);
    else if(key==='cosmos')Cosmos.open();
    else if(key==='roam')Artistry.roam();
    else if(key==='scholars')Scholars.open();
    else if(['symbols','hypotheses','limitsLab'].includes(key))Lexicon.open(key,star);
    else if(key==='art')Artistry.open();
    else if(key==='editions')Editions.open(star);
    else if(key==='music')Nocturne.open();
    else Library.open(key);
  }
  function leave(){
    cleanup?.();cleanup=null;
    if(desk.open)desk.close();
  }
  function tool(key){
    const [zh,en,a,b,path]=tools[key];
    return `<button data-tool="${key}" aria-label="${Atlas.escape(api.tr(zh,en))}"><svg aria-hidden="true" viewBox="0 0 48 48"><circle cx="24" cy="24" r="22"/><path d="${path}"/></svg><span aria-hidden="true">${api.tr(zh,en)}<small>${api.tr(a,b)}</small></span></button>`;
  }
  function sky(root){
    const {tr}=api;
    root.innerHTML=`<div class="sky-tools">
      <div><h3>${tr('观星','Observe')}</h3>${['cosmos','tours','plates','art','roam'].map(tool).join('')}</div>
      <div><h3>${tr('理论关系','Connections')}</h3>${['ripple','relations','gemini','gravitas'].map(tool).join('')}</div>
      </div><button class="sky-resume" data-dismiss>✧　${tr('回到星盘','Return to the sky')}</button>`;
  }
  function draw(next){
    cleanup?.();cleanup=null;
    room=next;
    const {tr}=api,star=api.selected();
    const info=rooms.find(r=>r[0]===room);
    desk.dataset.room=room;
    const label=([id,zh,en,latin],i)=>`<button data-room="${id}" ${id===room?'aria-current="page"':''}><i>${['Ⅰ','Ⅱ','Ⅲ','Ⅳ'][i]}</i><span>${tr(zh,en)}</span><small>${latin}</small></button>`;
    const search=tr('查找工具…','Find a tool…');
    desk.innerHTML=`<div class="hall-bar">
      <button class="hall-home" data-hall aria-label="${entry.textContent}"><img src="assets/moon.webp" alt=""></button>
      <h2 id="desk-title" tabindex="-1">${info?tr(info[1],info[2]):entry.textContent}</h2>
      <input type="search" aria-label="${search}" placeholder="${search}">
      <button class="desk-close" data-dismiss aria-label="${tr('返回星盘','Return to sky')}">×</button></div>
      <nav class="hall-nav" aria-label="${entry.textContent}">${rooms.map(label).join('')}
      ${!info?'<button class="hall-seal" data-cover><img src="assets/moon.webp" alt=""><span>'+tr('卷首语','Bookplate')+'</span></button>':''}</nav>
      ${star?`<button class="hall-star" data-dismiss aria-label="${star.id} · ${Atlas.escape(star.name)}">✦　${star.id}　·　${Atlas.escape(star.name)}</button>`:''}
      <div class="hall-results" aria-live="polite" hidden></div><div class="hall-scene"></div>`;
    const root=desk.querySelector('.hall-scene'),results=desk.querySelector('.hall-results');
    const input=desk.querySelector('input');
    input.oninput=()=>{
      const term=input.value.trim().toLowerCase();
      const keys=term?matches(term):[];
      root.hidden=!!term;results.hidden=!term;
      desk.querySelector('.hall-nav').hidden=!!term;
      results.innerHTML=keys.map(tool).join('')||tr('没有找到工具，请换一个关键词。','No tools found. Try another term.');
      AtlasGuide.describe(results);
    };
    input.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing)results.querySelector('button')?.click();};
    if(room==='sky')sky(root);
    else if(info){
      const scene={annals:window.AnnalsScene,stacks:window.StacksScene,desk:window.DeskScene}[room];
      // The painted globe and shelves are doors into the other spaces.
      const visit=(key,subject)=>{
        if(key==='almanac')draw('annals');
        else if(key==='shelves')draw('stacks');
        else open(key,subject);
      };
      cleanup=scene.render(root,{api,star,open:room==='desk'?visit:open,select:th=>{
        if(th&&api.byId.has(th.id)&&api.selected()!==th){api.selectInRoom(th);draw(room);}
      },tr});
    }
    desk.querySelector('.desk-close').before(AtlasGuide.button());
    AtlasGuide.describe(desk);
    if(room==='desk'){
      for(const b of root.querySelectorAll('[data-tool=almanac]'))AtlasGuide.tag(b,'annals');
      for(const b of root.querySelectorAll('[data-tool=shelves]'))AtlasGuide.tag(b,'stacks');
    }
    desk.scrollTop=0;
    desk.querySelector('h2').focus({preventScroll:true});
  }
  function show(next='hall'){
    api.voyage.dismiss();skyModes.pause();
    if(!desk.open)desk.showModal();
    draw(next);
  }
  function refresh(){
    entry.textContent=api.tr('观象台','Observatory');
    moon.setAttribute('aria-label',entry.textContent);AtlasGuide.refresh();
  }
  function init(context) {
    api=context;
    AtlasGuide.init(api,tools,rooms);
    document.body.append(desk);
    entry.onclick=moon.onclick=()=>show();
    moon.tabIndex=0;moon.setAttribute('role','button');moon.setAttribute('aria-haspopup','dialog');
    moon.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();show();}};
    desk.onclose=()=>{if(!desk.open){cleanup?.();cleanup=null;desk.replaceChildren();}};
    desk.onclick=e=>{
      const b=e.target.closest('button');
      if(!b||!desk.contains(b)||b.closest('.hall-scene')&&room!=='sky')return;
      if(b.dataset.room)draw(b.dataset.room);
      else if(b.dataset.tool)open(b.dataset.tool,api.selected()||undefined);
      else if(b.hasAttribute('data-dismiss'))leave();
      else if(b.hasAttribute('data-hall'))draw('hall');
      else if(b.hasAttribute('data-cover'))api.voyage.bookplate();
    };
  }
  function mount(nav,th) {
    nav.setAttribute('aria-label',entry.textContent);
    const compass=document.createElement('button');
    compass.textContent='☾ '+entry.textContent;
    compass.setAttribute('aria-haspopup','dialog');
    compass.onclick=()=>show();
    AtlasGuide.tag(compass,'hall');
    nav.prepend(compass,AtlasGuide.button());
    AtlasGuide.describe(nav);
    const keys=['ripple','gemini','notes'];
    if(Research.hasFormula(th.id))keys.unshift('formula','interior');
    else if(Atlas.hasProof(th))keys.unshift('interior');
    if(Experimentum.has(th.id))keys.unshift('lab');
    if(Anatomia.has(th.id))keys.unshift('anatomia');
    if(th.sources.length>1)keys.push('variants');
    if(th.status==='todo')keys.unshift('frontier');
    for(const key of keys){
      const button=document.createElement('button');
      button.dataset.tool=key;
      button.textContent=api.tr(...(key==='frontier'?aliases.frontier:tools[key].slice(0,2)));
      button.onclick=()=>open(key,th);
      AtlasGuide.tag(button,key);
      nav.append(button);
    }
    AtlasGuide.folioRoute(nav,th);
  }
  return {init,refresh,mount,open,siblings,leave,showSpace:key=>show(key)};
})();
