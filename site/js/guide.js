// Plain-language glosses share the Observatory's bilingual tool catalogue.
window.AtlasGuide=(()=>{
  const hints={
    hall:['打开四个空间，或用中文、英文查找工具。','Open the four spaces or find a tool in English or Chinese.'],
    sky:['转动星图，找一条理论的前提、后续和相关理论。','Explore the chart, prerequisites and related theories.'],
    annals:['按所引文献的年份找理论。年份不能判定谁最早提出它。','Find theories by the year of a cited work. This date does not establish priority.'],
    stacks:['查文献、读 Lean 证明、做数值实验，或寻找待证明的命题。','Find sources, read Lean proofs, try numerical examples or look for open work.'],
    desk:['点手稿看足迹、羽毛笔写批注、蜡封提纠错。桌下可编排私人航线。','Use the manuscript for history, the quill for notes and the seal for corrections. Plan a route below the desk.'],
    recent:['查看最近读过的手稿。','Reopen a recently read folio.'],
    errata:['核对当前条目，准备给编者的纠错建议。','Review this entry and prepare a correction for the editors.'],
    cover:['翻开卷首语，读卢克莱修的《物性论》。','Open the bookplate to read Lucretius on the nature of things.'],
    compass:['找一颗未读的星、查看收藏，或在两条理论间寻找最短路径。','Find an unread star, revisit favorites or trace a shortest path between theories.'],
    mode:['切换星图的显示方式，按前置关系、文献年代或证明状态看星。','Explore the same stars by prerequisites, publication year or proof status.'],
    orbit:['围绕这条理论查看相关条目，或深入已有的 Lean 引用。','Explore related entries and available Lean references around this theory.'],
    selected:['回到星盘，继续阅读这条理论。','Return to the chart and read this entry.'],
    guide:['查看图标、画中物件和工具名称的解释。','Look up icons, objects in the paintings and tool names.'],
    year:['把预览的理论带到其他空间。若已选中，点上方编号返回手稿。','Select this entry across spaces. Use the ID above to return to its folio.']
  };
  const groups=[
    ['sky','cosmos tours plates art roam ripple relations gemini gravitas'],
    ['annals','almanac sands scholars clocks'],
    ['stacks','papers shelves formula interior foundations anatomia variants lab hypotheses limitsLab symbols frontier gaps'],
    ['desk','letters notes routes music']
  ];
  const controls=[
    ['弦月 · 观象台','Crescent · Observatory','hall'],
    ['罗盘','Compass','compass'],
    ['Ⅱ / ▷','Ⅱ / ▷','rotation'],['✧ / ↩','✧ / ↩','quiet'],['黑胶唱片','Record','music'],
    ['行星系','Planetary system','orbit']
  ];
  const sheet=document.createElement('dialog'),tip=document.createElement('div');
  const routeId='SS-01',routeKey='atlas-first-reading-seen';
  let api,tr,tools,rooms,target,timer,hideTimer,routeActive=false;

  function endRoute(){
    routeActive=false;
    document.querySelectorAll('.atlas-route').forEach(el=>el.remove());
    document.querySelectorAll('[data-guide-symbol]').forEach(el=>delete el.dataset.guideSymbol);
  }
  function action(card,label,run){
    const b=document.createElement('button');
    b.type='button';b.className='atlas-action';b.textContent=label;b.onclick=run;
    const row=card.querySelector('.route-actions');
    row.insertBefore(b,row.querySelector('[data-route-end]'));
    return b;
  }
  function routeCard(step,n,title,copy,returnFocus){
    const card=document.createElement('aside');
    card.className='atlas-route';
    card.dataset.step=step;
    card.setAttribute('aria-labelledby','atlas-route-'+step);
    card.innerHTML=`<div class="route-progress">${tr('第一次读星','A first reading')} · ${n} / 4</div>
      <h3 id="atlas-route-${step}" tabindex="-1">${title}</h3><p>${copy}</p><div class="route-actions"></div>`;
    const exit=action(card,n===4?tr('完成引导','Finish guide'):tr('跳过引导','Skip guide'),()=>{
      endRoute();
      returnFocus()?.focus();
    });
    exit.dataset.routeEnd='';
    return card;
  }
  function letterButton(){
    const b=document.createElement('button');
    b.type='button';b.className='letter-invite';
    b.setAttribute('aria-haspopup','dialog');
    b.textContent=tr('✉　来自开发者的一封信','✉　A letter from the developer');
    b.onclick=()=>{
      hide();
      const letter=document.createElement('dialog');
      letter.id='atlas-letter';
      letter.setAttribute('aria-labelledby','letter-heading');
      letter.innerHTML=`<button type="button" autofocus aria-label="${tr('关闭','Close')}">×</button>
        <div class="letter-mark" aria-hidden="true">☙　☾　❧</div>
        <p class="letter-dedication">${tr('献给我爱的世界，<span>与我爱的人们。</span>','To the world I love, <span>and to the people I love.</span>')}</p>
        <h2 id="letter-heading">${tr('给翻开这本书的你','Dear reader,')}</h2>
        <p>${tr('不知道你有没有在一本课本的某一页，遇见过这样一句话。','Perhaps you have come across a line like this in a textbook.')}</p>
        <p class="letter-quote">${tr('「显然可得……」','“It follows immediately that…”')}</p>
        <p>${tr('从上一行到下一行，印在纸上不过半寸。有时候，我们却要走上很远。','On the page, the two lines are barely half an inch apart. Sometimes it takes us a very long time to travel that distance.')}</p>
        <p>${tr('我想把这段路画下来。沿着它往回走，也许会遇见一位在暗室里等底片显影的人，一位为同一个问题写下另一种证明的人。再往前，纸上还有大片空白。','I wanted to draw a map of that journey. Follow it back and you might meet someone waiting in a darkroom for an image to appear, or someone who found another proof of the same result. Look ahead and much of the page is still blank.')}</p>
        <p>${tr('如果哪天，你也在这里停了很久，就在页边留一个问号吧。也许下一位读者，恰好带着你在等的那一行。','If you find yourself lingering here, leave a question mark in the margin. Perhaps the next reader will bring the very line you have been waiting for.')}</p>
        <p class="letter-farewell">${tr('在一个由物质构成的宇宙里，<br>我依然相信思想可以抵达群星。','In a universe made of matter,<br>I still believe that thought can reach the stars.')}</p>
        <footer><em>From Sherry Cheng</em>
          ${tr('一个唯心的理科生，<br>也是天穹图谱的第一位读者。','An idealist in the physical world,<br>and the first reader of Atlas Coelestis.')}</footer>`;
      letter.querySelector('button').onclick=()=>letter.close();
      letter.onclose=()=>letter.remove();
      document.body.append(letter);
      letter.showModal();
    };
    return b;
  }
  function chartRoute(){
    if(!routeActive)return;
    const card=routeCard('chart',1,tr('从一颗星开始','Start with one star'),
      tr('一颗星代表一条理论。拖动星图平移，拖外圈旋转，滚轮或双指缩放。试着搜 SS-01，选第一条结果，看看晶体怎样衍射光。最近 100 次阅读会自动保存在此浏览器，共用设备的其他使用者可能看到。',
        'Each star is a theory. Drag to pan, drag the rim to rotate, and scroll or pinch to zoom. Try SS-01 and choose the first result to explore crystal diffraction. Your last 100 visits are saved automatically in this browser and may be visible to others using it.'),
      ()=>document.querySelector('.masthead .atlas-help'));
    card.id='atlas-first-route';
    card.append(letterButton());
    action(card,tr('试搜 SS-01','Try searching SS-01'),()=>{
      const q=document.getElementById('q');
      q.value=routeId;q.focus();q.dispatchEvent(new Event('input',{bubbles:true}));
    });
    action(card,tr('直接打开','Open directly'),()=>{
      api.select(api.byId.get(routeId));
      document.getElementById('atlas-route-folio')?.focus();
    }).dataset.routeOpen='';
    const previous=document.getElementById(card.id);
    if(previous)previous.replaceWith(card);
    else document.querySelector('.controls').after(card);
    return card;
  }
  function startRoute(){
    if(!api.byId.has(routeId))return;
    routeActive=true;
    try{localStorage.setItem(routeKey,'1');}catch{}
    return chartRoute();
  }
  function introduce(){
    const query=new URLSearchParams(location.search);
    if(query.has('star')||query.has('space'))return;
    try{if(query.get('guide')!=='1'&&localStorage.getItem(routeKey))return;}catch{}
    startRoute();
  }
  function folioRoute(nav,star){
    if(!routeActive||star.id!==routeId)return;
    const card=routeCard('folio',2,tr('读懂这页手稿','Read the folio'),
      tr('SS-01 是理论编号，SS-01.2 是其中一条命题。「上游已形式化」指其他库已有证明。这里，FormalChem 证明了布拉格与劳厄两个标量方程等价。Lean 检查数学推导，科学假设仍需人工审核。',
        'SS-01 is a theory. SS-01.2 is one result. “Upstream proofs” means another library supplied the proof. Here FormalChem proves the scalar Bragg and Laue equations equivalent. Lean checks the mathematics. Scientific assumptions need separate review.'),
      ()=>nav.querySelector('[data-tool=formula]'));
    action(card,tr('对照公式与 Lean','Compare formula & Lean'),()=>api.formula(star));
    action(card,tr('返回星图','Back to chart'),()=>{
      document.getElementById('closeP').click();
      document.getElementById('atlas-route-chart')?.focus();
    });
    nav.closest('.leaf').querySelector('h2').after(card);
    requestAnimationFrame(()=>{
      if(card.isConnected&&card.getClientRects().length)card.scrollIntoView({block:'nearest'});
    });
  }
  function formulaRoute(article,star){
    if(!routeActive||star.id!==routeId)return;
    const close=()=>article.closest('dialog').querySelector('[data-close]');
    const key=()=>[...article.querySelectorAll('.rs-keys button')].find(b=>b.title==='lam');
    const card=routeCard('formula',3,tr('找到波长 λ','Find the wavelength λ'),
      tr('点公式中任意一个 λ，或按下方的 λ 键。看看 Lean 在哪里使用了这个量。','Select either λ in the formula or the λ key below. Look for its name in Lean.'),
      ()=>key()||close());
    action(card,tr('返回手稿','Back to folio'),()=>close().click());
    const expression=article.querySelector('.rs-expression');
    if(!expression)return;
    expression.before(card);
    return ()=>{
      const lambda=key();
      if(!lambda||!card.isConnected)return;
      lambda.dataset.guideSymbol='';
      const done=()=>{
        if(!card.isConnected||!routeActive)return;
        delete lambda.dataset.guideSymbol;
        const last=routeCard('result',4,tr('找到了！λ 对应 lam','You found λ in Lean'),
          tr('高亮的 lam 是波长。hlam : 0 < lam 表示波长必须为正。点开完整证明，找 ↔ 两边的方程。以后点「?」就能重看引导或查找工具。',
            'The highlighted lam is the wavelength. The hypothesis hlam : 0 < lam requires it to be positive. Open the proof to see the equations on either side of ↔. Use ? to replay the guide or find tools.'),
          ()=>lambda);
        const source=article.querySelector('.rs-anchor a').cloneNode(false);
        source.className='atlas-action';
        source.textContent=tr('完整证明 ↗','Full proof ↗');
        last.querySelector('.route-actions').prepend(source);
        card.remove();
        article.querySelector('.rs-declaration').after(last);
        last.querySelector('h3').focus({preventScroll:true});
        last.scrollIntoView({block:'nearest'});
      };
      for(const el of [lambda,...article.querySelectorAll('.rs-expression .rs-token')]){
        if(el.textContent==='λ')el.addEventListener('click',done,{once:true});
      }
    };
  }
  function explain(key){
    const row=tools[key];
    return row?tr(row[2],row[3]):tr(...hints[key]);
  }
  function tag(el,key){
    if(!el||(!tools[key]&&!hints[key]))return;
    el.dataset.gloss=key;
    el.setAttribute('aria-description',explain(key));
  }
  function describe(root){
    for(const b of root.querySelectorAll('[data-tool],[data-stacks-tool],[data-annals],.hall-nav [data-room],[data-cover],[data-hall],.hall-star,.annals-source button,[data-planets]')){
      const d=b.dataset;
      tag(b,d.tool||d.stacksTool||d.annals||d.room||(b.matches('[data-cover]')?'cover':b.matches('[data-hall]')?'hall':b.matches('.hall-star')?'selected':b.matches('[data-planets]')?'orbit':'year'));
    }
  }
  function button(){
    const b=document.createElement('button');
    b.type='button';b.className='atlas-help';b.textContent='?';
    b.setAttribute('aria-label',tr('使用说明','Visitor guide'));b.setAttribute('aria-haspopup','dialog');
    tag(b,'guide');b.onclick=()=>show();
    return b;
  }
  function show(){
    hide();
    const headings={clocks:['项目历史 · 双重纪年与星图版次','Project history · Two chronologies and Editions'],
      sands:['按年播放 · 时间的尘埃','Play by year · Sands of time']};
    const pair=(name,text)=>`<dt>${name}</dt><dd>${text}</dd>`;
    const current=document.querySelector('#instrument-desk[open]')?.dataset.room;
    if(sheet.open)return;
    sheet.innerHTML=`<header><h2 id="guide-heading">${tr('使用说明','Visitor guide')}</h2><button data-close autofocus aria-label="${tr('关闭','Close')}">×</button></header>
      <p>${tr('在星图上搜索编号或理论名。点星读条件、文献和证明。点弦月后，搜索框改为查找工具。','Search the chart for a theory or ID. Select a star to read its assumptions, citations and proofs. Inside the crescent, search for tools instead.')}</p>
      <button type="button" class="atlas-action" data-replay>${tr('开始 SS-01 引导','Start the SS-01 guide')}</button>
      <details ${!current||current==='hall'?'open':''}><summary>${tr('星盘上的符号','Chart controls')}</summary><dl>${controls.map(([zh,en,k])=>pair(tr(zh,en),explain(k))).join('')}</dl></details>
      ${groups.map(([id,keys],i)=>`<details ${id===current?'open':''}><summary>${tr(rooms[i][1],rooms[i][2])}</summary><p>${explain(id)}</p><dl>${keys.split(' ').map(k=>pair(tr(...(headings[k]||tools[k])),explain(k))).join('')}</dl></details>`).join('')}`;
    sheet.querySelector('header').after(letterButton());
    const shortcuts=document.createElement('div');
    shortcuts.className='guide-shortcuts';
    const jump=(label,run)=>{
      const b=document.createElement('button');
      b.type='button';b.className='atlas-action';b.textContent=label;
      b.onclick=()=>{sheet.close();endRoute();atlasBook.close();run();};
      shortcuts.append(b);
    };
    jump(tr('查证明状态','Filter by proof status'),()=>{
      Instruments.leave();
      const mode=document.getElementById('modePick');
      mode.value='veritas';mode.dispatchEvent(new Event('change'));
      document.querySelector('.observatory select')?.focus();
    });
    jump(tr('查找工具','Find a tool'),()=>Instruments.showSpace('hall'));
    jump(tr('查年代','Explore by year'),()=>Instruments.showSpace('annals'));
    jump(tr('读文献与证明','Read papers & proofs'),()=>Instruments.showSpace('stacks'));
    jump(tr('查看手记','Find my notes'),()=>Instruments.showSpace('desk'));
    sheet.querySelector('[data-replay]').after(shortcuts);
    sheet.querySelector('[data-close]').onclick=()=>sheet.close();
    sheet.querySelector('[data-replay]').onclick=()=>{
      sheet.close();
      Instruments.leave();
      atlasBook.close();
      document.getElementById('home').click();
      document.getElementById('results').hidden=true;
      startRoute()?.querySelector('h3').focus({preventScroll:true});
    };
    sheet.showModal();sheet.scrollTop=0;
  }
  function hide(){
    clearTimeout(timer);clearTimeout(hideTimer);target=null;tip.remove();
  }
  function reveal(el){
    if(!el.isConnected||!el.getClientRects().length||el!==target)return;
    const key=el.dataset.gloss;
    const name=el.getAttribute('aria-label')||tools[key]&&tr(...tools[key].slice(0,2))||'';
    tip.textContent=(name?name+'　':'')+el.getAttribute('aria-description');
    (el.closest('dialog')||document.body).append(tip);
    const r=el.getBoundingClientRect(),w=tip.offsetWidth,h=tip.offsetHeight;
    tip.style.left=Math.max(8,Math.min(innerWidth-w-8,r.left+(r.width-w)/2))+'px';
    tip.style.top=Math.max(6,r.top>h+12?r.top-h-6:Math.min(innerHeight-h-6,r.bottom+6))+'px';
  }
  function begin(e){
    if(e.pointerType==='touch')return;
    const el=e.target.closest('[data-gloss]');
    if(el===target&&el){clearTimeout(hideTimer);return;}
    if(!el||e.type==='focusin'&&!el.matches(':focus-visible'))return;
    hide();target=el;
    // These controls already expose their current action as an accessible name.
    if(el.hasAttribute('aria-label'))el.removeAttribute('title');
    timer=setTimeout(()=>reveal(el),e.type==='focusin'?100:380);
  }
  function init(context,catalog,spaces){
    api=context;tr=api.tr;tools=catalog;rooms=spaces;
    hints.rotation=['暂停或继续星盘自转。漫游时控制漫游进度。','Pause or resume rotation, or pause a guided drift.'];
    hints.quiet=['收起导航静观星空，点回转箭头恢复。','Hide the controls. Use the return arrow to bring them back.'];
    sheet.id='atlas-guide';sheet.className='atlas-instrument';sheet.setAttribute('aria-labelledby','guide-heading');document.body.append(sheet);
    tip.id='atlas-gloss';tip.setAttribute('aria-hidden','true');
    document.addEventListener('pointerover',begin);
    document.addEventListener('focusin',begin);
    document.addEventListener('pointerout',e=>{
      if(target?.contains(e.target)&&!target.contains(e.relatedTarget))hideTimer=setTimeout(hide,140);
    });
    tip.onpointerenter=()=>clearTimeout(hideTimer);
    tip.onpointerleave=hide;
    document.addEventListener('focusout',e=>{if(target===e.target)hide();});
    for(const name of ['pointerdown','scroll','close'])document.addEventListener(name,hide,true);
    addEventListener('resize',hide);
    document.addEventListener('keydown',e=>{
      if(e.key==='Escape'&&tip.isConnected){e.preventDefault();e.stopPropagation();hide();}
      else if(e.key==='?'&&!e.ctrlKey&&!e.altKey&&!e.metaKey&&!e.target.closest('input,textarea,select,[contenteditable],dialog:not(#instrument-desk,.codex)')&&!document.querySelector('dialog[open]:not(#instrument-desk,.codex)')){
        e.preventDefault();show();
      }
    },true);
  }
  function refresh(){
    hide();
    for(const [sel,key] of [['.masthead img','hall'],['#instruments','hall'],['#modePick','mode'],['.voyage-entry','compass'],['#drift','rotation'],['#veil','quiet'],['#nocturne','music'],['.orbis-small','art']])tag(document.querySelector(sel),key);
    const head=document.querySelector('.masthead h1');
    head.querySelector('.atlas-help')?.remove();head.append(button());
    chartRoute();
  }
  return {init,refresh,tag,describe,button,introduce,folioRoute,formulaRoute};
})();
