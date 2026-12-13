// The printed chart is immutable. The alternative embedding starts from its
// anchors and applies short, bounded displacements, never a second taxonomy.
window.Cosmos=(()=>{
  const esc=Atlas.escape,frame=document.createElement('dialog'),system=document.createElement('section');
  system.hidden=true;  // hidden until init, so exit() before boot is a no-op
  let api,tr,manual,organic,layout='charted',motion,focus,page=0,language;
  const labels={
    prior:['前置理论','Prerequisite'],next:['后续理论','Dependent'],
    case:['特例','Special case'],broader:['推广','Generalization'],
    target:['近似对象','Target'],model:['近似模型','Approximation'],equal:['等价','Equivalent']
  };
  function capture(){
    return api.dirs.map(d=>({cx:d.cx,cy:d.cy,points:d.stars.map(s=>({x:s.x,y:s.y}))}));
  }
  function relax(){
    const result=capture(),points=new Map(),groups=new Map();
    api.dirs.forEach((d,i)=>{
      const group=result[i];group.radius=d.rc*1.28;
      groups.set(d.n,group);
      d.stars.forEach((s,j)=>points.set(s.id,group.points[j]));
    });
    // A direction can lean toward its neighbours by at most one third of its
    // distance to the nearest other centre. Cross-field anchors stay in place.
    api.dirs.forEach((d,i)=>{
      const near=Math.min(...api.dirs.filter(other=>other!==d).map(o=>Math.hypot(d.cx-o.cx,d.cy-o.cy)));
      let x=0,y=0,n=0;
      for(const s of d.stars)for(const {id} of api.neighbours.get(s.id)){
        const other=api.byId.get(id);
        if(other.dir===d.n)continue;
        const dx=other.x-d.cx,dy=other.y-d.cy,dist=Math.hypot(dx,dy)||1;
        x+=dx/dist;y+=dy/dist;n++;
      }
      const bound=Math.min(110,near*.31)/Math.max(n,3);
      result[i].cx+=x*bound;result[i].cy+=y*bound;
      for(const pt of result[i].points){pt.x+=x*bound;pt.y+=y*bound;}
    });
    const bodies=api.stars.map(s=>({
      home:s,pt:points.get(s.id),group:groups.get(s.dir),
      linked:api.neighbours.get(s.id).map(l=>points.get(l.id))
    }));
    // Jacobi iteration. Each step sees the previous positions of all stars.
    for(let pass=0;pass<22;pass++){
      for(const b of bodies){
        const {pt,home,linked}=b;
        let x=.1*(home.x-pt.x),y=.1*(home.y-pt.y);
        for(const other of linked){
          const dx=other.x-pt.x,dy=other.y-pt.y,d=Math.hypot(dx,dy)||1;
          const pull=Math.min(10,Math.max(0,d-28)*.1)/(d*Math.sqrt(linked.length));
          x+=dx*pull;y+=dy*pull;
        }
        b.dx=x;b.dy=y;
      }
      for(let i=0;i<bodies.length;i++)for(let j=0;j<i;j++){
        const a=bodies[i],b=bodies[j],x=a.pt.x-b.pt.x;
        if(Math.abs(x)>31)continue;
        const y=a.pt.y-b.pt.y,d=Math.hypot(x,y);
        if(d>=31||!d)continue;
        const repel=(31-d)*.43/d;
        a.dx+=x*repel;a.dy+=y*repel;b.dx-=x*repel;b.dy-=y*repel;
      }
      for(const b of bodies){
        const {pt,group}=b;
        const x=pt.x+b.dx-group.cx,y=pt.y+b.dy-group.cy;
        const keep=Math.min(1,group.radius/Math.hypot(x,y));
        pt.x=group.cx+x*keep;pt.y=group.cy+y*keep;
      }
    }
    return result;
  }
  function tick(now){
    if(!motion)return;
    const {from,to,start}=motion;
    const t=api.reduce.matches?1:Math.min(1,Math.max(0,(now-start)/950));
    const k=t*t*(3-2*t),mix=(a,b)=>a+(b-a)*k;
    api.dirs.forEach((d,i)=>{
      const a=from[i],b=to[i];
      d.cx=mix(a.cx,b.cx);d.cy=mix(a.cy,b.cy);
      d.stars.forEach((s,j)=>{
        s.x=mix(a.points[j].x,b.points[j].x);s.y=mix(a.points[j].y,b.points[j].y);
        s.driftX=(d.cx-s.x)*.30;s.driftY=(d.cy-s.y)*.30;
      });
      if(t===1)d.figure=api.figure(d.stars);
    });
    if(t===1)motion=null;
    else api.redraw();
  }
  function setLayout(next,animate){
    if(layout===next)return;
    layout=next;
    if(next==='organic')organic??=relax();
    motion={from:capture(),to:next==='organic'?organic:manual,start:performance.now()};
    if(!animate||api.reduce.matches)tick(motion.start+951);
    api.redraw();
    try{localStorage.setItem('atlas-layout',next);}catch{}
  }
  function init(bindings){
    api=bindings;tr=api.tr;manual=capture();
    frame.id='cosmos';frame.className='atlas-instrument';
    frame.setAttribute('aria-labelledby','cosmos-title');
    system.id='planetarium';system.setAttribute('aria-labelledby','planet-title');
    document.body.append(frame,system);
    try{if(localStorage.getItem('atlas-layout')==='organic')setLayout('organic',false);}catch{}
    system.onclick=e=>{
      const button=e.target.closest('button');
      if(!button)return;
      const {to,step}=button.dataset;
      if(step){page+=Number(step);paint();system.querySelector('[data-step]:enabled')?.focus();return;}
      if(to==='back'){exit();return;}
      if(to==='lean'){api.zoom(focus,7);return;}
      if(to==='manuscript'){api.select(focus);return;}
      if(to==='lab'){Experimentum.open('lab',focus);return;}
      if(to==='hypotheses'||to==='symbols'){Lexicon.open(to,focus);return;}
      if(to==='setting'){open();return;}
      if(api.byId.has(to))api.select(api.byId.get(to));
    };
  }
  function open(){
    const star=focus||AtlasSelection.suggest('cosmos',t=>Research.hasFormula(t.id)&&t.depends.length);
    const dir=api.dirs.find(d=>d.n===star.dir),lang=api.lang();
    const choices=(list,id,label)=>list.map(t=>new Option(label(t),t.id,t.id===id,t.id===id));
    frame.innerHTML=`<header><span>Universum</span><h2 id="cosmos-title">${tr('宇宙尺度','Cosmic scales')}</h2>
      <button data-close aria-label="${tr('合上','Close')}" autofocus>×</button></header>
      <div class="co-layout"><button data-map="charted">${tr('原图','Charted')}</button>
      <button data-map="organic">${tr('自然星云','Natural clouds')}</button></div>
      <p>${tr('原图按学科归属布置。自然星云保留方向锚点，让有目录关联的星彼此靠近。间距仅用于阅读。','The chart follows field membership. Natural clouds pull linked entries together around their direction anchors. Distance is illustrative.')}</p>
      <div class="co-scales">
        <button data-jump="sky">Ⅰ　${tr('宇宙','Universe')}</button><span>${tr('物质科学','Physical sciences')} · ${api.stars.length}</span>
        <button data-jump="field">Ⅱ　${tr('星系','Galaxy')}</button><select aria-label="${tr('学科','Field')}"></select>
        <button data-jump="dir">Ⅲ　${tr('星座','Constellation')}</button><select aria-label="${tr('方向','Direction')}"></select>
        <button data-jump="star">Ⅳ　${tr('行星系','Planets')}</button><select aria-label="${tr('条目','Entry')}"></select>
        <button data-jump="lean">Ⅴ　Lean</button><span data-coverage></span>
      </div><p>${tr('在右栏选星，点击左栏的尺度前往。交叉方向可从多个星系进入。','Select on the right, then travel with the scales on the left. Shared directions appear in multiple galaxies.')}</p>`;
    const [field,group,item]=frame.querySelectorAll('select');
    const lean=frame.querySelector('[data-jump=lean]');
    field.replaceChildren(...Atlas.fields.map(f=>new Option(f[lang],f.key)));
    field.value=dir.fields[0];
    function sync(){
      lean.disabled=!item.value||!Research.hasFormula(item.value);
      frame.querySelector('[data-coverage]').textContent=lean.disabled?tr('暂无选读快照','No selected snapshot'):tr('证明项的两层引用','Two layers of references');
      frame.querySelector('[data-jump=star]').disabled=!item.value;
    }
    function populate(){
      const list=api.dirs.find(d=>d.n===+group.value)?.stars||[];
      const candidate=AtlasSelection.pick('cosmos',list,star);
      item.replaceChildren(...choices(list,candidate?.id,t=>t.id+' · '+t.name));sync();
    }
    function directions(){
      group.replaceChildren(...api.dirs.filter(d=>d.fields.includes(field.value)).map(d=>new Option(d.n+' · '+d[lang],d.n,d===dir,d===dir)));
      populate();
    }
    field.onchange=directions;group.onchange=populate;item.onchange=sync;directions();
    for(const b of frame.querySelectorAll('[data-map]'))b.setAttribute('aria-pressed',String(b.dataset.map===layout));
    frame.onclick=e=>{
      const b=e.target.closest('button');if(!b)return;
      frame.close();
      const {jump,map}=b.dataset;
      if(map){setLayout(map,true);api.travel('sky');}
      else if(jump)api.travel(jump,Atlas.fields.find(f=>f.key===field.value),api.dirs.find(d=>d.n===+group.value),api.byId.get(item.value));
    };
    frame.showModal();
  }
  function paint(){
    const th=focus;
    const planets=api.neighbours.get(th.id).map(({kind,id})=>[id,tr(...labels[kind]),id,api.byId.get(id).name,kind]);
    if(Experimentum.has(th.id))planets.push(['lab',tr('实验','Model'),'✧',tr('数学实验室','Experimentum')]);
    if(Lexicon.hasHypotheses(th.id))planets.push(['hypotheses',tr('假设','Hypotheses'),'∴']);
    if(Lexicon.hasSymbols(th.id))planets.push(['symbols',tr('符号','Symbols'),'β']);
    const n=Math.max(1,Math.ceil(planets.length/6)),visible=planets.slice(page*6,page*6+6);
    const orbs=visible.map(([id,label,title,tip,kind],i)=>{
      const a=Math.PI*2*i/visible.length;
      const x=50+34*Math.sin(a),y=50-37*Math.cos(a);
      return `<button data-to="${esc(id)}" data-kind="${kind||'tool'}" title="${esc(tip||label)}" style="left:${x}%;top:${y}%">
        <i></i>${esc(title)}<small>${esc(label)}</small></button>`;
    });
    system.innerHTML=`<header><button data-to="back" class="btn">↙ ${tr('退回星图','Zoom out')}</button>
      <button data-to="setting" class="btn">Ⅳ　${tr('行星系','Planetary system')}</button>
      ${Research.hasFormula(th.id)?'<button data-to="lean" class="btn">Ⅴ　Lean ↗</button>':''}</header>
      <div class="co-orbit"><svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">
      <ellipse cx="50" cy="50" rx="35" ry="38"/><ellipse cx="50" cy="50" rx="34" ry="37"/>
      <ellipse cx="50" cy="50" rx="26" ry="28"/><ellipse cx="50" cy="50" rx="17" ry="19"/>
      </svg>${orbs.join('')}
      <button class="co-sun" data-to="manuscript"><i></i>${esc(th.id)}<small>${tr('读手稿','Read folio')}</small></button></div>
      <footer><h2 id="planet-title">${esc(th.name)}</h2><div>${esc(api.setting(th.setting))} · ${planets.length?tr('轨道按目录关系与阅读工具编排','Orbits show catalogue links and reading tools'):tr('暂无相邻条目','No recorded neighbours')}</div>
      ${n>1?`<nav><button class="btn" data-step="-1" ${!page?'disabled':''} aria-label="${tr('上一页','Previous')}">‹</button>　${page+1} / ${n}　<button class="btn" data-step="1" ${page===n-1?'disabled':''} aria-label="${tr('下一页','Next')}">›</button></nav>`:''}</footer>`;
  }
  let lastZoom;
  function update(star,k,flight){
    const visible=star&&k>3.6&&(k<5.9||!Research.hasFormula(star.id));
    if(!visible){
      if(!system.hidden){system.hidden=true;document.body.classList.remove('cosmic-depth');}
      focus=null;lastZoom=undefined;return;
    }
    if(focus!==star||language!==api.lang()){
      focus=star;language=api.lang();page=0;paint();
    }
    if(system.hidden){system.hidden=false;document.body.classList.add('cosmic-depth');}
    if(lastZoom!==k){
      const entering=Math.min(1,(k-3.6)/.8);
      system.style.opacity=entering;
      system.style.setProperty('--co-focus',.4+.6*entering);
      lastZoom=k;
    }
    const inert=!!flight||SkyFlow.active();
    if(system.inert!==inert)system.inert=inert;
  }
  function exit(){if(system.hidden)return false;api.frame(focus);return true;}
  return {init,open,tick,update,exit,active:()=>!system.hidden,orbit:th=>api.travel('star',null,null,th)};
})();
