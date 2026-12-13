// Secondary pages open over the current space. The painted room lives in DeskScene.
window.Study = (() => {
  'use strict';
  const esc=Atlas.escape, desk=document.createElement('dialog');
  const titles={
    letters:['星光来信','Letters by Starlight','Epistolae'],
    sands:['时间的尘埃','Sands of Time','Tempus'],
    recent:['案头手稿','Recent manuscripts','Folia'],
    errata:['致编者','To the editors','Corrigenda']
  };
  let api,tr,dispose;
  const find=q=>desk.querySelector(q);
  // These are original reading prompts. They never stand in for a historical quotation.
  const letters=[
    ['QM-02','今夜，请把一支笔平放在纸上，想象它指向一个试探态。慢慢转动它，能量随之升降。在所有方向中，哪一个让笔尖落到最低处？','Tonight, lay a pen across the page. Imagine it pointing along a trial state. Turn it slowly and follow the changing energy. In which direction does the nib come to rest at the lowest point?'],
    ['SS-01','把一粒盐举到灯下。晶面之间的距离太小，眼睛无法丈量。若以波长合适的射线照它，能否从一处亮斑，倒推两层原子的间距？','Hold a grain of salt to the light. The distance between its lattice planes is too small to see. With rays of a suitable wavelength, could one bright spot give that distance away?'],
    ['CM-01','一颗行星走过近日点，脚步忽然快了。把它与太阳连起来，隔一段相等的时间，描一片扇形。那些长短不同的扇形，有什么相同之处？','A planet quickens near the Sun. Draw a line between them and shade the region it sweeps out in each equal span of time. What do these long and short fans have in common?'],
    ['SM-07','请在五线谱边添上一架没有尽头的梯子。每升一级，能量便增加相同的一份。若把房间慢慢冷却，梯子上端的音符先怎样沉寂下来？','Beside a stave of music, sketch an endless ladder. Each step costs the same quantum of energy. As the room cools, how do the notes on the high rungs fall silent?'],
    ['TH-10','窗上的水汽凝成一颗珠子，壁炉还留着余温。设想一台在一热一冷之间往返的机器。有多少热量，纵然再小心也无法全部换成功？','A bead of water gathers on the pane while the hearth is still warm. Picture an engine cycling between two temperatures. What limit remains even when we take the greatest care to avoid losses?'],
    ['EL-03','让两束相干光在同一张白纸上重逢。在一处，两束光相加而更明亮。在另一处，它们却留下了暗纹。试着改变其中一束的路程。','Let two coherent beams meet on a white page. In one place they brighten each other. In another, a dark fringe appears. Try lengthening the journey of just one beam.'],
    ['SS-02','在纸上画满同样的格点，随后将整页旋转五分之一圈。倘若每一个格点都须回到格点上，哪一步会使你的图画为难？','Cover a page with a periodic lattice and turn it by a fifth of a revolution. If every point must land on a lattice point, where does the drawing resist you?'],
    ['MD-02','在纸的正面记下一段轨迹。翻到背面，从最后一刻出发，令时间步长变号。什么样的积分方法，能循原路把你带回第一页？','Trace an orbit on the front of this sheet. Turn it over, begin at the final instant and reverse the time step. Which integrators can carry you back along the same path?'],
    ['SM-01','想象一座有许多房间的旅馆，每一间都标着能量。温度改变时，旅人们重新分配住处。这座旅馆的账簿，怎样才能使所有概率之和恰好为一？','Imagine an inn with an energy written on every door. As the temperature changes, the guests redistribute themselves. How does the keeper make the probabilities in the ledger add up to one?'],
    ['CM-06','在两个固定的时刻之间，画一条轨迹，再在旁边添一条几乎相同的曲线。若作用量的一阶变化消失，我们是否就可以断言它最小？','Between two fixed instants draw a path, then sketch a neighbour almost indistinguishable from it. If the first variation of the action vanishes, must its value be a minimum?'],
    ['CB-01','两个原子靠近了。请把两条轨道的振幅相加，再相减，看看核与核之间的那一小片空间，如何在两张图中换了模样。','Two atoms approach. Add the amplitudes of their orbitals, then subtract them. Look closely at the little space between the nuclei. How has it changed?'],
    ['IM-03','将两个中性原子分开，直到它们的电子云几乎不再重叠。隔着这一段空白，瞬间的电荷起伏，还能给远方留下怎样的回声？','Separate two neutral atoms until their electron clouds scarcely overlap. Across the blank space between them, what echo can a passing fluctuation of charge still leave?']
  ];
  function letter(offset){
    const date=new Date();
    date.setDate(date.getDate()+offset);
    const day=Date.UTC(date.getFullYear(),date.getMonth(),date.getDate())/86400000;
    const pages=letters.filter(([id])=>api.byId.has(id));
    if(!pages.length)return '';
    const [id,zh,en]=pages[((day%pages.length)+pages.length)%pages.length];
    const star=api.byId.get(id);
    return `<article class="std-leaf">
      <time>${date.toLocaleDateString(tr('zh-CN','en-GB'),{dateStyle:'long'})}</time>
      ${atlasPlates.svg(star.dir)}
      <h3>${tr('亲爱的观星者，','Dear stargazer,')}</h3>
      <p>${tr(zh,en)}</p><i>Atlas Coelestis</i>
      <small>${tr('星图原创导读','An original letter from the atlas')}　·　${id}</small>
      <button data-star="${id}">${esc(star.name)} ↗</button>
      </article>
      <nav><button data-offset="${offset-1}">‹　${tr('前一封','Previous')}</button>
      <button data-offset="0">${tr('今日','Today')}</button>
      <button data-offset="${offset+1}">${tr('后一封','Next')}　›</button></nav>`;
  }
  function history(){
    let ids=[];
    try{
      const trail=JSON.parse(AtlasAtomicStorage.read('atlas-observationes-v1').value||'{}').trail;
      if(Array.isArray(trail))ids=[...new Set(trail.reverse())].filter(id=>api.byId.has(id));
    }catch{}
    if(api.selected()&&!ids.includes(api.selected().id))ids.unshift(api.selected().id);
    return `<article class="std-leaf">${ids.length?ids.slice(0,12).map(id=>
      `<button data-star="${esc(id)}">${esc(id)}　${esc(api.byId.get(id).name)}</button>`).join(''):
      `<p>${tr('纸页尚空。去星图选一颗星，或从今日的信读起。','The page is blank. Pick a star or open today’s letter.')}</p>
      <button data-room="letters">${tr(...titles.letters)}</button>`}</article>`;
  }
  function errata(){
    const id=api.selected()?.id||'';
    const url='https://github.com/sherrylixuecheng/atlas-coelestis';
    return `<article class="std-leaf"><h3>${tr('亲爱的读者，','Dear reader,')}</h3>
      <p>${tr('若在手稿上发现疑点，请写明条目编号、缺失的假设或需核对的出处。你可以在 GitHub 预览并提交建议。','Please include the catalogue ID, the assumption in question or a source to check. Review and submit your note on GitHub.')}</p>
      <a href="${url}/issues/new?title=${encodeURIComponent(id+' · '+tr('校勘建议','Correction'))}" target="_blank" rel="noopener">${esc(id)}　${tr('起草纠错信','Draft a correction')} ↗</a>
      <a href="${url}#build-and-contribute" target="_blank" rel="noopener">${tr('参与编纂','Contributing')} ↗</a></article>`;
  }
  function open(key,offset=0,focus=api.selected()){
    dispose?.();dispose=null;
    const [zh,en,latin]=titles[key];
    const room=document.querySelector('#instrument-desk[open]')?.dataset.room;
    const back=room==='annals'?tr('返回星河年鉴','Back to the Almanac'):
      room==='desk'?tr('返回私人书房','Back to the Study'):tr('返回上一页','Back');
    desk.dataset.leaf=key;
    desk.innerHTML=`<header><small>✦　${latin.toUpperCase()}　✦</small><h2 id="study-title">${tr(zh,en)}</h2>
      <button data-room="close" aria-label="${tr('合上','Close')}" autofocus>×</button></header>
      <div class="std-content"></div>
      <button class="std-back" data-room="close">‹　${back}</button>`;
    const body=find('.std-content');
    if(key!=='sands')body.innerHTML=key==='letters'?letter(offset):key==='recent'?history():errata();
    if(!desk.open)desk.showModal();
    desk.scrollTop=0;
    if(key==='sands'){
      dispose=river(body,focus);
      Instruments.siblings(desk,key,()=>[api.byId.get(find('.std-citation button')?.dataset.star)]);
    }
  }
  function init(context){
    api=context;tr=api.tr;
    desk.id='stargazer-study';
    desk.setAttribute('aria-labelledby','study-title');
    document.body.append(desk);
    desk.onclose=()=>{dispose?.();dispose=null;};
    desk.onclick=e=>{
      const el=e.target.closest('[data-room],[data-star],[data-offset]');
      if(!el)return;
      const {room:key,star,offset}=el.dataset;
      if(offset!==undefined){open('letters',Number(offset));return;}
      if(Object.hasOwn(titles,key)){open(key);return;}
      desk.close();
      if(star)api.select(api.byId.get(star));
    };
  }
  // Give each distinct citation year equal time. Braids are thematic, fine arcs are catalogue edges.
  function river(body,focus){
    const dated=api.stars.filter(t=>Number.isInteger(t.referenceYear)).sort((a,b)=>a.referenceYear-b.referenceYear);
    if(!dated.length){body.textContent=tr('未找到有年代的文献。','No dated citations.');return;}
    const years=[...new Set(dated.map(t=>t.referenceYear))],groups=years.map(y=>dated.filter(t=>t.referenceYear===y));
    const fields=new Map(api.dirs.map(d=>[d.n,d.fields]));
    const lanes=Atlas.fields.map((f,i)=>({...f,color:['#e8bb79','#8bbdee','#8ed5bd'][i]}));
    const points=groups.flatMap((stars,index)=>stars.map((star,j)=>{
      const tracks=lanes.filter(l=>fields.get(star.dir).includes(l.key));
      return {star,index,tracks,jitter:Math.sin(13*j+index)*.056,dx:j/stars.length*.7};
    }));
    const byId=new Map(points.map(p=>[p.star.id,p]));
    const links=points.flatMap(p=>p.star.depends.filter(id=>byId.has(id)).map(id=>[p,byId.get(id)]));
    const duration=180000;
    let elapsed=0,then,frame,index=-1,current,playing=false,gone=false;
    const papers=new Map(),reduced=matchMedia('(prefers-reduced-motion: reduce)');
    body.innerHTML=`<div class="std-lanes">${lanes.map(l=>`<span style="color:${l.color}">∿ ${tr(l.zh,l.en)}</span>`).join('')}</div>
      <div class="std-stream"><canvas aria-hidden="true"></canvas><b></b></div>
      <div class="std-controls"><button data-run></button>
      <input type="range" min="0" max="${years.length-1}" step="1" value="0" aria-label="${tr('最早所引文献年份','Earliest citation year')}">
      <time></time></div>
      <div class="std-citation"><select aria-label="${tr('这一年的条目','Entries this year')}"></select><button data-star=""></button><p></p></div>
      <small>${tr('按最早所引文献的出版年等距排列，细弧为目录前置关系。年份不代表首创。','Each earliest citation year gets equal space. Arcs show catalogue prerequisites. Dates do not establish priority.')}
      ${tr('未纪年','Undated')}　${api.stars.length-dated.length}</small>`;
    const canvas=find('canvas'),ctx=canvas.getContext('2d'),bar=find('input'),pick=find('select'),run=find('[data-run]');
    const cite=()=>{
      const t=current.star,p=papers.get(t.id);
      const button=find('[data-star]');
      button.dataset.star=t.id;button.textContent=t.id+' ↗';
      find('.std-citation p').textContent=p?[p.author,p.title].filter(Boolean).join('　·　'):t.ref||'';
    };
    api.libraryData().then(({papers:rows})=>{
      if(gone)return;
      for(const p of rows)for(const id of p.ids)if(!papers.has(id)&&Number(p.year)===api.byId.get(id)?.referenceYear)papers.set(id,p);
      cite();
    }).catch(()=>{}); // The entry's own formatted reference remains available offline.
    let w,h;
    const lane=(x,l)=>h*(.52+.22*Math.sin(x*.145+lanes.indexOf(l)*2.094));
    function paint(){
      const pos=Math.min(years.length-.001,elapsed/duration*years.length),i=Math.floor(pos);
      if(i!==index){
        index=i;
        bar.value=i;bar.setAttribute('aria-valuetext',String(years[i]));
        find('b').textContent=years[i];
        pick.replaceChildren(...groups[i].map(t=>new Option(t.id+' · '+t.name,t.id)));
        current=byId.get(pick.value);cite();
      }
      const secs=Math.floor(elapsed/1000);
      find('time').textContent=Math.floor(secs/60)+':'+String(secs%60).padStart(2,'0')+' / 3:00';
      const step=w/(w<550?16:31),x0=.75*w-pos*step;
      ctx.clearRect(0,0,w,h);
      for(const l of lanes){
        ctx.strokeStyle=l.color;
        for(let k=-5;k<=5;k++){
          ctx.beginPath();
          for(let x=0;x<=w+5;x+=5){
            const a=(x-x0)/step;
            ctx.lineTo(x,lane(a,l)+k*(2+1.5*Math.cos(a*.34)));
          }
          ctx.globalAlpha=k===0?.54:.12;ctx.stroke();
        }
      }
      for(const p of points){
        p.x=x0+(p.index+p.dx)*step;
        p.y=p.tracks.reduce((sum,l)=>sum+lane(p.index+p.dx,l),0)/p.tracks.length+p.jitter*h;
      }
      ctx.strokeStyle='#ebd7a7';
      for(const [a,b] of links){
        if(Math.max(a.index,b.index)>i||Math.max(a.x,b.x)<0)continue;
        ctx.globalAlpha=a===current||b===current?.84:.2;
        ctx.beginPath();ctx.moveTo(a.x,a.y);ctx.quadraticCurveTo((a.x+b.x)/2,Math.min(a.y,b.y)-h*.18,b.x,b.y);ctx.stroke();
      }
      for(const p of points){
        if(p.x<0||p.x>w||p.index>i)continue;
        const active=p.index===i,r=active?3.4:2;
        ctx.fillStyle=p.tracks.length===1?p.tracks[0].color:'#fff1c2';
        if(active){
          ctx.globalAlpha=.22;ctx.beginPath();ctx.arc(p.x,p.y,15-8*(pos-i),0,Math.PI*2);ctx.fill();
        }
        ctx.globalAlpha=active?1:.72;
        ctx.beginPath();ctx.arc(p.x,p.y,r,0,Math.PI*2);ctx.fill();
        if(p===current){ctx.globalAlpha=1;ctx.fillStyle='#ffefcd';ctx.font='14px Georgia';ctx.fillText(p.star.id,p.x-18,p.y-16);}
      }
    }
    function tick(now){
      if(!playing||gone)return;
      elapsed=Math.min(duration,elapsed+now-then);then=now;
      paint();
      if(elapsed>=duration)play(false);else frame=requestAnimationFrame(tick);
    }
    function play(on){
      cancelAnimationFrame(frame);playing=on;
      if(on){
        if(elapsed>=duration)elapsed=0;
        then=performance.now();frame=requestAnimationFrame(tick);
      }
      run.textContent=on?tr('Ⅱ 暂停','Ⅱ Pause'):elapsed>=duration?tr('↺ 重播','↺ Replay'):tr('▷ 播放','▷ Play');
    }
    run.onclick=()=>play(!playing);
    bar.oninput=()=>{elapsed=Number(bar.value)*duration/years.length+.001;play(false);paint();};
    pick.onfocus=()=>play(false);
    pick.onchange=()=>{current=byId.get(pick.value);cite();paint();};
    canvas.onclick=e=>{
      const p=points.filter(p=>p.index<=index).find(p=>Math.hypot(p.x-e.offsetX,p.y-e.offsetY)<10);
      if(!p)return;
      bar.value=p.index;bar.oninput();pick.value=p.star.id;pick.onchange();
    };
    const resize=()=>{
      const scale=Math.min(devicePixelRatio||1,2);
      w=canvas.clientWidth;h=canvas.clientHeight;
      canvas.width=w*scale;canvas.height=h*scale;ctx.setTransform(scale,0,0,scale,0,0);paint();
    };
    const obs=new ResizeObserver(resize);obs.observe(canvas);resize();
    const pauseIfNeeded=()=>{if(document.hidden||reduced.matches)play(false);};
    document.addEventListener('visibilitychange',pauseIfNeeded);
    reduced.addEventListener('change',pauseIfNeeded);
    const start=byId.get(focus?.id);
    if(start){
      bar.value=start.index;bar.oninput();pick.value=start.star.id;pick.onchange();
    }
    play(!reduced.matches&&!document.hidden);
    return ()=>{
      gone=true;cancelAnimationFrame(frame);obs.disconnect();
      document.removeEventListener('visibilitychange',pauseIfNeeded);
      reduced.removeEventListener('change',pauseIfNeeded);
    };
  }
  return {init,open};
})();
