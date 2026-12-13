// View state is independent of the catalogue. The almanac opens over the current map.
window.initSkyModes = ({stars,byId,walk,shortest,tr,select,reset,redraw,selected})=>{
  const choose=document.getElementById('modePick'), box=document.querySelector('.observatory');
  const years=stars.flatMap(t=>t.referenceYear?[t.referenceYear]:[]);
  const min=Math.min(...years), max=Math.max(...years);
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let mode='atlas', root=stars.find(t=>t.depends.some(id=>byId.get(id)?.depends.length))||stars[0];
  let depth=1, year=max, filter='all', route=[], timer, visible=new Set(), arcs=[], total=0;
  const pause=()=>{clearInterval(timer);timer=null;};
  function graph(){
    const levels=walk(root.id,'prior');
    arcs=[];total=0;visible.clear();
    for(const [id,node] of levels){
      total=Math.max(total,node.depth);
      if(node.depth>depth)continue;
      const child=byId.get(id);
      visible.add(child);
      if(node.depth<depth)for(const parent of child.depends){
        if(byId.has(parent))arcs.push([byId.get(parent),child]);
      }
    }
  }
  const categories=()=>[
    ['all',tr('全部','All')],
    ['with-proof',tr('全部有证明的条目（含部分）','All with proofs incl. partial')],
    ...Object.keys(Atlas.statuses).filter(key=>key!=='disputed'||stars.some(t=>t.status===key))
      .map(key=>[key,Atlas.statusLabel(key,tr)]),
    ['wrapper',tr('本库封装','Local wrappers')],
    ['modified',tr('含移植修改','Modified sources')],
    ['external',tr('含外部链接来源','Link-only sources')]
  ];
  function matches(t,k){
    if(k==='all')return true;
    if(k==='with-proof')return Atlas.covered(t.status)||t.status==='imported-partial'||Atlas.hasProof(t);
    return t.status===k||t.contribution===k||t.sources.some(s=>s.state===k);
  }
  function updateYear(){
    visible=new Set(stars.filter(t=>t.referenceYear&&t.referenceYear<=year));
    box.querySelector('output').textContent=year+'　·　'+visible.size+' / '+stars.length;
    box.querySelector('input').value=year;
    redraw();
  }
  function list(){
    const nav=document.createElement('div');nav.className='steps';
    for(const t of visible){
      const button=document.createElement('button');button.textContent=mode==='route'?t.id+' · '+t.name:t.id;button.title=t.name;
      button.setAttribute('aria-label',t.id+' '+t.name);
      button.onclick=()=>select(t);nav.append(button);
    }
    box.append(nav);
  }
  let projection;
  function render(){
    pause();
    const names={atlas:tr('星图','Atlas'),genesis:tr('溯源','Genesis'),chronos:tr('文献年代','Chronos'),almanac:tr('星河年鉴','The Celestial Almanac'),veritas:tr('证明','Veritas')};
    if(mode==='projection')names.projection=tr('星图投影','Projection');
    if(mode==='route')names.route=tr('航线','Route');
    choose.replaceChildren(...Object.entries(names).map(([id,label])=>new Option(label,id,false,id===mode)));
    choose.setAttribute('aria-label',tr('观察模式','Observation mode'));
    document.body.classList.toggle('observing',mode!=='atlas');
    box.hidden=mode==='atlas';
    arcs=[];visible.clear();redraw();
    if(box.hidden)return;
    box.innerHTML='<button data-exit aria-label="'+tr('返回星图','Return to atlas')+'">×</button><h2>'+names[mode]+'</h2>';
    box.querySelector('[data-exit]').onclick=()=>change('atlas');
    const add=html=>box.insertAdjacentHTML('beforeend',html);
    if(mode==='chronos'){
      add('<small>'+tr('取每条理论所引文献中最早的出版年，不能据此判断首创时间。','Earliest cited publication per entry. Dates do not establish priority.')+'</small>');
      if(!years.length){add(tr('暂无文献年份','No dated references'));return;}
      add('<output></output><input type="range" min="'+min+'" max="'+max+'" aria-label="'+tr('文献年','Publication year')+'"><small>'+min+' — '+max+' · '+(stars.length-years.length)+tr(' 条无文献年',' undated')+'</small>');
      const slider=box.querySelector('input');
      if(!reduced.matches)add('<button data-play>'+tr('▷ 播放','▷ Play')+'</button>');
      const play=box.querySelector('[data-play]');
      const stop=()=>{pause();if(play)play.textContent=tr('▷ 播放','▷ Play');};
      slider.oninput=()=>{stop();year=Number(slider.value);updateYear();};
      if(play)play.onclick=()=>{
        if(timer){stop();return;}
        if(year>=max)year=min;
        updateYear();play.textContent=tr('Ⅱ 暂停','Ⅱ Pause');
        timer=setInterval(()=>{year=Math.min(year+1,max);updateYear();if(year===max)stop();},150);
      };
      updateYear();
    } else if(mode==='genesis'){
      graph();
      add('<small>'+tr('沿目录中的前置关系逐层回溯。箭头指向后续理论。','Trace catalogued prerequisites. Arrows point to later results.')+'</small><select></select>');
      const menu=box.querySelector('select');menu.setAttribute('aria-label',tr('起点','Starting theory'));
      menu.replaceChildren(...stars.map(t=>new Option(t.id+' · '+t.name,t.id,false,root===t)));
      menu.onchange=()=>{root=byId.get(menu.value);depth=1;render();box.querySelector('select').focus();};
      add('<output>'+tr('层数 ','Depth ')+Math.min(depth,total)+' / '+total+'　·　'+visible.size+tr(' 颗星',' stars')+'</output>');
      for(const [n,label] of [[-1,tr('－ 收回','− Less')],[1,tr('＋ 上溯','+ More')]]){
        const b=document.createElement('button');b.textContent=label;b.disabled=n<0?depth<=1:depth>=total;
        b.onclick=()=>{depth+=n;render();};box.append(b);
      }
      if(!total)add('<small>'+tr('未记录前置理论。','No prerequisites recorded.')+'</small>');
      list();
    } else if(mode==='veritas'){
      add('<small>'+tr('按形式化状态、贡献或来源筛选。选中星点可核对上游。','Filter by status, contribution or source. Open a star to inspect its provenance.')+'</small><select></select>');
      const menu=box.querySelector('select');menu.setAttribute('aria-label',tr('证明筛选','Proof filter'));
      menu.replaceChildren(...categories().map(([id,label])=>new Option(label+' · '+stars.filter(t=>matches(t,id)).length,id,false,id===filter)));
      const applyFilter=value=>{filter=value;render();box.querySelector('select').focus();};
      menu.onchange=()=>applyFilter(menu.value);
      if(filter!=='all'){
        add('<button data-clear-filter>'+tr('查看全部','Show all')+'</button>');
        box.querySelector('[data-clear-filter]').onclick=()=>applyFilter('all');
      }
      visible=new Set(stars.filter(t=>matches(t,filter)));list();
    } else if(mode==='projection'){
      visible=new Set(projection.stars);
      const name=document.createElement('small');
      name.textContent=projection.title+' · '+visible.size;
      box.append(name);
      list();
    } else {
      visible=new Set(route);arcs=route.slice(1).map((t,i)=>[route[i],t]);
      add('<small>'+tr('按寻径次序连接，沿途可双向经过目录关系。','Follows the route in either direction across catalogue links.')+'</small>');list();
    }
  }
  function change(next){
    if(next==='genesis'){root=selected()||root;depth=1;}
    mode=next;reset();render();
  }
  choose.onchange=()=>{
    if(choose.value!=='almanac')return change(choose.value);
    choose.value=mode;
    pause();
    openAlmanac(stars,byId,selected(),tr,select);
  };
  reduced.addEventListener('change',render);
  document.addEventListener('visibilitychange',()=>{if(document.hidden&&timer)render();});
  const active=()=>mode!=='atlas'&&!selected()&&!document.body.classList.contains('quiet');
  return {
    refresh:render,reset(){mode='atlas';render();},pause(){if(timer)render();},
    project(title,ids,weights){
      projection={title,weights,stars:ids.map(id=>byId.get(id)).filter(Boolean)};
      if(projection.stars.length)change('projection');
    },
    showPath(from,to){
      const ids=shortest(from,to);
      if(!ids)return false;
      route=ids.map(id=>byId.get(id));
      change('route');
      box.querySelector('.steps button')?.focus();
      return true;
    },
    weight(t){return mode==='projection'&&active()?projection.weights?.get(t.id)||0:0;},
    alpha(t){return !active()||visible.has(t)?1:.08;},
    draw(ctx,px,py,time,k){
      if(!active()||(mode==='veritas'&&filter==='all'))return;
      ctx.strokeStyle=mode==='genesis'?Atlas.edgeColors.prior:Atlas.edgeColors.next;ctx.lineWidth=1.4;
      for(const [a,b] of arcs){
        const x=px(a),y=py(a),dx=px(b)-x,dy=py(b)-y,len=Math.hypot(dx,dy);
        ctx.save();ctx.translate(x,y);ctx.rotate(Math.atan2(dy,dx));
        ctx.setLineDash([6,4]);ctx.lineDashOffset=-time*10;
        ctx.beginPath();ctx.moveTo(0,0);ctx.lineTo(len,0);ctx.stroke();
        if(mode==='genesis'&&len>24){
          ctx.setLineDash([]);Atlas.chevron(ctx,len/2,0);
        }
        ctx.restore();
      }
      for(const t of visible){
        if(mode==='chronos'&&t.referenceYear!==year)continue;
        const weight=mode==='projection' ? projection.weights?.get(t.id) : undefined;
        const r=weight!==undefined?4+weight*8:mode==='genesis'&&t===root?11:visible.size>40?4:7;
        ctx.strokeStyle=mode==='genesis'&&t!==root?Atlas.edgeColors.prior:Atlas.edgeColors.next;
        ctx.beginPath();ctx.arc(px(t),py(t),r,0,2*Math.PI);ctx.stroke();
      }
    }
  };
};
