// A single projection from the distant clouds down to a compiled proof term.
window.SkyFlow = (() => {
  const {escape:esc}=Atlas;
  const smooth=x=>{x=Math.min(1,Math.max(0,x));return x*x*(3-2*x);};
  const mist=k=>1-smooth((k-.08)/.33);
  const clouds=new WeakMap(), etchings=new Map();
  // Paint diffuse filaments once per direction, off the animation path.
  function cloud(ctx,d,x,y,r,angle,amount,rng){
    if(!amount || !d.stars.length)return;
    if(!clouds.has(d)){
      const c=document.createElement('canvas');
      c.width=c.height=128;
      const g=c.getContext('2d'),rand=rng(d.n*707);
      for(let i=0;i<40;i++){
        const t=rand()*2-1, u=64+t*39, v=64+12*Math.sin(t*3)+(rand()-.5)*26;
        const radius=(11+rand()*17)*(1-.48*Math.abs(t));
        const light=g.createRadialGradient(u,v,0,u,v,radius);
        light.addColorStop(0,i%6?'#8eaff42e':'#ffcb8559');
        light.addColorStop(1,'transparent');
        g.fillStyle=light;g.fillRect(u-radius,v-radius,2*radius,2*radius);
      }
      clouds.set(d,c);
    }
    ctx.save();ctx.translate(x,y);ctx.rotate(angle+d.n*2.4);
    ctx.globalAlpha=amount*.84;
    ctx.drawImage(clouds.get(d),-r,-r,2*r,2*r);
    ctx.restore();
  }
  function etch(active,dt,paint){
    if(active&&!etchings.has(active))etchings.set(active,0);
    for(const [dir,previous] of etchings){
      const opacity=dir===active?Math.min(1,previous+dt/.54):Math.max(0,previous-dt/.36);
      if(opacity||dir===active)etchings.set(dir,opacity);
      else etchings.delete(dir);
      if(opacity)paint(dir,smooth(opacity));
    }
  }
  // Offset the camera perpendicular to the journey. Prefer the side with a
  // related star and keep the screen-space curvature bounded for long flights.
  function bend(target,to,near){
    if(!target)return;
    const dx=target.x-target.from.x,dy=target.y-target.from.y;
    const length=Math.hypot(dx,dy);
    if(length<1)return;
    const side=near && (near.x-to.x)*dy-(near.y-to.y)*dx>0?-1:1;
    const scale=side*Math.min(91/length,.18*Math.min(target.k,target.from.k));
    target.sweep={x:-dy*scale,y:dx*scale};
    target.duration=Math.max(1070,target.duration);
  }
  let api, tr, data, loading, failed, star, stack=[], page=0, language, lastDepth;
  const enter=document.createElement('button'),layer=document.createElement('section');
  layer.hidden=enter.hidden=true;  // hidden until init, so exit() before boot is a no-op
  function init(bindings){
    api=bindings;tr=api.tr;
    enter.id='dive-lean';enter.className='btn';
    layer.id='lean-orbit';
    document.body.append(enter,layer);
    enter.onclick=()=>api.dive(star);
    layer.onclick=e=>{
      const b=e.target.closest('button');
      if(!b)return;
      if(b.dataset.exit!==undefined){exit();return;}
      if(b.dataset.next)page+=Number(b.dataset.next);
      else if(b.dataset.back!==undefined)page=stack.pop().page;
      else if(b.dataset.dep){stack.push({id:b.dataset.dep,page});page=0;}
      else if(b.dataset.retry!==undefined){failed=false;request();}
      render();
      layer.querySelector('[data-back],[data-exit]')?.focus({preventScroll:true});
    };
    layer.onchange=e=>{stack=[{id:e.target.value}];page=0;render();};
  }
  function request(){
    if(data||loading||failed)return;
    loading=true;
    api.interiorData().then(result=>{data=result;}).catch(()=>{failed=true;}).finally(()=>{
      loading=false;if(!layer.hidden)render();api.redraw();
    });
  }
  function exit(){
    if(layer.hidden)return false;
    api.frame(star);
    return true;
  }
  function render(){
    const roots=data?.roots[star.id]?.filter(id=>data.nodes[id])||[];
    const back='<button class="btn" data-exit>↙ '+tr('退回星图','Zoom out')+'</button>';
    if(!roots.length){
      layer.innerHTML='<header>'+back+'</header><div class="flow-core">'+(failed?
        '<button class="btn" data-retry>'+tr('载入失败，重试','Load failed. Retry')+'</button>':
        data?tr('暂无引用快照','No exported references'):tr('正在展开证明…','Unfolding the proof…'))+'</div>';
      return;
    }
    if(!stack.length)stack=[{id:roots[0]}];
    const name=stack.at(-1).id,node=data.nodes[name];
    const deps=stack.length<3?node.deps.filter(id=>data.nodes[id]):[];
    const pages=Math.ceil(deps.length/6);
    const slice=deps.slice(6*page,6*page+6);
    const rootSelect=roots.length>1?'<select aria-label="'+tr('起始命题','Root theorem')+'">'+roots.map(id=>
      '<option value="'+esc(id)+'" '+(id===stack[0].id?'selected':'')+'>'+esc(id.split('.').at(-1))+'</option>').join('')+'</select>':'';
    const nav=stack.length>1?'<button class="btn" data-back>← '+tr('上层','Back')+'</button>':'';
    const kind=node.kind==='axiom'?tr('公理','Axiom'):tr('定理','Theorem');
    const pager=pages>1?`<nav><button class="btn" aria-label="${tr('上一页','Previous page')}" data-next="-1" ${page?'':'disabled'}>‹</button> ${page+1} / ${pages} <button class="btn" aria-label="${tr('下一页','Next page')}" data-next="1" ${page+1===pages?'disabled':''}>›</button></nav>`:'';
    let paths='',buttons='';
    slice.forEach((id,i)=>{
      const t=(i+.5)*2*Math.PI/slice.length;
      const x=50+35*Math.sin(t),y=50-37*Math.cos(t);
      paths+=`<path d="M50 50 Q${50+(x-50)*.64-(y-50)*.15} ${50+(y-50)*.64+(x-50)*.15} ${x} ${y}"/>`;
      buttons+=`<button data-dep="${esc(id)}" aria-label="${esc(id)}" title="${esc(id)}" style="left:${x}%;top:${y}%"><span>${esc(id.split('.').at(-1))}</span></button>`;
    });
    layer.innerHTML=`<header>${back}${nav}<strong>${esc(star.id)} · Lean</strong>${rootSelect}</header>
      <div class="flow-dial"><svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true"><ellipse cx="50" cy="50" rx="36" ry="38"/><ellipse cx="50" cy="50" rx="35" ry="37"/><ellipse cx="50" cy="50" rx="15" ry="16"/>${paths}</svg>
      <div class="flow-core">✦<span>${esc(name.split('.').at(-1))}</span></div>${buttons}</div>
      <footer aria-live="polite">${pager}<code>${esc(name)}</code>
      ${kind} · ${tr('引用深度','Depth')} ${stack.length-1}/2 · ${stack.length===3?tr('已至展示边界','Display limit'):deps.length+' '+tr('条直接引用','direct references')}${node.truncated?tr(' · 有省略',' · truncated'):''}</footer>`;
  }
  function update(th,x,y,k,flight){
    if(!api)return;
    if(th!==star){
      star=th;stack=[];page=0;lastDepth=undefined;
    }
    const supported=star && star.mag<2 && (data?data.roots[star.id]:Research.hasFormula(star.id)||Atlas.hasProof(star));
    const depth=supported?smooth((k-5.2)/1.2):0;
    const changed=language!==api.lang();language=api.lang();
    if(changed)enter.textContent='✧ '+tr('深入证明','Zoom into proof');
    const show=supported && !flight && k>=1.25 && k<=3.6 && !depth && x>45 && x<innerWidth-45 && y>0 && y<innerHeight-80;
    enter.hidden=!show;
    if(show)enter.style.transform=`translate(${Math.round(x)}px,${Math.round(y)+45}px) translateX(-50%)`;
    if(depth<.03){
      if(!layer.hidden){layer.hidden=true;document.body.classList.remove('lean-depth');}
      lastDepth=0;return;
    }
    request();
    if(layer.hidden||changed||lastDepth===undefined)render();
    layer.hidden=false;
    if(depth!==lastDepth){
      layer.style.opacity=Math.min(1,depth*1.7);
      layer.style.setProperty('--focus',.32+.68*depth);
      layer.style.setProperty('--dx',((x-innerWidth/2)*(1-depth))+'px');
      layer.style.setProperty('--dy',((y-innerHeight*.48)*(1-depth))+'px');
      document.body.classList.toggle('lean-depth',depth>.18);
      lastDepth=depth;
    }
  }
  return {init,mist,cloud,etch,bend,update,exit,active:()=>!layer.hidden};
})();
