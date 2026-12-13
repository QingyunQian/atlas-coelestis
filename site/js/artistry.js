// Two instruments for the reading desk. Neither affects scientific coordinates.
window.Artistry = (() => {
  'use strict';
  const day=86400000, period=29.53059, epoch=Date.UTC(2000,0,6,18,14);
  const rad=Math.PI/180;
  const phases=[['朔','New moon'],['蛾眉月','Waxing crescent'],['上弦','First quarter'],['盈凸月','Waxing gibbous'],
    ['望','Full moon'],['亏凸月','Waning gibbous'],['下弦','Last quarter'],['残月','Waning crescent']];
  const today=()=>{const d=new Date();return `${d.getFullYear()}-${String(d.getMonth()+1).padStart(2,'0')}-${String(d.getDate()).padStart(2,'0')}`;};  // local date, not UTC
  let tr,desk,entry,date,yaw=32,pitch=20;

  // Mean lunation from NASA's phase tables. The selected calendar day is sampled at noon UTC.
  // https://eclipse.gsfc.nasa.gov/phase/phases1901.html
  // https://eclipse.gsfc.nasa.gov/SEhelp/moonorbit.html
  function phase(iso){
    const cycles=(Date.parse(iso+'T12:00:00Z')-epoch)/day/period;
    const p=cycles-Math.floor(cycles);
    return {p,light:(1-Math.cos(2*Math.PI*p))/2,name:tr(...phases[Math.round(8*p)%8])};
  }

  function moon(p,mini=false){
    const id=mini?'luna-small':'luna-large',c=Math.cos(2*Math.PI*p);
    // The illuminated limb is a semicircle. Its terminator is a projected half ellipse.
    return `<svg viewBox="-60 -60 120 120" aria-hidden="true">
      <defs><radialGradient id="${id}" cx="35%" cy="35%" r="68%">
      <stop stop-color="#fff6d5"/><stop offset=".75" stop-color="#eacc8c"/><stop offset="1" stop-color="#ab7b42"/></radialGradient></defs>
      <circle r="56" fill="#0e2034" stroke="currentColor" stroke-width=".9"/>
      <circle r="51" stroke="#c79859" stroke-width="1.8" stroke-dasharray="1 4.34" fill="none"/>
      <circle r="45" fill="#1a3047" stroke="#99805e" stroke-width=".75"/>
      <path fill="url(#${id})" transform="scale(${p<.5?1:-1} 1)" d="M0 -45A45 45 0 0 1 0 45A${45*Math.abs(c)} 45 0 0 ${c<0?1:0} 0 -45"/>
      <g fill="#674625" opacity=".17"><path d="M-28-15q5-20 23-12t3 14q-12 8-6 19t-12 3zM6-9q18-16 20-3t-6 11q-10 2-14-8z"/>
      <circle cx="12" cy="5" r="7"/><circle cx="-8" cy="29" r="5"/><circle cx="30" cy="-20" r="3"/></g>
    </svg>`;
  }

  const num=x=>x.toFixed(2);
  function dial(){
    let marks='',numerals='';
    for(let a=0;a<360;a+=2){
      const x=Math.sin(a*rad),y=-Math.cos(a*rad),r=a%30===0?159:a%10===0?164:168;
      marks+='M'+num(x*r)+' '+num(y*r)+'L'+num(x*172)+' '+num(y*172);
      if(a%30===0)numerals+=`<text x="${num(x*150)}" y="${num(y*150+3)}">${a}°</text>`;
    }
    return `<svg class="armillary" viewBox="-210 -200 420 452" aria-hidden="true">
      <defs>
        <linearGradient id="arm-brass" gradientUnits="userSpaceOnUse" x1="-100" x2="130" y1="-150" y2="150">
          <stop stop-color="#916332"/><stop offset=".18" stop-color="#ffe6a4"/><stop offset=".36" stop-color="#af7b40"/><stop offset=".61" stop-color="#ffe0a1"/><stop offset=".83" stop-color="#986533"/><stop offset="1" stop-color="#e4be77"/>
        </linearGradient>
        <linearGradient id="arm-foot">
          <stop stop-color="#644121"/><stop offset=".22" stop-color="#b88649"/><stop offset=".32" stop-color="#f7df9b"/><stop offset=".69" stop-color="#68431e"/><stop offset="1" stop-color="#d3a259"/>
        </linearGradient>
        <radialGradient id="arm-globe" cx=".28" cy=".25" r=".78">
          <stop stop-color="#b1d2be"/><stop offset=".38" stop-color="#517f7a"/><stop offset=".91" stop-color="#183442"/><stop offset="1" stop-color="#0d1823"/>
        </radialGradient>
      </defs>
      <g fill="url(#arm-foot)" stroke="#f1cf88" stroke-width=".65">
        <path d="M-12 175Q-6 184-15 193Q-24 202-14 209L-10 219Q-17 223-47 228L-63 239Q0 248 63 239L47 228Q17 223 10 219L14 209Q24 202 15 193Q6 184 12 175Z"/>
        <ellipse rx="47" ry="5" cy="230"/><ellipse rx="17" ry="2.6" cy="209"/><ellipse rx="18" ry="3" cy="194"/>
        <path d="M-59 236Q0 244 59 236M-13 217Q0 220 13 217M-15 200Q0 205 15 200" fill="none"/>
      </g>
      <g fill="none" stroke="url(#arm-brass)"><circle r="180" stroke-width="4"/><circle r="175"/><circle r="141"/><circle r="137" stroke-dasharray="1 4"/><path d="${marks}" stroke-width="1.2"/></g>
      <g text-anchor="middle" fill="#f1d494" font-family="Georgia,serif" font-size="10">${numerals}</g>
      <g data-rings></g>
      <g fill="url(#arm-foot)" stroke="#ffdfa1" stroke-width=".7"><circle r="5" cx="-180"/><circle r="5" cx="180"/><circle r="5" cy="-180"/></g>
    </svg>`;
  }

  // Project 3D hoops orthographically. Split on the screen plane to keep the far
  // semicircles behind the central sphere as the observer moves around it.
  function orient(){
    const a=yaw*rad,b=pitch*rad;
    const project=([x,y,z])=>{
      const u=x*Math.cos(a)+z*Math.sin(a),w=z*Math.cos(a)-x*Math.sin(a);
      return [u,y*Math.cos(b)-w*Math.sin(b),y*Math.sin(b)+w*Math.cos(b)];
    };
    let back='',front='';
    function hoop(u,v,r,width,ticks=false){
      const A=project(u), B=project(v);
      const start=Math.atan2(-A[2],B[2]);
      const point=(t,s)=>[0,1].map(i=>num(s*(A[i]*Math.cos(t)+B[i]*Math.sin(t)))).join(' ');
      for(const near of [false,true]){
        const t0=start+(near?0:Math.PI);
        const d='M'+Array.from({length:91},(_,i)=>point(t0+i*2*rad,r)).join('L');
        let part=`<path d="${d}" stroke="#3d301e" stroke-width="${width+1.4}"/><path d="${d}" stroke="url(#arm-brass)" stroke-width="${width}"/>`;
        if(ticks){
          let graduations='';
          for(let i=0;i<360;i+=5){
            if((Math.sin(i*rad-start)>=0)!==near)continue;
            graduations+='M'+point(i*rad,r-4)+'L'+point(i*rad,r+(i%15?0:4));
          }
          part+=`<path d="${graduations}" stroke="#472e11" stroke-width="1.15"/>`;
        }
        if(near)front+=part;else back+=part;
      }
    }
    const [x,y]=project([0,142,0]);
    back+=`<path stroke="#ae8047" stroke-width="3" d="M${x} ${y}L${-x} ${-y}"/>`;
    for(let i=0;i<3;i++)hoop([Math.cos(i*60*rad),0,Math.sin(i*60*rad)],[0,1,0],124,2.4);
    hoop([1,0,0],[0,0,1],125,4);
    hoop([Math.cos(23.44*rad),-Math.sin(23.44*rad),0],[0,0,1],129,10,true);
    desk.querySelector('[data-rings]').innerHTML=`<g fill="none"><g opacity=".62">${back}</g>
      <g stroke="#e3c381" stroke-width=".8"><circle r="39" fill="url(#arm-globe)"/>
      <g opacity=".72"><ellipse rx="19" ry="39"/><ellipse rx="39" ry="10"/><ellipse rx="32" ry="7" cy="-19"/><path d="M0 -39V39M-32 21Q0 33 32 21"/></g></g>
      ${front}<g fill="url(#arm-foot)" stroke="#f9de9f"><circle cx="${x}" cy="${y}" r="4"/><circle cx="${-x}" cy="${-y}" r="4"/></g></g>`;
    for(const [axis,value] of [['yaw',yaw],['pitch',pitch]]){
      desk.querySelector('[data-'+axis+']').value=value;
      desk.querySelector('[data-'+axis+'-value]').textContent=value+'°';
    }
  }

  function updateMoon(){
    const {p,light,name}=phase(date);
    desk.querySelector('time').textContent=name;
    desk.querySelector('output').textContent=tr('月龄 ','Age ')+(p*period).toFixed(1)+tr(' 天',' days')+' · '+Math.round(light*100)+tr('% 照明','% lit');
    desk.querySelector('.orbis-luna').innerHTML=moon(p);
    desk.querySelector('[type=date]').value=date;
  }
  function clock(){
    const {p,name}=phase(today());
    entry.innerHTML=moon(p,true);
    entry.title=tr('天文仪器 · 今日约为','Instruments · Today, approximately ')+name;
    entry.setAttribute('aria-label',entry.title);
  }
  const palettes={nocturne:['夜曲','Nocturne'],aurora:['晨曦','Aurora'],vesper:['暮色','Vesper'],charta:['古图','Charta']};
  function palette(key){
    const name=key==='ivory'?'charta':Object.hasOwn(palettes,key)?key:'nocturne';
    document.body.dataset.palette=name;
    document.body.classList.toggle('ivory-map',name==='aurora'||name==='charta');
  }
  function roman(n){
    let label='';
    for(const [value,glyph] of [[1000,'M'],[900,'CM'],[500,'D'],[400,'CD'],[100,'C'],[90,'XC'],[50,'L'],[40,'XL'],[10,'X'],[9,'IX'],[5,'V'],[4,'IV'],[1,'I']]){
      while(n>=value){label+=glyph;n-=value;}
    }
    return label;
  }

  // The tour shares the chart's clock, rotation, pause switch and Escape handler.
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let sky,course,tour;
  function frame(p){
    const {route,index,from}=tour,d=route[index];
    const k=Math.min(1.3,.29*Math.min(innerWidth,innerHeight)/d.rc);
    const ease=p*p*(3-2*p);
    sky.view.k=from.k*Math.pow(k/from.k,ease);
    const pan=Math.abs(k-from.k)<.0001?ease:(1-from.k/sky.view.k)/(1-from.k/k);
    sky.view.x=from.x+(sky.rotX(d.cx,d.cy)-from.x)*pan;
    sky.view.y=from.y+(sky.rotY(d.cx,d.cy)-from.y)*pan;
  }
  function leg(delta){
    const {route,index}=tour;
    tour.index=(index+delta+route.length)%route.length;
    tour.last=null;
    tour.age=0;
    tour.from={...sky.view};
    const d=route[tour.index];
    course.querySelector('small').textContent=tr('星夜漫游','Guided drift')+'  ·  '+roman(tour.index+1)+' / '+roman(route.length);
    course.querySelector('strong').textContent=d[sky.lang()];
    if(sky.paused()||reduced.matches){frame(1);tour.stop={...sky.view};tour.age=7000;}
    sky.redraw();
  }
  function roving(now){
    if(!tour||sky.paused()||reduced.matches||document.hidden)return;
    tour.age+=Math.min(100,now-(tour.last??now));
    tour.last=now;
    if(tour.age>=16000)leg(1);
    frame(Math.min(1,tour.age/7000));
  }
  function syncPause(){
    if(!tour)return;
    const button=document.getElementById('drift');
    button.title=sky.paused()?tr('继续漫游','Resume tour'):tr('暂停漫游','Pause tour');
    button.setAttribute('aria-label',button.title);
    tour.last=null;
    if(sky.paused())tour.stop={...sky.view};
    else if(tour.stop&&['k','x','y'].some(key=>tour.stop[key]!==sky.view[key]))leg(0);
  }
  function pause(){
    if(tour&&!sky.paused()){
      sky.drift(true);
      sky.renderDrift();
      syncPause();
    }
  }
  function roam(){
    if(tour)return;
    const remaining=sky.dirs.filter(d=>d.stars.length);
    if(!remaining.length)return;
    const first=AtlasSelection.pick('roam')?.dir;
    // Visit nearby fields first. This is a camera itinerary, not a proof path.
    const route=[];
    let i=Math.max(0,remaining.findIndex(d=>d.n===first));
    while(remaining.length){
      const [d]=remaining.splice(i,1);
      route.push(d);
      const distance=v=>Math.hypot(v.cx-d.cx,v.cy-d.cy);
      remaining.sort((a,b)=>distance(a)-distance(b));
      i=0;
    }
    tour={route,index:0,paused:sky.paused()};
    sky.quiet(true);
    sky.drift(reduced.matches);
    sky.renderDrift();
    course.hidden=false;
    const exit=document.getElementById('veil');
    exit.title=tr('退出漫游','Exit tour');
    exit.setAttribute('aria-label',exit.title);
    leg(0);
    syncPause();
    exit.focus({preventScroll:true});
  }
  function initTour(api){
    sky=api;
    course=document.createElement('nav');
    course.className='roam-course';
    course.hidden=true;
    course.innerHTML='<button>‹</button><div><small></small><strong></strong></div><button>›</button>';
    document.body.append(course);
    function labels(){
      course.setAttribute('aria-label',tr('星夜漫游','Guided drift'));
      course.firstChild.setAttribute('aria-label',tr('上一片星区','Previous constellation'));
      course.lastChild.setAttribute('aria-label',tr('下一片星区','Next constellation'));
    }
    labels();
    new MutationObserver(()=>{labels();clock();}).observe(document.documentElement,{attributes:true,attributeFilter:['lang']});
    course.firstChild.onclick=()=>leg(-1);
    course.lastChild.onclick=()=>leg(1);
    document.getElementById('drift').addEventListener('click',syncPause);
    for(const event of ['pointerdown','wheel'])document.getElementById('sky').addEventListener(event,pause,{capture:true,passive:true});
    reduced.addEventListener('change',pause);
    document.addEventListener('visibilitychange',()=>{if(document.hidden)pause();});

    new MutationObserver(()=>{
      if(!tour||document.body.classList.contains('quiet'))return;
      course.hidden=true;
      sky.drift(tour.paused);
      sky.renderDrift();
      tour=null;
    }).observe(document.body,{attributes:true,attributeFilter:['class']});
  }
  function init(api){
    tr=api.tr;
    desk=document.createElement('dialog');
    desk.className='orbis';
    desk.setAttribute('aria-labelledby','orbis-title');
    document.body.append(desk);
    entry=document.createElement('button');
    entry.className='orbis-small';
    entry.setAttribute('aria-haspopup','dialog');
    document.querySelector('.masthead').append(entry);
    entry.onclick=open;
    try{palette(localStorage.getItem('atlas-map-theme'));}catch{palette('nocturne');}
    initTour(api);
    document.addEventListener('visibilitychange',()=>{if(!document.hidden) clock();});
    clock();
  }
  function open(){
    clock();
    date=today();
    desk.innerHTML=`<header><small>✦　INSTRUMENTA　✦</small><h2 id="orbis-title">${tr('天文仪器','Celestial instruments')}</h2>
      <button data-close aria-label="${tr('关闭','Close')}" autofocus>×</button></header>
      <div class="orbis-fold"><section class="orbis-sphere">
        ${dial()}
        <p>${tr('拖动黄铜环，或用滑杆改变观察方位。','Drag the brass rings or move the sliders to turn the sphere.')}</p>
        <label>${tr('方位','Azimuth')}<input type="range" data-yaw min="0" max="360"><b data-yaw-value></b></label>
        <label>${tr('仰角','Elevation')}<input type="range" data-pitch min="-85" max="85"><b data-pitch-value></b></label>
        <button data-home>${tr('恢复初始角度','Reset orientation')}</button></section>
      <section class="orbis-page"><h3>${tr('月相历','Lunar calendar')}</h3>
        <div class="orbis-luna"></div><time></time><output aria-live="polite"></output>
        <div class="orbis-date"><button data-shift="-1" aria-label="${tr('前一日','Previous day')}">‹</button>
        <input aria-label="${tr('观测日期','Observation date')}" type="date" min="0001-01-01" max="9999-12-31">
        <button data-shift="1" aria-label="${tr('后一日','Next day')}">›</button></div>
        <button data-today>${tr('回到今天','Today')}</button>
        <p>${tr('按平均朔望月推算所选日世界时正午的月相。仅作示意，右侧先亮。','Mean lunation estimate at noon UTC. Schematic, with waxing light on the right.')}</p>
        <h3>${tr('星图设色','Map palette')}</h3>
        <div class="orbis-swatches">${Object.entries(palettes).map(([key,label])=>
          `<button data-theme="${key}"><i aria-hidden="true">✦</i>${tr(...label)}</button>`).join('')}</div>
      </section></div>`;
    const sync=()=>desk.querySelectorAll('[data-theme]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.theme===document.body.dataset.palette)));
    desk.onclick=e=>{
      const button=e.target.closest('button');
      if(!button)return;
      const d=button.dataset;
      if('close' in d)desk.close();
      if('home' in d){yaw=32;pitch=20;orient();}
      if('today' in d){date=today();updateMoon();}
      if(d.shift){
        const next=Date.parse(date+'T12:00:00Z')+Number(d.shift)*day;
        const iso=new Date(next).toISOString().split('T')[0];
        if(iso>='0001-01-01' && iso<='9999-12-31' && iso.length===10){date=iso;updateMoon();}
      }
      if(d.theme){
        palette(d.theme);
        try{localStorage.setItem('atlas-map-theme',d.theme);}catch{}
        sync();
      }
    };
    desk.querySelector('[type=date]').onchange=e=>{
      if(e.target.validity.valid && e.target.value)date=e.target.value;
      updateMoon();
    };
    desk.querySelector('[data-yaw]').oninput=e=>{yaw=+e.target.value;orient();};
    desk.querySelector('[data-pitch]').oninput=e=>{pitch=+e.target.value;orient();};
    const svg=desk.querySelector('svg.armillary');
    let drag;
    svg.onpointerdown=e=>{
      if(!e.isPrimary || e.button!==0)return;
      drag={x:e.clientX,y:e.clientY,yaw,pitch};
      svg.setPointerCapture(e.pointerId);
    };
    svg.onpointermove=e=>{
      if(!drag||!svg.hasPointerCapture(e.pointerId))return;
      const scale=180/svg.clientWidth;
      yaw=(Math.round(drag.yaw+(e.clientX-drag.x)*scale)%360+360)%360;
      pitch=Math.max(-85,Math.min(85,Math.round(drag.pitch+(e.clientY-drag.y)*scale)));
      orient();
    };
    svg.onlostpointercapture=()=>{drag=null;};
    orient(); updateMoon(); sync();
    desk.showModal();
    desk.scrollTop=0;
  }
  return {init,open,roman,roam,roving};
})();
