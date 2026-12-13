// A quiet entrance to the existing reading and personal-collection tools.
window.DeskScene = (() => {
  'use strict';
  // Hit areas in the painting’s 1000 × 500 coordinate system. The index
  // duplicates these targets at full touch size and supports keyboard access.
  const objects=[
    ['sky','望远镜 · 返回星盘','Telescope · Return to chart',308,120,'M160 163L403 59L430 99L326 139L366 280H220L266 168L175 192Z'],
    ['almanac','地球仪 · 星河年鉴','Globe · Almanac',626,140,'M502 172Q518 30 646 22Q748 48 748 178L716 297H532Z'],
    ['recent','手稿 · 阅读足迹','Manuscript · Recent reading',319,380,'M125 470L178 297L316 282L471 298L534 467Z'],
    ['notes','羽笔 · 研究手记','Quill · Research journal',791,233,'M704 380V315L742 305Q755 199 877 141L879 168L766 309L770 380Z'],
    ['shelves','书架 · 藏书阁','Shelves · Bibliotheca',903,83,'M800 0H1000V279H944V189H878L800 160Z'],
    ['music','唱片 · 夜曲','Record · Nocturne',886,400,'M764 410C749 329 988 325 1000 388V434C965 492 780 490 764 410Z'],
    ['lab','天平 · 实验室','Scales · Lab',84,180,'M5 251L31 136L83 93L136 137L160 250L117 263V310H45V268Z'],
    ['errata','蜡封 · 致编者','Seal · Corrections',88,386,'M4 361L132 339L158 403L19 431Z'],
    ['letters','信笺 · 来信','Letter · Epistles',611,388,'M512 333L655 327L742 442L558 464Z'],
    ['sands','沙漏 · 按年播放','Hourglass · Play by year',903,247,'M865 187H944V310H865Z']
  ];
  function render(root, {api, star, open, select, tr}) {
    const esc = value => Atlas.escape(String(value ?? ''));
    const excerpt=note=>note?.text ? note.text.slice(0,220)+(note.text.length>220?'…':'') : tr('这一页等待你的思索。','This page awaits your thoughts.');
    const kind=note=>note?.type || (note?.question ? tr('存疑待查','Open question') : '');
    const {recent:trail,note,disconnect}=Library.journalView(star?.id,current=>{
      if (!star) return;
      root.querySelector('.ds-note').textContent=excerpt(current);
      const meta=root.querySelector('.ds-note-kind');
      meta.textContent=kind(current);
      meta.hidden=!meta.textContent;
    });
    const saved = star && api.voyage?.isFavorite(star);
    root.innerHTML = `<section class="ds-scene" aria-label="${esc(tr('私人书房','The Study'))}">
      <div class="ds-room" role="group" aria-label="${esc(tr('书房中的物件','Objects in the study'))}">
        <img src="assets/observatory.webp" alt="${esc(tr('灯光下的观象室，桌上摆着书、信笺和天文仪器。','A lamplit observatory with books, letters and astronomical instruments on the desk.'))}">
        <span class="ds-glow" aria-hidden="true"></span>
        <svg class="ds-hit-map" viewBox="0 0 1000 500" aria-hidden="true">
          ${objects.map(([key,,,,,path])=>`<path data-desk-object="${key}" d="${path}"/>`).join('')}
        </svg>
        ${objects.map(([key,zh,en,x,y],i)=>`<button class="ds-pin" style="--x:${x/10}%;--y:${y/5}%" data-tool="${key}" aria-label="${esc(tr(zh,en))}"><span aria-hidden="true">${i+1}</span></button>`).join('')}
      </div>
      <div class="ds-layout"><div class="ds-object-list"><div class="ds-section-title"><span>✦</span> ${tr('案头物件','On the desk')} <span>✦</span></div>
        ${objects.map(([key,zh,en],i)=>`<button class="ds-object" data-tool="${key}"><span class="ds-number">${i+1}</span><span>${tr(zh,en)}</span></button>`).join('')}
      </div><aside class="ds-paper"><span class="ds-eyebrow">OBSERVATIONES</span><h3>${tr('摊开的手稿','An open page')}</h3>
        ${star ? `<p class="ds-subject">${esc(star.id)} <span>·</span> ${esc(star.name)}</p>
          <p class="ds-note">${esc(excerpt(note))}</p>
          <small class="ds-note-kind" ${kind(note)?'':'hidden'}>${esc(kind(note))}</small>
          <p class="ds-saved">${saved ? '★ '+tr('已收藏','Saved to favorites') : '☆ '+tr('尚未收藏','Not yet saved')}</p>
          ` : `<p class="ds-note">${tr('选中一颗星，便可在此回看它的手记与收藏状态。','Select a star to see its notes and favorite status here.')}</p>`}
        <p class="ds-discovery-note">${tr('即使全世界都已经知道了答案，亲自发现它的快乐，依然无人能够替你给予。','There is a pleasure in finding something out that no one can give you, even when everyone else already knows it.')}</p>
        <button class="ds-paper-link" data-tool="notes">${tr('打开研究手记','Open research journal')} ↗</button>
        <button class="ds-paper-link" data-tool="routes">${tr('私人星图 · 编排与分享航线','My atlas · Curate and share routes')} ↗</button>
        <div class="ds-trail"><h4>${tr('最近翻阅','Recently visited')}</h4>
          ${trail.length ? trail.map(id=>`<button data-star="${esc(id)}">${esc(id)} <span>${esc(api.byId.get(id).name)}</span> ↗</button>`).join('') : `<p>${tr('阅读足迹将留在这里。','Your reading trail will appear here.')}</p>`}</div>
      </aside></div>
      <p class="ds-foot">✧　${tr('手记、收藏与足迹保存在此浏览器中。','Notes, favorites and reading history are kept in this browser.')}　✧</p>
    </section>`;
    const pins=root.querySelectorAll('.ds-pin');
    const shapes=root.querySelectorAll('[data-desk-object]');
    // The painted shape and its numbered button have one meaning, including on touch.
    objects.forEach(([key,zh,en],i)=>{
      const label=tr(zh,en);
      const shape=shapes[i];
      shape.setAttribute('aria-label',label);
      shape.onpointerenter=()=>pins[i].classList.add('ds-lit');
      shape.onpointerleave=()=>pins[i].classList.remove('ds-lit');
      AtlasGuide.tag(shape,key==='almanac'?'annals':key==='shelves'?'stacks':key);
    });
    const click = event => {
      const button = event.target.closest('button,[data-desk-object]');
      if (!button || !root.contains(button)) return;
      const key=button.dataset.tool||button.dataset.deskObject;
      if (key) open(key,star);
      else if (button.dataset.star) {
        const selected = api.byId.get(button.dataset.star);
        if (selected) select(selected);
      }
    };
    root.addEventListener('click', click);
    return () => {disconnect();root.removeEventListener('click',click);};
  }
  return {render};
})();
