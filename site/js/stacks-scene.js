// Four rooms of the Bibliotheca, with the current atlas entry at the reading desk.
window.StacksScene = (() => {
  "use strict";

  const rooms = [
    {
      key: "archives",
      name: ["文献档案室", "Archives"],
      description: ["查阅理论所引的原始文献，沿书架浏览收录的 Lean 库。", "Find the works cited by the catalogue and explore the Lean libraries on its shelves."],
      keys: ["papers", "shelves"]
    },
    {
      key: "proof",
      name: ["Lean 证明室", "Lean proof room"],
      description: ["对照公式、形式化声明与证明步骤，沿引用追溯数学基石。", "Read a formula against its formal declaration, then follow the proof steps or trace a cited lemma."],
      keys: ["formula", "interior", "foundations", "anatomia", "variants"]
    },
    {
      key: "experiments",
      name: ["实验室", "Experiments"],
      description: ["改变参数或假设，观察模型的结论如何随之改变。", "Vary a parameter or an assumption and see how the model responds."],
      keys: ["lab", "hypotheses", "limitsLab", "symbols"]
    },
    {
      key: "ground",
      name: ["开放疆界", "Open ground"],
      description: ["查看尚待形式化的理论及其前置条件。", "Find open formalization work and see which prerequisites are already covered."],
      keys: ["frontier", "gaps"]
    }
  ];

  const tools = {
    papers: ["文献星河", "Bibliography", "检索来源、出版年代与 BibTeX。", "Find cited works, publication dates and BibTeX."],
    shelves: ["Lean 藏书", "Lean libraries", "查看各库的许可与理论覆盖。", "Browse libraries, licences and the entries they cover."],
    formula: ["公式与 Lean", "Formula & Lean", "将公式符号与 Lean 声明逐项对照。", "Match mathematical notation to a Lean declaration."],
    interior: ["证明的内部星空", "Within a proof", "沿已编译的证明项追踪引用。", "Trace references in a compiled proof term."],
    foundations: ["数学基石", "Fundamenta", "从引理反查引用它的理论。", "Find theorems that cite a given lemma."],
    anatomia: ["证明解剖", "Anatomia", "逐步查看记录下来的 Lean 目标。", "Step through recorded Lean proof goals."],
    variants: ["证明校勘", "Variorum", "对照收录的不同来源与设定。", "Compare recorded sources and settings side by side."],
    lab: ["数学实验室", "Experimentum", "调节参数，或在「假设的边界」先猜想再查看证据。", "Adjust parameters or record a prediction and inspect the evidence in Quid Si."],
    hypotheses: ["假设图谱", "Hypotheses", "沿假设查找依赖该条件的结论。", "Follow an assumption to the results that depend on it."],
    limitsLab: ["理论极限", "Limiting cases", "比较不同描述在极限处的表现。", "Compare descriptions as a parameter approaches a limit."],
    symbols: ["万象符号志", "Symbols", "追踪同一物理量在不同理论中的用法。", "Follow a physical quantity across different theories."],
    frontier: ["知识疆界", "Terra Incognita", "探索目录里的暗星、证据与前置理论。", "Explore dark stars, their evidence and their catalogue prerequisites."],
    gaps: ["未明之地", "Catalogue gaps", "按前置理论的覆盖程度寻找缺口。", "Explore gaps by how well their prerequisites are covered."]
  };

  function leanLink(star, tr) {
    const sources = star?.sources || [];
    const index = sources.findIndex(source => source.text || source.path);
    if (index !== -1) {
      const source = sources[index];
      const params = new URLSearchParams({ id: star.id, lang: tr("zh", "en") });
      if (index) params.set("source", index);
      const line = source.line ? "#L" + source.line : "";
      return {
        url: "source.html?" + params + line,
        title: tr("阅读 Lean 源码", "Read Lean source"),
        detail: source.path || source.name
      };
    }
    const upstream = sources.find(source => /^https:\/\//.test(source.url));
    return upstream && {
      url: upstream.url,
      title: tr("阅读上游 Lean 源码", "Read upstream Lean source"),
      detail: upstream.name
    };
  }

  const unfinished = star => star.status !== "proved" && star.status !== "imported";

  function renderContext(room, star, api, tr) {
    const esc = Atlas.escape;
    if (!star) return `<p>${tr("在理论检索中选择条目，即可在此查看与之相关的资料。", "Choose an entry in the theory search to see its records here.")}</p>`;

    const sources = star.sources || [];
    const dependencies = (star.depends || []).map(id => api.byId?.get(id)).filter(Boolean);
    const openDependencies = dependencies.filter(unfinished);
    const label = Atlas.statusLabel(star.status, tr);
    let context = "";
    if (room.key === "archives") {
      const author = [star.who, star.year].filter(Boolean).join(" · ");
      context = `${author ? `<p class="stacks-byline">${esc(author)}</p>` : ""}
        <p>${star.ref ? esc(star.ref) : tr("目录尚未登记书目。", "The catalogue has no bibliographic entry for this theory.")}</p>`;
    }
    if (room.key === "proof") {
      context = `<p>${sources.length
        ? tr(`目录列出 ${sources.length} 份 Lean 来源。`, `${sources.length} Lean source ${sources.length === 1 ? "record" : "records"} in the catalogue.`)
        : tr("目录尚未登记 Lean 来源。", "The catalogue has no Lean source for this entry.")}</p>`;
    }
    if (room.key === "experiments") {
      const setting = star.setting ? (api.setting?.(star.setting) || star.setting) : "";
      context = `${setting ? `<p>${tr("理论设定", "Setting")} · ${esc(setting)}</p>` : ""}
        <p>${Experimentum.has(star.id)
          ? tr("此条目已有交互实验。", "An interactive experiment is available for this entry.")
          : tr("可在实验工具中浏览已收录模型。", "Browse the available models in the experiment tools.")}</p>`;
    }
    if (room.key === "ground") {
      context = `<p>${dependencies.length
        ? tr(`${openDependencies.length} / ${dependencies.length} 项直接前置理论尚未完整形式化。`,
             `${openDependencies.length} of ${dependencies.length} direct prerequisites lack complete formalization.`)
        : tr("目录未列出直接前置理论。", "No direct prerequisites are recorded.")}</p>
        ${openDependencies.length ? `<div class="stacks-dependencies">${openDependencies.slice(0, 4).map(entry =>
          `<button type="button" data-stacks-theory="${esc(entry.id)}" title="${esc(entry.name)}">${esc(entry.id)} <span aria-hidden="true">›</span></button>`
        ).join("")}</div>` : ""}`;
    }
    return `<div class="stacks-status"><span>${esc(star.id)}</span><span>${esc(label)}</span></div>
      <h4>${esc(star.name)}</h4>${context}`;
  }

  // Locations in the full, uncropped painting. Follow the gallery from left to right.
  const stops = [
    {room:0, x:12, y:42, width:20, height:58},
    {room:1, x:37, y:63, width:19, height:32},
    {room:3, x:69, y:40, width:15, height:53},
    {room:2, x:89, y:53, width:19, height:50}
  ];
  let resume;
  function render(root, {api,star,open,select,tr}) {
    const esc=Atlas.escape;
    const motion=matchMedia('(prefers-reduced-motion: reduce)');
    const title=spot=>tr(...rooms[spot.room].name);
    const back=tr('回到长廊','Back to gallery');
    root.innerHTML=`<div class="stacks-scene">
      <div class="stacks-gallery" role="group" aria-label="${tr('藏书阁长廊','Library gallery')}">
        <div class="stacks-panorama">
          <img draggable="false" src="assets/bibliotheca-hall.webp" alt="${tr('穹顶下，书梯、手稿、月窗与黄铜浑天仪从左至右排列。','Beneath a painted vault, a ladder, folio, moonlit window and armillary sphere stand from left to right.')}">
          ${stops.map((spot,i)=>`<button class="stacks-object" data-stop="${i}" aria-label="${title(spot)}"
            style="left:${spot.x}%;top:${spot.y}%;width:${spot.width}%;height:${spot.height}%">
            <span aria-hidden="true">✦</span><em>${title(spot)}</em></button>`).join('')}
        </div>
      </div>
      <div class="stacks-walk" role="group" aria-label="${tr('沿廊漫步','Walk the gallery')}">
        <button data-step="-1" aria-label="${tr('向左走','Walk left')}">←</button>
        ${stops.map((spot,i)=>`<button data-stacks-room="${spot.room}" aria-controls="stacks-leaf" aria-expanded="false"><i>${['Ⅰ','Ⅱ','Ⅲ','Ⅳ'][i]}</i>${title(spot)}</button>`).join('')}
        <button data-step="1" aria-label="${tr('向右走','Walk right')}">→</button>
      </div>
      <div class="stacks-page" id="stacks-leaf" hidden role="region" aria-labelledby="stacks-title"></div>
    </div>`;
    const scene=root.firstElementChild, page=scene.querySelector('.stacks-page');
    const gallery=scene.querySelector('.stacks-gallery'),painting=gallery.firstElementChild;
    const tabs=[...scene.querySelectorAll('[data-stacks-room]')];
    const objects=[...scene.querySelectorAll('[data-stop]')];
    stops.forEach(({room},i)=>{
      const text=tr(...rooms[room].description);
      for(const el of [tabs[i],objects[i]]){
        el.dataset.gloss='landmark';
        el.setAttribute('aria-description',text);
      }
    });
    let current=-1, origin;
    function position(smooth=true){
      if(!gallery.clientWidth)return;
      const spot=stops[current];
      const sidePage=spot && getComputedStyle(page).position==='absolute';
      const anchor=sidePage ? (spot.x<50 ? .3 : .7) : .5;
      const start=gallery.clientWidth<600 ? .37 : .5;
      gallery.scrollTo({left:painting.offsetWidth*(spot ? spot.x/100 : start)-gallery.clientWidth*anchor,
        behavior:smooth&&!motion.matches?'smooth':'instant'});
    }
    function turn(index,trigger){
      current=index;
      origin=trigger;
      const spot=stops[index],room=rooms[spot.room];
      const source=room.key==='proof' && leanLink(star,tr);
      scene.dataset.side=spot.x<50?'right':'left';
      tabs.forEach((tab,i)=>tab.setAttribute('aria-expanded',String(i===index)));
      page.hidden=false;
      page.innerHTML = `<button class="stacks-back" data-back>‹　${back}</button><div class="stacks-spread">
        <div class="stacks-page-prose">
          <h3 id="stacks-title">${tr(...room.name)}</h3>
          <p class="stacks-room-description">${tr(...room.description)}</p>
          <div class="stacks-context">${renderContext(room, star, api, tr)}</div>
        </div>
        <ul class="stacks-entries" aria-label="${tr("室内工具", "Tools in this room")}">
          ${room.keys.map(key => {
            const [zh, en, noteZh, noteEn] = tools[key];
            return `<li><button type="button" data-stacks-tool="${key}"><span><strong>${tr(zh, en)}</strong><small>${tr(noteZh, noteEn)}</small></span><span class="stacks-arrow" aria-hidden="true">↗</span></button></li>`;
          }).join("")}
          ${source ? `<li><a href="${esc(source.url)}" target="_blank" rel="noopener noreferrer"><span><strong>${source.title}</strong><small>${esc(source.detail)}</small></span><span class="stacks-arrow" aria-hidden="true">↗</span></a></li>` : ""}
        </ul>
      </div>`;
      AtlasGuide.describe(page);
      page.scrollTop=0;
      position();
      page.querySelector('[data-back]').focus({preventScroll:true});
    }
    function retreat(){
      page.hidden=true;
      delete scene.dataset.side;
      tabs[current].setAttribute('aria-expanded','false');
      current=-1;
      position();
      origin?.focus({preventScroll:true});
    }
    // Touch and trackpad use native scrolling. A mouse can drag even over a hotspot.
    let drag, moved=false;
    gallery.onpointerdown=e=>{
      moved=false;
      if(e.pointerType==='mouse'&&e.button===0)drag={x:e.clientX,left:gallery.scrollLeft};
    };
    gallery.onpointermove=e=>{
      if(!drag||!e.buttons)return;
      const dx=e.clientX-drag.x;
      if(Math.abs(dx)>5&&!moved){gallery.setPointerCapture(e.pointerId);moved=true;}
      if(moved)gallery.scrollLeft=drag.left-dx;
    };
    gallery.onpointerup=gallery.onpointercancel=()=>{drag=null;};
    scene.onclick=e=>{
      const b=e.target.closest('button');
      if(!b)return;
      if(b.hasAttribute('data-back'))return retreat();
      if(b.dataset.stacksTool)return open(b.dataset.stacksTool,star);
      if(b.dataset.stacksTheory){
        const theory=api.byId.get(b.dataset.stacksTheory);
        if(theory){resume=current;select(theory);resume=undefined;}
        return;
      }
      if(b.dataset.step){
        const step=Number(b.dataset.step);
        const next=current<0?(step===1?0:3):(current+step+4)%4;
        return turn(next,b);
      }
      if(b.dataset.stop && !(moved&&e.detail))turn(Number(b.dataset.stop),b);
      if(b.dataset.stacksRoom)turn(tabs.indexOf(b),b);
    };
    scene.onkeydown=e=>{
      if(e.key==='Escape'&&current>=0){
        e.preventDefault();e.stopPropagation();retreat();return;
      }
      if(page.contains(e.target))return;  // keys inside the open page scroll it
      const i=objects.includes(e.target)?objects.indexOf(e.target):tabs.indexOf(e.target);
      const base=i>=0?i:current;
      const next={ArrowLeft:(base+3)%4,ArrowRight:(base+1)%4,Home:0,End:3}[e.key];
      if(next===undefined||e.altKey||e.ctrlKey||e.metaKey)return;
      e.preventDefault();
      turn(next,tabs[next]);
    };
    const observer=new ResizeObserver(()=>position(false));
    observer.observe(gallery);
    if(resume!==undefined)turn(resume,tabs[resume]);
    else position(false);
    return ()=>observer.disconnect();
  }
  return {render};
})();
